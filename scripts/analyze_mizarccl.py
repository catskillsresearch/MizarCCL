#!/usr/bin/env python3
"""Build the article catalog and bibliography for the MizarCCL formalization report."""
import argparse
import collections
import datetime
import json
import re
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
REPO = "https://github.com/catskillsresearch/MizarCCL/blob/main/"

CCL_THEMES = {
    "ordered": ("Ordered structures and the way-below relation",
        "YELLOW_0 YELLOW_1 WAYBEL_0 YELLOW_2 YELLOW_3 YELLOW_4 WAYBEL_3 WAYBEL_4 YELLOW_5 YELLOW10 YELLOW14"),
    "lattices": ("Continuous, algebraic, and meet-continuous lattices",
        "WAYBEL_2 WAYBEL_5 WAYBEL_6 WAYBEL_7 WAYBEL_8 WAYBEL_9 YELLOW11 YELLOW13 WAYBEL10 WAYBEL13 WAYBEL15 WAYBEL16 WAYBEL20 WAYBEL22 WAYBEL23 WAYBEL30"),
    "topologies": ("Scott and Lawson topologies",
        "YELLOW_8 YELLOW_6 WAYBEL11 YELLOW_9 WAYBEL12 WAYBEL14 YELLOW12 WAYBEL19 WAYBEL21 YELLOW15 WAYBEL28 WAYBEL29 WAYBEL32"),
    "injective": ("Injective spaces and retracts",
        "WAYBEL18 WAYBEL25 YELLOW16 WAYBEL26"),
    "functions": ("Scott-continuous maps and function spaces",
        "WAYBEL17 WAYBEL24 WAYBEL27"),
    "duality": ("Galois connections, categories, and duality",
        "WAYBEL_1 YELLOW_7 YELLOW18 YELLOW20 YELLOW21 WAYBEL34 WAYBEL35"),
    "compactness": ("Weights and compactness",
        "WAYBEL31 YELLOW17 YELLOW19 WAYBEL33"),
}


def read(path):
    b = path.read_bytes()
    try:
        return b.decode("utf-8")
    except UnicodeDecodeError:
        return b.decode("latin-1")


def clean(s):
    """Convert the notation used in Mizar headers to plain Unicode text."""
    s = s.replace("\\\\", " ")
    s = re.sub(r"\$\{\\calE\}\^2_\{\\rm T\}\$", "ℝ²", s)
    s = re.sub(r"\\law\b", lambda m: "ław", s)
    s = re.sub(r"\\las\b", lambda m: "łas", s)
    s = re.sub(r"\\l\s*", lambda m: "ł", s)
    s = re.sub(r"\\ae\s*", lambda m: "æ", s)
    s = s.replace(r"\sigma", "σ")
    accents = {"'": {"a":"á","c":"ć","e":"é","n":"ń","o":"ó","s":"ś","z":"ź","A":"Á","E":"É","O":"Ó"},
               '"': {"o":"ö","u":"ü","a":"ä","O":"Ö","U":"Ü"},
               ".": {"z":"ż","Z":"Ż"},
               "c": {"a":"ą","e":"ę","c":"ç","A":"Ą","E":"Ę"}}
    def acc(m):
        return accents[m.group(1)].get(m.group(2), m.group(2))
    s = re.sub(r"\\(['\".c])\{?([A-Za-z])\}?", acc, s)
    s = re.sub(r"\\(?:bf|rm|it)\b", "", s)
    sub = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
    s = re.sub(r"_\{?([0-9])\}?", lambda m: m.group(1).translate(sub), s)
    s = s.replace("$", "").replace("{", "").replace("}", "")
    s = re.sub(r"\s+", " ", s).strip()
    s = s.replace("F rechet", "Frechet").replace(" . ", ". ")
    return s


def tex(s):
    m = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#",
         "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}
    return "".join(m.get(c, c) for c in str(s))


def lean_scan(t):
    """Return Lean comments and code, respecting nested block comments."""
    comments, code = [], []
    i = 0
    marker = re.compile(r'/-|-/|--')
    while i < len(t):
        m = marker.search(t, i)
        if not m:
            code.append(t[i:])
            break
        code.append(t[i:m.start()])
        if m.group() == "--":
            j = t.find("\n", m.end())
            if j < 0:
                j = len(t)
            comments.append({"line": t.count("\n", 0, m.start()) + 1, "text": t[m.start():j]})
            i = j
        elif m.group() == "/-":
            depth, j = 1, m.end()
            for k in marker.finditer(t, j):
                if k.group() == "/-":
                    depth += 1
                elif k.group() == "-/":
                    depth -= 1
                    if depth == 0:
                        j = k.end()
                        break
            else:
                j = len(t)
            seg = t[m.start():j]
            comments.append({"line": t.count("\n", 0, m.start()) + 1, "text": seg})
            code.append("\n" * seg.count("\n"))
            i = j
        else:
            code.append(m.group())
            i = m.end()
    return comments, "".join(code)


def header(t):
    h = []
    for l in t.splitlines():
        if l.strip() == "environ" or "Copyright" in l:
            break
        if l.startswith("::"):
            h.append(l[2:].strip())
    bi = next(i for i, l in enumerate(h) if l.startswith("by "))
    ri = next(i for i, l in enumerate(h) if l.startswith("Received "))
    title = clean(" ".join(x for x in h[:bi] if x))
    author_text = clean(" ".join(x for x in h[bi:ri] if x)[3:])
    authors = [re.sub(r"^and\s+", "", a.strip()) for a in re.split(r",|\s+and\s+", author_text)]
    authors = [a for a in authors if a]
    received = h[ri][len("Received "):].strip()
    date = datetime.datetime.strptime(received, "%B %d, %Y")
    return {"title": title, "authors": authors, "received": received,
            "date": date.date().isoformat(), "year": date.year}


def bib_author(a):
    if a == "Library Committee":
        return "{Library Committee}"
    if a == "Alicia de la Cruz":
        return "de la Cruz, Alicia"
    parts = a.split()
    if len(parts) < 2:
        return tex(a)
    return tex(parts[-1] + ", " + " ".join(parts[:-1]))


IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--depgraph", type=Path, default=Path("/workspace/mizarccl-depgraph"))
    args = ap.parse_args()
    out = ROOT / "report"
    out.mkdir(exist_ok=True)
    order = yaml.load(read(ROOT / "mizarccl_translation_order.yaml"), Loader=yaml.SafeLoader)
    queue = order["translation_order"]
    seeds = set(order["palomar_seeds"])

    previous = json.loads(read(out / "catalog.json")) if (out / "catalog.json").exists() else {}
    dg = args.depgraph
    if (dg / "stats.json").exists() and (dg / "capstone_pyramid.json").exists():
        stats = json.loads(read(dg / "stats.json"))
        cap = json.loads(read(dg / "capstone_pyramid.json"))
        theorem_counts = collections.Counter()
        frontier_counts = collections.Counter()
        if (dg / "full_graph.json").exists():
            g = json.loads(read(dg / "full_graph.json"))
            for nd in g["nodes"]:
                theorem_counts[nd["module"].split(".")[-1]] += 1
            del g
        if (dg / "frontier_leaves.json").exists():
            for nd in json.loads(read(dg / "frontier_leaves.json")):
                frontier_counts[nd["article"]] += 1
        detail = stats["detailed_analysis"]
        graph = {
            "commit": stats["commit"],
            "effective": stats["effective_graph"],
            "direct": stats["direct_graph"],
            "excluded_theorems": stats["excluded_theorems"],
            "non_theorem_constants": stats["non_theorem_constants"],
            "theorems_by_role": detail["all_nodes_by_role"],
            "frontier_by_role": stats["effective_frontier_breakdown"]["by_article_role"],
            "frontier_by_kind": stats["effective_frontier_breakdown"]["by_name_kind"],
            "isolated_nodes": stats["effective_frontier_breakdown"]["isolated_nodes"],
            "top_degrees": {
                k: {"out": detail[k]["top_out_degree"], "in": detail[k]["top_in_degree"]}
                for k in ("effective", "direct")
            },
            "frontier_covered_nodes": detail["effective"]["frontier_covered_nodes"],
        }
        capstones = {
            "files": cap["files"],
            "top_theorems": cap["top_theorems"],
            "articles_without_frontier": cap["articles_without_frontier"],
            "nodes": {
                k: {f: v[f] for f in ("name", "short", "level", "children", "doc", "articles", "module")}
                for k, v in cap["nodes"].items()
            },
        }
    else:
        if not previous:
            raise SystemExit("Dependency graph data not found and no previous catalog exists.")
        graph = previous["theorem_graph"]
        capstones = previous["capstones"]
        theorem_counts = collections.Counter({a["name"]: a["public_theorems"] for a in previous["articles"]})
        frontier_counts = collections.Counter({a["name"]: a["frontier_leaves"] for a in previous["articles"]})

    nodes = capstones["nodes"]
    domain_of, family_of = {}, {}
    domains = []
    for top in capstones["top_theorems"]:
        d = nodes[top]
        key = d["short"].removeprefix("domain_")
        title = d["doc"].split(". Capstone")[0]
        families = []
        for fk in d["children"]:
            f = nodes[fk]
            fam = f["short"].removeprefix("family_")
            families.append(fam)
            for a in f["articles"]:
                domain_of[a] = key
                family_of[a] = fam
        domains.append({"key": key, "title": title, "capstone": top, "families": families,
                        "articles": d["articles"]})

    # TOPMETR2 has no frontier theorem and is therefore absent from the capstone pyramid.
    metric = next(d["key"] for d in domains if "TOPMETR" in d["articles"])
    domain_of["TOPMETR2"] = metric
    family_of["TOPMETR2"] = "TOPMETR"

    theme_of = {}
    for key, (title, names) in CCL_THEMES.items():
        for a in names.split():
            assert a not in theme_of, a
            theme_of[a] = key
    assert set(theme_of) == seeds, (set(theme_of) ^ seeds)

    entries = [{"name": "HIDDEN", "file": "vendor/mml/hidden.miz", "role": "hidden",
                "index": 0, "depends_on": []}] + queue
    articles = []
    bib = {}
    provenance = collections.defaultdict(list)

    def add_bib(key, kind, fields, source=None):
        def norm(x):
            return re.sub(r"\W+", "", str(x).lower())
        for k, old in bib.items():
            if all(norm(old["fields"].get(f, "")) == norm(fields.get(f, "")) for f in ("title", "author", "year")):
                key = k
                break
        else:
            bib[key] = {"type": kind, "fields": fields}
        if source and source not in provenance[key]:
            provenance[key].append(source)
        return key

    ccl_authors = "Gierz, Gerhard and Hofmann, Karl Heinrich and Keimel, Klaus and Lawson, Jimmie D. and Mislove, Michael W. and Scott, Dana S."
    add_bib("Gierz1980", "book", {
        "author": ccl_authors, "title": "{A Compendium of Continuous Lattices}",
        "publisher": "Springer", "address": "Berlin", "year": "1980"})
    add_bib("MML", "misc", {
        "author": "{Association of Mizar Users}",
        "title": "{Mizar Mathematical Library}",
        "year": "2012",
        "note": "Mizar " + order["mizar_version"] + ", MML " + order["mml_version"] +
                ", revision " + order["mml_revision"],
        "url": "https://github.com/MizarSystem/MML/tree/" + order["mml_revision"]})
    add_bib("Grabowski2010", "article", {
        "author": "Grabowski, Adam and Korniłowicz, Artur and Naumowicz, Adam",
        "title": "{Mizar in a Nutshell}", "journal": "Journal of Formalized Reasoning",
        "volume": "3", "number": "2", "pages": "153--245", "year": "2010"})
    add_bib("Lean4", "inproceedings", {
        "author": "de Moura, Leonardo and Ullrich, Sebastian",
        "title": "{The {Lean 4} Theorem Prover and Programming Language}",
        "booktitle": "Automated Deduction -- CADE 28",
        "series": "Lecture Notes in Computer Science", "volume": "12699",
        "pages": "625--635", "publisher": "Springer", "year": "2021",
        "doi": "10.1007/978-3-030-79876-5_37"})

    all_forbidden = []
    for e in entries:
        a = e["name"]
        mp = ROOT / e["file"]
        lp = ROOT / "MizarCCL" / (a + ".lean")
        assert mp.is_file() and lp.is_file(), a
        mt, lt = read(mp), read(lp)
        h = header(mt)
        ml = mt.splitlines()
        comments, code = lean_scan(lt)
        imports = IMPORT.findall(code)
        for f in re.findall(r"\b(sorry|admit|axiom)\b", code):
            all_forbidden.append({"file": str(lp.relative_to(ROOT)), "token": f})
        mc = [{"line": i + 1, "text": l.split("::", 1)[1].strip()}
              for i, l in enumerate(ml) if "::" in l]
        refs = []

        def cite(k, path, line):
            if k not in refs:
                refs.append(k)
            src = {"file": str(path.relative_to(ROOT)), "line": line}
            if src not in provenance[k]:
                provenance[k].append(src)

        # Explicit bibliography sections, including spaced headings.
        for i, l in enumerate(ml):
            if "::" not in l:
                continue
            label = re.sub(r"[^a-z]", "", l.split("::", 1)[1].lower())
            if label in ("bibliography", "references", "literature"):
                for j in range(i + 1, len(ml)):
                    if not ml[j].strip().startswith("::"):
                        break
                    s = ml[j].strip()[2:].strip()
                    if not s:
                        continue
                    m = re.match(r'(.+?),\s*"([^"]+)"\s*,\s*(.+?),\s*(\d{4})\.?$', s)
                    if not m:
                        raise ValueError(f"Unrecognized bibliography entry {mp}:{j+1}: {s}")
                    au, ti, pub, yr = [x.strip() for x in m.groups()]
                    au = re.sub(r"\.(?=[A-Z])", ". ", au)
                    surname = au.split()[-1]
                    key = re.sub(r"\W", "", surname) + yr
                    fields = {"author": tex(surname + ", " + " ".join(au.split()[:-1])),
                              "title": "{" + tex(ti) + "}", "publisher": tex(pub), "year": yr}
                    if pub == "von Nostnend":
                        fields["publisher"] = "D. Van Nostrand Company"
                    key = add_bib(key, "book", fields)
                    cite(key, mp, j + 1)

        # Journal references written as three consecutive comment lines.
        for i, l in enumerate(ml):
            s = l.split("::", 1)[1].strip() if "::" in l else ""
            m = re.match(r"(.+?),\s*vol\.\s*(\d+)\s*\((\d{4})\)\s*,\s*pp?\.\s*(\d+)\s*--\s*(\d+)", s)
            if m and i >= 2:
                au = clean(ml[i-2].split("::", 1)[1])
                ti = clean(ml[i-1].split("::", 1)[1]).rstrip(",").replace("Ueber", "Über")
                key = re.sub(r"\W", "", au.split()[-1]) + m.group(3)
                key = add_bib(key, "article", {
                    "author": bib_author(au), "title": "{" + tex(ti) + "}",
                    "journal": tex(m.group(1)), "volume": m.group(2), "year": m.group(3),
                    "pages": m.group(4) + "--" + m.group(5)})
                cite(key, mp, i - 1)

        locator_count = 0
        for path, cs in ((mp, mc), (lp, comments)):
            for c in cs:
                s = c["text"]
                if re.search(r"\bCCL\b|Compendium of Continuous Lattices|Gierz et al|Compendium\s+\d", s):
                    if "translation order" not in s:
                        cite("Gierz1980", path, c["line"])
                if re.search(r"\bAczel\b", s):
                    key = add_bib("Aczel1988", "book", {
                        "author": "Aczel, Peter", "title": "{Non-Well-Founded Sets}",
                        "publisher": "CSLI Publications", "address": "Stanford", "year": "1988",
                        "note": "Background for the pre-set construction named in the Lean documentation"})
                    cite(key, path, c["line"])
                if path == mp and a in seeds and re.search(r"\bpp?\.\s*\d+", s):
                    locator_count += 1
        if locator_count and "Gierz1980" not in refs:
            first = next(c for c in mc if re.search(r"\bpp?\.\s*\d+", c["text"]))
            cite("Gierz1980", mp, first["line"])

        akey = "mml_" + a
        add_bib(akey, "misc", {
            "author": " and ".join(bib_author(x) for x in h["authors"]),
            "title": "{" + tex(h["title"]) + "}",
            "year": str(h["year"]),
            "howpublished": "Mizar Mathematical Library, article " + tex(a),
            "note": "Received " + h["received"],
            "url": REPO + e["file"],
        }, {"file": e["file"], "line": 1})

        layer = "ccl" if a in seeds else "foundations"
        group = ("ccl_" + theme_of[a]) if a in seeds else ("found_" + domain_of[a])
        articles.append({
            "name": a, "index": e["index"], "role": e["role"], "layer": layer,
            "domain": domain_of[a], "family": family_of[a], "group": group,
            **h,
            "mizar_file": e["file"], "lean_file": str(lp.relative_to(ROOT)),
            "mizar_url": REPO + e["file"],
            "lean_url": REPO + str(lp.relative_to(ROOT)),
            "mizar_lines": len(ml), "lean_lines": len(lt.splitlines()),
            "public_theorems": theorem_counts[a], "frontier_leaves": frontier_counts[a],
            "mizar_dependencies": e.get("depends_on", []),
            "lean_imports": imports,
            "mizar_comment_count": len(mc), "lean_comment_count": len(comments),
            "compendium_page_references": locator_count,
            "citation": akey, "references": refs,
        })

    byname = {a["name"]: a for a in articles}
    groups = []
    for d in domains:
        members = [a for a in articles if a["group"] == "found_" + d["key"]]
        if members:
            title = d["title"]
            if d["key"] == "ContinuousLattices":
                title = "Supporting domain theory and coherent spaces"
            groups.append({"key": "found_" + d["key"], "title": title, "layer": "foundations",
                           "articles": [a["name"] for a in members]})
    for key, (title, _) in CCL_THEMES.items():
        groups.append({"key": "ccl_" + key, "title": title, "layer": "ccl",
                       "articles": [a["name"] for a in articles if a["group"] == "ccl_" + key]})

    def totals(items):
        return {
            "files": len(items),
            "mizar_lines": sum(a["mizar_lines"] for a in items),
            "lean_lines": sum(a["lean_lines"] for a in items),
            "public_theorems": sum(a["public_theorems"] for a in items),
            "frontier_leaves": sum(a["frontier_leaves"] for a in items),
        }

    for g in groups:
        g.update(totals([byname[a] for a in g["articles"]]))

    edges = collections.Counter()
    layer_edges = collections.Counter()
    external = set()
    for a in articles:
        for imp in a["lean_imports"]:
            b = imp.removeprefix("MizarCCL.")
            if b not in byname:
                external.add(imp)
                continue
            target = byname[b]
            layer_edges[(a["layer"], target["layer"])] += 1
            if a["group"] != target["group"]:
                edges[(a["group"], target["group"])] += 1

    cap_files = []
    for f in capstones["files"]:
        p = ROOT / f["file"]
        t = read(p)
        _, code = lean_scan(t)
        for tok in re.findall(r"\b(sorry|admit|axiom)\b", code):
            all_forbidden.append({"file": f["file"], "token": tok})
        cap_files.append({**f, "lines": len(t.splitlines()), "url": REPO + f["file"],
                          "imports": IMPORT.findall(code)})
    capstones["files"] = cap_files

    summary = {
        "mizar_articles": len(queue),
        "support_articles": sum(a["role"] == "used" for a in articles),
        "ccl_articles": len(seeds),
        "translation": totals(articles),
        "foundations": totals([a for a in articles if a["layer"] == "foundations"]),
        "ccl": totals([a for a in articles if a["layer"] == "ccl"]),
        "capstone_files": len(cap_files),
        "capstone_lines": sum(f["lines"] for f in cap_files),
        "capstone_levels": {str(k): v for k, v in sorted(collections.Counter(n["level"] for n in nodes.values()).items())},
        "lean_import_edges": sum(layer_edges.values()),
        "lean_import_edges_by_layer": {f"{x}->{y}": v for (x, y), v in sorted(layer_edges.items())},
        "external_imports": sorted(external),
        "forbidden_tokens": all_forbidden,
        "bibliography_entries": len(bib),
        "distinct_mizar_authors": len({x for a in articles for x in a["authors"]}),
        "first_year": min(a["year"] for a in articles),
        "last_year": max(a["year"] for a in articles),
    }
    assert summary["mizar_articles"] == 368
    assert summary["support_articles"] == 310 and summary["ccl_articles"] == 58
    assert summary["translation"]["files"] == 369
    assert summary["translation"]["public_theorems"] == graph["effective"]["node_count"]
    assert summary["translation"]["frontier_leaves"] == graph["effective"]["frontier_leaf_count"]
    assert not all_forbidden, all_forbidden[:20]

    catalog = {
        "source": {k: order[k] for k in ("source", "mml_revision", "mizar_version", "mml_version")},
        "lean_toolchain": read(ROOT / "lean-toolchain").strip(),
        "summary": summary,
        "groups": groups,
        "capstone_domains": domains,
        "group_imports": [{"from": x, "to": y, "count": v} for (x, y), v in sorted(edges.items())],
        "articles": articles,
        "theorem_graph": graph,
        "capstones": capstones,
        "reference_provenance": {k: v for k, v in provenance.items() if not k.startswith("mml_")},
    }
    (out / "catalog.json").write_text(json.dumps(catalog, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    chunks = []
    for k, v in bib.items():
        fields = ",\n".join(f"  {f} = {{{val}}}" for f, val in v["fields"].items())
        chunks.append(f"@{v['type']}{{{k},\n{fields}\n}}")
    (out / "references.bib").write_text("\n\n".join(chunks) + "\n", encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
