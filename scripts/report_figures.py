#!/usr/bin/env python3
"""Render the PNG figures for the MizarCCL formalization report from report/catalog.json."""
import html
import json
import math
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
C = json.loads((ROOT / "report" / "catalog.json").read_text())
OUT = ROOT / "report" / "figures"
OUT.mkdir(parents=True, exist_ok=True)
G = C["groups"]
BY = {g["key"]: g for g in G}
BLUE, ORANGE = "#2463a0", "#c86616"
LIGHT_BLUE, LIGHT_ORANGE = "#e8f1fa", "#fff0df"
FONT = "DejaVu Sans"

SHORT = {
    "found_Sets": "Sets",
    "found_RelationsAndFunctions": "Relations and functions",
    "found_FiniteSequences": "Finite sequences",
    "found_OrdinalsAndCardinals": "Ordinals and cardinals",
    "found_LogicAndDiscreteStructures": "Logic and discrete structures",
    "found_Numbers": "Numbers and arithmetic",
    "found_Analysis": "Analysis, measure, probability",
    "found_Algebra": "Groups and universal algebra",
    "found_LinearSpaces": "Linear spaces and geometry",
    "found_Orders": "Orders, lattices, and filters",
    "found_ContinuousLattices": "Supporting domain theory",
    "found_GeneralTopology": "General topology",
    "found_MetricAndRealTopology": "Metric and real topology",
    "found_Categories": "Category theory",
    "ccl_ordered": "Orders and way-below",
    "ccl_lattices": "Continuous and algebraic lattices",
    "ccl_topologies": "Scott and Lawson topologies",
    "ccl_injective": "Injective spaces",
    "ccl_functions": "Function spaces",
    "ccl_duality": "Duality and categories",
    "ccl_compactness": "Weights and compactness",
}


class SVG:
    def __init__(self, w, h):
        self.w, self.h = w, h
        self.parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
                      '<defs>']
        for name, color in [("blue", BLUE), ("orange", ORANGE), ("gray", "#65717d")]:
            self.parts.append(f'<marker id="{name}" viewBox="0 0 10 10" refX="9" refY="5" markerUnits="userSpaceOnUse" markerWidth="12" markerHeight="12" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="{color}"/></marker>')
        self.parts += ["</defs>", f'<rect width="{w}" height="{h}" fill="white"/>']

    def text(self, x, y, s, size=22, color="#17212b", anchor="start", weight="normal", rotate=None):
        tr = f' transform="rotate({rotate} {x} {y})"' if rotate is not None else ""
        self.parts.append(f'<text x="{x}" y="{y}" font-family="{FONT}" font-size="{size}" fill="{color}" text-anchor="{anchor}" font-weight="{weight}"{tr}>{html.escape(str(s))}</text>')

    def rect(self, x, y, w, h, fill, stroke="none", sw=1, rx=0):
        self.parts.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>')

    def line(self, x1, y1, x2, y2, color="#65717d", sw=1, marker=None, dash=None):
        m = f' marker-end="url(#{marker})"' if marker else ""
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{color}" stroke-width="{sw}"{m}{d}/>')

    def path(self, d, color, sw=1, marker=None, opacity=1, dash=None):
        m = f' marker-end="url(#{marker})"' if marker else ""
        ds = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{sw}" opacity="{opacity}"{m}{ds}/>')

    def save(self, name):
        svg = "\n".join(self.parts + ["</svg>"])
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "figure.svg"
            p.write_text(svg)
            subprocess.run(["rsvg-convert", "-z", "2", "-o", str(OUT / name), str(p)], check=True)


def blueprint():
    # Two columns: foundations on the left, CCL core on the right.
    # Show every cross-layer import edge with at least 10 imports, plus the strongest
    # cross-layer edge of each CCL theme. Internal edges are summarized by labels.
    s = SVG(1200, 1390)
    F = [g for g in G if g["layer"] == "foundations"]
    K = [g for g in G if g["layer"] == "ccl"]
    s.text(600, 43, "Lean imports between foundations and the Compendium core", 30, anchor="middle", weight="bold")
    s.rect(20, 70, 390, 1190, "#f5f9fd", "#b8cfe4", 2, 12)
    s.rect(790, 70, 390, 1190, "#fffaf4", "#edcba9", 2, 12)
    s.text(215, 108, "Foundations and support", 25, BLUE, "middle", "bold")
    s.text(215, 137, "310 articles + HIDDEN", 20, BLUE, "middle")
    s.text(985, 108, "Compendium core", 25, ORANGE, "middle", "bold")
    s.text(985, 137, "58 WAYBEL and YELLOW articles", 20, ORANGE, "middle")

    pos = {}
    for i, g in enumerate(F):
        pos[g["key"]] = (410, 190 + i * 79)
    for i, g in enumerate(K):
        pos[g["key"]] = (790, 230 + i * 158)

    edges = C["group_imports"]
    cross = [e for e in edges if BY[e["from"]]["layer"] != BY[e["to"]]["layer"]]
    selected = []
    for e in cross:
        if BY[e["from"]]["layer"] == "ccl" and e["count"] >= 10:
            selected.append(e)
        elif BY[e["from"]]["layer"] == "foundations":
            selected.append(e)
    for g in K:
        candidates = [e for e in cross if e["from"] == g["key"]]
        if candidates:
            best = max(candidates, key=lambda e: e["count"])
            if best not in selected:
                selected.append(best)

    for e in sorted(selected, key=lambda e: e["count"]):
        a, b = e["from"], e["to"]
        x1, y1 = pos[a]
        x2, y2 = pos[b]
        forward = BY[a]["layer"] == "ccl"
        color = ORANGE if forward else BLUE
        sw = 1.2 + 0.075 * e["count"]
        if forward:
            d = f"M {x1} {y1} C 650 {y1}, 550 {y2}, {x2+3} {y2}"
        else:
            d = f"M {x1} {y1} C 550 {y1}, 650 {y2}, {x2-3} {y2}"
        s.path(d, color, sw, "orange" if forward else "blue", .72 if forward else .95,
               None if forward else "8 5")

    def outgoing(g):
        es = [e for e in edges if e["from"] == g["key"] and BY[e["to"]]["layer"] == g["layer"]]
        return max(es, key=lambda e: e["count"]) if es else None

    for g in G:
        k = g["key"]
        _, y = pos[k]
        left = g["layer"] == "foundations"
        x = 35 if left else 790
        color = BLUE if left else ORANGE
        h = 64 if left else 104
        s.rect(x, y-h/2, 375, h, LIGHT_BLUE if left else LIGHT_ORANGE, color, 1.6, 8)
        if left:
            s.text(x+12, y-6, SHORT[k], 20, weight="bold")
            e = outgoing(g)
            sub = f'{g["files"]} files'
            if e:
                sub += f'  |  → {SHORT[e["to"]]} ({e["count"]})'
            s.text(x+12, y+19, sub, 15.5, "#33414e")
        else:
            s.text(x+12, y-22, SHORT[k], 20, weight="bold")
            s.text(x+12, y+5, f'{g["files"]} files', 17, "#33414e")
            e = outgoing(g)
            if e:
                s.text(x+12, y+32, f'→ {SHORT[e["to"]]} ({e["count"]})', 16, "#33414e")

    s.line(35, 1290, 100, 1290, ORANGE, 3, "orange")
    s.text(112, 1297, "Compendium core imports foundations", 19)
    s.line(620, 1290, 685, 1290, BLUE, 3, "blue", "8 5")
    s.text(697, 1297, "Foundations import Compendium core", 19)
    s.text(35, 1334, "Inside each box: strongest import into another domain of the same layer (number of file imports).", 18, "#33414e")
    s.text(35, 1365, "Arrows point from the importing domain to the imported domain; thicker arrows denote more imports.", 18, "#33414e")
    s.save("foundations_vs_ccl_blueprint.png")
    return len(selected), len(cross)


def matrix():
    n = len(G)
    cell = 34
    left, top = 440, 190
    w, h = left + n*cell + 35, top + n*cell + 100
    s = SVG(w, h)
    s.text(w/2, 42, "All Lean imports between domains", 30, anchor="middle", weight="bold")
    s.text(w/2, 76, "Rows import columns. Numbers count file-to-file imports.", 21, "#33414e", "middle")
    labels = {}
    fi = ci = 0
    for g in G:
        if g["layer"] == "foundations":
            fi += 1; labels[g["key"]] = f"F{fi}"
        else:
            ci += 1; labels[g["key"]] = f"C{ci}"
    edges = {(e["from"], e["to"]): e["count"] for e in C["group_imports"]}
    mx = max(edges.values())
    nf = sum(g["layer"] == "foundations" for g in G)
    s.text(left + nf*cell/2, 119, "Foundations", 21, BLUE, "middle", "bold")
    s.text(left + (nf+n)*cell/2, 119, "CCL core", 21, ORANGE, "middle", "bold")
    for j, g in enumerate(G):
        color = BLUE if g["layer"] == "foundations" else ORANGE
        x = left + j*cell + cell/2
        s.text(x, top-15, labels[g["key"]], 15, color, "start", "bold", rotate=-90)
    for i, a in enumerate(G):
        color = BLUE if a["layer"] == "foundations" else ORANGE
        y = top+i*cell
        s.text(left-12, y+23, f'{labels[a["key"]]}  {SHORT[a["key"]]}', 18, color, "end")
        for j, b in enumerate(G):
            x = left+j*cell
            v = edges.get((a["key"], b["key"]), 0)
            if i == j:
                fill = "#e5e7eb"
            elif v:
                t = .15 + .85*math.sqrt(v/mx)
                base = (36,99,160) if b["layer"] == "foundations" else (200,102,22)
                fill = "#" + "".join(f"{round(255+(q-255)*t):02x}" for q in base)
            else:
                fill = "#fafafa"
            s.rect(x, y, cell, cell, fill, "#ffffff", 1)
            if v:
                t = .15 + .85*math.sqrt(v/mx)
                s.text(x+cell/2, y+22, v, 13 if v < 100 else 12, "white" if t > .82 else "#101820", "middle")
    s.line(left+nf*cell, top, left+nf*cell, top+n*cell, "#17212b", 2.5)
    s.line(left, top+nf*cell, left+n*cell, top+nf*cell, "#17212b", 2.5)
    s.text(left, top+n*cell+40, "Gray diagonal: imports within the same domain are omitted.", 18, "#33414e")
    s.text(left, top+n*cell+68, "Blank cells: no imports.", 18, "#33414e")
    s.save("domain_import_matrix.png")


def statistics():
    row = 39
    top = 145
    s = SVG(1200, top + len(G)*row + 190)
    s.text(600, 42, "Theorems, Lean code, and frontier theorems by domain", 30, anchor="middle", weight="bold")
    s.rect(35, 65, 22, 22, BLUE)
    s.text(66, 83, "Foundations and support", 20)
    s.rect(365, 65, 22, 22, ORANGE)
    s.text(396, 83, "Compendium core", 20)
    cols = [
        ("public_theorems", "Public theorems", 350, 205),
        ("lean_lines", "Lean lines", 650, 205),
        ("ratio", "Frontier share", 950, 165),
    ]
    for key, title, x, width in cols:
        s.text(x, 125, title, 21, weight="bold")
    for i, g in enumerate(G):
        y = top + i*row + (18 if g["layer"] == "ccl" else 0)
        color = BLUE if g["layer"] == "foundations" else ORANGE
        if i % 2 == 0:
            s.rect(20, y-3, 1160, row-2, "#f6f7f8")
        s.text(335, y+23, SHORT[g["key"]], 18, color, "end")
        for key, title, x, width in cols:
            if key == "ratio":
                v = g["frontier_leaves"] / g["public_theorems"] if g["public_theorems"] else 0
                frac = v
                label = f"{100*v:.1f}%"
            else:
                v = g[key]
                frac = v / max(q[key] for q in G)
                label = f"{v:,}"
            s.rect(x, y+3, width*frac, 25, color, rx=2)
            s.text(x+width*frac+7, y+23, label, 16)
    y = top + len(G)*row + 45
    s.line(25, y-15, 1175, y-15, "#ccd2d8", 1)
    f, c = C["summary"]["foundations"], C["summary"]["ccl"]
    for j, (name, d, color) in enumerate([("Foundations and support", f, BLUE), ("Compendium core", c, ORANGE)]):
        yy = y+15+j*34
        s.text(35, yy, f'{name}: {d["public_theorems"]:,} theorems; {d["lean_lines"]:,} lines; '
               f'{d["frontier_leaves"]:,} frontier theorems ({100*d["frontier_leaves"]/d["public_theorems"]:.1f}%).', 20, color)
    s.text(35, y+88, "Frontier share = effective frontier theorems / public theorems in the domain.", 18, "#33414e")
    s.save("theorem_depgraph_stats.png")


def pyramid():
    s = SVG(1200, 850)
    S = C["summary"]
    levels = [
        ("15", "Domain capstones", "Level 3", "#174a78", "white"),
        ("176", "Article-family capstones", "Level 2", "#2463a0", "white"),
        ("368", "Article capstones", "Level 1", "#3d80b8", "white"),
        (f'{S["translation"]["frontier_leaves"]:,}', "Effective frontier theorems", "Terminal results", "#d9823b", "#17212b"),
        (f'{S["translation"]["public_theorems"]:,}', "Public theorems", "Complete translation", "#f3c69f", "#17212b"),
    ]
    s.text(600, 45, "The capstone pyramid", 32, anchor="middle", weight="bold")
    top = 85
    h = 125
    gap = 10
    for i, (num, title, level, fill, fg) in enumerate(levels):
        y1 = top+i*(h+gap)
        y2 = y1+h
        w1 = 430+i*145
        w2 = 430+(i+1)*145
        pts = f"{600-w1/2},{y1} {600+w1/2},{y1} {600+w2/2},{y2} {600-w2/2},{y2}"
        s.parts.append(f'<polygon points="{pts}" fill="{fill}"/>')
        s.text(600, y1+53, num, 43, fg, "middle", "bold")
        s.text(600, y1+94, f"{title}  ·  {level}", 24, fg, "middle")
    s.text(600, 800, "Each upper capstone is the conjunction of the capstones below it.", 21, "#33414e", "middle")
    s.text(600, 830, "The 15 domain capstones transitively cover all 27,050 public theorems.", 21, "#33414e", "middle")
    s.save("capstone_pyramid.png")


if __name__ == "__main__":
    print("blueprint edges shown / cross-layer edges:", blueprint())
    matrix()
    statistics()
    pyramid()
    for p in sorted(OUT.glob("*.png")):
        assert p.stat().st_size > 0
        print(p.relative_to(ROOT), p.stat().st_size)
