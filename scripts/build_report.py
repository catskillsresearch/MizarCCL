#!/usr/bin/env python3
"""Generate report/MizarCCL.tex from the catalog and compile the report PDF."""
import json
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from analyze_mizarccl import tex

ROOT = Path(__file__).resolve().parent.parent
C = json.loads((ROOT / "report" / "catalog.json").read_text())
S = C["summary"]
A = {a["name"]: a for a in C["articles"]}
T = C["theorem_graph"]
E, D = T["effective"], T["direct"]
REPO = "https://github.com/catskillsresearch/MizarCCL"


def n(x):
    return f"{x:,}"


def tt(s):
    return r"\texttt{" + tex(s) + "}"


def link(url, label):
    return r"\href{" + url + "}{" + label + "}"


def pair(a):
    x = A[a]
    return link(x["mizar_url"], "Mizar") + " / " + link(x["lean_url"], "Lean")


def art(a):
    return tt(a) + " (" + pair(a) + ")"


out = []
def w(s=""):
    out.append(s)


PREAMBLE = r"""\documentclass[11pt,a4paper]{article}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=0.8in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{booktabs,array,longtable,tabularx}
\usepackage{xcolor}
\usepackage{graphicx}
\usepackage{float}
\usepackage{newunicodechar}
\usepackage{xurl}
\usepackage[numbers,sort&compress]{natbib}
\usepackage[hypertexnames=false,colorlinks=true,linkcolor=blue!40!black,citecolor=blue!40!black,urlcolor=blue!40!black]{hyperref}
\usepackage{fancyhdr}
\pagestyle{fancy}
\fancyhf{}
\fancyfoot[R]{\thepage}
\renewcommand{\headrulewidth}{0pt}
\fancypagestyle{plain}{\fancyhf{}\fancyfoot[R]{\thepage}\renewcommand{\headrulewidth}{0pt}}
\let\origtextunderscore\_
\renewcommand{\_}{\origtextunderscore\allowbreak}
\newunicodechar{₀}{\ensuremath{_{0}}}
\newunicodechar{₁}{\ensuremath{_{1}}}
\newunicodechar{₂}{\ensuremath{_{2}}}
\newunicodechar{₃}{\ensuremath{_{3}}}
\newunicodechar{₄}{\ensuremath{_{4}}}
\newunicodechar{₅}{\ensuremath{_{5}}}
\newunicodechar{₆}{\ensuremath{_{6}}}
\newunicodechar{₇}{\ensuremath{_{7}}}
\newunicodechar{₈}{\ensuremath{_{8}}}
\newunicodechar{₉}{\ensuremath{_{9}}}
\DeclareUnicodeCharacter{00B2}{\ensuremath{^{2}}}
\newunicodechar{ℝ}{\ensuremath{\mathbb{R}}}
\newunicodechar{σ}{\ensuremath{\sigma}}
\emergencystretch=3em
\setcounter{tocdepth}{2}
\setcounter{secnumdepth}{2}
\setlength{\LTpre}{10pt}
\setlength{\LTpost}{8pt}
\renewcommand{\bibsection}{}
\hypersetup{pdftitle={Translation of Mizar CCL and its support to Lean 4},pdfauthor={Lars Warren Ericson}}
\newcounter{savedtable}
\begin{document}
"""
w(PREAMBLE)
w(r"""
\begin{titlepage}
\thispagestyle{empty}
\centering
\vspace*{3.2cm}
{\Huge\bfseries Translation of Mizar CCL\\ and its support to Lean 4\par}
\vspace{2cm}
{\Large Lars Warren Ericson\par}
\vspace{0.4cm}
{\large Catskills Research Company\par}
\vspace{0.3cm}
{\large \href{https://github.com/catskillsresearch/MizarCCL}{github.com/catskillsresearch/MizarCCL}\par}
\vspace{0.2cm}
{\large lars.ericson@catskillsresearch.com\par}
\vspace{1.5cm}
{\large December 27, 2026\par}
\vspace{1cm}
{\large\textbf{Palomar: TBD}\par}
\vfill
{\small\textcopyright\ 2026 Lars Warren Ericson\par}
\end{titlepage}
""")

tr, fo, cc = S["translation"], S["foundations"], S["ccl"]
w(r"\begin{abstract}")
w(f"""This report documents a pure formalization: a translation into standalone Lean~4 (v4.37.1) \\cite{{Lean4}} of the articles of the Mizar Mathematical Library \\cite{{MML,Grabowski2010}} that formalize and support \\emph{{A Compendium of Continuous Lattices}} by Gierz, Hofmann, Keimel, Lawson, Mislove, and Scott \\cite{{Gierz1980}}. The translation contains no original mathematical work. It comprises 368 Mizar articles and the built-in article {tt('HIDDEN')}, giving 369 Lean files with {n(tr['lean_lines'])} lines, together with six capstone files containing {n(S['capstone_lines'])} lines. The development is built on the defined type {tt('TarskiSet')} and does not use Mathlib. It separates into a foundations and support layer (310 articles and {tt('HIDDEN')}) and a Compendium core (58 articles). Every article of the closure is translated and every Mizar-labelled item has a proved Lean counterpart, with the adaptations noted below. This coverage is distinct from fidelity to the Mizar statements: the Lean adaptation of the foundational universe axiom {tt('TARSKI:3')} is stated across Lean universes and omits the power-set witness and inaccessibility clauses of the Mizar axiom, and the derived universe theorem {tt('ZFMISC_1:112')} is adapted in the same way.

The translated articles contain {n(tr['public_theorems'])} public theorems. Their effective dependency graph has {n(E['edge_count'])} edges, and {n(E['frontier_leaf_count'])} frontier theorems together cover every public theorem. A three-level capstone pyramid combines these into 368 article capstones, 176 family capstones, and 15 domain capstones. The translated library and its capstones are fully checked by Lean and contain no {tt('sorry')}, {tt('admit')}, or custom {tt('axiom')}; their proofs use only Lean's standard axioms {tt('propext')}, {tt('Classical.choice')}, and {tt('Quot.sound')}. No counterexamples were found.

None of the original Mizar authors or the authors of the Compendium was contacted.
""")
w(r"\end{abstract}")
w(r"""
\clearpage
\tableofcontents
\clearpage
\listoffigures
\clearpage
""")

w(r"\section{Introduction}")
w(f"""The Mizar Mathematical Library (MML) contains a series of articles, principally the {tt('WAYBEL')} and {tt('YELLOW')} families, devoted to continuous lattices and related domain theory as presented in the Compendium \\cite{{Gierz1980}}. This project translates those articles and every MML article on which they depend into Lean~4. The source is Mizar {C['source']['mizar_version']} / MML {C['source']['mml_version']}, at revision {tt(C['source']['mml_revision'])}, vendored in {link(REPO+'/tree/main/vendor/mml', tt('vendor/mml'))}. The original Mizar articles are offered by the Association of Mizar Users under GPL-3.0-or-later or CC-BY-SA-3.0. The repository snapshot, including the Lean translation and the vendored Mizar articles, is released under the GNU General Public License, version 3 (GPL-3.0), which is one of those licences.

Each Mizar article corresponds to one Lean module with the same name, and the translation follows the dependency order recorded in {link(REPO+'/blob/main/mizarccl_translation_order.yaml', tt('mizarccl_translation_order.yaml'))}. The 58 core articles are the seeds of this dependency closure. The remaining 310 articles are the supporting closure. {tt('HIDDEN')}, which describes Mizar's built-in concepts, is translated as an additional foundational module.

All mathematical content belongs to the original Mizar authors and to the mathematical literature on which their articles draw. The work reported here consists solely of translating that content and organizing the resulting library. The catalog tables below give, for every article, its original title, authors, year, bibliographic citation, and a pair of links to the Mizar source and the Lean translation in the repository. No source text is reproduced in this report.
""")

w(r"\subsection{Set-theoretic foundation and translation choices}")
w(f"""Mizar treats sets as a single untyped sort. In Lean, {art('HIDDEN')} defines {tt('TarskiSet')} as the quotient of Aczel pre-sets by extensional equivalence \\cite{{Aczel1988}}, and defines membership on that quotient. {art('TARSKI')} develops Tarski--Grothendieck set theory \\cite{{Tarski1938,Tarski1939}}.

The translation uses the Lean module system throughout. Mizar's universe axiom {tt('TARSKI:3')} is represented through Lean universe polymorphism: the collection of all sets in one universe is a set in the next universe, and the lift between universes preserves and reflects equality and membership. This representation proves the containment and subset-closure clauses. Where the original development uses the power-set or inaccessibility clauses of the universe axiom, the Lean development uses alternative arguments from previously translated results, or carries the required conditions as explicit theorem assumptions. For example, the Zermelo well-ordering theorem in {art('WELLORD2')} is proved using a Hartogs bound and transfinite enumeration with choice. These adaptations preserve the translated statements of the later theorems while keeping the library free of custom axioms. The adapted {tt('TARSKI:3')} statement itself, the similarly adapted {tt('ZFMISC_1:112')}, and the laws showing that the universe lift reflects equality and preserves and reflects membership are library-level results; the Comparator configuration of the Palomar Challenge does not select them.

The root module {link(REPO+'/blob/main/MizarCCL.lean', tt('MizarCCL.lean'))} imports the complete library. The library has no external Lean package dependencies.
""")

w(r"\subsection{Extraction of metadata and references}")
loc = sum(a["compendium_page_references"] for a in C["articles"])
loc_articles = sum(bool(a["compendium_page_references"]) for a in C["articles"])
w(f"""The script {link(REPO+'/blob/main/scripts/analyze_mizarccl.py', tt('scripts/analyze_mizarccl.py'))} reads the header of every Mizar article to obtain its title, authors, and date received. The {n(tr['files'])} source files were received between {S['first_year']} and {S['last_year']}. The same script scans Mizar comments and Lean documentation for literature references and writes a deduplicated bibliography. Each original Mizar article is included as a bibliographic entry, preserving attribution to its authors.

Explicit external literature citations occur in the comments of {tt('TARSKI')} \\cite{{Tarski1938,Tarski1939}} and in the bibliography at the end of {tt('WEIERSTR')} \\cite{{Dieudonne1960,Kelley1955,Yosida1968}}. Comments in the Compendium core also refer to the Compendium by name or by page, theorem, and section; {n(loc)} page-specific comments occur in {loc_articles} core articles. The Lean documentation additionally names the Aczel construction used for sets. Editorial revision notes and dates recording the movement of material between Mizar articles are not treated as literature references.

Line counts are physical lines, including comments and blank lines. Theorem counts and dependency statistics come from the compiled library at revision {tt(T['commit'])}; the subsequent capstone addition left the translated article files unchanged.
""")

w(r"\section{Overview of the two layers}")
w(r"""\begin{table}[H]
\centering
\small
\begin{tabular}{lrrrrr}
\toprule
Layer & Lean files & Mizar lines & Lean lines & Public theorems & Frontier \\
\midrule""")
for label, d in [("Foundations and support", fo), ("Compendium core", cc)]:
    w(f"{label} & {n(d['files'])} & {n(d['mizar_lines'])} & {n(d['lean_lines'])} & {n(d['public_theorems'])} & {n(d['frontier_leaves'])} \\\\")
w(r"\midrule")
w(f"Total translation & {n(tr['files'])} & {n(tr['mizar_lines'])} & {n(tr['lean_lines'])} & {n(tr['public_theorems'])} & {n(tr['frontier_leaves'])} \\\\")
w(f"Capstone pyramid & {S['capstone_files']} & -- & {n(S['capstone_lines'])} & -- & -- \\\\")
w(r"""\bottomrule
\end{tabular}
\caption{Size of the foundations and support layer, the Compendium core, and the capstone pyramid.}
\label{tab:overview}
\end{table}
""")
le = S["lean_import_edges_by_layer"]
w(f"""The foundations layer contains {100*fo['public_theorems']/tr['public_theorems']:.1f}\\% of the public theorems, and the Compendium core contains the remaining {100*cc['public_theorems']/tr['public_theorems']:.1f}\\%. Across the translated files there are {n(S['lean_import_edges'])} direct Lean imports: {n(le.get('foundations->foundations',0))} within the foundations, {n(le.get('ccl->ccl',0))} within the Compendium core, {n(le.get('ccl->foundations',0))} from the core into the foundations, and {n(le.get('foundations->ccl',0))} from supporting articles into earlier core articles. The last group arises because the library developed chronologically, and some later general-purpose articles build on earlier continuous-lattice articles. The classification follows the seed list in the translation order, so these supporting articles remain in the foundations layer.
""")

def figure(name, caption, label, height="0.78"):
    w(rf"""\begin{{figure}}[H]
\centering
\includegraphics[width=\linewidth,height={height}\textheight,keepaspectratio]{{figures/{name}.png}}
\caption{{{caption}}}
\label{{{label}}}
\end{{figure}}
""")

figure("foundations_vs_ccl_blueprint",
       "Domain-level Lean import graph separating the foundations and support layer from the Compendium core. Cross-layer arrows show each core-to-foundation connection with at least ten imports, the strongest such connection for every core theme, and all reverse connections.",
       "fig:blueprint", "0.80")
figure("domain_import_matrix",
       "Complete matrix of Lean imports between distinct domains, aggregated from the import statements of the translated files.",
       "fig:matrix", "0.78")

w(r"\subsection{Summary by domain}")
w(r"""The foundations are organized by the mathematical domains used in the capstone pyramid. Five supporting articles on domain theory and coherent spaces share a capstone domain with the {YELLOW} family; here they are listed separately within the foundations. {TOPMETR2} is listed with metric spaces and the topology of real spaces. The Compendium core is organized by mathematical theme.
""".replace("{YELLOW}", tt("YELLOW")).replace("{TOPMETR2}", tt("TOPMETR2")))
w(r"""{\small
\begin{longtable}{>{\raggedright\arraybackslash}p{0.43\linewidth}rrrr}
\toprule
Domain & Files & Lean lines & Theorems & Frontier \\
\midrule
\endfirsthead
\toprule
Domain & Files & Lean lines & Theorems & Frontier \\
\midrule
\endhead
\bottomrule
\endfoot""")
for layer, label in [("foundations","Foundations and support"),("ccl","Compendium core")]:
    w(r"\multicolumn{5}{l}{\textbf{"+label+r"}} \\")
    for g in C["groups"]:
        if g["layer"] == layer:
            w(f"{tex(g['title'])} & {g['files']} & {n(g['lean_lines'])} & {n(g['public_theorems'])} & {n(g['frontier_leaves'])} \\\\")
    if layer == "foundations":
        w(r"\midrule")
w(r"\end{longtable}}")

DESCRIPTIONS = {
"found_Sets": "Built-in concepts, Tarski--Grothendieck set theory, Boolean operations, pairs, subsets, and families of sets.",
"found_RelationsAndFunctions": "Binary and many-argument relations, total and partial functions, equivalence relations, Cartesian products, recursive definitions, and the preliminaries of mathematical structures.",
"found_FiniteSequences": "Finite sets, finite sequences, and operations extended to finite collections.",
"found_OrdinalsAndCardinals": "Ordinal and cardinal arithmetic, well-orderings, the axiom of choice, and Tarski's classes and ranks.",
"found_LogicAndDiscreteStructures": "Formal languages and models of set theory and logic, together with trees, graphs, circuits, and other discrete structures used elsewhere in the dependency closure.",
"found_Numbers": "Natural numbers, integers, rational, real, extended real, and complex numbers, with their arithmetic and ordering.",
"found_Analysis": "Sequences, series, real and complex functions, suprema and infima, measure, and probability.",
"found_Algebra": "Groups, monoids, universal and many-sorted algebras, closure operators, and matrices.",
"found_LinearSpaces": "Vector spaces, normed, Banach, and Hilbert spaces, convexity, and Euclidean geometry.",
"found_Orders": "Orders, lattices, filters, and related algebraic structures that precede the theory of continuous lattices.",
"found_ContinuousLattices": "Supporting articles on domains of topological spaces and coherent spaces, classified outside the 58 core articles.",
"found_GeneralTopology": "Topological spaces, continuous maps, separation axioms, compactness, connectedness, and convergence.",
"found_MetricAndRealTopology": "Metric spaces, the topology of the real numbers and real spaces, and topological groups.",
"found_Categories": "Categories, functors, natural transformations, and opposite categories.",
"ccl_ordered": "Partially ordered and relational structures, directed sets, ideals, filters, bounds, products, and the way-below and auxiliary relations.",
"ccl_lattices": "Continuous, algebraic, arithmetic, distributive, and meet-continuous lattices, including prime elements, closure operators, quotients, and free continuous lattices.",
"ccl_topologies": "The Scott and Lawson topologies, convergence, sober and Baire spaces, and topologies consistent with an ordering.",
"ccl_injective": "Injective topological spaces, retracts, and the relationship between continuous lattices and topological spaces.",
"ccl_functions": "Scott-continuous functions and spaces of maps preserving directed suprema.",
"ccl_duality": "Galois connections, categorical constructions, duality, and morphisms into chains.",
"ccl_compactness": "Weights of continuous lattices, characterizations of compactness, Tychonoff's theorem, and compactness of the lim-inf topology.",
}

def catalog(layer):
    for g in C["groups"]:
        if g["layer"] != layer:
            continue
        w(r"\subsection{" + tex(g["title"]) + "}")
        w(r"\label{sec:" + g["key"] + "}")
        w(DESCRIPTIONS[g["key"]] + f" This group contains {g['files']} Lean files, {n(g['lean_lines'])} lines, and {n(g['public_theorems'])} public theorems, of which {n(g['frontier_leaves'])} are frontier theorems.\n")
        w(r"""{\small
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.12}
\begin{longtable}{>{\raggedright\arraybackslash}p{0.105\linewidth}>{\raggedright\arraybackslash}p{0.425\linewidth}>{\raggedright\arraybackslash}p{0.125\linewidth}rrr}
\toprule
Article & Title and original authors & Sources & Lines & Thms. & Front. \\
\midrule
\endfirsthead
\toprule
Article & Title and original authors & Sources & Lines & Thms. & Front. \\
\midrule
\endhead
\bottomrule
\endfoot""")
        for name in g["articles"]:
            a = A[name]
            authors = ", ".join(a["authors"])
            desc = tex(a["title"]) + r" \cite{" + a["citation"] + r"}. \newline {\footnotesize " + tex(authors) + f", {a['year']}" + "}"
            extra = [r for r in a["references"]]
            if extra:
                desc += r" {\footnotesize Literature: \cite{" + ",".join(extra) + "}}"
            w(f"{tt(name)} & {desc} & {pair(name)} & {n(a['lean_lines'])} & {n(a['public_theorems'])} & {n(a['frontier_leaves'])}" + ' \\\\[3pt]')
        w(r"\end{longtable}}")

w(r"\section{Foundations and support}")
w(f"""This layer consists of the 310 supporting Mizar articles and {tt('HIDDEN')}. Within each domain, articles are listed in translation order. The numerical columns give Lean lines, public theorems, and effective frontier theorems.
""")
catalog("foundations")

w(r"\section{Compendium of Continuous Lattices core}")
w(r"""The core consists of the 36 {WAYBEL} articles and the 22 {YELLOW} articles selected as the seeds of the translation. These articles formalize the theory of continuous lattices and its topological and categorical aspects \cite{Gierz1980}. The thematic grouping below is used only to organize this report.
""".replace("{WAYBEL}", tt("WAYBEL")).replace("{YELLOW}", tt("YELLOW")))
catalog("ccl")

w(r"\section{Theorem dependency graph}")
w(f"""The theorem dependency graph has one node for each of the {n(E['node_count'])} public theorems in the 369 translated files. An edge runs from a theorem to a theorem on which it depends. The direct graph records immediate references between public theorems. The effective graph also follows paths through definitions and private or compiler-generated auxiliary declarations. The analysis closes through {n(T['excluded_theorems']['total_excluded'])} private or auxiliary theorems; the library additionally contains {n(T['non_theorem_constants'])} non-theorem constants.

A frontier theorem is one that no other public theorem uses. Collectively, the frontier theorems cover all {n(T['frontier_covered_nodes'])} public theorems. Both graphs are acyclic.
""")
w(r"""\begin{table}[H]
\centering
\small
\begin{tabular}{lrr}
\toprule
Statistic & Effective graph & Direct graph \\
\midrule""")
rows = [
("Public theorems","node_count"),
("Dependency edges","edge_count"),
("Mean dependencies per theorem","avg_deps"),
("Weakly connected components","wcc_count"),
("Largest weakly connected component","largest_wcc"),
("Isolated theorems","isolated_count"),
("Frontier theorems","frontier_leaf_count"),
("Maximum depth (edges)","max_depth_edges"),
]
for label,k in rows:
    vals=[]
    for d in (E,D):
        v=d[k]
        vals.append(f"{v:.2f}" if isinstance(v,float) else n(v))
    w(f"{label} & {vals[0]} & {vals[1]} \\\\")
w(r"""\bottomrule
\end{tabular}
\caption{Statistics of the effective and direct theorem dependency graphs.}
\label{tab:graph}
\end{table}
""")
w(f"""The effective graph is almost entirely connected: one component contains {n(E['largest_wcc'])} theorems, and the only isolated theorem is {tt(T['isolated_nodes'][0]['name'])} in {tt('HIDDEN')}. A longest effective chain ends at {tt(E['max_depth_node'])} and has {E['max_depth_edges']} edges; a longest direct chain ends at {tt(D['max_depth_node'])} and has {D['max_depth_edges']} edges.

Of the {n(E['frontier_leaf_count'])} effective frontier theorems ({100*E['frontier_leaf_count']/E['node_count']:.2f}\\% of all public theorems), {n(T['frontier_by_role']['used'])} belong to supporting articles, {n(T['frontier_by_role']['foundation_other'])} to {tt('HIDDEN')}, and {n(T['frontier_by_role']['palomar_seed'])} to the Compendium core.
""")
figure("theorem_depgraph_stats",
       "Public theorems, Lean lines, and the proportion of frontier theorems in each domain, with foundations and the Compendium core distinguished by color.",
       "fig:stats", "0.78")

w(r"\subsection{Composition of the frontier}")
w(r"""\begin{table}[H]
\centering
\small
\begin{tabular}{lr}
\toprule
Kind of frontier theorem & Count \\
\midrule""")
kinds=[("thN","Numbered Mizar theorems"),("other_helper","Auxiliary and named theorems"),
       ("defN","Definitional theorems"),("registration_or_cluster","Registrations and clusters"),
       ("lmN","Mizar lemmas"),("schN","Schemes")]
for k,label in kinds:
    w(f"{label} & {n(T['frontier_by_kind'][k])} \\\\")
w(f"\\midrule\nTotal & {n(E['frontier_leaf_count'])} \\\\")
w(r"""\bottomrule
\end{tabular}
\caption{Effective frontier theorems classified by their Lean names.}
\end{table}
""")

w(r"\subsection{Theorems of highest degree}")
w(r"""Out-degree is the number of theorems on which a theorem depends. In-degree is the number of theorems that depend on it. Table~\ref{tab:degrees} lists the ten highest-degree theorems in each direction for the effective graph, and Table~\ref{tab:directdegrees} gives the corresponding results for the direct graph.
""")
for key,label,caption in [
    ("effective","tab:degrees","Highest out-degrees and in-degrees in the effective theorem graph."),
    ("direct","tab:directdegrees","Highest out-degrees and in-degrees in the direct theorem graph.")]:
    w(r"""\begin{table}[H]
\centering
\footnotesize
\setlength{\tabcolsep}{4pt}
\begin{tabular}{lr@{\hspace{1.2em}}lr}
\toprule
Theorem & Out-degree & Theorem & In-degree \\
\midrule""")
    for i in range(10):
        o=T["top_degrees"][key]["out"][i]
        inc=T["top_degrees"][key]["in"][i]
        def linked(x):
            a=x["module"].split(".")[-1]
            return link(A[a]["lean_url"],tt(x["name"]))
        w(f"{linked(o)} & {n(o['degree'])} & {linked(inc)} & {n(inc['degree'])} \\\\")
    w(r"\bottomrule")
    w(r"\end{tabular}")
    w(r"\caption{"+caption+"}")
    w(r"\label{"+label+"}")
    w(r"\end{table}")

w(r"\section{Capstone pyramid}")
w(f"""The capstone pyramid packages the frontier into successively larger conjunctions. At the first level, each of the 368 translated files that has frontier theorems contributes one article capstone, including {tt('HIDDEN')}. {tt('TOPMETR2')} has no frontier theorems of its own, because its public theorems are used by other theorems; its results are therefore covered through those theorems. The second level combines articles into 176 families, and the third combines families into 15 mathematical domains. The 15 domain capstones together cover all {n(tr['public_theorems'])} public theorems.
""")
figure("capstone_pyramid",
       "Aggregation of the public theorems into frontier theorems and the three levels of capstone theorems.",
       "fig:pyramid","0.65")

w(r"""\begin{table}[H]
\centering
\small
\begin{tabular}{llrr}
\toprule
Mathematical content & Lean file & Level & Lines \\
\midrule""")
cap_titles = {
"Articles1":"Article capstones, first part",
"Articles2":"Article capstones, second part",
"Articles3":"Article capstones, third part",
"Articles4":"Article capstones, fourth part",
"Families":"Article-family capstones",
"Domains":"Mathematical-domain capstones",
}
for f in C["capstones"]["files"]:
    stem=Path(f["file"]).stem
    w(f"{cap_titles[stem]} & {link(f['url'],tt(Path(f['file']).name))} & {f['level']} & {n(f['lines'])} \\\\")
w(f"\\midrule\nTotal & & & {n(S['capstone_lines'])} \\\\")
w(r"""\bottomrule
\end{tabular}
\caption{Files of the capstone pyramid.}
\end{table}
""")
w(r"""The capstone domains group related article families and therefore differ slightly from the two-layer classification of this report: the continuous-lattices domain capstone includes the five supporting articles separated out above.

{\small
\begin{longtable}{>{\raggedright\arraybackslash}p{0.58\linewidth}rr}
\toprule
Domain capstone & Family capstones & Article capstones \\
\midrule
\endfirsthead
\toprule
Domain capstone & Family capstones & Article capstones \\
\midrule
\endhead
\bottomrule
\endfoot""")
for d in C["capstone_domains"]:
    w(f"{tex(d['title'])} & {len(d['families'])} & {len(d['articles'])} \\\\")
w(r"""\midrule
Total & 176 & 368 \\
\end{longtable}}
""")

w("\\section{Palomar Challenge}")
_chal_bytes = (ROOT / "Challenge.lean").read_bytes()
_chal_lines = len(_chal_bytes.decode("utf-8").splitlines())
w("The Palomar submission presents a curated sample of eight theorems on continuous lattices in " + tt("Challenge.lean") + ". Palomar requires this file to be standalone, with no imports of project modules, and limits it to fewer than 1,000 lines and fewer than 100 KiB. The full capstone statements and their definitions exceed those limits. The Challenge uses only Lean core and contains " + str(_chal_lines) + " lines (" + f"{len(_chal_bytes)/1024:.1f}" + " KiB). All of its definitions are concrete, and its statements retain the explicit hypotheses of the library, including Tarski-class hypotheses. Table~\\ref{tab:palomar} lists the eight theorems and the number of public theorems reached by each proof.\n")
w("Four of the eight statements carry a Tarski-class existence hypothesis. The Lawson Hausdorff theorem " + tt("WAYBEL19.Lawson_isHausdorff") + ", the theorem " + tt("WAYBEL14.th32") + " that a continuous complete Scott lattice is compact, locally compact, sober and Baire, and the theorem " + tt("WAYBEL25.th38") + " that every injective T0 space is compact, locally compact and sober, each assume that some Tarski class contains the transitive closure of the carrier of the structure in question. The function-space theorem " + tt("WAYBEL27.th43") + " assumes that some Tarski class contains the transitive closure of the source carrier, the carrier of the domain of the maps. The other four theorems, " + tt("WAYBEL29.reg_Omega_injective_Scott") + ", " + tt("WAYBEL29.reg_Scott_injective_T0") + ", " + tt("WAYBEL_4.th52") + " and " + tt("WAYBEL15.th29") + ", have no Tarski-class hypothesis. The function-space theorem states that the pointwise-ordered space of directed-suprema-preserving maps between continuous complete lattices is continuous.\n")
w("{\\small\n\\begin{longtable}{>{\\raggedright\\arraybackslash}p{0.335\\linewidth}>{\\raggedright\\arraybackslash}p{0.21\\linewidth}>{\\raggedright\\arraybackslash}p{0.27\\linewidth}r}\n\\toprule\nDeclaration & Mizar source & Compendium & Coverage \\\\\n\\midrule\n\\endhead")
w(tt("WAYBEL29.reg_Omega_injective_Scott") + " & " + tex("WAYBEL29 and WAYBEL25:37") + " & " + tex("Theorem 3.8(ii, part b), p.") + "~" + tex("124") + " & " + n(701) + " \\\\")
w(tt("WAYBEL29.reg_Scott_injective_T0") + " & " + tex("WAYBEL29 and WAYBEL25:12") + " & " + tex("Theorem 3.8(i, part a), p.") + "~" + tex("124") + " & " + n(217) + " \\\\")
w(tt("WAYBEL25.th38") + " & " + tex("WAYBEL25:38") + " & " + tex("--") + " & " + n(1083) + " \\\\")
w(tt("WAYBEL14.th32") + " & " + tex("WAYBEL14:32") + " & " + tex("Corollary II-1.13, p.") + "~" + tex("106") + " & " + n(746) + " \\\\")
w(tt("WAYBEL19.Lawson_isHausdorff") + " & " + tex("WAYBEL19 reg.") + " & " + tex("Theorem 1.10, p.") + "~" + tex("146") + " & " + n(592) + " \\\\")
w(tt("WAYBEL27.th43") + " & " + tex("WAYBEL27:43") + " & " + tex("Theorem 2.8, p.") + "~" + tex("116") + " & " + n(1155) + " \\\\")
w(tt("WAYBEL_4.th52") + " & " + tex("WAYBEL_4:52") + " & " + tex("--") + " & " + n(160) + " \\\\")
w(tt("WAYBEL15.th29") + " & " + tex("WAYBEL15:29") + " & " + tex("Theorem 4.18 (2) and (4)") + " & " + n(812) + " \\\\")
w("\\bottomrule\n\\caption{Curated theorems in the Palomar Challenge.}\n\\label{tab:palomar}\n\\end{longtable}}\n")
w("Together, the eight theorems reach 1,547 of 27,050 user-declared public theorems (5.72\\%) in the theorem-level proof dependency graph. The 15 domain capstones cover all 27,050 theorems in the library build; continuous integration builds these capstones and checks that they use only " + tt("propext") + ", " + tt("Classical.choice") + " and " + tt("Quot.sound") + ". The Comparator configuration also lists 20 supporting theorems used by the inlined definitions. Comparator ignores proof bodies only for theorems listed in " + tt("theorem_names") + "; listing these supporting theorems therefore allows the Challenge to omit their proofs, while Comparator still checks that " + tt("Solution.lean") + " proves the same statements.\n")
w("\\begin{sloppypar}\nThese 20 supporting theorems are the foundational declarations checked by this configuration: " + ", ".join(tt(x) for x in ["PreSet.equiv_refl", "PreSet.equiv_symm", "PreSet.equiv_trans", "TarskiSet.sound", "TARSKI.singletonPre_equiv", "TARSKI.upairPre_equiv", "TARSKI.unionPre_equiv", "XBOOLE_0.sch_separation", "XBOOLE_0.empty_exists", "XBOOLE_0.def4", "ZFMISC_1.boolPre_equiv", "RELAT_1.sch_RelExistence", "RELAT_1.dom_iff", "FUNCT_1.sch_Lambda", "ORDINAL1.sch_OrdinalMin", "ORDINAL1.omega_hex", "CARD_1.card_exists", "AXIOMS.sep_iff", "CLASSES1.sep_exists", "CLASSES1.tcSeq_exists"]) + ".\n\\end{sloppypar}\n")

w(r"\section{Conclusion}")
w(f"""The MizarCCL library provides a Lean~4 translation of the 368 Mizar articles in the dependency closure of the Compendium of Continuous Lattices, together with {tt('HIDDEN')}. Its foundations and support layer and its Compendium core are linked article by article to the original Mizar sources, and its capstone pyramid collects the translated results into 15 domain theorems. The mathematical results are those of the original Mizar articles and the Compendium; this work is a formalization of that existing body of mathematics.
""")
w(r"""\clearpage
\section{References}
{\footnotesize
\bibliographystyle{plainnat}
\bibliography{references}
}
\end{document}
""")

def main():
    import re
    # Uncaptioned catalog tables should not create gaps in numbered table captions.
    text = "\n".join(out)
    text = re.sub(r"\\begin\{longtable\}(.*?)\\end\{longtable\}",
                  lambda m: "\\setcounter{savedtable}{\\value{table}}\n" + m.group(0) +
                            "\n\\setcounter{table}{\\value{savedtable}}",
                  text, flags=re.S)
    out[:] = [text]

    p=ROOT/"report"/"MizarCCL.tex"
    p.write_text("\n".join(out),encoding="utf-8")
    if "--no-compile" in sys.argv:
        return
    cmds=[["pdflatex","-interaction=nonstopmode","-halt-on-error","MizarCCL.tex"],
          ["bibtex","MizarCCL"],
          ["pdflatex","-interaction=nonstopmode","-halt-on-error","MizarCCL.tex"],
          ["pdflatex","-interaction=nonstopmode","-halt-on-error","MizarCCL.tex"],
          ["pdflatex","-interaction=nonstopmode","-halt-on-error","MizarCCL.tex"]]
    for cmd in cmds:
        r=subprocess.run(cmd,cwd=p.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if r.returncode:
            print(r.stdout[-6000:])
            raise SystemExit(r.returncode)
    shutil.copy2(p.with_suffix(".pdf"),ROOT/"MizarCCL.pdf")
    print(ROOT/"MizarCCL.pdf")

if __name__=="__main__":
    main()
