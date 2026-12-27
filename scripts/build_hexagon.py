#!/usr/bin/env python3
"""Build the flat Hexagon source package for the MizarCCL formalization report.

Usage: python3 scripts/build_hexagon.py [--verify]
"""
import argparse
import re
import subprocess
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPORT = ROOT / "report"
OUT = ROOT / "mizarccl-hexagon.zip"


def build():
    text = (REPORT / "MizarCCL.tex").read_text(encoding="utf-8")
    files = {}

    def flatten(m):
        name = Path(m.group(2)).name
        data = (REPORT / m.group(2)).read_bytes()
        if name in files and files[name] != data:
            raise SystemExit(f"Conflicting figure name: {name}")
        files[name] = data
        return m.group(1) + name + "}"

    text = re.sub(r"(\\includegraphics(?:\[[^\]]*\])?\{)([^}]+\.png)\}", flatten, text)
    for bad in (r"\input{", r"\include{", r"\lstinputlisting", "figures/"):
        if bad in text:
            raise SystemExit(f"Unresolved external reference in report: {bad}")

    bib = (REPORT / "references.bib").read_text(encoding="utf-8")
    entries = re.split(r"(?m)(?=^@)", bib)
    cited = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text):
        cited.update(k.strip() for k in m.group(1).split(","))
    kept = []
    keys = set()
    for entry in entries:
        if not entry.strip():
            continue
        key = re.match(r"@\w+\{([^,]+),", entry).group(1)
        if key in cited:
            kept.append(entry.strip())
            keys.add(key)
    if cited - keys:
        raise SystemExit(f"Missing bibliography entries: {sorted(cited-keys)}")

    files["MizarCCL.tex"] = text.encode("utf-8")
    files["references.bib"] = ("\n\n".join(kept) + "\n").encode("utf-8")
    if len(files) > 99:
        raise SystemExit("Hexagon package exceeds 99 files")
    for name, data in files.items():
        if not data or len(data) > 4 * 1024 * 1024:
            raise SystemExit(f"Empty or oversized package file: {name}")
        if "/" in name or Path(name).suffix not in (".tex", ".png", ".bib"):
            raise SystemExit(f"Unexpected package file: {name}")

    with zipfile.ZipFile(OUT, "w", zipfile.ZIP_DEFLATED) as z:
        for name in sorted(files):
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 27, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, files[name])
    print(f"Wrote {OUT.name} ({OUT.stat().st_size} bytes)")
    for name in sorted(files):
        print(f"  {name}")


def verify():
    with tempfile.TemporaryDirectory(prefix="mizarccl-hexagon-", dir="/tmp") as td:
        d = Path(td)
        with zipfile.ZipFile(OUT) as z:
            if z.testzip() is not None:
                raise SystemExit("Corrupt zip archive")
            z.extractall(d)
        latex = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "MizarCCL.tex"]
        for cmd in (latex, ["bibtex", "MizarCCL"], latex, latex, latex):
            r = subprocess.run(cmd, cwd=d, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            if r.returncode:
                print(r.stdout[-6000:])
                raise SystemExit(r.returncode)
        log = (d / "MizarCCL.log").read_text(errors="replace")
        problems = [l for l in log.splitlines()
                    if re.search(r"undefined|multiply defined|Rerun to get|LaTeX Error|^!", l, re.I)]
        if problems:
            raise SystemExit("\n".join(problems))
        info = subprocess.check_output(["pdfinfo", str(d / "MizarCCL.pdf")], text=True)
        pages = next(l.split(":", 1)[1].strip() for l in info.splitlines() if l.startswith("Pages:"))
        print(f"Standalone compilation succeeded: {pages} pages, no undefined citations or references.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify", action="store_true", help="compile the archive in a temporary directory")
    args = ap.parse_args()
    build()
    if args.verify:
        verify()
