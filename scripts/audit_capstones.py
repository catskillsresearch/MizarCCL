#!/usr/bin/env python3
"""Build the 15 domain capstones and check that they use only standard axioms."""
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
for cmd in (
    ["lake", "build", "MizarCCL.Capstone.Domains"],
    ["lake", "env", "lean", "scripts/AuditCapstones.lean"],
):
    result = subprocess.run(cmd, cwd=root)
    if result.returncode:
        sys.exit(result.returncode)
