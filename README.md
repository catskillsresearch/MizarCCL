[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/MizarCCL/build.yml?label=Lean%204)](https://github.com/catskillsresearch/MizarCCL/actions/workflows/build.yml)

# MizarCCL

1–1 Lean 4 translation of the Mizar articles needed for the YELLOW* /
WAYBEL* family (continuous lattices / Way-below / Tychonoff). The
used-module slice of Mizar 7.13.01 / MML 4.181.1147 is vendored as
ordinary files (no git submodule).

This is **not** the earlier idiomatic Mathlib paraphrase of `YELLOW_17`.
That Palomar extract is abandoned: a faithful translation needs the
`environ` graph, not a headline file in isolation.

## Repository

- GitHub: https://github.com/catskillsresearch/MizarCCL
- Mizar pin: `047822c4d814630b28eec8ca6b455e9eb912d5ff`
  (Mizar 7.13.01 / MML 4.181.1147), in `vendor/MML_PIN`.
  Palomar vendors `hidden.miz` plus the 368-article used queue as
  ordinary files under `vendor/mml/` (no git submodule).
  See `vendor/README.md`.
- Translation queue: `mizarccl_translation_order.yaml`
  (368 used articles, least-dependent first; 58 YELLOW*/WAYBEL* seeds).
- Environ graph: `waybel_yellow_dependencies.yaml`
- Lean package: `MizarCCL` (`MizarCCL.lean` imports every translated
  article; first: `MizarCCL/TARSKI.lean`)

## Palomar Challenge

The Palomar Challenge in `Challenge.lean`, with proofs supplied by
`Solution.lean` and compared through `comparator.json`, is a curated
sample of eight theorems on continuous lattices. Palomar requires the
Challenge to be standalone (it cannot import project modules), shorter
than 1,000 lines, and smaller than 100 KiB; the full capstone statements
and their definitions exceed those limits. `Challenge.lean` uses only
Lean core, inlines every definition, and has no definition holes.

| Declaration | Result | Compendium reference | Proof coverage |
| --- | --- | --- | ---: |
| `WAYBEL29.reg_Omega_injective_Scott` | The specialization order of an injective T0 space carries the Scott topology | Theorem 3.8(ii, part b), p. 124 | 701 |
| `WAYBEL29.reg_Scott_injective_T0` | A complete continuous lattice with the Scott topology is injective and T0 | Theorem 3.8(i, part a), p. 124 | 217 |
| `WAYBEL25.th38` | Every injective T0 space is compact, locally compact, and sober | — | 1,083 |
| `WAYBEL14.th32` | A continuous complete Scott lattice is compact, locally compact, sober, and Baire | Corollary II-1.13, p. 106 | 746 |
| `WAYBEL19.Lawson_isHausdorff` | The Lawson topology on a continuous complete lattice is Hausdorff | Theorem 1.10, p. 146 | 592 |
| `WAYBEL27.th43` | Directed-suprema-preserving maps between continuous complete lattices form a continuous lattice | Theorem 2.8, p. 116 | 1,155 |
| `WAYBEL_4.th52` | Interpolation for the way-below relation | — | 160 |
| `WAYBEL15.th29` | A Boolean lattice is arithmetic iff it is continuous | Theorem 4.18 (2) ↔ (4) | 812 |

Together, these eight theorems reach **1,547 of 27,050** user-declared
public theorems (5.72%) in the theorem-level proof dependency graph.
The **15 domain capstones** in `MizarCCL/Capstone/Domains.lean` cover
**all 27,050 theorems** in the library build. CI builds those capstones
and audits their axioms:

```bash
lake build MizarCCL.Capstone.Domains
python3 scripts/audit_capstones.py
```

`comparator.json` also lists 20 supporting theorems used by the inlined
definitions. Comparator compares only the statements of listed theorems;
for unlisted theorems it also compares their proofs and follows those
proofs' dependencies. Listing the supporting theorems lets Challenge omit
their proofs while still checking their statements against the library
proofs in Solution.

Packaging rules and workflow: `docs/PALOMAR_EDITORIAL_AUDIT.md`.

## Setup

Same layout as sibling Palomar repos (`scott1982`, etc.): `lean-toolchain` pins
**v4.37.1** (shared elan cache under `~/.elan/toolchains/`), and `lakefile.toml`
defines the Lake package. Open this repository root in Cursor/VS Code — the
folder that contains `Challenge.lean` and `lean-toolchain`, not the inner
`MizarCCL/` library directory.

```bash
lake build
```

Optional full MML clone for regenerating the queue (gitignored):

```bash
git clone https://github.com/MizarSystem/MML.git vendor/MML
git -C vendor/MML checkout "$(cat vendor/MML_PIN)"
```

Rebuild the used-module queue:

```bash
python3 scripts/mizarccl_translation_order.py
```

## Palomar preflight

Mechanical Comparator checks plus **Cursor SDK editorial audit** using
vendored [PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy)
prompts. See `docs/PALOMAR_EDITORIAL_AUDIT.md`.

```bash
# CI / translation (no API key):
bash scripts/palomar_preflight.sh --mechanical-only

# Full gate (CURSOR_API_KEY or ../tokens_ssto.yaml):
bash scripts/palomar_preflight.sh
```

Substantive editorial passes use **`gpt-5.6-sol`**; classification/metadata use
**`composer-2.5`**. Policy sync auto-updates `vendor/palomar-policy/` from upstream.
The curated Challenge presents the eight continuous-lattice theorems listed above.

## License

The Lean package (`MizarCCL/`, Challenge, Solution) is **Apache-2.0**,
same as `scott_models`. See `LICENSE`.

Vendored Mizar articles in `vendor/mml/` remain © Association of
Mizar Users under **GPL-3.0-or-later** or **CC-BY-SA-3.0**
(`doc/COPYING.*` and the notices in each `.miz` file).
