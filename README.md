[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/MizarCCL/build.yml?label=Lean%204)](https://github.com/catskillsresearch/MizarCCL/actions/workflows/build.yml)

# MizarCCL

Lean 4 translation of the Mizar articles needed for the YELLOW* /
WAYBEL* family (continuous lattices / Way-below / Tychonoff). All 368
articles of this dependency closure are translated, and every
Mizar-labelled item of each article is proved. This coverage is
distinct from fidelity to the Mizar statements: the Lean adaptation of
the foundational universe axiom `TARSKI:3` is stated across Lean
universes and omits the power-set witness and inaccessibility clauses
of the Mizar axiom, and `ZFMISC_1:112` is adapted in the same way.
Later theorems whose Mizar proofs used those clauses, such as Zermelo's
well-ordering theorem, keep their Mizar statements and are proved by
alternative arguments. See `PROVENANCE.md` and `formalization.yaml`.
The used-module slice of Mizar 7.13.01 / MML 4.181.1147 is vendored as
ordinary files (no git submodule).

This is **not** the earlier idiomatic Mathlib paraphrase of `YELLOW_17`.
That Palomar extract is abandoned: translating the article as part of
this development means translating it together with its `environ`
dependency graph, not a headline file in isolation.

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
| `WAYBEL25.th38` | Every injective T0 space is compact, locally compact, and sober. Hypothesis: some Tarski class contains the transitive closure of the carrier of the space | — | 1,083 |
| `WAYBEL14.th32` | A continuous complete Scott lattice is compact, locally compact, sober, and Baire. Hypothesis: some Tarski class contains the transitive closure of the carrier | Corollary II-1.13, p. 106 | 746 |
| `WAYBEL19.Lawson_isHausdorff` | The Lawson topology on a continuous complete lattice is Hausdorff. Hypothesis: some Tarski class contains the transitive closure of the carrier | Theorem 1.10, p. 146 | 592 |
| `WAYBEL27.th43` | The pointwise-ordered space of directed-suprema-preserving maps between continuous complete lattices is continuous. Hypothesis: some Tarski class contains the transitive closure of the source carrier | Theorem 2.8, p. 116 | 1,155 |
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

### Supporting theorems

An Aczel pre-set is a rooted tree representing a set; extensional equivalence
identifies two pre-sets when they describe the same set. These 20 theorems
justify the definitions in the Challenge. `status.main_results` in
`formalization.yaml` lists only the eight headline theorems.

| Supporting theorem | Meaning |
| --- | --- |
| `PreSet.equiv_refl` | Every Aczel pre-set is extensionally equivalent to itself. |
| `PreSet.equiv_symm` | If a pre-set `x` is extensionally equivalent to `y`, then `y` is extensionally equivalent to `x`. |
| `PreSet.equiv_trans` | If pre-sets `x` and `y` are extensionally equivalent and `y` and `z` are extensionally equivalent, then `x` and `z` are extensionally equivalent. |
| `TarskiSet.sound` | Extensionally equivalent pre-sets represent the same set. |
| `TARSKI.singletonPre_equiv` | The singletons formed from extensionally equivalent pre-sets are extensionally equivalent. |
| `TARSKI.upairPre_equiv` | Replacing either pre-set in an unordered pair by an extensionally equivalent pre-set gives an extensionally equivalent unordered pair. |
| `TARSKI.unionPre_equiv` | The unions of extensionally equivalent pre-sets are extensionally equivalent. |
| `XBOOLE_0.sch_separation` | For any set `A` and property `P`, there is a set whose elements are exactly the elements of `A` satisfying `P`. |
| `XBOOLE_0.empty_exists` | There exists a set with no elements. |
| `XBOOLE_0.def4` | An element belongs to the intersection of `X` and `Y` if and only if it belongs to both `X` and `Y`. |
| `ZFMISC_1.boolPre_equiv` | The power sets of extensionally equivalent pre-sets are extensionally equivalent. |
| `RELAT_1.sch_RelExistence` | For any sets `A` and `B` and condition `P`, there is a relation consisting exactly of the ordered pairs whose first component is in `A`, whose second component is in `B`, and which satisfy `P`. |
| `RELAT_1.dom_iff` | An element `x` is in the domain of `R` if and only if some ordered pair starting with `x` belongs to `R`. |
| `FUNCT_1.sch_Lambda` | For any set `A` and rule `F` assigning a set to each set, there is a function with domain `A` that sends each element `x` of `A` to `F x`. |
| `ORDINAL1.sch_OrdinalMin` | If some ordinal satisfies a property `P`, there is a least such ordinal, contained in every ordinal satisfying `P`. |
| `ORDINAL1.omega_hex` | There exists a limit ordinal that contains the empty set. |
| `CARD_1.card_exists` | For every set `X`, there is a cardinal with a one-to-one correspondence between its elements and those of `X`. |
| `AXIOMS.sep_iff` | An element belongs to the separated subset chosen from `A` and `P` if and only if it belongs to `A` and satisfies `P`. |
| `CLASSES1.sep_exists` | For any set `X` and property `P`, the set of elements of `X` satisfying `P` exists; this constructs the separated subsets used to define classes. |
| `CLASSES1.tcSeq_exists` | For every set `X`, there is a sequence indexed by the natural numbers that starts at `X` and whose next term is the union of the previous term. |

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

This repository snapshot, including the Lean package (`MizarCCL/`,
Challenge, Solution) and the vendored Mizar articles, is released under
the **GNU General Public License, version 3** (`GPL-3.0`). See
`LICENSE`.

The vendored Mizar articles in `vendor/mml/` and the concatenated copy
`waybel_yellow.miz` are © Association of Mizar Users, which offers them
under **GPL-3.0-or-later** or **CC-BY-SA-3.0** (`doc/COPYING.*` and the
notices in each `.miz` file). GPL version 3 is one of those licences.
The PalomarPolicy snapshot in `vendor/palomar-policy/` is dedicated to
the public domain under CC0 1.0.
