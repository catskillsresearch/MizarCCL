# Handoff — MizarCCL

1–1 Lean 4 translation of the Mizar articles used by the YELLOW* /
WAYBEL* family. GitHub: `catskillsresearch/MizarCCL`. Vendored Mizar:
`vendor/MML`. Queue: `mizarccl_translation_order.yaml`.

The earlier idiomatic `YELLOW_17` Palomar extract (Mathlib Tychonoff)
is abandoned. Do not submit that kit.

## Resume Protocol (read this first)

1. Read this `HANDOFF.md`.
2. Confirm `vendor/MML_PIN` is `047822c4d814630b28eec8ca6b455e9eb912d5ff`
   and `vendor/mml/` has `hidden.miz` plus the 368 queue articles.
   There is no git submodule. An optional full clone may live at
   gitignored `vendor/MML`.
3. Read `vendor/README.md` and `mizarccl_translation_order.yaml`.
4. Translate the next unused article in `translation_order` 1–1
   (not Mathlib-paraphrase). See **Palomar submission policy** below;
   do not expand Challenge/Solution per article during translation.
5. `Challenge.lean` / `Solution.lean` / `comparator.json` are an interim
   TARSKI scaffold for local Comparator discipline only. The old
   YELLOW_17 extract is gone; do not restore it.
6. Palomar editorial audit: `docs/PALOMAR_EDITORIAL_AUDIT.md`.
   Vendored policy under `vendor/palomar-policy/`; full preflight uses
   `gpt-5.6-sol`. CI runs `--mechanical-only` until capstones exist.

## Palomar submission policy

**Defer Palomar registry validation/submission** until the full
used-module queue is translated:

- All **368** articles in `mizarccl_translation_order.yaml` have 1–1
  Lean modules under `MizarCCL/`, are imported from `MizarCCL.lean`,
  and `lake build` is green with zero `sorry` in `MizarCCL/`.

**At submission time**, Comparator compares **one capstone theorem per
seed** — the biggest or most representative headline from each of the
**58** YELLOW*/WAYBEL* seed files listed as `palomar_seeds` in the queue
YAML (`yellow_*.miz` / `waybel_*.miz`). Not every theorem in those
files, and not per-prefix Palomar kits along the way.

**Until then:**

- Continue sequential 1–1 article translation only.
- Treat Challenge/Solution/comparator as an experimental local
  Comparator/editorial-audit surface. They may contain any translated
  results useful for testing Palomar relevance feedback and may be
  expanded or replaced before the queue is complete.
- Do **not** treat `scripts/palomar_preflight.sh` green as “submit now.”
- Finishing a queue article does **not** require updating Challenge,
  Solution, or `comparator.json`; changing them for experiments is
  nevertheless allowed.
- **Default preflight during translation:** `--mechanical-only` only.
  Full editorial audit (~six LLM calls, ~$1–1.50) is for capstone-kit
  dry-runs, not routine queue progress.
- **Capstone packaging** (when Comparator files change toward submission):
  pin every material Challenge dependency in `definition_names`; keep
  `formalization.yaml` aligned with `comparator.json`; add `sources:`
  for each compared result group. See `docs/PALOMAR_EDITORIAL_AUDIT.md`
  → Capstone kit checklist. Deterministic checks:
  `scripts/palomar_editorial_checks.py`.
- **Do not expect infrastructure theorems to pass notability.** Queue
  articles through SETWISEO are library-building on the path to YELLOW*/
  WAYBEL*; Palomar indexes seed headline results, not cumulative progress.

## Current status (2026-08-31)

- Repo renamed: `catskillsresearch/yellow17` →
  `catskillsresearch/MizarCCL` (via a brief `LeanMizar` name).
- Used Mizar slice (no submodule): `vendor/mml/` has `hidden.miz`
  plus the 368 queue articles at pin
  `047822c4d814630b28eec8ca6b455e9eb912d5ff` (`vendor/MML_PIN`).
- Used-module queue: **368** articles (58 YELLOW*/WAYBEL* seeds).
  First: `TARSKI`. First seed: `YELLOW_0` (index 232). `YELLOW17` is
  index 362. Last: `WAYBEL35`. Same closure is in
  `waybel_yellow_dependencies.yaml` (10280 direct environ edges).
- 1–1 Lean package `MizarCCL` started. `lake build` default is
  `MizarCCL` (no Mathlib). Root `MizarCCL.lean` imports translated
  articles. First article: `TARSKI` (`MizarCCL/TARSKI.lean`), with
  `HIDDEN` defining `TarskiSet` (Aczel quotient; no `axiom`/`sorry`).
  Next unused: `CLASSES1` (sequential; `PARTFUN2` at index 38 is already done). `SETWISEO`, `ORDERS_1`, `ORDINAL2` /
  `ORDINAL3`, `FINSET_1` / `FINSUB_1`, `WELLSET1`, and `PARTFUN2` are
  done, as are `MULTOP_1` / `FUNCT_4` / `FUNCT_3` / `SYSREL` /
  `FUNCOP_1`.
  Palomar Challenge/Solution/comparator: experimental local audit surface,
  currently 15 compared theorems and 7 definitions: the TARSKI scaffold
  plus `SETWISEO:59` (`PalomarExperiment.setwiseo_th59`). Submission is
  deferred regardless of experimental contents; see Palomar submission
  policy. Full preflight includes vendored PalomarPolicy
  sync + `gpt-5.6-sol` editorial audit (`docs/PALOMAR_EDITORIAL_AUDIT.md`);
  expect notability failure on the scaffold until capstones.

## On finishing a work item

1. `lake build` green; Solution sources have zero `sorry`; axiom audit
   of compared theorems ⊆ `{propext, Classical.choice, Quot.sound}`.
2. Challenge/Solution types match (`compare_challenge_solution_types.sh`).
3. Append a dated checkpoint below; update status lines above.
4. Update the corresponding section / catalog row in `arxiv.md`.
   In Markdown tables, escape literal `|` as `\|`.

## Context-cost hygiene

- Filter shell output (`| grep -vE 'LEAN_PATH|trace:' | tail`).
- Prefer appending to the end of this file over rewriting its middle.
- Never read `arxiv_with_code.md` (PDF-pipeline artifact).

## Choice discipline

Data constructions should stay choice-free when possible. Compactness /
Tychonoff may use `Classical.choice`; call it out in the proof note.

---

## Checkpoints

### 2026-08-25 — Palomar/arxiv extract

- Created this repository from the `scott_models` Palomar kit pattern.
- Copied `mml/yellow17.miz` from `MizarSystem/MML` at
  `047822c4d814630b28eec8ca6b455e9eb912d5ff`.
- `Challenge.lean` / `comparator.json` list all 24 `Yellow17` theorems and
  both definitions. `Solution.lean` imports `Yellow17`.
- `lake build` green. `scripts/palomar_preflight.sh` passed: Challenge /
  Solution types match; Solution has no `sorry`; compared theorems use
  only `{propext, Classical.choice, Quot.sound}`.
- `scripts/build_arxiv_pdf.sh` wrote `arxiv.pdf` / `view.pdf` (9 pages,
  fonts embedded).
- Git remote already set: `https://github.com/catskillsresearch/yellow17.git`
  (no commits yet).

### 2026-08-25 — `arxiv.md` inventory + Compendium

- Expanded `arxiv.md` with the translation-session Mizar inventory
  (FM `(1)`–`(24)` vs `Th1`–`Th22` / `Lm1` / `ElProductEx` / Tichonov)
  and the completeness notes (merged wrappers; headline via Mathlib).
- Bibliographic tie: Gierz et al., *A Compendium of Continuous Lattices*
  (1980), **§III-1** (Lawson compactness via Tychonoff) and
  **§VI-2–VI-3** (compact semilattices / fundamental theorem).
  Also listed in `formalization.yaml` as background.

### 2026-08-25 — waybel/yellow environ graph

- Parsed `environ` in all 58 `yellow*.miz` / `waybel*.miz` files under
  `../MML/mml`.
- Wrote `waybel_yellow_dependencies.yaml`: union of environ article
  names, restricted to the YELLOW*/WAYBEL* family (requirements and
  self-vocabulary dropped). Articles ordered least-dependent →
  most-dependent (58 nodes, 704 edges). Roots: `YELLOW_0`, `YELLOW18`.
  Sink: `WAYBEL33` (47 transitive family deps). `YELLOW17` depends on
  `YELLOW_1`, `WAYBEL_3`, `YELLOW_6`, `WAYBEL_7`, `WAYBEL18`.
- Wrote `waybel_yellow_dependencies.mmd` (Mermaid `flowchart TB`;
  `A --> B` means A depends on B).

### 2026-08-25 — Palomar license SPDX

- Palomar rejected `project.license` because `CC-BY-SA-3.0-or-later`
  is not an SPDX identifier. Aligned the machine-readable license with
  Mizar’s dual grant as `GPL-3.0-or-later OR CC-BY-SA-3.0` in
  `formalization.yaml` and `LICENSE`.

### 2026-08-25 — LeanMizar rename + vendor MML

- Renamed GitHub repo to
  https://github.com/catskillsresearch/LeanMizar
  (old `yellow17` URL redirects). Local folder is still
  `Desktop/yellow17`.
- Added submodule `vendor/MML` at
  `047822c4d814630b28eec8ca6b455e9eb912d5ff` (1153 articles +
  processor).
- Built `leanmizar_translation_order.yaml`: environ closure of 58
  YELLOW*/WAYBEL* seeds, excluding vocabularies/requirements, ordered
  by `mml.lar` with `TARSKI` first (368 articles, 0 forward edges).
  `YELLOW17` alone closes to 233 articles. Regenerator:
  `scripts/leanmizar_translation_order.py`.
- Palomar plan: key theorem per seed after the 1–1 prefix exists.
  Do not resubmit the idiomatic `YELLOW_17` kit.

### 2026-08-25 — Rename to MizarCCL

- Renamed GitHub repo again:
  https://github.com/catskillsresearch/MizarCCL
  (`yellow17` and `LeanMizar` URLs redirect). Local folder renamed to
  `Desktop/MizarCCL`.
- Queue files are now `mizarccl_translation_order.yaml` and
  `scripts/mizarccl_translation_order.py`.

### 2026-08-25 — Full WAYBEL/YELLOW environ closure YAML

- Replaced the intra-family-only `waybel_yellow_dependencies.yaml`
  (58 YELLOW*/WAYBEL* nodes) with the transitive environ closure
  rooted at those 58 seeds: **368** articles under `vendor/MML/mml`,
  least-dependent → most-dependent (`TARSKI` first, then `mml.lar`),
  10280 direct edges, 0 forward edges. Unreached MML articles are
  omitted. Same used-set as `mizarccl_translation_order.yaml`.

### 2026-08-25 — Drop leftover top-level `mml/`

- Removed Palomar-era `mml/yellow17.miz` and `mml/FROZEN.txt`. The
  library lives only at `vendor/MML`. Retargeted `PROVENANCE.md`,
  `formalization.yaml`, `arxiv.md`, and `scripts/palomar_preflight.sh`
  to the submodule pin.

### 2026-08-25 — `MizarCCL` package + TARSKI

- Retargeted Lake to library `MizarCCL` (dropped Mathlib / Yellow17 /
  Challenge / Solution as default targets).
- `MizarCCL/HIDDEN.lean`: Mizar built-ins `set` and `∈` (`mizarMem`).
- `MizarCCL/TARSKI.lean`: 1–1 of `vendor/MML/mml/tarski.miz`.
  Axioms: extensionality, singleton, upair, union, regularity,
  Fraenkel, Tarski–Grothendieck. Definitions: `⊆`, Kuratowski `pair`,
  `are_equipotent`. Proved: `upair_comm`, `subset_refl`.
  `#print axioms` of proved theorems ⊆ those constructors plus
  `{set, mizarMem}`; no `Classical.choice`.
- `MizarCCL.lean` imports HIDDEN and TARSKI. `lake build` green.

### 2026-08-25 — HIDDEN/`TarskiSet` without `axiom`

- `MizarCCL/HIDDEN.lean` no longer posts `axiom set` / `axiom mizarMem`.
  `TarskiSet.{u}` is `Quotient` of Aczel `PreSet.{u}` by extensional
  `Equiv`. Membership is defined. `set` is not a synonym for `Type`.
- `MizarCCL/TARSKI.lean` proves the article over that model: `th1`–
  `def 6`, `sch 1`, regularity, union. `th3` is universe-polymorphic:
  `universeSet : TarskiSet.{u+1}` contains every `ulift X`, and is
  closed under subsets (`subset_of_mem_universe`). Full Mizar (iii)
  power-set witness and (iv) inaccessibility are not theorems of
  `Type u`.
- No `axiom` / `admit` / `sorry` in `MizarCCL/`. `#print axioms` of
  public theorems ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice only in regularity / Fraenkel). `lake build` green.

### 2026-08-25 — Palomar surface for TARSKI

- Retargeted Challenge / Solution / `comparator.json` /
  `formalization.yaml` / `arxiv.md` from the abandoned YELLOW_17
  extract to the 12 Mizar-labelled TARSKI theorems (`th1`–`th3`,
  `def1`–`def6`, `sch1`, `upair_comm`, `subset_refl`) and 7
  constructors. `Solution.lean` imports `MizarCCL.TARSKI`.
- Lake default targets include `MizarCCL`, `Challenge`, `Solution`.
- Named `TARSKI.instHasSubset` so Challenge/Solution types match
  under `pp.explicit`.
- `scripts/palomar_preflight.sh` passed: types match; Solution /
  `MizarCCL/*.lean` have no `sorry`; axioms ⊆
  `{propext, Classical.choice, Quot.sound}`.

### 2026-08-25 — Palomar-safe used-module vendor

- Removed the `vendor/MML` git submodule (Palomar cannot preserve
  submodules). Checked in `vendor/mml/` as ordinary files:
  `hidden.miz` plus the 368 queue articles. Pin in `vendor/MML_PIN`.
- `formalization.yaml` cites Trybulec `TARSKI` with relationship
  `adapts` (universe-polymorphic `TARSKI:3`). Dropped the
  self-notes `other` source.
- Optional full MML clone stays at gitignored `vendor/MML` for
  queue regeneration only.

### 2026-08-25 — Apache-2.0 for Palomar

- Palomar could not repair the dual SPDX
  `GPL-3.0-or-later OR CC-BY-SA-3.0`. Root `LICENSE` is now the
  Apache-2.0 text from `scott_models`; `project.license` is
  `Apache-2.0`. Vendored `.miz` files keep the AMU notices.

### 2026-08-25 — Challenge compiles without Lake

- Palomar runs `lean Challenge.lean` with only the stdlib path, so
  `import MizarCCL.HIDDEN` failed. `Challenge.lean` is now Init-only.
  Shared carriers are copied verbatim from `HIDDEN.lean` (not
  `sorry`); Palomar Comparator rejects extra constants whose values
  differ (`PreSet.instSetoid`). `compare_challenge_solution_types.sh`
  `#print`s those shared names. Named `instMembership` in HIDDEN.

### 2026-08-25 — `TARSKI.instHasSubset` matches Solution

- Challenge `subset` is the real predicate `∀ x, x ∈ X → x ∈ Y`, not
  `sorry`, so `instHasSubset` agrees with `MizarCCL/TARSKI.lean`.
  Preflight `#print`s `TARSKI.subset` and `TARSKI.instHasSubset`.

### 2026-08-26 — Kuratowski injectivity and simp lemmas

- Marked `singleton_iff`, `upair_iff`, and `union_iff` `@[simp]`.
- Added `pair_inj`: `[x₁,y₁] = [x₂,y₂] ↔ x₁ = x₂ ∧ y₁ = y₂`.

### 2026-08-27 — Single-file Mizar payload

- `scripts/build_waybel_yellow_miz.py` concatenates
  `translation_order` from `mizarccl_translation_order.yaml` into
  `waybel_yellow.miz`. Each article is preceded by
  `:: Module <STEM>` (filename root in caps). `hidden.miz` is not
  on the queue and is omitted.

### 2026-08-27 — XBOOLE_0 and XBOOLE_1

- `MizarCCL/XBOOLE_0.lean`: Separation from `TARSKI:sch 1`, empty
  set, `∪` `∩` `\`, `∆`, `misses`/`meets`, `⊂`, `c=`-comparable,
  equality via double inclusion, `th1`–`th7`, registrations.
  Environ import is `TARSKI` only. Mathlib is not used: these
  constructors live on untyped `TarskiSet`, not `Set α`.
- `MizarCCL/XBOOLE_1.lean`: `th1`–`th117` plus `Lm1`–`Lm5`,
  following the Mizar article (membership via `def 3`–`def 5`,
  inclusion, extensionality). Environ imports `TARSKI` and
  `XBOOLE_0`.
- No `sorry` / `axiom` in `MizarCCL/`. `#print axioms` of sampled
  theorems ⊆ `{propext, Classical.choice, Quot.sound}`. `lake build`
  green. Challenge/Solution types still match (Palomar remains
  TARSKI). Next unused: `ENUMSET1`.

### 2026-08-27 — ENUMSET1

- `MizarCCL/ENUMSET1.lean`: `enumset3`–`enumset10` as
  `union(upair(prefix, singleton last))`, `def1`–`def8`, `th1`–`th87`,
  `lm1`–`lm9`. Membership lemmas use `lm1` plus a local `or_assoc`
  (Lean 4.33 Init has no `Or.assoc`). No Lean insert notation.
  Environ: `TARSKI`, `XBOOLE_0`, `XBOOLE_1`. Do not `open XBOOLE_0`
  (shadows union/diff).
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (`th86` uses choice via difference). No `sorry`.

### 2026-08-27 — XTUPLE_0

- `MizarCCL/XTUPLE_0.lean`: pair attribute `isPair`, `fst`/`snd`,
  `triple`/`quadruple` and their projections, `proj1`/`proj2` and
  3-/4-place set projections, Boolean identities `th22`–`th45`.
  Kuratowski injectivity is `th1` (from `TARSKI.pair_inj`). `proj1`
  is Separation on `union (union X)` as in `Pre1`/`Def4`. Duplicate
  Mizar labels `Th32`/`Th34`/`Th36` (quadruples) are `th40`/`th42`/`th44`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `fst`/`proj1`). `lake build` green. Challenge/Solution
  types still match. Next unused: `XREGULAR`.

### 2026-08-27 — XREGULAR

- `MizarCCL/XREGULAR.lean`: `th1` (nonempty set has a disjoint
  element, from `TARSKI:2`), depth-1..5 chain forms `th2`–`th6`,
  and no 3–6 cycles `th7`–`th10`. Imports `ENUMSET1` only (no
  `XTUPLE_0`, matching the Mizar environ).
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  `lake build` green. Challenge/Solution types still match. Next
  unused: `ZFMISC_1` (power set / products; ~2400 lines).

### 2026-08-27 — ZFMISC_1

- `MizarCCL/ZFMISC_1.lean`: `bool` as the Aczel family of subsets
  (`def1`), Cartesian `product` by Separation on
  `bool (bool (X ∪ Y))` (`def2`), 3-/4-fold products, `lm1`–`lm21`,
  `th1`–`th26` and `th28`–`th138` (`th27` canceled in Mizar).
  `isTrivial` is `def10`. `th112` is the universe of `TarskiSet.{u}`
  inside `{u+1}`, subset-closed; Mizar `bool`-closure and
  inaccessibility are not claimed (need `bool (ulift N) = ulift (bool N)`
  and `TARSKI:3`(iv)). Imports `XREGULAR` and `XTUPLE_0`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from Separation / `product`). No `sorry`. `lake build`
  green. Challenge/Solution types still match. Next unused: `SUBSET_1`.

### 2026-08-27 — SUBSET_1

- `MizarCCL/SUBSET_1.lean`: `isElement` is membership when `X` is
  nonempty and emptiness when `X` is empty (`def1`); not a Lean
  subtype. `isSubset Y X` is `Y ⊆ X` (`Element of bool X`).
  `emptyOf` / `hash` / `compl` are `{}E`, `[#]E`, `A\``. `choose`
  is `the Element of S`. `isProper` is `A ≠ E`. Numbered `th1`–`th48`,
  `lm1`–`lm3`, schemes `sch_SubsetEx`, `sch_SubsetEq`,
  `sch_SubsetEx2`, `sch_SubComp`. Imports `ZFMISC_1` only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `∅` / `\` / `choose` / Separation). No `sorry`.
  `lake build` green. Challenge/Solution types still match. Next
  unused: `SETFAM_1`.

### 2026-08-27 — SETFAM_1

- `MizarCCL/SETFAM_1.lean`: `meet` by Separation on `union X`
  (`def1`); `isFiner` / `isCoarser`; pairwise `familyUnion` /
  `familyIntersection` / `familyDifference` (`def4`–`def6`) by
  Separation on a `bool` of unions; `isSubsetFamily` is
  `F ⊆ bool D`; `complement` via `SUBSET_1.sch_SubsetEx`;
  `Intersect` is `meet` if nonempty else the ambient set;
  `isCover`, `withNonemptyElements`, `isEmptyMembered`,
  `withProperSubsets`. Numbered `th1`–`th49`. Imports `SUBSET_1`
  only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from Separation / `meet` / `∅`). No `sorry`. `lake build`
  green. Challenge/Solution types still match. Next unused: `RELAT_1`.

### 2026-08-27 — RELAT_1

- `MizarCCL/RELAT_1.lean`: relations as sets of Kuratowski pairs
  (`isRelation` / `def1`). `dom` / `rng` are `XTUPLE_0.proj1` /
  `proj2`; `field` is their union. `converse`, `comp`, `id`,
  `restrict`, `restrictRng`, `image`, `invimage`, `Im` / `Coim`.
  `isXdefined` / `isXvalued` (`def18`/`def19`); `isEmptyYielding`
  is Mizar `non-empty` (`def9`); `isEmptyYieldingSet` is
  empty-yielding (`def15`). Numbered `th1`–`th186` except canceled
  `4`–`6`, `116`–`117`, `136`–`137`. Schemes `sch_RelExistence`,
  `sch_ExtensionalityR`. Imports `SUBSET_1` only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from Separation / `comp` / `id` / `restrict` / `image`).
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `FUNCT_1`.

### 2026-08-27 — FUNCT_1

- `MizarCCL/FUNCT_1.lean`: a function is a function-like relation
  (`isFunction` / `def1`). Application `f.x` is `apply` (`def2`).
  Mizar `g*f` is `RELAT_1.comp f g` (apply `f` then `g`). Inverse
  of a one-to-one function is `converse`. Restriction, image, and
  inverse image are re-characterized via `apply`. `the_value_of`
  a nonempty constant; `isFunctional`; `isCompatible`. Numbered
  `th1`–`th111` except canceled `th30`. Schemes `sch_GraphFunc`,
  `sch_FuncEx`, `sch_Lambda`, `sch_LambdaB`,
  `sch_NonUniqBoundFuncEx`. Imports `RELAT_1` and `SETFAM_1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `apply` / Separation / `the_value_of` / `th111`).
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `GRFUNC_1`.

### 2026-08-27 — GRFUNC_1

- `MizarCCL/GRFUNC_1.lean`: a subset of a function is a function
  (`th1`). Graph characterizations of inclusion, singleton and
  two-point graphs, unions when domains miss or both sit in a
  function, restrictions, inverse of the empty function, and
  compatibility downward along subsets. Numbered `th1`–`th35`
  except canceled `th18`, `th19`. Locals `lm1`–`lm3`. Imports
  `FUNCT_1` and `ENUMSET1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `apply` / Separation). No `sorry`. `lake build`
  green. Challenge/Solution types still match. Next unused:
  `RELAT_2`.

### 2026-08-27 — RELAT_2

- `MizarCCL/RELAT_2.lean`: reflexive / irreflexive / symmetric /
  antisymmetric / asymmetric / connected / strongly connected /
  transitive, both `in X` (`def1`–`def8`) and on `field R`
  (`def9`–`def16`). Official `th1`–`th4`, `th12`–`th13`, `th22`,
  `th27`–`th28`, `th30`–`th31`. Canceled `th5`–`th11`, `th14`–`th21`,
  `th23`–`th26`, `th29`. Registrations as helpers (`empty_is*`,
  `id_is*`, converse / union / inter / diff closures). Import is
  `RELAT_1` only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `id` / `converse` / Separation). No `sorry`.
  `lake build` green. Challenge/Solution types still match. Next
  unused: `ORDINAL1`.

### 2026-08-27 — ORDINAL1

- `MizarCCL/ORDINAL1.lean`: ordinals as epsilon-transitive
  epsilon-connected sets (`def4`). Successor, trichotomy, least
  ordinal, transfinite induction, limit ordinals, T-sequences,
  uniqueness/existence of transfinite recursion, `On` / `Lim` /
  `omega` / naturals. Numbered `th5`–`th37` except canceled
  `th1`–`th4`. Schemes `sch_OrdinalMin`, `sch_TransfiniteInd`,
  `sch_TSUniq`, `sch_TSExist`, `sch_FuncTS`, `sch_ALFA`. `th36`
  builds a limit above an ordinal via a `Nat`-indexed successor
  chain (Lean model; Mizar uses universe bool-closure). Imports
  `FUNCT_1` and `XREGULAR`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from Separation / `apply` / `omega` / `On`). No `sorry`.
  `lake build` green. Challenge/Solution types still match. Next
  unused: `WELLORD1`.

### 2026-08-27 — WELLORD1

- `MizarCCL/WELLORD1.lean`: well-orderings, initial segments
  (`R-Seg`), `|_2` restriction, transfinite induction, order
  isomorphisms, and comparability of well-orders (`th52`).
  Locals `lm1`–`lm5`. Numbered `th1`–`th54` (`th38` / `th53` /
  `th54` unlabeled). Defs `seg` / well-founded / well-ordering /
  `restrict2` / isomorphism / `areIsomorphic` /
  `canonical_isomorphism_of`. Imports `FUNCT_1` and `RELAT_2`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `apply` / Separation / `canonical_isomorphism_of`).
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `RELSET_1`.

### 2026-08-27 — RELSET_1

- `MizarCCL/RELSET_1.lean`: `Relation of X,Y` as a subset of
  `[:X,Y:]` (`isRelationOf`). Domain/range/field, converse,
  composition, restriction, image/invimage, identity, and
  schemes `sch_RelOnSetEx` / `sch_RelOnDomEx` / `sch_ImEx` /
  `sch_RelEq`. Numbered `th1`–`th32` (`Th13`, `Th15`, `Th22`
  labeled). Import is `RELAT_1` only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `id` / `restrict` / Separation). No `sorry`.
  `lake build` green. Challenge/Solution types still match. Next
  unused: `PARTFUN1`.

### 2026-08-27 — PARTFUN1

- `MizarCCL/PARTFUN1.lean`: partial functions as Function ∧
  `Relation of X,Y`. Clip `<:f,X,Y:>`, totals, `PFuncs`,
  tolerance, `TotFuncs`, `id` as a total relation of `X`,
  `p/.i`. Numbered `th1`–`th80` (`th38` unlabeled inverse of
  clip). Schemes `sch_LambdaC` / `sch_PartFuncEx` /
  `sch_LambdaR` / `sch_LambdaC9`. Locals `lm1`–`lm4`. Import
  is `GRFUNC_1`, `RELAT_2`, and `RELSET_1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `apply` / `clip` / `PFuncs` / `TotFuncs` /
  Separation). No `sorry`. `lake build` green. Challenge/Solution
  types still match. Next unused: `MCART_1`.

### 2026-08-27 — MCART_1

- `MizarCCL/MCART_1.lean`: tuples, projections, Cartesian
  products. Pair/triple/quad characterizations, `product3` /
  `product4` membership and monotonicity, `pr1`/`pr2`, nested
  projections `fst11`/`fst12`/`snd21`/`snd22`, image of a
  relation, `sch_BiFuncEx`. Numbered `th7`–`th92` (canceled
  `1`–`6`, `25`, `27`–`29`, `44`, `46`, `71`, `82` omitted).
  Locals `lm1`–`lm3`. Import is `FUNCT_1`, `ENUMSET1`, and
  `XREGULAR`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `pr1`/`pr2` / `sch_Lambda` / Separation). No
  `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `FUNCT_2`.

### 2026-08-27 — WELLORD2

- `MizarCCL/WELLORD2.lean`: inclusion order `RelIncl`, order
  types, equipotence, Zermelo (`th17` via Hartogs + transfinite
  enumeration, not Mizar TG-class inaccessibility), Axiom of Choice
  (`th18`), and addenda on `RelIncl`. Numbered `th7`–`th17`
  (`1`–`6` canceled), `lm1`, defs `RelIncl` / `order_type_of` /
  `def1`–`def2`. Imports `WELLORD1`, `MCART_1`, and `ORDINAL1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `RelIncl` / Separation / `sch_TSExist` / `sch_Lambda`).
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `FUNCT_2`.

### 2026-08-27 — FUNCT_2

- `MizarCCL/FUNCT_2.lean`: functions from a set to a set.
  `isQuasiTotal` / `isFunctionOf` / `Funcs`, onto / bijective /
  permutation, image/preimage families, `composeAlong` (`p/*f`),
  `FUNCTION_DOMAIN`, `Action`. Numbered `th1`–`th125` (canceled
  `th37` omitted; Def7/Def8 absent in Mizar). Schemes `FuncEx1` /
  `Lambda1` / `FuncExD` / `LambdaD` / `Lambda1C` / `LambdaSep1`–
  `2` / `FunctRealEx` / `KappaMD` / `MChoice`. Imports `PARTFUN1`,
  `MCART_1`, and `SETFAM_1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`
  (choice from `Funcs` / Separation / schemes). No `sorry`.
  `lake build` green. Challenge/Solution types still match. Next
  unused: `BINOP_1`.

### 2026-08-27 — BINOP_1

- `MizarCCL/BINOP_1.lean`: binary operations. `apply2` (`f.(a,b)`),
  `UnOp`/`BinOp`, commutative/associative/idempotent, unities,
  distributivity, schemes (`FuncEx2`/`Lambda2`/…), addenda.
  Numbered `th1`–`th20` (canceled attr redefines omitted). Import
  is `FUNCT_2` only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `DOMAIN_1`.

### 2026-08-27 — DOMAIN_1

- `MizarCCL/DOMAIN_1.lean`: domains and Cartesian products.
  Pair/triple/quad domain facts, Fraenkel schemes, enumset subset
  redefines, projection coherence. Numbered `th1`–`th34`, schemes
  Fraenkel1–6 / SubsetD / SubsetFD / SubsetFD2 / AndScheme.
  Imports `MCART_1` and `ORDINAL1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `FUNCT_3`.

### 2026-08-27 — MULTOP_1 (parallel frontier)

- `MizarCCL/MULTOP_1.lean`: three- and four-argument operations.
  `apply3` / `apply4`, `TriOp` / `QuaOp`, `th1`–`th6`, schemes
  FuncEx3D / TriOpEx / Lambda3D / TriOpLambda / FuncEx4D /
  QuaOpEx / Lambda4D / QuaOpLambda. Import is `FUNCT_2` only.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Sequential next unused remains `FUNCT_3`.

### 2026-08-27 — FUNCT_3

- `MizarCCL/FUNCT_3.lean`: basic functions and operations on
  functions. `imageFunc` / `invimageFunc`, `chi` / `incl` / `pr1` /
  `pr2` / `delta` / `complex` / `productFunc`, schemes FuncEx3 /
  Lambda3, numbered `th1`–`th80` (absolute Mizar theorem slots),
  AMI_1 addenda, registrations (`productFunc_oneToOne`,
  `exists_idempotent_binop`, `idempotent_reduce`). Imports
  `BINOP_1` and `DOMAIN_1`.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `FUNCOP_1`.

### 2026-08-27 — SYSREL (parallel frontier)

- `MizarCCL/SYSREL.lean`: some properties of binary relations.
  Locals `lm1`/`lm2`, numbered `th1`–`th40`, closure `CL`.
  Import is `RELAT_1` only. Nothing canceled.
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Sequential next unused remains `FUNCOP_1`.

### 2026-08-27 — FUNCOP_1

- `MizarCCL/FUNCOP_1.lean`: binary operations applied to functions.
  `tilde` (`f~`), `mapsTo` / `mapsTo2`, `applied` / `appliedRight` /
  `appliedLeft`, `IFEQ`, `dotArrow`, function-/relation-yielding.
  Locals `lm1`/`lm2`, defs `def1`–`def8`, numbered `th1`–`th89`.
  Imports `FUNCT_3` and `WELLORD1`. Note: unlabeled `th46` stated
  with `x ∈ X` (Mizar bare form used only under that hyp in-tree).
- Sampled `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
  No `sorry`. `lake build` green. Challenge/Solution types still
  match. Next unused: `FUNCT_4` (also unlocks `ORDINAL2`, `PARTFUN2`).

### 2026-08-28 — FUNCT_4

- `MizarCCL/FUNCT_4.lean`: function override, domain swap, paired
  function products, two-point maps, and range-value updates.
  Definitions `override`, `swapDom`, `productPair`, `pairMapsTo`, and
  `rangeUpdate`; numbered `th1`–`th125` cover all absolute Mizar
  theorem slots. Late registrations preserve nonemptiness,
  empty-yielding, partial-function bounds, function-yielding,
  defined/valued/total, and compatibility properties.
- Imports are `FUNCOP_1` and `ORDINAL1`. Root `MizarCCL.lean` now
  imports `FUNCT_4`.
- Representative `#print axioms` checks (definitions, `th39`, `th72`,
  `th100`, `th104`, `th121`, `th125`) are exactly within
  `{propext, Classical.choice, Quot.sound}`. No `sorry`; full
  `lake build` green; Challenge/Solution types match.
- Next unused: `ORDINAL2`. Incomplete parallel files remain
  `WELLSET1` and `PARTFUN2`.

### 2026-08-28 — FUNCT_4 audit follow-up

- Corrected theorem indexing at `th66`–`th84`: the Def4 redefinition is
  now `pairMapsTo_isFunctionOf`, each numbered theorem again matches its
  absolute Mizar slot, and `th84` explicitly captures the two-point
  override evaluation theorem.
- Re-ran the full build, Challenge/Solution type comparison, zero-`sorry`
  scan, and representative axiom checks including `th66` and `th84`;
  all pass with axioms within
  `{propext, Classical.choice, Quot.sound}`.

### 2026-08-28 — ORDINAL2

- `MizarCCL/ORDINAL2.lean`: ordinal sequences, sequence suprema and
  infima, limits, ordinal addition/multiplication/exponentiation, and
  transfinite recursion. Definitions `def1`–`def17`, numbered
  `th1`–`th50`, all twenty schemes, `lm1`, and all ten registrations
  cover the complete Mizar article; there are no canceled slots.
- Mizar typing predicates are explicit hypotheses. Overloaded sequence
  `sup` / `inf` are `sequenceSup` / `sequenceInf`; guarded `lim` is
  totalized to the empty ordinal outside its defining guard.

### 2026-08-28 — WELLSET1 and PARTFUN2

- `MizarCCL/WELLSET1.lean`: `th1`–`th6`, `lm1`, and
  `sch_RSeparation`; `th6` keeps Zermelo's theorem statement while
  reusing the axiom-free `WELLORD2.th17` construction.
- `MizarCCL/PARTFUN2.lean`: all `th1`–`th61`, five Mizar redefinitions,
  and schemes `PartFuncExD`, `LambdaPFD`, and `UnPartFuncD`.
- Root `MizarCCL.lean` imports all three modules. Full `lake build`,
  Challenge/Solution type comparison, and zero-placeholder scans pass.
  Representative axiom audits are within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `ORDINAL3`.

### 2026-08-28 — ORDINAL3

- `MizarCCL/ORDINAL3.lean`: ordinal arithmetic order laws,
  pointwise ordinal-sequence addition/multiplication, subtraction,
  Euclidean division and remainder, and natural-ordinal arithmetic.
- Numbered `th1`–`th75` cover all absolute Mizar theorem slots.
  Definitions `def1`–`def7` cover four sequence operations and
  `ordinalSub` / `ordinalDiv` / `ordinalMod`; `lm1`, all four
  registration claims, and both natural commutativity redefinitions
  are represented. The source defines no schemes and has no canceled
  slots.
- Root `MizarCCL.lean` imports `ORDINAL3`. Full `lake build`,
  Challenge/Solution type comparison, zero-placeholder scan, and
  representative axiom audits pass; axioms remain within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `FINSET_1`.

### 2026-08-28 — FINSET_1

- `MizarCCL/FINSET_1.lean`: the finite/infinite attributes, closure
  under set and relation constructions, finite induction, centered
  families, finite-yielding relations/functions, and finite-membered
  families.
- Numbered `th1`–`th15` cover every absolute Mizar theorem slot.
  Definitions `def1`–`def6`, lemmas `lm1`–`lm3`, schemes
  `sch_OLambdaC` / `sch_Finite`, the antonym notation, and all 54
  registration claims are represented. There are no canceled slots.
- Root `MizarCCL.lean` imports `FINSET_1`. Full `lake build`,
  Challenge/Solution type comparison, zero-placeholder scan, and
  representative axiom audits pass; axioms remain within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `FINSUB_1`.

### 2026-08-28 — FINSUB_1

- `MizarCCL/FINSUB_1.lean`: union/intersection/difference-closed and
  pre-Boolean families, the finite-subset family `Fin`, and the
  `Finite_Subset` mode.
- Numbered `th1`–`th18` cover all absolute Mizar theorem slots.
  Definitions `def1`–`def5`, four operation redefinitions, the mode,
  and all six registration claims are represented. The source has no
  lemmas, local schemes, or canceled slots.
- Root `MizarCCL.lean` imports `FINSUB_1`. Full `lake build`,
  Challenge/Solution type comparison, zero-placeholder scan, and
  representative axiom audits pass; axioms remain within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `ORDERS_1`.

### 2026-08-29 — ORDERS_1

- `MizarCCL/ORDERS_1.lean`: choice functions, order attributes,
  Zorn's lemma (`th63` / `th64`), subset-inclusion maximality
  (`th65`–`th68`), Hausdorff linear-extension (`th69`), the
  `ZornMax` / `ZornMin` schemes, and the finite-image / order-type
  addenda (`th85`–`th88`).
- Numbered `th1`–`th88` cover all absolute Mizar theorem slots.
  Definitions `def1`–`def14`, lemmas `lm1`–`lm17`, both schemes, and
  the registration claims (empty and identity relations, converse
  and restriction preservation, finite relations, RelIncl order
  type) are represented. There are no canceled slots.
- Root `MizarCCL.lean` imports `ORDERS_1`. Full `lake build`,
  Challenge/Solution type comparison, zero-placeholder scan, and
  representative axiom audits (`th1`, `th63`, `th69`, `sch_ZornMax`,
  `th85`) pass; axioms remain within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `SETWISEO`.

### 2026-08-31 — Palomar deferral and capstone policy

- Decision: **no Palomar registry submission** until all 368 queue
  articles are translated and green in `MizarCCL/`.
- Submission scope: **one capstone theorem per seed** (58 YELLOW*/
  WAYBEL* files in `palomar_seeds`), not full seed exports or
  intermediate per-article Palomar kits.
- Documented in Resume Protocol, Palomar submission policy (above),
  `.cursor/rules/handoff-discipline.mdc`, queue YAML header, README,
  and `formalization.yaml` `status.scope`.
- TARSKI Challenge/Solution/comparator remains an interim development
  scaffold only.

### 2026-08-31 — TARSKI lift audit strengthened after Palomar review

- Palomar's first AI verification accepted the mechanics but correctly
  noted that the compared type of `ulift` alone did not rule out a
  constant or unspecified map.
- Added sorry-free `TARSKI.ulift_eq_iff` and
  `TARSKI.ulift_mem_iff`: lifting reflects equality and preserves and
  reflects membership. Both are now in the interim Comparator surface.
- Narrowed all Palomar-facing prose: `th3` is explicitly the weakened
  universe-polymorphic (i)–(ii) fragment, not Mizar's inaccessible
  single-sort clauses (iii)–(iv), and the TARSKI scaffold is not
  claimed to clear the research-interest threshold.
- Full build, Challenge/Solution type comparison, zero-placeholder
  scan, and permitted-axiom checks pass. Both lift laws audit to
  `{propext, Quot.sound}`.

### 2026-08-31 — Palomar editorial audit in preflight

- Vendored [PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy)
  under `vendor/palomar-policy/` with pin `vendor/PALOMAR_POLICY_PIN`.
  `scripts/palomar_policy_sync.py` checks upstream and auto-updates before
  full preflight (revert via `git checkout -- vendor/palomar-policy
  vendor/PALOMAR_POLICY_PIN`).
- Added `scripts/palomar_editorial_checks.py`,
  `scripts/palomar_mechanical_report.py`, and
  `scripts/palomar_editorial_audit.py` via **Cursor SDK**
  (`CURSOR_API_KEY` or `../tokens_ssto.yaml`). Substantive passes use
  `gpt-5.6-sol`; classification/metadata use `composer-2.5`.
- `scripts/palomar_preflight.sh`: full run = mechanical + editorial LLM
  audit; `--mechanical-only` for CI/translation; `--no-policy-sync` for
  offline reproducibility. Docs: `docs/PALOMAR_EDITORIAL_AUDIT.md`.
- CI runs mechanical preflight only. Interim TARSKI scaffold still expected
  to fail editorial notability until 58 capstones are selected.

### 2026-08-31 — SETWISEO

- `MizarCCL/SETWISEO.lean`: finite-subset function construction and
  induction, commutative-associative finite folds, image invariance,
  distributivity and homomorphism laws, the finite-union semilattice,
  and the singleton map.
- Numbered `th1`, `th2`, and `th6`–`th59` cover all 56 noncanceled
  absolute Mizar theorem slots; slots 3–5 are canceled. Definitions
  `def1`–`def6`, lemmas `lm1`–`lm2`, `FinSubFuncEx`, and all three
  `FinSubInd` schemes are represented, including the exact `Def3` /
  `Th16` auxiliary-function characterizations.
- Root `MizarCCL.lean` imports `SETWISEO`. Full `lake build`,
  mechanical Palomar preflight, Challenge/Solution type comparison,
  zero-placeholder scan, and representative axiom audits (`th1`,
  `FinSubFuncEx`, `def3`, `th16`, `th26`, `th30`, `def5`, `th53`,
  `th59`) pass; axioms remain within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `FRAENKEL`.

### 2026-08-31 — Palomar packaging lessons captured

- Full editorial dry-run on experimental `SETWISEO:59` kit: synthesis
  **rejected** (definition fidelity, literature notability, metadata drift).
  Confirmed interim infrastructure cannot pass notability by narrative tweak;
  defer full audit until YELLOW*/WAYBEL* seed capstones.
- Extended `scripts/palomar_editorial_checks.py` with deterministic checks:
  sorry-definition pinning, `formalization.yaml` scope vs `comparator.json`,
  compared-theorem source hints (`THEOREM_SOURCE_HINTS`).
- Documented workflow, capstone checklist, and SETWISEO experiment takeaways
  in `docs/PALOMAR_EDITORIAL_AUDIT.md`; updated Palomar policy in
  `HANDOFF.md`, `.cursor/rules/handoff-discipline.mdc`, and `README.md`.
  Default during translation: `palomar_preflight.sh --mechanical-only`.

### 2026-12-24 — Module format + FRAENKEL

- Converted all Lean files in the repo to Lean 4 module-system format
  (`module`, `public import`, `@[expose] public section`) on v4.33.0.
- `MizarCCL/FRAENKEL.lean`: all 5 labeled theorems (`th1`–`th5`), the
  unlabeled finite-`Funcs` theorem (`th6`) and registration
  (`funcs_isFinite`), and all 28 schemes (`sch_Fraenkel59` through
  `sch_FraenkelFin9`). No definitions or canceled slots in the source.
- Root `MizarCCL.lean` imports `FRAENKEL`. Full `lake build` green,
  zero `sorry` in `MizarCCL/`, representative axiom audits within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `CARD_1`.

### 2026-12-24 — CARD_1

- `MizarCCL/CARD_1.lean`: initial ordinals (`isCardinal`), cardinality
  `card X`, Cantor–Bernstein (`th10`), Cantor's theorem (`th14`),
  `nextcard`, limit cardinals, the transfinite `alef` sequence
  (`def5`, `th19`–`th23`, `th46`), finite cardinals and numerals
  `0`–`10` (`th49`–`th58`), `Segm`, and `N`-element sets
  (`def7`, `th65`–`th70`).
- All 70 absolute theorem slots (`th1`–`th70`), definitions
  `def1`–`def7`, lemmas `lm1`–`lm4`, schemes `sch_CardinalInd`
  and `sch_CardinalCompInd`, and registration claims are represented.
  No canceled slots in the source.
- Root `MizarCCL.lean` imports `CARD_1`. Full `lake build` green,
  zero `sorry`, representative axiom audits within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_5`.

### 2026-12-24 — FUNCT_5

- `MizarCCL/FUNCT_5.lean`: currying and uncurrying (`curry`, `uncurry`,
  `curry'`, `uncurry'`), scheme `sch_LambdaFS`, function-space
  equipotence/cardinality (`th57`–`th65`), nullary/unary/binary
  operations on `1` (`op0`, `op1`, `op2`, `th66`–`th72`).
- All 66 noncanceled theorem slots (`th1`, `th8`–`th72`; slots 2–7
  are `canceled 6;`), definitions `def1`–`def6`, scheme `sch_LambdaFS`,
  and redefinitions are represented.
- Root `MizarCCL.lean` imports `FUNCT_5`. Full `lake build` green,
  zero `sorry`, representative axiom audits within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `CLASSES1`
  (since `PARTFUN2` at index 38 is already done).

### 2026-12-24 — CLASSES1

- `MizarCCL/CLASSES1.lean`: subset-closed and Tarski classes
  (`isSubsetClosed`, `isTarski`, `isTarskiClassOf`, `TarskiClass`,
  `TarskiClassAt`), von Neumann cumulative hierarchy `Rank` (`def6`,
  `th29`–`th47`), transitive closure `theTransitiveClosureOf`
  (`def7`, `th48`–`th62`), set rank `theRankOf` (`def8`,
  `th63`–`th74`), choice scheme `sch_NonUniqFuncEx`, and fiberwise
  equipotence (`areFiberwiseEquipotent`, `def9`, `th75`–`th83`).
- All 83 theorem slots (`th1`–`th83`), definitions `def1`–`def9`,
  lemmas `lm1`–`lm3`, scheme `sch_NonUniqFuncEx`, registrations, and
  redefinition are represented; no canceled slots. `TarskiClass` items
  take `hasTarskiClass X` explicitly to stay axiom-free; `th62` and
  `theRankOf` (`th63`–`th73`) are unconditional via ε-induction.
- Root `MizarCCL.lean` imports `CLASSES1`. Full `lake build` green,
  zero `sorry`, representative axiom audits within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `PBOOLE`.

### 2026-12-24 — PBOOLE

- `MizarCCL/PBOOLE.lean`: many-sorted sets (`isManySortedSet`),
  pointwise membership/inclusion (`msMem`, `msSub`, `msSubMem`),
  pointwise empty set (`msEmpty`), pointwise Boolean operations
  (`msUnion`, `msInter`, `msDiff`, `msSymDiff`), `msOverlaps`,
  `msMisses`, `msMeets`, `isManySortedFunction`, `isComponent`,
  `isElementOf`, `isManySortedFunctionOf`, `msProd`, `msFuncs`,
  `isManySortedSubset`, `msComp` (`**`), and `msImage` (`F.:.:A`).
- All 146 theorem slots (`th1`–`th146`), definitions `def1`–`def20`,
  lemma `lm1`, all 6 schemes (`sch_KuratowskiFunction`,
  `sch_PSeparation`, `sch_MSSEx`, `sch_MSSLambda`, `sch_LambdaDMS`,
  `sch_MSSExD`), registrations, and redefinitions are represented; no
  canceled slots.
- Root `MizarCCL.lean` imports `PBOOLE`. Full `lake build` green,
  zero `sorry`, representative axiom audits within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `CARD_3`.

### 2026-12-24 — CARD_3

- `MizarCCL/CARD_3.lean`: König's theorem and cardinal arithmetic
  (`isCardinalYielding`, `Card`, `disjoin`, `Union`, `product`,
  `pi`, `Sum`, `Product`, `sproduct`, `withCommonDomain`,
  `DOM`, `productInv`, `isProductLike`, `isCountable`,
  `isDenumerable`, `proj`, `down`).
- All 106 noncanceled theorem slots (`th1`–`th72`, `th74`,
  `th77`–`th109`; slots 73, 75–76 canceled in MML), definitions
  `def1`–`def16` (+ `down`), lemmas `lm1`, `lm2`, `lmX`,
  both schemes (`sch_CFLambda`, `sch_FuncSeparation`), and
  registrations are represented. Includes König's theorem (`th41`)
  and chain-union cardinality (`th45`–`th46`).
- Root `MizarCCL.lean` imports `CARD_3`. Full `lake build` green,
  zero `sorry`, representative axiom audits within
  `{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_6`.

- **FUNCT_6** (index 42, `MizarCCL/FUNCT_6.lean`, 1,703 lines): All 60 theorems (`th1`–`th60`, zero canceled slots), 10 definitions (`def1`–`def10`: `SubFuncs`, `doms`, `rngs`, `meet`, `apply2`, `prodFun`, `Frege`, `FuncsL`, `FuncsR`, `commute`), 5 lemmas (`lm1`–`lm5`), and registrations. Full `lake build` passes with zero warnings and zero `sorry`. Next article: `ARYTM_3` (index 43).

- **ARYTM_3** (index 43, `MizarCCL/ARYTM_3.lean`, 2474 lines): All 95 theorems (`th1`–`th95`, zero canceled slots), 13 definitions (`def1`–`def13`: `one`, `areRelativePrime`, `divides`, `lcm`, `hcf`, `RED`, `RATplus`, `numerator`, `denominator`, `quotient`, `add`, `mul`, `le` / `lt`), 5 lemmas (`lm1`–`lm5`), scheme `sch_DisNat`, registrations, and redefinitions. Full `lake build` passes with zero warnings, zero `sorry`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `ARYTM_2` (index 44).

- **ARYTM_2** (index 44, `MizarCCL/ARYTM_2.lean`, 1879 lines): All 21 theorems (`th1`–`th21`, zero canceled slots), 9 definitions (`def1`–`def9`: `DEDEKIND_CUTS`, `REALplus`, `DEDEKIND_CUT`, `GLUED`, `le` / `lt`, `cutAdd`, `cutMul`, `add`, `mul`), 47 lemmas (`lm1`–`lm47`), and registrations. Full `lake build` passes with zero warnings, zero `sorry`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `ARYTM_1` (index 45).

- **ARYTM_1** (index 45, `MizarCCL/ARYTM_1.lean`, 509 lines): All 28 theorems (`th1`–`th28`, zero canceled slots), 2 definitions (`def1`–`def2`: `subPlus` `x -' y` and `sub` `x - y`), and 14 lemmas (`lm1`–`lm14`). Full `lake build` passes with zero warnings, zero `sorry`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `NUMBERS` (index 46).

- **NUMBERS** (index 46, `MizarCCL/NUMBERS.lean`, 850 lines): All 33 theorems (`th1`–`th33`, zero canceled slots; includes irrationality of `√2` in `th2`), 5 definitions (`def1`–`def5`: `REAL`, `COMPLEX`, `RAT`, `INT`, `ExtREAL`), 15 lemmas (`lm1`–`lm15`), redefinitions, and non-emptiness / infinitude registrations. Full `lake build` passes with zero warnings, zero `sorry`/`admit`/`axiom`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `ARYTM_0` (index 47).

- **ARYTM_0** (index 47, `MizarCCL/ARYTM_0.lean`, 1,150 lines): All 25 theorems (`th1`–`th25`, zero canceled slots), 5 definitions (`def1`–`def5`: `add`, `mul`, `opp`, `inv`, `mkComplex`), and 3 lemmas (`lm1`–`lm3`). Full `lake build` passes with zero warnings, zero `sorry`/`admit`/`axiom`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `XCMPLX_0` (index 48).

- **XCMPLX_0** (index 48, `MizarCCL/XCMPLX_0.lean`, 649 lines): All 9 definitions (`def1`–`def9`: `i`, `isComplex`, `isZero`, `add`, `mul`, `neg`, `inv`, `sub`, `div`), 4 lemmas (`lm1`–`lm4`), and all cluster registrations (0 theorems, zero canceled slots). Full `lake build` passes with zero warnings, zero `sorry`/`admit`/`axiom`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `XXREAL_0` (index 49).

- **XXREAL_0** (index 49, `MizarCCL/XXREAL_0.lean`, 914 lines): All 50 theorems (`th1`–`th50`, zero canceled slots), 11 definitions (`def1`–`def11`: `isExtReal`, `posInfty`, `negInfty`, `ExtREAL` redefinition, `le`/`lt`, `isPositive`, `isNegative`, `isZero`, `min`, `max`, `IFGT`), 9 lemmas (`lm1`–`lm9`), and all cluster registrations. Full `lake build` passes with zero warnings, zero `sorry`/`admit`/`axiom`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `XREAL_0` (index 50).

- **XREAL_0** (index 50, `MizarCCL/XREAL_0.lean`, 661 lines): Both definitions (`def1`: `isReal`; `def2`: `subPlus` `r -' s`), lemmas `lm1`–`lm20`, and all real-closure and sign-preservation cluster registrations (0 theorems, zero canceled slots). Full `lake build` passes with zero warnings, zero `sorry`/`admit`/`axiom`, and axioms within `{propext, Classical.choice, Quot.sound}`. Next article: `XCMPLX_1` (index 51).

### XCMPLX_1 (2026-12-24)
- Translated `MizarCCL/XCMPLX_1.lean` (index 51 of 368; 51/368 done): all 235 theorems (`th1`–`th235`, 0 canceled) and all 19 lemmas (`lm1`–`lm19`), plus small-numeral helpers (`two`–`five` via `CARD_1`).
- Wired `public import MizarCCL.XCMPLX_1` into `MizarCCL.lean`.
- `lake build` passes with 0 errors and 0 warnings; no `sorry`, `admit`, or `axiom` outside `Challenge.lean`; `#print axioms` on `th1`, `th71`, `th182`, `th213`, `th235` uses only `[propext, Classical.choice, Quot.sound]`.
- Next in `mizarccl_translation_order.yaml`: `XREAL_1` (index 52).

### XREAL_1 (2026-12-24)
- Translated `MizarCCL/XREAL_1.lean` (index 52 of 368; 52/368 done): all 237 theorems (`th1`–`th237`, 0 canceled), all 38 local lemmas (`lm1`–`lm38`), and the `Element of REAL -> ext-real` registration.
- Wired `public import MizarCCL.XREAL_1` into `MizarCCL.lean`.
- `lake build` passes with 0 errors and 0 warnings on `XREAL_1`; no `sorry`, `admit`, or `axiom` outside `Challenge.lean`; `#print axioms` on `th1`, `th41`, `th169`, `th227`, `th237` uses only `[propext, Classical.choice, Quot.sound]`.
- Next in `mizarccl_translation_order.yaml`: `AXIOMS` (index 53).

### AXIOMS (2026-12-24)
- Translated `MizarCCL/AXIOMS.lean` (index 53 of 368; 53/368 done): all 4 theorems (`th1`–`th4`, 0 canceled — Dedekind completeness of `REAL`, closure of `NAT` under `+`, induction on `NAT ⊆ A`, and `k = { i ∈ NAT | i < k }`) and all 4 local lemmas (`lm1`–`lm4`).
- Wired `public import MizarCCL.AXIOMS` into `MizarCCL.lean`.
- `lake build` passes with 0 errors and 0 warnings on `AXIOMS`; no `sorry`, `admit`, or `axiom` outside `Challenge.lean`; `#print axioms` on `th1`–`th4` uses only `[propext, Classical.choice, Quot.sound]`.
- Next in `mizarccl_translation_order.yaml`: `REAL_1` (index 54).

### REAL_1 (2026-12-24)
- Translated `MizarCCL/REAL_1.lean` (index 54 of 368; 54/368 done): mode `Real` (`isRealElement`), 2 cluster registrations, 10 functor redefinitions, and theorem `th1` (0 canceled — `REAL+ = { r ∈ REAL | 0 ≤ r }`).
- Wired `public import MizarCCL.REAL_1` into `MizarCCL.lean`.
- `lake build` passes with 0 errors and 0 warnings on `REAL_1`; no `sorry`, `admit`, or `axiom` outside `Challenge.lean`; `#print axioms` on `th1` and `exists_positive_Real` uses only `[propext, Classical.choice, Quot.sound]`.
- Next in `mizarccl_translation_order.yaml`: `SQUARE_1` (index 55).

### SQUARE_1 (2026-12-24)
- Translated `MizarCCL/SQUARE_1.lean` (index 55 of 368; 55/368 done): scheme `sch_RealContinuity`, both definitions (`def1`: `sq`; `def2`: `sqrt`), all 9 local lemmas (`lm1`–`lm9`), all 59 theorems (`th1`–`th59`, 0 canceled), and all cluster registrations and redefinitions (`min`, `max`, `sq`, `sqrt`).
- Wired `public import MizarCCL.SQUARE_1` into `MizarCCL.lean`.
- `lake build` passes with 0 errors and 0 warnings on `SQUARE_1`; no `sorry`, `admit`, or `axiom` outside `Challenge.lean`; `#print axioms` on `sch_RealContinuity`, `def2`, `th20`, `th40`, `th59` uses only `[propext, Classical.choice, Quot.sound]`.
- Next in `mizarccl_translation_order.yaml`: `NAT_1` (index 56).

### `NAT_1` (index 56)
- Added `MizarCCL/NAT_1.lean` and `public import MizarCCL.NAT_1` in `MizarCCL.lean`.
- 60 theorems (`th1`–`th60`, 0 canceled), 3 definitions (`def1`: `min*`, `def2`: mode `sequence of X`, `def3`: shift `s ^\ k`), 1 local lemma (`lm1`), 18 schemes (`sch_Ind`, `sch_NatInd`, `sch_DefbyInd`, `sch_CompInd`, `sch_Min`, `sch_Max`, `sch_Regr`, `sch_Ind1`, `sch_CompInd1`, `sch_Indfrom1`, `sch_LambdaRecEx`, `sch_LambdaRecExD`, `sch_RecUn`, `sch_RecUnD`, `sch_LambdaRecUn`, `sch_LambdaRecUnD`, `sch_MinIndex`, `sch_MinPred`), plus all cluster registrations and redefinitions.
- `lake build` passes with 0 errors and 0 warnings on `NAT_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `INT_1` (index 57)
- Added `MizarCCL/INT_1.lean` and `public import MizarCCL.INT_1` in `MizarCCL.lean`.
- 70 theorems (`th1`–`th37`, `th40`–`th72`; 2 canceled slots `th38`, `th39`), 10 definitions (`def1`: `INT` characterization; `def2`: `isInteger` / mode `Integer`; `def3`: `divides`; `def4`/`def5`: `are_congruent_mod`; `def6`: `floor`; `def7`: `ceil`; `def8`: `frac`; `def9`: `intDiv`; `def10`: `intMod`), 8 local lemmas (`lm1`–`lm8`), 8 schemes (`sch_SepInt`, `sch_IntIndUp`, `sch_IntIndDown`, `sch_IntIndFull`, `sch_IntMin`, `sch_IntMax`, `sch_FinInd`, `sch_FinInd2`), plus all cluster registrations and redefinitions.
- `lake build` passes with 0 errors and 0 warnings on `INT_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `RAT_1` (index 58)
- Added `MizarCCL/RAT_1.lean` and `public import MizarCCL.RAT_1` in `MizarCCL.lean`.
- 42 theorems (`th1`–`th3`, `th7`–`th45`; 3 canceled slots `th4`–`th6`), 4 definitions (`def1`: `RAT` characterization; `def2`: `isRational` / mode `Rational`; `def3`: `denominator`; `def4`: `numerator`), 7 local lemmas (`lm1`–`lm7`), plus all cluster registrations (closure of `RAT` under `+`, `-`, `*`, `/`, unary `-`, `"`).
- `lake build` passes with 0 errors and 0 warnings on `RAT_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `MEMBERED` (index 59)
- Added `MizarCCL/MEMBERED.lean` and `public import MizarCCL.MEMBERED` in `MizarCCL.lean`.
- 37 theorems (`th1`–`th37`, 0 canceled), 7 attribute definitions (`def1`–`def6` for `*-membered` and `isAddClosed`), 18 predicate redefinitions (`def7`–`def12` for `⊆`, plus `=` and `meets`), 6 separation schemes (`sch_CMSeparation`–`sch_NMSeparation`), plus all cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `MEMBERED`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `VALUED_0` (index 60)
- Added `MizarCCL/VALUED_0.lean` and `public import MizarCCL.VALUED_0` in `MizarCCL.lean`.
- 32 theorems (`th1`–`th32`, 0 canceled), 18 definitions/redefinitions (`def1`–`def6`: `*-valued` for relations; `def7`–`def12`: function redefinitions; `def13`–`def16`: `isIncreasing`, `isDecreasing`, `isNonDecreasing`, `isNonIncreasing`; `def17`: mode `isSubsequence`; `def18`: `isZeroed`), 1 local lemma (`lm1`), plus all cluster registrations and redefinitions.
- `lake build` passes with 0 errors and 0 warnings on `VALUED_0`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `COMPLEX1` (index 61)
- Added `MizarCCL/COMPLEX1.lean` and `public import MizarCCL.COMPLEX1` in `MizarCCL.lean`.
- 80 theorems (`th1`–`th80`, 0 canceled), 12 definitions/redefinitions (`def1`–`def12`: `Re`, `Im`, equality redef, `one_r` = `1r`, algebraic redefinitions `+`, `*`, `-`, `-ᶜ`, `⁻¹`, `/`, `conj` = `z*'`, `cabs` = `|.z.|`, `abs` synonym), 26 local lemmas (`lm1`–`lm26`), plus all cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `COMPLEX1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `ABSVALUE` (index 62)
- Added `MizarCCL/ABSVALUE.lean` and `public import MizarCCL.ABSVALUE` in `MizarCCL.lean`.
- 29 theorems (`th1`–`th18`, `th20`–`th30`; 1 canceled slot `th19`), 2 definitions (`def1` redefinition of `|.x.|` on reals, `def2` `sgn x` with projectivity), and cluster registrations (`sgn x -> integer`, `sgn x -> Real`).
- `lake build` passes with 0 errors and 0 warnings on `ABSVALUE`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `INT_2` (index 63)
- Added `MizarCCL/INT_2.lean` and `public import MizarCCL.INT_2` in `MizarCCL.lean`.
- 34 theorems (`th1`–`th34`, 0 canceled), 4 definitions (`def1` `lcm`, `def2` `gcd` with Bézout's identity `gcd_bezout`, `def3` `are_relative_prime`, `def4` `isPrime`), redefinition `abs a -> Element of NAT`, 9 local lemmas (`lm1`–`lm9`), and cluster registrations (`-n -> non natural`, `prime for Nat`, `non zero non prime for Nat`).
- `lake build` passes with 0 errors and 0 warnings on `INT_2`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `NAT_D` (index 64)
- Added `MizarCCL/NAT_D.lean` and `public import MizarCCL.NAT_D` in `MizarCCL.lean`.
- 70 theorems (`th1`–`th70`, 0 canceled), 5 redefinitions (`def1`–`def5`: `k div l`, `k mod l`, `k divides l`, `k lcm n`, `k gcd n`) plus `NAT` type redefinitions (including `i -' j`), 2 local lemmas (`lm1`–`lm2`), and 2 schemes (`sch_Euklides`, `sch_INDI`).
- `lake build` passes with 0 errors and 0 warnings on `NAT_D`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `BINOP_2` (index 65)
- Added `MizarCCL/BINOP_2.lean` and `public import MizarCCL.BINOP_2` in `MizarCCL.lean`.
- 10 theorems (`th1`–`th10`, 0 canceled), 24 definitions (`def1`–`def24`: unary/binary arithmetic operations on `COMPLEX`, `REAL`, `RAT`, `INT`, `NAT`), 22 schemes (`sch_FuncDefUniq`, `sch_BinOpDefuniq`, typed `*FuncDefUniq`/`*BinOpDefuniq`/`*Lambda2D`/`*LambdaD`), 12 local lemmas (`lm1`–`lm12`), and commutativity/associativity/`having_a_unity` cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `BINOP_2`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `XXREAL_1` (index 66)
- Added `MizarCCL/XXREAL_1.lean` and `public import MizarCCL.XXREAL_1` in `MizarCCL.lean`.
- 428 theorems (`th1`–`th428`, 0 canceled), 4 interval definitions (`def1`–`def4`: `closedInt`, `halfOpenR`, `halfOpenL`, `openInt`), 1 Dedekind completeness scheme (`sch_Conti`), and `ext-real-membered`, `real-membered`, `empty`, and `non empty` cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `XXREAL_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `CARD_2` (index 67)
- Added `MizarCCL/CARD_2.lean` and `public import MizarCCL.CARD_2` in `MizarCCL.lean`.
- 101 theorems (`th1`–`th101`, 0 canceled), 3 definitions (`def1` `cardAdd`, `def2` `cardMul`, `def3` `cardExp`) with commutativity of `cardAdd` and `cardMul`, 2 schemes (`sch_FinRegularity`, `sch_MaxFinSetElem`), 10 local lemmas (`lm1`–`lm10`), and all 4 cluster registrations (`[x, y]` non-natural, infinite cardinal `-> limit_ordinal`, `Union f -> finite` for `Function of A, Fin B`, `product f -> finite` for finite finite-yielding `f`).
- `lake build` passes with 0 errors and 0 warnings on `CARD_2`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `XXREAL_2` (index 68)
- Added `MizarCCL/XXREAL_2.lean` and `public import MizarCCL.XXREAL_2` in `MizarCCL.lean`.
- 96 theorems (`th1`–`th96`, 0 canceled), 12 definitions (`def1`–`def12`: `isMinorant`, `isMajorant`, `sup`, `inf`, `isLeftEnd`, `isRightEnd`, `isBoundedBelow`, `isBoundedAbove`, `isBounded`, `isRealBoundedBelow`, `isRealBoundedAbove`, `isRealBounded`), 1 scheme (`sch_FinInter`), 4 local lemmas (`lm1`–`lm3`, `lm5`), and all cluster registrations (including finite nonempty sets having left/right ends, bounded integer sets having left/right ends, real-bounded integer sets being finite, interval boundedness/sup/inf, and `max`/`min` of finite nonempty sets).
- `lake build` passes with 0 errors and 0 warnings on `XXREAL_2`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `XXREAL_3` (index 69)
- Added `MizarCCL/XXREAL_3.lean` and `public import MizarCCL.XXREAL_3` in `MizarCCL.lean`.
- 105 theorems (`th1`–`th105`, 0 canceled), 6 definitions (`def1`–`def6`: extended real `≤`, `extAdd`, `extNeg`, `extSub`, `extMul`, `extInv`, plus `extDiv`), 27 local lemmas (`lm1`–`lm27`), and all cluster registrations (non-real positive/negative existence, sign/order/realness closures for `+`, `-`, `*`, `"`, `/`).
- `lake build` passes with 0 errors and 0 warnings on `XXREAL_3`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `MEMBER_1` (index 70)
- Added `MizarCCL/MEMBER_1.lean` and `public import MizarCCL.MEMBER_1` in `MizarCCL.lean`.
- 235 theorems (`th1`–`th235`, 0 canceled), 24 definitions (`def1`–`def24`: pointwise negation, reciprocal, addition, subtraction, multiplication, division on extended-real-membered and complex-membered sets plus all 12 scalar-set variants), 5 local lemmas (`lm1`–`lm5`), and all cluster registrations (empty, non-empty, ext-real/complex/real/rational/integer/natural-membered closures, and real-set compatibility identifications).
- `lake build` passes with 0 errors and 0 warnings on `MEMBER_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `SUPINF_1` (index 71)
- Added `MizarCCL/SUPINF_1.lean` and `public import MizarCCL.SUPINF_1` in `MizarCCL.lean`.
- 9 theorems (`th1`–`th9`, 0 canceled), 4 definitions (`def1` `SetMajorant`, `def2` `SetMinorant`, `def3` `SUP`, `def4` `INF`) plus modes `isR_eal` and `isBoolDomain`, and all 5 cluster registrations (non-emptiness of `SetMajorant`, `SetMinorant`, `SUP`, `INF`, and existence of `bool_DOMAIN`).
- `lake build` passes with 0 errors and 0 warnings on `SUPINF_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `QUIN_1` (index 72)
- Added `MizarCCL/QUIN_1.lean` and `public import MizarCCL.QUIN_1` in `MizarCCL.lean`.
- 27 theorems (`th1`–`th27`, 0 canceled), 1 definition (`def1` `delta(a, b, c) = b^2 - 4 * a * c`), and 3 cluster registrations / redefinition (`delta_isComplex`, `delta_isReal`, `delta_REAL`).
- `lake build` passes with 0 errors and 0 warnings on `QUIN_1`; no `sorry`/`admit`/`axiom` anywhere outside `Challenge.lean`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `REALSET1` (index 73)
- Added `MizarCCL/REALSET1.lean` and `public import MizarCCL.REALSET1` in `MizarCCL.lean`.
- 8 theorems (`th1`–`th8`, 0 canceled), 7 definitions (`def1` `isPreserv`, `def2` `restrictBinOp` `R||A`, `def3` `is_Bin_Op_Preserv`, `def4` `isPresv`, `def5` `restrictPresv` `F|||A`, `def6` `isDnT`, `def7` `restrictDnT` `F!(A,x)`), and 3 cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `REALSET1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `CLASSES2` (index 74)
- Added `MizarCCL/CLASSES2.lean` and `public import MizarCCL.CLASSES2` in `MizarCCL.lean`.
- 73 theorems (`th1`–`th73`, 0 canceled), 5 definitions (`def1` `isUniversal` + mode `isUniverse`, `def2` `FinSETS`, `def3` `SETS`, `def4` `UniverseClosure`, `def5` `UNIVERSE`), 7 local lemmas (`lm1`–`lm7`), and all cluster registrations.
- Follows `CLASSES1` axiom-free discipline (`hasTarskiClass` / `hasAllTarskiClasses` passed as explicit hypotheses where Grothendieck's universe axiom is needed; `hasTarskiClass ∅` and `FinSETS = Rank ω` proved unconditionally in ZFC).
- `lake build` passes with 0 errors and 0 warnings on `CLASSES2`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `ORDINAL4` (index 75)
- Added `MizarCCL/ORDINAL4.lean` and `public import MizarCCL.ORDINAL4` in `MizarCCL.lean`.
- 38 theorems (`th1`–`th38`, 0 canceled), 1 main definition (`def1` `concat` `fi ^ psi`), modes `isOrdinalOf` (`Ordinal of W`) and `isOrdinalSequenceOf` (`Ordinal-Sequence of W`), constants `zeroOf` (`0-element_of W`) and `oneOf` (`1-element_of W`), closure redefinitions (`apply_isOrdinalOf`, `comp_isOrdinalSequenceOf`, `succ_isOrdinalOf`, `add_isOrdinalOf`, `mul_isOrdinalOf`), 2 schemes (`sch_CriticalNumber`, `sch_UOSLambda`), and all cluster registrations (`last_isOrdinal`, `concat_isOrdinalSequence`, `concat_rng_subset`, `on_nonempty`, `isOrdinalSequence_of_isOrdinalSequenceOf`).
- `lake build` passes with 0 errors and 0 warnings on `ORDINAL4`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `FINSEQ_1` (index 76)
- Added `MizarCCL/FINSEQ_1.lean` and `public import MizarCCL.FINSEQ_1` in `MizarCCL.lean`.
- 90 theorems (`th1`–`th90`, 0 canceled), definitions `Seg` (`def1`), `isFinSequenceLike` (`def2`), `isFinSequence`, `len` (`def3`), `isFinSequenceOf` (`def4`), `singletonSeq` `<*x*>` (`def5`/`def8`), `emptySeq` `<*>D` (`def6`), `concat` `p ^ q` (`def7`), `pairSeq` `<*x,y*>` (`def9`), `tripleSeq` `<*x,y,z*>` (`def10`), `finSeqs` `D*` (`def11`), `isFinSubsequenceLike` (`def12`), `isFinSubsequence`, `Sgm` (`def13`), `Seq` (`def14`), `cut` `p | m` (`def15`), `transClosure` `R[*]` (`def16`), `isFinSequenceMembered` (`def18`), 6 schemes (`sch_SeqEx`, `sch_SeqLambda`, `sch_IndSeq`, `sch_SepSeq`, `sch_SeqDEx`, `sch_FinSegRng`), and all cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `FINSEQ_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `RECDEF_1` (index 77)
- Added `MizarCCL/RECDEF_1.lean` and `public import MizarCCL.RECDEF_1` in `MizarCCL.lean`.
- 0 theorems, 1 lemma (`lm1`), 1 redefinition (`redef_naturalValued_apply`), and all 18 schemes (`sch_RecEx`, `sch_RecExD`, `sch_FinRecEx`, `sch_FinRecExD`, `sch_SeqBinOpEx`, `sch_LambdaSeqBinOpEx`, `sch_FinRecUn`, `sch_FinRecUnD`, `sch_SeqBinOpUn`, `sch_LambdaSeqBinOpUn`, `sch_DefRec`, `sch_LambdaDefRec`, `sch_DefRecD`, `sch_LambdaDefRecD`, `sch_SeqBinOpDef`, `sch_LambdaSeqBinOpDef`, `sch_SeqExD`, `sch_FinRecExD2`).
- `lake build` passes with 0 errors and 0 warnings on `RECDEF_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `VALUED_1` (index 78)
- Added `MizarCCL/VALUED_1.lean` and `public import MizarCCL.VALUED_1` in `MizarCCL.lean`.
- 39 theorems (`th1`–`th39`, 0 canceled), all 15 definitions (`fadd` `def1`, `sadd` `def2`, `fsubr` `def3`, `fmul` `def4`, `smul` `def5`, `fneg` `def6`, `finv` `def7`, `fsq` `def8`, `fsub` `def9`, `fdiv` `def10`, `fabs` `def11`, `Shift` `def12`, `LastLoc` `def13`, `CutLastLoc` `def14`, `FirstLoc` `def15`), and all cluster registrations.
- `lake build` passes with 0 errors and 0 warnings on `VALUED_1`; no `sorry`/`admit`/`axiom`; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### `FINSEQ_2` (index 79)
- File: `MizarCCL/FINSEQ_2.lean` (~1,790 lines), wired into `MizarCCL.lean`.
- Coverage: 146 theorems (`th1`–`th146`, 0 canceled), 7 definitions (`idseq` `def1`, `constSeq` `i |-> a` `def2`, `isFinSequenceSetOf` `def3`, `isTupleOf` `def4`, `tuplesOn` `i-tuples_on D`, `manySortedProd` `M#` `def5`, `starMapsTo` `*-->a` `def6`), 2 schemes (`sch_SeqLambdaD`, `sch_IndSeqD`), and cluster registrations.
- Verified: full `lake build` passes with 0 errors and 0 warnings on `MizarCCL.FINSEQ_2`, 0 `sorry`/`admit`/`axiom`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

### `SEQ_1` (index 80)
- File: `MizarCCL/SEQ_1.lean` (~840 lines), wired into `MizarCCL.lean`.
- Coverage: 54 theorems (`th1`–`th56`; `th28` and `th34` canceled in MML), 2 definitions (`isRealSequence` mode `Real_Sequence`, `isNonZero`), 1 redefinition (`redef_realValued_apply`), 1 registration (`nonZero_partFunc_NAT_REAL_exists`), 4 schemes (`sch_ExRealSeq`, `sch_PartFuncExD9`, `sch_LambdaPFD9`, `sch_UnPartFuncD9`), and 1 lemma (`lm1`).
- Verified: full `lake build` passes with 0 errors and 0 warnings on `MizarCCL.SEQ_1`, 0 `sorry`/`admit`/`axiom`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

### `COMSEQ_1` (index 81)
- File: `MizarCCL/COMSEQ_1.lean` (~615 lines), wired into `MizarCCL.lean`.
- Coverage: 49 theorems (`th1`–`th50`; `th28` canceled in MML), 2 definitions (`isComplexSequence` mode `Complex_Sequence`, `isNonZero` synonym), 1 scheme (`sch_ExComplexSeq`), 1 registration (`nonZero_complexSequence_exists`).
- Verified: full `lake build` passes with 0 errors and 0 warnings on `MizarCCL.COMSEQ_1`, 0 `sorry`/`admit`/`axiom`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

### `XBOOLEAN` (index 82)
- File: `MizarCCL/XBOOLEAN.lean` (~1,080 lines), wired into `MizarCCL.lean`.
- Coverage: 147 theorems (`th1`–`th147`, 0 canceled), 12 definitions (`FALSE` `def1`, `TRUE` `def2`, `isBoolean` `def3`, `bnot` `def4`, `band` `def5`, `bor` `def6`, `bimp` `def7`, `biff` `def8`, `bnand` `def9`, `bnor` `def10`, `bxor` `def11`, `bdiff` `def12`), and all cluster registrations.
- Verified: full `lake build` passes with 0 errors and 0 warnings on `MizarCCL.XBOOLEAN`, 0 `sorry`/`admit`/`axiom`, standard axioms `[propext, Classical.choice, Quot.sound]` only.

### EQREL_1 (index 83) — COMPLETE
- `MizarCCL/EQREL_1.lean` (~1,520 lines), wired into `MizarCCL.lean`.
- Translated all 70 numbered theorems (`th1`–`th70`, 0 canceled), 14 definitions (`nabla` `def1`, `isTolerance`, `isEquivalenceRelation`, `eqJoin` `def2`, `Class`, `Classes` `def3`, `isPartition` `def4`, `SmallestPartition` `def5`, `EqClass` `def6`, `isFamilyClass`, `isPartitionMembered` `def7`, `isPartFamily`, `Intersection` `def8`, `proj` `def9`), 1 scheme (`sch_ExEqRel`), 3 lemmas (`lm1`–`lm3`), and cluster registrations.
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `EQREL_1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### COMSEQ_2 (index 84) — COMPLETE
- `MizarCCL/COMSEQ_2.lean` (~1,150 lines), wired into `MizarCCL.lean`.
- Translated all 31 active theorems (`th1`–`th10`, `th12`, `th14`, `th16`, `th18`, `th20`, `th22`, `th24`, `th26`, `th28`, `th30`, `th32`–`th35`, `th37`–`th39`, `th41`–`th43`, `th45`; 14 canceled in MML), 6 definitions (`conj` / `def1`, redef `def2`, `isBounded` / `def3`, redef `def4`, `isConvergent` / `def5`, `lim` / `def6`), and all cluster registrations.
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `COMSEQ_2`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### SEQ_2 (index 85) — COMPLETE
- `MizarCCL/SEQ_2.lean` (~590 lines), wired into `MizarCCL.lean`.
- Translated all 35 numbered theorems (`th1`–`th35`, 0 canceled), 6 active definitions (`isBoundedAbove` / `def1`, `isBoundedBelow` / `def2`, redefinitions `def3`, `def4`, `def6`, `lim` / `def7`; `def5` canceled in MML), and all cluster registrations.
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `SEQ_2`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.
- `MizarCCL/FINSEQOP.lean` — `FINSEQOP` (index 86): 89 theorems (`th1`–`th89`, 0 canceled), 4 definitions (`isInverseOpWrt` `def1`, `isHavingAnInverseOp` `def2`, `theInverseOpWrt` `def3`, `binComp` `def4`); full `lake build` green (0 errors, 0 warnings), 0 `sorry`/`admit`/`axiom`.

### FINSEQ_3 (index 87) — COMPLETE
- `MizarCCL/FINSEQ_3.lean` (~2,830 lines), wired into `MizarCCL.lean`.
- Translated all 150 active numbered theorems (`th1`–`th152`, with `th27`–`th28` canceled in MML) and all 4 definitions (`subseqDiff` `p - A` / `def1`, `Del` / `def2`, `ExtendRel` / `def3`, `isRepresentativesFS` / `def4`).
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `FINSEQ_3`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### MARGREL1 (index 88) — COMPLETE
- `MizarCCL/MARGREL1.lean` (~660 lines), wired into `MizarCCL.lean`.
- Translated all 21 active numbered theorems (`th1`–`th9`, `th11`–`th22`; `th10` canceled in MML), all 3 schemes (`sch_relexist`, `sch_relDexist`, `sch_relDexist2`), and all 26 definitions/redefinitions (`def1`–`def26`: `isRelation`, `theArityOf`, `isRelationLength`, `isRelationOf`, `isRelationOfLen`, `relationsOn`, `emptyRel`, `BOOLEAN`, `ALL`, `isBooleanValued`, `fnot`, `fand`, `isHomogeneous`, `isQuasiTotal`, `isPFuncFinSequence`, `isHomogeneousPFS`, `isQuasiTotalPFS`, `arity`, `isPFuncsDomHQN`).
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `MARGREL1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### TOLER_1 (index 89) — COMPLETE
- `MizarCCL/TOLER_1.lean` (~580 lines), wired into `MizarCCL.lean`.
- Translated all 40 numbered theorems (`th1`–`th40`, 0 canceled), all 4 definitions (`isTolSet` / `def1`, `isTolClassLike` / `def2`, `TolSets` / `def3`, `TolClasses` / `def4`), modes/synonyms (`isTolClass`, `neighbourhood`), 1 scheme (`sch_ToleranceEx`), and cluster registrations.
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `TOLER_1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### TREES_1 (index 90) — COMPLETE
- `MizarCCL/TREES_1.lean` (~1,440 lines), wired into `MizarCCL.lean`.
- Translated all 56 numbered theorems (`th1`–`th56`, 0 canceled) and all 14 definitions (`def1`–`def14`: prefix characterization, `ProperPrefixes`, `isTreeLike`, `isTree`, `elementaryTree`, `Leaves`, `subtree` `T|p`, `isLeaf`, `isSubtree`, `withReplacement`, `isAntiChainOfPrefixesLike`, `isAntiChainOfPrefixesOf`, `height`, `width`, `TrivialInfiniteTree`).
- Verification: full `lake build` exits 0 (0 errors, 0 warnings on `TREES_1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

- **`FINSEQ_4` (index 91)** — `MizarCCL/FINSEQ_4.lean` (1,947 lines): 89 active numbered theorems (`th1`–`th76`, `th78`, `th80`–`th91`; `th77` and `th79` canceled in MML), 8 definitions (`isOneToOneAt` `def1`, `justOnceValues` `def2`, `invAt` `f <- y` `def3`, `indexOf` `x..p` `def4`, `prefixBefore` `p -| x` `def5`, `suffixAfter` `p |-- x` `def6`, `quadSeq` `<*x1,x2,x3,x4*>` `def7`, `quintSeq` `<*x1,x2,x3,x4,x5*>` `def8`), and 2 schemes (`sch_Sch1`, `sch_PiLambdaD`). Wired into `MizarCCL.lean`, full `lake build` green (99 jobs, 0 errors, 0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

### FINSOP_1 (index 92) — COMPLETE
- `MizarCCL/FINSOP_1.lean` (1,383 lines), wired into `MizarCCL.lean`.
- Translated all 21 numbered theorems (`th1`–`th21`, 0 canceled), 1 definition (`foldOp` / `g "**" F` / `def1`), and 2 redefinitions (`override_isFunctionOf`, `findom_mem_Fin`), covering step-function uniqueness (`th1`–`th2`), equivalence with `SETWISEO.setwiseFold` (`th3`), concatenation and associativity laws (`th4`–`th6`), permutation and one-to-one range invariance (`th7`–`th8`), pointwise binary-operation lifting (`th9`), empty/singleton/pair/constant/length-1/length-2 folds (`th10`–`th16`, `th20`–`th21`), and distributivity/homomorphism/product-tuple laws (`th17`–`th19`).
- Verification: full `lake build` exits 0 (100 jobs, 0 errors, 0 warnings on `FINSOP_1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### SETWOP_2 (index 93) — COMPLETE
- `MizarCCL/SETWOP_2.lean` (1,784 lines), wired into `MizarCCL.lean`.
- Translated all 41 numbered theorems (`th1`–`th41`, 0 canceled), 1 definition (`padSeq` / `[#](p, d)` / `def1`), and 2 redefinitions (`finSeg_mem_Fin`, `def2`), covering finite-subset folding laws (`th1`–`th4`), bijective reindexing and restriction invariance (`th5`–`th8`), interchange/distributivity/homomorphism/inverse laws for `SETWISEO.setwiseFold` (`th9`–`th19`), `[#](p, d)` padding properties (`th20`–`th24`), and constant-tuple, homomorphism, interchange, and distributivity laws for `FINSOP_1.foldOp` on sequences and `i`-tuples (`th25`–`th41`).
- Verification: full `lake build` exits 0 (101 jobs, 0 errors, 0 warnings on `SETWOP_2`), 0 `sorry`/`admit`/`axiom`, `#print axioms` spot-checks return only `[propext, Classical.choice, Quot.sound]`.

### `RFUNCT_1` (index 94)
- **File**: `MizarCCL/RFUNCT_1.lean` (1,927 lines), wired into `MizarCCL.lean`.
- **Translated**: 94 theorems (`th1`–`th94`, 0 canceled), 2 definitions (`pdiv` / `def1`, `pinv` / `def2`), 5 redefinitions (`pdiv_isPartFunc_COMPLEX`, `pdiv_isPartFunc_REAL`, `pinv_isPartFunc_COMPLEX`, `pinv_isPartFunc_REAL`, `chi_isPartFunc_REAL`).
- **Verification**: Full `lake build` green (102 jobs, 0 errors, 0 warnings on `RFUNCT_1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

### `RVSUM_1` (index 95)
- **File**: `MizarCCL/RVSUM_1.lean` (2,339 lines), wired into `MizarCCL.lean`.
- **Translated**: 145 theorems (`th1`–`th145`, 0 canceled), 6 definitions (`sqrreal` / `def2`, `rmultreal` / `def3`, `Sum` / `def10`, `Product` / `def13`, `dot` / `def16`, `areOrthogonal` / `def17`), and 19 redefinitions (pointwise `fadd`/`fneg`/`fsub`/`smul`/`fsq`/`fmul` on real finite sequences and `i`-tuples, plus `diffreal` and `FUNCOP_1`/`FUNCT_1` equivalences).
- **Verification**: Full `lake build` green (103 jobs, 0 errors, 0 warnings on `RVSUM_1`), 0 `sorry`/`admit`/`axiom`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

### `NEWTON` (index 96)
- **File**: `MizarCCL/NEWTON.lean` (1,907 lines), wired into `MizarCCL.lean`.
- **Translated**: 89 theorems (`th1`–`th89`, 0 canceled), 8 definitions (`pow` / `def1`, `fact` / `def2`, `choose` / `def3`, `inPower` / `def4`, `newtonCoeff` / `def5`, `SetPrimes` / `def6`, `SetPrimenumber` / `def7`, `primenumber` / `def8`), 1 mode (`isPrimeNat`), 5 redefinitions, and 1 scheme (`sch_Euklides9`).
- **Verification**: Full `lake build` green (104 jobs, 0 errors, 0 warnings on `NEWTON`), 0 `sorry`/`admit`/`axiom`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

### 97. `CARD_4` — Countable Sets and Hessenberg's Theorem (`vendor/mml/card_4.miz`)
- **Module**: `MizarCCL/CARD_4.lean` (1256 lines), imported by `MizarCCL.lean`.
- **Coverage**: 24 theorems (`th1`–`th24`, 0 canceled), 0 definitions/redefinitions, 3 schemes (`sch_FraenCoun1`, `sch_FraenCoun2`, `sch_FraenCoun3`).
- **Highlights**: Countability of finite sets, `omega`, binary products, `n`-tuples, countable unions of countable sets (`th11`), `D*` for countable `D` (`th13`), and Fraenkel-style countable comprehension schemes; Cantor pairing injectivity `th4` (`2*n + (n+m)*(n+m+1)`, proved via `NAT_1` without division) giving `NAT × NAT ≈ NAT` (`th5`) and `omega * omega = omega` (`th6`); full Zorn's-lemma (`ORDERS_1.th65`) proof of Hessenberg's theorem `M * M = M` for every infinite cardinal `M` (`th15`), plus cardinal multiplication absorption/strict monotonicity (`th16`–`th22`) and `card (n-tuples_on D) = card D = card (D*)` for infinite `D` (`th23`–`th24`).
- **Verification**: Full `lake build` green (105 jobs, 0 errors, 0 warnings on `CARD_4`), 0 `sorry`/`admit`/`axiom`, `#print axioms` standard (`[propext, Classical.choice, Quot.sound]`).

### 98. `CARD_5` — On Powers of Cardinals (`vendor/mml/card_5.miz`)
- **Module**: `MizarCCL/CARD_5.lean` (1588 lines), imported by `MizarCCL.lean`.
- **Coverage**: 39 theorems (`th1`–`th39`, 0 canceled), 3 definitions (`cf` / `def1`, `powerfuncOf` / `def2`, `isRegular` / `def3`), 1 mode (`isAleph`), 0 redefinitions, 0 schemes.
- **Highlights**: Successor cardinal `nextcard` and `aleph` identities (`th1`–`th4`), canonical order-isomorphism ordinal sequences for subsets of ordinals (`th5`–`th7`), cardinal exponentiation laws including `(2^M)^N = 2^(M*N)`, `M^N = 2^N` for `2 <= M <= 2^N`, and `(N^+)^M = N^+ * N^M` (`th8`–`th15`), cofinality `cf X` existence, cardinality, idempotence `cf (cf X) = cf X`, König's strict inequalities `X < X^(cf X)` and `cf(M^N) > N` (`th16`–`th26`), regular vs. irregular cardinals (`omega`, `nextcard M`, `cf M` regular; `aleph_omega` irregular, `th27`–`th31`), the limit-cardinal power-sum formulas (`th32`–`th35`), and finite/singleton/omega order types (`th36`–`th39`).
- **Verification**: Full `lake build` green (106 jobs, 0 errors, 0 warnings on `CARD_5`), 0 `sorry`/`admit`/`axiom`, `#print axioms` standard (`[propext, Classical.choice, Quot.sound]`).

### 99. `TREES_2` — König's Lemma (`vendor/mml/trees_2.miz`)
- **Module**: `MizarCCL/TREES_2.lean` (2255 lines), imported by `MizarCCL.lean`.
- **Coverage**: 40 theorems (`th1`–`th40`, 0 canceled), 12 definitions (`isFiniteOrder`, `isChain`, `isLevel`, `succ`, `level`, `isBranchLike`/`isBranch`, `isDecoratedTreeLike`/`isDecoratedTree`/`isDecoratedTreeOf`, `Leaves`, `subtree`, `withReplacement`, `branchdeg`), 3 redefinitions (`def1`, `apply_mem_D`, `Leaves_subset`), and 10 schemes (`sch_TreeStructInd`, `sch_FraenkelCard`, `sch_FraenkelFinCard`, `sch_FuncExOfMinNat`, `sch_InfiniteChain`, `sch_DTreeEx`, `sch_DTreeLambda`, `sch_DTreeStructEx`, `sch_DTreeStructFinEx`, `sch_DTreeStructEx_pred`).
- **Highlights**: Prefix comparability and tree structural induction (`th1`–`th8`, `sch_TreeStructInd`), replacement commutativity (`th8`), levels and successor antichains (`th9`–`th18`), chain-to-branch extension via Kuratowski–Zorn (`ORDERS_1.th65`, `th28`), König's Lemma for finitely-branching and finite-order trees (`th29`–`th30`), decorated trees, subtrees, replacements, and `c=`-linear unions (`th31`–`th36`), structural decorated-tree existence schemes via path-trace recursion (`sch_DTreeStructEx_pred`, `sch_DTreeStructEx`, `sch_DTreeStructFinEx`), and Addenda (`branchdeg`, `th37`–`th40`).
- **Verification**: Full `lake build` green (107 jobs, 0 errors, 0 warnings on `TREES_2`), 0 `sorry`/`admit`/`axiom`, `#print axioms` standard (`[propext, Classical.choice, Quot.sound]`).

---

## 100. `VALUED_2` (`MizarCCL/VALUED_2.lean`, index 100)

- **Source**: `vendor/mml/valued_2.miz` (5,811 lines, 97 theorems, 48 core definitions, 1 explicit function-valued redefinition, 0 schemes).
- **Lean file**: `MizarCCL/VALUED_2.lean` (~1,580 lines), imported in `MizarCCL.lean`.
- **Contents**:
  - Domain family `DOMS` (`def1`) and 6 `*-functions-membered` attributes (`def2`–`def7`, complex / ext-real / real / rational / integer / natural functions-membered).
  - 12 function spaces `COMPLEX_PFuncs`/`COMPLEX_Funcs`, `ExtREAL_PFuncs`/`ExtREAL_Funcs`, `REAL_PFuncs`/`REAL_Funcs`, `RAT_PFuncs`/`RAT_Funcs`, `INT_PFuncs`/`INT_Funcs`, `NAT_PFuncs`/`NAT_Funcs` (`def8`–`def19`).
  - 6 `*-functions-valued` relation attributes (`def20`–`def25`).
  - Complex-valued function scalar division `fdivc` `f (/) c` (`def26`, `fdivc_apply`), together with all 34 first-level complex-function algebraic identities `th1`–`th44` (addition/subtraction/negation/multiplication/division with scalars and functions, `|c (#) g| = |c| (#) |g|`, `|g (/) c| = |g| (/) |c|`, `(c1 * c2) (#) g`, distributivity, and scalar-quotient identities).
  - 16 lifted function-of-functions operations (`def27`–`def48`): unary `fneg2` (`[-]`), `fnegArg` (`{-}`), `finv2` (`["]`), `fabs2` (`|. .|`); scalar-lifted `fsadd2` (`[+]`), `fssub2` (`[-]`), `fsmul2` (`[#]`), `fsdiv2` (`[/]`); function-lifted `ffadd2` (`[+]`), `ffsub2` (`[-]`), `ffmul2` (`[#]`), `ffdiv2` (`[/]`); and binary lifted `f2add` (`[+]`), `f2sub` (`[-]`), `f2mul` (`[#]`), `f2div` (`[/]`), plus `VALUED_2:redef` (`def39`-`def48` range-typing).
  - All 53 lifted-operation algebraic theorems `th45`–`th97` (associativity, commutativity, distributivity, negation, inversion, and absolute-value laws for lifted scalar/function/binary operations).
- **Verification**: Full `lake build` succeeded (108 jobs, 0 errors, 0 warnings on `VALUED_2`); `sorry`/`admit`/`axiom` scan clean; `#print axioms` on `th1`, `th9`, `th33`, `th44`, `th58`, `th73`, `th87`, `th97` uses only `[propext, Classical.choice, Quot.sound]`.

---

## 101. `SEQM_3` (`MizarCCL/SEQM_3.lean`, index 101)

- **Source**: `vendor/mml/seqm_3.miz` (1,739 lines, 46 theorems, 1 new definition, 9 redefinitions, 0 schemes).
- **Lean file**: `MizarCCL/SEQM_3.lean` (~1,490 lines), imported in `MizarCCL.lean`.
- **Contents**:
  - Redefinitions `def1`–`def4` of `increasing`, `decreasing`, `non-decreasing`, `non-increasing` for `NAT`-defined `REAL`-valued functions, and attribute `isMonotone` (`def5`).
  - All monotone sequence characterizations `th1`–`th12` (pairwise `n < m` / `n ≤ m`, offset `n + 1 + k` / `n + k`, comparison with `seq.0`), cluster registration `constant_isNonDecreasing_and_NonIncreasing`, `th13` (`sequence of NAT` characterization), and step-1 redefinitions `def6`–`def9`.
  - `th14` (`n ≤ Nseq.n` for increasing `NAT`-sequences) and shift commutation `th15`–`th21` (`+`, unary `-`, binary `-`, `"`, `(#)`, `/"`, `r (#)`).
  - Subsequence preservation `th22`–`th29` (monotonicity and boundedness) and scalar-multiplication/addition preservation `th30`–`th39`, plus `th40` (`id NAT` is increasing and natural-valued).
  - Discrete step & `FinSequence` theorems `th41`–`th44` (`|r - s| = 1`, `|i - j| + |n - m| = 1`, `1 < n`, `Del(f, n).k`), `FinSequence` constant redefinition `def10`, and discrete intermediate-value / last-occurrence theorems `th45`–`th46`.
- **Verification**: Full `lake build` succeeded (109 jobs, 0 errors, 0 warnings on `SEQM_3`); `sorry`/`admit`/`axiom` scan clean; `#print axioms` on `th1`, `th14`, `th22`, `th34`, `th41`, `th44`, `th45`, `th46` uses only `[propext, Classical.choice, Quot.sound]`.

---

## 102. `RFINSEQ` (`MizarCCL/RFINSEQ.lean`, index 102)

- **Source**: `vendor/mml/rfinseq.miz` (2,111 lines, 33 theorems, 7 lemmas, 2 new definitions, 2 redefinitions, 0 schemes, 0 canceled).
- **Lean file**: `MizarCCL/RFINSEQ.lean` (2,314 lines), imported in `MizarCCL.lean`.
- **Contents**:
  - Fiberwise equipotence of finite sequences `th1`–`th5` (concatenation, swap, equal length and domain, permutation characterization, restriction to a finite set).
  - `drop` (`f /^ n`, `def1`) with `th6`–`th8`, and `th9` (fiberwise equipotent real finite sequences have equal `Sum`).
  - `MIM` (`def2`) with `th10`–`th17`.
  - Redefinition `def3` of `non-increasing` by consecutive terms, `th18`–`th21`, `lm4`.
  - `th22` (every finite sequence of REAL is fiberwise equipotent to a non-increasing one), `lm7`, `th23` (uniqueness).
  - `th24`–`th33` (inverse images under scalar multiplication, one-to-one functions with equal ranges, `f /^ len f = {}`, value swap, drop length, index correspondence, left concatenation, middle-interval correspondence, integer sequences).
  - `lm1`, `lm2`, `lm5`, `lm6` are induction steps folded into the proofs of `th5` and `th22`.
- **Verification**: Full `lake build` succeeded (110 jobs, 0 errors, 0 warnings on `RFINSEQ`); `sorry`/`admit`/`axiom` scan clean; `#print axioms` on `th9`, `th22`, `th28`, `th32`, `th33` uses only `[propext, Classical.choice, Quot.sound]`.

---

## 103. `SEQ_4` (`MizarCCL/SEQ_4.lean`, index 103)

- **Source**: `vendor/mml/seq_4.miz` (3,996 lines, 143 active theorems + 1 canceled (`SEQ_4:63`), 21 definitions, 1 redefinition (`min_mem_NAT`), 0 schemes).
- **Lean file**: `MizarCCL/SEQ_4.lean` (3,514 lines), imported in `MizarCCL.lean`.
- **Contents**:
  - Real set bounds `upperBound` / `lowerBound` (`def1`–`def2`), `th1`–`th12`, and epsilon-approximation helpers (`sup_approx`, `inf_approx`).
  - Shift limits and constant/monotone/subsequence convergence `th13`–`th38` (including `nondec_boundedAbove_convergent`, `noninc_boundedBelow_convergent`, `monotone_bounded_convergent`).
  - Monotone subsequence theorem (`th39`, via `RECDEF_1.sch_RecExD` and `NAT_1.sch_Min`), Bolzano–Weierstrass (`th40`), Cauchy completeness criterion (`th41`), and sequence/sup-inf relations (`th42`–`th48`).
  - Complex `n`-tuple space `COMPLEXn` (`def10`), `zeroC` (`def11`), pointwise complex vector operations `addcomplex`/`compcomplex`/`diffcomplex`/`multcomplex`/`cmultcomplex`/`abscomplex` (`def4`–`def9`), and vector-space identities (`th49`–`th88`, with `SEQ_4:63` recorded as canceled).
  - Euclidean norm `cnorm` (`def12`), Cauchy–Schwarz and triangle inequalities (`th89`–`th105`), point-to-set and set-to-set distances `distPointSet`/`distSetSet` (`def13`–`def14`), open/closed sets `isOpen`/`isClosed`/`ComplexOpenSets` (`def15`–`def20`), and metric/topological properties (`th106`–`th132`).
  - Finite real-subset extrema (`th133`), `FinSequence` index/concatenation properties (`th134`–`th136`), increasing `FinSequence of REAL` existence/uniqueness (`th137`–`th141`), `Incr` (`def21`), union bounds (`th142`–`th143`), and `upper_bound` domination (`th144`).
- **Verification**: Full `lake build` succeeded (111 jobs, 0 errors, 0 warnings on `SEQ_4`); `sorry`/`admit`/`axiom` scan clean; `#print axioms` on `th39`, `th40`, `th41`, `th98`, `th133`, `th140`, `th141`, `th144` uses only `[propext, Classical.choice, Quot.sound]`.

---

## 104. `RCOMP_1` (`MizarCCL/RCOMP_1.lean`, index 104)

- **Source**: `vendor/mml/rcomp_1.miz` (1,330 lines, 23 theorems, 4 definitions, 4 redefinitions, 4 registrations, 0 schemes, 0 canceled).
- **Lean file**: `MizarCCL/RCOMP_1.lean` (1,138 lines), imported in `MizarCCL.lean`.
- **Contents**:
  - Real-subset interval redefinitions (`closedInt_subset_REAL`, `openInt_subset_REAL`, `halfOpenR_subset_REAL`, `halfOpenL_subset_REAL`) and absolute-value interval characterizations (`th1`–`th3`).
  - Sequential definitions `isCompact` (`def3`), `isClosed` (`def4`), `isOpen` (`def5`), and `isNeighbourhood` (`def6`), plus cluster registrations (`openInt_isOpen`, `compact_isClosed`, `exists_open_subset_REAL`, `neighbourhood_isOpen`).
  - Closed/compact/open interval properties (`th4`–`th7`), compact implies closed (`th8`), Heine–Borel equivalence (`th9`–`th11`), extrema attainment in closed/compact sets (`th12`–`th14`), and interval characterization of compact interval-convex sets (`th15`).
  - Neighbourhood properties and open-set characterization (`th16`–`th20`), non-attainment of extrema in open sets (`th21`–`th22`), and interval characterization of open bounded interval-convex sets (`th23`).
- **Verification**: Full `lake build` succeeded (112 jobs, 0 errors, 0 warnings on `RCOMP_1`); `sorry`/`admit`/`axiom` scan clean; `#print axioms` on `th1`, `th6`, `th10`, `th11`, `th12`, `th15`, `th18`, `th23` uses only `[propext, Classical.choice, Quot.sound]`.

---

## 105. `RFUNCT_2` (`MizarCCL/RFUNCT_2.lean`, index 105)

- **Source**: `vendor/mml/rfunct_2.miz` (1,925 lines, 52 theorems, 1 definition (`isMonotone`), 4 redefinitions (`def1`–`def4`), 10 registrations, 0 schemes, 0 canceled).
- **Lean file**: `MizarCCL/RFUNCT_2.lean` (1,278 lines), imported in `MizarCCL.lean`.
- **Contents**:
  - Sequence difference characterization (`th1`), subsequence composition with arithmetic operations (`th2`–`th6`), and non-positive limit (`th7`).
  - Composition `h /* seq` (`FUNCT_2.composeAlong`) with `PartFunc` arithmetic, negation, absolute value, partial reciprocal `pinv`, totality, and domain restrictions (`th8`–`th16`).
  - Restriction of one-to-one functions and inverse of restriction `(h | X)" = (h") | (h.:X)` (`restrict_isOneToOne`, `th17`), plus constant-function criteria via `upperBound = lowerBound` (`th18`–`th19`).
  - Monotonicity redefinitions (`def1`–`def4`), `isMonotone` (`def5`), restriction characterizations (`th20`–`th25`), cluster registrations, disjoint/intersection/subset monotonicity (`th26`–`th31`), scalar multiplication and sum monotonicity (`th32`–`th42`), singleton restrictions, identity, negation, and injectivity/inverse monotonicity on closed intervals `[.p, g.]` (`th43`–`th52`).
- **Verification**: Full `lake build` succeeded (113 jobs, 0 errors, 0 warnings on `RFUNCT_2`); `sorry`/`admit`/`axiom` scan clean; `#print axioms` on `th2`, `th8`, `th17`, `th18`, `th27`, `th37`, `th50`, `th52` uses only `[propext, Classical.choice, Quot.sound]`.

### PREPOWER (index 106)
- **File**: `MizarCCL/PREPOWER.lean` (2,619 lines), imported in `MizarCCL.lean`.
- **Coverage**: 100 theorems (`th1`–`th100`, 0 canceled), 7 active definitions/modes (`GeoSeq`/`def1`, `nRoot`/`def2`, `powZ`/`def3`, `powQ`/`def4`, `isRationalSequence`, `powQSeq`/`def6`, `powR`/`def7`, with canceled `PREPOWER:def 5` recorded as a comment), 4 redefinitions (`nRoot_isReal`, `powZ_isReal`, `powQ_isReal`, `powR_isReal`), 4 registrations (`abs_int_isNatural`, `powZ_isReal`, `powQ_isReal`, `exists_rational_sequence`), 0 schemes.
- **Verification**: Full `lake build` green (114 jobs, 0 errors, 0 warnings on `PREPOWER`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### FINSEQ_5 (index 107)
- **File**: `MizarCCL/FINSEQ_5.lean` (1,482 lines), imported in `MizarCCL.lean`.
- **Coverage**: 84 theorems (`th1`–`th84`, 0 canceled), 4 definitions (`cutBefore`/`def1`, `cutAfter`/`def2`, `Rev`/`def3`, `Ins`/`def4`), 1 redefinition (`rev_isFinSequenceOf`), 11 registrations (`empty_isOneToOne`, `cutBefore_isFinSequenceOf`, `cutAfter_isFinSequenceOf`, `rev_isFinSequence`, `rev_isFinSequenceOf`, `rev_isOneToOne`, `rev_empty`, `rev_nonempty`, `ins_isFinSequence`, `ins_isFinSequenceOf`, `ins_nonempty`), 0 schemes.
- **Verification**: Full `lake build` green (115 jobs, 0 errors, 0 warnings on `FINSEQ_5`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### REWRITE1 (index 108)
- **File**: `MizarCCL/REWRITE1.lean` (1,905 lines), imported in `MizarCCL.lean`.
- **Coverage**: 65 theorems (`th1`–`th65`, 0 canceled), 27 definitions (`forgetConcat`/`def1`, `isRedSequence`/`def2`, `reduces`/`def3`, `areConvertible`/`def4`, `isNormalForm`/`def5`, `isNormalFormOf`/`def6`, `areConvergent`/`def7`, `areDivergent`/`def8`, `areConvergent1`/`def9`, `areDivergent1`/`def10`, `hasNormalForm`/`def11`, `nf`/`def12`, `isCoWellFounded`/`def13`, `isWeaklyNormalizing`/`def14`, `isStronglyNormalizing`/`def15`, `commutesWeakly`/`def17`, `commutes`/`def18`, `withUNProperty`/`def19`, `withNFProperty`/`def20`, `isSubcommutative`/`def21`, `isConfluent`/`def22`, `withChurchRosserProperty`/`def23`, `isLocallyConfluent`/`def24`, `isComplete`/`def25`, `areEquivalent`/`def26`, `areCritical`/`def27`, `isCompletion`/`def28`), 1 redefinition (`def16`), 15 registrations (including Newman's Lemma), 2 schemes (`sch1_PathCatenation`, `sch2_coNoetherianInduction`).
- **Verification**: Full `lake build` green (116 jobs, 0 errors, 0 warnings on `REWRITE1`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### FUNCT_7 (index 109)
- **File**: `MizarCCL/FUNCT_7.lean` (3,251 lines), imported in `MizarCCL.lean`.
- **Coverage**: 139 theorems (`th1`–`th139`, 0 canceled), 14 definitions (`In`/`def1`, `equalOutside`/`def2`, `update`/`def3`, `compose`/`def4`, `applySeq`/`def5`, `firstdom`/`def6`, `lastrng`/`def7`, `isFuncSeqLike`/`def8`, `isFuncSequenceOf`/`def9`, `isFuncSequenceAlong`/`def10`, `iter`/`def11`, `Swap`/`def12`, `followedBy`/`def13`, `followedBy2`/`def14`), 5 redefinitions, 18 registration blocks, 6 schemes (`sch1_Kappa2D`, `sch2_FinMono`, `sch3_CardMono`, `sch4_CardMono9`, `sch5_FuncSeqInd`, `sch6`).
- **Verification**: Full `lake build` green (117 jobs, 0 errors, 0 warnings on `FUNCT_7`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### SCHEME1 (index 110)
- **File**: `MizarCCL/SCHEME1.lean` (1,042 lines), imported in `MizarCCL.lean`.
- **Coverage**: 4 theorems (`th1`–`th4`, 0 canceled), 0 definitions, 0 redefinitions, 0 registrations, 22 schemes (`sch1_ExRealSubseq`, `sch2_ExRealSeq2`–`sch5_ExRealSeq5`, `sch6_PartFuncExD2`–`sch18_PartFuncExCS3`, `sch19_ExFuncD3`–`sch22_FuncExCD3`).
- **Verification**: Full `lake build` green (118 jobs, 0 errors, 0 warnings on `SCHEME1`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### ABIAN (index 111)
- **File**: `MizarCCL/ABIAN.lean` (1,175 lines), imported in `MizarCCL.lean`.
- **Coverage**: 12 theorems (`th1`–`th12`, 0 canceled), 5 definitions (`isEven`/`isOdd`, `isAFixpointOf`, `withFixpoint`/`withoutFixpoints`, `isCovering`, `eqRel`/`=_f`), 3 redefinitions (`def2`, `iter_isFunctionOf`, `def4`), 21 registration clusters (even/odd arithmetic clusters, covering subset-family, `empty-membered -> trivial`, non-empty function, `bool X -> with_non-empty_element`, `odd -> non zero`), 0 schemes.
- **Verification**: Full `lake build` green (119 jobs, 0 errors, 0 warnings on `ABIAN`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### POWER (index 112)
- **File**: `MizarCCL/POWER.lean` (1,488 lines), imported in `MizarCCL.lean`.
- **Coverage**: 64 theorems (`th1`–`th64`, 0 canceled), 4 definitions (`nRoot`, `toPower`, `log`, `number_e`), 4 redefinitions (`Real` coherence), 1 registration (identification `a to_power n = a |^ n`), 0 schemes.
- **Verification**: Full `lake build` green (120 jobs, 0 errors, 0 warnings on `POWER`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### SERIES_1 (index 113)
- **File**: `MizarCCL/SERIES_1.lean` (2,157 lines), imported in `MizarCCL.lean`.
- **Coverage**: 42 theorems (`th1`–`th42`, 0 canceled), 6 definitions (`PartialSums`, `isSummable`, `Sum`, `isAbsolutelySummable`, `SumN`, `SumNM`), 3 redefinitions (`add_isSequence`, `PartialSums_isRealSequence`, `nat_toPower_mem_NAT`), 3 registrations (`PartialSums_isRealValued`, `nat_toPower_isNatural`, `absolutelySummable_isSummable`), 0 schemes.
- **Verification**: Full `lake build` green (121 jobs, 0 errors, 0 warnings on `SERIES_1`), zero `sorry`/`admit`/`axiom`, `#print axioms` standard only (`[propext, Classical.choice, Quot.sound]`).

### COMSEQ_3 (index 114) — `MizarCCL/COMSEQ_3.lean`
- **Source**: `vendor/mml/comseq_3.miz` (Krzysztof Hryniewiecki, 2,375 lines).
- **Coverage**: 76 theorems (`th1`–`th76`, 0 canceled), 9 definitions (`GeoSeq` / `def1`, `def2` / `cPow_eq_GeoSeq`, `ReFun` / `def3`, `ImFun` / `def4`, `def5`, `def6`, `Sum` / `def7`, `isSummable` / `def8`, `isAbsolutelySummable` / `def9`), 5 redefinitions (`ReFun_isPartFunc`, `ImFun_isPartFunc`, `ReFun_isRealSequence`, `ImFun_isRealSequence`, `PartialSums_isComplexSequence`), 12 registrations (`ReFun_isRealValued`, `ImFun_isRealValued`, `ReFun_isConvergent`, `ImFun_isConvergent`, `exists_absSummable_ComplexSeq`, `summable_PartialSums_isConvergent`, `absSummable_fabs_isSummable`, `ReFun_isSummable`, `ImFun_isSummable`, `summable_isConvergent`, `th63` absolute summability → summability, plus complex-valued `PartialSums`), 0 schemes.
- **Verification**: Full `lake build` green (122 jobs, 0 errors, 0 warnings on `COMSEQ_3`); 0 `sorry`/`admit`/`axiom`; `#print axioms` spot-checked on `th1`, `th12`, `th22`, `th36`, `th42`, `th50`, `th64`, `th76` (only `[propext, Classical.choice, Quot.sound]`).

### SUPINF_2 (index 115) — `MizarCCL/SUPINF_2.lean`
- **Source**: `vendor/mml/supinf_2.miz` (Jozef Bialas, 1,530 lines).
- **Coverage**: 51 theorems (`th1`–`th52`, `th4` canceled in MML), 18 definitions (`supF` / `def1`, `infF` / `def2`, `addF` / `def3`, `negF` / `def4`, `isBoundedAbove` / `def5`, `isBoundedBelow` / `def6`, `isBounded` / `def7`, `def8` countable compatibility, `isDenumSet`, `isNonNegative` / `def9`, `isPosDenumSet`, `isNumOf` / `def10`, `Ser` / `def11`, `isSetOfSeries` / `def12`, `SUM` / `def13`, `isSumable` / `def14`, `SerF` / `def15`, `isNonNegativeRel` / `def16`, `SUMF` / `def17`, `isSummable` / `def18`), 9 redefinitions (`0.`, `-x`, `x + y`, `x - y`, `X + Y`, `-X`, `inf X`, `sup X`, `rng F`), 3 registrations (`bounded_iff_above_below`, `exists_countable_ExtREAL`, `exists_nonnegative_DenumSet`), 0 schemes.
- **Verification**: Full `lake build` green (123 jobs, 0 errors, 0 warnings on `SUPINF_2`); 0 `sorry`/`admit`/`axiom`; `#print axioms` spot-checked on `th8`, `th14`, `th20`, `th31`, `th34`, `def8`, `th45`, `th48`, `th50`, `th52` (only `[propext, Classical.choice, Quot.sound]`).

### TREES_A (index 116) — `MizarCCL/TREES_A.lean`
- **Source**: `vendor/mml/trees_a.miz` (Grzegorz Bancerek, 1,147 lines).
- **Coverage**: 16 theorems (`th1`–`th16`, 0 canceled), 3 definitions (`tree` / `def1` + `tree_isTree`, `decTree` / `def2`, `def3` `DecoratedTree of D` coherence), 1 redefinition (`singleton_isAntiChainOfPrefixes`), 1 registration (`exists_nonempty_AntiChainOfPrefixes`), 0 schemes.
- **Verification**: Full `lake build` green (124 jobs, 0 errors, 0 warnings on `TREES_A`); 0 `sorry`/`admit`/`axiom`; `#print axioms` spot-checked on `th1`, `tree_isTree`, `th7`, `th8`, `th9`, `def2`, `th14`, `th16`, `def3` (only `[propext, Classical.choice, Quot.sound]`).

### PRE_FF (index 117) — `MizarCCL/PRE_FF.lean`
- **Source**: `vendor/mml/pre_ff.miz` (Grzegorz Bancerek & Piotr Rudnicki, 655 lines).
- **Coverage**: 20 theorems (`th1`–`th20`, 0 canceled), 2 definitions (`Fib` / `def1`, `Fusc` / `def2`), 1 redefinition (`funcNatStar_apply_isFinSeq`), 0 registrations, 0 schemes.
- **Verification**: Full `lake build` green (125 jobs, 0 errors, 0 warnings on `PRE_FF`); 0 `sorry`/`admit`/`axiom`; `#print axioms` spot-checked on `th1`, `th5`, `th6`, `th11`, `th13`, `th14`, `th15`, `th19`, `th20` (only `[propext, Classical.choice, Quot.sound]`).

### TREES_3 (index 118) — `MizarCCL/TREES_3.lean`
- **Source**: `vendor/mml/trees_3.miz` (Grzegorz Bancerek, 2,926 lines).
- **Coverage**: 81 theorems (`th1`–`th81`, 0 canceled), 18 definitions (`Trees` / `def1`, `FinTrees` / `def2`, `isConstitutedTrees`/`FinTrees`/`DTrees` / `def3`–`def5`, `isDTreeSet` / `def6`, `TreesOf` / `def7`, `FinTreesOf` / `def8`, `isTreeYielding`/`FinTreeYielding`/`DTreeYielding` / `def9`–`def11`, `isDecoratedTree2`/`isDTreeSet2`, `proj1Tree`/`proj2Tree` / `def12`–`def13`, `isTSubstitution` / `def14`, `isTSubstitutionN`, `treeSeq` / `def15`, `hatTree` / `def16`, `treePair` / `def17`, `roots` / `def18`), 6 redefinitions, cluster registrations, 0 schemes.
- **Verification**: Full `lake build` green (126 jobs, 0 errors, 0 warnings on `TREES_3`); 0 `sorry`/`admit`/`axiom`; `#print axioms` spot-checked on `def1`, `def8`, `th37`, `th40`, `th49`, `th55`, `th57`, `treeSeq_isFinite`, `th79`, `th81`, `def18` (only `[propext, Classical.choice, Quot.sound]`).

### TREES_4 (index 119) — `MizarCCL/TREES_4.lean`
- **Source**: `vendor/mml/trees_4.miz` (Grzegorz Bancerek, 1,476 lines).
- **Coverage**: 32 theorems (`th1`–`th32`, 0 canceled), 7 definitions (`isNode`, `rootTree`, `flatTree` / `def3`, `joinDTree` / `def4`, `joinDTree1`, `joinDTree2`, `substDTree` / `def7`), 5 redefinitions, 6 registrations, 1 scheme (`sch_ExpandTree`).
- **Verification**: Full `lake build` green (127 jobs, 0 errors, 0 warnings on `TREES_4`); 0 `sorry`/`admit`/`axiom`; `#print axioms` spot-checked on `th1`, `def3`, `def4`, `th15`, `th18`, `th22`, `sch_ExpandTree`, `def7`, `th23`, `th27`, `th31`, `th32` (only `[propext, Classical.choice, Quot.sound]`).

### `CARD_FIL` (index 120)

- **File**: `MizarCCL/CARD_FIL.lean` (1,399 lines), wired into `MizarCCL.lean`.
- **Coverage**: 41 theorems (`th1`–`th41`, 0 canceled), 18 definitions (`isFilter`, `isIdeal`, `dual`, `isMultiplicativeWith`, `isAdditiveWith`, `isUniform`, `isPrincipal`, `isUltrafilter`, `ExtendFilter`, `Filters`, `FrechetFilter`, `FrechetIdeal`, `GCH`, `isInaccessible`, `isStrongLimit`, `isStronglyInaccessible`, `isMeasurable`, `predecessor`, `isInfMatrix`, `isUlamMatrixOf`), 1 redefinition (`dual_isIdeal`), cluster registrations (`dual_ne_empty`, `FrechetFilter_isFilter`, `uniform_ultrafilter_non_principal`, `exists_non_principal_ultrafilter`, `nextcard_non_limit`, `non_limit_aleph_isRegular`, `predecessor_isAleph`), and 1 scheme (`sch_ElemProp`).
- **Key highlights**: Filter/ideal duality (`th7`–`th12`), Ultrafilter Lemma via subset-inclusion Zorn's Lemma `ORDERS_1.th65` (`th17`), Fréchet filter/ideal and uniformity (`th18`–`th23`), inaccessible/strong-limit/GCH hierarchy (`th24`–`th31`), regularity of measurable cardinals (`th33`), Ulam matrix construction for every successor Aleph (`th34`), pairwise-disjoint family of `M` non-ideal subsets (`th35`), nonexistence of uniform `M`-complete ultrafilters on successor Alephs (`th37`), and Ulam's Theorem that every measurable cardinal is weakly and strongly inaccessible (`th38`–`th41`).
- **Verification**: Full `lake build` green (128 jobs, 0 errors, 0 warnings on `CARD_FIL`), zero `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### `BINARITH` (index 121)

- **File**: `MizarCCL/BINARITH.lean` (900 lines), wired into `MizarCCL.lean`.
- **Coverage**: 22 theorems (`th1`–`th22`, 0 canceled), 7 definitions (`notTuple`, `carry`, `Binary`, `Absval`, `addTuple`, `addOvfl`, `areSummable`), 4 redefinitions (`bor_mem_BOOLEAN`, `bxor_mem_BOOLEAN`, `concat_isTupleOf`, `singletonSeq_isTupleOf`), 0 schemes.
- **Key highlights**: Tuple-extension indexing (`th1`–`th2`), Boolean algebra identities (`th3`–`th13`), 1-bit Boolean tuples and `Absval` (`th14`–`th16`), inductive recurrences for `carry`, `addOvfl`, `addTuple`, and `Absval` (`th17`–`th20`), full correctness of `n`-bit binary addition with overflow bit `Absval(z1 + z2) + IFEQ(add_ovfl(z1, z2), FALSE, 0, 2^n) = Absval(z1) + Absval(z2)` (`th21`), and exact additivity for summable tuples (`th22`).
- **Verification**: Full `lake build` green (129 jobs, 0 errors, 0 warnings on `BINARITH`), zero `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

## PRE_CIRC (index 122)
- File: `MizarCCL/PRE_CIRC.lean` (1138 lines)
- Source: `vendor/mml/pre_circ.miz` ("Preliminaries to Circuits, I")
- Coverage: 23/23 theorems (`th1`–`th23`, 0 canceled), 0 definitions, 8 cluster registrations, 4 schemes (`sch_FraenkelFinIm`, `sch_MSSLambda2Part`, `sch_LambdaRecCorrD`, `sch_LambdaMSFD`).
- Notes: Pure `TarskiSet` proofs in module-system format; finite-image Fraenkel scheme, many-sorted set/function commutation and override lemmas, finite tree subtree/replacement cardinality identities, and infinite subsets of `NAT` (`th23`). Full `lake build` green (130 jobs); `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

## FINSEQ_6 (index 123)
- File: `MizarCCL/FINSEQ_6.lean` (3196 lines)
- Source: `vendor/mml/finseq_6.miz` ("Circular Finite Sequences")
- Coverage: 126/126 theorems (`th1`–`th126`, 0 canceled), 3 definitions (`isCircular`, `Rotate`, `mid`), 1 redefinition (`mid_isFinSequenceOf`), 6 cluster registrations, 0 schemes.
- Notes: Pure `TarskiSet` proofs in module-system format; finite-sequence prefix/suffix/cut/drop/reversal identities, circularity (`isCircular`), cyclic rotation (`Rotate`), and sub-sequence slicing (`mid`). Full `lake build` green (131 jobs, 0 errors, 0 warnings on `FINSEQ_6`); zero `sorry`/`admit`/`axiom`; `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

## MBOOLEAN (index 124)
- File: `MizarCCL/MBOOLEAN.lean` (625 lines)
- Source: `vendor/mml/mboolean.miz` ("Definitions and Basic Properties of Boolean & Union of Many Sorted Sets")
- Coverage: 36/36 theorems (`th1`–`th36`, 0 canceled), 2 definitions (`msBool`, `msUnion`), 2 cluster registrations (`msBool_isNonEmpty`, `msUnion_msEmpty_isEmptyYielding`), 0 schemes.
- Notes: Pure `TarskiSet` proofs in module-system format; pointwise power-set (`bool A`) and pointwise union (`union A`) operators on `ManySortedSet of I`, including comparability, Boolean algebra, product/Funcs inclusions, pairwise disjointness, and finite-yielding chain union closure (`th36`). Full `lake build` green (132 jobs, 0 errors, 0 warnings on `MBOOLEAN`); zero `sorry`/`admit`/`axiom`; `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

## WSIERP_1 (index 125)
- File: `MizarCCL/WSIERP_1.lean` (2,128 lines)
- Source: `vendor/mml/wsierp_1.miz` ("The Chinese Remainder Theorem", by Agnieszka Sakowicz, Jaroslaw Gryko, and Adam Grabowski)
- Coverage: 42/42 theorems (`th1`–`th42`, 0 canceled), 0 new definitions, 6 redefinitions (`concat_isFinSequenceOf`, `Sum_nat_isNatural`, `Product_nat_isNatural`, `def1`, `Del_isFinSequenceOf`, `Del_isFinSequenceOf_sub`), 2 cluster registrations (`pow_isInteger`, `Product_int_isInteger`), 0 schemes.
- Notes: Pure `TarskiSet` proofs in module-system format; power/divisibility/coprimality lemmas (`th1`–`th19`), finite-sequence deletion sum/product identities (`th20`–`th21`, `th40`), coprime rational numerator/denominator and irrationality of integer `n`-th roots (`th22`–`th25`), Euclid/Gauss coprime-factor and linear Diophantine characterizations (`th26`–`th35`), Chinese Remainder Theorem for pairwise coprime sequences (`th36`–`th37`), Thue's theorem via pigeonhole (`th38`), and floor/ceiling/LCM identities (`th39`, `th41`–`th42`). Full `lake build` green (133 jobs, 0 errors, 0 warnings on `WSIERP_1`); zero `sorry`/`admit`/`axiom`; `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

## PZFMISC1 (index 126)
- File: `MizarCCL/PZFMISC1.lean` (940 lines)
- Source: `vendor/mml/pzfmisc1.miz` ("Some Basic Properties of Many Sorted Sets", by Artur Korniłowicz)
- Coverage: 80/80 theorems (`th1`–`th80`, 0 canceled), 3 definitions (`msSingleton`, `msPair`, `is_transformable_to`), 2 cluster registrations (`msSingleton_isNonEmpty`/`msSingleton_isFiniteYielding`, `msPair_isNonEmpty`/`msPair_isFiniteYielding`), 0 schemes.
- Notes: Pure `TarskiSet` proofs in module-system format; pointwise singleton `{A}` and unordered pair `{A, B}` on `ManySortedSet of I`, many-sorted lifts of `TARSKI`/`ENUMSET1`/`ZFMISC_1`/`SETWISEO` identities for singletons, pairs, Boolean/union operations, and Cartesian products (`th1`–`th80`), plus reflexive transformability `is_transformable_to`. Full `lake build` green (134 jobs, 0 errors, 0 warnings on `PZFMISC1`); zero `sorry`/`admit`/`axiom`; `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### TREES_9 (index 127 — Finite-Branching Trees, Successor Sequences, and Decorated-Tree Induction)

- **File**: `MizarCCL/TREES_9.lean` (2014 lines)
- **Coverage**: 52/52 theorems (`th1`–`th52`), 13 definitions (`def1`–`def13`: `treeIsFiniteBranching`, `dtreeIsFiniteBranching`, `treeIsAntiDiscrete`, `dtreeIsAntiDiscrete`, `nodeSucc`, `dtreeSucc`, `roots`, `subtrees`, `dtrees`, `dtreeSet`, `subtreeMap`, `dtreeSetOf`, `finTrees`), 14 cluster/existential registrations, 1 scheme-level induction principle (built via `TREES_2`/`NAT_1`).
- **Highlights**: Finite-branching trees and decorated trees (`th1`–`th13`), successor finsequences `succ(T, t)` and `succ(D, t)` (`th14`–`th25`), `roots` / `subtrees` / `tree(x, p)` characterization (`th26`–`th30`), finsequence prefix splitting and decorated-tree successor indexing (`th31`–`th42`), König's lemma / level finiteness / height-bounded finite-branching trees (`th43`–`th51`), and stabilization of weakly decreasing sequences in `NAT` (`th52`).
- **Verification**: Full `lake build` green (0 warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th11`, `th22`, `th30`, `th39`, `th45`, `th46`, `th47`, `th50`, `th52` shows only `[propext, Classical.choice, Quot.sound]`.

### MSSUBFAM (index 128 — Families of Subsets of Many Sorted Sets)

- **File**: `MizarCCL/MSSUBFAM.lean` (1151 lines)
- **Coverage**: 53/53 theorems (`th1`–`th53`), 1 scheme (`sch_MSFExFunc`), 7 definitions (`isMSSubsetFamily`, `msMeet` = `Def1`, and attributes `isAdditive`, `isAbsolutelyAdditive`, `isMultiplicative`, `isAbsolutelyMultiplicative`, `isProperlyUpperBound`, `isProperlyLowerBound`), 23 cluster/existential registrations.
- **Highlights**: `Intersect` laws for ordinary subset families (`th1`–`th10`), many-sorted elements and `doms`/`rngs`/`G ** F` (`th11`–`th17`), finite-yielding many-sorted sets including products, powersets, unions, function spaces, inclusion chains, and finite preimages (`th18`–`th30`), `MSSubsetFamily of M` and `meet SF` (`th31`–`th53`), and additivity/multiplicativity/bound attributes with `bool M` and implication registrations.
- **Verification**: Full `lake build` green (0 warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_MSFExFunc`, `th1`, `th8`, `th17`, `th21`, `th26`, `th28`, `th30`, `th45`, `th53`, `msBool_all_attrs` shows only `[propext, Classical.choice, Quot.sound]`.

### PROB_1 (index 129 — σ-Fields and Probability)

- **File**: `MizarCCL/PROB_1.lean` (921 lines)
- **Coverage**: 41/41 theorems (`th1`–`th41`), 17 definitions/modes (`isComplClosed`, `isFieldSubset`, `isSetSequence`, `Complement`, `Intersection`, `isNonAscending`, `isNonDescending`, `isSigmaMultiplicative`, `isSigmaField`, `isSetSequenceOf`, `isEvent`, `topEvent`, `isProbability`, `sigmaFieldGen`, `halfline`, `Family_of_halflines`, `Borel_Sets`), 10 cluster/existential registrations.
- **Highlights**: Eventually constant real sequence convergence (`th1`), complement-closed / `Field_Subset` closure laws (`th2`–`th10`), set sequences with `Union` / `Complement` / `Intersection` and `followedBy` (`th11`–`th14`, `th41`), `SigmaField` and `Event` algebra (`th15`–`th26`, `th40`), Dirac point-mass existence of `Probability` (`th27`–`th29`, `exists_probability`), `zeroed` registration and probability calculus (`th30`–`th39`), generated `sigma(X)`, `halfline`, `Family_of_halflines`, and `Borel_Sets`.
- **Verification**: Full `lake build` green (0 warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th8`, `th14`, `th16`, `th17`, `th28`, `th29`, `exists_probability`, `probability_isZeroed`, `th38`, `th41`, `sigmaFieldGen_spec`, `Borel_Sets_isSigmaField` shows only `[propext, Classical.choice, Quot.sound]`.

### PROB_2 (index 130 — Independence of Events and Conditional Probability)

- **File**: `MizarCCL/PROB_2.lean` (1168 lines)
- **Coverage**: 39/39 theorems (`th1`–`th39`), 6 definitions (`atIntersection`, `isDisjointValued` = `Def2`, `isDisjointValuedSeq` = `Def3`, `areIndependent2` = `Def4`, `areIndependent3` = `Def5`, `condProb` = `Def6`), 1 registration (`Complement_isSetSequenceOf`).
- **Highlights**: Cross-multiplication of quotients and shifted-difference limits (`th1`–`th2`), event-sequence intersection and monotonicity characterizations (`th3`–`th8`), extensionality and equivalent non-descending/Union definition of `Probability` (`th9`–`th10`), 3-event inclusion-exclusion and probability inequalities (`th11`–`th18`), 2- and 3-event independence with complement/disjoint-union closure (`th19`–`th28`), conditional probability `P.|.B` as a `Probability`, law of total probability, and Bayes' theorem for 2 and 3 events (`th29`–`th39`).
- **Verification**: Full `lake build` green (0 warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th2`, `th6`, `th10`, `th11`, `th15`, `th25`, `th28`, `condProb_isProbability`, `th30`, `th37`, `th38`, `th39` shows only `[propext, Classical.choice, Quot.sound]`.

### LIMFUNC1 (index 131 — The Limit of a Real Function at Infinity. Halflines. Real Sequence Divergent to Infinity)

- **File**: `MizarCCL/LIMFUNC1.lean` (3608 lines)
- **Coverage**: 115/115 theorems (`th1`–`th115`), 13 definitions (`left_closed_halfline`, `right_closed_halfline`, `right_open_halfline`, `isDivergentToPosInfty`, `isDivergentToNegInfty`, `isConvergentInPosInfty`, `isDivergentInPosInftyToPosInfty`, `isDivergentInPosInftyToNegInfty`, `isConvergentInNegInfty`, `isDivergentInNegInftyToPosInfty`, `isDivergentInNegInftyToNegInfty`, `limInPosInfty`, `limInNegInfty`), 1 synonym (`left_open_halfline`).
- **Highlights**: Halflines (`Def1`–`Def3`), monotonicity/sign of convergent sequences (`th1`–`th5`), algebra, monotonicity, comparison, and reciprocals of sequences divergent to `±∞` (`th6`–`th43`), ε–M / M–N characterizations of limits and divergence of real partial functions at `±∞` (`th44`–`th49`), divergence laws, halfline monotonicity, and comparison tests (`th50`–`th77`), `lim_in+infty` and `lim_in-infty` characterizations, full limit algebra, zero-times-bounded, squeeze theorem, order preservation, and reciprocals (`th78`–`th115`).
- **Verification**: Full `lake build` green (0 warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th5`, `th10`, `th28`, `th34`, `th41`, `th44`, `th54`, `th62`, `th70`, `th79`, `th88`, `th98`, `th100`, `th104`, `th108`, `th115` shows only `[propext, Classical.choice, Quot.sound]`.

### MEASURE1 (index 132 — The Basic Concepts of Measure Theory)

- **File**: `MizarCCL/MEASURE1.lean` (1328 lines)
- **Coverage**: 38/38 theorems (`th1`–`th38`), 1 scheme (`sch_DomsetFamEx`), 7 definitions/modes/attributes (`def1`–`def7`, `isAdditive`, `isMeasure`, `isMeasureZero`, `isNSubSetFam`, `isSigmaAdditiveFam`, `isSepSequence`, `isSigmaAdditive`, `isSigmaMeasure`, `isSigmaMeasureZero`), 1 notation synonym (`complFamily`), 11 cluster/existential registrations.
- **Highlights**: Subset-family De Morgan laws (`th4`), complement/cap/diff closure registrations and `Field_Subset` complement invariance (`th5`–`th7`), finitely additive `Measure of S` with monotonicity, subtraction, finite subadditivity, and `measure_zero` algebra (`th8`–`th14`), countable subset families `N_Sub_set_fam of X` (`th15`–`th21`), `SigmaField` characterization via countable meets (`th22`), disjoint-valued `Sep_Sequence of S` (`th23`–`th28`), and `sigma_Measure of S` reducing to `Measure of S` (`th29`) with full monotonicity, subtraction, subadditivity, countable union/meet closure, and `measure_zero` algebra (`th30`–`th38`).
- **Verification**: Full `lake build` green (0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th4`, `sch_DomsetFamEx`, `th9`, `th14`, `th22`, `th29`, `th35`, `th38` shows only `[propext, Classical.choice, Quot.sound]`.

### MEASURE2 (index 133 — Some Properties of the Measure)

- **File**: `MizarCCL/MEASURE2.lean` (998 lines)
- **Coverage**: 23/23 theorems (`th1`–`th23`), 3 definitions (`isNMeasureFam` = `Def1`, `isNonDecreasing` = `Def2`, `isNonIncreasing` = `Def3`), 2 redefinitions (`redef_meet_elem`, `redef_union_elem`), 3 existential registrations (`reg_nMeasureFam_exists`, `reg_nonDecreasing_exists`, `reg_nonIncreasing_exists`).
- **Highlights**: Countable measurable families `N_Measure_fam of S` closed under `meet` and `union` (`th2`), difference and cumulative-union sequences with membership, monotonicity, and pairwise disjointification (`th3`–`th10`), countable subadditivity `M.(union T) ≤ SUM(M * F)` (`th11`), enumeration of `N_Measure_fam` (`th12`), countable union and meet of `measure_zero` sets (`th14`–`th16`), non-decreasing/non-increasing measurable families and disjointification (`th17`–`th22`), and continuity of $\sigma$-measures from below `M.(union rng F) = sup (rng (M * F))` (`th23`).
- **Verification**: Full `lake build` green (0 warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th4`, `th10`, `th11`, `th12`, `th14`, `th20`, `th21`, `th23` shows only `[propext, Classical.choice, Quot.sound]`.

### RFUNCT_3 (index 134 — Properties of Partial Functions from a Domain to the Set of Real Numbers)

- **File**: `MizarCCL/RFUNCT_3.lean` (3738 lines)
- **Coverage**: 84/84 theorems (`th1`–`th84`), 14 definitions (`maxPos` = `Def1`, `maxNeg` = `Def2`, `PartFunc-set`/`PFuncs` = `Def3`, `addpfunc` = `Def4`, `SumPFunc` = `Def5`, `CHI` = `Def6`, `smulFinSeq` = `Def7`, `evalAt` = `Def8`, `isCommonForDom` = `Def9`, `maxPosF` = `Def10`, `maxNegF` = `Def11`, `isConvexOn` = `Def12`, `FinS` = `Def13`, `SumF` = `Def14`), redefinitions, and 1 registration (`reg_maxPosF_finite`).
- **Highlights**: Positive and negative parts `max+ r` / `max- r` (`th1`–`th13`), pointwise sum of finite sequences of partial real functions `Sum G` and characteristic functions `chi(A, B)` with evaluation, scalar multiplication, and common-domain laws (`th14`–`th35`), positive and negative parts of partial real functions `max+ F` / `max- F` (`th36`–`th54`), convexity on subsets (`th55`–`th62`), decreasing finite rearrangements `FinS(F, X)` via fiberwise equinumerosity (`th63`–`th76`), and finite-domain sums `Sum(F, X)` with linearity, monotonicity, disjoint-union additivity, and triangle inequality (`th77`–`th84`).
- **Verification**: Full `lake build` green (0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th24`, `th37`, `th62`, `th76`, `th84` shows only `[propext, Classical.choice, Quot.sound]`.

### NAT_2 (index 135 — Natural Numbers)

- **File**: `MizarCCL/NAT_2.lean` (755 lines)
- **Coverage**: 30/30 theorems (`th1`–`th30`), 2 schemes (`sch_NonUniqPiFinRecExD` = `NAT_2:sch 1`, `sch_Indfrom2` = `NAT_2:sch 2`), 1 redefinition (`def1` for `trivial` on `Nat`), 1 existential registration (`reg_nat_nonTrivial`).
- **Highlights**: Finite non-unique recursive existence using `p/.n` (`sch_NonUniqPiFinRecExD`), floor-division bound (`th1`), natural division/remainder/truncated-subtraction laws (`th2`–`th9`, `th12`–`th15`, `th18`–`th20`, `th24`–`th27`, `th30`), powers of 2 divisibility and parity (`th10`–`th11`, `th16`–`th17`), parity via `mod 2` and quotient-parity invariance (`th21`–`th23`), trivial/non-trivial natural numbers (`def1`, `th28`–`th29`), and induction from 2 (`sch_Indfrom2`).
- **Verification**: Full `lake build` green (0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_NonUniqPiFinRecExD`, `th1`, `th15`, `th23`, `th24`, `th27`, `def1`, `sch_Indfrom2`, `th30` shows only `[propext, Classical.choice, Quot.sound]`.

### ARROW (index 136 — Arrow's Impossibility Theorem)

- **File**: `MizarCCL/ARROW.lean` (1116 lines)
- **Coverage**: 15/15 theorems (`th1`–`th15`), 4 definitions/redefinitions (`LinPreorders` = `Def1`, `LinOrders` = `Def2` + redef `Def3`, `leRel` = `Def4`, plus `geRel` synonym, `ltRel`/`gtRel` antonyms, and `redef_apply_subset`), 4 cluster/existential registrations (`reg_LinPreorders_nonEmpty`, `reg_connected_order`, `reg_LinOrders_nonEmpty`, `reg_LinPreorders_relLike` / `reg_LinOrders_relLike`).
- **Highlights**: Cardinality distinct-element lemmas (`th1`–`th2`), linear preorders and linear orders characterized as connected `Order of A` (`Def1`–`Def3`), preorder manipulation lemmas (3-element strict chains, top/bottom placement, and extremal shifting preserving relative order, `th3`–`th13`), Geanakoplos's proof of Arrow's Impossibility Theorem for linear preorders (`th14`), and the strengthened version for strict linear orders (`th15`).
- **Verification**: Full `lake build` green (0 warnings, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th2`, `def3`, `th7`, `th10`, `th13`, `th14`, `th15` shows only `[propext, Classical.choice, Quot.sound]`.

### PRE_POLY (index 137 — Preliminaries to Polynomials)

- **File**: `MizarCCL/PRE_POLY.lean` (3579 lines)
- **Coverage**: 75/75 theorems (`th1`–`th75`), 17 definitions (`FlattenSeq` = `Def1`, `SgmX` = `Def2`, `isFinSeqYielding` = `Def3`, `concatFun` = `Def4`, `def5` pointwise `+` redef, `bagSub` = `Def6`, `support` = `Def7`, `isFiniteSupport` = `Def8`, `bagLt` = `Def9`, `bagLe` = `Def10`, `bagDivides` = `Def11`, `Bags` = `Def12`, `EmptyBag` = `Def13`, `BagOrder` = `Def14`, `NatMinor` = `Def15`, `divisors` = `Def16`, `decomp` = `Def17`) plus `isBag` mode, redefinitions, 2 schemes (`sch_Regr1` = `PRE_POLY:sch 1`, `sch_SubFinite` = `PRE_POLY:sch 2`), and cluster/existential registrations.
- **Highlights**: Flattening of finite sequences of finite sequences `FlattenSeq` (`th1`–`th6`, `th27`–`th32`), downward natural induction `Regr1` and finite-subset induction `SubFinite`, ordered enumeration `SgmX(R, A)` with extrema and cardinality (`th7`–`th11`, `th19`–`th21`), `Del` splitting and `FinSequence-yielding` pointwise concatenation `F ^^ G` (`th12`–`th18`), `Card` of finite sequences (`th22`–`th26`), pointwise `+`/`-'` and `support`/`finite-support` (`th33`–`th39`, `th75`), bags of an ordinal `Bags n`, lexicographic linear order `BagOrder n`, divisibility `d divides b`, `EmptyBag`, and `NatMinor f` cardinality formula `card NatMinor f = multnat $$ (support f, addnat[:](f, 1))` (`th40`–`th63`), ordered `divisors b` and `decomp b` with the associativity permutation theorem (`th64`–`th74`).
- **Verification**: Full `lake build` green (0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th11`, `th27`, `th32`, `th45`, `th63`, `th74` shows only `[propext, Classical.choice, Quot.sound]`.

### CARD_LAR (index 138 — Mahlo and Inaccessible Cardinals)

- **File**: `MizarCCL/CARD_LAR.lean` (1586 lines)
- **Coverage**: 38/38 theorems (`th1`–`th38`), 11 definitions (`isUnboundedIn` = `Def1`, `isClosedIn` = `Def2`, `isClubIn` = `Def3`, `isUnbounded` = `Def4`, `isClosed` = `Def5`, `LBound` = `Def6`, `isStationary` = `Def7`, `isStationaryIn` = `Def8`, `limpoints` = unlabeled `Def9`, `isMahlo` = `Def10`, `isStronglyMahlo` = `Def11`) plus `isBounded` antonym, 1 redefinition (`redef_element_subset_family`), and 6 cluster/existential registrations.
- **Highlights**: Closed, unbounded, club, and stationary subsets of infinite limit ordinals (`th1`–`th15`), limit points `limpoints X` closedness and boundedness characterization (`th16`–`th19`), cofinality lower bound `cf M ⊆ card X` (`th20`), `< cf M`-completeness of the club filter when `omega ∈ cf M` (`th21`–`th25`), Mahlo implies regular, limit cardinal, and inaccessible (`th26`–`th29`), strongly Mahlo implies strong limit and strongly inaccessible (`th30`–`th31`), cardinal unions (`th32`–`th33`), and the proof that for any strongly inaccessible cardinal `M`, `card (Rank A) ∈ M` (`th34`), `card (Rank M) = M` (`th35`), `Rank M` is a Tarski class (`th36`), nonempty (`th37`), and a Grothendieck `Universe` (`th38`).
- **Verification**: Full `lake build` green (146/146 jobs, 0 warnings, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th19`, `th23`, `th27`, `th31`, `th34`, `th35`, `th36`, `th38` shows only `[propext, Classical.choice, Quot.sound]`.

### ZF_LANG (Index 139) — `MizarCCL/ZF_LANG.lean`
- **Source**: `vendor/mml/zf_lang.miz` (2404 lines) — *A Model of ZF Set Theory Language*
- **Translation**: `MizarCCL/ZF_LANG.lean` (1898 lines), wired into `MizarCCL.lean`
- **Coverage**: 89/89 theorems (`th1`–`th89`), 42 definitions (`Def1`–`Def42`), 2 schemes (`sch_ZFInd`, `sch_ZFCompInd`), 5 registrations, 1 redefinition.
- **Notes**: Complete pure-`TarskiSet` formalization of the Polish-notation language of ZF set theory over `NAT`: variables `VAR = {k ∈ NAT | 5 ≤ k}`, atomic formulas `x '=' y` and `x 'in' y`, connectives `'not' H`, `H '&' F`, `All(x, H)`, derived connectives `'or'`, `'=>' `, `'<=>'`, `Ex`, `All(x, y, H)`, `Ex(x, y, H)`, inductive well-formedness `WFF`, unique readability (prefix-free Polish notation, `th1`–`th49`), structural destructors (`Var1`, `Var2`, `the_argument_of`, `the_left_argument_of`, `the_right_argument_of`, `bound_in`, `the_scope_of`, `th50`–`th59`), immediate constituents, subformulas, proper subformulas, `Subformulae H` (`th60`–`th89`), and structural & complete subformula induction schemes (`sch_ZFInd`, `sch_ZFCompInd`).
- **Verification**: Full `lake build` green (147/147 jobs, 0 warnings in `ZF_LANG`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th32`, `th74`, `th89`, `sch_ZFInd`, `sch_ZFCompInd` shows only `[propext, Classical.choice, Quot.sound]`.

### ZF_MODEL (Index 140) — `MizarCCL/ZF_MODEL.lean`
- **Source**: `vendor/mml/zf_model.miz` (1472 lines) — *Models and Satisfiability. Defining by Structural Induction and Free Variables in ZF-formulae*
- **Translation**: `MizarCCL/ZF_MODEL.lean` (1190 lines), wired into `MizarCCL.lean`
- **Coverage**: 23/23 theorems (`th1`–`th23`), 12 definitions (`Def1`–`Def12`), 4 schemes (`sch_ZFschex`, `sch_ZFschuniq`, `sch_ZFschresult`, `sch_ZFschproperty`), 2 redefinitions (`Free_subset_VAR`, `St_subset_VAL`), 1 registration (`VAL_nonempty`).
- **Notes**: Complete pure-`TarskiSet` formalization of structural recursion graphs over `WFF`, free variables `Free H`, valuation spaces `VAL D = Funcs(VAR, D)`, Tarski satisfaction sets `St(H, E)` (`th2`–`th11`), satisfaction relation `D, f |= H` across all primitive and derived connectives and single/double quantifiers (`th12`–`th22`), validity `E |= H` (`th23`), the ZF axioms (extensionality, pairs, unions, infinity, power sets, substitution schema), and `E is being_a_model_of_ZF`.
- **Verification**: Full `lake build` green (148/148 jobs, 0 warnings in `ZF_MODEL`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_ZFschex`, `sch_ZFschuniq`, `th1`, `th6`, `th21`, `th22`, `th23` shows only `[propext, Classical.choice, Quot.sound]`.

### ZFMODEL1 (Index 141) — `MizarCCL/ZFMODEL1.lean`
- **Source**: `vendor/mml/zfmodel1.miz` (1931 lines) — *Properties of ZF Models*
- **Translation**: `MizarCCL/ZFMODEL1.lean` (1195 lines), wired into `MizarCCL.lean`
- **Coverage**: 18/18 theorems (`th1`–`th18`), 4 definitions (`Def1`–`Def4`: `defFunc'`, `defFunc`, `isDefinableIn`, `isParametricallyDefinableIn`).
- **Notes**: Complete pure-`TarskiSet` formalization of the semantic characterization of ZF axioms in `epsilon-transitive` nonempty sets `E`: Extensionality (`th1`), Pairs (`th2`–`th3`), Unions (`th4`–`th5`), Infinity (`th6`–`th7`), Power Sets (`th8`–`th9`), Coincidence Lemma (`th13`) and quantifier introduction for non-free variables (`th10`–`th12`), parametrically and parameter-free definable functions `def_func'(H, val)` and `def_func(H, E)` (`Def1`–`Def4`, `th14`), Replacement/Substitution schema characterization via images of parametrically definable functions (`th15`–`th16`), and full necessary & sufficient characterization of `E is being_a_model_of_ZF` (`th17`–`th18`).
- **Verification**: Full `lake build` green (149/149 jobs, 0 warnings in `ZFMODEL1`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th6`, `th8`, `th13`, `th15`, `th17`, `th18` shows only `[propext, Classical.choice, Quot.sound]`.

### ZF_LANG1 (Index 142) — `MizarCCL/ZF_LANG1.lean`
- **Source**: `vendor/mml/zf_lang1.miz` (3310 lines) — *Replacing of Variables in Formulas of ZF Theory*
- **Translation**: `MizarCCL/ZF_LANG1.lean` (2486 lines), wired into `MizarCCL.lean`
- **Coverage**: 187/187 theorems (`th1`–`th187`), 3 definitions (`Def1`–`Def3`: `castCodomain`, `variablesIn`, `substVar`), 1 scheme (`sch_ZFInduction`), 3 redefinitions (`redef_update`, `redef_variablesIn`, `redef_substVar`), 1 registration (`Free_isFinite`).
- **Notes**: Complete pure-`TarskiSet` formalization of structural destructor identities and classification (`th1`–`th39`), proper subformula transitivity and derived-connective `Subformulae` decompositions (`th40`–`th57`), `Free H` equations for all primitive and derived connectives and quantifiers (`th58`–`th70`), structural induction scheme `sch_ZFInduction`, valuation updates `v/(x, e)` and satisfaction/validity laws including propositional tautologies, De Morgan laws, modus ponens, and quantifier rules (`th71`–`th134`), finiteness of `Free H`, `variables_in H` equations and `Free H ⊆ variables_in H` (`Def2`, `th135`–`th151`), and syntactic variable replacement `H/(x, y)` with preservation of well-formedness, all 9 formula kinds, destructors, and variable sets (`Def3`, `th152`–`th187`).
- **Verification**: Full `lake build` green (150/150 jobs, 0 warnings in `ZF_LANG1`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th57`, `th71`, `th101`, `th134`, `th151`, `th157`, `th187`, `sch_ZFInduction`, `Free_isFinite` shows only `[propext, Classical.choice, Quot.sound]`.

### ZF_REFLE (Index 143) — `MizarCCL/ZF_REFLE.lean`
- **Source**: `vendor/mml/zf_refle.miz` (1366 lines) — *The Reflection Theorem*
- **Translation**: `MizarCCL/ZF_REFLE.lean` (1118 lines), wired into `MizarCCL.lean`
- **Coverage**: 21/21 theorems (`th1`–`th21`), 4 schemes (`sch_ALFA9Universe`, `sch_OrdSeqOfUnivEx`, `sch_UOSExist`, `sch_UniverseInd`), 4 definitions (`unionOrd` = `Def1`, `isSubclassOf`, `isDOMAINYielding` = `Def2`, `isDOMAINSequenceOf`), 3 redefinitions (`redef_unionOrd`, `redef_union_ordinal`, `redef_Union_DOMAINSequence`), 2 registrations (`exists_nonempty_elem`, `exists_DOMAINSequence`).
- **Notes**: Complete pure-`TarskiSet` formalization of Grothendieck universes as models of ZF (`th1`–`th6`), ordinal-sequence recursion and induction schemes over a universe (`sch_ALFA9Universe`, `sch_OrdSeqOfUnivEx`, `sch_UOSExist`, `sch_UniverseInd`), `union(f, a)`, `On (Rank A) = A`, `NAT, VAR are_equipotent` (`th17`), `sup X ∈ W` (`th19`), the **Reflection Theorem** (`th20`: every ZF-formula admits an increasing continuous ordinal sequence of `W` whose nonzero fixed points reflect truth between `Union L` and `L.a`), and the addendum `M is strongly_inaccessible → Rank M is being_a_model_of_ZF` (`th21`).
- **Verification**: Full `lake build` green (151/151 jobs, 0 warnings in `ZF_REFLE`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th6`, `th14`, `th17`, `th19`, `th20`, `th21`, `sch_ALFA9Universe`, `sch_UOSExist`, `sch_UniverseInd` shows only `[propext, Classical.choice, Quot.sound]`.

### QC_LANG1 (Index 144) — `MizarCCL/QC_LANG1.lean`
- **Source**: `vendor/mml/qc_lang1.miz` (2414 lines) — *A First Order Language*
- **Translation**: `MizarCCL/QC_LANG1.lean` (1615 lines), wired into `MizarCCL.lean`
- **Coverage**: 31/31 theorems (`th1`–`th31`), 41 definitions (`Def1`–`Def41`), 3 schemes (`sch_QCInd`, `sch_QCInd2`, `sch_QCFuncEx`), registrations (`exists_QCAlphabet`, nonemptiness of variable/predicate/formula/symbol domains).
- **Notes**: Complete pure-`TarskiSet` formalization of the parametrized first-order language over an arbitrary `QC-alphabet A = [: NAT, X :]`: symbols `QC-symbols(A)`, bound/fixed/free variables, predicate symbols `QC-pred_symbols(A)`, `k-ary_QC-pred_symbols(A)`, arity `the_arity_of P`, `QC-WFF(A)` (Polish-notation formulas: `VERUM(A)`, atomic `P!ll`, negative `'not' p`, conjunctive `p '&' q`, universal `All(x, p)`), prefix-free unique readability (`th9`–`th13`, `th18`), structural destructors (`the_pred_symbol_of`, `the_arguments_of`, `the_argument_of`, `the_left_argument_of`, `the_right_argument_of`, `bound_in`, `the_scope_of`, `th14`–`th16`), structural induction and recursion schemes (`sch_QCInd`, `sch_QCInd2`, `sch_QCFuncEx`), `still_not-bound_in` for variable lists and formulas (`Def29`–`Def31`), well-ordering on `QC-symbols(A)` with `<= `, `<`, `min Y`, `t++`, `x@A`, `x.k` (`Def32`–`Def41`, `th19`–`th31`).
- **Verification**: Full `lake build` green (152/152 jobs, 0 warnings in `QC_LANG1`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th13`, `sch_QCInd`, `sch_QCFuncEx`, `th31` shows only `[propext, Classical.choice, Quot.sound]`.

### QC_LANG2 (Index 145) — `MizarCCL/QC_LANG2.lean`
- **Source**: `vendor/mml/qc_lang2.miz` (1748 lines) — *Connectives and Subformulae of the First Order Language*
- **Translation**: `MizarCCL/QC_LANG2.lean` (1198 lines), wired into `MizarCCL.lean`
- **Coverage**: 98/98 theorems (`th1`–`th98`), 22 definitions (`Def1`–`Def22`, plus synonym `theConsequentOf`), 0 schemes.
- **Notes**: Complete pure-`TarskiSet` formalization of unique readability and destructors (`th1`–`th7`), derived connectives and multi-variable quantifiers (`FALSUM`, `=>`, `'or'`, `<=>`, `Ex(x, p)`, `All(x, y, p)`, `Ex(x, y, p)`, `All(x, y, z, p)`, `Ex(x, y, z, p)`, `Def1`–`Def9`, `th8`–`th27`), derived attributes and destructors (`isDisjunctive`, `isConditional`, `isBiconditional`, `isExistential`, `theLeftDisjunctOf`, `theRightDisjunctOf`, `theAntecedentOf`, `theConsequentOf`, `theLeftSideOf`, `theRightSideOf`, `Def10`–`Def18`, `th28`–`th40`), immediate constituents (`Def19`, `th41`–`th50`), subformulas and proper subformulas with length strict monotonicity and partial-order laws (`Def20`–`Def21`, `th51`–`th81`), and `Subformulae H` equations for all primitive and derived connectives (`Def22`, `th82`–`th98`).
- **Verification**: Full `lake build` green (153/153 jobs, 0 warnings in `QC_LANG2`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th29`, `th54`, `th63`, `th93`, `th98` shows only `[propext, Classical.choice, Quot.sound]`.

### QC_LANG3 (Index 146) — `MizarCCL/QC_LANG3.lean`
- **Source**: `vendor/mml/qc_lang3.miz` (1396 lines) — *Variables in Formulae of the First Order Language*
- **Translation**: `MizarCCL/QC_LANG3.lean` (849 lines), wired into `MizarCCL.lean`
- **Coverage**: 72/72 theorems (`th1`–`th72`), 6 definitions (`Def1`–`Def6`: `variablesIn`, `boundVarOfSym`, `freeVarOfNat`, `Vars`, `Free`, `Fixed`), 7 schemes (`sch_QCFuncUniq`, `sch_QCDefD`, `sch_QCDResult9VERUM`, `sch_QCDResult9atomic`, `sch_QCDResult9negative`, `sch_QCDResult9conjunctive`, `sch_QCDResult9universal`).
- **Notes**: Complete pure-`TarskiSet` formalization of structural-recursion uniqueness and evaluation schemes over `QC-WFF(A)`, `variables_in(l, V)`, `still_not-bound_in` and `isClosed` equations across all primitive and derived connectives (`th1`–`th29`), bound/free variable constructors `x.s` and `(A)a.k` with pairwise disjointness of bound, fixed, and free variables (`th30`–`th34`), and `Vars(p, V)`, `Free p`, `Fixed p` equations across all connectives and quantifiers (`th35`–`th72`).
- **Verification**: Full `lake build` green (154/154 jobs, 0 warnings in `QC_LANG3`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_QCFuncUniq`, `sch_QCDefD`, `th19`, `th34`, `th72` shows only `[propext, Classical.choice, Quot.sound]`.

### CQC_LANG (Index 147) — `MizarCCL/CQC_LANG.lean`
- **Source**: `vendor/mml/cqc_lang.miz` (1473 lines) — *A Classical First Order Language*
- **Translation**: `MizarCCL/CQC_LANG.lean` (828 lines), wired into `MizarCCL.lean`
- **Coverage**: 33/33 theorems (`th1`–`th33`), 5 definitions (`isSubstitution`, `Subst` = `Def1`, `CQCWFF` = `Def2`, `isCQCVariableList`, `subst0` `p.x` = `Def3`), 9 schemes (`sch_CQCInd`, `sch_CQCFuncEx`, `sch_CQCFuncUniq`, `sch_CQCDefcorrectness`, `sch_CQCDefVERUM`, `sch_CQCDefatomic`, `sch_CQCDefnegative`, `sch_QCDefconjunctive`, `sch_QCDefuniversal`), redefinitions & registrations (`CQCWFF_nonempty`, `exists_CQCVariableList`, `predApp_CQCWFF`).
- **Notes**: Complete pure-`TarskiSet` formalization of classical first-order formulas `CQC-WFF(A)` (formulas with no free or fixed variables): variable partition (`th1`), substitutions `Subst(l, f)` (`Def1`, `th2`–`th3`), `CQC-WFF(A)` and `CQC-variable_list` closure properties across all primitive and derived connectives (`Def2`, `th4`–`th14`), structural induction and recursion schemes on `CQC-WFF(A)` (`sch1`–`sch9`), single-variable substitution `p.x` for `(A)a.0` preserving `Fixed` and fixing free-variable-free formulas (`Def3`, `th15`–`th28`), and the `FUNCT_4`/`FUNCOP_1` addendum (`th29`–`th33`).
- **Verification**: Full `lake build` green (155/155 jobs, 0 warnings in `CQC_LANG`, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_CQCInd`, `sch_CQCFuncEx`, `th26`, `th28`, `th33` shows only `[propext, Classical.choice, Quot.sound]`.

### CQC_THE1 (Index 148) — `MizarCCL/CQC_THE1.lean`
- **Source**: `vendor/mml/cqc_the1.miz` (1820 lines) — *A First-Order Predicate Calculus. Axiomatics, the Consequence Operation and a Concept of Proof*
- **Translation**: `MizarCCL/CQC_THE1.lean` (1475 lines), wired into `MizarCCL.lean`
- **Coverage**: 68/68 theorems (`th1`–`th68`), 9 definitions (`isBeingATheory` = `Def1`, `Cn` = `Def2`, `ProofStepKinds` = `Def3`, `isCorrectStepWrt` = `Def4`, `isProofWrt` = `Def5`, `Effect` = `Def6`, `TAUT` = `Def7`, `entails` `X |- s` = `Def8`, `isValid` = `Def9`), redefinition (`isValid_iff_mem_TAUT`), and registrations (`ProofStepKinds_nonempty`, `CQCWFF_isBeingATheory`).
- **Notes**: Complete pure-`TarskiSet` formalization of classical first-order predicate calculus axiomatics, Tarskian consequence operator `Cn(X)` (extensivity, monotonicity, idempotence, theory characterization `th5`–`th20`), finite proof sequences over `CQC-WFF(Al) × {0..9}` (`th21`–`th32`), completeness of finite proofs (`th33`–`th36`), compactness (`th37`), tautologies `TAUT(Al)` (`th38`–`th49`), syntactic entailment `X |- s` (`th50`–`th58`), and validity (`th59`–`th68`).
- **Verification**: Full `lake build` green (156/156 jobs, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th2`, `th20`, `th34`, `th36`, `th37`, `th68` shows only `[propext, Classical.choice, Quot.sound]`.

### VALUAT_1 (Index 149) — `MizarCCL/VALUAT_1.lean`
- **Source**: `vendor/mml/valuat_1.miz` (1980 lines) — *Interpretation and Satisfiability in the First Order Logic*
- **Translation**: `MizarCCL/VALUAT_1.lean` (1076 lines), wired into `MizarCCL.lean`
- **Coverage**: 47/47 theorems (`th1`–`th47`), 8 definitions (`ValuationsIn` = `Def1`, `FOR_ALL` = `Def2`, `valList` `v *' ll` = `Def3`, `listInRel` `ll 'in' r` = `Def4`, `isInterpretation` = `Def5`, `Valid` = `Def6`, `satisfies` `J, v |= p` = `Def7`, `models` `J |= p` = `Def8`), redefinitions & registrations (`ValuationsIn_nonempty`, `ValuationsIn_isFunctionDomain`, `exists_interpretation`).
- **Notes**: Complete pure-`TarskiSet` formalization of Tarskian semantics and soundness for first-order predicate calculus: valuation spaces `Valuations_in(Al, A)`, semantic universal quantifier `FOR_ALL(x, p)` (`th2`–`th3`), evaluation of variable lists `v *' ll` and atomic relations `ll 'in' r`, first-order interpretations `J`, recursive truth valuation `Valid(p, J)` (`th4`–`th15`), satisfiability `J, v |= p` (`th16`–`th25`), valuation updates (`th26`), coincidence lemma (`th27`–`th28`), substitution valuation lemma (`th30`–`th31`), and soundness of all CQC axioms and inference rules (`th32`–`th47`).
- **Verification**: Full `lake build` green (157/157 jobs, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th2`, `th24`, `th27`, `th30`, `th31`, `th47` shows only `[propext, Classical.choice, Quot.sound]`.

### ZF_FUND1 (Index 150) — `MizarCCL/ZF_FUND1.lean`
- **Source**: `vendor/mml/zf_fund1.miz` (2401 lines) — *Mostowski's Fundamental Operations - Part I*
- **Translation**: `MizarCCL/ZF_FUND1.lean` (1702 lines), wired into `MizarCCL.lean`
- **Coverage**: 37/37 theorems (`th1`–`th37`), 12 definitions (`isBeingZFModel` = `Def1`, `decode` = `Def2`, `varCode` `x".v` = `Def3`, `code` = `Def4`, `Diagram` = `Def5`, `closedWrtA1`–`closedWrtA7` = `Def6`–`Def12`, `closedWrtA1A7` = `Def13`), and registrations (`decode_isFunction`, `decode_isOneToOne`, `code_isFinite`).
- **Notes**: Complete pure-`TarskiSet` formalization of Mostowski's fundamental operations A1–A7 and Gödel-style closure of sets under all ZF-formula diagrams: Grothendieck-universe ZF-model membership (`th1`), variable coding `decode : ω ≃ VAR` and `code(A)` (`th25`–`th37`), closure of `closed_wrt_A1-A7` sets under set-theoretic operations, finite function spaces `Funcs(fs, a)`, projections, and fibers (`th2`–`th17`), and structural induction proving `Diagram(H, E) ∈ X` for every ZF-formula `H` whenever `E ∈ X` and `X` is closed under A1–A7 (`th18`–`th24`).
- **Verification**: Full `lake build` green (158/158 jobs, 0 errors, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th1`, `th22`, `th29`, `th37` shows only `[propext, Classical.choice, Quot.sound]`.

### CQC_SIM1 (Index 151) — `MizarCCL/CQC_SIM1.lean`
- **Source**: `vendor/mml/cqc_sim1.miz` (2647 lines) — *Similarity of Formulae*
- **Translation**: `MizarCCL/CQC_SIM1.lean` (1638 lines), wired into `MizarCCL.lean`
- **Coverage**: 46/46 theorems (`th1`–`th46`), 14 definitions (`symOfBoundVar` = `Def1`, `NBI` = `Def2`, `index` = `Def3`, `QuantNbr` = `Def4`, `separate0` = `Def5`, `separate` = `Def6`, `cqcSub` `(p, x, y)` = `Def7`, `SepVar` = `Def8`, `areSimilar` = `Def9`, `SepFunc` = `Def10`, `SepFunc_p` = `Def11`, `SepFunc_a` = `Def12`, `SepFunc_h` = `Def13`, `areSimilar'` = `Def14`), 6 schemes (`sch_QCFuncExN`, `sch_CQCF2FuncEx`, `sch_CQCF2FUniq`, `sch_MaxFinDomElem`, `sch_CQCInd`, `sch_Sepregression`), 3 redefinitions (`NBI_nonempty`, `areSimilar_reflexive`, `areSimilar_symmetric`), and registration.
- **Notes**: Complete pure-`TarskiSet` formalization of alpha-equivalence (similarity) of CQC formulas: symbol indices and non-bound-in symbol sets `NBI(p)` and `index(p)` (`th1`–`th14`, `th19`–`th23`), quantifier depth `QuantNbr(p)` (`th15`–`th18`), variable-separation operator `Separate(p, t)` and `SepVar(p)` (`th24`–`th35`), structural similarity relation `p, q are_similar` and its reflexive/symmetric/transitive equivalence properties (`th36`–`th38`), recursive separation decomposition `SepFunc` (`th39`–`th43`), and the fundamental theorem that two CQC formulas are similar iff their variable separations coincide (`th44`–`th46`).
- **Verification**: Full `lake build` green (159/159 jobs, 0 errors, 0 warnings in `MizarCCL/CQC_SIM1.lean`, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_QCFuncExN`, `sch_CQCF2FuncEx`, `NBI_nonempty`, `th20`, `th34`, `th44`, `th46` shows only `[propext, Classical.choice, Quot.sound]`.

### STRUCT_0 (Index 152) — `MizarCCL/STRUCT_0.lean`
- **Source**: `vendor/mml/struct_0.miz` (858 lines) — *Preliminaries to Structures*
- **Translation**: `MizarCCL/STRUCT_0.lean` (724 lines), wired into `MizarCCL.lean`
- **Coverage**: 4/4 theorems (`th1`–`th4`), 5 structures (`OneSorted`, `ZeroStr`, `OneStr`, `ZeroOneStr`, `TwoSorted`), 21 definitions (`Def1`–`Def21`), and all existence/coherence cluster registrations.
- **Notes**: Introduces Mizar's root structure hierarchy in pure `TarskiSet` using Lean 4 `structure` inheritance (`ZeroOneStr extends ZeroStr, OneStr`, `TwoSorted extends OneSorted`): carrier modes (elements, subsets, functions, sequences, covers, operations), pointed constants `0.S` and `1.S`, `degenerated`, `trivial`, `finite`/`infinite`, `zero`, `void`, `NonZero S`, `C-element`, `feasible`, and `trivial'`.
- **Verification**: Full `lake build` green (160/160 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `def10`, `th1`–`th4`, `exists_nonDegenerated_ZeroOneStr`, `exists_infinite_OneSorted` shows only `[propext, Classical.choice, Quot.sound]`.

### ALGSTR_0 (Index 153) — `MizarCCL/ALGSTR_0.lean`
- **Source**: `vendor/mml/algstr_0.miz` (857 lines) — *Basic Algebraic Structures*
- **Translation**: `MizarCCL/ALGSTR_0.lean` (526 lines), wired into `MizarCCL.lean`
- **Coverage**: 0/0 theorems (structure/definition/registration article), 6 structures (`AddMagma`, `AddLoopStr`, `MultMagma`, `MultLoopStr`, `MultLoopStr0`, `DoubleLoopStr`), 42 definitions (`Def1`–`Def42`), and all existence/coherence registrations.
- **Notes**: Builds Mizar's core algebraic structure hierarchy over `STRUCT_0` with diamond `structure ... extends` inheritance: binary operations `+` and `*`, trivial 1-element instances (`TrivialAddMagma`, `TrivialAddLoopStr`, `TrivialMultMagma`, `TrivialMultLoopStr`, `TrivialMultLoopStr0`, `TrivialDoubleLoopStr`), left/right/two-sided additive and multiplicative cancelability, complementability, `-x`, `v - w`, invertibility, `/x`, `x"`, and almost-cancelability / almost-invertibility.
- **Verification**: Full `lake build` green (161/161 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `neg_unique`, `inv_unique`, `inv0_unique`, `TrivialAddLoopStr_isComplementable`, `TrivialMultLoopStr0_isAlmostInvertible`, `exists_oneElement_DoubleLoopStr` shows only `[propext, Classical.choice, Quot.sound]`.

### PRE_TOPC (Index 154) — `MizarCCL/PRE_TOPC.lean`
- **Source**: `vendor/mml/pre_topc.miz` (1518 lines) — *Topological Spaces and Continuous Functions*
- **Translation**: `MizarCCL/PRE_TOPC.lean` (905 lines), wired into `MizarCCL.lean`
- **Coverage**: 36/36 theorems (`th1`–`th36`), 1 structure (`TopStruct`), 14 definitions (`Def1`–`Def14`: `isTopSpace`, `isOpen`, `isClosed`, `isSubSpace`, `restrictTop` `T|P`, `isContinuous`, `Cl`, `isT0`, `isT1`, `isT2`, `isRegular`, `isNormal`, `isT3`, `isT4`), and all existence/coherence registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of general topology: topological spaces, open/closed duality (`th1`–`th6`), subspace topology and `T|P` (`th7`–`th13`), arbitrary intersections of closed sets (`th14`), Kuratowski closure operator `Cl A` (`th15`–`th24`, idempotence), continuity and corestriction (`th25`–`th27`, constant maps), separation axioms `T_0`–`T_4` with `T_2 → T_1 → T_0`, and `TopStruct` forgetful-projection invariance (`th28`–`th36`).
- **Verification**: Full `lake build` green (162/162 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `subSpace_isTopSpace`, `th7`, `th14`, `th16`, `th20`, `th22`, `th26`, `th27`, `constFunc_isContinuous` shows only `[propext, Classical.choice, Quot.sound]`.

### ORDERS_2 (Index 155) — `MizarCCL/ORDERS_2.lean`
- **Source**: `vendor/mml/orders_2.miz` (2290 lines) — *Kuratowski - Zorn Lemma*
- **Translation**: `MizarCCL/ORDERS_2.lean` (1012 lines), wired into `MizarCCL.lean`
- **Coverage**: 56/56 theorems (`th1`–`th56`), 1 structure (`RelStr`), 13 definitions (`Def1`–`Def13`: `isTotal`, `isReflexive`, `isTransitive`, `isAntisymmetric`, `le`, `lt`, `isStronglyConnected`/`isChain`, `UpperCone`, `LowerCone`, `InitSegm`, `isInitialSegm`, `isFChain`, `Chains`), and registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of relational structures, posets, chains (`th1`–`th13`), upper/lower cones (`th14`–`th23`), initial segments of well-ordered subsets (`th24`–`th35`), Bourbaki–Witt / Zermelo `f`-chains and their union `⋃ (Chains f)` (`th36`–`th45`), linear-order restrictions and extrema (`th46`–`th54`), and the Kuratowski–Zorn Lemma for both maximal (`th55`) and minimal (`th56`) elements.
- **Verification**: Full `lake build` green (163/163 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th35`, `th41`, `th45`, `th48`, `th55`, `th56` shows only `[propext, Classical.choice, Quot.sound]`.

### GRAPH_1 (Index 156) — `MizarCCL/GRAPH_1.lean`
- **Source**: `vendor/mml/graph_1.miz` (2243 lines) — *Graphs*
- **Translation**: `MizarCCL/GRAPH_1.lean` (924 lines), wired into `MizarCCL.lean`
- **Coverage**: 34/34 theorems (`th1`–`th34`), 1 structure (`MultiGraphStruct`), 25 definitions (`Def1`–`Def25`: `dom`/`cod`, `unionGraph` `G1 ∪ G2`, `isSumOf`, `isOriented`, `isNonMulti`, `isSimple`, `isConnected`, `isFiniteGraph`, `joins`, `areIncident`, `isChain`, `isOrientedChain`, `isPath`, `isOrientedPath`, `isCyclic`, `isCycle`, `isOrientedCycle`, `isSubgraph`, `VerticesCount`, `EdgesCount`, `EdgesIn`, `EdgesOut`, `Degree`, `boolGraph`), and scheme `sch_GraphSeparation`.
- **Notes**: Complete pure-`TarskiSet` formalization of directed multigraphs extending `STRUCT_0.TwoSorted`, with canonical injective 4-tuple graph encoding `encodeGraph` for `boolGraph G` and `GraphSeparation`: tolerant graph union algebra (`th5`–`th13`), chain prefixes (`th4`, `th14`), subgraph partial order and hereditary properties (`th15`–`th27`), and subgraph powerset `bool G` lattice properties (`th28`–`th34`).
- **Verification**: Full `lake build` green (164/164 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `sch_GraphSeparation`, `th4`, `th9`, `th15`, `th21`, `th28`, `th32`, `th34` shows only `[propext, Classical.choice, Quot.sound]`.

### CAT_1 (Index 157) — `MizarCCL/CAT_1.lean`
- **Source**: `vendor/mml/cat_1.miz` (1802 lines) — *Introduction to Categories and Functors*
- **Translation**: `MizarCCL/CAT_1.lean` (1508 lines), wired into `MizarCCL.lean`
- **Coverage**: 85/85 active theorems (`th1`–`th90`, skipping Mizar-canceled `th3`, `th10`, `th19`, `th20`, `th26`), 1 structure (`CatStr` extending `GRAPH_1.MultiGraphStruct`), 22 definitions (`isObject`, `isMorphism`, `dom`, `cod`, `comp`, `Hom`, `isMorphismOf`, `isCategoryLike`, `isTransitive`, `isAssociative`, `isReflexive`, `withIdentities`, `oneCat`, `isCategory`, `idM`, `isMonic`, `isEpi`, `isInvertible`, `invM`, `isTerminal`, `isInitial`, `areIsomorphic`, `isFunctor`, `Obj`, `objApply`, `idFunctor`, `isIsomorphicFunctor`, `isFull`, `isFaithful`, `homFunctor`), and all cluster registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of categories and functors: `1Cat(o,m)` (`th11`–`th14`), category axioms and composition/identity laws (`th15`–`th30`), monics/epis/invertibles and inverses (`th31`–`th47`), initial/terminal/isomorphic objects (`th48`–`th60`), functors, object maps `Obj(T)`, functor composition and identity (`th61`–`th79`), and isomorphic/full/faithful functors with `hom(T, c, c')` characterizations (`th80`–`th90`).
- **Verification**: Full `lake build` green (165/165 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th9`, `oneCat_isCategory`, `th25`, `th45`, `th47`, `th52`, `th60`, `th73`, `th80`, `th89`, `th90` shows only `[propext, Classical.choice, Quot.sound]`.

### LATTICES (Index 158) — `MizarCCL/LATTICES.lean`
- **Source**: `vendor/mml/lattices.miz` (940 lines) — *Introduction to Lattice Theory*
- **Translation**: `MizarCCL/LATTICES.lean` (927 lines), wired into `MizarCCL.lean`
- **Coverage**: 25/25 active theorems (`th3`–`th27`, skipping Mizar-canceled `th1`–`th2`), 3 structures (`MeetSemiLattStr`, `JoinSemiLattStr`, `LattStr`), 25 definitions (`Def1`–`Def25`: `join`, `meet`, `le`, lattice axioms, `isDistributive`, `isModular`, `isLowerBounded`, `isUpperBounded`, `isBounded`, `Bottom`, `Top`, `isComplementOf`, `isComplemented`, `isBoolean`, `compl`, `isInitial`, `isFinal`, `isMeetClosed`, `isJoinClosed`), and all cluster registrations (including 1-element Boolean modular lattice existence and idempotence reductions).
- **Notes**: Complete pure-`TarskiSet` lattice theory: distributivity duality (`th3`), lattice partial order (`th4`–`th9`), self-dual median characterization of distributivity (`th10`, `th13`), cancellation (`th12`), `distributive -> modular`, `Bottom`/`Top` laws (`th14`–`th19`), Boolean complements & De Morgan laws (`th20`–`th26`), and initial/final subsets (`th27`).
- **Verification**: Full `lake build` green (166/166 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `exists_Boolean_Lattice`, `th3`, `th10`, `th12`, `th13`, `th23`, `th24`, `th25`, `th26`, `th27` shows only `[propext, Classical.choice, Quot.sound]`.

### TOPS_1 (Index 159) — `MizarCCL/TOPS_1.lean`
- **Source**: `vendor/mml/tops_1.miz` (1574 lines) — *Subsets of Topological Spaces*
- **Translation**: `MizarCCL/TOPS_1.lean` (1096 lines), wired into `MizarCCL.lean`
- **Coverage**: 71/71 theorems (`th1`–`th71`) and 8 definitions (`Def1`–`Def8`: `Int`, `Fr`, `isDense`, `isBoundary`, `isNowhereDense`, `isCondensed`, `isClosedCondensed`, `isOpenCondensed`).
- **Notes**: Complete pure-`TarskiSet` general topology of subsets: closure/open/closed laws (`th1`–`th14`), interior and Kuratowski closure-interior identity (`th15`–`th27`), frontier algebra and `Fr Fr Fr K = Fr Fr K` (`th28`–`th43`), dense/boundary/nowhere-dense subsets (`th44`–`th60`), and condensed/closed-condensed/open-condensed subsets (`th61`–`th71`).
- **Verification**: Full `lake build` green (167/167 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th13`, `th22`, `th26`, `th36`, `th41`, `th45`, `th51`, `th58`, `th66`, `th68`, `th71` shows only `[propext, Classical.choice, Quot.sound]`.

### CONNSP_1 (Index 160) — `MizarCCL/CONNSP_1.lean`
- **Source**: `vendor/mml/connsp_1.miz` (1629 lines) — *Connected Spaces*
- **Translation**: `MizarCCL/CONNSP_1.lean` (1231 lines), wired into `MizarCCL.lean`
- **Coverage**: 46/46 theorems (`th1`–`th46`) and 7 definitions (`Def1`–`Def7`: `areSeparated`, `isConnectedSpace`, `isConnected`, `areJoined`, `isComponent`, `isComponentOf`, `ComponentOf`).
- **Notes**: Complete pure-`TarskiSet` theory of connectedness: separated subsets (`th1`–`th9`), connected spaces and continuous images (`th10`–`th14`), connected subsets, closures, unions of connected families (`th15`–`th27`), joined points (`th28`–`th31`), and connected components `ComponentOf x` and component covers (`th32`–`th46`).
- **Verification**: Full `lake build` green (168/168 jobs, 0 errors, 0 linter warnings, 0 `sorry`/`admit`/`axiom`); `#print axioms` on `th4`, `th9`, `th14`, `th17`, `th20`, `th22`, `th24`, `th25`, `th28`, `th37`, `th40`, `th43` shows only `[propext, Classical.choice, Quot.sound]`.

### TOPS_2 (index 161)

- **File**: `MizarCCL/TOPS_2.lean` (module format, wired into `MizarCCL.lean`)
- **Coverage**: All 65/65 theorems (`th1`–`th65`) and 5 definitions (`isOpenFamily`, `isClosedFamily`, `restrictFamily`, `invFun`, `isHomeomorphism`, plus `preimageFamily`) from `vendor/mml/tops_2.miz`.
- **Verification**: Full `lake build` green (169/169 jobs), zero linter warnings, zero `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### RLVECT_1 (index 162)

- **File**: `MizarCCL/RLVECT_1.lean` (module format, wired into `MizarCCL.lean`)
- **Coverage**: Structure `RLSStruct`, 13 definitions (`VECTOR`, `smul`, `isAbelian`, `isAddAssociative`, `isRightZeroed`, `isVectorDistributive`, `isScalarDistributive`, `isScalarAssociative`, `isScalarUnital`, `TrivialRLSStruct`, `isRealLinearSpace`, `Sum`, `isZeroed`), and all 83/83 theorems (`th1`–`th83`) from `vendor/mml/rlvect_1.miz`.
- **Verification**: Full `lake build` green (170/170 jobs), zero linter warnings, zero `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### RLSUB_1 (index 163)

- **File**: `MizarCCL/RLSUB_1.lean` (module format, wired into `MizarCCL.lean`)
- **Coverage**: 6 definitions (`isLinearlyClosed`, `isSubspace`, `ZeroSubspace`, `OmegaSubspace`, `coset`, `isCoset`, plus `mkSubspace`) and all 82/82 theorems (`th1`–`th82`) from `vendor/mml/rlsub_1.miz`.
- **Verification**: Full `lake build` green (171/171 jobs), zero linter warnings, zero `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 164. GROUP_1 (`MizarCCL/GROUP_1.lean`)
- **MML source**: `vendor/mml/group_1.miz` (51 theorems, 13 definitions)
- **Definitions**: `isGroupLike` (`Def1`), `isUnital` (`Def2`), `isAssociative` (`Def3`), `oneG` (`Def4`), `invG` (`Def5`), `inverseOp` (`Def6`), `power` (`Def7`), `pow` (`Def8`), `isPeriodic` (`Def9`), `isBeingOfOrder` (`Def10`), `ord` (`Def11`), `isCommutative` (`Def12`), `isGroup` (group predicate), `realAddGroup` (`multMagma (# REAL, addreal #)`).
- **Theorems**: `th1`–`th51` (51/51): group-like and associative axioms, `realAddGroup` as an associative group-like magma, uniqueness of identity and inverses, cancellation laws, equation solving, inverse of identity and products, double inverse, commutativity with inverses, unity and inverse operator characterization wrt `SETWISEO` and `FINSEQOP`, integer powers (`h |^ i`) with exponent laws (`h |^ (i+j)`, `h |^ (i*j)`, `(h |^ i)" = h" |^ i = h |^ (-i)`), periodic elements and finite order (`ord h`), divisibility criterion `h |^ n = 1_G ↔ ord h ∣ n`, finite groups are periodic, and commutative group laws (`(a*b)" = a"*b"`, `(a*b)|^i = a|^i * b|^i`, commutativity of powers).
- **Verification**: `lake build` green (0 warnings), no `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 165. VECTSP_1 (`MizarCCL/VECTSP_1.lean`)
- **MML source**: `vendor/mml/vectsp_1.miz` (37 theorems, 1 structure, 19 definitions)
- **Structure & Definitions**: `G_Real` (`Def1`), `isAddGroup`, `isAbGroup`, `isRightDistributive` (`Def2`), `isLeftDistributive` (`Def3`), `isRightUnital` (`Def4`), `F_Real` (`Def5`), `isWellUnital` (`Def6`), `isDistributive` (`Def7`), `isLeftUnital` (`Def8`), `def9` (`almost_left_invertible` compatibility), `isField`, `def10` (`x"` compatibility), `divF` (`Def11`), `VectSpStr` (vector space structure over a `1-sorted`), `smul` (`Def12`), `comp` (`Def13`), `isVectorDistributive` (`Def14`), `isScalarDistributive` (`Def15`), `isScalarAssociative` (`Def16`), `isScalarUnital` (`Def17`), `isVectSp`, `isFanoian` (`Def18`, `def19`), `isAdditive` (`Def20`).
- **Theorems**: `th1`–`th37` (37/37): `G_Real` and `F_Real` axioms, field cancellation, ring zero-product and sign identities (`x*0 = 0`, `0*x = 0`, `x*(-y) = -(x*y)`, `(-x)*y = -(x*y)`, `(-x)*(-y) = x*y`, distributivity over subtraction, integral domain law `x*y = 0 ↔ x = 0 ∨ y = 0`), vector space scalar identities (`0*v = 0`, `(-1)*v = -v`, `x*0 = 0`, `x*v = 0 ↔ x = 0 ∨ v = 0`, `x"*(x*v) = v`, `-(x*v) = (-x)*v = x*(-v)`, `x*(v-w) = x*v - x*w`), field inverse involution `(x")" = x`, `1 + 1 ≠ 0` in `F_Real`, additive group subtraction/negation laws, linear equation solving in fields, `AbGroup` as a commutative `GROUP_1.isGroup`, powers of `0.L` for `n > 0`, and `1.L = 1_L` for well-unital `MultLoopStr`.
- **Verification**: `lake build` green (0 warnings), no `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 166. ALGSTR_1 (`MizarCCL/ALGSTR_1.lean`)
- **MML source**: `vendor/mml/algstr_1.miz` (17 theorems, 12 definitions)
- **Definitions**: `Extract` (`Def1`), `isLeftZeroed` (`Def2`), `isAddLeftInvertible` (`Def3`), `isAddRightInvertible` (`Def4`), `isLoopLike` (`Def5`), `isLoop`, `isInvertible` (`Def6`), `isMultLoop`, `isMultGroup`, `divM` (`Def7`), `multEX_0` (`Def8`), `isAlmostInvertible` (`Def9`), `isMultLoop0Like` (`Def10`), `isMultLoop0`, `isMultGroup0`, `def11` (inverse compatibility on `multLoopStr_0`), `divM0` (`Def12`).
- **Theorems**: `th1`–`th17` (17/17): right-zeroed/right-inverse/associative `addLoopStr` gives two-sided zero and left inverses, `Trivial-addLoopStr` and `Trivial-multLoopStr` uniqueness, characterizations of `Loop-like`, `AddGroup`, `AbGroup`, `multGroup`, `commutative multGroup`, two-sided inverse in `multGroup` and `multLoopStr_0`, real division existence (`th14`, `th15`), and characterization of `multLoop_0-like`.
- **Verification**: `lake build` green (0 warnings), no `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 167. COMPTS_1 (`MizarCCL/COMPTS_1.lean`)
- **MML source**: `vendor/mml/compts_1.miz` (23 theorems, 5 definitions)
- **Definitions**: `isCompact` (`Def1`), `def2` (`regular` compatibility), `def3` (`normal` compatibility), `isCompactSubset` (`Def4`), `oneTopSp` (`Def5`, discrete space `1TopSp D`).
- **Theorems**: `th1`–`th23` (23/23): space vs full-subset compactness, subspace compactness (`th2`, `th3`, `th19`), finite intersection property characterizations (`th4`, `th5`), point-from-compact separation in Hausdorff spaces (`th6`), compact subsets of Hausdorff spaces are closed (`th7`), closed subsets of compact spaces/subsets are compact (`th8`, `th9`), finite union and Hausdorff intersection of compact subsets (`th10`, `th11`), compact Hausdorff spaces are regular and normal (`th12`, `th13`), continuous images of compact spaces/subsets (`th14`, `th15`), closed-map and homeomorphism theorems for compact-to-Hausdorff maps (`th16`, `th17`), finite spaces are compact (`th18`), pasting lemmas on two compact subspaces intersecting in 1 or 2 points (`th20`, `th21`), and `TopStruct` invariance (`th22`, `th23`).
- **Verification**: `lake build` green (0 warnings), no `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 168. `RLSUB_2` (`MizarCCL/RLSUB_2.lean`, 1,477 lines)
- **MML source**: `vendor/mml/rlsub_2.miz` (65 theorems, 8 definitions).
- **Translated**: All 65/65 theorems (`th1`–`th65`), all 8 Mizar definitions (`subAdd`, `subMeet`, `Subspaces`, `isTheDirectSumOf`, `isLinearCompl`, `decomp`, `SubJoin`, `SubMeet`) plus `sumCarrier`, `subspaceOf`, and `SubspaceLattice` (11 defs total).
- **Key results**: Sum `W1 + W2` and intersection `W1 / W2` of real linear subspaces (`th1`–`th32`, including modular law `th29`), subspace family `Subspaces(V)` (`th33`–`th37`), direct sums and linear complements including Zorn's-lemma existence of linear complements via `ORDERS_1.th67` (`th38`–`th44`), unique direct-sum decomposition `decomp` (`th45`–`th53`), and the bounded modular lattice `SubspaceLattice V` with bottom `ZeroSubspace V` and top `V` (`th54`–`th65`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 169. `MIDSP_1` (`MizarCCL/MIDSP_1.lean`, 853 lines)
- **MML source**: `vendor/mml/midsp_1.miz` (1 structure, 17 definitions + 1 mode, 56 theorems).
- **Translated**: 1 structure (`MidStr`), 18 definitions (`mid`, `Example`, `isMidSpLike`, `isMidSp`, `cong`, `bvEq`, `equivClass`, `isVector`, `ID`, `vecAdd`, `vect`, `vecNeg`, `setvect`, `setvectAdd`, `addvect`, `complvect`, `zerovect`, `vectgroup`), and all 56/56 theorems (`th1`–`th56`).
- **Key results**: Midpoint-algebra axioms and cancellation laws (`th1`–`th9`), congruence relation `@@` on pairs (`th10`–`th18`), bound-vector equivalence `##` (`th19`–`th24`), free vectors `p~` and zero vector `ID(M)` (`th25`–`th34`), atlas `vect(a, b)` (`th35`–`th40`), and the abelian vector group `vectgroup(M)` (`th41`–`th56`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 170. `FUNCSDOM` (`MizarCCL/FUNCSDOM.lean`, 878 lines)
- **MML source**: `vendor/mml/funcsdom.miz` (1 structure, 9 definitions + 2 modes, 27 theorems).
- **Translated**: 1 structure (`AlgebraStr`), 11 definitions (`RealFuncAdd`, `RealFuncMult`, `RealFuncExtMult`, `RealFuncZero`, `RealFuncUnit`, `RealVectSpace`, `RRing`, `isRing`, `RAlgebra`, `isVectorAssociative`, `isAlgebra`), and all 27/27 theorems (`th1`–`th27`), plus `RealVectSpace_isRealLinearSpace` and `RAlgebra_isAlgebra`.
- **Key results**: Pointwise addition, multiplication, and scalar multiplication on `Funcs(A, REAL)` (`th1`–`th16`), two-point indicator basis and 2-dimensional real linear space existence (`th17`–`th23`), commutative ring `RRing(A)` (`th24`–`th26`), and real commutative algebra `RAlgebra(A)` (`th27`, `RAlgebra_isAlgebra`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 171. `VECTSP_2` (`MizarCCL/VECTSP_2.lean`, 1,007 lines)
- **MML source**: `vendor/mml/vectsp_2.miz` (2 structures, 15 definitions/modes, 37 theorems).
- **Translated**: 2 structures (`RightModStr`, `BiModStr`), 15 definitions (`isDomRingLike`, `isComRing`, `isDomRing`, `isSkewField`, `div`, `rmul`, `AbGr`, `LeftModule`, `RightModule`, `BiModule`, `isLeftMod`, `isRightModLike`, `isRightMod`, `isBiModLike`, `isBiMod`), and all 37/37 theorems (`th1`–`th37`).
- **Key results**: Integral domains `domRing` and skew-fields `Skew-Field` with division `x / y` and inverse arithmetic (`th1`–`th22`), left/right/bi-module constructions `LeftModule R`, `RightModule R`, `BiModule(R1, R2)` (`th23`–`th27`), and `MOD_1` ring and module cancellation/negation laws (`th28`–`th37`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### 172. `FILTER_0` (`MizarCCL/FILTER_0.lean`, 1,678 lines)
- **MML source**: `vendor/mml/filter_0.miz` (12 definitions + 2 modes, 74 theorems).
- **Translated**: 14 definitions (`isFilter`, `topFilter`, `principalFilter`, `isUltrafilter`, `filterGen`, `isPrime`, `isImplicative`, `isILattice`, `impl`, `setMeet`, `latt`, `iffOp`, `equivalenceWrt`, `areEquivWrt`), and all 74/74 theorems (`th1`–`th74`).
- **Key results**: Lattice order monotonicity (`th1`–`th7`), filters, principal filters, Zorn's-lemma ultrafilter extension via `ORDERS_1.th65`, and generated filters `<.D.)` (`th8`–`th26`), implicative (Heyting) lattices `p => q`, deduction theorem `th40`, Boolean ultrafilter characterization and Stone separation `th47` (`th27`–`th47`), filter sublattice `latt F` preserving modularity/distributivity/implicativity/Boolean structure (`th48`–`th60`), bi-implication congruence `equivalence_wrt F` (`th61`–`th72`), and inf/sup characterizations (`th73`–`th74`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### `LATTICE2` (index 173) — Completed
- **File**: `MizarCCL/LATTICE2.lean` (1255 lines), imported in `MizarCCL.lean`.
- **Definitions (7)**: `absorbs`, `dual` (`L.:`), `FinJoin`, `FinMeet`, `isD0Lattice`, `isHeyting`, `isHLattice`.
- **Theorems (68 + 5 registrations)**: `th1`–`th68` covering function restriction/override helpers (`th1`–`th10`), absorption characterization of lattices and dual lattice involution (`th11`–`th13`), bottom/top unity and distributivity/absorption laws (`th14`–`th27`), `FinJoin` via `SETWISEO.setwiseFold` (`th28`–`th35`), dual lattice order reversal and `FinMeet` (`th36`–`th50`), `0_Lattice` and `1_Lattice` unity and empty-subset finite joins/meets (`th51`–`th62`), `D0_Lattice` infinite-style finite-join distributivity (`th63`–`th66`), Heyting lattice characterization and finiteness duality (`th67`–`th68`), plus cluster registrations `dual_isLattice`, `finite_isLowerBounded`, `finite_isUpperBounded`, `finite_isBounded`, and `distributive_finite_isHeyting`.
- **Verification**: Full `lake build` green (0 warnings on `LATTICE2.lean`), `grep` clean (0 `sorry`/`admit`/`axiom`), `#print axioms` spot-checks depend only on `[propext, Classical.choice, Quot.sound]`.

### RLVECT_2 (index 174) — `MizarCCL/RLVECT_2.lean`
- **Source**: `vendor/mml/rlvect_2.miz` (3,661 lines).
- **Coverage**: 20 definitions (`isLinearCombination`, `Carrier`, `isLinearCombinationOf`, `SumSet`, `ZeroLC`, `lcTermFn`, `SumLC`, `lcAdd`, `lcSmul`, `lcNeg`, `lcSub`, `LinComb`, `lcCast`, `LCAdd`, `LCMult`, `LC_RLSpace`, `LC_RLSpace_sub`, plus `LC_RLSpace_isRealLinearSpace` and `LC_RLSpace_sub_isSubspace`) and all **71/71 theorems** (`th1`–`th71`).
- **Key architecture**: Bridges `RLVECT_1.Sum V F` to `SETWISEO.setwiseFold V.addF (dom F) F'` via `Sum_eq_setwiseFold`, giving clean permutation-invariance (`th6`), `SumSet` (`th8`–`th18`), and `SumLC` (`th29`–`th36`) via `SETWOP_2.th2`/`th4`/`th5`/`th8`, followed by the real linear space `LC_RLSpace(V)`, its subspace `LC_RLSpace_sub V A`, and `VectSpStr` over a ring `R` (`th66`–`th71`).
- **Verification**: Full `lake build` green with 0 warnings, `grep` clean for `sorry`/`admit`/`axiom`, `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### METRIC_1 (index 175) — `MizarCCL/METRIC_1.lean`
- **Source**: `vendor/mml/metric_1.miz` (1,219 lines).
- **Coverage**: `MetrStruct` structure + 32 definitions (`dist`, `Empty2ToZero`, `isFnReflexive`/`Discerning`/`Symmetric`/`Triangle`, `isReflexive`/`Discerning`/`Symmetric`/`Triangle`, `isMetrSpace`, `trivialMetrSpace`, `discrete_dist`, `DiscreteSpace`, `real_dist`, `RealSpace`, `Ball`, `cl_Ball`, `Sphere`, `isFnStrongDiscerning`, `isStrongDiscerning`, `isUltra`, `isPseudoMetricSpace`, `isSemiMetricSpace`, `isNonSymmetricMetricSpace`, `isUltraMetricSpace`, `Set_to_zero`, `ZeroSpace`, `isBetween`, `open_dist_Segment`, `close_dist_Segment`), all cluster registrations, and all **34/34 theorems** (`th1`–`th34`).
- **Verification**: Full `lake build` green with 0 warnings, `grep` clean for `sorry`/`admit`/`axiom`, `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### REAL_LAT (index 176) — `MizarCCL/REAL_LAT.lean`
- **Source**: `vendor/mml/real_lat.miz` (634 lines).
- **Coverage**: 6 definitions (`minreal`, `maxreal`, `Real_Lattice`, `maxfuncreal`, `minfuncreal`, `RealFunc_Lattice`), cluster registrations (`Real_Lattice_isDistributiveLattice`, `RealFunc_Lattice_isLattice`), and all **28/28 theorems** (`th1`–`th28`).
- **Verification**: Full `lake build` green with 0 warnings, `grep` clean for `sorry`/`admit`/`axiom`, `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### CAT_2 (index 177) — `MizarCCL/CAT_2.lean`
- **Source**: `vendor/mml/cat_2.miz` (2,179 lines).
- **Coverage**: 12 definitions (`constFunctor`, `Funct`, `isFunctorDomain`, `isSubcategory`, `incl`, `isFullSubcategory`, `fullSubcatMorphs`, `prodCat`, `curriedL`, `curriedR`, `pr1Cat`, `pr2Cat`), functor/category registrations (`constFunctor_isFunctor`, `prodCat_isCategory`, `pr1Cat_isFunctor`, `pr2Cat_isFunctor`, `complex_isFunctor`, `productFunc_isFunctor`), and all **41/41 non-canceled theorems** (`th5`–`th23`, `th25`, `th27`–`th41`, `th44`–`th45`, `th47`–`th48`, `th50`).
- **Verification**: Full `lake build` green with 0 warnings, `grep` clean for `sorry`/`admit`/`axiom`, `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

## RLVECT_3 (index 178) — Completed
- File: `MizarCCL/RLVECT_3.lean` (1,169 lines)
- Source: `vendor/mml/rlvect_3.miz` (1,974 lines; Wojciech A. Trybulec)
- Public definitions (4): `isLinearlyIndependent` (`Def1`), `linCarrier`, `Lin` (`Def2`), `isBasis` (`Def3`), plus subspace registration `Lin_isSubspace`
- Theorems: **34 / 34** (`th1`–`th34`), including linearity of `SumLC` (`th1`–`th4`), linear independence characterizations (`th5`–`th13`), linear span `Lin(A)` properties (`th14`–`th23`), Zorn's-lemma basis extension `th24` and basis extraction `th25` via `ORDERS_1.th67`, basis corollaries `th26`–`th27`, and auxiliary theorems `th28`–`th34`.
- Verification: `lake build` green (186 jobs, 0 warnings on `RLVECT_3`), `grep sorry|admit|axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

## GROUP_2 (index 179) — Completed
- File: `MizarCCL/GROUP_2.lean` (1,990 lines)
- Source: `vendor/mml/group_2.miz` (3,124 lines; Wojciech A. Trybulec)
- Public definitions (17): `setInv` (`Def1`), `setMul` (`Def2`), `lMul`/`rMul` (`Def4`), `isSubgroup` (`Def5`), `mkSubgroup`, `trivialSubgroup` (`Def7`), `omegaSubgroup` (`Def8`), `carr` (`Def9`), `subMeet` (`Def10`), `setSubMul`/`subSetMul` (`Def12`), `lCoset`/`rCoset` (`Def13`), `LeftCosets` (`Def15`), `RightCosets` (`Def16`), `Index` (`Def17`/`Def18`).
- Theorems: **156 / 156** (`th1`–`th156`), covering subset inverses and products (`th1`–`th38`), subgroup characterizations and existence (`th39`–`th62`), trivial/full/meet subgroups (`th63`–`th93`), cosets and equipotence (`th94`–`th133`), coset families, index, finite disjoint union cardinality (`th156`), and Lagrange's theorem (`th147`–`th149`, `th150`–`th155`).
- Verification: `lake build` green (187 jobs, 0 warnings on `GROUP_2`), `grep sorry|admit|axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).
### VECTSP_4 (index 180) — Subspaces and Cosets of Subspaces in Vector Spaces
- **Source**: `vendor/mml/vectsp_4.miz` (1,838 lines; 6 definition blocks, 82 theorems, 0 canceled)
- **Translation**: `MizarCCL/VECTSP_4.lean` (1,178 lines)
- **Definitions (8)**: `isRing`, `isLinearlyClosed`, `isSubspace`, `mkSubspace`, `ZeroSubspace`, `OmegaSubspace`, `coset`, `isCoset`
- **Theorems**: **82/82** (`th1`–`th82`), covering linearly closed subsets, subspace characterization and closure properties, zero/omega subspaces, subspace uniqueness and containment (`th25`–`th39`), cosets of subspaces (`th40`–`th73`), and coset equivalence/partition properties (`th74`–`th82`).
- **Verification**: Full `lake build` green (0 warnings on `MizarCCL/VECTSP_4.lean`), `grep` clean of `sorry`/`admit`/`axiom`, `#print axioms` spot-checks (`th34`, `th51`, `th57`, `th67`, `th82`) depend only on `[propext, Classical.choice, Quot.sound]`.
### VECTSP_5 (index 181) — Operations on Subspaces in Vector Space
- **Source**: `vendor/mml/vectsp_5.miz` (2,201 lines; 8 definition blocks, 1 registration, 62 theorems, 0 canceled)
- **Translation**: `MizarCCL/VECTSP_5.lean` (1,618 lines)
- **Definitions (10)**: `sumCarrier`, `subAdd`, `subMeet`, `Subspaces`, `isTheDirectSumOf`, `isLinearCompl`, `decomp`, `SubJoin`, `SubMeet`, `SubspaceLattice` (plus registration `Subspaces_nonempty` and Zorn's-lemma complement existence `exists_linear_compl` over a field)
- **Theorems**: **62/62** (`th1`–`th62`), covering subspace sum and meet algebra (`th1`–`th25`), modular inclusions and the modular law (`th26`–`th35`), `Subspaces(M)` (`th36`), direct sums and linear complements (`th37`–`th44`), coset intersection characterization and uniqueness of direct-sum decompositions (`th45`–`th56`), and the bounded modular (and complemented over fields) lattice of subspaces (`th57`–`th62`).
- **Verification**: Full `lake build` green (0 warnings on `MizarCCL/VECTSP_5.lean`), `grep` clean of `sorry`/`admit`/`axiom`, `#print axioms` spot-checks (`exists_linear_compl`, `th30`, `th46`, `th57`, `th62`) depend only on `[propext, Classical.choice, Quot.sound]`.
### NORMSP_0 (index 182) — Preliminaries to Normed Spaces
- **Source**: `vendor/mml/normsp_0.miz` (222 lines; 2 structures, 6 definition blocks, 5 registrations, 0 standalone theorems)
- **Translation**: `MizarCCL/NORMSP_0.lean` (227 lines)
- **Structures (2)**: `NStr`, `NZeroStr`
- **Definitions (4)**: `norm` (`||.x.||`), `normFun` (`||.f.||`), `isDiscerning`, `isReflexive`
- **Registrations & redefinition compatibilities**: `exists_nonempty_NStr`, `normFun_realValued`, `normFun_isPartFunc`, `normFun_partFunc_iff`, `normFun_isRealSequence`, `normFun_realSequence_iff`, `exists_nonempty_NZeroStr`, `exists_reflexive_discerning_NZeroStr`, `norm_zero_eq_zero`
- **Verification**: Full `lake build` green (0 warnings on `MizarCCL/NORMSP_0.lean`), `grep` clean, `#print axioms` clean `[propext, Classical.choice, Quot.sound]`.
### NORMSP_1 (index 183) — Real Normed Space
- **Source**: `vendor/mml/normsp_1.miz` (1,073 lines; 1 structure, 8 definition blocks, 3 registrations, 28 theorems, 0 canceled)
- **Translation**: `MizarCCL/NORMSP_1.lean` (1,012 lines)
- **Structures (1)**: `NORMSTR` (extending `RLVECT_1.RLSStruct` and `NORMSP_0.NZeroStr`)
- **Definitions (9)**: `isRealNormSpaceLike`, `isRealNormSpace`, `isSequenceOf`, `seqAdd`, `seqSub`, `seqSubPt`, `seqSmul`, `isConvergent`, `lim` (plus registration `exists_RealNormSpace`)
- **Theorems**: **28/28** (`th1`–`th28`), covering norm properties and reverse/generalized triangle inequalities (`th1`–`th11`), constant sequences in 1-sorted structures (`th12`–`th18`), convergence of sequence operations and norms (`th19`–`th23`), and limit algebra (`th24`–`th28`).
- **Verification**: Full `lake build` green (0 warnings on `MizarCCL/NORMSP_1.lean`), `grep` clean, `#print axioms` clean `[propext, Classical.choice, Quot.sound]`.


## VFUNCT_1 (index 184)
- **File**: `MizarCCL/VFUNCT_1.lean` (1,363 lines)
- **Definitions (6)**: `fAdd` (`f1 + f2`, Def1), `fSub` (`f1 - f2`, Def2), `fMul` (`f1 (#) f2`, Def3), `fSmul` (`r (#) f`, Def4), `fNeg` (`-f`, Def5), `isBoundedOn` (`f is_bounded_on Y`, Def6).
- **Registrations (4)**: `fAdd_isTotal`, `fMul_isTotal`, `fSmul_isTotal`, `fNeg_isTotal` (plus partial-function typing lemmas `fAdd_isPartFunc`, `fSub_isPartFunc`, `fMul_isPartFunc`, `fSmul_isPartFunc`, `fNeg_isPartFunc`).
- **Theorems (57/57)**: `th1`–`th57` (zero-preimages `th1`–`th3`; pointwise algebraic laws and norm identities `th4`–`th26`; domain restrictions `th27`–`th31`; totality and pointwise evaluation `th32`–`th40`; boundedness on subsets `th41`–`th49`; constant restrictions and boundedness `th50`–`th57`).
- **Verification**: Full `lake build` green (0 linter warnings), `grep sorry/admit/axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).


## VECTSP_6 (index 185)
- **File**: `MizarCCL/VECTSP_6.lean` (1,532 lines)
- **Definitions (11)**: `isLinearCombination` (Def1), `Carrier` (Def2), `ZeroLC` (Def3), `isLinearCombinationOf` (Def4), `lcApply` (`f (#) F`, Def5), `SumLC` (`Sum(L)`, Def6), `lc_ext` (Def7 redef), `lcAdd` (`L1 + L2`, Def8), `lcSmul` (`a * L`, Def9), `lcNeg` (`-L`, Def10), `lcSub` (`L1 - L2`, Def11).
- **Theorems (49/49)**: `th1`–`th49` (carrier, zero linear combination, and `Linear_Combination of A` `th1`–`th7`; `f (#) F` on empty/singleton/pair/triple/concatenation `th8`–`th13`; linear closure characterization `th14`, `Sum(L)` on empty/singleton/pair `th15`–`th21`; algebra of `L1 + L2`, `a * L`, `-L`, `L1 - L2` `th22`–`th43`; linearity of `Sum` `th44`–`th47`; field sign lemmas `th48`–`th49`).
- **Verification**: Full `lake build` green (0 linter warnings), `grep sorry/admit/axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).


## VECTSP_7 (index 186)
- **File**: `MizarCCL/VECTSP_7.lean` (835 lines)
- **Definitions (3)**: `isLinearlyIndependent` (Def1), `Lin` (Def2), `isBasis` (Def3, with existence `exists_basis`).
- **Registrations (2)**: `empty_isLinearlyIndependent`, `exists_finite_linearlyIndependent`.
- **Theorems (20/20)**: `th1`–`th20` (linear independence of subsets, non-membership of `0.V`, singletons and pairs `th1`–`th6`; linear span `Lin(A)`, membership, `Lin(∅) = (0).V`, subspace spans, monotonicity, `Lin(A ∪ B) = Lin(A) + Lin(B)`, `Lin(A ∩ B) ⊆ Lin(A) ∩ Lin(B)` `th7`–`th16`; Zorn's lemma basis extension `th17`, `th19` and basis extraction `th18`, `th20`).
- **Verification**: Full `lake build` green (0 linter warnings), `grep sorry/admit/axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).


## GROUP_3 (index 187)
- **File**: `MizarCCL/GROUP_3.lean` (2,055 lines)
- **Definitions (15)**: `Subgroups` (Def1), `conj` (`a |^ b`, Def2), `setConjElem` (`A |^ g`, Def3), `setConjSet` (`A |^ B`, Def4), `subConj` (`H |^ a`, Def5), `areConjElem` (Def6), `conClassElem` (Def7), `areConjSet` (Def8), `conClassSet` (Def9), `areConjSub` (Def11), `conClassSub` (Def12), `isNormal` (Def13), `NormalizerSet` (Def14), `NormalizerSub` (Def15), plus `encodeSubgroup` (Def1 carrier encoding).
- **Registrations (3)**: `Subgroups_nonempty`, `exists_normalSubgroup`, `conClassSub_nonempty`.
- **Theorems (139/139)**: `th1`–`th139` (subgroup set `Subgroups G` `th1`–`th12`; element conjugation `a |^ b` including natural/integer power compatibility `th13`–`th32`; subset conjugation `A |^ g` and `A |^ B` `th33`–`th57`; subgroup conjugation `H |^ a` and index invariance `th58`–`th73`; conjugacy classes of elements, subsets, and subgroups `th74`–`th113`; normal subgroups, coset characterizations, index-2 normality `th128`, and normalizers with orbit-stabilizer cardinality `card (con_class A) = Index (Normalizer A)` and `card (con_class H) = Index (Normalizer H)` `th114`–`th139`).
- **Verification**: Full `lake build` green (0 linter warnings), `grep sorry/admit/axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).


## GROUP_4 (index 188)
- **File**: `MizarCCL/GROUP_4.lean` (1971 lines)
- **Schemes (2)**: `sch_MeetSbgEx`, `sch_SubgrSep`.
- **Definitions (12)**: `intCoerce` (`@i`, Def1), `Product` (Def2), `powSeq` (`F |^ I`, Def3), `gr` (Def4), `isGenerating` (Def5), `isMaximal` (Def6), `Phi` (Frattini subgroup, Def7), `subProd` (`H1 * H2`, Def8), `subJoin` (`H1 "\/" H2`, Def9), `SubJoin` (Def10), `SubMeet` (Def11), `lattice` (Def12).
- **Registrations (1)**: `lattice_isBounded` (`lattice G` is a lower- and upper-bounded lattice).
- **Theorems (73/73)**: `th1`–`th73` (subgroup powers `th1`–`th4`; `Product F` concatenation, constant sequences, unit deletion, reverse-inverse `th14`, commutative permutations/pointwise products `th15`–`th17`, subgroup closure `th18`; `F |^ I` `th19`–`th27`; generated subgroup `gr A` word characterization `th28` and lattice properties `th29`–`th35`; generating elements, maximal subgroups, Frattini subgroup `Phi(G)` = non-generating elements via Zorn's Lemma `th36`–`th42`; subgroup products `H1 * H2` `th43`–`th48`; subgroup joins `H1 "\/" H2` `th49`–`th68`; `lattice G` with `Bottom = (1).G` and `Top = (Omega).G` `th69`–`th73`).
- **Verification**: Full `lake build` green (0 linter warnings), `grep sorry/admit/axiom` clean, `#print axioms` clean (`[propext, Classical.choice, Quot.sound]`).

### `GR_CY_1` (index 189) — Cyclic Groups

- **File**: `MizarCCL/GR_CY_1.lean` (1,028 lines; imported in `MizarCCL.lean`)
- **Coverage**: 6 definitions (`SumInt`, `INTGroup`, `addintN`, `INTGroupN`, `intToGroup`, `isCyclic`), 6 registrations (`INTGroup_isGroup`, `INTGroupN_isGroup`, `trivial_isCyclic`, `cyclic_isCommutative`, `INTGroup_isCyclic`, `INTGroupN_isCyclic`), and all 23 theorems (`th1`–`th23`).
- **Highlights**:
  - Integer-sequence summation `SumInt` via `FINSOP_1.foldOp NUMBERS.INT BINOP_2.addint`, proving `Product (((len I) |-> a) |^ I) = a |^ (SumInt I)` (`th4`) and characterizing `gr {a}` as `{a |^ j : j ∈ ℤ}` (`th5`).
  - Finite-group element order theory: every element has finite order (`th6`), `ord a = card (gr {a})` (`th7`), `ord a | card G` (`th8`), `a |^ (card G) = 1_G` (`th9`), `(a |^ n)" = a |^ (card G - (n mod card G))` (`th10`), prime-order groups have only trivial and full subgroups (`th12`).
  - Additive integer group `INTGroup` (`ℤ`, `th13`, `th15`, `th16`, `th23`) and modular cyclic groups `INTGroupN` (`ℤ/nℤ`, `th14`, `th22`).
  - Cyclic group characterizations (`th17`–`th19`), every subgroup of a cyclic group is cyclic (`th20`), every group of prime order is cyclic (`th21`), and every cyclic group is commutative (`cyclic_isCommutative`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `REALSET2` (index 190) — Properties of Fields

- **File**: `MizarCCL/REALSET2.lean` (904 lines; imported in `MizarCCL.lean`)
- **Coverage**: 6 definitions (`add_2`, `mult_2`, `dL_Z_2`, `isFieldLike`, `omf`, `revf`), helper `isPreField`, 8 registrations (`dL_Z_2` non-empty/non-degenerated, add-associative/distributive, natural-membered, empty element, `Field`; `Field → Field-like`; `isPreField → Field`; existence of `Field-like` doubleLoopStr), and all 26 theorems (`th1`–`th26`).
- **Highlights**:
  - Explicit construction of the 2-element field `dL_Z_2` (`ℤ/2ℤ`) via four-point function overrides `add_2` and `mult_2` on `CARD_1.num2`.
  - Bidirectional equivalence between Mizar's `Field` (`VECTSP_1.isField`) and `Field-like` (`isFieldLike`, via `REALSET1.isDnT` and `AbGroup` on `NonZero L`).
  - Multiplicative inverse operator `revf` on `NonZero F` (`Def6`), uniqueness (`th22`), involution (`th23`), closure (`th24`), and additive/multiplicative cancellation (`th25`, `th26`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `CONNSP_2` (index 191) — Locally Connected Spaces

- **File**: `MizarCCL/CONNSP_2.lean` (761 lines; imported in `MizarCCL.lean`)
- **Coverage**: 7 definitions (`isNeighborhoodOfPoint`, `isNeighborhoodOfSet`, `isLocallyConnectedIn`, `isLocallyConnected`, `isSubsetLocallyConnectedIn`, `isSubsetLocallyConnected`, `qComponentOf`, plus helper `clopenFamily`) and all 29 theorems (`th1`–`th29`).
- **Highlights**:
  - Point and set neighborhoods (`Def1`–`Def2`, `th1`–`th10`, `th27`–`th29`), including subspace neighborhood transfer in open subspaces (`th9`–`th10`) and the neighborhood characterization of closure (`th27`).
  - Local connectedness at a point and globally (`Def3`–`Def6`, `th13`–`th19`), culminating in the characterization that `X` is locally connected iff every component of every open subset is open (`th18`) and the connected open extension lemma (`th19`).
  - Normality characterization (`th20`) and separation of disjoint closed connected subsets by disjoint open connected subsets in locally connected normal spaces (`th21`).
  - Quasi-components `qComponentOf` as the intersection of all clopen sets containing `x` (`th22`, `Def7`, `th23`–`th26`), proving `qComponentOf X x` is closed (`th25`) and `ComponentOf X x ⊆ qComponentOf X x` (`th26`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `METRIC_3` (index 192) — Cartesian Products of Metric Spaces

- **File**: `MizarCCL/METRIC_3.lean` (1723 lines; imported in `MizarCCL.lean`)
- **Coverage**: 3 schemes (`sch_LambdaMCART`, `sch_LambdaMCART1`, `sch_LambdaMCART2`), 23 definitions (`dist_cart2`, `dist2`, `MetrSpaceCart2`, `dist_cart3`, `MetrSpaceCart3`, `dist3`, `dist_cart4`, `MetrSpaceCart4`, `dist4`, `dist_cart2S`, `dist2S`, `MetrSpaceCart2S`, `dist_cart3S`, `dist3S`, `MetrSpaceCart3S`, `taxi_dist2`, `RealSpaceCart2`, `Eukl_dist2`, `EuklSpace2`, `taxi_dist3`, `RealSpaceCart3`, `Eukl_dist3`, `EuklSpace3`), 9 `MetrSpace` registrations, and all 30 theorems (`th1`–`th30`).
- **Highlights**:
  - Multi-argument Cartesian lambda schemes (`sch_LambdaMCART`, `sch_LambdaMCART1`, `sch_LambdaMCART2`) for pairs, triples, and quadruples.
  - L1 (Manhattan/taxicab) product metrics on 2-, 3-, and 4-fold Cartesian products (`th1`–`th9`) and Euclidean (L2) product metrics on 2- and 3-fold Cartesian products (`th10`–`th18`), including full proofs of the 2D Minkowski inequality (`th12`), the 3D cross-term inequality (`th16`), and the 3D Cauchy–Schwarz inequality (`th17`).
  - Concrete taxicab and Euclidean metric spaces on `ℝ²` and `ℝ³` (`RealSpaceCart2`, `EuklSpace2`, `RealSpaceCart3`, `EuklSpace3`, `th19`–`th30`) instantiated cleanly as specializations of the general product constructions over `METRIC_1.RealSpace`.
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `OPPCAT_1` (index 193) — Opposite Categories and Contravariant Functors

- **File**: `MizarCCL/OPPCAT_1.lean` (1124 lines; imported in `MizarCCL.lean`)
- **Coverage**: 13 definitions (`oppCat`, `objOpp`, `oppObj`, `morOpp`, `oppMor`, `homMorOpp`, `oppHomMor`, `slashStar`, `isContravariantFunctor`, `starLeft`, `starRight`, `idStar`, `starId`), 1 registration (`oppCat_isCategory`), and all 70 active theorems (`th2`–`th13`, `th15`–`th72`, skipping Mizar-canceled `th1` and `th14`).
- **Highlights**:
  - Opposite category `oppCat C` built via `FUNCT_4.swapDom C.Comp` with full `isCategory` registration, duality of `Hom`-sets, composition, identities, `monic`/`epi`, `invertible`, and `initial`/`terminal` objects (`th2`–`th26`).
  - Contravariant functors `isContravariantFunctor` (`Def9`), conversion operators `/*S`, `*'S`, `S*'` (`Def8`, `Def10`–`Def11`), compositions of covariant/contravariant functors (`th35`, `th59`–`th60`), and canonical contravariant identity functors `id* C` and `*id C` (`Def12`, `th65`–`th72`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `FILTER_1` (index 194) — Quotient Lattices and Filters

- **File**: `MizarCCL/FILTER_1.lean` (2308 lines; imported in `MizarCCL.lean`)
- **Coverage**: 6 schemes (`sch_SchAux1`–`sch_SchAux3`, `sch_AuxCart1`–`sch_AuxCart3`), 9 definitions (`isUnOpRespecting`, `isBinOpRespecting`, `quotientUnOp`, `quotientBinOp`, `quotientLattice`, `quotientElem`, `prodLattice`, `LattRel`, `areIsomorphic`), 3 registrations (`quotientLattice_isImplicative`, `prodLattice_nonempty`, `prodLattice_isLattice`), and all 61 theorems (`th1`–`th61`).
- **Highlights**:
  - Equivalence-respecting unary/binary operations and quotient operations `u // R`, `b // R` preserving commutativity, associativity, unities, distributivity, and absorption (`th3`–`th12`).
  - Quotient implicative and Boolean lattices `I // FI` (`Def5`–`Def6`, `th13`–`th20`, `quotientLattice_isImplicative`).
  - Product of binary operations `|:f1, f2:|`, Cartesian product lattices `[:L1, L2:]`, order relation `LattRel L`, lattice isomorphism `areIsomorphic`, preservation/reflection of modularity, distributivity, bounds, complements, Boolean and implicative structure, duality, and symmetry `[:L1, L2:] ≅ [:L2, L1:]` (`th21`–`th49`).
  - Boolean/implicative equivalence laws (`th50`–`th60`) and the direct decomposition theorem `B ≅ [:B // <.a.), latt <.a.):]` (`th61`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `NAT_LAT` (index 195) — The Lattice of Natural Numbers and Its Sublattice

- **File**: `MizarCCL/NAT_LAT.lean` (549 lines; imported in `MizarCCL.lean`)
- **Coverage**: 13 definitions (`hcflat`, `lcmlat`, `Nat_Lattice`, `zero_NN`, `one_NN`, `NATPLUS`, `isNatPlus`, `toNatPlus`, `hcflatplus`, `lcmlatplus`, `NatPlus_Lattice`, `toNatPlusLat`, `isSubLattice`), 5 registrations (`Nat_Lattice_isLattice`, `Nat_Lattice_isLowerBounded`, `NATPLUS_nonempty`, `NatPlus_Lattice_isLattice`, `SubLattice_exists`), and all 16 theorems (`th1`–`th16`).
- **Highlights**:
  - Divisibility lattice `Nat_Lattice = LattStr(# NAT, lcmlat, hcflat #)` with `Bottom = 0_NN = 1`, full lattice and lower-bounded registrations, and all commutativity/associativity/absorption identities (`th1`–`th12`).
  - Positive natural numbers `NATPLUS`, sublattice `NatPlus_Lattice = LattStr(# NATPLUS, lcmlatplus, hcflatplus #)`, general `isSubLattice` mode (`Def12`), reflexivity (`th15`), and `NatPlus_Lattice is SubLattice of Nat_Lattice` (`th16`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `GROUP_5` (index 196) — Commutator and Center of a Group

- **File**: `MizarCCL/GROUP_5.lean` (1725 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 10 definitions (`conjSeq` / `F |^ a`, `comm` / `[.a, b.]`, `comm3` / `[.a, b, c.]`, `commutatorsSet`, `commutatorsSub`, `commutators`, `commSubSet`, `commSub`, `derivedSubgroup` / `G'`, `center`) and all 82 theorems (`th1`–`th82`, 0 canceled).
- **Highlights**:
  - Entrywise sequence conjugation `F |^ a` (`Def1`, `th9`–`th15`), including `Product (F |^ a) = (Product F) |^ a` (`th14`) and `(F |^ a) |^ I = (F |^ I) |^ a` (`th15`).
  - Binary and triple commutator algebra (`Def2`–`Def3`, `th16`–`th46`), culminating in a clean telescoping proof of the Hall–Witt identity (`th46`).
  - Commutator sets and commutator subgroups `[.A, B.]`, `[.H1, H2.]`, and the derived subgroup `G'` (`Def4`–`Def9`, `th47`–`th76`), including normality (`th68`), symmetry (`th69`), bilinearity over joins of normal subgroups (`th70`–`th71`), and the index-2 inclusion `G' ⊆ H` (`th76`).
  - Center `center G` (`Def10`, `th77`–`th82`): normality (`th78`), normality of every subgroup of `center G` (`th79`), commutativity (`th80`), conjugacy-class singleton characterization (`th81`), and `G commutative ↔ center G = G` (`th82`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `CAT_3` (index 197) — Products and Coproducts in Categories

- **File**: `MizarCCL/CAT_3.lean` (1838 lines; imported in `MizarCCL.lean`)
- **Coverage**: 2 schemes (`sch_LambdaIdx`, `sch_FuncIdxcorrectness`), all 18 definitions (`doms`, `cods`, `famOpp`, `oppFam`, `famCompR`, `famCompL`, `famComp`, `isRetraction`, `isCoretraction`, `functorMor`, `termMor`, `initMor`, `isProjectionsFamily`, `isProductWrt`, `isProduct2`, `isInjectionsFamily`, `isCoproductWrt`, `isCoproduct2`), and all 86 theorems (`th1`–`th86`, 0 canceled).
- **Highlights**:
  - Indexed families of morphisms in a category: `doms`/`cods`, opposite families `F opp` / `opp F`, and left/right/pointwise family composition `F * f`, `f * F`, `F "*" G` (`th1`–`th20`).
  - Retractions and coretractions (`th21`–`th34`): closure under composition, monic/epi/invertible criteria, functor preservation, and duality with `C opp`.
  - Unique morphisms to terminal objects (`term C a b`) and from initial objects (`init C a b`) (`th35`–`th40`).
  - Families of projections, indexed products `c is_a_product_wrt F`, and binary products `c is_a_product_wrt p1, p2` (`th41`–`th61`): uniqueness up to isomorphism, retraction criteria, empty/singleton/terminal products, and product-with-terminal absorption.
  - Families of injections, indexed coproducts, and binary coproducts (`th62`–`th86`), proved cleanly via full product/coproduct duality with `OPPCAT_1.oppCat` (`th71`, `th78`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `NATTRA_1` (index 198) — Natural Transformations. Discrete Categories

- **File**: `MizarCCL/NATTRA_1.lean` (1666 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 18 active definitions (`Def2`–`Def19`; `Def1` canceled: `isTransformableTo`, `isTransformation`, `idTrans`, `transApp`, `compTrans`, `isNaturallyTransformableTo`, `isNaturalTransformation`, `isInvertibleTrans`, `areNaturallyEquivalent`, `invTrans`, `isNaturalEquivalence`, `isNatTransDomain`, `NatTrans`, `Functors`, `isDiscrete`, `idMorphs`, `IdCat`, plus `isNaturality`), 2 registrations (`discrete_category_exists`, `discrete_subcategory_exists`), and all 47 active theorems (`th1`, `th2`, `th4`–`th48`; `th3` canceled).
- **Highlights**:
  - Product-function and binary-operation restriction identities (`th1`–`th2`), `1Cat(o, m)` and general subcategory restriction/construction criteria (`th4`–`th10`), and functor morphism/identity identities (`th11`–`th17`).
  - Transformations, natural transformations, vertical composition `compTrans`, and natural equivalences with pointwise inverses `invTrans` (`th18`–`th31`).
  - Full functor category `Functors(A, B)` with `NatTrans(A, B)`, `Functors_isCategory`, `Functors_idM`, and composition/domain laws (`th32`–`th36`).
  - Discrete categories (cardinality-1 endomorphism characterization `th38`, closure under subcategories, products, and functor categories `th39`–`th44`) and the discrete identity subcategory `IdCat(C)` (`th45`–`th48`, including `IdCat([:A, B:]) = [:IdCat(A), IdCat(B):]`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `MATRIX_1` (index 199) — Matrices: Abelian Group of Matrices

- **File**: `MizarCCL/MATRIX_1.lean` (1332 lines; imported in `MizarCCL.lean`)
- **Coverage**: 2 schemes (`sch_MatrixLambda`, `sch_MatrixEx`), all 16 definitions (`isTabular`, `isMatrix`, `isMatrixOf`, `width`, `Indices`, `entry`, `transpose`, `Line`, `Col`, `matricesOver`, `zeroMat`, `oneMat`, `negMat`, `addMat`, `isDiagonal`, `G_Matrix_over`, `Values`), 6 registrations (`tabular_exists`, `matrix_exists`, `nonempty_matrix_exists`, `matricesOver_nonempty`, `diagonal_matrix_exists`, `Values_isFinite`), and all 47 theorems (`th1`–`th47`, 0 canceled).
- **Highlights**:
  - Tabular finite sequences and `Matrix of m, n, D` constructors for empty, constant, 1×1, 1×2, 2×1, and 2×2 matrices (`th1`–`th19`).
  - Matrix `width`, `Indices`, entry accessor `entry`, matrix extensionality (`th20`–`th28`), and lambda/existence construction schemes (`sch_MatrixLambda`, `sch_MatrixEx`).
  - Matrix transpose `transpose`, row/column extractors `Line`/`Col`, square-matrix algebra (`matricesOver`, `zeroMat`, `oneMat`, `negMat`, `addMat`, `isDiagonal`), and the Abelian group `G_Matrix_over` (`th29`–`th35`, `G_Matrix_over_isAbGroup`).
  - Index-bound characterizations (`th36`–`th39`) and `Values M = Union (rngs M)` with finiteness registration `Values_isFinite` and cardinality bound `card (Values M) ⊆ len M * width M` (`th40`–`th47`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `PCOMPS_1` (index 200) — Paracompact and Metrizable Spaces

- **File**: `MizarCCL/PCOMPS_1.lean` (842 lines; imported in `MizarCCL.lean`)
- **Coverage**: 1 scheme (`sch_Lambda1top`), all 8 definitions (`isLocallyFinite`, `clf`, `isParacompact`, `Family_open_set`, `TopSpaceMetr`, `isMetricOf`, `SpaceMetr`, `isMetrizable`, plus `oneTopSp` and `meetingSubfamily`), 5 registrations (`paracompact_nonempty_TopSpace_exists`, `th33`, `TopSpaceMetr_nonempty`, `T2_nonempty_TopSpace_exists`, `metrizable_nonempty_TopSpace_exists`), and all 36 theorems (`th1`–`th36`, 0 canceled).
- **Highlights**:
  - Locally finite subset families and closure families `clf FX` (`th8`–`th21`): finite families are locally finite (`th10`), finite-union closure `Cl (union FX) = union (clf FX)` (`th16`), preservation of local finiteness under `clf` (`th18`), locally finite union closure `Cl (union FX) = union (clf FX)` (`th20`), and closedness of unions of locally finite closed families (`th21`).
  - Paracompact topological spaces (`th22`–`th25`): compact implies paracompact (`th22`), point-to-closed-set separation (`th23`), Hausdorff paracompact implies regular (`th24`) and normal (`th25`).
  - Metric topology `Family_open_set(PM)` and `TopSpaceMetr PM` (`th26`–`th36`): open balls, finite intersections, arbitrary unions, Hausdorffness of `TopSpaceMetr PM` for non-empty `MetrSpace` (`th34`), metric predicate `isMetricOf` characterization (`th35`), `SpaceMetr`, and metrizability.
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `MIDSP_2` (index 201) — Atlas of Midpoint Algebra

- **File**: `MizarCCL/MIDSP_2.lean` (817 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 15 definitions (`Double`, `isAssociating`, `isAtlasOf`, `atlasPoint`, `isMidpointOperator`, `Half`, `vector`, `vectFn`, `midOp`, `MidSpOf`, `AtlasStr`, `isAtlasLike`, `atlasVal`, `atlasPt`, `atlasZero`), 8 registrations (`vectgroup_isAbGroup`, `midpointOperator_isFanoian`, `midpointOperator_AbGroup_exists`, `vectgroup_isMidpointOperator`, `vectFn_isAssociating`, `MidSpOf_isMidSp`, `atlas_exists`), and all 33 active theorems (`th1`–`th23`, `th25`–`th34`; `th24` canceled in MML).
- **Highlights**:
  - Group atlases `isAtlasOf w S G`, associating atlases, and midpoint-operator (uniquely 2-divisible) Abelian groups with `Double` and `Half` (`th1`–`th18`).
  - Proof that any associating atlas over a Fanoian Abelian group induces a midpoint space (`th19`–`th20`), and conversely `vectgroup(M)` is a `midpoint_operator` Abelian group with associating atlas `vectFn M` (`th21`–`th23`).
  - Construction of the induced midpoint operation `midOp` (`@(w)`) and `MidSpOf` (`MidSp.w`), the full representation theorem `M is MidSp ↔ ∃ G w, w is_atlas_of M, G ∧ w is associating` (`th25`–`th27`), and the `AtlasStr`/`ATLAS` API (`th28`–`th34`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `ALI2` (index 202) — Fix Point Theorem for Compact Spaces

- **File**: `MizarCCL/ALI2.lean` (676 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 1 definition (`isContraction`), 1 mode (`isContractionOf`), 1 registration (`contraction_exists`), and 1 theorem (`th1`, 0 canceled).
- **Highlights**:
  - Contraction mappings `isContraction M f` on non-empty metric spaces (`Def1`) with existence registration via constant maps and Lipschitz constant `1/2` (`contraction_exists`).
  - Banach Fixed Point Theorem for compact metric spaces (`th1`): every contraction `f` on a non-empty `MetrSpace M` with compact `TopSpaceMetr M` has a unique fixed point `c ∈ M`, proved via the centered family of closed sets `B_k = {x ∈ M | dist(x, f(x)) ≤ dist(x₀, f(x₀)) · L^k}`, `COMPTS_1.th4`, Bernoulli's inequality, and `SEQ_4.th3`.
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `BHSP_1` (index 203) — Real Unitary Space. Preliminary Concepts

- **File**: `MizarCCL/BHSP_1.lean` (1223 lines; imported in `MizarCCL.lean`)
- **Coverage**: 1 structure (`UNITSTR`), all 7 definitions (`inner`, `isRealUnitarySpaceLike`, `isRealUnitarySpace`, `areOrthogonal`, `norm`, `dist`, `seqAddPt`, plus `trivialUNITSTR`), 2 registrations (`UNITSTR_nonempty_exists`, `RealUnitarySpace_exists`), and all 63 theorems (`th1`–`th63`, 0 canceled).
- **Highlights**:
  - Inner product space structure `UNITSTR` extending `RLVECT_1.RLSStruct`, bilinearity/symmetry/negation/subtraction identities (`th1`–`th18`), and the Cauchy–Schwarz inequality `abs (x .|. y) ≤ sqrt (x .|. x) * sqrt (y .|. y)` (`th19`).
  - Orthogonality `areOrthogonal` and the Pythagorean theorems (`th20`–`th25`).
  - Induced norm `norm X x = sqrt (x .|. x)` with positive-definiteness, absolute homogeneity, triangle inequality, and reverse triangle inequality (`th26`–`th33`).
  - Induced metric `dist X x y = ||.x - y.||` with symmetry, triangle inequality, translation invariance, and subadditivity (`th34`–`th43`).
  - Vector-valued sequence algebra (`seqAddPt`, `fNeg`, `seqAdd`, `seqSub`, `seqSmul`, constancy preservation, and real-linear-space identities `th44`–`th63`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `BHSP_2` (index 204) — Introduction to Banach and Hilbert Spaces - Part II

- **File**: `MizarCCL/BHSP_2.lean` (987 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 7 definitions (`isConvergent`, `lim`, `normSeq`, `distSeq`, `Ball`, `cl_Ball`, `Sphere`), 1 lemma (`lm1`), and all 56 theorems (`th1`–`th56`, 0 canceled).
- **Highlights**:
  - Convergence and limit uniqueness/algebra in a `RealUnitarySpace` (`lim_unique`, `th1`–`th19`): constant sequences, eventual equality, sums, differences, scalar multiples, negations, point shifts, and norm characterization.
  - Real-valued norm sequences `||.seq.||` and distance sequences `dist(seq, x)` (`th20`–`th39`, `lm1`): continuity of the norm and distance under all linear operations, proved via `SEQ_2.def6`/`def7` and `BHSP_1.th33`.
  - Open balls `Ball(x, r)`, closed balls `cl_Ball(x, r)`, and spheres `Sphere(x, r)` (`th40`–`th56`): translation invariance, radius monotonicity, diameter bound `2 * r`, inclusions, and `Ball(x, r) ∪ Sphere(x, r) = cl_Ball(x, r)` (`th56`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `ENS_1` (index 205) — Category Ens

- **File**: `MizarCCL/ENS_1.lean` (1677 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 26 active definitions (`FuncsV`, `MapsV`, `mapDom`, `mapCod`, `idMap`, `compMap`, `MapsAB`, `mapIsSurjective`, `fDom`, `fCod`, `fComp`, `Ens`, `objOf`, `elemOf`, `morOf`, `mapOf`, `HomSet`, `homLeft`, `homRight`, `homCov`, `homContra`, `homBi`, `homBifunctor`, `homCovF`, `homContraF`, `homBifunctorF`; `def12` canceled), 5 registrations, and all 65 active theorems (`th1`–`th20`, `th22`–`th66`; `th21` canceled).
- **Highlights**:
  - Mapping algebra `Funcs(V)`, `Maps(V)`, `Maps(A, B)`, `id$ A`, and composition `m2 * m1` (`th1`–`th20`).
  - Category `Ens(V)` for any non-empty set `V` (`Ens_isCategory`, `th22`–`th40`): initial objects (empty set), terminal objects (singletons), monomorphisms iff injective (`th36`), epimorphisms iff surjective (`th37`–`th39`), and full subcategory `Ens(W)` of `Ens(V)` for `W ⊆ V` (`th40`).
  - Covariant, contravariant, and bifunctorial hom-functors `hom?-(V, a)`, `hom-?(V, a)`, and `hom??(V, C)` into `Ens(V)` (`th41`–`th66`), including currying relations `th57`, `th65`, `th66`.
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### `BORSUK_1` (index 206) — Retracts and Decompositions

- **File**: `MizarCCL/BORSUK_1.lean` (1875 lines; imported in `MizarCCL.lean`)
- **Coverage**: All 18 definitions (`def1_compat`, `prodTop`, `BaseAppr`, `Pr1`, `Pr2`, `TrivDecomp`, `space`, `Proj`, `TrivExt`, `isUSCDecomposition`, `isClosedSubSpace`, `isDecompositionLike`, `isDecomposition`, `I01`, `zero01`, `one01`, `isRetraction`, `isRetractOf`, `isSDROf`), 11 registrations, and all 43 theorems (`th1`–`th43`, 0 canceled).
- **Highlights**:
  - Neighborhood characterization of continuity (`def1_compat`), continuity of compositions, and compactness of singletons (`th1`–`th4`).
  - Product topological space `[:X, Y:]`, `Base-Appr A`, open projection image functions `Pr1(X, Y)` / `Pr2(X, Y)`, and the Tube Lemma (`th5`–`th25`).
  - Trivial decomposition `TrivDecomp X`, quotient space `space D`, canonical projection `Proj D`, trivial extension `TrivExt D`, upper semicontinuous decompositions, compacta decompositions `DECOMPOSITION`, and `space D` as a closed subspace of `space (TrivExt D)` (`th26`–`th39`).
  - Unit interval `I[01]`, endpoints `0[01]` / `1[01]`, retractions, retracts, strong deformation retracts, and Borsuk's quotient retract & SDR theorems (`th40`–`th43`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

### TBSP_1 — Totally Bounded Metric Spaces (Index 207)
- **File**: `MizarCCL/TBSP_1.lean` (1356 lines)
- **Coverage**: 8 definitions (`isTotallyBounded`, `isConvergent`, `lim`, `isCauchy`, `isComplete`, `isBoundedSpace`, `isBoundedSubset`, `diameter`), 9 registrations (convergent sequences are Cauchy, `DiscreteSpace` is bounded, empty/ball/finite subsets are bounded, finite non-empty subset existence, `isBoundedSpace ↔ isBoundedSubset`), and all 26 theorems (`th1`–`th26`).
- **Highlights**:
  - Real powers for `0 < L < 1`: monotonicity, positivity/boundedness, and Bernoulli-inequality convergence to 0 (`th1`–`th3`).
  - Sequences in metric spaces, convergence, uniqueness of limits, Cauchy sequences, and completeness (`th4`–`th6`).
  - Banach Fixed Point Theorem for complete metric spaces (`th7`), compactness of `TopSpaceMetr` implies completeness (`th8`) and total boundedness (`th9`).
  - Bounded metric spaces and subsets, balls, finite unions, totally bounded implies bounded (`th10`–`th19`), diameter of bounded subsets, and boundedness of Cauchy sequence ranges (`th20`–`th26`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.


### GRCAT_1 — Categories of Groups (Index 208)
- **File**: `MizarCCL/GRCAT_1.lean` (1160 lines)
- **Coverage**: 1 structure (`GroupMorphismStr`), 30 definitions (`MorphsSub`, `domSub`, `codSub`, `compSub`, `cat`, `ZeroMap`, `dom`, `cod`, `fn`, `ZERO`, `isGroupMorphism`, `isMorphismOf`, `ID`, `mcomp`, `encodeAddLoopStr`, `encodeMorphism`, `isGroupDomainLike`, `isGroupDomain`, `isGroupMorphismDomainLike`, `isGroupMorphismDomain`, `isGroupMorphismDomainOf`, `isMapsSet`, `Maps`, `MorphsGH`, `GO`, `GroupObjects`, `MorphsV`, `domV`, `codV`, `compV`, `GroupCat`, `AbGroupObjects`, `AbGroupCat`, `MidOpGroupObjects`, `MidOpGroupCat`), 13 registrations, and all 31 active theorems (`th1`–`th3`, `th6`–`th7`, `th9`–`th14`, `th16`–`th22`, `th24`–`th25`, `th27`–`th34`, `th36`–`th37`, `th_waybel29_1`).
- **Highlights**:
  - Universe tuple closure, `Trivial-addLoopStr` operations and midpoint-operator registration (`th1`–`th3`, `th6`).
  - Full subcategories `cat(O)`, `ZeroMap`, additive composition, `GroupMorphismStr`, `ZERO`, `ID`, morphism composition and associativity (`th7`, `th9`–`th22`).
  - Set-encoded `AddGroup`s and group morphisms, `GroupObjects(UN)`, `Morphs(V)`, `dom(V)`, `cod(V)`, `comp(V)`, and the category `GroupCat(UN)` (`th24`–`th36`, full `CAT_1.isCategory` proof).
  - Full subcategories `AbGroupCat(UN)` (`th37`) and `MidOpGroupCat(UN)`, plus the bijection-inverse theorem (`th_waybel29_1`).
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.



### GROUP_6 — Homomorphisms and Isomorphisms of Groups. Quotient Group (Index 209)
- **File**: `MizarCCL/GROUP_6.lean` (1922 lines)
- **Coverage**: 11 definitions (`normalSubIn`, `Cosets`, `CosOp`, `quotientGroup`, `isMultiplicative`, `isHomomorphism`, `trivialHom`, `natHom`, `kerCarrier`, `Ker`, `Image`, `areIsomorphic`), 5 registrations (`reg_trivial_normal`, `reg_omega_normal`, `th10`, `quotientGroup_isGroup`, `Ker_isNormal`), and all 81 theorems (`th1`–`th81`, plus `lm3`, 0 canceled).
- **Highlights**:
  - Normal subgroup properties inside subgroups, commutator/derived subgroup criteria, and trivial group cardinality characterization (`th1`–`th12`).
  - Quotient group `G ./. N` via coset multiplication `CosOp N`, group registration, unit/inverse/cardinality, subgroup & normal quotient closure, and abelianization `G ./. N commutative ↔ G' ≤ N` (`th13`–`th30`).
  - Group homomorphisms preserving identity, inverses, conjugation, commutators, natural/integer powers, identity and composition, trivial & natural homomorphisms, kernel `Ker g` and image `Image g`, injectivity/surjectivity/bijectivity (`th31`–`th65`).
  - Group isomorphisms (symmetry, transitivity, cardinality, finiteness, triviality, commutativity) and the First (`th78`–`th79`), Third (`th80`), and Second (`th81`) Isomorphism Theorems.
- **Verification**: Full `lake build` green (0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.



### MATRIX_2 — Some Properties of Some Special Matrices (Index 210)
- **File**: `MizarCCL/MATRIX_2.lean` (1013 lines)
- **Coverage**: 14 definitions (`constMat`, `mat2x2`, `isUpperTriangular`, `isLowerTriangular`, `DelCol`, `DelLine`, `Deleting`, `isPermutational`, `permLen`, `Permutations`, `permMult`, `Group_of_Perm`, `isBeingTransposition`, `isEven`, `signedElem`, `FinOmega`), 6 registrations (`constMat_isMatrixOf`, `mat2x2_isMatrixOf`, `diagonal_isUpperTriangular`, `diagonal_isLowerTriangular`, `DelLine_isMatrix`, `Deleting_isMatrix`, `Permutations_nonempty`, `Permutations_isPermutational`, `Group_of_Perm_isGroup`, `FinOmega_mem_Fin`), and all 26 theorems (`th1`–`th26`, 0 canceled).
- **Highlights**:
  - Constant `n × m` matrices `(n, m) --> a`, 2×2 matrices `(a, b)][(c, d)`, and 1×1 matrices `<*<*a*>*>` (`th1`–`th6`).
  - General matrix row/column/transpose identities: `M.k = Line(M, k)`, transpose injectivity, dimensions, involution `(M@)@ = M`, `Line(M, i) = Col(M@, i)`, and `Line(M@, j) = Col(M, j)` (`th7`–`th16`).
  - Upper/lower triangular matrices, `DelCol`, `DelLine`, and `Deleting`.
  - Permutational sets, `permLen`, `Permutations n`, the symmetric group `Group_of_Perm n` with `idseq n = 1_(Group_of_Perm n)` (`th17`–`th24`), transpositions, even permutations (`th25`), signed elements `-(x, p)`, `FinOmega`, and finiteness of `Permutations n` (`th26`).



### MONOID_0 — Monoids (Index 211)
- **File**: `MizarCCL/MONOID_0.lean` (1251 lines)
- **Coverage**: 34 definitions (`isConstitutedFunctions`, `isConstitutedFinSeqs`, binary-operation and `MultMagma` attributes `isLeftInvertibleOp`/`isRightInvertibleOp`/`isInvertibleOp`/`isLeftCancelableOp`/`isRightCancelableOp`/`isCancelableOp`/`isUniquelyDecomposableOp` and their magma lifts, `isMonoid`, `isMonoidalExtension`, `isSubStr`, `isMonoidalSubStr`, `REAL_add`, `NAT_add`, `NAT_add_0`, `REAL_mul`, `NAT_mul`, `NAT_mul_1`, `concatOp`, `freeMagma`, `freeMonoid`, `compOp`, `GPFuncs`, `MPFuncs`, `GFuncs`, `MFuncs`, `permsCarrier`, `GPerms`), registrations, and all 44 active theorems (`th1`–`th4`, `th6`–`th7`, `th10`, `th13`–`th21`, `th23`–`th26`, `th28`, `th30`–`th37`, `th39`–`th40`, `th43`, `th50`, `th52`, `th54`, `th60`, `th63`, `th69`–`th71`, `th74`–`th75`, `th77`–`th78`).
- **Highlights**:
  - Singleton binary operation universality (`th3`) and the characterization of invertible associative magmas as unital magmas with an inverse operation (`th15`).
  - Well-unital `MultLoopStr` / monoid theory, uniqueness of well-unital `MonoidalExtension` (`th20`), `SubStr` and `MonoidalSubStr` inheritance of unitality, commutativity, associativity, idempotence, cancelability, and unique decomposability (`th21`, `th23`–`th37`).
  - Concrete monoids `<REAL,+>`, `<NAT,+>`, `<REAL,*>`, `<NAT,*>`, the free monoid `D*+^`, partial/total function monoids `GPFuncs X` / `GFuncs X`, and the permutation group `GPerms X` (`th39`–`th78`).



### RUSUB_1 — Subspaces and Cosets of Subspaces in Real Unitary Space (Index 212)
- **File**: `MizarCCL/RUSUB_1.lean` (490 lines)
- **Coverage**: 5 definitions (`isSubspace`, `ZeroSubspace`, `OmegaSubspace`, `coset`, `isCoset`), `mkSubspace` constructor + `isSubspace_isRealUnitarySpace` registration, and all 43 active theorems (`th2`–`th3`, `th6`–`th7`, `th9`–`th11`, `th14`–`th22`, `th24`–`th25`, `th29`–`th31`, `th36`–`th37`, `th39`–`th41`, `th43`–`th46`, `th48`–`th50`, `th52`–`th53`, `th55`, `th57`, `th59`–`th63`, `th72`).
- **Highlights**:
  - Subspace definition lifting `RLSUB_1.isSubspace` with inner-product restriction `W.scalar = restrictBinOp V.scalar W.carrier`, proving every subspace of a real unitary space is a real unitary space and inherits inner product, addition, scalar multiplication, negation, subtraction, and zero (`th2`–`th18`).
  - Subspace lattice preorder (reflexivity, antisymmetry, transitivity, extensionality, carrier characterization `th19`–`th25`), zero and full subspaces `(0).V` and `(Omega).V` (`th29`–`th31`), and coset algebra `v + W` including coset equality, disjointness, closure, and translation invariance (`th36`–`th72`).


### RUSUB_2 — Operations on Subspaces in Real Unitary Space (Index 213)
- **File**: `MizarCCL/RUSUB_2.lean` (734 lines)
- **Coverage**: 8 definitions (`subAdd`, `subMeet`, `Subspaces`, `isTheDirectSumOf`, `isLinearCompl`, `decomp`, `SubJoin`, `SubMeet`) plus `liftSubspace` and `SubspaceLattice`, and all 63 theorems (`th1`–`th63`).
- **Highlights**:
  - Sum `W1 + W2` and intersection `W1 /\ W2` of unitary subspaces with commutativity, associativity, absorption, modularity (`th29`), union characterization (`th32`), and meet monotonicity (`th60`).
  - Direct sums `V is_the_direct_sum_of W1, W2`, existence of linear complements (`exists_linear_compl`), coset intersection characterization (`th42`–`th43`), unique direct-sum decomposition `v |-- (W1, W2)` (`th45`–`th53`).
  - Subspace lattice `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)` proved to be a lattice, lower-bounded, upper-bounded, bounded (`01_Lattice`), modular, and complemented (`th54`–`th59`), plus carrier/coset corollaries (`th61`–`th63`).


### RLVECT_4 — Linear Independence and Spans of Small Sets in Real Linear Spaces (Index 214)
- **File**: `MizarCCL/RLVECT_4.lean` (1491 lines)
- **Coverage**: 1 scheme (`sch_LambdaSep3`) and all 39 theorems (`th1`–`th39`).
- **Highlights**:
  - Cancellation identities, scalar negation, coset monotonicity and equality (`th1`–`th5`), and existence of linear combinations of 1-, 2-, and 3-element sets with prescribed coefficients via `sch_LambdaSep3` (`th37`–`th39`).
  - Explicit 3-element linear combination sum `Sum(L) = L.u * u + L.v * v + L.w * w` (`th6`), 3-element linear independence criterion (`th7`), and explicit characterizations of spans `Lin{...}` and cosets `v + Lin{...}` for 1-, 2-, and 3-element sets (`th8`–`th16`).
  - Preservation of linear independence of pairs and triples under elementary vector operations and linear dependence of proportional pairs/triples (`th17`–`th32`), plus 1D/2D span equality (including the 2×2 determinant proof of `th34`) and 2-/3-element linear dependence criteria (`th33`–`th36`).


### RUSUB_3 — Basis of Real Unitary Space (Index 215)
- **File**: `MizarCCL/RUSUB_3.lean` (722 lines)
- **Coverage**: 2 definitions (`Lin`, `isBasis`) and all 45 theorems (`th1`–`th45`).
- **Highlights**:
  - Linear span `Lin(A)` of a subset of a real unitary space lifted from `RLVECT_3.Lin` via inner-product restriction, with spanning, monotonicity, union/intersection laws, basis extension, and basis extraction (`th1`–`th15`).
  - Subspace linear-combination restriction and extension preserving `Carrier` and `Sum` (`th16`–`th20`), transfer of linear independence between subspaces and ambient spaces (`th22`–`th23`), extending a subspace basis to a basis of `V` (`th24`), non-redundancy of independent sets `v ∉ Lin(A \ {v})` (`th25`), maximality of bases (`th26`), and invariance `Lin_V(A) = Lin_W(A)` (`th27`–`th28`).
  - Small-set spans and cosets for 1-, 2-, and 3-element sets (`th29`–`th39`) and auxiliary zero-subspace, meet/join, and coset monotonicity corollaries (`th40`–`th45`).


### RLVECT_5 — Dimensions of Real Linear Spaces (Index 216)
- **File**: `MizarCCL/RLVECT_5.lean` (1537 lines)
- **Coverage**: 3 definitions (`isFiniteDimensional`, `dim`, `nSubspacesOf`) and all 41 theorems (`th1`–`th41`).
- **Highlights**:
  - Linear-combination existence, permutation invariance, and sum invariance for injective enumerations covering `Carrier L` (`th1`–`th6`), together with subspace restriction/extension of linear combinations preserving `Carrier` and `Sum` (`th7`–`th13`), transfer of linear independence and bases between `W` and `V` (`th14`–`th16`), non-redundancy `v ∉ Lin(A \ {v})`, maximality of bases, and span invariance `Lin_V(A) = Lin_W(A)` (`th17`–`th20`).
  - Steinitz exchange lemma (`th21`) and Steinitz exchange theorem (`th22`) for finite spanning and linearly independent sets, finiteness and equal cardinality of all bases in finite-dimensional spaces (`th23`–`th25`), and finite-dimensionality of zero spaces and subspaces (`th26`–`th27`).
  - Dimension `dim V` monotonicity, equality criterion `dim W = dim V ↔ W = V`, zero-space characterization `dim V = 0 ↔ V = (0).V`, and 1-dimensional characterization (`th28`–`th32`).
  - Grassmann's formula `dim(W1 + W2) + dim(W1 /\ W2) = dim W1 + dim W2` (`th35`), intersection lower bound (`th36`), direct-sum additivity (`th37`), and `n Subspaces_of V` (`th38`–`th41`).



### RUSUB_4 — Dimension of Real Unitary Space (Index 217)
- **File**: `MizarCCL/RUSUB_4.lean` (778 lines)
- **Coverage**: 9 definitions (`isFiniteDimensional`, `dim`, `nSubspacesOf`, `isAffine`, `UpRLS`, `Up`, `isSubspaceLike`, `setAddVec`, `setAdd` with commutativity `setAdd_comm`) and all 36 theorems (`th1`–`th36`).
- **Highlights**:
  - Finite-dimensional real unitary spaces lifted from `RLVECT_5`: Steinitz exchange lemma and theorem (`th1`–`th2`), finiteness of bases and linearly independent subsets, equal cardinality of all bases, and finite-dimensionality of `(0).V` and all subspaces (`th3`–`th7`).
  - Dimension `dim V` monotonicity, `card A = dim(Lin A)`, equality criterion `dim V = dim W ↔ (Omega).V = (Omega).W`, 0-/1-/2-dimensional characterizations (`th8`–`th14`), Grassmann's formula `dim(W1 + W2) + dim(W1 /\ W2) = dim W1 + dim W2` (`th15`), intersection lower bound (`th16`), direct-sum additivity (`th17`), and `n Subspaces_of V` (`th18`–`th21`).
  - Affine subsets (`isAffine`), `Up(W)`, `Subspace-like` subsets, affine characterization of subspaces through `0.V` (`th22`–`th29`), and subset translation `v + M` / Minkowski sum `M + N` with affine preservation (`th30`–`th36`).



### T_0TOPSP — T_0 Topological Spaces (Index 218)
- **File**: `MizarCCL/T_0TOPSP.lean` (704 lines)
- **Coverage**: 8 definitions (`areHomeomorphic`, `isOpenMap`, `Indiscernibility`, `Indiscernible`, `T0Reflex`, `T0CanonicalMap`, `def7` compatibility for `T_0`, `isT0TopSpace`), registrations, and all 13 theorems (`th1`–`th13`).
- **Highlights**:
  - Saturation identity `f"(f.:A) = A` (`th1`), indiscernibility equivalence relation and partition `Indiscernible(T)`, quotient `T_0-reflex(T) = space Indiscernible(T)`, and canonical projection `T_0-canonical_map(T)` (`th2`–`th8`, including openness of the canonical map `th8`).
  - `T_0`-space characterization (`def7`), proof that `T_0-reflex(T)` is a `T_0-TopSpace` (`th9`), homeomorphism lifting from `T_0`-reflexes via fiberwise equipotence (`th10`), and the universal factorization property of `T_0-reflex(T)` for continuous maps into `T_0`-spaces (`th11`–`th13`).

### CANTOR_1 — The Cantor Set (Index 219)
- **File**: `MizarCCL/CANTOR_1.lean` (467 lines)
- **Coverage**: 7 definitions (`def1`–`def7`: `UniCl`, `FinMeetCl`, `isBasis`, `isPrebasis`, `theCantorSet`), 3 registrations (`FinMeetCl_isBasis`, `theCantorSet_isTopSpace`, `theCantorSet_nonempty`), and all 18 theorems (`th1`–`th18`).

### TSEP_1 — On the Weakly Separated Subspaces of Topological Spaces (Index 220)
- **File**: `MizarCCL/TSEP_1.lean` (2,040 lines)
- **Coverage**: 7 definitions (`def1`–`def7`: `isOpenSubSpace`, `subspaceUnion`, `missesSubSpace`/`meetsSubSpace`, `subspaceMeet`, `areWeaklySeparated`, `areSeparatedSubSpaces`, `areWeaklySeparatedSubSpaces`), registrations, and all 93 theorems (`th1`–`th93`).

### TDLAT_1 — The Lattice of Domains of a Topological Space (Index 221)
- **File**: `MizarCCL/TDLAT_1.lean` (1,533 lines)
- **Coverage**: 12 definitions (`def1`–`def12`: `DomainsOf`, `DomainsUnion`, `DomainsMeet`, `DomainsLattice`, `ClosedDomainsOf`, `ClosedDomainsUnion`, `ClosedDomainsMeet`, `ClosedDomainsLattice`, `OpenDomainsOf`, `OpenDomainsUnion`, `OpenDomainsMeet`, `OpenDomainsLattice`), 3 registrations, and all 44 theorems (`th1`–`th44`).

### LATTICE3 (Complete Lattices)
- **File**: `MizarCCL/LATTICE3.lean` (1,639 lines)
- **Coverage**: All 22 definitions (`Def1`–`Def22`: `BoolePoset`, `LattPOSet`, `toPoset`/`toLattice` bijections, `isCompletePoset`, `isUpperSemiLattice`, `isLowerSemiLattice`, `isLUB`/`isGLB`, `posetJoin`/`posetMeet`, `latt`, `isLessThan`/`isSetLessThan`, `isCompleteLattice`, `isJoinDistributive`, `isMeetDistributive`, `Sup`, `Inf`), registrations (including `BoolePoset`, `LattPOSet`, and `latt` completeness), both schemes (`SingleFraenkel`, `FuncFraenkel`), and all 55 theorems (`th1`–`th55`).
- **Key results**: Full equivalence between posets with binary joins/meets and lattices (`LattPOSet`/`latt`, `th19`), duality (`th20`), Boolean lattice completeness and infinite distributivity (`th25`–`th27`), complete implicative lattices being join-distributive (`th52`), infinite distributivity laws (`th53`–`th54`), and the monadic sup-map characterization of complete lattices (`th55`).

### TDLAT_2 (Complete Lattices of Topological Domains)
- **File**: `MizarCCL/TDLAT_2.lean` (1,637 lines)
- **Coverage**: All 4 definitions (`Def1`–`Def4`: `IntFam`, `isDomainsFamily`, `isClosedDomainsFamily`, `isOpenDomainsFamily`), `ClFam` notation synonym for `PCOMPS_1.clf`, and all 110 non-canceled theorems (`th1`–`th16`, `th18`–`th111`; `Th17` is canceled in MML).
- **Key results**: Closure/interior operations on subset families including finite-family interior-meet preservation (`th30` via `FINSET_1.sch_Finite`), iterated `Cl`/`Int` chains (`th31`–`th58`), completeness (`LATTICE3.isCompleteLattice`) and explicit `Sup`/`Inf` formulas for `DomainsLattice T` (`th86`–`th93`), `ClosedDomainsLattice T` (`th94`–`th102`), and `OpenDomainsLattice T` (`th103`–`th111`).

### TDLAT_3 (Discrete, Almost Discrete, and Extremally Disconnected Spaces)
- **File**: `MizarCCL/TDLAT_3.lean` (1,227 lines)
- **Coverage**: All 5 definitions (`Def1`–`Def5`: `isDiscrete`, `isAntiDiscrete`, `isAlmostDiscrete`, `isExtremallyDisconnected`, `isHereditarilyExtremallyDisconnected`), cluster registrations (for discrete, anti-discrete, almost-discrete, extremally disconnected, and hereditarily extremally disconnected spaces and subspaces), and all 53 theorems (`th1`–`th53`).
- **Key results**: Full characterizations of discrete, anti-discrete, almost-discrete, and extremally disconnected spaces (`th10`–`th36`), density and closed-subspace heredity (`th37`–`th38`), and lattice-theoretic characterizations of extremally disconnected spaces via `DomainsLattice X` being modular (`th49`), Boolean (`th53`), or equal to `ClosedDomainsLattice X` / `OpenDomainsLattice X` (`th41`, `th44`, `th50`–`th52`).

### TOPS_3 (Remarks on Special Subsets of Topological Spaces)
- **File**: `MizarCCL/TOPS_3.lean` (1,218 lines)
- **Coverage**: All 4 definitions (`Def1`–`Def3` redefinition characterizations of `isBoundary`, `isDense`, `isNowhereDense`, and `Def4` `isEverywhereDense`) and all 85 theorems (`th1`–`th85`).
- **Key results**: Closure/interior inequalities (`th3`–`th8`), full characterizations and decompositions of boundary, dense, nowhere-dense, and everywhere-dense subsets (`th9`–`th52`), subspace preservation and open-subspace equivalences (`th53`–`th70`), and `TopStruct` extensionality from open/closed/interior/closure operators (`th71`–`th85`).

### URYSOHN1 (index 226 of 368)
- Source: `vendor/mml/urysohn1.miz` (J. Bialas & Y. Nakamura, *Dyadic Numbers and $T_4$ Topological Spaces*)
- Target: `MizarCCL/URYSOHN1.lean` (1,176 lines)
- Coverage: 8 definitions (`def1` `dyadic`, `def2` `DYADIC`, `def3` `DOM`, `def4` `dyad`, `def5` `axis`, `def6` `isNeighborhoodOfPoint` redef, `def7` `isT1` redef, `def8` `isBetween`), cluster registrations (`dyadic_nonempty`, `DYADIC_nonempty`, `DOM_nonempty`, `dyadic_subset_REAL`, `DYADIC_subset_REAL`, `DOM_subset_REAL`), and all 24 theorems (`th1`–`th24`, 0 canceled).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### UNIALG_1 (index 227 of 368)
- Source: `vendor/mml/unialg_1.miz` (J. Kotowicz, B. Madras & M. Korolkiewicz, *Basic Notation of Universal Algebra*)
- Target: `MizarCCL/UNIALG_1.lean` (242 lines)
- Coverage: `UAStr` structure extending `STRUCT_0.OneSorted`, all 4 definitions (`def1` `isPartial`, `def2` `isQuasiTotal`, `def3` `isNonEmptyUAStr`, `def4` `signature` with existence & uniqueness), mode `isUniversalAlgebra` (`Universal_Algebra`), theorem `th1` (`UNIALG_1:1`), and all cluster registrations (existence of non-empty and universal `UAStr`, coherence of `charact` attributes, and addendum `charact_isFunctionYielding`).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### UNIALG_2 (index 228 of 368)
- Source: `vendor/mml/unialg_2.miz` (J. Kotowicz, B. Madras & M. Korolkiewicz, *Subalgebras of Universal Algebra*)
- Target: `MizarCCL/UNIALG_2.lean`
- Coverage: All 17 definitions (`def1` `areSimilar`, `def2` `Operations`, `def3` `isClosedOn`, `def4` `isOpersClosed`, `def5` `opRestrict` `o/.A`, `def6` `Opers(U0, A)`, `def7` `isSubAlgebra`, `def8` `UniAlgSetClosed`, `def9` `meetSubAlg` `U1 /\ U2`, `def10` `Constants`, `def11` `isWithConstOp`, `def12` `GenUnivAlg`, `def13` `joinSubAlg` `U1 "\/" U2`, `def14` `Sub`, `def15` `UniAlg_join`, `def16` `UniAlg_meet`, `def17` `UnSubAlLattice`), modes (`isPFuncsDomHQN`, `isPartFuncOf`, `isOperation`), all 27 numbered theorems (`th1`–`th27`, 0 canceled), and all cluster registrations (including `UnSubAlLattice_isLattice`).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### LANG1 (index 229 of 368)
- Source: `vendor/mml/lang1.miz` (P. L. Carlson & G. Bancerek, *Context-Free Grammar — Part 1*)
- Target: `MizarCCL/LANG1.lean`
- Coverage: Structures `DTConstrStr` and `GrammarStr`, modes `isSymbol` and `isString`, all 14 definitions (`def1` `symDerives`, `def2` `Terminals`, `def3` `NonTerminals`, `def4` `strDerives`, `def5` `isDerivableFrom`, `def6` `Lang`, `def7` `EmptyGrammar`, `def8` `SingleGrammar`, `def9` `IterGrammar`, `def10` `TotalGrammar`, `def11` `isEfective`, `def12` `isFiniteGrammar`, `def13` `finSeqMap`, `def14` `imageGrammar`), all 18 numbered theorems (`th1`–`th18`, 0 canceled), and all cluster/redefinition registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### DTCONSTR (index 230 of 368)
- Source: `vendor/mml/dtconstr.miz` (G. Bancerek, *On the Defining Function by Structural Induction*)
- Target: `MizarCCL/DTCONSTR.lean`
- Coverage: All 16 definitions (`def1` `TS`, `def2` `PeanoNat`, `def3` `isWithTerminals`, `def4` `isWithNonTerminals`, `def5` `isWithUsefulNonTerminals`, `def6` `isWithSubtrees`, `def7` `plusOne`, `def8` `PNtoNAT`, `def9` `PNsucc`, `def10` `NATtoPN`, `def11` `TerminalString`, `def12` `PreTraversal`, `def13` `PostTraversal`, `def14` `TerminalLanguage`, `def15` `PreTraversalLanguage`, `def16` `PostTraversalLanguage`), all 5 schemes (`sch_DTConstrStrEx`, `sch_DTConstrStrUniq`, `sch_DTConstrInd`, `sch_DTConstrIndDef`, `sch_DTConstrUniqDef`), all 18 numbered theorems (`th1`–`th18`, 0 canceled), and all cluster/redefinition registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### PRALG_1 (index 231 of 368)
- Source: `vendor/mml/pralg_1.miz` (B. Madras, *Product of Family of Universal Algebras*)
- Target: `MizarCCL/PRALG_1.lean`
- Coverage: All 24 definitions (`def1`–`def2` `pr1`/`pr2` on `FinSequence of [:A, B:]`, `def3` `prodOp2` `[[:f1, f2:]]`, `def4` `Opers2`, `def5` `prodUAStr` `[:U1, U2:]`, `def6` `Inv`, `def7` `TrivialOp`, `def8` `TrivialOps`, `def9` `Trivial_Algebra`, `def10` `isUnivAlgYielding`, `def11` `isOneSortedYielding`, `def12` `isEqualSignature`, `def13` `Carrier`, `def14` `ComSign`, `def15` `isManySortedOperation`, `def16` `isEqualArity`, `def17`–`def18` `applyFamily` `F..f`, `def19` `ComAr`, `def20` `EmptySeq`, `def21` `prodOpFamily` `[[: O :]]`, `def22` `ProdOp`, `def23` `ProdOpSeq`, `def24` `ProdUnivAlg`), all 11 numbered theorems (`th1`–`th11`, 0 canceled), and all cluster/redefinition registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### YELLOW_0 (index 232 of 368)
- Source: `vendor/mml/yellow_0.miz` (G. Bancerek, *Bounds in Posets and Relational Substructures*)
- Target: `MizarCCL/YELLOW_0.lean`
- Coverage: Scheme `sch_RelStrEx`, all 19 definitions (`def1`–`def3` reflexive/transitive/antisymmetric redefinitions, `def4` `isLowerBounded`, `def5` `isUpperBounded`, `def6` `isBounded`, `def7` `exSupOf`, `def8` `exInfOf`, `def9` `sup`, `def10` `inf`, `def11` `Bottom`, `def12` `Top`, `def13` `isSubRelStr`, `def14` `isFull`, `def15` `subrelstr`, `def16` `isMeetInheriting`, `def17` `isJoinInheriting`, `def18` `isInfsInheriting`, `def19` `isSupsInheriting`), all 70 numbered theorems (`th1`–`th70`, 0 canceled), and all cluster registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### CAT_5 (index 233 of 368)
- Source: `vendor/mml/cat_5.miz` (G. Bancerek, *Categorial Categories and Slice Categories*)
- Target: `MizarCCL/CAT_5.lean`
- Coverage: All 3 schemes (`sch_CatEx`, `sch_CatUniq`, `sch_FunctorEx`), all 17 definitions (`def1` `withTripleLikeMorphisms`, `def2` meet of subcategories `meetCat`, `def3` `Image`, `def4`–`def5` `isCategorialSet`, `def6` `isCategorial`, `def7` `cat`, `def8` `isFull`, `def9` `HomTo`, `def10` `HomFrom`, `def11` `SliceCat`, `def12` `CoSliceCat`, `def13` `SliceFunctor`, `def14` `SliceContraFunctor`), all 34 theorems (`th1`–`th18`, `th20`–`th21`, `th23`–`th24`, `th27`–`th32`, plus the unlabeled theorems `th8`, `th19`, `th22`, `th25`, `th26`, `th33`, `th34`), lemma `lm1`, and all cluster/redefinition registrations. Categories are encoded as sets by `encodeCat`.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### ALTCAT_1 (index 234 of 368)
- Source: `vendor/mml/altcat_1.miz` (A. Trybulec, *Alternative Categories*)
- Target: `MizarCCL/ALTCAT_1.lean`
- Coverage: All 4 schemes (`sch_MSSLambda2`, `sch_MSSLambda2D`, `sch_MSSLambda3`, `sch_MSSLambda3D`), structures `AltGraph` and `AltCatStr`, all 21 definitions (`def1` hom-set `homSet`, `def2` `isTransitive`, `def3` `brace1`, `def4` `brace2`, `def5` `isAssociativeComp`, `def6` `isWithRightUnits`, `def7` `isWithLeftUnits`, `def8` `comp`, `def9` `isCompositional`, `def10` `FuncComp`, `def11` `isQuasiFunctional`, `def12` `isSemiFunctional`, `def13` `isPseudoFunctional`, `def14` `EnsCat`, `def15` `isAssociative`, `def16` `isWithUnits`, `def17` `idm`, `def18` `isQuasiDiscrete`, `def19` `isPseudoDiscrete`, `def20` `DiscrCat`, plus mode `isAltCategory`), all numbered theorems (`th1`–`th4`, `th6`–`th8`, `th10`–`th14`, `th16`, `th18`, `th19`, `th23`–`th25`), the unlabeled theorems, lemma `lm1`, and all cluster registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### ORDERS_3 (index 235 of 368)
- Source: `vendor/mml/orders_3.miz` (A. Grabowski, *On the Category of Posets*)
- Target: `MizarCCL/ORDERS_3.lean`
- Coverage: All 2 schemes (`sch_AltCatEx`, `sch_AltCatUniq`), all 8 definitions (`def1` `isDiscrete`, `def2` `isDisconnectedSubset`, `def3` `isDisconnected`, `def4` `isPOSetSetLike`, `def5` `isMonotone`, `def6` `MonFuncs`, `def7` `Carr`, `def9` `POSAltCat`), theorems `th4`, `th5`, `th6`, `th7`, the unlabeled theorems, lemmas `lm1`–`lm3`, and the cluster registrations. Relation structures that occur as set elements are encoded by `encodeRelStr`.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### YELLOW_1 (index 236 of 368)
- Source: `vendor/mml/yellow_1.miz` (C. Bylinski, *Boolean Posets, Posets under Inclusion and Products of Relational Structures*)
- Target: `MizarCCL/YELLOW_1.lean`
- Coverage: All 6 definitions (`def1` `InclPoset`, `def2` `BoolePoset`, `def3` `isRelStrYielding`, `def4` `product`, `def5` `powerRelStr` `T|^I`, `def6` `MonMaps`), all 28 theorems (`th1`–`th28`, 0 canceled), lemmas `lm1`–`lm5`, and all cluster/redefinition registrations (completeness/boundedness of `LattPOSet`, `BoolePoset`, `InclPoset T.topology`, and order/lattice properties of `Y|^X`).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### WAYBEL_0 (index 237 of 368)
- Source: `vendor/mml/waybel_0.miz` (G. Bancerek, *Directed Sets, Nets, Ideals, Filters, and Maps*)
- Target: `MizarCCL/WAYBEL_0.lean`
- Coverage: Structure `NetStr`, scheme `sch_HoldsEventually`, all 40 definitions (`isDirected`, `isFiltered`, `isFilteredInfsInheriting`, `isDirectedSupsInheriting`, `isAntitone`, `isDirectedRelStr`, `netmap`, `netApply`, `isMonotoneNet`, `isAntitoneNet`, `isEventuallyIn`, `isOftenIn`, `isEventuallyDirected`, `isEventuallyFiltered`, `downarrow`, `uparrow`, `downarrowPt`, `uparrowPt`, `isLower`, `isUpper`, `isPrincipalIdeal`, `isPrincipalFilter`, `Ids`, `Filt`, `Ids_0`, `Filt_0`, `finsups`, `fininfs`, `isConnected`, `preservesInfOf`, `preservesSupOf`, `isInfsPreserving`–`isDirectedSupsPreserving`, `isIsomorphic`, `isUpComplete`, `isMeetComplete`), modes (`isPrenet`, `isNet`, `isIdeal`, `isFilter`, `isChain`, `isSemilattice`, `isSupSemilattice`, `isLATTICE`), all 76 theorems (`th1`–`th76`, 0 canceled), and all cluster registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### QUANTAL1 (index 238 of 368)
- Source: `vendor/mml/quantal1.miz` (G. Bancerek, *Quantales*)
- Target: `MizarCCL/QUANTAL1.lean`
- Coverage: All 3 schemes (`sch_DenestFraenkel`, `sch_EmptyFraenkel`, `sch_LUBFraenkelDistr`), all 3 structures (`QuantaleStr`, `QuasiNetStr`, `GirardQuantaleStr`), all 27 definitions (`isDirected`, `isWithLeftZero`, `isWithRightZero`, `isWithZero`, `isRightDistributive`, `isLeftDistributive`, `isTimesAdditive`, `isTimesContinuous`, `isIdempotent`, `isInflationary`, `isDeflationary`, `isMonotoneOp`, `isJoinDistributiveOp`, `isTimesMonotone`, `resR` `-r>`, `resL` `-l>`, `isDualizing`, `isCyclic`, `isCyclicGirard`, `isDualizedGirard`, `BottomG`, `TopG`, `neg`, `Negation`, `negUnOp`, `negBinOp`, `delta`), modes (`isQuantale`, `isQuasiNet`, `isBlikleNet`, `isGirardQuantale`), all 34 theorems (`th1`–`th34`, 0 canceled), lemma `lm1`, and all cluster registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### YELLOW_2 (239/368)
- File: `MizarCCL/YELLOW_2.lean` (1438 lines)
- Coverage: All 6 definitions (`funcLe`, `Image`, `SupMap`, `IdsMap`, `relSup`, `relInf`), all 55 theorems (`th1`–`th55`, including the Knaster-Tarski fixed-point theorem `th29`, infs/sups-inheriting sublattices `th30`–`th35`, and completeness of `InclPoset (Ids L)` `th40`–`th48`), and all cluster registrations.

### WAYBEL_1 (240/368)
- File: `MizarCCL/WAYBEL_1.lean` (2563 lines)
- Coverage: All 25 definitions (`isDistributive`, `exMinOf`, `exMaxOf`, `isMinimumOf`, `isMaximumOf`, `areIsomorphic`, `isConnection`, `isGalois`, `isUpperAdjoint`, `isLowerAdjoint`, `isProjection`, `isClosure`, `isKernel`, `corestr`, `inclusion`, `meetMap`, `isHeyting`, `implMap`, `impl`, `neg`, `isComplementOf`, `isComplemented`, `isBoolean`), lemmas `lm1`–`lm7`, all 87 theorems (`th1`–`th87`, including adjoint functor theorems `th14`–`th15`, projection/closure/kernel factorizations `th34`–`th56`, `[IdsMap, SupMap]` Galois connection `th57`–`th58`, and Heyting/Boolean equivalence `th87`), and all cluster registrations.

### YELLOW_3 (241/368)
- File: `MizarCCL/YELLOW_3.lean` (1229 lines)
- Coverage: All 6 schemes (`sch_FraenkelA2`, `sch_InfUnion`, `sch_InfofInfs`, `sch_SupUnion`, `sch_SupofSups`, `sch_Kappa2DS`), all 3 definitions (`relProd`, `prodRelStr`, `isVoid`), lemma `lm1`, all 49 theorems (`th1`–`th49`), and all cluster registrations (product preservation of non-emptiness, reflexivity, antisymmetry, transitivity, suprema, infima, completeness, directed/filtered/upper/lower subsets, and void structures).

### YELLOW_4 (index 242/368)
- File: `MizarCCL/YELLOW_4.lean` (1279 lines)
- Coverage: 4 definitions (`isFinerThan`, `isCoarserThan`, `subsetJoin`, `subsetMeet`), reflexivity/commutativity redefinitions, all 8 cluster registrations (non-empty, directed, filtered, upper/lower), `lm1`–`lm4`, and all 64 theorems `th1`–`th64`. Zero `sorry`/`admit`/`axiom`, zero linter warnings.

### TMAP_1 (index 243/368)
- File: `MizarCCL/TMAP_1.lean` (2887 lines)
- Coverage: 11 definitions (`funcUnion`, `isContinuousAt`, `restrictMap`, `incl`, `extTopology`, `modifiedTop`, `modid`, `modifiedTopSub`, `modidSub`, `mapUnion`), all cluster registrations (`subspaceUnion_isTopSpace`, `restrictMap_continuous`, `modifiedTop_isTopSpace`, `modifiedTop_nonempty`), and all 141 theorems `th1`–`th141`. Zero `sorry`/`admit`/`axiom`, zero linter warnings.
## TEX_1 (244/368)
- File: `MizarCCL/TEX_1.lean` (1166 lines)
- Source: `vendor/mml/tex_1.miz` (Zbigniew Karno, 1993, *On Discrete and Almost Discrete Topological Spaces*)
- Coverage: 4 definitions (`isOneElement`, `isTrivial`/Def1, `cobool`/Def2, `ADTS`/Def3, `STS`/Def4), redefinitions of `discrete` (Def5) and `almost_discrete` (Def6), cluster registrations (`oneElement_antiDiscrete_discrete`, `discrete_antiDiscrete_trivial`, `ADTS_antiDiscrete`, `ADTS_isTopSpace`, `oneTopSp_discrete`, `STS_isTopSpace`), and all 37 theorems (`th1`–`th37`). Full `lake build` green, zero warnings, clean axioms.

### WAYBEL_2 (245/368)
- Source: `vendor/mml/waybel_2.miz` (A. Korniłowicz, *Meet-continuous Lattices*)
- File: `MizarCCL/WAYBEL_2.lean` (2791 lines)
- Coverage: Scheme `sch_ExNet`, all 7 definitions (`supNet`, `FinSups`, `infNet`, `inf_op`, `sup_op`, `isSatisfyingMC`, `isMeetContinuous`), all 56 theorems (`th1`–`th56`, 0 canceled), lemma `lm1`, and all cluster registrations (including `complete Heyting ↔ complete meet-continuous distributive`).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### WAYBEL_3 (246/368)
- Source: `vendor/mml/waybel_3.miz` (G. Bancerek, *The "Way-Below" Relation*)
- File: `MizarCCL/WAYBEL_3.lean` (1787 lines)
- Coverage: All 9 definitions (`isWayBelow`, `isCompact`, `waybelow`, `wayabove`, `isSatisfyingAxiomOfApproximation`, `isContinuous`, `isNonEmptyYielding`, `isReflexiveYielding`, `isLocallyCompact`), all 42 theorems (`th1`–`th42`, 0 canceled), and all cluster registrations (way-below in posets/chains/complete lattices, directed powers `YELLOW_1.product`, and topological spaces `InclPoset T.topology`).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### TEX_2 (247/368)
- Source: `vendor/mml/tex_2.miz` (Z. Karno, *Maximal Discrete Subspaces of Almost Discrete Topological Spaces*)
- File: `MizarCCL/TEX_2.lean` (1794 lines)
- Coverage: All 6 definitions (`isProperSubSpace`, `Sspace`, `isDiscreteSubset` + closed characterization, `isMaximalDiscreteSubset`, `isMaximalDiscreteSubSpace`), scheme `sch_ExChoiceFCol`, all 73 theorems (`th1`–`th73`, 0 canceled), and all cluster registrations (including extension of discrete subspaces to maximal discrete subspaces in almost-discrete spaces and continuous retractions onto them).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### TEX_4 (248/368)
- Source: `vendor/mml/tex_4.miz` (Z. Karno, *Maximal Anti-Discrete Subspaces of Topological Spaces*)
- File: `MizarCCL/TEX_4.lean` (1375 lines)
- Coverage: All 18 definitions/redefinitions (`isAntiDiscreteSubset` + 6 characterizations, `isAntiDiscreteSetFamily`, `MaxADSF`, `isMaximalAntiDiscreteSubset` + 2 characterizations, `MaxADSet` + `Cl {x} ∩ meet {G open | x ∈ G}`, `MaxADSetSub`, `isMaximalAntiDiscreteSubSpace`, `MaxADSspace`, `MaxADSspaceSub`), all 89 theorems (`th1`–`th89`, 0 canceled), and registrations.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### TSP_1 (249/368)
- Source: `vendor/mml/tsp_1.miz` (Z. Karno, *On Kolmogorov Topological Spaces*)
- File: `MizarCCL/TSP_1.lean` (683 lines)
- Coverage: All 17 definitions/redefinitions (open/closed subspace characterizations, `T_0` space/subset/subspace characterizations via open/closed sets and singleton closures), all 19 theorems (`th1`–`th19`, 0 canceled), and registrations (discrete → `T_0`, non-trivial anti-discrete → non-`T_0`).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### YELLOW_8 (250/368)
- Source: `vendor/mml/yellow_8.miz` (A. Trybulec, *Baire Spaces, Sober Spaces*)
- File: `MizarCCL/YELLOW_8.lean` (898 lines)
- Coverage: All 6 definitions (`isQuasiBasisAt` + mode `isBasisAt`, `isBaire`, `isIrreducible`, `isDensePointOf`, `isSober`, `CofinTop`), all 28 theorems (`th1`–`th28`, 0 canceled), and registrations (Basis of x existence, irreducible subset existence/triviality in Hausdorff spaces, Hausdorff → sober, sober existence, sober → `T_0`, `CofinTop` TopSpace-like/`T_1`/non-sober for infinite carriers, `T_1` non-sober existence).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### TOPMETR (251/368)
- Source: `vendor/mml/topmetr.miz` (A. Darmochwał, Y. Nakamura, *Metric Spaces as Topological Spaces — Fundamental Concepts*)
- File: `MizarCCL/TOPMETR.lean` (928 lines)
- Coverage: All definitions (`metrSub`/Def1 metric SubSpace, `metrRestrict`/Def2 `M|A`, `ClosedIntervalMSpace`/Def3, `isBallFamily`/Def4, `isCompactMetr`/Def5, `R1`, `ClosedIntervalTSpace`, `isRealMemberedStruct`/Def8), all 24 theorems (`th1`–`th24`, 0 canceled), `lm1`, and registrations (metric subspace existence, `R^1`/`I[01]`/`RealSpace` real-membered, `I[01]` subspace of `R^1`, subspaces of real-membered spaces).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### HEINE (252/368)
- Source: `vendor/mml/heine.miz` (The Heine-Borel Theorem)
- File: `MizarCCL/HEINE.lean` (567 lines)
- Coverage: Def1 (`powerSeq`, `k to_power seq`), all 4 theorems (`th1`–`th4`, 0 canceled): distance in subspaces of RealSpace, `n ≤ seq.n` for increasing natural-valued sequences, divergence of `2 to_power seq` to +∞, and compactness of `Closed-Interval-TSpace(a,b)`.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### TREAL_1 (253/368)
- Source: `vendor/mml/treal_1.miz` (T. Watanabe, *The Brouwer Fixed Point Theorem for Intervals*)
- File: `MizarCCL/TREAL_1.lean` (1779 lines)
- Coverage: All 4 definitions (`leftEnd`/`Def1` `(#)(a,b)`, `rightEnd`/`Def2` `(a,b)(#)`, `L01`/`Def3` `L[01](t1,t2)`, `P01`/`Def4` `P[01](a,b,t1,t2)`), `lm1`–`lm2`, and all 24 theorems (`th1`–`th24`, 0 canceled): closed intervals as closed subspaces of `R^1`, union/meet of overlapping interval subspaces, affine homeomorphisms between `I[01]` and `Closed-Interval-TSpace(a,b)`, connectedness of `I[01]` and `Closed-Interval-TSpace(a,b)`, and the Brouwer Fixed Point Theorem for `I[01]`, `Closed-Interval-TSpace(a,b)`, and subspaces of `R^1`.
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### BORSUK_2 (254/368)
- Source: `vendor/mml/borsuk_2.miz` (A. Grabowski, *Introduction to Homotopy Theory*)
- File: `MizarCCL/BORSUK_2.lean` (1281 lines)
- Coverage: `lm1`, `sch_FrCard`, all 8 definitions/redefinitions (`areConnected`/`Def1` + reflexivity, `isPath`/`Def2`/`Def4`, `isPathwiseConnected`/`Def3`, `pathAdd`/`Def5`, `pathRev`/`Def6`, `productFunc_isFunctionOf`/`Def7`, `areHomotopic`/`Def8` + symmetry), all 13 active theorems (`th1`–`th3`, `th5`–`th10`, `th12`–`th15`; `th4` and `th11` canceled in MML), and all cluster registrations (`id` open/continuous, `pathwise_connected` → `connected`, `[:f,g:]` continuous, `[:T1,T2:]` `T_0`/`T_1`/`T_2`, `I[01]` compact/`T_2`/`pathwise_connected`, nonempty compact connected subset existence).
- Build: `lake build` green with zero warnings; `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

### YELLOW_6 (index 255 of 368) — Moore-Smith Convergence

- **File:** `MizarCCL/YELLOW_6.lean` (1547 lines)
- **Coverage:** All 25 definitions (`theUniverseOf`/Def1, `isYieldingNonEmptyCarriers`/Def2, `def3`, `isConstantNet`/Def4, `ConstantNet`/Def5, `isSubNetStr`/Def6, `isFullSubNetStr`/Def7, `theValueOf`/Def8, `isSubnet`/Def9, `netRestrict`/Def10, `NetUniv`/Def11, `isNetSet`/Def12, `Iterated`/Def13, `OpenNeighborhoods`/Def14, `Lim`/Def15, `isConvergent`/Def16, `lim`/Def17, `isConvergenceClass`/Def18, `Convergence`/Def19, `isConstants`/Def20, `isSubnets`/Def21, `isDivergence`/Def22, `isIteratedLimits`/Def23, `ConvergenceSpace`/Def24, `isTopological`/Def25), all 44 theorems (`th1`–`th44`, 0 canceled) including Hausdorff characterization by uniqueness of net limits (`th35`), iterated limits (`th39`), and Kelley's convergence-class characterization theorem (`th44`), plus all registrations. Tarski-class existence is carried as an explicit hypothesis `CLASSES1.hasTarskiClass _`. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### MSUALG_1 (index 256 of 368) — Many Sorted Algebras

- **File:** `MizarCCL/MSUALG_1.lean` (602 lines)
- **Coverage:** Structures `ManySortedSign`, `ManySorted`, and `MSAlgebra`, all 14 definitions (`theArityOf`/Def1, `theResultSortOf`/Def2, `isNonEmpty`/Def3, `Args`/Def4, `Result`/Def5, `Den`/Def6, `isSegmental`/Def7, `MSSign`/Def8, `MSSorts`/Def9, `MSCharact`/Def10, `MSAlg`/Def11, `theSortOf`/Def12, `theCharactOf`/Def13, `oneAlg`/Def14), `lm1`–`lm2`, all 10 theorems (`th1`–`th10`, 0 canceled) including the bijection between universal algebras and segmental 1-sorted many-sorted algebras (`th9`, `th10`), plus all existence/coherence registrations. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### PRALG_2 (index 257 of 368) — Products of Many Sorted Algebras

- **File:** `MizarCCL/PRALG_2.lean` (871 lines)
- **Coverage:** All 14 definitions (`Commute`/Def1, `Frege` redef/Def2, `prodOp`/Def3, `prodOpFamily`/Def4, `isMSAlgebraFamily`/Def5, `unionSorts`/Def6, `unionFamilySorts`/Def7, `prodMSAlg`/Def8, `Carrier`/Def9, `SORTS`/Def10, `OPER`/Def11, `familyOp`/Def12, `OPS`/Def13, `product`/Def14), all 12 theorems (`th1`–`th12`, 0 canceled), plus all non-empty/coherence registrations. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### MSUALG_2 (index 258 of 368) — Subalgebras of a Many Sorted Algebra. Lattice of Subalgebras

- **File:** `MizarCCL/MSUALG_2.lean` (1373 lines)
- **Coverage:** All 21 numbered definitions (`isWithConstOp`/Def1, `isAllWithConstOp`/Def2, `ConstantsAt`/Def3, `Constants`/Def4, `isClosedOn`/Def5, `isOpersClosed`/Def6, `operRestrict`/Def7, `Opers`/Def8, `isMSSubAlgebra`/Def9, `SubSort`/Def10, `SubSortAll`/Def11, `SubSortAt`/Def13, `MSSubSort`/Def14, `restrictAlg`/Def15, `meetAlg`/Def16, `GenMSAlg`/Def17, `joinAlg`/Def18, `MSSub`/Def19, `MSAlgJoin`/Def20, `MSAlgMeet`/Def21) plus the mode `isMSSubset` and the unnumbered `MSSubAlLattice`; `lm1`–`lm2`; all 35 numbered theorems (`th1`–`th33`, `th35`; `th34` is not numbered in MML) and the unlabeled theorems, including the bounded lattice of subalgebras (`th33`), its bottom `GenMSAlg(Constants(U0))` and top `U0`. Subalgebras are encoded as pairs `[Sorts, Charact]` so that `MSSub(U0)` is a set. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### MSUALG_3 (index 259 of 368) — Homomorphisms of Many Sorted Algebras

- **File:** `MizarCCL/MSUALG_3.lean` (1102 lines)
- **Coverage:** All 12 numbered definitions (`msId`/Def1, `isMSOneToOne`/Def2, `isMSOnto`/Def3, `msInv`/Def4, `hashApp`/Def5, pointwise `msApp`/Def6 with `hashApp_eq_msApp` as the compatibility, `isHomomorphism`/Def7, `isEpimorphism`/Def8, `isMonomorphism`/Def9, `isIsomorphism`/Def10, `areIsomorphic`/Def11, `Image`/Def12) plus the mode `isMSFunOf`; `lm1`–`lm4`; the numbered theorems `th1`, `th2`, `th4`–`th16`, `th20`, `th22`; and the unlabeled theorems (identity compositions, reflexivity, symmetry and transitivity of `areIsomorphic`, epi iff `Image F = U2`, existence of an epi onto the image, and the epi–mono factorization). `Image F` is the restriction of `U2` to the image sorts, proved equal to `GenMSAlg` of those sorts. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### WAYBEL_5 — The Equational Characterization of Continuous Lattices (index 260/368)
- **File:** `MizarCCL/WAYBEL_5.lean` (2,543 lines)
- **Coverage:** `lm1`–`lm15`; Theorem 2.1 characterizations (`thm21_1_iff_2`, `thm21_1_iff_3`, `thm21_1_imp_4`, `thm21_4_imp_1`, `thm21_5_imp_4`); double-indexed sets (`isDoubleIndexedSet`, `th6`, `th8`–`th10`), componentwise `Sups`/`Infs` (`def1`–`def2`, `th11`–`th17`); equational characterizations of continuous lattices (`th18`, `thm23_1_iff_2`, `th20`, `thm23_1_iff_2'`, `th22`, `thm23_1_iff_3`); completely-distributive lattices (`isCompletelyDistributive`/Def3, `reg_1elem_completelyDistributive`, `th24`/Corollary 2.5, `th25`–`th26`, `reg_completelyDistributive_Heyting`); continuous lattice subframes and homomorphic images (`isCLSubFrame`, `th27`, `thm27_ii`, `th29`, `constMSFun`, `reg_constMSFun`, `th30`–`th32`, `thm27_iii`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### YELLOW_5 — Miscellaneous Facts about Relation Structure (index 261/368)
- **File:** `MizarCCL/YELLOW_5.lean` (824 lines)
- **Coverage:** All 69 theorems (`th1`–`th69`) and all definitions (`diff`/Def1 `a \ b`, `symDiff`/Def2 `a \+\ b` with `symDiff_comm`, `meets`/Def3 and `misses` with `meets_symm`), covering idempotence and monotonicity of join/meet, uniqueness of complements in Boolean lattices (`th11`), dual distributivity (`th17`), lower-bound and `meets`/`misses` laws (`th19`–`th32`), and Boolean lattice identities including De Morgan laws, difference, and symmetric difference (`th33`–`th69`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### YELLOW_7 — Duality in Relation Structures (index 262/368)
- **File:** `MizarCCL/YELLOW_7.lean` (704 lines)
- **Coverage:** All 51 theorems (`th1`–`th51`), `opp` (`L~`), `ComplMap` (Def1) with `reg_ComplMap_oneToOne` and `reg_ComplMap_isomorphic`, `reg_withSuprema_opp`, `reg_Boolean_opp`, and `doubleIndexed_apply_mem`. Covers duality for order properties, bounds, sups/infs, completeness, `fininfs`/`finsups`, `downarrow`/`uparrow`, meet/join, distributivity, directed/filtered, lower/upper, boundedness, complements, Boolean self-duality (`th38`), monotone/antitone maps, Galois connections (`th44`), double-indexed sets (`th45`–`th47`), dual complete distributivity (`th48`–`th50`), and self-duality of completely-distributive posets (`th51`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### ALG_1 — Homomorphisms of Algebras. Quotient Universal Algebra (index 263/368)
- **File:** `MizarCCL/ALG_1.lean` (1,058 lines)
- **Coverage:** All 21 theorems (`th1`–`th21`) and all 13 definitions (`isHomomorphism`/Def1, `isMonomorphism`/Def2, `isEpimorphism`/Def3, `isIsomorphism`/Def4, `areIsomorphic`/Def5, `Image`/Def6 with `Image_isSubAlgebra`, `isCongruence`/Def7, `QuotOp`/Def8 with `QuotOp_props`, `QuotOpSeq`/Def9 with `QuotOpSeq_props`, `QuotUnivAlg`/Def10 with `QuotUnivAlg_isUniversalAlgebra`, `Nat_Hom`/Def11 with `Nat_Hom_props`, `Cng`/Def12 with `Cng_isCongruence`, `HomQuot`/Def13 with `HomQuot_props`), including the First Isomorphism Theorem (`th19`–`th21`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### WAYBEL_4 — Auxiliary and Approximating Relations (index 264/368)
- **File:** `MizarCCL/WAYBEL_4.lean` (1801 lines)
- **Coverage:** All 61 theorems (`th1`–`th61`), `lm1`, all 26 definitions (`waybelowRel`/Def1, `IntRel`/Def2, `isAuxiliary1`–`isAuxiliary4`/Def3–Def6, `isAuxiliary`/Def7, `Aux`/Def8, `AuxBottom`/Def9, `ARBelow`/Def10, `ARAbove`/Def11, `ARBelowMap`/Def12, `MonSet`/Def13, `Rel2Map`/Def14, `Map2Rel`/Def15, `DownMap`/Def16, `isApproximatingRel`/Def17, `isApproximatingMap`/Def18, `App`/Def19, `isSatisfyingSI`/Def20, `isSatisfyingINT`/Def21, `isDirectedWrt`/Def22, `isMaximalWrt`/`isMaximalIn`/Def23–Def24, `isMinimalWrt`/`isMinimalIn`/Def25–Def26), and registrations (`IntRel_isAuxiliary`, `waybelowRel_isAuxiliary`, `AuxBottom_isAuxiliary`, `InclPoset_Aux_isComplete`, `ARBelow_isIdeal`), including the order isomorphism `Rel2Map L : InclPoset (Aux L) ≅ MonSet L` (`th33`), the characterization of continuous lattices via approximating auxiliary relations (`th45`–`th46`), and strong interpolation (`th50`–`th53`, `th61`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### WAYBEL_6 — Irreducible and Prime Elements (index 265/368)
- **File:** `MizarCCL/WAYBEL_6.lean` (1,689 lines)
- **Coverage:** All 39 theorems (`th1`–`th39`) and all 8 definitions (`isOpen`/Def1, `isMeetIrreducible`=`isIrreducible`/Def2, `isJoinIrreducible`/Def3, `IRR`/Def4, `isOrderGenerating`/Def5, `isPrime`/Def6, `PRIME`/Def7, `isCoPrime`/Def8), plus `mem_IRR`/`IRR_sub` and `mem_PRIME`/`PRIME_sub`. Covers meet-/join-preservation and inheritance of distributivity/meet-continuity (`th1`–`th4`), Scott-open filters and maximal elements in complements via Zorn's Lemma (`th5`–`th9`), irreducible elements and separation in continuous lattices (`th10`–`th14`), order-generating sets and `IRR L \ {Top L}` (`th15`–`th19`), prime/co-prime elements and characteristic maps (`th20`–`th33`), Theorem 3.13 (`PRIME L` order-generating implies distributive and meet-continuous, `th34`), Theorem 3.14 (distributive iff `PRIME L` order-generating iff Heyting, `th35`–`th36`), and Theorem 3.15 (completely-distributive iff continuous with co-prime suprema iff distributive continuous with `L opp` continuous, `th37`–`th39`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.
### WAYBEL_7 (index 266 of 368) — Prime Ideals and Filters

- **File:** `MizarCCL/WAYBEL_7.lean` (2401 lines)
- **Coverage:** All 7 definitions (`isPrimeIdeal`/Def1, `isPrimeFilter`/Def2, `isUltra`/Def3, `isAClusterPointOf`/Def4, `isAConvergencePointOf`/Def5, `isPseudoprime`/Def6, `isMultiplicative`/Def7), `lm1`–`lm3`, all 46 theorems (`th1`–`th46`, 0 canceled) including the Prime Ideal Theorem (`th23`), Ultrafilter Lemma (`th26`), Proposition 3.20 (`th28`–`th30`), Alexander's Lemma (`th31`), Proposition 3.22 (`th32`), Proposition 3.24 on pseudoprimes (`th35`–`th39`), Lemma 3.25 on multiplicative auxiliary relations (`th40`–`th43`), and the equivalence between multiplicativity of `L-waybelow` and pseudoprime = prime (`th44`–`th46`), plus all cluster registrations. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.
### WAYBEL_8 (index 267 of 368) — Algebraic Lattices

- **File:** `MizarCCL/WAYBEL_8.lean` (948 lines)
- **Coverage:** All 5 definitions (`CompactSublatt`/Def1, `compactbelow`/Def2, `isSatisfyingAxiomK`/Def3, `isAlgebraic`/Def4, `isArithmetic`/Def5), all 31 theorems (`th1`–`th31`, 0 canceled) covering compact elements and Remark 4.2–4.3 (`th1`–`th3`), `compactbelow` (`th4`–`th6`), Proposition 4.5 characterizing algebraic lattices (`th7`), equality-invariance lemmas (`th8`–`th18`), Proposition 4.7 and Corollary 4.8 on arithmetic lattices (`th19`–`th22`), Proposition 4.9 on directed-sups-preserving closure operators (`th23`–`th25`), and Examples 4.11 on the algebraicity of `BoolePoset X` (`th26`–`th31`), plus all cluster registrations. Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### WAYBEL_9 (index 268/368)
- File: `MizarCCL/WAYBEL_9.lean` (1,312 lines), imported at the top of `MizarCCL.lean`.
- Coverage: `TopRelStr` and `isTopLattice` (Defs 1–8), all 9 definitions (`exSupOfNet`/Def1, `exInfOfNet`/Def2, `netInf`/Def3, `compNet`/Def4, `posetIdNet`/Def5, `truncateNet`/Def6, `limInf`/Def7, `TopRelStr`/Def8, `isAClusterPointOfNet`/Def9), `lm1`–`lm8`, and all 41 theorems (`th1`–`th41`, 0 canceled), including compactness via cluster points (`th30`–`th33`), closure of principal filters/ideals (`th27`–`th28`), convergence of eventually-directed/filtered nets (`th35`–`th36`, `th38`), completeness and boundedness of compact Hausdorff topological semilattices (`th39`–`th40`), and meet-continuity (`th37`, `th41`).
- Verification: `lake build` green with zero warnings; `#print axioms` on `th30`, `th32`, `th33`, `th37`, `th40`, `th41` shows only `[propext, Classical.choice, Quot.sound]`.

### WAYBEL11 (index 269/368)
- File: `MizarCCL/WAYBEL11.lean` (1,409 lines), imported at the top of `MizarCCL.lean`.
- Coverage: All 10 definitions (`isInaccessible`/Def1, `isClosedUnderDirectedSups`/Def2, `hasPropertyS`/Def3, `isScott`/Def4, `limInf`/Def6, `isSLimitOf`/Def7, `ScottConvergence`/Def8, `netStrOf`/Def10, `netStrSingleton`/Def11, `sigma`/Def12), `ScottConvergence_isTopological` (all 4 Kelley axioms for continuous complete lattices), and all 48 theorems (`th1`–`th48`, 0 canceled), including Remark 1.4 (`th7`–`th16`), Lemma 1.2 (`th31`–`th34`), Examples 1.5(5) (`th36`), Proposition 1.6 corollary (`th38`), Lemma 1.7 (`th39`), Theorem 1.8 (`th40`), Remark 1.9 (`th41`), and Proposition 1.10 (`th43`–`th48`).
- Verification: `lake build` green with zero warnings; `#print axioms` on `ScottConvergence_isTopological`, `th31`, `th38`, `th39`, `th40`, `th45`, `th48` shows only `[propext, Classical.choice, Quot.sound]`.

### YELLOW_9 — Bases and Refinements of Topologies (index 270/368)
- **File:** `MizarCCL/YELLOW_9.lean` (1646 lines)
- **Coverage:** All 61 theorems (`th1`–`th61`), `exists_Refinement` (`Lm1`), and all 6 definitions (`incl`/Def1, `plusId`/Def2, `oppPlusId`/Def3, `isTopAugmentation`/Def4, `isTopExtension`/Def5, `isRefinement`/Def6), covering `FinMeetCl`/`UniCl` closure properties (`th8`–`th21`), bases and prebases of topological spaces and products (`th22`–`th43`), topological augmentations and Scott topologies (`th44`–`th52`), and topological extensions and refinements (`th53`–`th61`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### TOPGRP_1 — The Definition and Basic Properties of Topological Groups (index 271/368)
- **File:** `MizarCCL/TOPGRP_1.lean` (1920 lines)
- **Coverage:** All 60 non-canceled theorems (`th1`–`th7`, `th9`–`th61`; `Th8` canceled in MML), `lm1`–`lm2`, `TopGrStr`, all 8 definitions (`leftMult`/Def1, `rightMult`/Def2, `isHomeomorphismBetween`/Def3, `isHomeomorphismOf`/Def4, `HomeoGroup`/Def5 with `HomeoGroup_isGroup`, `isHomogeneous`/Def6, `isUnContinuous`/Def7, `isBinContinuous`/Def8), and modes `isTopGroup` and `isTopologicalGroup`, including local basis generation from dense subsets (`th59`) and regularity of topological groups (`th60`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### RUSUB_5 — Parallelity of Affine Subsets, Orthogonal Complements, and the Topology of Real Unitary Spaces (index 272/368)
- **File:** `MizarCCL/RUSUB_5.lean` (1213 lines)
- **Coverage:** All 54 theorems (`th1`–`th54`) and all 6 definitions (`isParallelTo`/Def1, `setSub`/Def2, `OrtCompSub`/Def3, `OrtCompSet`/Def4, `FamilyOpenSet`/Def5, `TopUnitSpace`/Def6), covering affine parallelism and uniqueness of parallel subspaces (`th1`–`th20`), orthogonal complements, Pythagorean theorem, and parallelogram law (`th21`–`th32`), and the open-ball topology `TopUnitSpace V` with openness/closedness of balls, closed balls, and spheres (`th33`–`th54`). Zero `sorry`/`admit`/`axiom`, zero linter warnings, `#print axioms` clean.

### CONVEX1 (Index 273/368)
- **File:** `MizarCCL/CONVEX1.lean` (1,726 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 41 theorems (`th1`–`th41`), all 15 lemmas (`lm1`–`lm15`), all 5 definitions (`setSmul`/Def1, `isConvex`/Def2, `isConvexLC`/Def3, `ConvexFamily`/Def4, `conv`/Def5), and the addendum intersection cluster (`isConvex_inter`).
- **Verification:** `lake build` green with zero warnings; `#print axioms` on `th13`, `th17`, `th26`, `th30`, `th41` clean (`[propext, Classical.choice, Quot.sound]`); no `sorry`, `admit`, or `axiom`.

### MSAFREE (Index 274/368)
- **File:** `MizarCCL/MSAFREE.lean` (1,393 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 19 theorems (`th1`–`th19`) and all 21 definitions (`msRestrict`/Def1, `coprodAt`/Def2, `coprod`/Def3, `isGeneratorSet`/Def4, `isFreeGeneratorSet`/Def5, `isFreeMSAlgebra`/Def6, `REL`/Def7, `DTConMSA`/Def8, `Sym`/Def9, `FreeSortAt`/Def10, `FreeSort`/Def11, `DenOp`/Def12, `FreeOper`/Def13, `FreeMSA`/Def14, `FreeGenAt`/Def15, `FreeGen`/Def16 with `FreeGen_isGeneratorSet`, `ReverseAt`/Def17, `Reverse`/Def18, `piTerm`/Def19, `operOfSym`/Def20, `piOp`/Def21).
- **Verification:** `lake build` green with zero warnings; `#print axioms` on `th6`, `th10`, `FreeGen_isGeneratorSet`, `th16`, `th18`, `th19` clean (`[propext, Classical.choice, Quot.sound]`); no `sorry`, `admit`, or `axiom`.

### MSUALG_4 (index 275/368)
- File: `MizarCCL/MSUALG_4.lean` (795 lines), imported in `MizarCCL.lean`.
- Coverage: All 6 theorems (`th1`–`th6`) and all 20 definitions (`isMSRelation`/Def1, `isMSRelationOf`/Def2, `isEquivalenceRelationMS`/Def3, `isMSCongruence`/Def4, `ClassAt`/Def5, `ClassMS`/Def6, `ClassFamily`/Def7, `ClassSetAt`/Def8, `RHash`/Def9, `QuotCharactAt`/Def10, `QuotCharact`/Def11, `QuotMSAlg`/Def12, `MSNatHomAt`/Def13, `MSNatHom`/Def14, `isEquivalenceRelationMS`/Def15, `isMSCongruence`/Def16, `MSCngAt`/Def17, `MSCng`/Def18, `MSHomQuotAt`/Def19, `MSHomQuot`/Def20) covering many-sorted equivalence relations, congruences, quotient many-sorted algebras, natural epimorphisms, homomorphism kernel congruences, and the First Isomorphism Theorem for many-sorted algebras.
- Verified: `lake build` passes with zero warnings; `#print axioms` on `th1`–`th6` confirms only `[propext, Classical.choice, Quot.sound]`.

### MSAFREE1 — A Scheme for Extensions of Homomorphisms of Manysorted Algebras (index 276/368)
- **File:** `MizarCCL/MSAFREE1.lean` (661 lines)
- **Coverage:** All 5 theorems (`th1`–`th5`, including the unlabeled MSAFREE:5 corollary as `th3`), all 3 schemes (`sch_DTConstrUniq`, `sch_FreeSortUniq`, `sch_ExtFreeGen`), all 3 definitions (`Flatten`/Def1, `isDisjointValuedAlg`/Def2, `SingleAlg`/Def3), `lm1`, and all cluster registrations (`FreeSort`/`FreeMSA` disjoint-valued, `SingleAlg` non-empty disjoint-valued).
- **Verification:** `lake build` green with zero warnings; zero `sorry`/`admit`/`axiom`; `#print axioms` on `th1`, `sch_DTConstrUniq`, `th2`–`th5`, `lm1`, `sch_FreeSortUniq`, `sch_ExtFreeGen` shows only `[propext, Classical.choice, Quot.sound]`.

### MSAFREE2 — Preliminaries to Circuits, I (index 277/368)
- **File:** `MizarCCL/MSAFREE2.lean` (878 lines)
- **Coverage:** All 12 theorems (`th1`–`th12`, including unlabeled theorems `th1`, `th4`, `th5`, `th8`, `th9`, `th12`), all 14 definitions (`SortsWithConstants`/Def1, `InputVertices`/Def2, `InnerVertices`/Def3, `isWithInputV`/Def4, `isInputValues`/Def5, `isCircuitLike`/Def6, `actionAt`/Def7, `FreeEnv`/Def8, `Eval`/Def9, `isFinitelyGenerated`/Def10, `isFiniteYieldingAlg`/Def11, `TrivialAlgebra`/Def12, `isMonotonic`/Def13, `depth`/Def14), and all cluster registrations (including `exists_nonVoid_withInputV_ManySortedSign`, `exists_nonVoid_finite_monotonic_CircuitLike_Sign`, `finiteYielding_isFinitelyGenerated`, `FreeMSA_elem_attrs`).
- **Verification:** `lake build` green with zero warnings; zero `sorry`/`admit`/`axiom`; `#print axioms` on `th1`–`th12`, `Eval_uniq`, `exists_nonVoid_finite_monotonic_CircuitLike_Sign`, and `depth_isNatural` shows only `[propext, Classical.choice, Quot.sound]`.

### MSUALG_5 — Lattice of Congruences in a Many Sorted Algebra (index 278/368)
- **File:** `MizarCCL/MSUALG_5.lean` (1248 lines)
- **Coverage:** All 21 theorems (`th1`–`th21`, including unlabeled theorems `th3`, `th7`, `th19`, `th20`, `th21`), all 6 definitions (`EqCl`/Def1, `EqRelLatt`/Def2, `EqClMS`/Def3, `msEqJoin`/Def4, `EqRelLattMS`/Def5, `CongrLatt`/Def6), `EqRelLatt_isLattice`, `EqRelLattMS_isLattice`, `CongrLatt_isSubLattice`, and `CongrLatt_isBounded`.
- **Verification:** `lake build` green with zero warnings; zero `sorry`/`admit`/`axiom`; `#print axioms` on `th1`, `th2`, `th6`, `th8`, `th12`–`th21`, `EqRelLatt_isLattice`, `EqRelLattMS_isLattice`, `CongrLatt_isSubLattice`, and `CongrLatt_isBounded` shows only `[propext, Classical.choice, Quot.sound]`.

### CLOSURE2 — On the Closure Operator and the Closure System of Many Sorted Sets (index 279/368)
- **File:** `MizarCCL/CLOSURE2.lean` (1163 lines)
- **Coverage:** All 42 theorems (`th1`–`th42`), all 23 definitions (`Bool`/Def1, `isSubsetFamily`, `absSet`/`|.S.|`/Def2, `absMS`/`|:S:|`/Def3, subset-family attributes Def4–Def9, `isSetOp`, set-operator attributes Def10–Def13, `ClosureStr`, `ClosureStr` attributes Def14–Def19, `Full`/Def20, `isClosureSystem`, `isClosureOperator`, `ClOpToClSys`/Def21, `Cl`/Def22, `ClSysToClOp`/Def23), and all cluster registrations (including the bijection `th41`/`th42` between closure operators and closure systems).
- **Verification:** `lake build` green with zero warnings; zero `sorry`/`admit`/`axiom`; `#print axioms` on `th1`, `th2`, `def1`, `th13`, `th14`, `th22`–`th25`, `Bool_all_attrs`, `th33`, `th36`, `ClOpToClSys_isClosureSystem`, `th38`–`th42`, and `ClSysToClOp_isClosureOperator` shows only `[propext, Classical.choice, Quot.sound]`.

### LATTICE4 — Homomorphisms of Lattices, Subfields of Boolean Lattices (index 280/368)
- **File:** `MizarCCL/LATTICE4.lean` (1392 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 43 theorems (`th1`–`th43`), all 12 definitions (`isHomomorphism`/Def1, `def2`/areIsomorphic, `preservesImplication`/Def3, `preservesTop`/Def4, `preservesBottom`/Def5, `preservesComplement`/Def6, `isClosedSubset`, `FinJoinId`/Def7, `FinMeetId`/Def8, `isField`/Def9, `fieldBy`/Def10, `SetImp`/Def11, `compMap`/Def12), `lm1`–`lm2`, and all cluster registrations (`topFilter_isPrime`, `exists_nonEmpty_ClosedSubset`, `SetImp_isNonEmpty`).
- **Verification:** `lake build` green with zero warnings; zero `sorry`/`admit`/`axiom`; `#print axioms` on `th1`, `th3`, `def2`, `th17`, `th25`, `th28`, `th31`, `fieldBy_isField`, `th42`, `th43` shows only `[propext, Classical.choice, Quot.sound]`.

## WAYBEL12 (281/368) — On the Baire Category Theorem

- **File:** `MizarCCL/WAYBEL12.lean` (1,623 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 44 theorems (`th1`–`th44`), all 6 definitions (`def1`, `isDenseFamily`/Def2, `isGeneratorSet`/Def3, `isDenseElem`/Def4, `isDenseSubset`/Def5, `def6`), 4 auxiliary lemmas (`lm1`–`lm4`), and all cluster registrations (`lower_isOpen_of_continuous`, `compl_downarrow_isOpen`, `exists_nonempty_GeneratorSet`, `Top_isDenseElem`, `exists_denseElem`, `exists_denseSubset`). Covers countable subsets/cardinals, order-theoretic properties of lower/upper sets and directed suprema, filter/ideal/downward-directed families, way-below approximations in continuous complete lattices, dense families and generator sets (Hofmann-Lawson / Scott-open filter bases), lattice-theoretic Baire Category Theorem (`th43`), and the topological Baire Category Theorem for locally compact spaces (`th44`).
- **Verification:** `lake build` passes cleanly with zero errors and zero warnings on `MizarCCL.WAYBEL12`; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/WAYBEL12.lean` returns nothing; `#print axioms` on `th5`, `th27`, `th29`, `th33`, `th35`, `th39`, `th41`, `th43`, `def6`, `th44` reports only `[propext, Classical.choice, Quot.sound]`.


## WAYBEL14 (282/368) — The Scott Topology, Part II

- **File:** `MizarCCL/WAYBEL14.lean` (1969 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 45 theorems (`th1`–`th45`), 1 definition (`isJointlyScottContinuous`/Def1), and all 3 cluster registrations (`compactbelow_isDirected`, `InclPoset_topology_isDistributive`, `sigma_nonempty`). Covers irredundant finite subcovers (`th1`), principal ideals/filters and way-below/way-above preliminaries, joins/meets/primality/co-primality in `InclPoset (the topology of T)`, compactness of `uparrow x` (`th22`), joint Scott-continuity of `sup_op L` and sobriety/compactness/local compactness/Baireness (Proposition II-1.11, Corollaries II-1.12–1.13, `th27`–`th32`), the seven-way characterization of continuous lattices via the Scott topology (Theorem II-1.14, `th33`–`th41`), and the characterization of algebraic lattices via compact-element bases (Corollary II-1.15, `th42`–`th45`).
- **Verification:** `lake build` passes cleanly with zero errors and zero warnings on `MizarCCL.WAYBEL14`; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/WAYBEL14.lean` returns nothing; `#print axioms` on `th1`, `th17`, `th22`, `th27`, `th29`, `th30`, `th31`, `th32`, `th37`, `th40`, `th41`, `th44`, `th45` reports only `[propext, Classical.choice, Quot.sound]`.


### YELLOW12 (index 283/368)
- Translated `vendor/mml/yellow12.miz` ("On the Characterization of Hausdorff Spaces") into `MizarCCL/YELLOW12.lean` (1176 lines) and imported it in `MizarCCL.lean`.
- Coverage: all 50 theorems (`th1`–`th50`) and 7 cluster registrations (`union_empty`, one-to-one swap `th7`, `inf_op_isInfsPreserving`, `sup_op_isSupsPreserving`, non-empty Basis `th34`, non-empty local Basis `th35`, strict/non-empty Refinement existence `exists_strict_Refinement`/`exists_nonempty_Refinement`).
- Verification: `lake build` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/YELLOW12.lean` returns nothing; `#print axioms` on `th4`, `th7`, `th8`, `th24`, `th25`, `th38`, `th41`, `th43`, `th45`, `th46`, `th48`, `th49`, `th50` reports only `[propext, Classical.choice, Quot.sound]`.

### LATTICE5 — On the Lattice of Equivalence Relations (index 284/368)
- **File:** `MizarCCL/LATTICE5.lean` (3189 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 44 theorems (`th1`–`th44`), all 21 definitions (`EqRelLATT`/Def1, `isHomomorphism`/Def2, `isSublattice`/Def3, `are_joint_by`/Def4, `type_of`/Def5, `isSymmetric`/Def6, `isZeroed`/Def7, `isUTI`/Def8, `alpha`/Def9, `new_set`/Def10, `new_bi_fun`/Def11, `DistEsti`/Def12, `ConsecutiveSet`/Def13, `isQuadrSeq`/Def14, `Quadr`/Def15, `BiFun`/Def16, `ConsecutiveDelta`/Def17, `NextSet`/Def18, `NextDelta`/Def19, `is_extension_of`/Def20, `isExtensionSeq`/Def20b, `BasicDF`/Def21), auxiliary lemmas `lm2`–`lm4`, and all cluster registrations (including the Jónsson–Nation–Whitman representation theorem `th44`: every lattice is isomorphic to a sublattice of `EqRelLATT X` for some set `X`).
- **Verification:** `lake build` green with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/LATTICE5.lean` returns nothing; `#print axioms` on `th1`, `th7`, `th9`, `th13`, `th14`, `th15`, `th18`, `th36`, `th37`, `th41`, `th43`, `th44` reports only `[propext, Classical.choice, Quot.sound]`.

### YELLOW11 — On the Characterization of Modular and Distributive Lattices (index 285/368)
- **File:** `MizarCCL/YELLOW11.lean` (1732 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 14 theorems (`th1`–`th14`), all 5 definitions (`N_5`/Def1, `M_3`/Def2, `isModular`/Def3, `intervalSet`/Def4, `isInterval`/Def5, plus `isFullSublattice`), auxiliary lemmas `lm1`–`lm3`, and all cluster registrations (`N_5_isPoset`/`N_5_withInfima`/`N_5_withSuprema`, `M_3_isPoset`/`M_3_withInfima`/`M_3_withSuprema`, `distributive_isModular`, `intervalSet_isInterval`, `interval_isDirected`, `subrelstr_interval_isMeetInheriting`/`JoinInheriting`, `exists_finite_nonEmpty_LATTICE`, `finite_semilattice_isLowerBounded`, `finite_LATTICE_isComplete`). Formalizes Dedekind–Birkhoff's `N_5` modularity characterization (`th11`), Birkhoff's `M_3` distributivity characterization (`th12`), and the Diamond Isomorphism Theorem for modular lattices (`th14`).
- **Verification:** `lake build` green with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/YELLOW11.lean` returns nothing; `#print axioms` on `th1`, `th5`, `th8`, `th9`, `th10`, `th11`, `th12`, `th13`, `th14`, `finite_LATTICE_isComplete` reports only `[propext, Classical.choice, Quot.sound]`.

### YELLOW13 — Introduction to Meet-Continuous Topological Lattices (index 286/368)
- **File:** `MizarCCL/YELLOW13.lean` (803 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 28 theorems (`th1`–`th28`), all 5 definitions (`isLocalBasis`/Def1–Def2, `isCorrectBasis`/Def3, `isSpaceBasis`/Def4, `isTopologicalSemilattice`/Def5), auxiliary lemmas `lm1`–`lm3` (with `lm4`–`lm5` subsumed in `th20`), and all cluster registrations (`carrier_isCompactSubset`, `finite_T1_isDiscrete`, `finite_isCompact`, `T4_isRegular`, `T3_isT2`, `trivial_reflexive_isTopologicalSemilattice`). Covers separation axioms on finite/discrete spaces, monotonicity of `downarrow (f .: X)`, injectivity of `IdsMap`/`SupMap` and `N ≅ InclPoset (Ids N)` for finite lattices (`th8`–`th10`), inf-preservation of `meetMap` in complete posets (`th11`–`th12`), open and neighborhood bases (`th13`–`th27`), and continuity of `meetMap` in topological semilattices (`th28`).
- **Verification:** `lake build` green with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/YELLOW13.lean` returns nothing; `#print axioms` on `th1`, `th7`–`th11`, `th15`, `th16`, `th20`, `th26`, `th28` reports only `[propext, Classical.choice, Quot.sound]`.

### RLTOPSP1 — Real Linear Topological Spaces (index 287/368)
- **File:** `MizarCCL/RLTOPSP1.lean` (2583 lines), imported in `MizarCCL.lean`.
- **Coverage:** All 71 theorems (`th1`–`th71`), all 13 definitions plus `RLTopStruct`, `isLinearTopSpace`, `isLocalBase` (`def1`/`LSeg`, `isConvexMembered`, `setNeg`, `isSymmetric`, `isCircled`, `isCircledMembered`, `isAddContinuous`, `isMultContinuous`, `transl`, `isLocallyConvex`, `isBounded`, `mlt`), auxiliary lemmas (`lm1`, `lm8`–`lm15`, `lm20`), and all cluster registrations (`linearTopSpace_exists`, `transl_isHomeomorphism`, `setAddVec_isOpen`, `setAdd_isOpen`, `setAddVec_isClosed`, `empty_isBounded`, `bounded_exists`, `mlt_isHomeomorphism`, `setSmul_isBounded`, `t2_of_t1`, `cl_isConvex`, `int_isConvex`, `cl_isCircled`, `cl_isBounded`). Covers convex/circled/symmetric subsets, translation and scalar-multiplication homeomorphisms, compact–closed separation (`th57`), `Cl A = meet {A + V}` (`th60`), circled and convex local bases (`th64`–`th67`), and `LSeg` addenda (`th68`–`th71`).
- **Verification:** `lake build` green with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/RLTOPSP1.lean` returns nothing; `#print axioms` on `th31`, `th35`, `th45`, `th48`, `th57`, `th60`, `th64`–`th67`, `th71` reports only `[propext, Classical.choice, Quot.sound]`.

- `RSSPACE` (288/368, `MizarCCL/RSSPACE.lean`, 1040 lines, 13 defs, 42 theorems): Real Linear Space of Real Sequences — all 13 definitions (`the_set_of_RealSequences`, `seq_id`, `R_id`, `l_add`, `l_mult`, `Zeroseq`, `Linear_Space_of_RealSequences`, `Add_`, `Mult_`, `Zero_`, `the_set_of_l2RealSequences`, `l_scalar`, `l2_Space`), all 17 theorems (`th1`–`th17`), and all cluster registrations (Abelian/RLSStruct on real sequences, `Zeroseq ∈ l2`, linear closure of `l2`, `l2_Space` as a `RealLinearSpace`).

- `EUCLID` (289/368, `MizarCCL/EUCLID.lean`, 1234 lines, 7 defs, 80 theorems): The Euclidean Space — all definitions (`REALn`, `absreal`, `zeroVec` `0*n`, `norm` `|.f.|`, `Pitag_dist`, `Euclid`, `TOP_REAL`, `coord1`/`coord2`, `point2` `|[x,y]|`, `oneVec` `1*n`, `oneREAL`), all theorems (`th4`–`th77`, with `th1`–`th3` and `th35` canceled in MML), and all cluster registrations.

- `TOPMETR2` (290/368, `MizarCCL/TOPMETR2.lean`, 689 lines, 0 defs, 3 theorems): Some Facts about Union of Two Functions and Continuity of Union of Functions — all 3 theorems (`th1` injectivity of `f +* g`, `th2` range of `f +* g`, `th3` gluing two homeomorphisms `I[01] → T|P` and `I[01] → T|Q` meeting at `P ∩ Q = {p}` into a homeomorphism `I[01] → T|(P ∪ Q)`).

### TOPREAL1 — The Topological Space E^2_T. Simple Curves (index 291/368)
- **File:** `MizarCCL/TOPREAL1.lean` (2,148 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 13 definitions (`isAnArcOf`, `R2_unit_square`, `LSegSeq`, `L_tilde`, `isSpecial`, `isUnfolded`, `isSNC`, `isBeingSSeq`, `isBeingSPArc`, `north_halfline`, `east_halfline`, `south_halfline`, `west_halfline`), all 38 theorems (`th1`–`th38`), `lm1`–`lm2`, all 3 schemes (`sch_FraenkelAlt`, `sch_TRSubsetEx`, `sch_TRSubsetUniq`), and all cluster registrations (`TOP-REAL n` functional carrier and `T_2`, non-empty `R^2-unit_square`, `being_S-P_arc`, and the four halflines).
- **Verification:** `lake build` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/TOPREAL1.lean` is empty; `#print axioms` on `th2`, `th9`, `th24`, `th25`, `th38` reports only `[propext, Classical.choice, Quot.sound]`.

### TOPREAL3 — Special Polygons (index 292/368)
- **File:** `MizarCCL/TOPREAL3.lean` (2,153 lines), imported in `MizarCCL.lean`.
- **Coverage:** 0 new definitions; all 46 theorems (`th1`–`th46`) covering `TOP-REAL 2` arithmetic and coordinates (`th1`–`th6`), Euclidean distance in `Euclid 2` (`th7`), carrier coincidence `Euclid n`/`TOP-REAL n` (`th8`, `th45`–`th46`), vertical/horizontal segment characterizations and midpoints (`th9`–`th14`), `LSeg(f, i)` and `L~f` under prefix restriction and concatenation (`th15`–`th20`, `th38`–`th41`), convexity and ball-projection lemmas for `Ball(u, r)` (`th21`–`th26`), L-shaped and midpoint segment intersections (`th27`–`th32`, `th42`–`th44`), and `being_S-Seq` preservation and 3-point constructions (`th33`–`th37`).
- **Verification:** `lake build` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/TOPREAL3.lean` is empty; `#print axioms` on `th7`, `th21`, `th25`, `th33`, `th42`, `th46` reports only `[propext, Classical.choice, Quot.sound]`.

### TOPREAL2 — The Topological Space E^2_T. Simple Closed Curves (index 293/368)
- **File:** `MizarCCL/TOPREAL2.lean` (1749 lines), imported in `MizarCCL.lean`.
- **Coverage:** both definitions (`isBeingSimpleClosedCurve` `Def1`, `Simple_closed_curve`), all 3 cluster registrations (`R2_unit_square_isBeingSimpleClosedCurve`, `being_simple_closed_curve_exists`, `being_simple_closed_curve_nonempty_compact`), and all 6 theorems (`th1` two-arc decomposition of `R^2-unit_square` via a perimeter parameterization on `[0, 4]`, `th2` compactness of `R^2-unit_square`, `th3` homeomorphisms preserve `is_an_arc_of`, `th4` at least two distinct points, `th5` and `th6` characterizations of simple closed curves via two-arc decompositions).
- **Verification:** `lake build` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit|axiom)\b' MizarCCL/TOPREAL2.lean` is empty; `#print axioms` on `th1`–`th6` and cluster registrations reports only `[propext, Classical.choice, Quot.sound]`.

### TOPREAL4 — Connectedness Conditions Using Polygonal Arcs (index 294/368)
- **File:** `MizarCCL/TOPREAL4.lean` (2,246 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 3 definitions (`isSP_ArcJoining` `Def1`, `isBeingSpecialPolygon` `Def2`, `isBeingRegion` `Def3`), `lm1`, and all 29 theorems (`th1`–`th29`) covering basic properties of S-P arcs and special polygons (`th1`–`th5`), polygonal arcs inside open balls (`th6`–`th10`), truncation of `being_S-Seq` (`th11`–`th18`), extension of `being_S-Seq` into balls (`th19`–`th23`), openness of S-P-arc-connected components in regions (`th24`–`th25`), and polygonal-arc connectedness of every open connected region in `TOP-REAL 2` (`th26`–`th29`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/TOPREAL4.lean` is empty; `#print axioms` on `th10`, `th13`, `th19`, `th22`, `th29` reports only `[propext, Classical.choice, Quot.sound]`.


### GOBOARD1 — Introduction to Go-boards — Part I (index 295/368)
- **File:** `MizarCCL/GOBOARD1.lean` (2,580 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 9 definitions (`X_axis` `Def1`, `Y_axis` `Def2`, `isXEqualInLine` `Def3`, `isYEqualInColumn` `Def4`, `isYIncreasingInLine` `Def5`, `isXIncreasingInColumn` `Def6`, `isGoBoard` `Def7`, `DelCol` `Def8`, `isSequenceOn` `Def9`), both lemmas (`lm1`, `lm2`), both cluster registrations (`goBoard_exists`, `DelCol_isGoBoard`), and all 37 theorems (`th1`–`th37`) covering Go-board monotonicity/disjointness, column deletion `DelCol(G, i)`, prefix/concatenation/column-deletion preservation of `is_sequence_on`, row and column crossing theorems (`th26`–`th33`), minimal crossing (`th34`–`th36`), and discrete intermediate-value traversal (`th37`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/GOBOARD1.lean` is empty; `#print axioms` on `goBoard_exists`, `DelCol_isGoBoard`, `th25`, `th29`, `th33`, `th35`, `th36`, `th37` reports only `[propext, Classical.choice, Quot.sound]`.


### GOBOARD2 — Introduction to Go-boards — Part II (index 296/368)
- **File:** `MizarCCL/GOBOARD2.lean` (1,943 lines), imported in `MizarCCL.lean`.
- **Coverage:** both definitions (`GoB` `Def1`, `GoB_seq` `Def2`), all 4 cluster registrations (`X_axis_nonempty`, `Y_axis_nonempty`, `GoB_reg1`, `GoB_reg2`, `GoB_seq_isGoBoard`), and all 18 theorems (`th1`–`th18`) covering `s.n.c.` and `L~` criteria (`th1`–`th8`), `X_axis`/`Y_axis` properties (`th9`–`th10`), special sequence grid-step refinement onto a Go-board (`th11`–`th12`), and `GoB(f)` properties (`th13`–`th18`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/GOBOARD2.lean` is empty; `#print axioms` on `th1`, `th8`, `th11`, `th12`, `GoB_reg1`, `GoB_reg2`, `GoB_seq_isGoBoard`, `th15`, `th18` reports only `[propext, Classical.choice, Quot.sound]`.

### SPPOL_1 — Extremal Properties of Vertices on Special Polygons — Part I (index 297/368)
- **File:** `MizarCCL/SPPOL_1.lean` (2,424 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 5 definitions (`isExtremalIn` `Def1`, `isHorizontal` `Def2`, `isVertical` `Def3`, `isAlternating` `Def4`, `areGeneratorsOf` `Def5`), all 41 theorems (`th1`–`th41`), all 5 lemmas (`lm1`–`lm5`), both schemes (`sch_FinSeqFam`, `sch_FinSeqFam9`), and all 5 cluster registrations (`LSeg_isCompact`, `nonTrivial_horizontal_nonVertical`, `LSegSeq_isClosed`, `L_tilde_isClosed`, `compact_nonempty_horizontal_exists`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/SPPOL_1.lean` is empty; `#print axioms` on `th6`, `th7`, `LSeg_isCompact`, `L_tilde_isClosed`, `th35`, `th37`, `th38`, `compact_nonempty_horizontal_exists` reports only `[propext, Classical.choice, Quot.sound]`.

### SPPOL_2 — Special Polygons (index 298/368)
- **File:** `MizarCCL/SPPOL_2.lean` (4,310 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 5 definitions/modes (`isSSequenceInR2`, `splits` `Def1`, `isBeingSpecialPolygon_iff_exists_splits` `Def2`, `rect` `[.r1,r2,r1',r2'.]`, `isSpecialPolygonInR2`), all 59 theorems (`th1`–`th59`), all 17 lemmas (`lm1`–`lm17`), and all 23 cluster registrations covering `LSeg`/`L~` algebra under `Rev`, `|n`, `/^n`, `^`, `-:p`, `:-p`, and `Ins`, preservation of `unfolded`, `s.n.c.`, `special`, and `being_S-Seq`, arbitrary two-point splitting of special polygons (`lm16`, `th50`–`th53`, `th58`–`th59`), axis-aligned rectangles `[.r1,r2,r1',r2'.]` (`th54`–`th56`), and compactness of `being_S-P_arc` and `Special_polygon_in_R2` (`th57`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/SPPOL_2.lean` is empty; `#print axioms` on `th25`, `th32`, `th37`, `th42`, `lm16`, `th53`, `th55`, `th57`, `th59` reports only `[propext, Classical.choice, Quot.sound]`.

### GOBOARD5 — Properties of Go-boards — Part I (index 299/368)
- **File:** `MizarCCL/GOBOARD5.lean` (1881 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 8 definitions/modes (`v_strip` `Def1`, `h_strip` `Def2`, `cell` `Def3`, `isSCC` `Def4`, `isStandard` `Def5`, `isSpecialCircularSequence`, `right_cell` `Def6`, `left_cell` `Def7`), both lemmas (`lm1`, `lm2`), the existence cluster registration (`exists_special_circular_standard`), and all 31 theorems (`th1`–`th31`) covering strip/cell characterizations, Go-board monotonicity, strip and cell intersections (`th23`–`th26`), directional left/right cell formulas (`th27`–`th30`), and `left_cell(f, k) ∩ right_cell(f, k) = LSeg(f, k)` (`th31`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/GOBOARD5.lean` is empty; `#print axioms` on `th1`, `th12`, `right_cell_spec`, `left_cell_spec`, `th25`, `th26`, `th31`, `exists_special_circular_standard` reports only `[propext, Classical.choice, Quot.sound]`.

### GOBOARD6 — Properties of Go-boards — Part II (index 300/368)
- **File:** `MizarCCL/GOBOARD6.lean` (3,341 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 7 lemmas (`lm1`–`lm7`) and all 93 theorems (`th1`–`th93`) covering open-ball neighborhoods and `Int`/`Cl` characterizations in `TopSpaceMetr` and `TOP-REAL n` (`th1`–`th10`, `th91`–`th93`), Go-board parallelogram identity (`th11`), interiors of all 6 strip types and all 9 cell types (`th12`–`th30`), interiority of all 9 cell centers (`th31`–`th39`), center-to-boundary/corner segments (`th40`–`th63`), adjacent cell-center connecting segments (`th64`–`th81`), and `LSeg`–cell-interior intersections (`th82`–`th90`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/GOBOARD6.lean` is empty; `#print axioms` on `th1`, `th11`, `th26`, `th39`, `th63`, `th81`, `th90`, `th92`, `th93` reports only `[propext, Classical.choice, Quot.sound]`.

### MOD_2 — Morphisms of Left Modules and the Field `Z_3` (index 301/368)
- **File:** `MizarCCL/MOD_2.lean` (1158 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 20 definitions/modes/structures (`TrivialLMod`, `isHomogeneous`, `LModMorphismStr`, `dom`/`cod`/`fn`, `ZERO`, `isLModMorphism`, `isMorphismOf`, `ID`, `comp`/`compM`, `neg3`/`add3Op`/`mul3Op`, `add3`/`mult3`/`compl3`/`unit3`/`zero3`, `Z_3`), all 9 lemmas (`lm1`–`lm9`), all 10 cluster registrations (`ZeroMap_isHomogeneous`, `exists_LModMorphism`, `ZERO_isLModMorphism`, `exists_MorphismOf`, `id_isHomogeneous`, `ZERO_isMorphismOf`, `Z_3_nonempty`, `Z_3_isWellUnital`, `Z_3_isAddGroup`, `Z_3_isFanoianField`), and all 29 theorems (`th1`–`th29`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/MOD_2.lean` is empty; `#print axioms` on `lm1`, `th2`, `ZeroMap_isHomogeneous`, `comp_isLModMorphism`, `th16`, `th18`, `th25`, `th27`, `th29` reports only `[propext, Classical.choice, Quot.sound]`.

### VECTSP_8 — On the Lattice of Subspaces of a Vector Space (index 302/368)
- **File:** `MizarCCL/VECTSP_8.lean` (621 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 9 definitions/modes (`lattice`, `isSubVSFamily`, `carrElem`, `carr`, `meetSub`, `isCompleteLattice_iff_inf`, `FuncLatt`, `isSemilatticeHomomorphism`, `isSupSemilatticeHomomorphism`), both cluster registrations (`Subspaces_isSubVSFamily`, `exists_nonempty_SubVSFamily`), and all 15 theorems (`th1`–`th15`) covering the complete bounded subspace lattice (`th1`–`th9`), `Lin S ⊆ S` for nonempty linearly closed sets (`th10`), and `FuncLatt` sup-semilattice homomorphism, full lattice homomorphism, injectivity, and identity laws (`th11`–`th15`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/VECTSP_8.lean` is empty; `#print axioms` on `lattice_isBoundedLattice`, `meetSub_isSubspace`, `th6`, `th9`, `th10`, `th12`, `th13`, `th14`, `th15` reports only `[propext, Classical.choice, Quot.sound]`.

### MSUALG_7 — More on the Lattice of Congruences in a Many Sorted Algebra (index 303/368)
- **File:** `MizarCCL/MSUALG_7.lean` (1,029 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 4 definitions (`isCompleteLattice_iff_subset` `Def1`, `isMeetInheriting` `Def2`, `isJoinInheriting` `Def3`, `RealSubLatt` `Def4`), all 6 cluster registrations (`EqRelLattMS_isBounded`, `EqRelLattMS_isComplete`, `exists_complete_SubLattice`, `meetInheriting_isComplete`, `joinInheriting_isComplete`, `RealSubLatt_isLattice`), and all 24 theorems (`th1`–`th24`) covering boundedness and completeness of `EqRelLattMS`, meet- and join-inheriting sublattices (`th11`–`th19`), completeness of `RealSubLatt(r1, r2)` (`th20`), and counterexamples separating join-inheriting from meet-inheriting sublattices of `RealSubLatt(0, 1)` (`th21`–`th24`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/MSUALG_7.lean` is empty; `#print axioms` on `EqRelLattMS_isBounded`, `th9`, `th10`, `th14`, `th19`, `RealSubLatt_isLattice`, `th20`, `th21`, `th22`, `th23`, `th24` reports only `[propext, Classical.choice, Quot.sound]`.

### BORSUK_3 — Properties of the Product of Compact Topological Spaces (index 304/368)
- **File:** `MizarCCL/BORSUK_3.lean` (1176 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 23 theorems (`th1`–`th23`), all 6 lemmas (`lm1`–`lm6`, including reflexivity and symmetry redefinitions of `are_homeomorphic`), and all 7 cluster registrations (`id_isHomeomorphism`, `restrictTop_empty_isEmpty`, `empty_isCompact`, `prodTop_singleton_isCompact`, `prodTop_isCompact`, `exists_empty_subset`, `restrictTop_compact_isCompact`) covering `pr1`/`pr2` homeomorphisms `[:Y, X|{x}:] ≅ Y` and `[:X|{x}, Y:] ≅ Y`, Tube Lemma consequences (`th10`–`th12`), product subspaces (`th15`, `lm4`, `lm6`, `th21`, `th22`), compactness of `[:T1, T2:]` (`th17`–`th20`, `lm5`), and compactness of products of compact subsets (`th23`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/BORSUK_3.lean` is empty; `#print axioms` on `th2`, `th6`, `th8`, `th9`, `th10`, `th12`, `th15`, `th16`, `th20`, `prodTop_isCompact`, `th21`, `th22`, `th23` reports only `[propext, Classical.choice, Quot.sound]`.

### ISOCAT_1 — Isomorphisms of Categories (index 305/368)
- **File:** `MizarCCL/ISOCAT_1.lean` (1,531 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 12 definitions/modes/redefinitions (`def1` Functor characterization, `invFunctor` `Def2`, `def3` isomorphic functor characterization, `areIsomorphicCat` `Def4` with reflexivity/symmetry, `whiskerLeft` `Def5`/`Def7`, `whiskerRight` `Def6`/`Def8`, `horizComp` `Def9`, `areEquivalentCat` `Def10` with reflexivity/symmetry, `isEquivalenceFunctor` `Def11`, `IdMap` `Def12` with specification and uniqueness) and all 49 non-canceled theorems (`th3`–`th51`; Mizar `Th1`–`Th2` canceled) covering functor preservation of invertible morphisms, inverse functors (`th7`–`th14`), category isomorphisms of products (`th15`–`th19`), whiskering and horizontal composition / interchange law (`th20`–`th44`), and equivalence of categories including fullness, faithfulness, and essential surjectivity (`th45`–`th51`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/ISOCAT_1.lean` is empty; `#print axioms` on `th3`, `th13`, `th18`, `th19`, `th36`, `th42`, `th46`, `th51`, `IdMap_spec` reports only `[propext, Classical.choice, Quot.sound]`.

### METRIC_6 — Sequences in Metric Spaces (index 306/368)
- **File:** `MizarCCL/METRIC_6.lean` (1,082 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 7 definitions/redefinitions (`bounded_metric` `Def1`, `isConvergentInMetrSpaceTo` `Def2`, `def3` bounded subset ball characterization, `isBoundedSeq` `Def4`, `containsAlmostAll` `Def5`, `distToPoint` `Def6`, `sequenceOfDist` `Def7`), all 3 cluster registrations (`constant_isConvergent`, `cauchy_isBounded`, `exists_constant_convergent_cauchy_bounded_seq`), and all 29 theorems (`th1`–`th29`) covering the reverse triangle inequality (`th1`), metric characterizations and bounded metric (`th2`–`th6`), boundedness and convergence characterizations via `dist_to_point`, balls, and `Family_open_set` (`th7`–`th20`), limit of `sequence_of_dist` (`th21`), limit uniqueness, constant sequences, subsequences of convergent and Cauchy sequences, Cauchy implies bounded (`th22`–`th28`), and re-centering bounded subsets (`th29`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/METRIC_6.lean` is empty; `#print axioms` on `th1`, `th5`, `th6`, `def3`, `th14`, `th21`, `th24`, `th25`, `th28`, `th29`, `exists_constant_convergent_cauchy_bounded_seq` reports only `[propext, Classical.choice, Quot.sound]`.

### COH_SP — Coherent Space (index 307/368)
- **File:** `MizarCCL/COH_SP.lean` (1,512 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 27 definitions/modes/redefinitions (`isBinaryComplete` `Def1`, `isCoherenceSpace`, `Web` `Def2`, `CohSp` `Def3`, `CSp` `Def4`, `FuncsC` `Def5`, `MapsC` `Def6`, `domC` `Def7`, `codC` `Def8`, `idC` `Def9`, `compC` `Def10`, `CDom` `Def11`, `CCod` `Def12`, `CComp` `Def13`, `CohCat` `Def15`, `Toler` `Def16`, `Toler_on_subsets` `Def17`, `TOL` `Def18`, `TOL_snd_subset`/`TOL_fst_isTolerance`, `FuncsT` `Def19`, `MapsT` `Def20`, `domT` `Def21`, `codT` `Def22`, `idT` `Def23`, `compT` `Def24`, `fDom` `Def25`, `fCod` `Def26`, `fComp` `Def27`, `TolCat` `Def29`; `Def14` and `Def28` canceled in Mizar), all 46 numbered theorems (`th1`–`th25`, `th27`–`th47`; `Th26` canceled in Mizar), both lemmas (`lm1`, `lmX`), and all cluster registrations (non-empty/functional/Coherence_Space/Function-like registrations plus `CohCat_isCategory` and `TolCat_isCategory`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/COH_SP.lean` is empty; `#print axioms` on `th6`, `th12`, `th15`, `th23`, `CohCat_isCategory`, `th45`, `TolCat_isCategory` reports only `[propext, Classical.choice, Quot.sound]`.

### MONOID_1 — Monoid of Multisets and Subsets (index 308/368)
- **File:** `MizarCCL/MONOID_1.lean` (1737 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 9 definitions (`apply3` `Def1`, `funcOp` `Def2`, `funcMagma`/`funcLoopStr` `Def3`, `MultiSet_over` `Def4`, `chiElem` `Def5`, `finiteMultiSet_over` `Def6`, `seqMultiset` `Def7`, `boolOp` `Def8`, `boolMagma`/`boolLoopStr` `Def9`), `isMultiset` mode, all redefinitions and cluster registrations, `lm1`, scheme `sch_NonUniqFuncDEx`, and all 57 theorems (`th1`–`th57`) covering pointwise lifted function monoids `.:(G, A)` (`th2`–`th25`), multisets and finitely-supported multisets `MultiSet_over A` / `finite-MultiSet_over A` with `|.p.|` surjectivity (`th26`–`th43`), and subset monoids `bool G` (`th44`–`th57`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/MONOID_1.lean` is empty; `#print axioms` on `th1`, `th14`, `th23`, `th25`, `th40`, `th43`, `th54`, `th57` reports only `[propext, Classical.choice, Quot.sound]`.

### MSATERM — Terms over Many Sorted Universal Algebra (index 309/368)
- **File:** `MizarCCL/MSATERM.lean` (1,624 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 10 definitions/modes (`Terms` `Def1`, `isTerm`, `isArgumentSeq` `Def2`, `isCTerm`, `isCTermArgumentSeq`, `constTerm` `Def3`, `varTerm` `Def4`, `theSortOf` `Def5`, `isCompoundTerm` `Def6`, `isSetWithCompoundTerm` `Def7`, `isVariablesOf` `Def8` with existence, `isAnEvaluationOf` `Def9`, `evalTerm` `Def10`), all 3 induction schemes (`sch_TermInd`, `sch_CTermInd`, `sch_TermInd2`), `lm1`, cluster registrations/redefinitions (`Terms_nonempty`, `Sym_isNonTerminal`, `isTerm_isFinTree`, `isTerm_isDecoratedTree`, `symTree_isTerm`), and all 43 theorems (`th1`–`th43`) covering term structure and root labels (`th1`–`th10`), sorts of terms and argument sequences (`th11`–`th27`), compound terms and subtrees (`th28`–`th29`), and term evaluation trees and homomorphism evaluation (`th30`–`th43`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/MSATERM.lean` is empty; `#print axioms` on `th1`, `sch_TermInd`, `sch_CTermInd`, `def5`, `th24`, `th29`, `th33`, `th35`, `th36`, `th37`, `th38`, `def10`, `th40`, `th43` reports only `[propext, Classical.choice, Quot.sound]`.

### MSUHOM_1 — The Correspondence Between Homomorphisms of Universal Algebra & Many Sorted Algebra (index 310/368)
- **File:** `MizarCCL/MSUHOM_1.lean` (578 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 3 definitions (`sigLe` `Def1` with reflexivity, `algOver` `Def2` with non-emptiness coherence `algOver_isNonEmpty`, `MSAlgHom` `Def3` with coherence `MSAlgHom_isMSFunOf`) and all 26 theorems (`th1`–`th26`) covering function-restriction and `M#` preliminaries (`th1`–`th4`), sub-signature partial order and algebra restriction (`th5`–`th9`), and the full correspondence between universal algebra and many-sorted algebra homomorphisms, epimorphisms, monomorphisms, isomorphisms, identities, and composition (`th10`–`th26`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/MSUHOM_1.lean` is empty; `#print axioms` on `th4`, `th6`, `algOver`, `th9`, `th15`, `th16`, `th20`, `th21`, `th24`, `th25`, `th26` reports only `[propext, Classical.choice, Quot.sound]`.

### AUTALG_1 — On the Group of Automorphisms of Universal Algebra & Many Sorted Algebra (index 311/368)
- **File:** `MizarCCL/AUTALG_1.lean` (788 lines), imported in `MizarCCL.lean`.
- **Coverage:** all 7 definitions/modes (`UAAut` `Def1`, `UAAutComp` `Def2`, `UAAutGroup` `Def3` with `UAAutGroup_isGroup`, `MSFuncs` `Def4` with `MSFuncs_nonEmpty`, `isMSFunctionSet`, `MSAAut` `Def5`, `MSAAutComp` `Def6`, `MSAAutGroup` `Def7` with `MSAAutGroup_isGroup`), cluster registrations (`msFuncs_diag_isNonEmpty`, `msId_isMSOnto`, `msId_isMSOneToOne`), `lm3`, and all 35 theorems (`th1`–`th35`) covering the automorphism group `UAAutGroup UA` (`th1`–`th9`), many-sorted function spaces and bijections (`th10`–`th20`), the automorphism group `MSAAutGroup U1` (`th21`–`th30`), and the group isomorphism `UAAutGroup UA ≅ MSAAutGroup (MSAlg UA)` (`th31`–`th35`).
- **Verification:** `lake build MizarCCL` passes with zero errors and zero warnings; `rg -n '\b(sorry|admit)\b|^\s*(private\s+)?axiom\b' MizarCCL/AUTALG_1.lean` is empty; `#print axioms` on `UAAutGroup_isGroup`, `th8`, `th9`, `th16`, `th17`, `th19`, `th20`, `MSAAutGroup_isGroup`, `th29`, `th30`, `th33`, `th34`, `th35` reports only `[propext, Classical.choice, Quot.sound]`.
- **312 `CIRCUIT1`** (`MizarCCL/CIRCUIT1.lean`, 1,440 lines): translated `vendor/mml/circuit1.miz` — 7 definitions and 3 modes (`isCircuit`, `SetConstants` `Def1`, `isInputFuncs`, `nthInputValues` `Def2`, `isState`, `dependsOnIn` `Def3`, `size` `Def4`, `depthTree` `Def5`, `depthVertex` `Def6`, `depthCircuit` `Def7`), 19 theorems (`th1`–`th19`), and 2 cluster registrations (`FreeEnv_elem_attrs`, `FreeEnv_sort_isFinite`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **313 `EXTENS_1`** (`MizarCCL/EXTENS_1.lean`, 808 lines): translated `vendor/mml/extens_1.miz` — 1 lemma (`lm1`), 19 theorems (`th1`–`th19`), and 1 cluster registration (`exists_nonEmpty_GeneratorSet`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **314 `GRAPH_2`** (`MizarCCL/GRAPH_2.lean`, 3,573 lines): translated `vendor/mml/graph_2.miz` — 13 definitions (`cut` `Def1`, `glue` `Def2`, `isTwoValued` `Def3`, `isAlternating` `Def4`, `VSet` `Def5`, `isVertexSeqOf` `Def6`, `alternatesVerticesIn` `Def7`, `vertexSeq` `Def8`, `isSimple` `Def9`, `orientedVertexSeq` `Def10`, `minAt` `Def11`, `isNonDecreasingOn` `Def12`, `isSplitAt` `Def13`), 63 theorems (`th1`–`th63`), 8 lemmas (`lm1`–`lm8`), and 5 cluster registrations (`exists_TwoValued_Alternating`, `exists_simple_Chain`, `empty_isPath`, `exists_simple_Path`, `empty_isOriented`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **315 `WEIERSTR`** (`MizarCCL/WEIERSTR.lean`, 1,344 lines): translated `vendor/mml/weierstr.miz` — 10 definitions (`carrierOf` `Def1`, `upperBound` `Def2`, `lowerBound` `Def3`, `distPoint` `Def4`, `distMax` `Def5`, `distMin` `Def6`, `minDistMin` `Def7`, `maxDistMin` `Def8`, `minDistMax` `Def9`, `maxDistMax` `Def10`), 34 theorems (`th1`–`th34`), and 2 lemmas (`lm1`–`lm2`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **316 `COHSP_1`** (`MizarCCL/COHSP_1.lean`, 2943 lines): translated `vendor/mml/cohsp_1.miz` — 25 definitions (`FlatCoh`, `Sub_of_Fin`, `isDirected`, `isFiltered`, `isDUnionClosed`, `includesLatticeOf`, `includesLatticeOf2`, `isUnionDistributive`, `isDUnionDistributive`, `isSubMonotone`, `isCapDistributive`, `isUContinuous`, `isUStable`, `isULinear`, `graph`, `Trace`, `StabCoh`, `LinTrace`, `LinCoh`, `negCoh`, `disjUnion`, `cohMeet`, `cohJoin`, `cohTensor`, plus `Def1` compatibility), 99 theorems (`th1`–`th99`), 7 lemmas (`lm1`–`lm7`), 1 scheme (`sch_MinimalElementwrtIncl`), and all cluster registrations. `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.

- **317 `PUA2MSS1`** (`MizarCCL/PUA2MSS1.lean`, 2,286 lines): translated `vendor/mml/pua2mss1.miz` — 16 definitions/modes (`DenUA`, `isIndexedPartition`, `indexOf` `Def3`, `DomRel` `Def4`, `relStep` `Def5`, `relIter` `Def6`, `LimDomRel` `Def7`, `isPartitableWrt` `Def8`, `isExactlyPartitableWrt` `Def9`, `isAlgebraPartition` `Def10`, `isAlgebraIndexedPartition` `Def11`, `formMorphismBetween` `Def12`, `isRougherThan` `Def13`, `MSSign` `Def14`, `canBeCharacterizedBy3` `Def15`, `canBeCharacterizedBy` `Def16`), 32 theorems (`th1`–`th2`, `th4`–`th33`; `Th3` canceled in MML), 3 lemmas (`lm1`–`lm3`), 4 schemes (`sch_IndRelationEx`, `sch_RelationUniq`, `sch_IndRelationUniq`, `sch_FiniteTransitivity`), and all cluster registrations (`finseq_of_nonEmptyElements_isNonEmpty`, `nonEmptyUAStr_carrier_nonempty`, `isIndexedPartition_nonempty_vals`, `isIndexedPartition_nonempty`, `DomRel_isEquivalenceRelation`, `LimDomRel_isEquivalenceRelation`, `MSSign_nonEmpty_nonVoid`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.

- **318 `ALTCAT_2`** (`MizarCCL/ALTCAT_2.lean`, 1007 lines): translated `vendor/mml/altcat_2.miz` — 15 definitions/modes (`ccSub` `Def1`/`Def2`, `theHomSetsOf` `Def3`, `theCompsOf` `Def4`, `Alter` `Def5`, `isReflexive` `Def6`/`Def7`, `isAssociative_iff` `Def8`, `isWithUnits_iff` `Def9`, `theEmptyCategory` `Def10`, `isSubCatStr` `Def11`, `ObCat` `Def12`, `isFull` `Def13`, `isIdInheriting` `Def14`, `isSubcategory` `Def15`), 34 theorems (`th1`–`th34`), 1 lemma (`lm1`), 3 schemes (`sch_OnSingletons`, `sch_DomOnSingletons`, `sch_ValOnSingletons`), and all cluster registrations (`msEmpty_isFunctionYielding`, `swapDom_isFunctionYielding`, `swapDom_isManySortedSet`, `swapDom_isManySortedFunctionOf`, `msComp_isManySortedSet`, `Alter_isAltCategory`, `exists_nonEmpty_AltGraph`, `withUnits_isReflexive`, `exists_nonEmpty_reflexive_AltCatStr`, `ObCat_transitive_nonEmpty`, `self_isFull`, `ObCat_full_idInheriting`, `full_isTransitive`, `transitive_subCatStr_associative`, `idInheriting_transitive_withUnits`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.

- **319 `CLOSURE1`** (`MizarCCL/CLOSURE1.lean`, 1441 lines): translated `vendor/mml/closure1.miz` — 14 definitions/modes/structures (`isMSSetOp`, `isReflexive` `Def1`, `isMonotonic` `Def2`, `isIdempotent` `Def3`, `isTopological` `Def4`, `MSClosureStr`, `isAdditive` `Def5`, `isAbsolutelyAdditive` `Def6`, `isMultiplicative` `Def7`, `isAbsolutelyMultiplicative` `Def8`, `isProperlyUpperBound` `Def9`, `isProperlyLowerBound` `Def10`, `MSFull` `Def11`, `isMSClosureSystem`, `isMSClosureOperator`, `MSFixPoints` `Def12`, `ClOpToClSys` `Def13`, `ClSysToClOp` `Def14`), 40 theorems (`th1`–`th40`), 2 lemmas (`lm1`–`lm2`), 1 scheme (`sch_MSSUBSET`), and all cluster registrations. `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.

- **320 `MSUALG_6`** (`MizarCCL/MSUALG_6.lean`, 1,792 lines): translated `vendor/mml/msualg_6.miz` — 15 definitions/modes (`isManySortedRelationOf` `Def1`/`Def2`, `isRelationOf` `Def3`, `isElementaryTranslation`, `isTranslation`, `isEndomorphism`, `isMSInvariant` `Def4`, `isMSCompatible` `Def5`, `isMSStable` `Def6`, `msId` `Def7`, `msUnion` `Def8`, `msComp` `Def9`, `InvCl` `Def10`, `StabCl` `Def11`, `EqCl` `Def12`, `CongCl` `Def13`, `isMSConfluence`/`isMSChurchRosser` `Def14`/`Def15`), 54 theorems (`th1`–`th54`), 2 lemmas (`lm1`–`lm2`), 4 schemes (`sch_TranslationInd`, `sch_MSRExistence`, `sch_MSRLambdaU`, `sch_MSRelCl`), and all cluster registrations. `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **321 `MSSCYC_1`** (`MizarCCL/MSSCYC_1.lean`, 1,706 lines): translated `vendor/mml/msscyc_1.miz` — 5 definitions (`def1` edge-vertex membership, `isCyclic` `Def2`, `isDirectedCycleLess`/`isWithDirectedCycle` `Def3`, `isWellFounded` `Def4`, `isFinitelyOperated` `Def5`, plus `isDirected` synonym), 26 theorems (`th2`–`th27`; `Th1` canceled in MML), 1 lemma (`lm1`), and all cluster registrations (`exists_void_Graph`, `exists_finite_simple_connected_nonVoid_Graph`, `exists_directed_nonEmpty_oneToOne_Chain`, `orientedVertexSeq_nonEmpty`, `void_isDirectedCycleLess`, `void_isWellFounded`, `nonWellFounded_nonVoid`, `exists_wellFounded_Graph`, `wellFounded_isDirectedCycleLess`, `exists_nonWellFounded_Graph`, `exists_directedCycleLess_Graph`, `exists_nonEmpty_finiteYielding_GeneratorSet`, `FreeGenAt_isFinite`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **322 `MSUALG_8`** (`MizarCCL/MSUALG_8.lean`, 1263 lines): translated `vendor/mml/msualg_8.miz` — 3 definitions (`CongrCl_elem` `Def1`, `CongrCl_set` `Def2`, `EqRelSet` `Def3`), 20 theorems (`th1`–`th20`), 1 scheme (`sch_NonUniqSeqEx`), and all cluster registrations (`EqRelLatt_isBounded`, `EqRelLatt_isComplete`, `CongrLatt_isMeetAndJoinInheriting`). `lake build MizarCCL` passes with zero warnings, zero `sorry`/`admit`/axioms.
- **323 `FUNCTOR0`** (`MizarCCL/FUNCTOR0.lean`, 2497 lines): Functors between alternative categories (`BimapStr`, `FunctorStr`, `objMap`, `MorphMap`/`morphMap`, `constFunctor`, `inclFunctor`, `idFunctor`, `compFunctor`, `restrictFunctor`, `invFunctor`, `areIsomorphic`, `areAntiIsomorphic`, all 40 definitions, 49 theorems `th1`–`th49`, 1 scheme `sch_ValOnPair`, and all cluster registrations). `lake build MizarCCL` passed with zero errors/warnings; `rg` clean; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
- **324 `FUNCTOR1`** (`MizarCCL/FUNCTOR1.lean`, 968 lines): 4 cluster registrations (`exists_transitive_withUnits_reflexive_AltCatStr`, `exists_nonEmpty_reflexive_SubCatStr`, `restrictFunctor_feasible`, `id_isOnto`), 21 theorems (`th1`–`th21`), and 1 lemma (`lm1`) covering set/inclusion composition, composition of one-to-one/faithful/onto/full/injective/surjective/bijective functors, restriction transitivity, full/faithful pointwise characterizations, and inverse functor identities; zero `sorry`/`admit`/axioms, zero warnings.
- **325 `PRALG_3`** (`MizarCCL/PRALG_3.lean`, 1,283 lines): 5 definitions/modes (`const` `Def1`, `proj` `Def2`, `isMSAlgebraClass` `Def3`, `quotFamily` `Def4`, `prodClass` `Def5`), 3 cluster registrations (`product_isNonEmpty`, `id_isNonEmpty`, `const_product_isFunction`), 1 lemma (`lm1`), and all 30 theorems (`th1`–`th30`) covering products/restrictions/equivalence classes, constants of product algebras, argument tuples, projections and universal property of products (`th29`), and the partition isomorphism theorem `product A ≅ product (product (A / EqR))` (`th30`); zero `sorry`/`admit`/axioms, zero warnings.
- **326 `MSALIMIT`** (`MizarCCL/MSALIMIT.lean`, 717 lines): Translated inverse limits of many-sorted algebras and the set of many-sorted signatures (10 definitions `isOrderedAlgFam` `Def1`, `isBinding` `Def2`, `bind` `Def3`, `isNormalized` `Def4`, `Normalized` `Def5`, `InvLim` `Def6`, `isMSSMembered` `Def7`, `TrivialMSSign` `Def8`, `MSS_set` `Def9`, `MSS_morph` `Def10`; 6 cluster registrations; 2 lemmas `lm1`–`lm2`; 6 theorems `th1`–`th6`). Verified with `lake build MizarCCL` (0 errors, 0 warnings), zero `sorry`/`admit`/custom `axiom`, and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
- **327 `MSUALG_9`** (`MizarCCL/MSUALG_9.lean`, 1313 lines): Translated trivial many-sorted algebras and many-sorted congruences (2 definitions `Mpr1` `Def1`, `Mpr2` `Def2`; 9 cluster registrations; 1 lemma `lm1`; 36 theorems `th1`–`th36`, including `Reverse X` injectivity `th11`, `Mpr1`/`Mpr2` surjectivity and pointwise pairing `th20`–`th23`, trivial algebra isomorphism `th24`–`th26`, congruence family meets `th28`, quotient natural-homomorphism properties `th29`–`th35`, and the homomorphism factorization theorem `th36`). Verified with `lake build MizarCCL` (0 errors, 0 warnings), zero `sorry`/`admit`/custom `axiom`, and `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
- **328 `INSTALG1`** (`MizarCCL/INSTALG1.lean`, 1,760 lines): 5 definitions/modes (`isFeasible` `Def1`, `isSubsignatureOf` `Def2`, `reduct` `Def3`, `subReduct` `Def4`, `hom` `Def5`), 10 cluster registrations, 1 lemma (`lm1`), 1 scheme (`sch_GenFuncEx`), and all 44 theorems (`th1`–`th44`) covering feasible signatures, subsignatures, algebra reducts, translation chains under reducts, and the free-algebra translation homomorphism `hom(f, g, X, S1, S2)` (monomorphism, identity, and functoriality); zero `sorry`/`admit`/axioms, zero warnings.
- **329 `WAYBEL10`** (`MizarCCL/WAYBEL10.lean`, 1448 lines): 8 definitions/modes (`ClOpers` `Def1`, `Sub` `Def2`, `isSystem` / `isClosureSystem`, `ClosureSystems` `Def3`, `ClImageMap` `Def4`, `closureOp` `Def5`, `DsupClOpers` `Def6`, `Subalgebras` `Def7`), 17 cluster registrations, 4 schemes (`sch_SubrelstrEx`, `sch_RelstrEq`, `sch_SubrelstrEq1`, `sch_SubrelstrEq2`), and all 29 theorems (`th1`–`th29`) covering the complete lattice `Sub L`, closure operators vs. closure systems (`ClOpers L ≅ (ClosureSystems L) opp`), and directed-sups-preserving closure operators vs. subalgebras (`DsupClOpers L ≅ (Subalgebras L) opp`); zero `sorry`/`admit`/axioms, zero warnings.
- **330 `ALTCAT_3`** (`MizarCCL/ALTCAT_3.lean`, 760 lines): 12 definitions (`isLeftInverseOf` `Def1`, `isRetraction` `Def2`, `isCoretraction` `Def3`, `inv` `Def4`, `isIso` `Def5`, `areIso` `Def6`, `isMono` `Def7`, `isEpi` `Def8`, `isInitial` `Def9`, `isTerminal` `Def10`, `isZeroObj` `Def11`, `isZeroMorph` `Def12`), 7 cluster registrations, 1 lemma (`lm1`), and all 30 theorems (`th1`–`th30`) covering inverses, retractions, coretractions, isomorphisms, mono/epi characterizations in `EnsCat`, groupoid criterion (`th24`), and initial/terminal/zero objects and zero morphisms; zero `sorry`/`admit`/axioms, zero warnings.

- **331 `WAYBEL13`** (`MizarCCL/WAYBEL13.lean`, 1,541 lines): Complete faithful translation of `vendor/mml/waybel13.miz` (Algebraic and Arithmetic Lattices) — 0 new definitions, 2 cluster registrations (`exists_principal_ideal`, `isomorphic_infs_sups_preserving`), 5 lemmas (`lm1`–`lm5`), and all 35 theorems (`th1`–`th35`, including Proposition 4.12, Corollary 4.13, Proposition 4.14 on products of algebraic lattices, isomorphism invariance of `≪`/compactness/up-completeness/axiom K/algebraicity, `SupMap` preservation, and Theorem 4.15). Zero `sorry`/`admit`/custom `axiom`, zero linter warnings, `lake build MizarCCL` passes.

- **332 `EQUATION`** (`MizarCCL/EQUATION.lean`, 1,923 lines): 8 definitions/modes (`msInvImage`, `SuperAlgebraSet`, `TermAlg`, `Equations`, `isEqualSet`, `eqPair`, `satisfiesEq`, `satisfiesEqSet`), 7 cluster registrations, 1 lemma (`lm1`), and 38 theorems (`th1`–`th38`) covering many-sorted inverse images, superalgebra sets, free and finitely-generated subalgebras, Birkhoff's subdirect representation of algebras from finitely-generated subalgebras (`th27`), term algebras, equations, and HSP preservation (subalgebras, isomorphisms, quotients, direct products).

- **333 `FUNCTOR2`** (`MizarCCL/FUNCTOR2.lean`, 754 lines): 11 definitions/modes (`Def1`–`Def11`: `isTransformableTo`, `isTransformation`, `idt`, `app`, `transComp`, `isNaturallyTransformableTo`, `isNaturalTransformation`, `def8`, `msFuncsSet`, `Funct`, `Functors`), 3 cluster registrations, 2 lemmas (`lm1`–`lm2`), and 11 theorems (`th1`–`th11`) covering transformations, natural transformations, many-sorted function sets, and the functor category `Functors(A, B)`.
- **334 `ALTCAT_4`** (`MizarCCL/ALTCAT_4.lean`, 1,448 lines): Full translation of `vendor/mml/altcat_4.miz` — 5 definitions (`AllMono`, `AllEpi`, `AllRetr`, `AllCoretr`, `AllIso`), 9 cluster registrations, and 59 theorems (`th1`–`th59`) covering functor/hom-set preliminaries, initial/terminal/zero objects, covariant/contravariant functor preservation of special morphisms, and wide subcategories of monomorphisms, epimorphisms, retractions, coretractions, and isomorphisms. Verified clean (`lake build MizarCCL`, zero warnings, zero `sorry`/`admit`/`axiom`).
- **335 `WAYBEL15`** (`MizarCCL/WAYBEL15.lean`, 1,631 lines): Full translation of `vendor/mml/waybel15.miz` — 2 definitions (`isAtom`, `ATOM`), 2 cluster registrations (`BoolePoset_isArithmetic`, `atom_isCoPrime`), 6 lemmas (`lm1`–`lm6`), and 32 theorems (`th1`–`th32`) covering Galois connections, directed-sups-preserving projections/kernels (Theorems 2.10, 2.14, 4.16), atomic elements, and the Boolean lattice characterization (Theorem 4.18). Verified clean (`lake build MizarCCL`, zero warnings, zero `sorry`/`admit`/`axiom`).
- **336 `FUNCTOR3`** (`MizarCCL/FUNCTOR3.lean`, 1,995 lines): Full translation of `vendor/mml/functor3.miz` — 6 definitions/modes (`whiskerLeft` `Def1`, `whiskerRight` `Def2`, `horizComp` `Def3`, `areNaturallyEquivalent` `Def4`, `isNaturalEquivalence` `Def5`, `invNatEquiv` `Def6`), 8 cluster registrations, 2 lemmas (`lm1`–`lm2`), and 43 theorems (`th1`–`th43`) covering functor composition, whiskering, horizontal composition, interchange law, and natural equivalences. Verified clean (`lake build MizarCCL`, zero warnings, zero `sorry`/`admit`/`axiom`).
- **337 `WAYBEL16`** (`MizarCCL/WAYBEL16.lean`, 997 lines): Full translation of `vendor/mml/waybel16.miz` — 4 definitions/modes (`isCLHomomorphism` `Def1`, `isFGSet` `Def2`, `isCompletelyIrreducible` `Def3`, `Irr` `Def4`), 2 cluster registrations (`Filt_nonempty`, `InclPoset_Filt_complete`), and 36 theorems (`th1`–`th36`) covering free generation sets, completeness of `InclPoset (Filt L)`, completely-irreducible elements (Theorem 4.19, Remark 4.20, Proposition 4.21, Theorems 4.22–4.23, Corollary 4.24). Verified clean (`lake build MizarCCL`, zero warnings, zero `sorry`/`admit`/`axiom`).

### WAYBEL17 — Scott-Continuous Functions (338/368)
- **File**: `MizarCCL/WAYBEL17.lean` (1,793 lines)
- **Coverage**: 4 definitions (`altSeq` `Def1`, `SCMaps` `Def2`, `NetStrPair` `Def3`, `NetStrSubset` `Def4`), 3 schemes (`sch_FuncFraenkelS`, `sch_FuncFraenkelSL`, `sch_NetFraenkelS`), 19 lemmas (`lm1`–`lm19`), 29 theorems (`th1`–`th29`), and all cluster registrations (Gierz et al. II-2 Proposition 2.1: equivalence of continuity, `lim_inf` preservation, directed-suprema preservation, way-below and compact-below characterizations for continuous and algebraic complete Scott TopLattices).
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### YELLOW10 — Product of Relational Structures (339/368)
- **File**: `MizarCCL/YELLOW10.lean` (2,254 lines)
- **Coverage**: 1 redefined predicate symmetry (`isComplementOf_symm`), 13 cluster registrations (`prodRelStr_upperBounded`, `prodRelStr_lowerBounded`, `empty_isOpen`, `relStr_meetComplete`, `prodRelStr_meetComplete`, `prodRelStr_complemented`, `prodRelStr_distributive`, `prodRelStr_satisfying_MC`, `prodRelStr_satisfying_axiom_of_approximation`, `prodRelStr_continuous`, `prodRelStr_satisfying_axiom_K`, `prodRelStr_algebraic`, `prodRelStr_arithmetic`), and 70 theorems (`th1`–`th70`) covering bounds, suprema/infima, meets/joins, complements, way-below/compact elements, arrows, Scott-open/inaccessible/directly-closed/property(S) subsets, and preservation/reflection of meet-completeness, complementedness, distributivity, meet-continuity, continuity, algebraicity, and arithmeticity in products `[:S, T:]`.
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### WAYBEL18 — Injective Spaces (340/368)
- **File**: `MizarCCL/WAYBEL18.lean` (2,284 lines)
- **Coverage**: 9 definitions (`Def1`–`Def9`: `isTopStructYielding`, `productPrebasis`, `productTop`, `projTop`, `isInjective`, `Image`, `corestr`, `isRetractOf`, `Sierpinski_Space`), 1 lemma (`lm1`), cluster registrations (non-empty/TopSpace/T0/injective product, Sierpiński space, constant family), and 19 theorems (`th1`–`th19`) covering Tychonoff product topology, projections, Sierpiński space injectivity, Scott topology on $2^I$, $T_0$ embedding into $2^I$, and characterization of injective $T_0$ spaces as retracts of powers of Sierpiński space.
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### FRECHET — First-countable, Sequential, and Fréchet Spaces (341/368)
- **File**: `MizarCCL/FRECHET.lean` (1,806 lines)
- **Coverage**: 8 definitions (`Def1`–`Def8`: `Balls`, `isFirstCountable`, `isConvergentTo`, `isConvergent`, `Lim`, `isFrechet`, `isSequential`, `REAL_Q`), 3 lemmas (`lm1`–`lm3`), cluster registrations (non-empty local basis, `Balls` open local basis & countable, `R^1` first-countable, first-countable → Fréchet → sequential, `REAL?` non-empty `TopSpace`), and all 36 theorems (`th1`–`th36`) including `REAL?` is Fréchet (`th33`) but not first-countable (`th32`).
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### WAYBEL19 — The Lawson Topology (342/368)
- **File**: `MizarCCL/WAYBEL19.lean` (2,205 lines)
- **Coverage**: 5 definitions/modes (`Def1`–`Def4`: `isLower`, `omega`, `isLawson`, `lambda`, plus mode `isTopPoset`), 1 scheme (`sch_TopInd`), 4 lemmas (`lm1`–`lm4`), 9 cluster registrations (trivial reflexive → lower, lower TopPoset → `T_0`, TopAugmentation preserves lower-bounded and continuous, existence of Lawson/Scott complete TopLattices, Theorem III-1.9 Lawson → `T_1` compact, Theorem III-1.10 Lawson → Hausdorff on continuous complete TopLattices), and all 43 theorems (`th1`–`th43`).
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### WAYBEL20 — Kernel Projections and Quotient Lattices (343/368)
- **File**: `MizarCCL/WAYBEL20.lean` (2,241 lines)
- **Coverage**: 5 definitions (`Def1`–`Def5`: `EqRel`, `isCLCongruence`, `kernel_op`, `kernel_congruence`, `quotient` / `L ./. R`), 1 cluster registration (`reg_exists_dsp_kernel`), and all 44 theorems (`th1`–`th44`) covering product-function preservation of infs/sups/directed-sups, lattice products (Theorem 2.7(i): continuous complete lattice products are continuous), `CLHomomorphism` kernels, Theorem 2.11 equivalence of `CLCongruence` / quotient `CLHomomorphism` / directed-sups-preserving kernels, Corollary 2.13–Theorem 2.14 bijection, and Proposition 2.15 (`Image p` of an infs-preserving projection is a continuous infs-inheriting lattice).
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### WAYBEL21 — Lawson Topology in Continuous Lattices (344/368)
- **File**: `MizarCCL/WAYBEL21.lean` (2,559 lines)
- **Coverage**: 4 definitions/modes (`Def1`–`Def4`: `isSemilatticeHomomorphism`, `def2` / `opp+id` mode, `isEmbedding`, `isLimInfsPreserving`), 9 cluster registrations (existence of `SemilatticeHomomorphism`, meet-preserving → monotone, `SemilatticeHomomorphism` → meet-preserving, complete `CLSubFrame` existence, singleton `opp+id`, monotone/antitone net existence, `opp+id` antitone, `f * N` antitone, embedding existence), and all 54 theorems (`th1`–`th54`) covering meet/infs-preserving maps, `CLSubFrame`s, net limits under continuous maps, `lim_inf` of `opp+id` and `Net-Str D`, subnets/cofinal embeddings, Lawson-continuity equivalences (Theorem 1.8: continuous ⇔ infs- & directed-sups-preserving ⇔ `lim_infs`-preserving), and closed subalgebras in continuous Lawson lattices (Theorem 1.11).
- **Verification**: `lake build MizarCCL` passes with zero warnings/errors; zero `sorry`/`admit`/`axiom`; `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` only.

### Article 345/368: WAYBEL22
- Translated `vendor/mml/waybel22.miz` into `MizarCCL/WAYBEL22.lean` (1,427 lines).
- Coverage: 2 lemmas (`lm1`–`lm2`), 3 definitions (`isFreeGenSetOf`, `FixedUltraFilters`, `extensionToHom`), 4 cluster registrations (`InclPoset (Filt L)` continuous, elements non-empty, `extensionToHom` directed-sups-preserving and infs-preserving via `WAYBEL_5.lm8`), and all 18 theorems (`th1`–`th18`, including the Representation Theorem for Free Continuous Lattices).
- Verified: `lake build MizarCCL` passes with zero warnings/errors; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### Article 346/368: WAYBEL23
- Translated `vendor/mml/waybel23.miz` into `MizarCCL/WAYBEL23.lean` (2,497 lines).
- Coverage: 12 definitions (`Def1`–`Def12`: `isMeetClosed`, `isJoinClosed`, `isInfsClosed`, `isSupsClosed`, `weight`, `isSecondCountable`, `isCLBasis`, `isWithBottom`, `isWithTop`, `supMap`, `idsMap`, `baseMapFn`), 5 lemmas (`lm1`–`lm5`), cluster registrations (infs/sups/meet/join-closed, filtered/directed, with_bottom/top non-empty, `CLbasis` existence/non-empty, `subrelstr` poset/infima/suprema, monotone/infs-/sups-preserving ideal maps), and all 75 theorems (`union_Ids_subset`, `th1`–`th74`, including Propositions 4.2, 4.3, and 4.4 on bases of continuous lattices and topological weight).
- Verified: `lake build MizarCCL` passes with zero warnings/errors; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### Article 347/368: YELLOW15
- Translated `vendor/mml/yellow15.miz` into `MizarCCL/YELLOW15.lean` (1004 lines).
- Coverage: 1 scheme (`sch_SeqLambda1C`), 3 definitions (`Def1`–`Def3`: `MergeSequence`, `Components`, `isInGeneralPosition`), 3 cluster registrations (`reg_finseq_boolean_valued`, `reg_Components_finite`, `reg_carrier_closed_bounded`), and all 28 non-canceled theorems (`th4`–`th31`, `Th1`–`Th3` canceled in MML) covering merge sequences, topological components, general position partitions, `card B = card (finsups L B)` for infinite `B`, `card T.carrier ≤ card T.topology` for `T_0` spaces, and finite/infinite basis characterizations.
- Verified: `lake build MizarCCL` passes with zero warnings/errors; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### Article 348/368: YELLOW18
- Translated `vendor/mml/yellow18.miz` into `MizarCCL/YELLOW18.lean` (3,620 lines).
- Coverage: 1 lemma (`lm1`), 23 schemes (`sch_AltCatStrLambda` through `sch_NonUniqMSFunctionEx`), 9 definitions (`areEquivalent`, `areOpposite`, `areDual`, `isParaFunctional`, `isSetIdInheriting`, `isConcrete`, `concretizedMorphPred`, `Concretized`, `Concretization`), 11 cluster registrations, and all 46 theorems (`th1`–`th46`, including the Representation Theorem for Concrete Categories `th46`).
- Verified: `lake build MizarCCL` passes with zero warnings/errors; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

### Article 349/368: YELLOW20
- Translated `vendor/mml/yellow20.miz` into `MizarCCL/YELLOW20.lean` (2,284 lines).
- Coverage: 8 definitions/redefinitions (`haveTheSameComposition`, `IntersectFunc`, `IntersectCat`, `def4_incl_functor`, `def5_restrict_covariant`, `def6_restrict_contravariant`, `areIsomorphicUnder`, `areAntiIsomorphicUnder`), 3 schemes (`sch_SubcategoryUniq`, `sch_FullSubcategoryEx`, `sch_FullSubcategoryUniq`), 3 cluster registrations (`reg_apply2_isFunction`, `reg_incl_idPreserving_compPreserving`, `reg_incl_Covariant`), and all 57 theorems (`th1`–`th57`) covering reverse functors, intersection of categories, subcategories, inclusion/restriction functors, and (anti-)isomorphisms under arbitrary functors.
- Verified: `lake build MizarCCL` passes with zero warnings/errors; `#print axioms` uses only `[propext, Classical.choice, Quot.sound]`.

- **350. `FRECHET2`** (`MizarCCL/FRECHET2.lean`, 1790 lines): Full 1-to-1 translation of `vendor/mml/frechet2.miz` ("The Sequential Closure Operator In Sequential and Frechet Spaces") — 5 lemmas (`lm1`–`lm5`), 3 definitions (`Cl_Seq`, `lim`, `isClusterPointOf`), 2 schemes (`sch_PermSeq`, `sch_PermSeq2`), and all 45 theorems (`th1`–`th45`). `lake build MizarCCL` passes with 0 warnings/errors and axioms `[propext, Classical.choice, Quot.sound]` only.

- **351. `WAYBEL24`** (`MizarCCL/WAYBEL24.lean`, 1,654 lines): Full 1-to-1 translation of `vendor/mml/waybel24.miz` ("Scott-Continuous Functions, Part II") — 3 definitions (`Proj1`, `Proj2`, `ContMaps`), 2 schemes (`sch_ImageFraenkel`, `sch_Fraenkel6A`), 1 lemma (`lm1`), 15 cluster registrations, and all 38 theorems (`th1`–`th38`, including Lemma 2.9 on separate vs. joint Scott continuity, Lemma 2.4 `ContMaps` sups-inheriting & complete, and `SCMaps = ContMaps`). `lake build MizarCCL` passes with 0 warnings/errors and axioms `[propext, Classical.choice, Quot.sound]` only.

- **352. `YELLOW14`** (`MizarCCL/YELLOW14.lean`, 1,045 lines): Full 1-to-1 translation of `vendor/mml/yellow14.miz` ("Some Properties of Isomorphism between Relational Structures. On the Product of Topological Spaces") — 4 definitions/redefinitions (`def1_redef`, `isFunctionYieldingNet`, `def3_redef`, `def4_redef`), 14 cluster registrations, and all 38 theorems (`th1`–`th38`, including isomorphism invariance of `with_infima`/`with_suprema`/`bounded`/`ex_sup_of`/`ex_inf_of`, product closure `Cl {y}` and `pi(Cl {x}, i) = Cl {x.i}`, retract/homeomorphism lemmas, and Tychonoff products of `T_0` and `T_1` spaces). `lake build MizarCCL` passes with 0 warnings/errors and axioms `[propext, Classical.choice, Quot.sound]` only.
- **353/368 `WAYBEL25`** ("Injective Spaces, Part II"): `MizarCCL/WAYBEL25.lean` (2,328 lines) — 4 definitions/redefinitions (`def1_redef`, `Omega`, `commuteNet`, `isMonotoneConvergence`), 7 lemmas (`lm1`–`lm7`), 13 cluster registrations, and all 43 theorems (`th1`–`th43`). Verified clean: `lake build MizarCCL` 0 warnings/errors, `#print axioms` only `[propext, Classical.choice, Quot.sound]`.

- **354/368 `YELLOW16`** (`MizarCCL/YELLOW16.lean`, 2,109 lines): "Retracts and Inheritance" — 7 definitions (`isRetractionOf`, `isUPSRetractionOf`, `isRetractOf`, `isUPSRetractOf`, `isPosetYielding`, `inheritsSupOf`, `inheritsInfOf`), 4 schemes (`sch_ProductSupsInheriting`, `sch_PowerSupsInheriting`, `sch_ProductInfsInheriting`, `sch_PowerInfsInheriting`), 2 lemmas (`lm1`–`lm2`), 16 cluster registrations, 56 theorems (`th2`–`th57`; `Th1` canceled in MML). Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **355/368 WAYBEL26** (MizarCCL/WAYBEL26.lean, 2,228 lines): Full 1-to-1 translation of vendor/mml/waybel26.miz ("Continuous Lattices between T0 Spaces") — 5 definitions/redefinitions, 2 synonyms, 1 lemma, 9 cluster registrations, 45 theorems (th1–th45). Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **356/368 WAYBEL27** (MizarCCL/WAYBEL27.lean, 2,517 lines): Full 1-to-1 translation of vendor/mml/waybel27.miz ("Function Spaces in the Category of Directed Suprema Preserving Maps") — 5 definitions, 2 redefinitions, 1 lemma, 12 cluster registrations, and 47 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **357/368 WAYBEL28** (MizarCCL/WAYBEL28.lean, 714 lines): Full 1-to-1 translation of vendor/mml/waybel28.miz ("Lim-inf Convergence") — 4 definitions, 1 redefinition, 4 cluster registrations, and 30 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **358/368 WAYBEL29** (MizarCCL/WAYBEL29.lean, 2,477 lines): Full 1-to-1 translation of vendor/mml/waybel29.miz ("The Characterization of Continuity of Topologies") — 5 definitions, 11 lemmas, 14 cluster registrations, and 33 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **359/368 WAYBEL30** (MizarCCL/WAYBEL30.lean, 1,836 lines): Full 1-to-1 translation of vendor/mml/waybel30.miz ("Meet Continuous Lattices Revisited") — 4 definitions, 1 scheme, 3 lemmas, 24 cluster registrations, and 40 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **360/368 WAYBEL31** (MizarCCL/WAYBEL31.lean, 1,331 lines): Full 1-to-1 translation of vendor/mml/waybel31.miz ("Weights of Continuous Lattices") — 2 definitions, 2 schemes, 3 lemmas, 4 cluster registrations, and 29 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **361/368 LATTICE7** (MizarCCL/LATTICE7.lean, 879 lines): Full 1-to-1 translation of vendor/mml/lattice7.miz ("Representation Theorem For Finite Distributive Lattices") — 8 definitions, redefinitions, or modes, 1 scheme, 3 lemmas, 4 cluster registrations, and 16 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **362/368 YELLOW17** (MizarCCL/YELLOW17.lean, 534 lines): Full 1-to-1 translation of vendor/mml/yellow17.miz ("The Tichonov Theorem") — 1 scheme, 1 lemma, and 23 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **363/368 WAYBEL32** (MizarCCL/WAYBEL32.lean, 1,195 lines): Full 1-to-1 translation of vendor/mml/waybel32.miz ("On the Order-consistent Topology of Complete and Uncomplete Lattices") — 4 definitions, 16 cluster registrations, and 29 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **364/368 YELLOW19** (MizarCCL/YELLOW19.lean, 1,250 lines): Full 1-to-1 translation of vendor/mml/yellow19.miz ("On the characterizations of compactness") — 5 definitions, 2 lemmas, 9 cluster registrations, and 36 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **365/368 WAYBEL33** (MizarCCL/WAYBEL33.lean, 984 lines): Full 1-to-1 translation of vendor/mml/waybel33.miz ("Compactness of Lim-inf Topology") — 3 definitions, 4 lemmas, 7 cluster registrations, and 27 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **366/368 YELLOW21** (MizarCCL/YELLOW21.lean, 1,548 lines): Full 1-to-1 translation of vendor/mml/yellow21.miz ("Categorial Background for Duality Theory") — 11 definitions, 2 redefinitions, 2 synonyms, 10 schemes, 1 lemma, 24 cluster registrations, and 19 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **367/368 WAYBEL34** (MizarCCL/WAYBEL34.lean, 2,690 lines): Full 1-to-1 translation of vendor/mml/waybel34.miz ("Duality Based on Galois Connection. Part I") — 18 definitions, 1 redefinition, 4 lemmas, 28 cluster registrations, and 67 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **368/368 WAYBEL35** (MizarCCL/WAYBEL35.lean, 1,006 lines): Full 1-to-1 translation of vendor/mml/waybel35.miz ("Morphisms Into Chains, Part I") — 10 definitions, 2 redefinitions, 1 synonym, 2 lemmas, 14 cluster registrations, and 26 theorems. Builds cleanly with 0 warnings, 0 sorry/admit/axiom.

- **Capstone pyramid (`MizarCCL/Capstone/`)**: Added 3-level capstone pyramid (`Articles1.lean`–`Articles4.lean`, `Families.lean`, `Domains.lean`) bundling all 10,494 effective frontier leaves into 368 per-article capstones, 176 family capstones, and 15 domain capstones (201 lines, 14,116 bytes) transitively reaching all 27,050 public theorems; imported in `MizarCCL.lean`. Builds cleanly with 0 warnings, 0 sorry/admit/axiom, axioms `[propext, Classical.choice, Quot.sound]` only.

- **Formalization report**: Added *Translation of Mizar CCL and its support to Lean 4* (`MizarCCL.pdf`, 56 pages), separating the foundations and support layer from the Compendium core, with paired Mizar and Lean links, four figures, and 379 bibliography entries. Sources and catalog: `report/`. Rebuild with `python3 scripts/analyze_mizarccl.py`, `python3 scripts/report_figures.py`, `python3 scripts/build_report.py`, and `python3 scripts/build_hexagon.py --verify`. The flat `mizarccl-hexagon.zip` compiles standalone with pdfLaTeX and BibTeX.

- **2026-12-30, Lean upgrade for Palomar**: Upgraded Lean from v4.33.0 to v4.37.1, the newest toolchain among the catskillsresearch repositories (from `lambda-rho-circ`), because Palomar requires at least v4.35.0-rc2. MizarCCL still has no Lake dependencies. Replaced 2,533 uses of deprecated conditional lemmas (`if_pos`, `if_neg`, `dif_pos`, `dif_neg`) with `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, and `dite_eq_right`, and replaced one deprecated `rwa` in `MizarCCL/SPPOL_2.lean`. Theorem statements are unchanged. `lake build` completes 763/763 jobs; the only warnings are the expected placeholders in `Challenge.lean`. The 15 top-level capstones and all compared theorems use only the standard axioms.
  CI now pins `catskillsresearch/palomar-preflight` at `cd89b1336ad1f189f44dd6facd2634ce8a9a4447`, which runs the toolchain's `lake comparator`; the previous pin required a `lean4export` release tag that does not exist for v4.37.1. The new Comparator requires every `definition_names` entry to be a `sorry` placeholder, so `TARSKI.subset` (still fully defined in `Challenge.lean`) was removed from that list and is compared exactly, and the two `XBOOLE_0` instances in `Challenge.lean` are now `sorry` placeholders. The same 15 theorems are compared. Mechanical preflight passed, and Lean, nanoda, and con-ron accepted the solution. Locally, bubblewrap cannot start the Comparator sandbox, so the local run used the toolkit's unsandboxed fallback. Rebuilt `MizarCCL.pdf` (56 pages) and `mizarccl-hexagon.zip`. The next step requested by Lars is to expand the Palomar Challenge to cover the entire library.

- **2026-12-30, curated Palomar Challenge**: Replaced the interim TARSKI scaffold and PalomarExperiment in `Challenge.lean`, `Solution.lean`, and `comparator.json` with eight continuous-lattice theorems: `WAYBEL29.reg_Omega_injective_Scott`, `WAYBEL29.reg_Scott_injective_T0`, `WAYBEL25.th38`, `WAYBEL14.th32`, `WAYBEL19.Lawson_isHausdorff`, `WAYBEL27.th43`, `WAYBEL_4.th52`, and `WAYBEL15.th29`. This is a curated sample because Palomar requires a standalone Challenge under 1,000 lines and 100 KiB. `Challenge.lean` has 961 lines and 57,085 bytes, imports only Lean core, and defines every definition concretely. The eight proofs reach 1,547 of 27,050 user-declared public theorems (5.72%); the 15 domain capstones still cover all 27,050 in the library build.
  Compendium references were checked against the vendored Mizar sources and comments; unverified references were removed or generalized, and the two directions of Theorem 3.8 were assigned to the matching theorems. The Comparator configuration lists 20 additional supporting theorems because their statements are compared while their proof bodies are omitted from Challenge.
  `Solution.lean` aligns the elaborator reducibility annotation of the two `match_3` auxiliaries with Challenge, preserving their kernel definitions, so that the preflight pretty-print comparison also passes. The library itself is unchanged.
  Updated `formalization.yaml` (valid against the saved schemas), README, `lakefile.toml`, the report generator, `MizarCCL.pdf`, and `mizarccl-hexagon.zip`. CI now runs `python3 scripts/audit_capstones.py`, which builds `MizarCCL.Capstone.Domains` and checks all 15 capstones for permitted axioms.
  All mechanical Palomar preflight phases passed, including the declaration-closure comparison, Lean, nanoda, and con-ron, and the axiom audit. Local Comparator ran without the bubblewrap sandbox because the box cannot create `/run/user`; this local run used a scratch copy of the pinned toolkit whose sandbox probe also checks that path.

- **2026-12-30, cleanup before Palomar submission**: `scripts/AuditCapstones.lean` now uses the Lean module system; all 379 tracked Lean files have a `module` header. Rewrote `TARSKI.unionPre` and `ZFMISC_1.boolPre` in both the library and Challenge using `PreSet.idx` and `PreSet.fam`, preserving their meaning. Removed the hand-written `match_3` auxiliaries from Challenge and the reducibility override from Solution. All 28 Challenge placeholders now use `:= by sorry`. README gives a plain-language account of each of the 20 supporting theorems, matching their updated Challenge docstrings. `status.main_results` remains the eight headline theorems: Palomar requires a plain-language account of every compared theorem, while the additional requirement to list every compared theorem as a main result comes only from the local editorial precheck.
  `Challenge.lean`: 951 lines, 57,341 bytes. Full library build, capstone axiom audit, and all mechanical Palomar preflight phases passed.

- **2026-12-30, old writeup PDFs**: Removed the superseded YELLOW_17 writeup PDFs `arxiv.pdf` and `view.pdf`, which were identical copies. The current writeup is `MizarCCL.pdf`, built by `python3 scripts/build_report.py`; `python3 scripts/build_hexagon.py --verify` builds and checks `mizarccl-hexagon.zip`. The old arXiv source and build scripts were retained.
