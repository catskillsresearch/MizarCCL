# Tarski–Grothendieck Set Theory (Mizar TARSKI)

---

## Abstract

This note is the write-up of a Lean 4 translation of Andrzej Trybulec,
*Tarski Grothendieck Set Theory* (Mizar article `TARSKI`, received
1 January 1989). The source file is `vendor/mml/tarski.miz` from
the [Mizar Mathematical Library](https://github.com/MizarSystem/MML.git)
at revision `047822c4d814630b28eec8ca6b455e9eb912d5ff`. The article
is the axiomatic root of the MML: extensionality, singleton and
unordered pair, inclusion, union, regularity, the Fraenkel scheme,
the Kuratowski pair, equipotence, and the Tarski–Grothendieck
universe axiom. The Lean development defines a model (`TarskiSet`)
and proves the ordinary TARSKI statements plus an explicitly weakened
universe-polymorphic form of `TARSKI:3`; it is sorry-free. The
library-level laws `ulift_eq_iff` and `ulift_mem_iff` characterize the
cross-universe lift as an equality-reflecting, membership-preserving
embedding. The library audits to
`{propext, Classical.choice, Quot.sound}`.

This note describes the earlier TARSKI stage of the project. The
current Palomar Challenge compares a curated sample of eight
continuous-lattice theorems from the completed 368-article
YELLOW*/WAYBEL* closure, together with 20 foundational supporting
theorems. It does not compare the adapted `TARSKI:3` statement or the
lift laws, which remain library-level results.

---

## 1. Introduction

`TARSKI` is the first article of the Mizar Mathematical Library and
the first item of the MizarCCL translation queue (368 used articles
in the YELLOW* / WAYBEL* environ closure). Mizar treats `set` as an
untyped sort with a primitive membership predicate `in`. This
package does **not** post `axiom set` and does **not** use `set` as
a synonym for `Type`. The carrier is a defined type `TarskiSet.{u}`:
Aczel pre-sets indexed by `Type u`, quotiented by extensional
equivalence. Membership is defined.

The compared claim is a machine-checked Lean rendering of the
Mizar-labelled items `TARSKI:1`–`TARSKI:3`, `TARSKI:def 1`–`def 6`,
and `TARSKI:sch 1`, together with two Lean-specific audit laws for
the universe lift. `TARSKI:3` is universe-polymorphic: the collection
of all `TarskiSet.{u}` lives in `TarskiSet.{u+1}`. The library-level laws
`ulift_eq_iff` and `ulift_mem_iff` rule out a constant or unspecified
map: lifting reflects equality and preserves and reflects membership.
Mizar’s power-set witness (iii) and inaccessibility clause (iv) are
not theorems of `Type u` and are **not** posted as a Lean `axiom`.
Downstream theorems whose Mizar proofs need those clauses use
alternate arguments and must document the variation (example:
`WELLORD2.th17`).

The Mizar source is vendored from
[`MizarSystem/MML`](https://github.com/MizarSystem/MML.git)
as `vendor/mml/tarski.miz` (AMU dual license). The repository
snapshot is released under GPL-3.0. Pin:
`vendor/MML_PIN` = `047822c4d814630b28eec8ca6b455e9eb912d5ff`. The
vendored `.miz` files are offered by the Association of Mizar Users
under GPL-3.0-or-later or CC-BY-SA-3.0, and the whole repository,
including the Lean translation and package files, is released under
GPL-3.0, which is GPL version 3.

## 2. Representation

A pre-set is a family of pre-sets indexed by a `Type u`. Two
pre-sets are equivalent when their families are mutually dense under
that relation. `TarskiSet.{u}` is the quotient. Lean notation
`x ∈ X` is Mizar `x in X`. Inclusion `X ⊆ Y` is Mizar `X c= Y`.
The constructors `{y}`, `{y,z}`, `union X`, and `[x,y]` are
definitions on the quotient (singleton, unordered pair, union,
Kuratowski pair). The recursively defined lift `ulift` embeds
`TarskiSet.{u}` into `TarskiSet.{u+1}`:

- `ulift X = ulift Y ↔ X = Y`;
- `ulift X ∈ ulift Y ↔ X ∈ Y`.

These laws are part of the compared surface, making the meaning of
the universe-polymorphic statement independently auditable.

## 3. Mizar inventory

The table is the inventory of the article. In Markdown tables,
literal `|` is written `\|`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `TARSKI:1` | `th1` | Extensionality |
| `TARSKI:def 1` | `def1` / `singleton` | `x ∈ {y}` iff `x = y` |
| `TARSKI:def 2` | `def2` / `upair` | `x ∈ {y,z}` iff `x = y` or `x = z` |
| commutativity | `upair_comm` | `{y,z} = {z,y}` |
| `TARSKI:def 3` | `def3` / `subset` | `X ⊆ Y` iff every element of `X` is in `Y` |
| reflexivity | `subset_refl` | `X ⊆ X` |
| `TARSKI:def 4` | `def4` / `union` | `x ∈ union X` iff some `Y` has `x ∈ Y` and `Y ∈ X` |
| `TARSKI:2` | `th2` | Regularity; uses `Classical.choice` |
| `TARSKI:sch 1` | `sch1` | Fraenkel; uses `Classical.choice` |
| `TARSKI:def 5` | `def5` / `pair` | `[x,y] = {{x,y},{x}}` |
| `TARSKI:def 6` | `def6` / `are_equipotent` | Functional graph of a bijection |
| Lean lift audit | `ulift_eq_iff` / `ulift_mem_iff` | equality embedding; membership preservation and reflection |
| `TARSKI:3` | `th3` / `ulift` | Universe of all `u`-sets in `u+1`; subset-closed. Not Mizar (iii)–(iv) |

**Complete?**

- Yes for the **statements** of `TARSKI:1`–`2`, `def 1`–`6`, and
  `sch 1`, and for clauses (i)–(ii) of `TARSKI:3` in the
  universe-polymorphic reading.
- No for a **single-sort inaccessible** as in Mizar (iii)–(iv).
  Lean does not treat `Type u` as a ZFC inaccessible. Those clauses
  are omitted on purpose (no Lean `axiom`) rather than posted for
  proof fidelity; see the `TARSKI` module docstring and the
  variation note on `WELLORD2.th17`.

**Proof note (choice).** `#print axioms` of `th2` and `sch1` includes
`Classical.choice` (well-founded descent on pre-set membership;
selection of a Fraenkel image). The remaining compared theorems
use at most `{propext, Quot.sound}`. There is no project-defined
`axiom` and no `sorry` outside `Challenge.lean`.

## 4. Interim Palomar scaffold

`Challenge.lean` restates every compared `TARSKI` theorem and
constructor with `sorry`. `Solution.lean` imports
`MizarCCL/TARSKI.lean`. `comparator.json` lists 14 theorems and
7 definitions, including both lift laws. Types must match under
`pp.all` / `pp.explicit`
(`scripts/compare_challenge_solution_types.sh`).

This foundational family is retained as a development scaffold, not
as the eventual research-interest submission. Palomar registry
submission is deferred until all 368 queue articles are complete.
The final compared family will select one substantive capstone theorem
from each of the 58 YELLOW*/WAYBEL* seeds.

## 5. Build

Toolchain: Lean **v4.37.1**. No Mathlib.

```
lake build
bash scripts/palomar_preflight.sh
bash scripts/build_arxiv_pdf.sh
```

`lake build` typechecks `MizarCCL`, `Challenge`, and `Solution`.
Narrative inventory: this file. Metadata: `comparator.json`,
`formalization.yaml`. MML pin: `vendor/MML_PIN` =
`047822c4d814630b28eec8ca6b455e9eb912d5ff`.

## References

- **[Tar38]** Alfred Tarski. *Über unerreichbare Kardinalzahlen*.
  Fundamenta Mathematicae 30 (1938), 68–69.
- **[Tar39]** Alfred Tarski. *On Well-ordered Subsets of any Set*.
  Fundamenta Mathematicae 32 (1939), 176–183.
- **[Try89]** Andrzej Trybulec. *Tarski Grothendieck Set Theory*.
  Mizar article `TARSKI`, received 1 January 1989. Source:
  [`mml/tarski.miz`](https://github.com/MizarSystem/MML/blob/047822c4d814630b28eec8ca6b455e9eb912d5ff/mml/tarski.miz)
  in [MizarSystem/MML](https://github.com/MizarSystem/MML.git)
  at `047822c4d814630b28eec8ca6b455e9eb912d5ff` (Mizar 7.13.01 /
  MML 4.181.1147).

## 6. Boolean articles (`XBOOLE_0`, `XBOOLE_1`)

The next two queue items are Library Committee Boolean properties
of sets. Lean modules import as the Mizar environs do: `XBOOLE_0`
imports `TARSKI`; `XBOOLE_1` imports `TARSKI` and `XBOOLE_0`.
Mathlib `Set α` is not a stand-in for `TarskiSet`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `XBOOLE_0:sch Separation` | `sch_separation` | Fraenkel with `x = y ∧ P[y]` |
| `XBOOLE_0:def 1`–`def 10` | `isEmpty`, `∅`, `∪`, `∩`, `\`, `∆`, `misses`, `⊂`, `are_ccomparable`, `def10` | Boolean constructors |
| `XBOOLE_0:1`–`7` | `th1`–`th7` | Symmetric difference, `meets`, schemes |
| `XBOOLE_1:1`–`117` | `th1`–`th117` | Union/intersection/difference algebra; `Lm1`–`Lm5` |

**Complete?** Yes for both articles. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}` (choice from Separation /
empty set). No `sorry` in `MizarCCL/`.

## 7. Enumerated sets (`ENUMSET1`)

Finite enumerations `{x1,…,xn}` for `n = 3..10` are
`union({{prefix},{xn}})` as in the Mizar article. Lean insert
notation is not used. Environ: `TARSKI`, `XBOOLE_0`, `XBOOLE_1`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `ENUMSET1:def 1`–`def 8` | `enumset3`–`enumset10`, `def1`–`def8` | Membership is a right-associated disjunction |
| `ENUMSET1:1`–`28` | `th1`–`th28`, `lm2`–`lm6` | Union splits of an enumeration |
| `ENUMSET1:29`–`56` | `th29`–`th56` | Duplicate-argument collapse |
| `ENUMSET1:57`–`76` | `th57`–`th76`, `lm7`–`lm8` | 3- and 4-set permutations |
| `ENUMSET1:77`–`87` | `th77`–`th87`, `lm9` | 9-/10-set splits; addenda |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`.

## 8. Kuratowski pairs and projections (`XTUPLE_0`)

Ordered pairs are `TARSKI.pair`. The article adds the pair
attribute, component functions, triples/quadruples, and
`proj1`/`proj2` of a set of pairs (Separation on
`union (union X)`). Environ theorems include `ENUMSET1`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `x is pair` | `isPair` | `∃ x1 x2, x = pair x1 x2` |
| pair projections | `fst`, `snd` | Mizar `x\`1` / `x\`2`; choice on an `isPair` witness |
| `[x1,x2,x3]`, `[x1,x2,x3,x4]` | `triple`, `quadruple` | Nested Kuratowski pairs |
| `proj1 X`, `proj2 X` | `proj1`, `proj2` | `def4`, `def5` |
| `XTUPLE_0:1`, `:3` | `th1`, `th3` | Pair/triple injectivity |
| `XTUPLE_0:10`–`20a` | `th10`–`th20a` | Projection monotonicity and members |
| `XTUPLE_0:22`–`38` | `th22`–`th38` | Boolean algebra of projections |
| second `Th32`/`Th34`/`Th36` | `th40`, `th42`, `th44` | Quadruple-projection forms |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}` (choice from
`fst`/`proj1`).

## 9. Regularity (`XREGULAR`)

Consequences of `TARSKI:2`. Environ: `TARSKI`, `XBOOLE_0`,
`XBOOLE_1`, `ENUMSET1` (not `XTUPLE_0`).

| Mizar | Lean | Notes |
| --- | --- | --- |
| `XREGULAR:1` | `th1` | Nonempty `X` has `Y ∈ X` with `Y` misses `X` |
| unlabeled depth 1–5 | `th2`–`th6` | Disjointness along ∈-chains |
| no 3–6 cycles | `th7`–`th10` | Via `th1` on an enumeration |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `ZFMISC_1`.

## 10. Some basic properties of sets (`ZFMISC_1`)

Power set, finite-set calculus, and Cartesian products. Environ:
`TARSKI`, `XBOOLE_0`, `XBOOLE_1`, `ENUMSET1`, `XTUPLE_0`, `XREGULAR`.
`bool X` is the Aczel family of subsets of `X` (same universe).
`product X Y` is Separation on `bool (bool (X ∪ Y))` as in the
article. Mizar `ZFMISC_1:27` is canceled.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `ZFMISC_1:def 1` | `bool` / `def1` | `Z ∈ bool X` iff `Z ⊆ X` |
| `ZFMISC_1:def 2` | `product` / `def2` | `z ∈ product X Y` iff `z = [x,y]` for `x ∈ X`, `y ∈ Y` |
| 3-/4-fold products | `product3`, `product4` | `[:X,Y,Z:]`, `[:X,Y,Z,W:]` |
| `ZFMISC_1:1`–`26` | `th1`–`th26` | Empty set, singletons, pairs, `bool {x}` |
| canceled | — | Mizar `ZFMISC_1:27` |
| `ZFMISC_1:28`–`66` | `th28`–`th66` | Pair/product identities; inclusion in a pair |
| `ZFMISC_1:67`–`83` | `th67`–`th83` | `bool` and `union` |
| `ZFMISC_1:84`–`111` | `th84`–`th111` | Products; `th93`/`th111` use regularity |
| `ZFMISC_1:112` | `th112` | Universe subset-closed; not Mizar `bool`-closure / (iv) |
| `ZFMISC_1:113`–`138` | `th113`–`th138` | Addenda; `def 10` is `isTrivial` |

**Complete?** Yes for numbered theorems except the extra `TARSKI:3`
clauses in `th112` (documented). `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `SUBSET_1`.

## 11. Properties of subsets (`SUBSET_1`)

Modes on `TarskiSet`, not Lean subtypes. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `ENUMSET1`, `ZFMISC_1`. Import is
`ZFMISC_1` only (the rest arrives transitively). `bool X` is never
empty, so a subset of `E` is just an element of `bool E`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `SUBSET_1:def 1` | `isElement` / `def1` | `x ∈ X` if `X` nonempty, else `x` empty |
| `Subset of X` | `isSubset` | `Y ⊆ X` (`Element of bool X`) |
| `{}E`, `[#]E`, `A\`` | `emptyOf`, `hash`, `compl` | Empty / full / complement relative to `E` |
| `choose S` | `choose` | `the Element of S` (choice) |
| `proper` | `isProper` | `A ≠ E` |
| `SUBSET_1:1`–`4` | `th1`–`th4` | Empty subset; subset/eq via `Element of E` |
| `SUBSET_1:5`–`26` | `th5`–`th26` | Complement and Boolean identities |
| `SUBSET_1:27`–`41` | `th27`–`th41` | Elements, enumerated subsets |
| schemes | `sch_SubsetEx`, `sch_SubsetEq`, `sch_SubsetEx2`, `sch_SubComp` | Separation on subsets |
| `SUBSET_1:42`–`48` | `th42`–`th48` | Addenda; trivial / proper |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `SETFAM_1`.

## 12. Families of sets (`SETFAM_1`)

Intersection of a family, pairwise Boolean operations on families,
and subset-families. Environ: `TARSKI`, `XBOOLE_0`, `XBOOLE_1`,
`ENUMSET1`, `ZFMISC_1`, `SUBSET_1`. Import is `SUBSET_1` only.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `SETFAM_1:def 1` | `meet` / `def1` | `x ∈ meet X` iff `∀ Y ∈ X, x ∈ Y` (`X ≠ ∅`); else `∅` |
| `is_finer_than` / `is_coarser_than` | `isFiner` / `isCoarser` | |
| `UNION` / `INTERSECTION` / `DIFFERENCE` | `familyUnion` / `familyIntersection` / `familyDifference` | `def4`–`def6` |
| `Subset-Family of D` | `isSubsetFamily` | `F ⊆ bool D` |
| `COMPLEMENT(F)` | `complement` | `P ∈ it` iff `P\` ∈ F` |
| `Intersect B` | `Intersect` | `meet B` if nonempty, else the ambient set |
| `Cover of X` | `isCover` | `X ⊆ union F` |
| `SETFAM_1:1`–`49` | `th1`–`th49` | Meet calculus, complements, covers |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `RELAT_1`.

## 13. Relations (`RELAT_1`)

Relations as sets of Kuratowski pairs. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `ENUMSET1`, `XTUPLE_0`, `ZFMISC_1`,
`SUBSET_1`. Import is `SUBSET_1` only. Canceled: `4`–`6`,
`116`–`117`, `136`–`137`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `RELAT_1:def 1` | `isRelation` / `def1` | every element is a pair |
| `dom` / `rng` / `field` | `dom` / `rng` / `field` | `proj1` / `proj2` / union |
| `R~` | `converse` / `def7` | `[x,y] ∈ it` iff `[y,x] ∈ R` |
| `P*R` | `comp` / `def8` | relational composition |
| `id X` | `id` / `def10` | `[x,y] ∈ it` iff `x ∈ X ∧ x = y` |
| `R` restricted to `X` | `restrict` / `def11` | Mizar `R\|X` |
| `Y` range-restricts `R` | `restrictRng` / `def12` | Mizar range restriction |
| `R.:X` | `image` / `def13` | direct image |
| `R"Y` | `invimage` / `def14` | inverse image |
| `Im(R,x)` / `Coim(R,x)` | `Im` / `Coim` | `R.:{x}` / `R"{x}` |
| `X-defined` / `X-valued` | `isXdefined` / `isXvalued` | `def18` / `def19` |
| `RELAT_1:1`–`186` | `th1`–`th186` | skip canceled numbers |
| schemes | `sch_RelExistence`, `sch_ExtensionalityR` | pair Separation; extensionality |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_1`.

## 14. Functions (`FUNCT_1`)

A function is a function-like relation. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `XTUPLE_0`, `ZFMISC_1`, `SUBSET_1`,
`SETFAM_1`, `RELAT_1`. Import is `RELAT_1` and `SETFAM_1`.
Mizar `g*f` is `RELAT_1.comp f g` (apply `f` then `g`).
Canceled: `th30`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `FUNCT_1:def 1` | `isFunctionLike` / `isFunction` / `def1` | unique value at each `x` |
| `f.x` | `apply` / `def2` | `∅` off the domain |
| `FUNCT_1:def 4` | `isOneToOne` / `def4` | injective on `dom` |
| `f"` | `inv` / `def5` | `converse` of a 1-1 function |
| `f\|X` / range-restrict | `restrict` / `restrictRng` | function-like restrictions |
| `f.:X` / `f"Y` | `image` / `invimage` / `def6` / `def7` | via `apply` |
| `empty-yielding` / `non-empty` | `def8` / `def9` | `isEmptyYieldingSet` / `isEmptyYielding` |
| `constant` | `isConstant` / `def10` | equal values on `dom` |
| `the_value_of f` | `the_value_of` | nonempty constant |
| `functional` | `isFunctional` / `def13_functional` | set of functions |
| `g-compatible` | `isCompatible` / `def14_compatible` | `f.x ∈ g.x` |
| `FUNCT_1:1`–`111` | `th1`–`th111` | skip canceled `30` |
| schemes | `sch_GraphFunc`, `sch_FuncEx`, `sch_Lambda`, `sch_LambdaB`, `sch_NonUniqBoundFuncEx` | graph, lambda, bounded choice |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `GRFUNC_1`.

## 15. Graphs of functions (`GRFUNC_1`)

A subset of a function is a function. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `ENUMSET1`, `XTUPLE_0`, `ZFMISC_1`,
`SUBSET_1`, `RELAT_1`, `FUNCT_1`. Import is `FUNCT_1` and
`ENUMSET1`. Canceled: `th18`, `th19`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `GRFUNC_1:1` | `th1` | `G ⊆ f` implies `G` is a function |
| `GRFUNC_1:2` | `th2` | inclusion iff domain inclusion and pointwise `apply` |
| `GRFUNC_1:5`–`8` | `th5`–`th8` | singleton and two-point graphs |
| `GRFUNC_1:13`–`17` | `th13`–`th17` | union when domains miss or both sit in `h` |
| restriction | `th22`–`th25` | domain restrict and range restrict |
| `GRFUNC_1:28`–`31` | `th28`–`th31` | restrict to a singleton, pair, or triple |
| `g-compatible` | `compatible_of_subset` / `compatible_subset` | along `g ⊆ f` |
| `GRFUNC_1:1`–`35` | `th1`–`th35` | skip canceled `18`, `19`; locals `lm1`–`lm3` |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `RELAT_2`.

## 16. Properties of binary relations (`RELAT_2`)

Reflexive, symmetric, transitive, and related attributes of a
relation. Environ: `TARSKI`, `XBOOLE_0`, `XTUPLE_0`, `ZFMISC_1`,
`SUBSET_1`, `RELAT_1`. Import is `RELAT_1` only. Canceled:
`th5`–`th11`, `th14`–`th21`, `th23`–`th26`, `th29`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `RELAT_2:def 1`–`8` | `isReflexiveIn` … `isTransitiveIn` | attributes on a set `X` |
| `RELAT_2:def 9`–`16` | `isReflexive` … `isTransitive` | same on `field R` |
| `RELAT_2:1`–`4` | `th1`–`th4` | `id` characterizations; anti/asymm via `id` |
| `RELAT_2:12`–`13` | `th12`–`th13` | reflexive domains; `R` symmetric iff `R = R~` |
| `RELAT_2:22` | `th22` | antisymmetric iff `R ∩ R~ ⊆ id (dom R)` |
| `RELAT_2:27`–`28` | `th27`–`th28` | `R*R ⊆ R`; connected via the field square |
| `RELAT_2:30`–`31` | `th30`–`th31` | strongly connected; transitivity without field |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `ORDINAL1`.

## 17. Ordinal numbers (`ORDINAL1`)

Epsilon-transitive, epsilon-connected ordinals, successors, transfinite
induction, T-sequences, and `omega`. Environ: `TARSKI`, `XBOOLE_0`,
`XBOOLE_1`, `ENUMSET1`, `XTUPLE_0`, `XREGULAR`, `ZFMISC_1`,
`SUBSET_1`, `RELAT_1`, `FUNCT_1`. Import is `FUNCT_1` and `XREGULAR`.
Canceled: `th1`–`th4`. Generalized infinity (`th36`) uses a
`Nat`-indexed successor chain in this model (Mizar uses
`ZFMISC_1:112` bool-closure, which the Lean universe does not yet
prove).

| Mizar | Lean | Notes |
| --- | --- | --- |
| `ORDINAL1:def 1` | `succ` / `def1` | `X ∪ {X}` |
| `ORDINAL1:def 2`–`4` | `isEpsilonTransitive` / `isEpsilonConnected` / `isOrdinal` | ordinal attributes |
| `ORDINAL1:def 5` | `def5` | `c=` on ordinals |
| `ORDINAL1:def 6` | `isLimitOrdinal` / `def6` | `A = union A` |
| `ORDINAL1:def 7` | `isTSequenceLike` / `isTSequence` | `dom` is an ordinal |
| `ORDINAL1:def 8` | `isCLinear` / `def8` | pairwise `c=`-comparable |
| `ORDINAL1:def 9`–`12` | `On` / `Lim` / `omega` / `isNatural` | ordinals of `X`; least limit over `∅` |
| `ORDINAL1:5`–`37` | `th5`–`th37` | skip canceled `1`–`4`; unlabeled blocks numbered consecutively |
| schemes | `sch_OrdinalMin` / `sch_TransfiniteInd` / `sch_TSUniq` / `sch_TSExist` / `sch_FuncTS` / `sch_ALFA` | min, induction, recursion |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `WELLORD1`.

## 18. The well ordering relations (`WELLORD1`)

Well-founded and well-ordering relations, initial segments, the
`|_2` restriction, transfinite induction, and order-isomorphism
comparability. Environ: `TARSKI`, `XBOOLE_0`, `XBOOLE_1`,
`XTUPLE_0`, `ZFMISC_1`, `SUBSET_1`, `RELAT_1`, `FUNCT_1`,
`RELAT_2`. Import is `FUNCT_1` and `RELAT_2`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `WELLORD1:lm 1`–`4` | `lm1`–`lm4` | refl / trans / anti / connected via `field` |
| `R-Seg(a)` | `seg` | `Coim(R,a) \ {a}` |
| `WELLORD1:def 2`–`5` | `isWellFounded` / `isWellFoundedIn` / `isWellOrdering` / `wellOrders` | well-founded; well-order |
| `WELLORD1:def 6` | `restrict2` | `R ∩ [:Y,Y:]` |
| `WELLORD1:def 7`–`9` | `isIsomorphismOf` / `areIsomorphic` / `canonical_isomorphism_of` | order isomorphism |
| `WELLORD1:1`–`37` | `th1`–`th37` | segments, restrict, induction, `id` iso |
| unlabeled `L947` | `th38` | `R ≅ R` |
| `WELLORD1:39`–`52` | `th39`–`th52` | inverse/compose; uniqueness; comparability |
| unlabeled `L1809` | `th53` | restriction of a well-order is comparable |
| unlabeled `L1853` | `th54` | isomorphism preserves well-order |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `RELSET_1`.

## 19. Relations defined on sets (`RELSET_1`)

Relations as subsets of a cartesian product. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `XTUPLE_0`, `ZFMISC_1`, `SUBSET_1`,
`RELAT_1`. Import is `RELAT_1` only.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `Relation of X,Y` | `isRelationOf` | `R ⊆ [:X,Y:]` |
| `RELSET_1:1`–`12` | `th1`–`th12` | subset, pairs, empty, field, total dom/rng |
| `RELSET_1:13`–`15` | `th13`–`th15` | `id X ⊆ [:X,X:]`; `id` vs dom/rng |
| unlabeled `L415`–`L507` | `th16`–`th21` | `id` equalities; restrict / range-restrict |
| `RELSET_1:22` | `th22` | `R.:X = rng R`, `R"Y = dom R` |
| unlabeled `L580` | `th23` | `R.:(R"Y) = rng`, `R"(R.:X) = dom` |
| `RelOnSetEx` / `RelOnDomEx` | `sch_RelOnSetEx` / `sch_RelOnDomEx` | existence of a relation of sets |
| unlabeled `L632`–`L726` | `th24`–`th30` | elementwise dom/rng/comp/image |
| `L758` / `L822` | `sch_ImEx` / `sch_RelEq` | image specification; equality |
| unlabeled `L790` / `L853` | `th31` / `th32` | `Im` determines `R`; miss restrict |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `PARTFUN1`.

## 20. Partial functions (`PARTFUN1`)

Functions that are relations of `X,Y`. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `XTUPLE_0`, `ZFMISC_1`, `SUBSET_1`,
`RELAT_1`, `FUNCT_1`, `GRFUNC_1`, `RELAT_2`, `RELSET_1`. Import is
`GRFUNC_1`, `RELAT_2`, and `RELSET_1`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `PartFunc of X,Y` | `isPartFunc` | Function ∧ `Relation of X,Y` |
| `PARTFUN1:1`–`2` | `th1`–`th2` | union of pointwise-agreeing functions |
| `LambdaC` / `PartFuncEx` / `LambdaR` | `sch_LambdaC` / `sch_PartFuncEx` / `sch_LambdaR` | existence schemes |
| `PARTFUN1:3`–`14` | `th3`–`th14` | apply, equality, `id`, 1-1, restrict as PartFunc |
| `<:f,X,Y:>` | `clip` | `Y\|`f\|X` |
| unlabeled `L384`–`L450` | `th15`–`th21` | image; singleton domain/codomain |
| `PARTFUN1:22`–`37` | `th22`–`th37` | clip ⊆, dom/apply, mono, compose, 1-1 |
| unlabeled `L782` | `th38` | `(clip f X Y)⁻¹ = clip (f⁻¹) Y X` |
| unlabeled `L848` | `th39` | `Z\|`clip = clip f X (Z ∩ Y)` |
| `PARTFUN1:def 2` | `isTotal` / `def2` | `dom f = X` |
| `PARTFUN1:40`–`44` | `th40`–`th44` | totality of clip |
| `PFuncs` / `def 3` | `PFuncs` / `def3` | set of partial functions |
| `PARTFUN1:45`–`50` | `th45`–`th50` | membership; empty; subset |
| `tolerates` / `def 4` | `tolerates` / `def4` | pointwise on `dom f ∩ dom g` |
| `PARTFUN1:51`–`67` | `th51`–`th67` | tolerance vs union / totals |
| `PARTFUN1:68` / `TotFuncs` | `th68` / `TotFuncs` / `def5` | common total extension |
| `PARTFUN1:69`–`76` | `th69`–`th76` | `TotFuncs` membership; meets ↔ tolerate |
| `lm 2`–`4` / `LambdaC9` | `lm2`–`lm4` / `sch_LambdaC9` | `id X` total / equiv; LambdaC on nonempty |
| `PARTFUN1:77`–`80` / `def 6` | `th77`–`th80` / `apply_at` | tolerate uniqueness; union; `p/.i` |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `MCART_1`.

## 21. Tuples, projections, Cartesian products (`MCART_1`)

Pair/triple/quadruple projections and products. Environ: `TARSKI`,
`XBOOLE_0`, `ZFMISC_1`, `SUBSET_1`, `XTUPLE_0`, `RELAT_1`,
`FUNCT_1`, `ENUMSET1`, `XREGULAR`. Import is `FUNCT_1`,
`ENUMSET1`, and `XREGULAR`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `MCART_1:7`–`8` / `10` | `th7`–`th8` / `th10` | pair projections; pair membership |
| unlabeled `L52`–`L220` | `th9` / `th11`–`th24` | regularity vs pairs; product facts |
| `lm 1` / `MCART_1:23`–`24` | `lm1` / `th23`–`th24` | pair witnesses; finite products |
| `MCART_1:26` / `30`–`32` | `th26` / `th30`–`th32` | `product3` nonemptiness / projections |
| unlabeled `L319`–`L428` | `th33`–`th43` | triple components; eta |
| `def 5`–`7` / `lm 2` | `def5`–`def7` / `lm2` | `fst3`/`snd3`/`thd3` |
| `MCART_1:45` / `47`–`52` | `th45` / `th47`–`th52` | `product3` subset empty; meets; `product4` |
| unlabeled `L667`–`L845` | `th53`–`th55` | `product4` equality / eta |
| `def 8`–`11` / `lm 3` | `def8`–`def11` / `lm3` | `fst4`/`snd4`/`thd4`/`fth4` |
| unlabeled `L852`–`L1077` | `th56`–`th70` / `th72`–`th73` | `product4` regularity; `product3` ext. |
| unlabeled `L1114`–`L1266` / `Th84` | `th74`–`th81` / `th83`–`th84` | `product4` projections; mono |
| `pr1`/`pr2` / `x\`11` | `pr1`/`pr2` / `fst11`…`snd22` | function projections; nest |
| unlabeled `L1396`–`L1469` / `Th87`/`Th89` | `th85`–`th92` | image; equal pairs; `proj1` of triples |
| `sch BiFuncEx` | `sch_BiFuncEx` | two functions from a ternary predicate |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_2`.

## 22. Zermelo Theorem and the Axiom of Choice (`WELLORD2`)

Inclusion order, order types, Zermelo well-ordering, and choice from
a well-ordering of `union M`. Environ: `TARSKI`, `XBOOLE_0`,
`ZFMISC_1`, `SUBSET_1`, `RELAT_1`, `FUNCT_1`, `RELAT_2`, `ORDINAL1`,
`WELLORD1`, `MCART_1`. Import is `WELLORD1`, `MCART_1`, and
`ORDINAL1`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `WELLORD2:def 1` | `RelIncl` / `def1` | inclusion relation on `X` |
| `WELLORD2:1`–`6` | — | canceled |
| `WELLORD2:7`–`9` | `th7`–`th9` | restrict `RelIncl`; segments |
| `WELLORD2:10`–`11` | `th10`–`th11` | uniqueness of order type |
| `WELLORD2:12`–`13` | `th12`–`th13` | existence of order type |
| `WELLORD2:def 2` | `order_type_of` / `def2` | order type of a well-ordering |
| unlabeled `L561` | `th14` | order type of a subset |
| unlabeled after `L591` | `are_equipotent_fun` / `th15` | equipotence via functions |
| `WELLORD2:16` | `th16` | restrict well-ordering |
| `WELLORD2:lm 1` | `lm1` | well-ordering along equipotence |
| `WELLORD2:17` | `th17` | Zermelo (Hartogs + enumeration) |
| unlabeled `L968` | `th18` | Axiom of Choice |
| addenda `L1058`–`L1135` | `RelIncl_*_in` / `RelIncl_empty` / … | `RelIncl` on `X`; empty; singleton; product |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `BINOP_1`.

## 23. Functions from a set to a set (`FUNCT_2`)

Total / quasi-total functions, `Funcs(X,Y)`, onto and bijective maps,
permutations, images of families, and `p/*f`. Environ: `TARSKI`,
`XBOOLE_0`, `XBOOLE_1`, `XTUPLE_0`, `ZFMISC_1`, `SUBSET_1`,
`SETFAM_1`, `MCART_1`, `RELAT_1`, `RELAT_2`, `FUNCT_1`, `RELSET_1`,
`PARTFUN1`. Import is `PARTFUN1`, `MCART_1`, and `SETFAM_1`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `FUNCT_2:def 1` | `isQuasiTotal` / `def1` | `dom = X` if `Y ≠ ∅`, else empty |
| `Function of X,Y` | `isFunctionOf` | quasi-total PartFunc |
| `FUNCT_2:def 2` | `Funcs` / `def2` | set of total functions into `Y` |
| `FUNCT_2:1`–`36` | `th1`–`th36` | typing; apply; equality; image |
| `FUNCT_2:37` | — | canceled |
| `FUNCT_2:38`–`61` | `th38`–`th61` | preimage; onto; bijective; perm |
| `FUNCT_2:def 3`–`4` | `isOnto` / `isBijective` / `isPermutation` | |
| schemes | `sch_FuncEx1` … `sch_MChoice` | Lambda / choice schemes |
| `FUNCT_2:62`–`91` | `th62`–`th91` | perm images; TotFuncs |
| `FUNCT_2:def 5`–`6` | `pr1` / `pr2` redefs | via `MCART_1` |
| `FUNCT_2:def 9`–`11` | `invimageFamily` / `imageFamily` / `composeAlong` | |
| `FUNCT_2:92`–`125` | `th92`–`th125` | families; `p/*f`; Action |
| `FUNCT_2:def 12` | `isFunctionDomain` | nonempty set of functions |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `DOMAIN_1`.

## 24. Binary operations (`BINOP_1`)

Binary application `f.(a,b)`, unary/binary operations on a set,
commutativity / associativity / idempotence, unities, and
distributivity. Environ ends at `FUNCT_2`. Import is `FUNCT_2` only.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `f.(a,b)` / Def1 | `apply2` / `def1` | `f.[a,b]` |
| `UnOp` / `BinOp` | `isUnOp` / `isBinOp` | Function of `X` / `[:X,X:]` |
| `Th1`–`Th15` + unlabeled | `th1`–`th16` | equality; unities; dist. |
| Def2–12 | commutative … unOp-dist | attrs and `the_unity_wrt` |
| schemes | `sch_FuncEx2` … `sch_PartLambda2D` | existence / lambda |
| addenda | `th17`–`th20` / `eq_iff_apply2` | FUNCT_2 / PARTFUN1 links |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_3`.

## 25. Domains and their Cartesian products (`DOMAIN_1`)

Domain facts for pairs/triples/quadruples, Fraenkel schemes on
products, and enumset/singleton subset redefines. Environ ends at
`ORDINAL1` / `MCART_1`. Import is `MCART_1` and `ORDINAL1`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `DOMAIN_1:1`–`34` | `th1`–`th34` | product domains; boolean ops |
| Fraenkel / Subset schemes | `sch_Fraenkel1`–`6` / `sch_Subset*` / `sch_AndScheme` | |
| redefines | pair/triple/quad / enumset subsets | coherence |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Sequential next unused was
`FUNCT_3` (parallel: `MULTOP_1` done).

## 26. Three- and four-argument operations (`MULTOP_1`)

`f.(a,b,c)` / `f.(a,b,c,d)`, ternary and quaternary ops on a set.
Environ ends at `FUNCT_2` / `DOMAIN_1`. Import is `FUNCT_2` only.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1 / Def2 | `apply3` / `apply4` | apply on triples / quads |
| `TriOp` / `QuaOp` | `isTriOp` / `isQuaOp` | |
| `Th1`–`Th5` + unlabeled | `th1`–`th6` | equality / typing |
| schemes | `sch_FuncEx3D` … `sch_QuaOpLambda` | 8 schemes |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Sequential next unused was
`FUNCT_3`.

## 27. Basic functions and operations on functions (`FUNCT_3`)

Image / inverse-image functionals, characteristic and inclusion maps,
projections, diagonal, `<:f,g:>` / `[:f,g:]`, and product identities.
Environ ends at `BINOP_1` / `DOMAIN_1`. Import is both.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def2 | `imageFunc` / `invimageFunc` | image / preimage functionals |
| Def3–Def6 | `chi` / `incl` / `pr1` / `pr2` / `delta` | characteristic; incl; projs |
| Def7–Def8 | `complex` / `productFunc` | `<:f,g:>` / `[:f,g:]` |
| schemes | `sch_FuncEx3` / `sch_Lambda3` | |
| `FUNCT_3:1`–`80` | `th1`–`th80` | absolute theorem slots |
| registrations | `productFunc_oneToOne` / idempotent binop | |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCOP_1`.

## 28. Some properties of binary relations (`SYSREL`)

Diagonal facts and the closure relation `CL R = R ∩ id(dom R)`.
Environ ends at `RELAT_1`. Import is `RELAT_1` only.

| Mizar | Lean | Notes |
| --- | --- | --- |
| locals | `lm1` / `lm2` | nonempty products; `id` facts |
| `SYSREL:1`–`40` | `th1`–`th40` | absolute theorem slots |
| Def | `CL` / `CL_eq` | `R ∩ RELAT_1.id (dom R)` |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Sequential next unused was
`FUNCOP_1` (parallel: `WELLSET1`).

## 29. Binary operations applied to functions (`FUNCOP_1`)

Pair-swap `f~`, constant maps `A --> z`, binary ops applied to
functions (`F.:(f,g)`, `F[:]`, `F[;]`), `IFEQ`, and
function-/relation-yielding maps. Environ ends at `FUNCT_3` /
`WELLORD1`. Import is both.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def8 | `tilde` / `mapsTo` / `applied*` / `IFEQ` / `dotArrow` | |
| locals | `lm1` / `lm2` | |
| `FUNCOP_1:1`–`89` | `th1`–`th89` | absolute slots; `th46` with `x ∈ X` |
| attrs | `isFunctionYielding` / `isRelationYielding` | |

**Complete?** Yes. `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_4`.

## 30. Modification of a function by a function (`FUNCT_4`)

Function override, domain-coordinate swap, paired function products,
two-point maps, and replacement of a value throughout a range.
Environ reduces to `FUNCOP_1` and `ORDINAL1`; both are imported.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def5 | `override` / `swapDom` / `productPair` / `pairMapsTo` / `rangeUpdate` | principal constructions |
| `FUNCT_4:1`–`125` | `th1`–`th125` | all absolute theorem slots |
| registrations | `override_*` / `pairMapsTo_*` / `dotArrow_isTrivial` | includes the Def4 redefinition as `pairMapsTo_isFunctionOf`; function, partial-function, yielding, domain/range, and compatibility closure |

**Complete?** Yes. Full `lake build` and Challenge/Solution type
comparison pass; no `sorry`. Representative `#print axioms` checks are
contained in `{propext, Classical.choice, Quot.sound}`. The numbered
declarations match all 125 absolute Mizar theorem slots by number.
Next unused: `ORDINAL2`.

## 31. Sequences and arithmetic of ordinals (`ORDINAL2`)

Ordinal sequences, suprema and infima, limits, ordinal addition,
multiplication and exponentiation, and transfinite recursion.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def17 | `def1`–`def17` | sequence operations, limits, and ordinal arithmetic |
| `ORDINAL2:1`–`50` | `th1`–`th50` | all absolute theorem slots |
| 20 schemes | `sch_OrdinalInd` through `sch_LambdaRecUn` | induction and transfinite recursion |
| registrations | named `*_isOrdinal`, `*_isNatural`, and sequence theorems | all ten registrations |

Mizar typing predicates become explicit hypotheses. The overloaded
sequence operations `sup` and `inf` are `sequenceSup` and
`sequenceInf`; guarded `lim` defaults to the empty ordinal outside its
guard.

**Complete?** Yes. No canceled slots or `sorry`; verification and axiom
checks pass.

## 32. Zermelo's theorem (`WELLSET1`)

Well-order extension and separation results culminating in Zermelo's
well-ordering theorem.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `WELLSET1:1`–`6` | `th1`–`th6` | all theorem slots |
| Lm1 / RSeparation | `lm1` / `sch_RSeparation` | auxiliary lemma and scheme |

The final theorem retains Mizar's statement while reusing the
axiom-free `WELLORD2.th17` construction.

**Complete?** Yes. No source definitions, registrations, canceled
items, or `sorry`; verification and axiom checks pass.

## 33. Partial functions between domains (`PARTFUN2`)

Composition, restriction, constant partial functions, images, and
pointwise criteria for partial functions.

| Mizar | Lean | Notes |
| --- | --- | --- |
| five redefinitions | `id_isPartFunc` / `inv_isPartFunc` / `restrictRng_isPartFunc` / `mapsTo_isPartFunc` / `def_constant` | identity, inverse, restriction, constant map, constant predicate |
| `PARTFUN2:1`–`61` | `th1`–`th61` | all absolute theorem slots |
| 3 schemes | `sch_PartFuncExD` / `sch_LambdaPFD` / `sch_UnPartFuncD` | all source schemes |

**Complete?** Yes. No registrations, canceled items, or `sorry`;
verification and axiom checks pass. `ORDINAL3` follows below.

## 34. Ordinal arithmetic (`ORDINAL3`)

Order properties of ordinal addition and multiplication, pointwise
operations on ordinal sequences, subtraction, Euclidean division and
remainder, and natural-ordinal arithmetic.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def4 | `addLeftSequence` / `addRightSequence` / `mulLeftSequence` / `mulRightSequence` | pointwise sequence operations |
| Def5–Def7 | `ordinalSub` / `ordinalDiv` / `ordinalMod` | subtraction, quotient, remainder |
| `ORDINAL3:1`–`75` | `th1`–`th75` | all absolute theorem slots |
| registrations / redefinitions | `union_isOrdinal` / `inter_isOrdinal` / `sub_natural` / `mul_natural` / `add_comm_natural` / `mul_comm_natural` | all source registrations and natural commutativity redefinitions |

The source has one lemma (`lm1`), no local schemes, and no canceled
slots.

**Complete?** Yes. Full build and Challenge/Solution comparison pass;
no `sorry`. Representative axiom checks are contained in
`{propext, Classical.choice, Quot.sound}`. `FINSET_1` follows below.

## 35. Finite sets (`FINSET_1`)

Finite and infinite sets, closure under set/relation constructions,
finite induction, centered families, finite-yielding functions, and
finite-membered families.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def6 | `isFinite` / `isFiniteYielding` / `isCentered` / `isFiniteMembered` plus redefinition theorems | all six definition blocks |
| `FINSET_1:1`–`15` | `th1`–`th15` | all absolute theorem slots |
| Lm1–Lm3 | `lm1`–`lm3` | finite singleton, union, and family-union lemmas |
| 2 schemes | `sch_OLambdaC` / `sch_Finite` | conditional ordinal lambda and finite induction |
| registrations | named closure and existence theorems | all 54 registration claims |

The source has no canceled slots; `isInfinite` represents Mizar's
antonym notation.

**Complete?** Yes. Full build and Challenge/Solution comparison pass;
no `sorry`. Representative axiom checks are contained in
`{propext, Classical.choice, Quot.sound}`. `FINSUB_1` follows below.

## 36. Boolean domains (`FINSUB_1`)

Families closed under union, intersection, and difference; pre-Boolean
families; and the family `Fin A` of finite subsets of `A`.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def5 | `isCupClosed` / `isCapClosed` / `isDiffClosed` / `isPreBoolean` / `Fin` | all attribute and constructor definitions |
| `Finite_Subset of A` | `isFiniteSubsetOf` | Mizar mode represented as a predicate |
| `FINSUB_1:1`–`18` | `th1`–`th18` | all absolute theorem slots |
| registrations / redefinitions | named closure, existence, and operation theorems | all six registration claims and four redefinitions |

The source has no lemmas, local schemes, or canceled slots.

**Complete?** Yes. Full build and Challenge/Solution comparison pass;
no `sorry`. Representative axiom checks are contained in
`{propext, Classical.choice, Quot.sound}`. `ORDERS_1` follows below.

## 37. Partially ordered sets (`ORDERS_1`)

Choice functions on nonempty-membered families, quasi/partial/linear
orders, Zorn's lemma, Hausdorff linear extension, and finite-image
addenda.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def2 | `isChoiceFunctionOf` / `BOOL` | choice function; nonempty-subset family |
| Def3–Def8 | `isOrderOf` / `isQuasiOrder` / `isPartialOrder` / `isLinearOrder` / `quasiOrders` / `partiallyOrders` / `linearlyOrders` | order attributes on a relation or a set |
| Def9–Def14 | `hasUpperZornProperty` / `hasLowerZornProperty` / `isMaximalIn` / `isMinimalIn` / `isSuperiorOf` / `isInferiorOf` | Zorn hypotheses and extremal elements |
| `ORDERS_1:1`–`88` | `th1`–`th88` | all absolute theorem slots, including Kuratowski–Zorn (`th63`) and Hausdorff (`th69`) |
| Lm1–Lm17 | `lm1`–`lm17` | exported auxiliaries restated as `th70`–`th84` |
| 2 schemes | `sch_ZornMax` / `sch_ZornMin` | predicate-form Zorn |

Mizar typing predicates become explicit hypotheses (`isRelation`,
`isFunction`). The choice-function constructor is `theChoiceFunction`.

**Complete?** Yes. Full build and Challenge/Solution comparison pass;
no `sorry`. Representative axiom checks (`th1`, `th63`, `th69`,
`sch_ZornMax`, `th85`) are contained in
`{propext, Classical.choice, Quot.sound}`. `SETWISEO` follows below.

## 38. Semilattice operations on finite subsets (`SETWISEO`)

Finite-subset induction and folds of commutative associative operations,
including image invariance, distributivity and homomorphism laws, the
finite-union semilattice, and the singleton map.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def2 | `emptyFin` / `isHavingAUnity` / `unity` | typed empty finite subset and an operation with a unity |
| Def3 | `setwiseFold` / `FoldWitness` / `def3` | finite setwise fold and the exact auxiliary-function characterization |
| Def4–Def5 | `FinUnionOp` / `FinUnion` / `def4` / `def5` | union operation on `Fin A`; finite union as its fold specialization |
| Def6 | `singletonMap` / `def6` | function sending each element to its singleton |
| `SETWISEO:1`–`59` | `th1`, `th2`, `th6`–`th59` | all 56 noncanceled absolute theorem slots; slots 3–5 are canceled |
| Lm1–Lm2 | `lm1` / `lm2` | finite images and codomain containment |
| 4 schemes | `FinSubFuncEx` / `FinSubInd1` / `FinSubInd2` / `FinSubInd3` | finite-subset function construction and three induction forms |
| registrations / redefinitions | named finite-subset closure and typing theorems | empty, singleton, pair, triple, union, difference, and image claims |

The fold is implemented from a duplicate-free list presentation of a
finite `TarskiSet`; commutativity, associativity, and idempotence prove
independence from enumeration and repeated values. `def3` and `th16`
recover Mizar's function-on-`Fin X` witness formulations.

**Complete?** Yes. Full build and mechanical preflight pass; no `sorry`.
Representative axiom checks (`th1`, `FinSubFuncEx`, `def3`, `th16`,
`th26`, `th30`, `def5`, `th53`, `th59`) are contained in
`{propext, Classical.choice, Quot.sound}`. Next unused: `FRAENKEL`.

## 39. Function domains and Fraenkel operator (`FRAENKEL`)

Fraenkel set-comprehension inclusion and equality schemes, function
domain restrictions and extensions in `Funcs(A, B)`, finiteness of
Fraenkel images and function spaces, and finite-support choice schemes.

| Mizar | Lean | Notes |
| --- | --- | --- |
| `FRAENKEL:1`–`5` | `th1`–`th5` | restriction agreement, `Funcs(A,B) ⊆ bool [:A,B:]`, partial-function embedding, extension, domain intersection |
| `FRAENKEL:6` / registration | `th6` / `funcs_isFinite` | finiteness of `Funcs(A, B)` for finite `A`, `B` |
| 28 schemes | `sch_Fraenkel59`–`sch_FraenkelFin9` | inclusion/equality, `RelevantArgs`, `FrSet0`–`FrSet2`, `Gen199`–`Gen499`, `FrEqua1`–`FrEqua2`, `FraenkelFin`, `CartFin`, `Finiteness`, `FinIm`, `ImFin`, `FunctChoice`, `FuncsChoice`, `FraenkelFin9` |

**Complete?** Yes. Full `lake build` passes with zero `sorry`.
Representative axiom checks (`th1`, `th4`, `th6`, `sch_Finiteness`,
`sch_ImFin`, `sch_FunctChoice`, `sch_FraenkelFin9`) are contained in
`{propext, Classical.choice, Quot.sound}`. Next unused: `CARD_1`.

## 40. Cardinal numbers (`CARD_1`)

Initial ordinals, cardinality `card X`, Cantor–Bernstein and Cantor's
theorem, successor cardinals `nextcard`, limit cardinals, the `alef`
transfinite sequence, finite cardinals and numerals `0`–`10`,
initial segments `Segm`, and `N`-element sets.

| Mizar | Lean | Notes |
| --- | --- | --- |
| Def1–Def7 | `isCardinal`, `card`, `nextcard`, `isLimitCardinal`, `alef`, `Segm`, `isNElement` | plus `isSingletonOf` mode and numerals `num0`–`num10` |
| `CARD_1:1`–`70` | `th1`–`th70` | all 70 absolute theorem slots (no canceled slots) |
| Lm1–Lm4 | `lm1_zero`/`lm1_succ`/`lm1_limit`, `lm2`–`lm4` | aleph recursion, natural equipotence, finite ordinals = `omega` |
| 2 schemes | `sch_CardinalInd`, `sch_CardinalCompInd` | transfinite and complete induction on cardinals |
| registrations | 27 named registration theorems | cardinal/ordinal, finite/infinite `card`, `omega`, `bool`, products, `RelIncl`, `N`-element |

**Complete?** Yes. Full `lake build` passes with zero `sorry`.
Representative axiom checks (`th1`, `th10`, `th14`, `th21`,
`th46`, `th62`, `th66`, `sch_CardinalInd`) are contained in
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_5`.

## 41. Currying and uncurrying (`FUNCT_5`)

`MizarCCL/FUNCT_5.lean` translates `vendor/mml/funct_5.miz` (index 37)
in module-system format.

| Mizar item | Lean name | Summary |
| --- | --- | --- |
| `FUNCT_5:sch 1` | `sch_LambdaFS` | Function-valued lambda scheme over a domain |
| `FUNCT_5:def 1`–`4` | `curry`, `uncurry`, `curry'`, `uncurry'` | Currying, uncurrying, and swapped variants |
| `FUNCT_5:def 5`–`6` | `op0`, `op1`, `op2` | Operations on the one-element set `1` |
| `FUNCT_5:1`, `8`–`72` | `th1`, `th8`–`th72` | All 66 noncanceled theorem slots (slots 2–7 are `canceled 6;`) |

Full `lake build` passes with zero `sorry` and axioms within
`{propext, Classical.choice, Quot.sound}`. Next unused: `CLASSES1`.

## 42. Tarski's classes and ranks (`CLASSES1`)

`MizarCCL/CLASSES1.lean` translates `vendor/mml/classes1.miz` (index 39)
in module-system format.

| Mizar item | Lean name | Summary |
| --- | --- | --- |
| `CLASSES1:def 1`–`5` | `isSubsetClosed`, `isTarski`, `isTarskiClassOf`, `TarskiClass`, `TarskiClassAt` | Subset-closed and Tarski classes (under `hasTarskiClass`) |
| `CLASSES1:def 6` | `Rank` | Von Neumann cumulative hierarchy |
| `CLASSES1:def 7`–`8` | `theTransitiveClosureOf`, `theRankOf` | Transitive closure and set rank (unconditional via ε-induction) |
| `CLASSES1:sch 1` | `sch_NonUniqFuncEx` | Choice-function existence scheme |
| `CLASSES1:def 9` | `areFiberwiseEquipotent` | Fiberwise equipotence of functions |
| `CLASSES1:1`–`83` | `th1`–`th83` | All 83 theorem slots, `lm1`–`lm3`, registrations, and redefinition |

Full `lake build` passes with zero `sorry` and axioms within
`{propext, Classical.choice, Quot.sound}`. Next unused: `PBOOLE`.

## 43. Many-sorted sets (`PBOOLE`)

`MizarCCL/PBOOLE.lean` translates `vendor/mml/pboole.miz` (index 40)
in module-system format.

| Mizar item | Lean name | Summary |
| --- | --- | --- |
| `PBOOLE:def 1`–`11` | `msMem`, `msSub`, `msEmpty`, `msUnion`, `msInter`, `msDiff`, `msOverlaps`, `msMisses`, `msSymDiff`, `msSubMem` | Pointwise Boolean algebra on `ManySortedSet of I` |
| `PBOOLE:def 12`–`20` | `isManySortedFunction`, `isComponent`, `isElementOf`, `isManySortedFunctionOf`, `msProd`, `msFuncs`, `isManySortedSubset`, `msComp`, `msImage` | Many-sorted functions, products, function spaces, composition, and image |
| `PBOOLE:sch 1`–`6` | `sch_KuratowskiFunction`, `sch_PSeparation`, `sch_MSSEx`, `sch_MSSLambda`, `sch_LambdaDMS`, `sch_MSSExD` | All 6 many-sorted schemes |
| `PBOOLE:1`–`146` | `th1`–`th146` | All 146 theorem slots, `lm1`, registrations, and redefinitions |

Full `lake build` passes with zero `sorry` and axioms within
`{propext, Classical.choice, Quot.sound}`. Next unused: `CARD_3`.

## 44. König's theorem (`CARD_3`)

`MizarCCL/CARD_3.lean` translates `vendor/mml/card_3.miz` (index 41)
in module-system format.

| Mizar item | Lean name | Summary |
| --- | --- | --- |
| `CARD_3:def 1`–`8` | `isCardinalYielding`, `Card`, `disjoin`, `Union`, `product`, `pi`, `Sum`, `Product` | Cardinal-valued functions, disjoint unions, Cartesian products, projections, cardinal sums and products |
| `CARD_3:def 9`–`16` | `sproduct`, `withCommonDomain`, `DOM`, `productInv`, `isProductLike`, `isCountable`, `isDenumerable`, `proj`, `down` | Subproducts, inverse products, countability/denumerability, and coordinate projections |
| `CARD_3:sch 1`–`2` | `sch_CFLambda`, `sch_FuncSeparation` | Cardinal-function lambda and functional separation schemes |
| `CARD_3:1`–`109` | `th1`–`th72`, `th74`, `th77`–`th109` | All 106 noncanceled theorem slots (slots 73, 75–76 canceled), `lm1`, `lm2`, `lmX`, and registrations, including König's theorem (`th41`) and chain-union cardinality (`th45`–`th46`) |

Full `lake build` passes with zero `sorry` and axioms within
`{propext, Classical.choice, Quot.sound}`. Next unused: `FUNCT_6`.


## Lean Code

- [`MizarCCL/HIDDEN.lean`](MizarCCL/HIDDEN.lean) — `TarskiSet` and `∈`
- [`MizarCCL/TARSKI.lean`](MizarCCL/TARSKI.lean) — TARSKI proofs
- [`MizarCCL/XBOOLE_0.lean`](MizarCCL/XBOOLE_0.lean) — Boolean definitions
- [`MizarCCL/XBOOLE_1.lean`](MizarCCL/XBOOLE_1.lean) — Boolean theorems
- [`MizarCCL/ENUMSET1.lean`](MizarCCL/ENUMSET1.lean) — enumerated sets
- [`MizarCCL/XTUPLE_0.lean`](MizarCCL/XTUPLE_0.lean) — pairs, tuples, projections
- [`MizarCCL/XREGULAR.lean`](MizarCCL/XREGULAR.lean) — regularity consequences
- [`MizarCCL/ZFMISC_1.lean`](MizarCCL/ZFMISC_1.lean) — power set and products
- [`MizarCCL/SUBSET_1.lean`](MizarCCL/SUBSET_1.lean) — elements and subsets
- [`MizarCCL/SETFAM_1.lean`](MizarCCL/SETFAM_1.lean) — families of sets
- [`MizarCCL/RELAT_1.lean`](MizarCCL/RELAT_1.lean) — relations
- [`MizarCCL/FUNCT_1.lean`](MizarCCL/FUNCT_1.lean) — functions
- [`MizarCCL/GRFUNC_1.lean`](MizarCCL/GRFUNC_1.lean) — graphs of functions
- [`MizarCCL/RELAT_2.lean`](MizarCCL/RELAT_2.lean) — properties of binary relations
- [`MizarCCL/ORDINAL1.lean`](MizarCCL/ORDINAL1.lean) — ordinal numbers
- [`MizarCCL/WELLORD1.lean`](MizarCCL/WELLORD1.lean) — well-ordering relations
- [`MizarCCL/RELSET_1.lean`](MizarCCL/RELSET_1.lean) — relations defined on sets
- [`MizarCCL/PARTFUN1.lean`](MizarCCL/PARTFUN1.lean) — partial functions
- [`MizarCCL/MCART_1.lean`](MizarCCL/MCART_1.lean) — tuples, projections, products
- [`MizarCCL/WELLORD2.lean`](MizarCCL/WELLORD2.lean) — Zermelo and choice
- [`MizarCCL/FUNCT_2.lean`](MizarCCL/FUNCT_2.lean) — functions from a set to a set
- [`MizarCCL/BINOP_1.lean`](MizarCCL/BINOP_1.lean) — binary operations
- [`MizarCCL/DOMAIN_1.lean`](MizarCCL/DOMAIN_1.lean) — domains and products
- [`MizarCCL/MULTOP_1.lean`](MizarCCL/MULTOP_1.lean) — multi-argument operations
- [`MizarCCL/FUNCT_3.lean`](MizarCCL/FUNCT_3.lean) — operations on functions
- [`MizarCCL/FUNCOP_1.lean`](MizarCCL/FUNCOP_1.lean) — ops applied to functions
- [`MizarCCL/FUNCT_4.lean`](MizarCCL/FUNCT_4.lean) — function modification
- [`MizarCCL/ORDINAL2.lean`](MizarCCL/ORDINAL2.lean) — ordinal sequences and arithmetic
- [`MizarCCL/ORDINAL3.lean`](MizarCCL/ORDINAL3.lean) — ordinal arithmetic
- [`MizarCCL/WELLSET1.lean`](MizarCCL/WELLSET1.lean) — Zermelo's theorem
- [`MizarCCL/SYSREL.lean`](MizarCCL/SYSREL.lean) — binary relation properties
- [`MizarCCL/FINSET_1.lean`](MizarCCL/FINSET_1.lean) — finite sets
- [`MizarCCL/FINSUB_1.lean`](MizarCCL/FINSUB_1.lean) — Boolean domains
- [`MizarCCL/PARTFUN2.lean`](MizarCCL/PARTFUN2.lean) — partial functions between domains
- [`MizarCCL/ORDERS_1.lean`](MizarCCL/ORDERS_1.lean) — partially ordered sets
- [`MizarCCL/SETWISEO.lean`](MizarCCL/SETWISEO.lean) — semilattice operations on finite subsets
- [`MizarCCL/FRAENKEL.lean`](MizarCCL/FRAENKEL.lean) — function domains and Fraenkel operator
- [`MizarCCL/CARD_1.lean`](MizarCCL/CARD_1.lean) — cardinal numbers
- [`MizarCCL/FUNCT_5.lean`](MizarCCL/FUNCT_5.lean) — currying and uncurrying
- [`MizarCCL/CLASSES1.lean`](MizarCCL/CLASSES1.lean) — Tarski's classes and ranks
- [`MizarCCL/PBOOLE.lean`](MizarCCL/PBOOLE.lean) — many-sorted sets
- [`MizarCCL/CARD_3.lean`](MizarCCL/CARD_3.lean) — König's theorem
- [`Challenge.lean`](Challenge.lean) — Palomar statements
- [`Solution.lean`](Solution.lean) — re-export of the proofs

### 45. `FUNCT_6` (`MizarCCL/FUNCT_6.lean`)

Translates `vendor/mml/funct_6.miz` (index 42 in `mizarccl_translation_order.yaml`): all 60 theorems (`th1`–`th60`, zero canceled slots), 10 definitions (`def1`–`def10`: `SubFuncs`, `doms`, `rngs`, `meet`, `apply2`, `prodFun`, `Frege`, `FuncsL`, `FuncsR`, `commute`), 5 lemmas (`lm1`–`lm5`), and registrations. Covers pointwise domains/ranges and intersection of function families, Cartesian products of function families (`prodFun`), Frege's higher-order function combinator (`Frege`), left/right composition maps (`FuncsL`, `FuncsR`), and argument-commutation (`commute`) on curried function spaces.

### 46. `ARYTM_3` (`MizarCCL/ARYTM_3.lean`)

Translates `vendor/mml/arytm_3.miz` (index 43 in `mizarccl_translation_order.yaml`): all 95 theorems (`th1`–`th95`, zero canceled slots), 13 definitions (`def1`–`def13`: `one`, `areRelativePrime`, `divides`, `lcm`, `hcf`, `RED`, `RATplus`, `numerator`, `denominator`, `quotient`, `add`, `mul`, `le` / `lt`), 5 lemmas (`lm1`–`lm5`), scheme `sch_DisNat`, registrations, and redefinitions. Constructs the non-negative rationals `RAT+` on `TarskiSet` from natural ordinals, lowest-terms fractions, addition, multiplication, and order.

### 47. `ARYTM_2` (`MizarCCL/ARYTM_2.lean`)

Translates `vendor/mml/arytm_2.miz` (index 44 in `mizarccl_translation_order.yaml`): all 21 theorems (`th1`–`th21`, zero canceled slots), 9 definitions (`def1`–`def9`: `DEDEKIND_CUTS`, `REALplus`, `DEDEKIND_CUT`, `GLUED`, `le` / `lt`, `cutAdd`, `cutMul`, `add`, `mul`), 47 lemmas (`lm1`–`lm47`), and registrations. Constructs the non-negative reals `REAL+` via Dedekind cuts of `RAT+`, proving Dedekind completeness (`th8`), subtraction (`th9`), cancellation (`th11`), distributivity (`th13`), and reciprocals (`th14`).

### 48. `ARYTM_1` (`MizarCCL/ARYTM_1.lean`)

Translates `vendor/mml/arytm_1.miz` (index 45 in `mizarccl_translation_order.yaml`): all 28 theorems (`th1`–`th28`, zero canceled slots), 2 definitions (`def1`–`def2`: truncated subtraction `subPlus` `x -' y` and signed subtraction `sub` `x - y`), and 14 lemmas (`lm1`–`lm14`) on `REAL+`.

### 49. `NUMBERS` (`MizarCCL/NUMBERS.lean`)

Translates `vendor/mml/numbers.miz` (index 46 in `mizarccl_translation_order.yaml`): all 33 theorems (`th1`–`th33`, zero canceled slots), 5 definitions (`def1`–`def5`: `REAL`, `COMPLEX`, `RAT`, `INT`, `ExtREAL`), 15 lemmas (`lm1`–`lm15`), redefinitions, and non-emptiness / infinitude registrations. Establishes the strict inclusion chain `NAT ⊂ INT ⊂ RAT ⊂ REAL ⊂ COMPLEX` (including irrationality of `√2` in `th2`) and `REAL ⊂ ExtREAL`.

### 50. `ARYTM_0` (`MizarCCL/ARYTM_0.lean`)

Translates `vendor/mml/arytm_0.miz` (index 47 in `mizarccl_translation_order.yaml`): all 25 theorems (`th1`–`th25`, zero canceled slots), 5 definitions (`def1`–`def5`: real addition `add`, multiplication `mul`, additive inverse `opp`, multiplicative inverse `inv`, and complex constructor `mkComplex` `[*x,y*]`), and 3 lemmas (`lm1`–`lm3`). Establishes the field laws on `NUMBERS.REAL` and the decomposition of `NUMBERS.COMPLEX` into pairs of reals.

### 51. `XCMPLX_0` (`MizarCCL/XCMPLX_0.lean`)

Translates `vendor/mml/xcmplx_0.miz` (index 48 in `mizarccl_translation_order.yaml`): all 9 definitions (`def1`–`def9`: imaginary unit `i`, `isComplex`, `isZero`, `add`, `mul`, `neg`, `inv`, `sub`, `div`), 4 lemmas (`lm1`–`lm4`), and all cluster registrations (0 theorems, zero canceled slots). Constructs complex field arithmetic on `NUMBERS.COMPLEX` and proves its agreement with `ARYTM_0` on `NUMBERS.REAL`.

### 52. `XXREAL_0` (`MizarCCL/XXREAL_0.lean`)

Translates `vendor/mml/xxreal_0.miz` (index 49 in `mizarccl_translation_order.yaml`): all 50 theorems (`th1`–`th50`, zero canceled slots), 11 definitions (`def1`–`def11`: `isExtReal`, `posInfty` `+infty`, `negInfty` `-infty`, `ExtREAL` redefinition, order `le`/`lt`, sign attributes `isPositive`/`isNegative`/`isZero`, `min`, `max`, and `IFGT`), 9 lemmas (`lm1`–`lm9`), and all cluster registrations. Establishes the total order and distributive lattice laws on `NUMBERS.ExtREAL`.

### 53. `XREAL_0` (`MizarCCL/XREAL_0.lean`)

Translates `vendor/mml/xreal_0.miz` (index 50 in `mizarccl_translation_order.yaml`): both definitions (`def1`: `isReal`; `def2`: truncated real difference `subPlus` `r -' s`), lemmas `lm1`–`lm20`, and all real-closure and sign-preservation cluster registrations (0 theorems, zero canceled slots). Establishes ordered-field monotonicity and sign rules on `NUMBERS.REAL`.

## 54. `XCMPLX_1` — Complex Numbers — Basic Theorems (`MizarCCL/XCMPLX_1.lean`)

Translates `vendor/mml/xcmplx_1.miz` (index 51 of 368). Proves all 235 theorems (`th1`–`th235`, 0 canceled) and all 19 lemmas (`lm1`–`lm19`) governing field arithmetic on `NUMBERS.COMPLEX`: associativity, cancellation, distributivity, subtraction and negation identities, division and fraction algebra (common denominators, compound fractions, cross-multiplication), reciprocals, zero-product cancellation, and small-numeral identities (`2`, `3`, `4`, `5` via `CARD_1`).

## 55. `XREAL_1` — Real Numbers — Basic Theorems (`MizarCCL/XREAL_1.lean`)

Translates `vendor/mml/xreal_1.miz` (index 52 of 368). Proves all 237 theorems (`th1`–`th237`, 0 canceled), all 38 local lemmas (`lm1`–`lm38`), and the `Element of REAL -> ext-real` cluster registration, establishing the ordered-field inequality calculus on `NUMBERS.REAL`, density and limit-bound theorems on `NUMBERS.ExtREAL` (`th227`–`th229`), and identities/inequalities for truncated real difference `-'` (`th232`–`th237`).

## 56. `AXIOMS` — Strong arithmetic of real numbers (`MizarCCL/AXIOMS.lean`)

Translates `vendor/mml/axioms.miz` (index 53 of 368). Proves all 4 theorems (`th1`–`th4`, 0 canceled) and all 4 local lemmas (`lm1`–`lm4`): Dedekind completeness of `NUMBERS.REAL` (`th1`), closure of `ORDINAL1.omega` (`NAT`) under complex/real addition (`th2`), induction for subsets of `REAL` containing `0` and closed under `+ 1` (`th3`), and `k = { i ∈ NAT | i < k }` (`th4`).

## 57. `REAL_1` — Basic Properties of Real Numbers (`MizarCCL/REAL_1.lean`)

Translates `vendor/mml/real_1.miz` (index 54 of 368). Covers the mode `Real` (`Element of REAL`), both cluster registrations, all 10 arithmetic redefinitions returning `Real`, and theorem `th1` (`REAL+ = { r ∈ REAL | 0 ≤ r }`, 0 canceled).

## 58. `SQUARE_1` — Some Properties of Real Numbers (`MizarCCL/SQUARE_1.lean`)

Translates `vendor/mml/square_1.miz` (index 55 of 368). Covers scheme `sch_RealContinuity`, definitions `sq` (`def1`) and `sqrt` (`def2`, constructed via Dedekind continuity), all 9 local lemmas (`lm1`–`lm9`), all 59 theorems (`th1`–`th59`, 0 canceled), and all `min`/`max`/`sq`/`sqrt` registrations and redefinitions.

### `NAT_1` (The Fundamental Properties of Natural Numbers, index 56)
Formalized `vendor/mml/nat_1.miz` in `MizarCCL/NAT_1.lean`: all 60 theorems (`th1`–`th60`, 0 canceled), 3 definitions (`min*`, `sequence of X`, and sequence shift `s ^\ k`), local lemma `lm1`, all 18 induction, well-ordering, recursion, and descent schemes, and all cluster registrations and redefinitions.

## 59. `INT_1` — Integers (`MizarCCL/INT_1.lean`)

Translates `vendor/mml/int_1.miz` (index 57 of 368). Proves all 70 theorems (`th1`–`th37`, `th40`–`th72`; 2 canceled slots `th38`, `th39`), all 10 definitions (`def1`–`def10`: `INT` characterization, `isInteger`, `divides`, `are_congruent_mod`, `floor`, `ceil`, `frac`, `intDiv`, `intMod`), all 8 local lemmas (`lm1`–`lm8`, including the Archimedean property `lm8`), all 8 integer and finite induction/extremum schemes, and all cluster registrations and redefinitions.

## 60. `RAT_1` — Basic Properties of Rational Numbers (`MizarCCL/RAT_1.lean`)

Translates `vendor/mml/rat_1.miz` (index 58 of 368). Proves all 42 theorems (`th1`–`th3`, `th7`–`th45`; 3 canceled slots `th4`–`th6`), all 4 definitions (`def1`–`def4`: `RAT` characterization, `isRational`, `denominator`, `numerator`), all 7 local lemmas (`lm1`–`lm7`), and all field-closure cluster registrations for `RAT`, including density of `RAT` in `REAL` (`th7`) and lowest-terms canonical representation (`th27`–`th45`).

## 61. `MEMBERED` — On the Sets in Which All the Elements Are Numbers (`MizarCCL/MEMBERED.lean`)

Translates `vendor/mml/membered.miz` (index 59 of 368). Proves all 37 theorems (`th1`–`th37`, 0 canceled), all 7 attribute definitions (`isComplexMembered`, `isExtRealMembered`, `isRealMembered`, `isRationalMembered`, `isIntegerMembered`, `isNaturalMembered`, `isAddClosed`), all 18 predicate redefinitions (`⊆`, `=`, `meets`), all 6 typed separation schemes (`sch_CMSeparation`–`sch_NMSeparation`), and all cluster registrations for sets of numbers.

## 62. `VALUED_0` — Number-Valued Functions (`MizarCCL/VALUED_0.lean`)

Translates `vendor/mml/valued_0.miz` (index 60 of 368). Proves all 32 theorems (`th1`–`th32`, 0 canceled), all 18 definitions and redefinitions (`def1`–`def12` for number-valued relations and functions, `def13`–`def16` for monotonicity attributes, `def17` for subsequences, and `def18` for zeroed functions), local lemma `lm1`, and all cluster registrations.

## 63. `COMPLEX1` — The Complex Numbers (`MizarCCL/COMPLEX1.lean`)

Translates `vendor/mml/complex1.miz` (index 61 of 368). Proves all 80 theorems (`th1`–`th80`, 0 canceled), all 12 definitions and redefinitions (`Re`, `Im`, `one_r`, algebraic coordinate formulas, complex conjugate `conj`, modulus `cabs` / `abs`), all 26 local lemmas, and all cluster registrations including the triangle inequality and reverse triangle inequality.

## 64. `ABSVALUE` — Some Properties of Functions Modul and Signum (`MizarCCL/ABSVALUE.lean`)

Translates `vendor/mml/absvalue.miz` (index 62 of 368). Proves all 29 theorems (`th1`–`th18`, `th20`–`th30`; 1 canceled slot `th19`), both definitions (`def1` piecewise real absolute value, `def2` signum function `sgn`), and cluster registrations including `sgn x -> integer`.

## 65. `INT_2` — The Divisibility of Integers (`MizarCCL/INT_2.lean`)

Translates `vendor/mml/int_2.miz` (index 63 of 368). Proves all 34 theorems (`th1`–`th34`, 0 canceled), all 4 definitions (`lcm`, `gcd` with Bézout's identity, `are_relative_prime`, `isPrime`), all 9 local lemmas, Euclid's lemma (`th25`), primality of 2 and compositeness of 4 (`th28`–`th29`), and existence of prime divisors (`th31`).

## 66. `NAT_D` — Divisibility of Natural Numbers (`MizarCCL/NAT_D.lean`)

Translates `vendor/mml/nat_d.miz` (index 64 of 368). Proves all 70 theorems (`th1`–`th70`, 0 canceled), all 5 natural-number redefinitions (`div`, `mod`, `divides`, `lcm`, `gcd`) and `NAT` membership redefinitions (including `-'`), both local lemmas, and both schemes (`sch_Euklides` and `sch_INDI`).

## 67. `BINOP_2` — Binary Operations on Numbers (`MizarCCL/BINOP_2.lean`)

Translates `vendor/mml/binop_2.miz` (index 65 of 368). Proves all 10 theorems (`th1`–`th10`, 0 canceled), all 24 unary/binary operation definitions (`def1`–`def24`), all 22 uniqueness and existence schemes, all 12 unity lemmas (`lm1`–`lm12`), and commutativity, associativity, and `having_a_unity` registrations.

## 68. `XXREAL_1` — Intervals (`MizarCCL/XXREAL_1.lean`)

Translates `vendor/mml/xxreal_1.miz` (index 66 of 368). Proves the extended-real Dedekind completeness scheme `sch_Conti`, defines the four interval constructors (`def1`–`def4`), proves all cluster registrations (`ext-real-membered`, `real-membered`, `empty`, `non empty`), and proves all 428 theorems (`th1`–`th428`, 0 canceled).

## 69. `CARD_2` — Cardinal Numbers and Finite Sets (`MizarCCL/CARD_2.lean`)

Translates `vendor/mml/card_2.miz` (index 67 of 368). Defines cardinal addition, multiplication, and exponentiation (`def1`–`def3`), proves both finite-set extremality schemes (`sch_FinRegularity`, `sch_MaxFinSetElem`), proves all 10 local lemmas (`lm1`–`lm10`) and all 4 cluster registrations (including infinite cardinals being limit ordinals and finiteness of `Union f` and `product f`), and proves all 101 theorems (`th1`–`th101`, 0 canceled) covering finite and transfinite cardinal arithmetic, finite-set cardinality bounds, countability, and the infinite pigeonhole principle.

## 70. `XXREAL_2` — Extended Real Numbers: Bounds, Suprema, Infima, and Intervals (`MizarCCL/XXREAL_2.lean`)

Translates `vendor/mml/xxreal_2.miz` (index 68 of 368). Defines minorants, majorants, supremum, infimum, left/right ends, and boundedness predicates (`def1`–`def12`), proves the finite-intersection scheme `sch_FinInter`, all 4 local lemmas (`lm1`–`lm3`, `lm5`), all cluster registrations (including finite nonempty sets having left/right ends, bounded integer sets having ends and real-bounded integer sets being finite), and all 96 theorems (`th1`–`th96`, 0 canceled).

## 71. `XXREAL_3` — Basic Operations on Extended Real Numbers (`MizarCCL/XXREAL_3.lean`)

Translates `vendor/mml/xxreal_3.miz` (index 69 of 368). Defines extended real addition, negation, subtraction, multiplication, inversion, and division (`def1`–`def6` and `extDiv`), proves all 27 local lemmas (`lm1`–`lm27`), all sign/realness/order cluster registrations, and all 105 theorems (`th1`–`th105`, 0 canceled).

## 72. `MEMBER_1` — Operations on Sets of Numbers (`MizarCCL/MEMBER_1.lean`)

Translates `vendor/mml/member_1.miz` (index 70 of 368). Defines all 24 pointwise set and scalar-set arithmetic operations over extended reals and complex numbers (`def1`–`def24`), proves all 5 local lemmas (`lm1`–`lm5`), all cluster registrations (emptiness, non-emptiness, number-type closures, and real-set compatibility), and all 235 theorems (`th1`–`th235`, 0 canceled).

## 73. `SUPINF_1` — Infimum and Supremum of the Set of Real Numbers (`MizarCCL/SUPINF_1.lean`)

Translates `vendor/mml/supinf_1.miz` (index 71 of 368). Defines `SetMajorant`, `SetMinorant`, `SUP`, and `INF` (`def1`–`def4`) along with `isR_eal` and `isBoolDomain`, proves all 5 cluster registrations, and proves all 9 theorems (`th1`–`th9`, 0 canceled) including `sup X = inf SetMajorant(X)`, `inf X = sup SetMinorant(X)`, `sup (union F) = sup (SUP F)`, and `inf (union F) = inf (INF F)`.

## 74. `QUIN_1` — Quadratic Inequalities (`MizarCCL/QUIN_1.lean`)

Translates `vendor/mml/quin_1.miz` (index 72 of 368). Defines the quadratic discriminant `delta(a, b, c) = b^2 - 4 * a * c` (`def1`) with its complex/real cluster registrations (`delta_isComplex`, `delta_isReal`, `delta_REAL`), and proves all 27 theorems (`th1`–`th27`, 0 canceled): completing the square (`th1`), definite quadratics (`th2`–`th5`), discriminant bounds (`th6`–`th13`), quadratic roots and factorization (`th14`–`th16`, `th20`), and the full sign classification of quadratic inequalities for `delta = 0` and `delta > 0` (`th17`–`th19`, `th21`–`th27`).

## 75. `REALSET1` — Group and Field Definitions (`MizarCCL/REALSET1.lean`)

Translates `vendor/mml/realset1.miz` (index 73 of 368). Defines binary-operation-preserving subsets (`isPreserv`, `def1`), restricted binary operations `R||A` (`def2`), `is_Bin_Op_Preserv` (`def3`), `isPresv` (`def4`), `F|||A` (`def5`), `isDnT` (`def6`), and `F!(A, x)` (`def7`), proves all 3 cluster registrations, and proves all 8 theorems (`th1`–`th8`, 0 canceled).

## 76. `CLASSES2` — Universal Classes (`MizarCCL/CLASSES2.lean`)

Translates `vendor/mml/classes2.miz` (index 74 of 368). Defines `isUniversal` and `isUniverse` (`def1`), `FinSETS` (`def2`), `SETS` (`def3`), `UniverseClosure` (`def4`), and the transfinite hierarchy `UNIVERSE` (`def5`), proves all 7 local lemmas (`lm1`–`lm7`) and cluster registrations, and proves all 73 theorems (`th1`–`th73`, 0 canceled), including `On W = card W` (`th9`), `Rank (card W) = W` for universal classes (`th31`), `Rank ω` is Tarski and `FinSETS = Rank ω` unconditionally in ZFC (`th62`–`th64`), and `A ∈ B ↔ UNIVERSE A ∈ UNIVERSE B` (`th70`).

## 77. `ORDINAL4` — Increasing and Continuous Ordinal Sequences (`MizarCCL/ORDINAL4.lean`)

Translates `vendor/mml/ordinal4.miz` (index 75 of 368). Defines transfinite sequence concatenation `concat` (`def1`), universe-bounded ordinals and sequences (`isOrdinalOf`, `isOrdinalSequenceOf`, `zeroOf`, `oneOf`, and closure under application, composition, successor, ordinal addition, and ordinal multiplication), proves both schemes (`sch_CriticalNumber` for fixed points of normal ordinal operations and `sch_UOSLambda`) and all cluster registrations, and proves all 38 theorems (`th1`–`th38`, 0 canceled), covering limits of increasing/continuous sequences (`th8`, `th14`, `th17`), ordinal exponentiation laws (`th20`–`th32`, including `exp(C, A +^ B) = exp(C, B) *^ exp(C, A)` and `exp(exp(C, A), B) = exp(C, B *^ A)`), fixed points in universes containing `ω` (`th36`), and cofinality transitivity and limit preservation (`th37`–`th38`).

## 78. `FINSEQ_1` — Segments of Natural Numbers and Finite Sequences (`MizarCCL/FINSEQ_1.lean`)

Translates `vendor/mml/finseq_1.miz` (index 76 of 368). Defines initial natural-number segments `Seg n` (`def1`), finite sequences `isFinSequence` (`def2`), length `len` (`def3`), typed sequences `isFinSequenceOf` (`def4`), `<*x*>` (`def5`/`def8`), `<*>D` (`def6`), concatenation `p ^ q` (`def7`), `<*x,y*>` (`def9`), `<*x,y,z*>` (`def10`), Kleene star `D*` (`def11`), finite subsequences (`def12`), canonical enumeration `Sgm X` (`def13`) and compaction `Seq p9` (`def14`), prefix restriction `p | m` (`def15`), reflexive-transitive closure `R[*]` (`def16`), and `isFinSequenceMembered` (`def18`), proves all 6 schemes (`sch_SeqEx`, `sch_SeqLambda`, `sch_IndSeq`, `sch_SepSeq`, `sch_SeqDEx`, `sch_FinSegRng`) and all cluster registrations, and proves all 90 theorems (`th1`–`th90`, 0 canceled).

## 79. `RECDEF_1` — Recursive Definitions (`MizarCCL/RECDEF_1.lean`)

Translates `vendor/mml/recdef_1.miz` (index 77 of 368). Provides `lm1`, the natural-valued function redefinition `redef_naturalValued_apply`, and all 18 recursion schemes on `NAT` and finite sequences (`RecEx`, `RecExD`, `FinRecEx`, `FinRecExD`, `SeqBinOpEx`, `LambdaSeqBinOpEx`, `FinRecUn`, `FinRecUnD`, `SeqBinOpUn`, `LambdaSeqBinOpUn`, `DefRec`, `LambdaDefRec`, `DefRecD`, `LambdaDefRecD`, `SeqBinOpDef`, `LambdaSeqBinOpDef`, `SeqExD`, `FinRecExD2`).

## 80. `VALUED_1` — Properties of Number-Valued Functions (`MizarCCL/VALUED_1.lean`)

Translates `vendor/mml/valued_1.miz` (index 78 of 368). Defines pointwise complex/real/rational/integer/natural function arithmetic (`fadd`, `sadd`, `fsubr`, `fmul`, `smul`, `fneg`, `finv`, `fsq`, `fsub`, `fdiv`, `fabs`), `Shift(p, k)`, and finite `NAT`-defined function location operators (`LastLoc`, `CutLastLoc`, `FirstLoc`), proves all 39 theorems (`th1`–`th39`, 0 canceled), and provides all cluster registrations.

## 81. `FINSEQ_2` — Tuples, Projections and Cartesian Products of Finite Sequences

- **Module:** `MizarCCL/FINSEQ_2.lean` (index 79 in `mizarccl_translation_order.yaml`).
- **Contents:** 146 theorems (`th1`–`th146`), 7 definitions (`idseq`, `constSeq` `i |-> a`, `isFinSequenceSetOf`, `isTupleOf`, `tuplesOn` `i-tuples_on D`, `manySortedProd` `M#`, `starMapsTo` `*-->a`), 2 schemes (`sch_SeqLambdaD`, `sch_IndSeqD`), and cluster registrations covering segment min/max arithmetic, finite sequence induction and lambda construction, function-composition and pointwise binary-operation lifting (`F.:(p,q)`, `F[;](a,p)`, `F[:](p,a)`), fixed-length tuple sets (`i-tuples_on D = Funcs(Seg i, D)`), many-sorted products `M#`, and `Shift` inclusion (`th146`).
- **Verification:** Full `lake build` succeeds cleanly (0 errors, 0 warnings on `FINSEQ_2`); no `sorry`/`admit`/`axiom`; `#print axioms` confirms only `[propext, Classical.choice, Quot.sound]`.

## 82. `SEQ_1` — Real Sequences and Basic Operations on Them

- **Module:** `MizarCCL/SEQ_1.lean` (index 80 in `mizarccl_translation_order.yaml`).
- **Contents:** 54 theorems (`th1`–`th56`; `th28` and `th34` canceled in MML), 2 definitions (`isRealSequence` mode `Real_Sequence`, `isNonZero`), 1 redefinition (`redef_realValued_apply`), 1 registration (`nonZero_partFunc_NAT_REAL_exists`), 4 schemes (`sch_ExRealSeq`, `sch_PartFuncExD9`, `sch_LambdaPFD9`, `sch_UnPartFuncD9`), and 1 lemma (`lm1`), covering pointwise ring/field/absolute-value algebra on real sequences built over `VALUED_1`.
- **Verification:** Full `lake build` succeeds cleanly (0 errors, 0 warnings on `SEQ_1`); no `sorry`/`admit`/`axiom`; `#print axioms` confirms only `[propext, Classical.choice, Quot.sound]`.

## 83. `COMSEQ_1` — Complex Sequences and Basic Operations on Them

- **Module:** `MizarCCL/COMSEQ_1.lean` (index 81 in `mizarccl_translation_order.yaml`).
- **Contents:** 49 theorems (`th1`–`th50`; `th28` canceled in MML), 2 definitions (`isComplexSequence` mode `Complex_Sequence`, `isNonZero` synonym), 1 scheme (`sch_ExComplexSeq`), and 1 registration (`nonZero_complexSequence_exists`), covering pointwise ring/field/modulus algebra on complex sequences built over `VALUED_1` and `SEQ_1`.
- **Verification:** Full `lake build` succeeds cleanly (0 errors, 0 warnings on `COMSEQ_1`); no `sorry`/`admit`/`axiom`; `#print axioms` confirms only `[propext, Classical.choice, Quot.sound]`.

## 84. `XBOOLEAN` — On the Arithmetic of Boolean Values

- **Module:** `MizarCCL/XBOOLEAN.lean` (index 82 in `mizarccl_translation_order.yaml`).
- **Contents:** 147 theorems (`th1`–`th147`, 0 canceled), 12 definitions (`FALSE`, `TRUE`, `isBoolean`, `bnot`, `band`, `bor`, `bimp`, `biff`, `bnand`, `bnor`, `bxor`, `bdiff`), and all cluster registrations for two-valued Boolean arithmetic over `{0, 1}`.
- **Verification:** Full `lake build` succeeds cleanly (0 errors, 0 warnings on `XBOOLEAN`); no `sorry`/`admit`/`axiom`; `#print axioms` confirms only `[propext, Classical.choice, Quot.sound]`.

### 85. `EQREL_1` (Equivalence Relations, index 83)
Translated `vendor/mml/eqrel_1.miz` into `MizarCCL/EQREL_1.lean`: all 70 numbered theorems (`th1`–`th70`, 0 canceled), 14 definitions (`nabla` / `def1`, `isTolerance`, `isEquivalenceRelation`, `eqJoin` / `def2`, `Class`, `Classes` / `def3`, `isPartition` / `def4`, `SmallestPartition` / `def5`, `EqClass` / `def6`, `isFamilyClass`, `isPartitionMembered` / `def7`, `isPartFamily`, `Intersection` / `def8`, `proj` / `def9`), 1 scheme (`sch_ExEqRel`), 3 lemmas (`lm1`–`lm3`), and registrations. Full `lake build` succeeds with zero errors/warnings and standard axioms only.

### 86. `COMSEQ_2` (Convergent Complex Sequences, index 84)
Translated `vendor/mml/comseq_2.miz` into `MizarCCL/COMSEQ_2.lean`: all 31 active theorems (`th1`–`th10`, `th12`, `th14`, `th16`, `th18`, `th20`, `th22`, `th24`, `th26`, `th28`, `th30`, `th32`–`th35`, `th37`–`th39`, `th41`–`th43`, `th45`; 14 canceled in MML), 6 definitions (`conj` / `def1`, redef `def2`, `isBounded` / `def3`, redef `def4`, `isConvergent` / `def5`, `lim` / `def6`), and all cluster registrations. Full `lake build` succeeds with zero errors/warnings and standard axioms only.

### 87. `SEQ_2` (Convergent Sequences and the Limits of Sequences, index 85)
Translated `vendor/mml/seq_2.miz` into `MizarCCL/SEQ_2.lean`: all 35 numbered theorems (`th1`–`th35`, 0 canceled), 6 active definitions (`isBoundedAbove` / `def1`, `isBoundedBelow` / `def2`, redefinitions `def3`, `def4`, `def6`, `lim` / `def7`; `def5` canceled in MML), and all cluster registrations. Full `lake build` succeeds with zero errors/warnings and standard axioms only.

## 88. `FINSEQOP` — Binary Operations on Finite Sequences (index 86)

Translated `vendor/mml/finseqop.miz` into `MizarCCL/FINSEQOP.lean` (~1,495 lines) with all 4 definitions (`isInverseOpWrt` `def1`, `isHavingAnInverseOp` `def2`, `theInverseOpWrt` `def3`, `binComp` `F*(f,g)` `def4`) and all 89 numbered theorems (`th1`–`th89`, 0 canceled): empty-domain lifting (`th1`–`th4`), constant-function lifting (`th5`–`th7`), composition and pointwise binary operations on finite-sequence concatenations, singletons, and constant tuples (`th8`–`th23`), algebraic laws (associativity, commutativity, distributivity, homomorphisms, unities, and idempotency) lifted to function spaces (`th24`–`th57`), inverse operations in monoids/groups (`th58`–`th68`), and induced binary-operation lifting on `i-tuples_on D` and `Funcs(C, D)` (`th69`–`th89`).

### 89. `FINSEQ_3` (Non-contiguous Substrings and One-to-one Finite Sequences, index 87)
Translated `vendor/mml/finseq_3.miz` into `MizarCCL/FINSEQ_3.lean` (~2,830 lines): all 150 active numbered theorems (`th1`–`th152`, with `th27`–`th28` canceled in MML) and all 4 definitions (`subseqDiff` `p - A` / `def1`, `Del` / `def2`, `ExtendRel` / `def3`, `isRepresentativesFS` / `def4`), covering segments and cardinality (`th1`–`th20`), finite-sequence domains, lengths, cuts, and concatenations (`th21`–`th59`), non-contiguous difference subsequences (`th60`–`th91`), one-to-one finite sequences (`th92`–`th103`), element deletion `Del(p, k)` (`th104`–`th114`), typed finite sequences, `ExtendRel`, representatives, and `product`/`doms`/`rngs`/`Union`/`meet`/`Frege`/`Funcs` on small tuples (`th115`–`th152`). Full `lake build` succeeds with zero errors/warnings and standard axioms only.

### 90. `MARGREL1` (Many-Argument Relations, index 88)
Translated `vendor/mml/margrel1.miz` into `MizarCCL/MARGREL1.lean` (~660 lines): all 21 active numbered theorems (`th1`–`th9`, `th11`–`th22`; `th10` canceled in MML), all 3 schemes (`sch_relexist`, `sch_relDexist`, `sch_relDexist2`), and all 26 definitions/redefinitions (`def1`–`def26`) covering FinSequence-membered `with_common_domain` relations, `the_arity_of`, `relations_on D`, `empty_rel(D)`, `BOOLEAN = {0, 1}`, `ALL`, boolean-valued functions (`'not' p`, `p '&' q`), homogeneous and quasi-total partial functions `PartFunc of A*, A`, `PFuncFinSequence`, `arity(f)`, and `PFuncsDomHQN`. Full `lake build` succeeds with zero errors/warnings and standard axioms only.

### 91. `TOLER_1` (Relations of Tolerance, index 89)
Translated `vendor/mml/toler_1.miz` into `MizarCCL/TOLER_1.lean` (~580 lines): all 40 numbered theorems (`th1`–`th40`, 0 canceled), all 4 definitions (`isTolSet` / `def1`, `isTolClassLike` / `def2`, `TolSets` / `def3`, `TolClasses` / `def4`), modes/synonyms `isTolClass` and `neighbourhood`, scheme `sch_ToleranceEx`, and cluster registrations for empty relations and `T |_2 Y`, including Kuratowski–Zorn extension of every tolerance set to a tolerance class (`th19`). Full `lake build` succeeds with zero errors/warnings and standard axioms only.

### 92. `TREES_1` (Introduction to Trees, index 90)
Translated `vendor/mml/trees_1.miz` into `MizarCCL/TREES_1.lean` (~1,440 lines): all 56 numbered theorems (`th1`–`th56`, 0 canceled) and all 14 definitions (`def1`–`def14`), covering prefixes and `ProperPrefixes` (`th1`–`th18`), `Tree-like` sets, `Tree` closure under union/intersection, `elementary_tree`, `Leaves`, subtrees `T|p`, and tree replacement `T with-replacement (p, T1)` (`th19`–`th33`), equipotence `card (ProperPrefixes p) = len p` (`th34`–`th35`), prefix antichains, finite-tree `height` and `width` (`th36`–`th55`), and `TrivialInfiniteTree` equipotent to `NAT` (`th56`). Full `lake build` succeeds with zero errors/warnings and standard axioms only.

### 93. `FINSEQ_4` (index 91)

- **File**: `MizarCCL/FINSEQ_4.lean` (1,947 lines)
- **Definitions (8)**: `isOneToOneAt` (`def1`), `justOnceValues` (`def2`), `invAt` (`def3`), `indexOf` (`def4`), `prefixBefore` (`def5`), `suffixAfter` (`def6`), `quadSeq` (`def7`), `quintSeq` (`def8`).
- **Theorems (89 active, 2 canceled)**: `th1`–`th76`, `th78`, `th80`–`th91` (`th77` and `th79` canceled in MML), covering single-value preimages, first-occurrence indexing, prefix/suffix splitting around a value, finite bijection and pigeonhole theorems, `/.` accessors, 4- and 5-tuples, and equivalence-class / partition cardinality comparisons.
- **Schemes (2)**: `sch_Sch1`, `sch_PiLambdaD`.
- **Verification**: Full `lake build` green (99 jobs, 0 errors, 0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` depends only on `[propext, Classical.choice, Quot.sound]`.

### 94. `FINSOP_1` (Binary Operations Applied to Finite Sequences, index 92)

- **File**: `MizarCCL/FINSOP_1.lean` (1,383 lines)
- **Definitions (1) & Redefinitions (2)**: `foldOp` (`g "**" F`, `def1`), `override_isFunctionOf`, `findom_mem_Fin`.
- **Theorems (21, 0 canceled)**: `th1`–`th21`, covering step-function witness existence and uniqueness (`th1`–`th2`), equivalence with `SETWISEO.setwiseFold` (`th3`), append/prepend/concatenation folding (`th4`–`th6`), permutation and injective range invariance (`th7`–`th8`), pointwise operation distribution (`th9`), empty/singleton/pair/constant/length-1/length-2 folds (`th10`–`th16`, `th20`–`th21`), and left/right distributivity and composition (`th17`–`th19`).
- **Verification**: Full `lake build` green (100 jobs, 0 errors, 0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` depends only on `[propext, Classical.choice, Quot.sound]`.

### 95. `SETWOP_2` (Semigroup Operations on Finite Subsets, index 93)

- **File**: `MizarCCL/SETWOP_2.lean` (1,784 lines)
- **Definitions (1) & Redefinitions (2)**: `padSeq` (`[#](p, d)`, `def1`), `finSeg_mem_Fin`, `def2`.
- **Theorems (41, 0 canceled)**: `th1`–`th41`, covering disjoint-union folding without idempotency (`th1`–`th4`), bijective reindexing and restriction invariance (`th5`–`th8`), interchange, distributivity, homomorphism, and inverse-operation laws for `setwiseFold` (`th9`–`th19`), padding `[#](p, d)` (`th20`–`th24`), and constant-sequence, homomorphism, interchange, and distributivity laws for `FINSOP_1.foldOp` on finite sequences and `i`-tuples (`th25`–`th41`).
- **Verification**: Full `lake build` green (101 jobs, 0 errors, 0 warnings), 0 `sorry`/`admit`/`axiom`, `#print axioms` depends only on `[propext, Classical.choice, Quot.sound]`.

### 96. `RFUNCT_1` — Partial Functions from a Domain to the Set of Real Numbers (index 94)
- **Module**: `MizarCCL/RFUNCT_1.lean` (1,927 lines).
- **Contents**: 2 definitions (partial quotient `pdiv` / `f1 / f2` and partial reciprocal `pinv` / `f^` with zero-preimage excision `dom f \ f"{0}`), 5 partial-function redefinitions (`COMPLEX`, `REAL`, and characteristic function `chi(X, C)`), and all 94 theorems (`th1`–`th94`) covering zero preimages, algebraic ring/division/reciprocal identities, restriction compatibility, totality, characteristic function algebra, boundedness (above, below, two-sided), and constant functions.

### 97. `RVSUM_1` — The Sum and Product of Finite Sequences of Real Numbers (index 95)
- **Module**: `MizarCCL/RVSUM_1.lean` (2,339 lines).
- **Contents**: 6 definitions (`sqrreal`, `rmultreal`, `Sum`, `Product`, inner product `dot` / `|(x, y)|`, and `areOrthogonal`), 19 redefinitions (real finite-sequence and `i`-tuple typing and `FUNCOP_1`/`FUNCT_1` operator equivalences), and all 145 theorems (`th1`–`th145`) covering pointwise real-sequence algebra, `Sum` and `Product` linearity/monotonicity/positivity, the Cauchy-Schwarz inequality (`th92`), inner-product bilinearity and orthogonality (`th114`–`th136`), and concatenation/subsequence identities (`th137`–`th145`).

### 98. `NEWTON` — Factorial and Newton Coefficients (index 96)
- **Module**: `MizarCCL/NEWTON.lean` (1,907 lines).
- **Contents**: 8 definitions (`pow` / `x |^ n`, `fact` / `n!`, `choose` / `n choose k`, `inPower` / `(a, b) In_Power n`, `newtonCoeff` / `Newton_Coeff n`, `SetPrimes`, `SetPrimenumber`, `primenumber`), 1 mode (`isPrimeNat`), 5 redefinitions, 1 scheme (`sch_Euklides9`), and all 89 theorems (`th1`–`th89`) covering exponentiation, factorials, Pascal's identity (`th22`), hockey-stick identity (`th26`), the binomial theorem (`th30`), `lcm`/`gcd` lattice identities (`th43`–`th62`), Bézout's identity (`th67`), Euclid's infinitude of primes (`th72`, `th79`), Euclid's lemma (`th80`), and unique 2-adic factorization (`th88`).

### 99. `CARD_4` — Countable Sets and Hessenberg's Theorem (index 97)
`MizarCCL/CARD_4.lean` (1256 lines) formalizes all 24 theorems (`th1`–`th24`, 0 canceled) and 3 Fraenkel countability schemes (`sch_FraenCoun1`–`sch_FraenCoun3`) of `vendor/mml/card_4.miz`. Countable sets are closed under subsets, finite sets, products (`th7`), fixed-length tuples (`th10`), countable indexed unions (`th11`), and finite sequences `D*` (`th13`), anchored by a self-contained proof of `NAT × NAT ≈ NAT` (`th5`) via the pairing polynomial `2 * n + (n + m) * (n + m + 1)`. For arbitrary infinite cardinals, Hessenberg's theorem `M * M = M` (`th15`) is proved directly by Kuratowski–Zorn (`ORDERS_1.th65`) over partial bijections `f : A × A → A` extending `omega × omega → omega`, yielding cardinal absorption (`th16`–`th19`), strict monotonicity (`th20`), `omega * card X = card X` (`th21`–`th22`), and `card (n-tuples_on D) = card D = card (D*)` (`th23`–`th24`).

### 100. `CARD_5` — On Powers of Cardinals (index 98)
`MizarCCL/CARD_5.lean` (1588 lines) formalizes all 39 theorems (`th1`–`th39`, 0 canceled), 3 definitions (cofinality `cf` / `def1`, cardinal-power function `powerfuncOf` / `def2`, and regular-cardinal attribute `isRegular` / `def3`), and 1 mode (`isAleph`) of `vendor/mml/card_5.miz`. Highlights include `nextcard` and `aleph` arithmetic (`th1`–`th4`), canonical increasing ordinal sequences for subsets of ordinals (`th5`–`th7`), cardinal exponentiation reductions (`th8`–`th15`), cofinality properties and König's inequalities `X < X^(cf X)` and `N < cf(M^N)` (`th16`–`th26`), regularity of `omega`, successor cardinals, and cofinalities alongside irregularity of `aleph_omega` (`th27`–`th31`), the limit-cardinal power-sum formulas `a^b = Sum(b powerfunc_of a)` for `b < cf a` and `a^b = (Sum(b powerfunc_of a))^(cf a)` for `cf a <= b < a` (`th32`–`th35`), and finite/singleton/omega order-type computations (`th36`–`th39`).

### 101. `TREES_2` — König's Lemma (index 99)
`MizarCCL/TREES_2.lean` (2255 lines) formalizes all 40 theorems (`th1`–`th40`, 0 canceled), 12 definitions (finite-order trees, chains, levels, successor sets, branches, decorated trees, decorated leaves/subtrees/replacements, and `branchdeg`), 3 redefinitions, and 10 schemes of `vendor/mml/trees_2.miz`. Key results include tree structural induction (`sch_TreeStructInd`), replacement commutativity at incomparable nodes (`th8`), Zorn's-lemma extension of every chain to a branch (`th28`), König's Lemma for finitely-branching and finite-order trees (`th29`–`th30`), `c=`-linear unions of functions, decorated trees, and `PFuncs` (`th33`–`th36`, `th40`), and structural decorated-tree existence schemes (`sch_DTreeStructEx_pred`, `sch_DTreeStructEx`, `sch_DTreeStructFinEx`) constructed via unique path traces.

### 102. `VALUED_2` (`MizarCCL/VALUED_2.lean`, index 100)

Translated `vendor/mml/valued_2.miz` (97 theorems `th1`–`th97`, 48 definitions `def1`–`def48`, 1 redefinition, 0 schemes) into `MizarCCL/VALUED_2.lean`. Defines `DOMS`, the 6 `*-functions-membered` attributes, the 12 `*_PFuncs`/`*_Funcs` function spaces over `COMPLEX`, `ExtREAL`, `REAL`, `RAT`, `INT`, `NAT`, the 6 `*-functions-valued` relation attributes, scalar division `fdivc` (`f (/) c`), and the 16 lifted operations on complex-function-valued functions (`fneg2`, `fnegArg`, `finv2`, `fabs2`, `fsadd2`, `fssub2`, `fsmul2`, `fsdiv2`, `ffadd2`, `ffsub2`, `ffmul2`, `ffdiv2`, `f2add`, `f2sub`, `f2mul`, `f2div`), and proves all 97 algebraic identities. Verified with full `lake build` (108 jobs, 0 errors, 0 warnings on `VALUED_2`), clean `sorry`/`admit`/`axiom` scan, and standard axioms only.

### 103. `SEQM_3` (`MizarCCL/SEQM_3.lean`, index 101)

Translated `vendor/mml/seqm_3.miz` (46 theorems `th1`–`th46`, 1 definition `isMonotone` / `def5`, 9 redefinitions `def1`–`def4`, `def6`–`def9`, `def10`, 0 schemes) into `MizarCCL/SEQM_3.lean`. Covers monotonicity characterizations for `Real_Sequence`, shift commutation with arithmetic operations, preservation of monotonicity and boundedness under subsequences, scalar multiplication, and addition, `Del` element lookup, and the discrete intermediate-value theorems (`th45`–`th46`). Verified with full `lake build` (109 jobs, 0 errors, 0 warnings on `SEQM_3`), clean `sorry`/`admit`/`axiom` scan, and standard axioms only.

### 104. `RFINSEQ` (`MizarCCL/RFINSEQ.lean`, index 102)

Translated `vendor/mml/rfinseq.miz` (33 theorems `th1`–`th33`, lemmas `lm3`, `lm4`, `lm7`, definitions `drop` and `MIM`, 2 redefinitions, 0 schemes) into `MizarCCL/RFINSEQ.lean`. Covers fiberwise equipotence of finite sequences, the drop and `MIM` operations, the consecutive-term characterization of non-increasing real finite sequences, existence and uniqueness of a non-increasing rearrangement (`th22`, `th23`), and the later addenda on inverse images, swaps, and integer sequences. Verified with full `lake build` (110 jobs, 0 errors, 0 warnings on `RFINSEQ`), clean `sorry`/`admit`/`axiom` scan, and standard axioms only.

### 105. `SEQ_4` (`MizarCCL/SEQ_4.lean`, index 103)

Translated `vendor/mml/seq_4.miz` (143 theorems `th1`–`th144` with `SEQ_4:63` canceled, 21 definitions `def1`–`def21`, 1 redefinition, 0 schemes) into `MizarCCL/SEQ_4.lean` (3,514 lines). Covers real-set `upper_bound`/`lower_bound` properties, monotone convergence, the monotone subsequence theorem (`th39`), Bolzano–Weierstrass (`th40`), the Cauchy completeness criterion (`th41`), complex `n`-tuple vector-space algebra (`COMPLEXn`), Euclidean norm and triangle inequalities (`th89`–`th105`), point/set distances and open/closed subsets of `COMPLEX n` (`th106`–`th132`), finite-subset extrema (`th133`), unique increasing rearrangement `Incr` (`th140`–`th141`, `def21`), and union bounds (`th142`–`th144`). Verified with full `lake build` (111 jobs, 0 errors, 0 warnings on `SEQ_4`), clean `sorry`/`admit`/`axiom` scan, and standard axioms only.

### 106. `RCOMP_1` (`MizarCCL/RCOMP_1.lean`, index 104)

Translated `vendor/mml/rcomp_1.miz` (23 theorems `th1`–`th23`, 4 definitions `isCompact`/`isClosed`/`isOpen`/`isNeighbourhood`, 4 interval redefinitions, 4 registrations, 0 schemes) into `MizarCCL/RCOMP_1.lean` (1,138 lines). Covers absolute-value interval characterizations (`th1`–`th3`), sequential compactness/closedness/openness, the Heine–Borel theorem (`th10`–`th11`), attainment of `upper_bound`/`lower_bound` in closed and compact sets (`th12`–`th14`), neighbourhood characterization of open sets (`th16`–`th20`), non-attainment of extrema in open sets (`th21`–`th22`), and interval-convexity characterizations of compact and bounded open intervals (`th15`, `th23`). Verified with full `lake build` (112 jobs, 0 errors, 0 warnings on `RCOMP_1`), clean `sorry`/`admit`/`axiom` scan, and standard axioms only.

### 107. `RFUNCT_2` (`MizarCCL/RFUNCT_2.lean`, index 105)

Translated `vendor/mml/rfunct_2.miz` (52 theorems `th1`–`th52`, 1 definition `isMonotone` / `def5`, 4 redefinitions `def1`–`def4`, 10 registrations, 0 schemes) into `MizarCCL/RFUNCT_2.lean` (1,278 lines). Covers subsequence composition with sequence arithmetic (`th1`–`th7`), `h /* seq` composition laws for real partial functions (`th8`–`th16`), inverse of restriction (`th17`), constant-function criteria via `upper_bound = lower_bound` (`th18`–`th19`), monotonicity of restricted real partial functions under subsets, scalar multiplication, addition, negation, and inversion on closed intervals `[.p, g.]` (`th20`–`th52`). Verified with full `lake build` (113 jobs, 0 errors, 0 warnings on `RFUNCT_2`), clean `sorry`/`admit`/`axiom` scan, and standard axioms only.

- **PREPOWER** (index 106, `MizarCCL/PREPOWER.lean`, 2,619 lines): Real exponents and preliminaries for logarithms — 100 theorems (`th1`–`th100`), 7 active definitions/modes (geometric sequences `GeoSeq`, `n`-th roots `nRoot`, integer/rational/real powers `powZ`/`powQ`/`powR`, rational sequences `isRationalSequence` with canceled `PREPOWER:def 5` commented, rational-exponent sequences `powQSeq`), 4 redefinitions, 4 registrations, 0 schemes.

- **FINSEQ_5** (index 107, `MizarCCL/FINSEQ_5.lean`, 1,482 lines): Some properties of restrictions of finite sequences — 84 theorems (`th1`–`th84`), 4 definitions (`cutBefore`/`f -| p`, `cutAfter`/`f |-- p`, reversal `Rev f`, insertion `Ins(f, n, p)`), 1 redefinition, 11 registrations, 0 schemes.

- **REWRITE1** (index 108, `MizarCCL/REWRITE1.lean`, 1,905 lines): Reduction relations — 65 theorems (`th1`–`th65`), 27 definitions (forgetting concatenation `p $^ q`, reduction sequences, reducibility, convertibility, normal forms `nf`, convergence/divergence, co-well-foundedness, weak/strong normalization, commutation, UN/NF/Church-Rosser/confluence/local-confluence/subcommutativity, completeness, critical pairs, completions), 1 redefinition, 15 registrations (including Newman's Lemma), 2 schemes (`PathCatenation`, `coNoetherianInduction`).

- **FUNCT_7** (index 109, `MizarCCL/FUNCT_7.lean`, 3,251 lines): Miscellaneous facts about functions — 139 theorems (`th1`–`th139`), 14 definitions (`In`, `equalOutside`, point update `f +* (i, x)`, `compose(p, X)`, `apply(p, x)`, `firstdom`, `lastrng`, `FuncSequence`, `iter(R, n)`, `Swap(F, x, y)`, `followed_by`, `followedBy2`), 5 redefinitions, 18 registrations, 6 schemes (`Kappa2D`, `FinMono`, `CardMono`, `CardMono9`, `FuncSeqInd`, `sch6`).

- **SCHEME1** (index 110, `MizarCCL/SCHEME1.lean`, 1,042 lines): Schemes of existence of some types of functions — 4 modular residue theorems (`th1`–`th4`) and 22 existence schemes (subsequence extraction `ExRealSubseq`, periodic interleaved real sequences `ExRealSeq2`–`ExRealSeq5`, and 1- and 2-variable piecewise partial/total function existence schemes `PartFuncExD2`–`FuncExCD3`).

- **ABIAN** (index 111, `MizarCCL/ABIAN.lean`, 1,175 lines): Abian's fixed point theorem — 12 theorems (`th1`–`th12`), 5 definitions (`isEven`/`isOdd`, `isAFixpointOf`, `withFixpoint`/`withoutFixpoints`, `isCovering`, orbit equivalence relation `=_f`), 3 redefinitions, 21 registration clusters, 0 schemes; includes Abian's 3-coloring theorem for fixpoint-free endofunctions (`th8`).

- **POWER** (index 112, `MizarCCL/POWER.lean`, 1,488 lines): Real exponents and logarithms — 64 theorems (`th1`–`th64`), 4 definitions (`nRoot`, `toPower`, `log`, `number_e`), 4 redefinitions, 1 registration (identification of `toPower` with `PREPOWER.pow`), 0 schemes; proves existence, monotonicity, and algebraic laws of real powers and logarithms, convergence of `(1 + 1/(n+1))^(n+1)`, and the definition of Euler's constant `number_e`.

- **SERIES_1** (index 113, `MizarCCL/SERIES_1.lean`, 2,157 lines): Series — 42 theorems (`th1`–`th42`), 6 definitions (`PartialSums`, `isSummable`, `Sum`, `isAbsolutelySummable`, `SumN`, `SumNM`), 3 redefinitions, 3 registrations, 0 schemes; proves linearity of partial sums and sums, comparison and Cauchy criteria, geometric series, ratio and root tests, Cauchy condensation test, p-series convergence/divergence, and absolute summability tests.

- **`COMSEQ_3` (index 114)**: Complex sequences and series — complex geometric sequences `z GeoSeq` and `z #N n`, real/imaginary part functions `Re f` and `Im f` on complex-valued relations and sequences, convergence characterization via `Re` and `Im`, Cauchy criterion, 2D Bolzano–Weierstrass theorem (`th50`), complex summability and absolute summability, complex geometric series (`th64`–`th65`), and complex comparison, ratio, root, Cauchy condensation, and `p`-series tests (`th66`–`th76`). 76 theorems, 9 definitions, 5 redefinitions, 12 registrations, 0 schemes.

- **`SUPINF_2` (index 115)**: Operations on extended real numbers and series of nonnegative extended reals — sup/inf of set sums and negations (`th8`–`th15`), pointwise sum and negation of `ExtREAL`-valued functions (`th16`–`th20`), boundedness characterizations (`th21`–`th33`), countable subset characterization via `NAT`-indexed enumerations (`def8`), partial sums `Ser(F)` and sums `SUM(F)` of extended-real sequences, comparison test, and finite-support summability (`th34`–`th52`). 51 theorems (1 canceled), 18 definitions, 9 redefinitions, 3 registrations, 0 schemes.

- **`TREES_A` (index 116)**: Replacing subtrees at an antichain of prefixes in trees and decorated trees — `tree(T, P, T1)` for trees (`def1`) and decorated trees (`def2`–`def3`), prefix-comparability of concatenation (`th1`), union decompositions into unreplaced and pasted parts (`th2`–`th7`), subtree recovery `tree(T, P, T1)|p = T1` (`th8`), and agreement with single-node `with-replacement` when `P = {t}` (`th9`, `th16`). 16 theorems, 3 definitions, 1 redefinition, 1 registration, 0 schemes.

- **`PRE_FF` (index 117)**: Preliminaries for Dijkstra's Fibonacci and `fusc` functions — Fibonacci numbers `Fib(n)` via pair recursion (`def1`, `th1`), integer division/modulo identities (`th2`–`th8`), base-2 logarithm and floor bounds (`th9`–`th13`), and Stern's diatomic / Dijkstra's `fusc` function `Fusc(n)` constructed by finite-sequence course-of-values recursion (`def2`) with its recurrence (`th14`–`th16`) and invariant identities (`th17`–`th20`). 20 theorems, 2 definitions, 1 redefinition, 0 registrations, 0 schemes.

- **`TREES_3` (index 118)**: Sets and functions of trees and joining operations of trees — sets `Trees`, `FinTrees`, `Trees(D)`, `FinTrees(D)`, `constituted-*` and `*-yielding` attributes (`th1`–`th38`), product-decorated trees `T`1`, `T`2` (`th39`–`th40`), `T-Substitution` (`th41`–`th42`), tree joining `tree p`, `^T`, `tree(T1, T2)` with subtree, replacement, finiteness, and height characterizations (`th43`–`th81`), and root-label sequence `roots p` (`def18`). 81 theorems, 18 definitions, 6 redefinitions, 0 schemes.

- **`TREES_4` (index 119)**: Joining of decorated trees — `root-tree x`, `x-flat_tree(p)`, `x-tree(p)`, `x-tree T`, `x-tree(T1, T2)` with injectivity, subtree, and `with-replacement` identities (`th1`–`th22`), the `ExpandTree` scheme, leaf-label substitution `(T, x) <- T'` (`def7`, `th23`), and projection commutativity for product-decorated trees (`th24`–`th32`). 32 theorems, 7 definitions, 5 redefinitions, 6 registrations, 1 scheme.

- **`CARD_FIL` (index 120, `MizarCCL/CARD_FIL.lean`)**: 41 theorems (`th1`–`th41`, 0 canceled), 18 definitions (filters, ideals, duals, `N`-completeness, uniform/principal/ultrafilters, `ExtendFilter`, `Filters`, Fréchet filter/ideal, `GCH`, inaccessible/strong-limit/strongly-inaccessible/measurable cardinals, `predecessor`, `isInfMatrix`, `isUlamMatrixOf`), 1 redefinition, 7 registrations, 1 scheme (`sch_ElemProp`). Includes the Ultrafilter Lemma (`th17`), Ulam matrix construction (`th34`), and Ulam's Theorem that every measurable cardinal is strongly inaccessible (`th38`–`th41`).

- **`BINARITH` (index 121, `MizarCCL/BINARITH.lean`)**: 22 theorems (`th1`–`th22`, 0 canceled), 7 definitions (`notTuple`, `carry`, `Binary`, `Absval`, `addTuple`, `addOvfl`, `areSummable`), 4 redefinitions, 0 schemes. Formalizes `n`-bit binary arithmetic on `BOOLEAN` tuples and proves correctness of binary addition with overflow (`th21`–`th22`).

### PRE_CIRC (index 122)
- **File**: `MizarCCL/PRE_CIRC.lean` (1138 lines)
- **Coverage**: 23/23 theorems (`th1`–`th23`, 0 canceled), 0 definitions, 8 cluster registrations, 4 schemes (`sch_FraenkelFinIm`, `sch_MSSLambda2Part`, `sch_LambdaRecCorrD`, `sch_LambdaMSFD`).
- **Summary**: Preliminaries to circuits: finite-image Fraenkel scheme, piecewise many-sorted set construction, recursive sequence existence/uniqueness, many-sorted product and commutation lemmas, finite tree subtree/replacement equipotence and cardinality identities (`th9`–`th22`), and non-finiteness of unbounded subsets of `NAT` (`th23`).

### FINSEQ_6 (index 123)
- **File**: `MizarCCL/FINSEQ_6.lean` (3196 lines)
- **Coverage**: 126/126 theorems (`th1`–`th126`, 0 canceled), 3 definitions (`isCircular`, `Rotate`, `mid`), 1 redefinition (`mid_isFinSequenceOf`), 6 cluster registrations, 0 schemes.
- **Summary**: Circular finite sequences: concatenation, reversal, `cutBefore`/`cutAfter`/`drop` identities (`th1`–`th88`), circularity and cyclic rotation `Rotate` with invariance and commutation properties (`th89`–`th106`), and forward/reversed slice operator `mid` with length, indexing, range, and reversal identities (`th107`–`th126`).

### MBOOLEAN (index 124)
- **File**: `MizarCCL/MBOOLEAN.lean` (625 lines)
- **Coverage**: 36/36 theorems (`th1`–`th36`, 0 canceled), 2 definitions (`msBool`, `msUnion`), 2 cluster registrations (`msBool_isNonEmpty`, `msUnion_msEmpty_isEmptyYielding`), 0 schemes.
- **Summary**: Pointwise power set (`msBool`) and pointwise union (`msUnion`) of many-sorted sets: characterization (`th1`, `th20`), constant-family and Boolean-operation identities (`th2`–`th19`, `th21`–`th31`), union bounds and disjointness (`th32`–`th35`), and union closure of finite-yielding chains (`th36`).

### WSIERP_1 (index 125)
- **File**: `MizarCCL/WSIERP_1.lean` (2,128 lines)
- **Coverage**: 42/42 theorems (`th1`–`th42`, 0 canceled), 6 redefinitions, 2 cluster registrations, 0 schemes.
- **Summary**: Elementary number theory culminating in the Chinese Remainder Theorem and Thue's theorem: integer/rational power and coprimality lemmas (`th1`–`th19`), deletion sum/product formulas on finite sequences (`th20`–`th21`, `th40`), rational lowest-terms and integer `n`-th root criteria (`th22`–`th25`), coprime factorization and linear Diophantine equations (`th26`–`th35`), the Chinese Remainder Theorem (`th36`–`th37`), Thue's theorem (`th38`), and floor/LCM identities (`th39`, `th41`–`th42`).

### PZFMISC1 (index 126)
- **File**: `MizarCCL/PZFMISC1.lean` (940 lines)
- **Coverage**: 80/80 theorems (`th1`–`th80`, 0 canceled), 3 definitions (`msSingleton`, `msPair`, `is_transformable_to`), 2 cluster registrations, 0 schemes.
- **Summary**: Pointwise singleton `{A}` and unordered pair `{A, B}` on many-sorted sets, many-sorted lifts of singleton/pair/Boolean/union/Cartesian-product identities (`th1`–`th80`), and the reflexive transformability predicate `is_transformable_to`.

### TREES_9 (Index 127)
- **Source**: `vendor/mml/trees_9.miz` — *On finite-branching trees and decorated trees*
- **Translation**: `MizarCCL/TREES_9.lean` (2014 lines)
- **Coverage**: 52/52 theorems (`th1`–`th52`), 13 definitions (`def1`–`def13`), 14 cluster registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of finite-branching trees and decorated trees, ordered successor sequences (`nodeSucc`, `dtreeSucc`), tree-formation decomposition (`roots`, `subtrees`), level finiteness and König-style branch extension (`th43`–`th51`), and stabilization of weakly decreasing sequences in `NAT` (`th52`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### MSSUBFAM (Index 128)
- **Source**: `vendor/mml/mssubfam.miz` — *Certain Facts about Families of Subsets of Many Sorted Sets*
- **Translation**: `MizarCCL/MSSUBFAM.lean` (1151 lines)
- **Coverage**: 53/53 theorems (`th1`–`th53`), 1 scheme (`sch_MSFExFunc`), 7 definitions, 23 cluster registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of `Intersect` on subset families, `ManySortedFunction` `doms`/`rngs` and choice scheme `MSFExFunc`, finite-yielding many-sorted sets (`th18`–`th30`), `MSSubsetFamily of M`, componentwise `meet SF` (`th31`–`th53`), and closure/bound attributes. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### PROB_1 (Index 129)
- **Source**: `vendor/mml/prob_1.miz` — *$\sigma$-Fields and Probability*
- **Translation**: `MizarCCL/PROB_1.lean` (921 lines)
- **Coverage**: 41/41 theorems (`th1`–`th41`), 17 definitions/modes, 10 cluster registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of fields of subsets, countable set sequences (`Union`, `Complement`, `Intersection`), $\sigma$-fields, events, $\sigma$-additive probability measures (with Dirac existence proof via `th1` and `th28`), probability inequalities (`th30`–`th39`), generated $\sigma$-fields `sigma(X)`, halflines, and `Borel_Sets`. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### PROB_2 (Index 130)
- **Source**: `vendor/mml/prob_2.miz` — *Probability. Independence of Events and Conditional Probability*
- **Translation**: `MizarCCL/PROB_2.lean` (1168 lines)
- **Coverage**: 39/39 theorems (`th1`–`th39`), 6 definitions, 1 registration.
- **Notes**: Complete pure-`TarskiSet` formalization of event-sequence monotonicity, equivalent non-descending/Union characterization of probability (`th10`), 3-event inclusion-exclusion (`th11`), pairwise and triple independence (`th19`–`th28`), conditional probability `P.|.B` (`condProb_isProbability`), law of total probability (`th31`–`th32`), and Bayes' theorem (`th36`–`th38`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### LIMFUNC1 (Index 131)
- **Source**: `vendor/mml/limfunc1.miz` — *The Limit of a Real Function at Infinity. Halflines. Real Sequence Divergent to Infinity*
- **Translation**: `MizarCCL/LIMFUNC1.lean` (3608 lines)
- **Coverage**: 115/115 theorems (`th1`–`th115`), 13 definitions, 1 synonym.
- **Notes**: Complete pure-`TarskiSet` formalization of real halflines, sequences divergent to `±∞`, and limits/divergence of partial real functions at `±∞`, including all ε–M characterizations, algebraic limit laws, monotone divergence on halflines, squeeze theorems, order preservation, and reciprocal laws. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### MEASURE1 (Index 132)
- **Source**: `vendor/mml/measure1.miz` — *The Basic Concepts of Measure Theory*
- **Translation**: `MizarCCL/MEASURE1.lean` (1328 lines)
- **Coverage**: 38/38 theorems (`th1`–`th38`), 1 scheme (`sch_DomsetFamEx`), 7 definitions/modes/attributes, 1 synonym, 11 registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of subset-family De Morgan laws, `Field_Subset` and `SigmaField` closure characterizations, finitely additive `Measure of S`, countable families `N_Sub_set_fam of X`, disjoint-valued `Sep_Sequence of S`, $\sigma$-additive `sigma_Measure of S`, and `measure_zero` sets. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### MEASURE2 (Index 133)
- **Source**: `vendor/mml/measure2.miz` — *Some Properties of the Measure*
- **Translation**: `MizarCCL/MEASURE2.lean` (998 lines)
- **Coverage**: 23/23 theorems (`th1`–`th23`), 3 definitions, 2 redefinitions, 3 registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of countable measurable families `N_Measure_fam of S`, cumulative-union and disjointified set sequences, countable subadditivity (`th11`), countable unions and meets of null sets (`th14`–`th16`), monotone measurable families, and continuity of $\sigma$-measures from below (`th23`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### RFUNCT_3 (Index 134)
- **Source**: `vendor/mml/rfunct_3.miz` — *Properties of Partial Functions from a Domain to the Set of Real Numbers*
- **Translation**: `MizarCCL/RFUNCT_3.lean` (3738 lines)
- **Coverage**: 84/84 theorems (`th1`–`th84`), 14 definitions, 1 registration.
- **Notes**: Complete pure-`TarskiSet` formalization of positive/negative parts of reals and partial real functions (`max+`, `max-`), characteristic functions `chi(A, B)`, pointwise sums of finite sequences of partial real functions, convexity on subsets (`th55`–`th62`), decreasing finite rearrangements `FinS(F, X)` with fiberwise equinumerosity (`th63`–`th76`), and finite-domain sums `Sum(F, X)` (`th77`–`th84`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### NAT_2 (Index 135)
- **Source**: `vendor/mml/nat_2.miz` — *Natural Numbers*
- **Translation**: `MizarCCL/NAT_2.lean` (755 lines)
- **Coverage**: 30/30 theorems (`th1`–`th30`), 2 schemes, 1 redefinition, 1 registration.
- **Notes**: Complete pure-`TarskiSet` formalization of natural-number division, remainder, truncated subtraction (`th2`–`th30`), powers of 2, parity via `mod 2` (`th21`–`th23`), trivial/non-trivial naturals (`def1`, `th28`–`th29`), finite recursive existence `NonUniqPiFinRecExD`, and induction from 2 `Indfrom2`. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ARROW (Index 136)
- **Source**: `vendor/mml/arrow.miz` — *Arrow's Impossibility Theorem*
- **Translation**: `MizarCCL/ARROW.lean` (1116 lines)
- **Coverage**: 15/15 theorems (`th1`–`th15`), 4 definitions/redefinitions, 4 registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of Freek Wiedijk's Mizar encoding of Geanakoplos's proof of Arrow's Impossibility Theorem, covering `LinPreorders A`, `LinOrders A` (connected `Order of A`), extremal-voter construction, dictatorship for weak orders (`th14`), and dictatorship for strict linear orders (`th15`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### PRE_POLY (Index 137)
- **Source**: `vendor/mml/pre_poly.miz` — *Preliminaries to Polynomials*
- **Translation**: `MizarCCL/PRE_POLY.lean` (3579 lines)
- **Coverage**: 75/75 theorems (`th1`–`th75`), 17 definitions + `isBag` mode, 2 schemes, redefinitions and registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of `FlattenSeq`, `SgmX`, `FinSequence-yielding` pointwise concatenation `F ^^ G`, `support` and `finite-support` functions, bags `Bags X` and `EmptyBag X`, lexicographic linear order `BagOrder n`, bag divisibility, `NatMinor f` cardinality via `multnat $$ (support f, addnat[:](f, 1))` (`th63`), `divisors b`, `decomp b`, and the associativity permutation theorem for `decomp` (`th74`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### CARD_LAR (Index 138)
- **Source**: `vendor/mml/card_lar.miz` — *Mahlo and inaccessible cardinals*
- **Translation**: `MizarCCL/CARD_LAR.lean` (1586 lines)
- **Coverage**: 38/38 theorems (`th1`–`th38`), 11 definitions, 1 redefinition, 6 registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of closed, unbounded, club, and stationary sets, `LBound` and `limpoints`, `< cf M`-completeness of the club filter (`th23`), Mahlo and strongly Mahlo cardinals implying inaccessible and strongly inaccessible (`th26`–`th31`), cardinal unions (`th32`–`th33`), and the theorem that `Rank M` is a Tarski class and Grothendieck `Universe` for every strongly inaccessible cardinal `M` (`th34`–`th38`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ZF_LANG (Index 139)
- **Source**: `vendor/mml/zf_lang.miz` — *A Model of ZF Set Theory Language*
- **Translation**: `MizarCCL/ZF_LANG.lean` (1898 lines)
- **Coverage**: 89/89 theorems (`th1`–`th89`), 42 definitions, 2 schemes (`sch_ZFInd`, `sch_ZFCompInd`), 5 registrations, 1 redefinition.
- **Notes**: Complete pure-`TarskiSet` formalization of the Polish-notation ZF first-order language (`VAR`, `WFF`, atomic/boolean/quantifier constructors, unique readability, structural destructors, immediate constituents, subformula ordering, `Subformulae H`, and structural/complete induction schemes). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ZF_MODEL (Index 140)
- **Source**: `vendor/mml/zf_model.miz` — *Models and Satisfiability. Defining by Structural Induction and Free Variables in ZF-formulae*
- **Translation**: `MizarCCL/ZF_MODEL.lean` (1190 lines)
- **Coverage**: 23/23 theorems (`th1`–`th23`), 12 definitions, 4 schemes, 2 redefinitions, 1 registration.
- **Notes**: Complete pure-`TarskiSet` formalization of structural recursion schemes over `WFF`, free variables `Free H`, valuation spaces `VAL D`, satisfaction sets `St(H, E)`, Tarski satisfaction `D, f |= H` and validity `E |= H`, the ZF axioms, and `isBeingAModelOfZF`. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ZFMODEL1 (Index 141)
- **Source**: `vendor/mml/zfmodel1.miz` — *Properties of ZF Models*
- **Translation**: `MizarCCL/ZFMODEL1.lean` (1195 lines)
- **Coverage**: 18/18 theorems (`th1`–`th18`), 4 definitions (`defFunc'`, `defFunc`, `isDefinableIn`, `isParametricallyDefinableIn`).
- **Notes**: Complete pure-`TarskiSet` formalization of ZF-axiom characterizations in epsilon-transitive sets (extensionality, pairs, unions, infinity, power sets, replacement), the coincidence lemma (`th13`), definable and parametrically definable functions, and necessary/sufficient conditions for `isBeingAModelOfZF` (`th17`–`th18`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ZF_LANG1 (Index 142)
- **Source**: `vendor/mml/zf_lang1.miz` — *Replacing of Variables in Formulas of ZF Theory*
- **Translation**: `MizarCCL/ZF_LANG1.lean` (2486 lines)
- **Coverage**: 187/187 theorems (`th1`–`th187`), 3 definitions (`castCodomain`, `variablesIn`, `substVar`), 1 scheme (`sch_ZFInduction`), 3 redefinitions, 1 registration (`Free_isFinite`).
- **Notes**: Complete pure-`TarskiSet` formalization of ZF formula destructors and classification (`th1`–`th39`), subformula and `Free H` equations (`th40`–`th70`), valuation updates, propositional tautologies, and first-order quantifier laws (`th71`–`th134`), `variables_in H` (`th135`–`th151`), and variable replacement `H/(x, y)` preserving well-formedness, formula kinds, and destructors (`th152`–`th187`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ZF_REFLE (Index 143)
- **Source**: `vendor/mml/zf_refle.miz` — *The Reflection Theorem*
- **Translation**: `MizarCCL/ZF_REFLE.lean` (1118 lines)
- **Coverage**: 21/21 theorems (`th1`–`th21`), 4 schemes, 4 definitions, 3 redefinitions, 2 registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of Grothendieck universes as ZF models (`th1`–`th6`), ordinal-sequence recursion/induction schemes over universes, `NAT, VAR are_equipotent` (`th17`), the **Reflection Theorem** (`th20`), and `Rank M is being_a_model_of_ZF` for every uncountable strongly inaccessible cardinal `M` (`th21`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### QC_LANG1 (Index 144)
- **Source**: `vendor/mml/qc_lang1.miz` — *A First Order Language*
- **Translation**: `MizarCCL/QC_LANG1.lean` (1615 lines)
- **Coverage**: 31/31 theorems (`th1`–`th31`), 41 definitions (`Def1`–`Def41`), 3 schemes (`sch_QCInd`, `sch_QCInd2`, `sch_QCFuncEx`), registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of the parametrized first-order language over `QC-alphabet A`: variables, predicate symbols, `QC-WFF(A)`, prefix-free unique readability (`th9`–`th13`), structural destructors (`th14`–`th16`), structural induction/recursion schemes, `still_not-bound_in`, and the well-ordering on `QC-symbols(A)` (`th19`–`th31`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### QC_LANG2 (Index 145)
- **Source**: `vendor/mml/qc_lang2.miz` — *Connectives and Subformulae of the First Order Language*
- **Translation**: `MizarCCL/QC_LANG2.lean` (1198 lines)
- **Coverage**: 98/98 theorems (`th1`–`th98`), 22 definitions (`Def1`–`Def22`).
- **Notes**: Complete pure-`TarskiSet` formalization of derived connectives (`FALSUM`, `=>`, `'or'`, `<=>`, `Ex`, 2- and 3-variable quantifiers), derived-formula destructors, immediate constituents, subformula and proper-subformula partial order, and `Subformulae H` equations. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### QC_LANG3 (Index 146)
- **Source**: `vendor/mml/qc_lang3.miz` — *Variables in Formulae of the First Order Language*
- **Translation**: `MizarCCL/QC_LANG3.lean` (849 lines)
- **Coverage**: 72/72 theorems (`th1`–`th72`), 6 definitions (`Def1`–`Def6`), 7 schemes.
- **Notes**: Complete pure-`TarskiSet` formalization of structural-recursion uniqueness/evaluation schemes over `QC-WFF(A)`, `variables_in(l, V)`, `still_not-bound_in` and closedness laws (`th1`–`th29`), variable constructors and disjointness (`th30`–`th34`), and `Vars(p, V)`, `Free p`, `Fixed p` equations (`th35`–`th72`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### CQC_LANG (Index 147)
- **Source**: `vendor/mml/cqc_lang.miz` — *A Classical First Order Language*
- **Translation**: `MizarCCL/CQC_LANG.lean` (828 lines)
- **Coverage**: 33/33 theorems (`th1`–`th33`), 5 definitions, 9 schemes, registrations.
- **Notes**: Complete pure-`TarskiSet` formalization of classical first-order formulas `CQC-WFF(A)`, substitutions `Subst(l, f)`, `CQC-variable_list`, closure properties (`th4`–`th14`), 9 CQC induction/recursion schemes, substitution `p.x` (`th15`–`th28`), and the `FUNCT_4` addendum (`th29`–`th33`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### CQC_THE1 (Index 148)
- **Source**: `vendor/mml/cqc_the1.miz` — *A First-Order Predicate Calculus. Axiomatics, the Consequence Operation and a Concept of Proof*
- **Translation**: `MizarCCL/CQC_THE1.lean` (1475 lines)
- **Coverage**: 68/68 theorems (`th1`–`th68`), 9 definitions, redefinition & registrations.
- **Notes**: Pure-`TarskiSet` formalization of Hilbert-style first-order predicate calculus: theories, consequence operator `Cn(X)`, finite proof sequences over `CQC-WFF(Al) × {0..9}`, proof completeness (`th36`), compactness (`th37`), tautologies `TAUT(Al)`, entailment `X |- s`, and validity. Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### VALUAT_1 (Index 149)
- **Source**: `vendor/mml/valuat_1.miz` — *Interpretation and Satisfiability in the First Order Logic*
- **Translation**: `MizarCCL/VALUAT_1.lean` (1076 lines)
- **Coverage**: 47/47 theorems (`th1`–`th47`), 8 definitions, redefinitions & registrations.
- **Notes**: Pure-`TarskiSet` formalization of first-order Tarskian semantics: valuations, `FOR_ALL(x, p)`, interpretations, recursive truth function `Valid(p, J)`, satisfiability `J, v |= p`, coincidence (`th27`), substitution valuation (`th30`–`th31`), and soundness of all CQC axioms and rules (`th32`–`th47`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### ZF_FUND1 (Index 150)
- **Source**: `vendor/mml/zf_fund1.miz` — *Mostowski's Fundamental Operations - Part I*
- **Translation**: `MizarCCL/ZF_FUND1.lean` (1702 lines)
- **Coverage**: 37/37 theorems (`th1`–`th37`), 12 definitions, registrations.
- **Notes**: Pure-`TarskiSet` formalization of Mostowski's fundamental operations A1–A7, variable coding `decode : ω ≃ VAR`, finite function-space closure (`th2`–`th17`), and the main theorem `Diagram(H, E) ∈ X` for all ZF-formulas `H` (`th18`–`th22`). Zero `sorry`/`admit`/`axiom`; full `lake build` clean.

### CQC_SIM1 (Index 151)
- **Source**: `vendor/mml/cqc_sim1.miz` — *Similarity of Formulae*
- **Translation**: `MizarCCL/CQC_SIM1.lean` (1638 lines)
- **Coverage**: 46/46 theorems (`th1`–`th46`), 14 definitions, 6 schemes, 3 redefinitions & registration.
- **Notes**: Pure-`TarskiSet` formalization of alpha-equivalence (similarity) of CQC formulas: `NBI(p)`, `index(p)`, quantifier count `QuantNbr(p)`, variable separation `Separate(p, t)` and `SepVar(p)`, structural similarity `are_similar`, recursive separation `SepFunc`, and the characterization `p, q are_similar ↔ SepVar(p) = SepVar(q)` (`th44`–`th46`). Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### STRUCT_0 (Index 152)
- **Source**: `vendor/mml/struct_0.miz` — *Preliminaries to Structures*
- **Translation**: `MizarCCL/STRUCT_0.lean` (724 lines)
- **Coverage**: 4/4 theorems (`th1`–`th4`), 5 base structures (`OneSorted`, `ZeroStr`, `OneStr`, `ZeroOneStr`, `TwoSorted`), 21 definitions, and all cluster registrations.
- **Notes**: Root of Mizar's algebraic and topological structure hierarchy in pure `TarskiSet`. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### ALGSTR_0 (Index 153)
- **Source**: `vendor/mml/algstr_0.miz` — *Basic Algebraic Structures*
- **Translation**: `MizarCCL/ALGSTR_0.lean` (526 lines)
- **Coverage**: 6 algebraic structures (`AddMagma`, `AddLoopStr`, `MultMagma`, `MultLoopStr`, `MultLoopStr0`, `DoubleLoopStr`), 42 definitions (`Def1`–`Def42`), and all cluster registrations.
- **Notes**: Core algebraic hierarchy extending `STRUCT_0` with binary operations, inverses (`-x`, `/x`, `x"`), cancelability, complementability, invertibility, and trivial 1-element models. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### PRE_TOPC (Index 154)
- **Source**: `vendor/mml/pre_topc.miz` — *Topological Spaces and Continuous Functions*
- **Translation**: `MizarCCL/PRE_TOPC.lean` (905 lines)
- **Coverage**: 36/36 theorems (`th1`–`th36`), `TopStruct`, 14 definitions (`Def1`–`Def14`), and all cluster registrations.
- **Notes**: Pure-`TarskiSet` general topology: open/closed sets, subspaces `T|P`, continuity, Kuratowski closure `Cl A`, and separation axioms `T_0`–`T_4`. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### ORDERS_2 (Index 155)
- **Source**: `vendor/mml/orders_2.miz` — *Kuratowski - Zorn Lemma*
- **Translation**: `MizarCCL/ORDERS_2.lean` (1012 lines)
- **Coverage**: 56/56 theorems (`th1`–`th56`), `RelStr`, 13 definitions (`Def1`–`Def13`).
- **Notes**: Pure-`TarskiSet` formalization of posets, chains, cones, initial segments, `f`-chains, linear-order restrictions, and the Kuratowski–Zorn Lemma (`th55`–`th56`). Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### GRAPH_1 (Index 156)
- **Source**: `vendor/mml/graph_1.miz` — *Graphs*
- **Translation**: `MizarCCL/GRAPH_1.lean` (924 lines)
- **Coverage**: 34/34 theorems (`th1`–`th34`), `MultiGraphStruct`, 25 definitions (`Def1`–`Def25`), and scheme `GraphSeparation`.
- **Notes**: Pure-`TarskiSet` multigraphs: `dom`/`cod`, tolerant graph union, chains/paths/cycles, subgraphs, vertex/edge counts and degrees, and subgraph powerset `bool G`. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### CAT_1 (Index 157)
- **Source**: `vendor/mml/cat_1.miz` — *Introduction to Categories and Functors*
- **Translation**: `MizarCCL/CAT_1.lean` (1508 lines)
- **Coverage**: 85/85 active theorems (`th1`–`th90`), `CatStr`, 22 definitions, and all cluster registrations.
- **Notes**: Pure-`TarskiSet` categories and functors: `1Cat(o,m)`, Hom-sets, monics/epis/invertibles, initial/terminal/isomorphic objects, functors, `Obj(T)`, full/faithful/isomorphic functors, and `hom(T,c,c')`. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### LATTICES (Index 158)
- **Source**: `vendor/mml/lattices.miz` — *Introduction to Lattice Theory*
- **Translation**: `MizarCCL/LATTICES.lean` (927 lines)
- **Coverage**: 25/25 active theorems (`th3`–`th27`), `MeetSemiLattStr`/`JoinSemiLattStr`/`LattStr`, 25 definitions, and all cluster registrations.
- **Notes**: Pure-`TarskiSet` semilattices, lattices, distributive/modular/bounded/complemented/Boolean lattices, median distributivity criterion, De Morgan laws, and initial/final subsets. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### TOPS_1 (Index 159)
- **Source**: `vendor/mml/tops_1.miz` — *Subsets of Topological Spaces*
- **Translation**: `MizarCCL/TOPS_1.lean` (1096 lines)
- **Coverage**: 71/71 theorems (`th1`–`th71`) and 8 definitions (`Def1`–`Def8`).
- **Notes**: Pure-`TarskiSet` interior, frontier, dense, boundary, nowhere dense, and condensed subsets in topological spaces. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

### CONNSP_1 (Index 160)
- **Source**: `vendor/mml/connsp_1.miz` — *Connected Spaces*
- **Translation**: `MizarCCL/CONNSP_1.lean` (1231 lines)
- **Coverage**: 46/46 theorems (`th1`–`th46`) and 7 definitions (`Def1`–`Def7`).
- **Notes**: Pure-`TarskiSet` separated sets, connected spaces and subsets, continuous surjective preservation, joined points, and connected components. Zero `sorry`/`admit`/`axiom`, zero linter warnings; full `lake build` clean.

- **TOPS_2** (index 161, `MizarCCL/TOPS_2.lean`): Families of open and closed subsets, finite meets/unions, restrictions of families to subspaces, continuous maps (characterizations via open/closed sets, closure, interior, composition, restriction, pasting/subspace preservation), inverse maps, and homeomorphisms (symmetry, composition, closure/interior/connectedness preservation). 65/65 theorems, 5 definitions; zero `sorry`/`admit`/`axiom`, zero linter warnings.

- **RLVECT_1** (index 162, `MizarCCL/RLVECT_1.lean`): Real linear spaces (`RLSStruct`, `TrivialRLSStruct`, `isRealLinearSpace`), additive loop/group identities, scalar multiplication laws, and finite sums (`Sum`) including scalar linearity, negation, concatenation additivity, permutation invariance for injective sequences, and 0/1/2/3-element sum evaluations. 83/83 theorems, 1 structure, 13 definitions; zero `sorry`/`admit`/`axiom`, zero linter warnings.

- **RLSUB_1** (index 163, `MizarCCL/RLSUB_1.lean`): Linearly closed subsets, subspaces of real linear spaces (construction from linearly closed subsets, reflexivity/antisymmetry/transitivity, zero and whole subspaces), and cosets (membership, equality, equivalence characterizations, and uniqueness of underlying subspace). 82/82 theorems, 6 definitions; zero `sorry`/`admit`/`axiom`, zero linter warnings.

### 164. GROUP_1 (`MizarCCL/GROUP_1.lean`)
Translates MML `group_1.miz` (51 theorems `th1`–`th51`, 13 definitions). Formalizes multiplicative groups on `ALGSTR_0.MultMagma`: group-like, unital, associative, and commutative predicates (`isGroupLike`, `isUnital`, `isAssociative`, `isCommutative`, `isGroup`), identity `oneG`, inverse `invG`, unary inverse operator `inverseOp`, natural and integer powers (`power`, `pow`), periodic elements (`isPeriodic`), and element order (`isBeingOfOrder`, `ord`). Proves all 51 theorems including uniqueness of identity and inverses, cancellation and solvability, `SETWISEO`/`FINSEQOP` unity and inverse-operator characterizations, integer exponent laws, divisibility of exponents by `ord h`, periodicity of finite groups (via pigeonhole on `CARD_1`), and commutative-group identities. Zero `sorry`/`admit`/`axiom`, zero linter warnings.

### 165. VECTSP_1 (`MizarCCL/VECTSP_1.lean`)
Translates MML `vectsp_1.miz` (37 theorems `th1`–`th37`, 1 structure `VectSpStr`, 19 definitions). Formalizes `G_Real` and `F_Real`, `AddGroup`/`AbGroup`, distributivity and unitality predicates on `ALGSTR_0.DoubleLoopStr`/`MultLoopStr`, `isField`, field division `divF`, the vector space structure `VectSpStr` over a `STRUCT_0.OneSorted` with scalar multiplication `smul` and negation operator `comp`, vector-space axioms (`isVectSp`), `isFanoian`, and `isAdditive`. Proves all 37 theorems covering field and ring arithmetic, vector-space scalar laws, additive-group identities, `AbGroup` as a commutative `GROUP_1` group, and positive powers of zero. Zero `sorry`/`admit`/`axiom`, zero linter warnings.

### 166. ALGSTR_1 (`MizarCCL/ALGSTR_1.lean`)
Translates MML `algstr_1.miz` (17 theorems `th1`–`th17`, 12 definitions). Formalizes additive loops (`isLeftZeroed`, `isAddLeftInvertible`, `isAddRightInvertible`, `isLoopLike`, `isLoop`), multiplicative loops and groups (`isInvertible`, `isMultLoop`, `isMultGroup`, `divM`), and multiplicative loops/groups with zero (`multEX_0`, `isAlmostInvertible`, `isMultLoop0Like`, `isMultLoop0`, `isMultGroup0`, `divM0`), proving all 17 characterization and inverse theorems. Zero `sorry`/`admit`/`axiom`, zero linter warnings.

### 167. COMPTS_1 (`MizarCCL/COMPTS_1.lean`)
Translates MML `compts_1.miz` (23 theorems `th1`–`th23`, 5 definitions). Formalizes compact spaces (`isCompact`), compact subsets (`isCompactSubset`), discrete spaces (`oneTopSp`), and regularity/normality redefinitions (`def2`, `def3`). Proves all 23 theorems: subspace compactness, finite intersection property characterizations, Hausdorff separation of points from compact sets, closedness of compact sets in Hausdorff spaces, compactness of closed subsets, finite unions, and Hausdorff intersections, regularity and normality of compact Hausdorff spaces, continuous images and the compact-to-Hausdorff homeomorphism theorem, compactness of finite spaces, and pasting lemmas on compact subspaces. Zero `sorry`/`admit`/`axiom`, zero linter warnings.

- **`RLSUB_2`** (index 168, `MizarCCL/RLSUB_2.lean`): Operations on subspaces of real linear spaces — sum `W1 + W2`, intersection `W1 / W2`, modular law, direct sums and Zorn-lemma existence of linear complements, unique decomposition `decomp`, and the bounded modular subspace lattice `SubspaceLattice V` (65/65 theorems, 11 definitions).

- **`MIDSP_1`** (index 169, `MizarCCL/MIDSP_1.lean`): Midpoint algebras `MidStr`/`MidSp`, cancellation laws, bound-vector congruence `@@` and `##`, free vectors `p~`, atlas `vect(a, b)`, and the abelian vector group `vectgroup(M)` (1 structure, 18 definitions, 56/56 theorems).

- **`FUNCSDOM`** (index 170, `MizarCCL/FUNCSDOM.lean`): Real function spaces `Funcs(A, REAL)` — pointwise operations, 2-dimensional basis construction, `RealVectSpace(A)`, commutative ring `RRing(A)`, and real algebra `AlgebraStr` / `RAlgebra(A)` (1 structure, 11 definitions, 27/27 theorems).

- **`VECTSP_2`** (index 171, `MizarCCL/VECTSP_2.lean`): Integral domains `domRing`, skew-fields `Skew-Field`, division arithmetic, `RightModStr` and `BiModStr`, left/right/bi-module constructions over rings, and `MOD_1` module arithmetic (2 structures, 15 definitions, 37/37 theorems).

- **`FILTER_0`** (index 172, `MizarCCL/FILTER_0.lean`): Filters, principal filters, Zorn-lemma ultrafilters, implicative (Heyting) lattices `p => q`, deduction theorem, Stone separation, filter sublattices `latt F`, and filter congruences `equivalence_wrt F` (14 definitions, 74/74 theorems).

### `LATTICE2` (Index 173)
Translated `vendor/mml/lattice2.miz` into `MizarCCL/LATTICE2.lean` (1255 lines, 7 definitions, 68 theorems `th1`–`th68`, 5 cluster registrations). Covers function restriction/override lemmas, algebraic absorption characterization of lattices, the dual lattice `L.:` and its involution, finite joins `FinJoin` and finite meets `FinMeet` via `SETWISEO.setwiseFold`, unity laws for `0_Lattice`/`1_Lattice`, distributivity over `FinJoin` in `D0_Lattice`, Heyting lattice (`H_Lattice`) characterization, and finite lattice boundedness/Heyting registrations. Full `lake build` green with zero warnings and standard axioms only.

- **`RLVECT_2` (index 174)**: Linear combinations in real linear spaces — `SumSet`, `Carrier`, `ZeroLC`, `SumLC`, algebraic operations on linear combinations, the space `LC_RLSpace(V)` and its subspace `LC_RLSpace(A)`, and FinSequence sums in `VectSpStr` over a ring `R` (20 definitions, 71/71 theorems, 0 warnings).

- **`METRIC_1` (index 175)**: Metric spaces — `MetrStruct`, `dist`, `DiscreteSpace`, `RealSpace`, `Ball`/`cl_Ball`/`Sphere`, pseudo-/semi-/non-symmetric-/ultrametric spaces, `ZeroSpace`, betweenness, and metric segments (1 structure, 32 definitions, 34/34 theorems, 0 warnings).

- **`REAL_LAT` (index 176)**: The lattice of real numbers `Real_Lattice` and the lattice of real-valued functions `RealFunc_Lattice A` as distributive lattices (`D_Lattice`) (6 definitions, 28/28 theorems, 0 warnings).

- **`CAT_2` (index 177)**: Subcategories, full subcategories, product categories `[:C, D:]`, curried bifunctors `S ?- c` / `S -? c'`, bifunctor construction (`th40`–`th41`), projection functors, paired functors `<:T, T':>`, and product functors `[:T, T':]` (12 definitions, 41/41 non-canceled theorems, 0 warnings).

### RLVECT_3 (Basis of Real Linear Space, index 178)
- Translated `vendor/mml/rlvect_3.miz` into `MizarCCL/RLVECT_3.lean` (1,169 lines; 4 definitions: `isLinearlyIndependent`, `linCarrier`, `Lin`, `isBasis`; 34/34 theorems `th1`–`th34`).
- Proved linearity of `SumLC` (`th1`–`th4`) via `RLVECT_2.SumLC_eq_fold_superset` and finite induction (`FINSET_1.sch_Finite`), linear independence and span algebra (`th5`–`th23`), basis extension (`th24`) and basis extraction (`th25`) via Zorn's lemma (`ORDERS_1.th67`), and all auxiliary theorems (`th28`–`th34`).

### GROUP_2 (Subgroups and Cosets of Subgroups, index 179)
- Translated `vendor/mml/group_2.miz` into `MizarCCL/GROUP_2.lean` (1,990 lines; 17 definitions; 156/156 theorems `th1`–`th156`).
- Covers subset products and inverses, subgroup existence and lattice meet `H1 /\ H2`, left/right cosets and their equipotence, coset families `LeftCosets`/`RightCosets`, finite disjoint union cardinality (`th156`), and Lagrange's theorem (`th147`: `card G = card H * Index H`; `th148`: `card H divides card G`; `th149`: index multiplicativity).
### VECTSP_4 (index 180): Subspaces and Cosets of Subspaces in Vector Spaces
`MizarCCL/VECTSP_4.lean` (1,178 lines) translates `vendor/mml/vectsp_4.miz` with 8 definitions (`isRing`, `isLinearlyClosed`, `isSubspace`, `mkSubspace`, `ZeroSubspace`, `OmegaSubspace`, `coset`, `isCoset`) and all 82/82 theorems (`th1`–`th82`), establishing the theory of linearly closed subsets, subspaces (including `ZeroSubspace` and `OmegaSubspace`), and cosets of subspaces in vector spaces over fields.
### VECTSP_5 (index 181): Operations on Subspaces in Vector Space
`MizarCCL/VECTSP_5.lean` (1,618 lines) translates `vendor/mml/vectsp_5.miz` with 10 definitions (`sumCarrier`, `subAdd`, `subMeet`, `Subspaces`, `isTheDirectSumOf`, `isLinearCompl`, `decomp`, `SubJoin`, `SubMeet`, `SubspaceLattice`), 1 registration (`Subspaces_nonempty`), Zorn's-lemma existence of linear complements over a field (`exists_linear_compl`), and all 62/62 theorems (`th1`–`th62`), establishing subspace sum/meet algebra, the modular law, direct sums, linear complements, unique decompositions, and the bounded modular (and complemented over fields) subspace lattice.
### NORMSP_0 (index 182): Preliminaries to Normed Spaces
`MizarCCL/NORMSP_0.lean` (227 lines) translates `vendor/mml/normsp_0.miz` with 2 structures (`NStr`, `NZeroStr`), 4 definitions (`norm`, `normFun`, `isDiscerning`, `isReflexive`), and all registrations and redefinition compatibilities for pointwise norms of partial functions and sequences.
### NORMSP_1 (index 183): Real Normed Space
`MizarCCL/NORMSP_1.lean` (1,012 lines) translates `vendor/mml/normsp_1.miz` with 1 structure (`NORMSTR`), 9 definitions (`isRealNormSpaceLike`, `isRealNormSpace`, `isSequenceOf`, `seqAdd`, `seqSub`, `seqSubPt`, `seqSmul`, `isConvergent`, `lim`), `exists_RealNormSpace`, and all 28/28 theorems (`th1`–`th28`) on real normed spaces, sequences, convergence, and limit algebra.


### VFUNCT_1 (index 184)
`MizarCCL/VFUNCT_1.lean` (1,363 lines) formalizes algebra of vector-valued partial functions into real linear and normed spaces: pointwise addition `fAdd`, subtraction `fSub`, scalar-function multiplication `fMul`, scalar multiplication `fSmul`, negation `fNeg`, and boundedness on subsets `isBoundedOn` (6 definitions, 4 totality registrations, and all 57 theorems `th1`–`th57`, covering zero-preimages, algebraic and norm identities, domain restrictions, totality, boundedness, and constancy).


### VECTSP_6 (index 185)
`MizarCCL/VECTSP_6.lean` (1,532 lines) formalizes linear combinations in vector spaces over arbitrary fields `GF`: `isLinearCombination`, finite support `Carrier`, `ZeroLC`, `isLinearCombinationOf`, FinSequence scaling `lcApply`, finite-support sum `SumLC` (characterized via one-to-one enumerations using `RLVECT_2.Sum_eq_setwiseFold` and `SETWOP_2`), and pointwise operations `lcAdd`, `lcSmul`, `lcNeg`, `lcSub` (11 definitions and all 49 theorems `th1`–`th49`).


### VECTSP_7 (index 186)
`MizarCCL/VECTSP_7.lean` (835 lines) formalizes linear independence, linear spans `Lin(A)`, and bases of vector spaces over arbitrary fields `GF` (3 definitions, 2 registrations, and all 20 theorems `th1`–`th20`, including Zorn's lemma proofs of basis extension `th17`/`th19` and basis extraction `th18`/`th20` via `ORDERS_1.th67`).


### GROUP_3 (index 187)
`MizarCCL/GROUP_3.lean` (2,055 lines) formalizes the classes of conjugation and normal subgroups in arbitrary groups: the set of strict subgroups `Subgroups G`, element/subset/subgroup conjugation (`a |^ b`, `A |^ g`, `A |^ B`, `H |^ a`), conjugacy equivalence relations and conjugacy classes for elements, subsets, and subgroups, normal subgroups (including the index-2 normality theorem `th128`), and normalizers with orbit-stabilizer index formulas (`th130`, `th135`, `th136`) (15 definitions, 3 registrations, and all 139 theorems `th1`–`th139`).


### GROUP_4 (index 188)
`MizarCCL/GROUP_4.lean` (1971 lines) formalizes the lattice of subgroups of a group: finite sequence products `Product F`, pointwise integer-power sequences `F |^ I`, generated subgroups `gr A` (with explicit word characterization `th28`), maximal subgroups and the Frattini subgroup `Phi(G)` (including the Zorn's-lemma characterization `Phi(G) = {a ∈ G : a is non-generating}` `th41`/`th42`), subgroup products `H1 * H2` and joins `H1 "\/" H2`, and the bounded subgroup lattice `lattice G` with `Bottom = (1).G` and `Top = (Omega).G` (2 schemes, 12 definitions, 1 registration, and all 73 theorems `th1`–`th73`).

### `GR_CY_1` (index 189): Cyclic Groups

We formalized Mizar `GR_CY_1` in `MizarCCL/GR_CY_1.lean` (1,028 lines: 6 definitions, 6 registrations, and all 23 theorems `th1`–`th23`). Building on `GROUP_4`, `FINSOP_1`, `INT_1`, `INT_2`, `NAT_D`, and `CARD_1`, we define integer-sequence sums `SumInt`, the additive group of integers `INTGroup`, modular addition `addintN` and finite cyclic groups `INTGroupN`, and the cyclic predicate `isCyclic`. Key results include the power-product identity (`th4`), the generator characterization `b ∈ gr {a} ↔ ∃ j : Integer, b = a |^ j` (`th5`), Lagrange-type order divisibility `ord a | card G` and `a |^ card G = 1_G` (`th6`–`th10`), the subgroup classification for prime-order groups (`th12`), the heredity of cyclicity to subgroups (`th20`), cyclicity of prime-order groups (`th21`), and cyclicity of `ℤ/nℤ` (`th22`) and `ℤ` (`th23`).

### `REALSET2` (index 190): Properties of Fields

We formalized Mizar `REALSET2` in `MizarCCL/REALSET2.lean` (904 lines: 6 definitions, 8 cluster registrations, and all 26 theorems `th1`–`th26`). We construct the two-element field `dL_Z_2` (`ℤ/2ℤ`) from explicit four-point overrides `add_2` and `mult_2`, formalize the `Field-like` attribute (`isFieldLike`) characterizing fields via multiplicative `DnT` operations whose restriction to `NonZero L` is an `AbGroup`, prove the bidirectional cluster equivalence with `VECTSP_1.isField`, and establish the multiplicative inverse operator `revf` on `NonZero F` together with its uniqueness, involution, closure, and cancellation laws (`th1`–`th26`).

### `CONNSP_2` (index 191): Locally Connected Spaces

We formalized Mizar `CONNSP_2` in `MizarCCL/CONNSP_2.lean` (761 lines: 7 definitions and all 29 theorems `th1`–`th29`). Building on `PRE_TOPC`, `TOPS_1`, `TOPS_2`, and `CONNSP_1`, we define point and set neighborhoods (`isNeighborhoodOfPoint`, `isNeighborhoodOfSet`), local connectedness at a point, globally, and on subsets (`Def3`–`Def6`), and quasi-components (`qComponentOf`). Key results include the open-component characterization of local connectedness (`th18`), extension of connected open subsets of subspaces (`th19`), separation of disjoint closed connected sets by disjoint open connected sets in locally connected normal spaces (`th20`–`th21`), closedness of quasi-components (`th25`), inclusion `Component_of x ⊆ qComponent_of x` (`th26`), and the neighborhood characterization of closure (`th27`).

### `METRIC_3` (index 192): Cartesian Products of Metric Spaces

We formalized Mizar `METRIC_3` in `MizarCCL/METRIC_3.lean` (1723 lines: 3 schemes, 23 definitions, 9 `MetrSpace` registrations, and all 30 theorems `th1`–`th30`). We establish the 2-, 3-, and 4-tuple Cartesian lambda schemes (`sch_LambdaMCART`, `sch_LambdaMCART1`, `sch_LambdaMCART2`), construct the L1 product metric spaces on 2-, 3-, and 4-fold products (`MetrSpaceCart2`, `MetrSpaceCart3`, `MetrSpaceCart4`, `th1`–`th9`) and Euclidean L2 product metric spaces on 2- and 3-fold products (`MetrSpaceCart2S`, `MetrSpaceCart3S`, `th10`–`th18`) via full proofs of the 2D Minkowski inequality (`th12`) and the 3D Cauchy–Schwarz inequality (`th16`–`th17`), and instantiate the concrete taxicab and Euclidean spaces on `ℝ²` and `ℝ³` (`RealSpaceCart2`, `EuklSpace2`, `RealSpaceCart3`, `EuklSpace3`, `th19`–`th30`).

### `OPPCAT_1` (index 193): Opposite Categories and Contravariant Functors

We formalized Mizar `OPPCAT_1` in `MizarCCL/OPPCAT_1.lean` (1124 lines: 13 definitions, 1 registration, and all 70 active theorems `th2`–`th13`, `th15`–`th72`). We construct the opposite category `C opp` using domain-swapped composition `FUNCT_4.swapDom`, register it as a category, prove the standard categorical dualities (`monic`/`epi`, `invertible`, `initial`/`terminal`), define contravariant functors and the functor-reversing operators `/*S`, `*'S`, `S*'`, `id* C`, and `*id C`, and verify all functoriality and object-map laws.

### `FILTER_1` (index 194): Quotient Lattices and Filters

We formalized Mizar `FILTER_1` in `MizarCCL/FILTER_1.lean` (2308 lines: 6 schemes, 9 definitions, 3 registrations, and all 61 theorems `th1`–`th61`). We develop quotient unary and binary operations `u // R` and `b // R` on equivalence classes, construct quotient implicative and Boolean lattices `I // FI`, establish Cartesian product lattices `[:L1, L2:]` and lattice order isomorphisms via `LattRel L`, prove all Boolean and implicative equivalence identities (`th50`–`th60`), and prove the Boolean lattice direct decomposition theorem `B ≅ [:B // <.a.), latt <.a.):]` (`th61`).

### `NAT_LAT` (index 195): The Lattice of Natural Numbers and Its Sublattice

We formalized Mizar `NAT_LAT` in `MizarCCL/NAT_LAT.lean` (549 lines: 13 definitions, 5 registrations, and all 16 theorems `th1`–`th16`). We construct the divisibility lattice `Nat_Lattice` on `ℕ` with join `lcm` and meet `gcd` (lower-bounded by `0_NN = 1`), define the positive-integer sublattice `NatPlus_Lattice` on `NATPLUS = {n ∈ ℕ : 0 < n}`, formalize the general `SubLattice` mode via `REALSET1.restrictBinOp`, and prove `NatPlus_Lattice is SubLattice of Nat_Lattice` (`th16`).

### `GROUP_5` (index 196): Commutator and Center of a Group

We formalized Mizar `GROUP_5` in `MizarCCL/GROUP_5.lean` (1725 lines: all 10 definitions and all 82 theorems `th1`–`th82`). Key results include entrywise sequence conjugation (`th14`–`th15`), binary and triple commutator identities culminating in the Hall–Witt identity (`th46`), normality and join-bilinearity of commutator subgroups `[.N1, N2.]` (`th68`–`th71`), the derived subgroup `G'` and its inclusion in every index-2 subgroup (`th76`), and the center `center G` with its conjugacy-class characterization (`th77`–`th82`).

### `CAT_3` (index 197): Products and Coproducts in Categories

We formalized Mizar `CAT_3` in `MizarCCL/CAT_3.lean` (1838 lines: 2 schemes, all 18 definitions, and all 86 theorems `th1`–`th86`). We develop indexed families of morphisms (`doms`, `cods`, opposite families, and family compositions `F * f`, `f * F`, `F "*" G`), retractions and coretractions (composition closure, monic/epi/invertible characterizations, functor preservation, and `C opp` duality), terminal and initial unique morphisms `term` and `init`, indexed and binary categorical products (`th41`–`th61`), and indexed and binary coproducts (`th62`–`th86`) established via duality with `OPPCAT_1.oppCat` (`th71`, `th78`).

### `NATTRA_1` (index 198): Natural Transformations and Discrete Categories

We formalized Mizar `NATTRA_1` in `MizarCCL/NATTRA_1.lean` (1666 lines: 18 active definitions, 2 registrations, and all 47 active theorems `th1`, `th2`, `th4`–`th48`). We establish product-function and binary-operation restriction theorems (`th1`–`th2`), subcategory restriction and construction criteria (`th4`–`th10`), transformations, natural transformations, vertical composition, and natural equivalences with inverses (`th18`–`th31`), construct the full functor category `Functors(A, B)` on `NatTrans(A, B)` (`th32`–`th36`), and develop discrete categories and the identity subcategory `IdCat(C)` including `IdCat([:A, B:]) = [:IdCat(A), IdCat(B):]` (`th37`–`th48`).

### `MATRIX_1` (index 199): Matrices — Abelian Group of Matrices

We formalized Mizar `MATRIX_1` in `MizarCCL/MATRIX_1.lean` (1332 lines: 2 schemes, 16 definitions, 6 registrations, and all 47 theorems `th1`–`th47`). We define tabular finite sequences, `Matrix of D` and `Matrix of m, n, D`, matrix `width`, `Indices`, entry access `entry`, and prove the matrix lambda and existence schemes (`sch_MatrixLambda`, `sch_MatrixEx`). We construct matrix transpose, rows `Line` and columns `Col`, square matrix addition, negation, zero, identity, and diagonal matrices, prove that `n-G_Matrix_over F` forms an Abelian group (`G_Matrix_over_isAbGroup`), and establish `Values M = Union (rngs M)` as a finite set satisfying `card (Values M) ⊆ len M * width M` (`th46`).

### `PCOMPS_1` (index 200): Paracompact and Metrizable Spaces

We formalized Mizar `PCOMPS_1` in `MizarCCL/PCOMPS_1.lean` (842 lines: 1 scheme, 8 definitions, 5 registrations, and all 36 theorems `th1`–`th36`). We define locally finite subset families and the closure family `clf FX`, prove that `clf` preserves local finiteness (`th18`) and commutes with arbitrary unions of locally finite families (`th20`–`th21`), establish that compact spaces are paracompact (`th22`) and that Hausdorff paracompact spaces are regular (`th24`) and normal (`th25`), and construct the metric-induced topology `TopSpaceMetr PM` (`th33`–`th34`) together with `isMetricOf`, `SpaceMetr`, and metrizable spaces (`th35`–`th36`).

### `MIDSP_2` (index 201): Atlas of Midpoint Algebra

We formalized Mizar `MIDSP_2` in `MizarCCL/MIDSP_2.lean` (817 lines: 15 definitions, 8 registrations, and all 33 active theorems `th1`–`th23`, `th25`–`th34`; `th24` canceled). We define `Double`, `Half`, `midpoint_operator` (uniquely 2-divisible) Abelian groups, group atlases `isAtlasOf`, and associating atlases, establish that `vectgroup(M)` is a `midpoint_operator` Abelian group with associating atlas `vectFn M` (`th21`–`th23`), construct the induced midpoint space `MidSpOf` from any atlas (`th25`–`th26`), prove the representation theorem characterizing midpoint spaces by associating atlases (`th27`), and develop the `AtlasStr`/`ATLAS` interface (`th28`–`th34`).

### `ALI2` (index 202): Fix Point Theorem for Compact Spaces

We formalized Mizar `ALI2` in `MizarCCL/ALI2.lean` (676 lines: 1 definition, 1 mode, 1 registration, and Theorem 1). We define contractions `isContraction M f` on non-empty metric spaces, register their existence via constant functions with Lipschitz constant `1/2`, and prove the Banach Fixed Point Theorem for compact metric spaces (`th1`): any contraction on a non-empty metric space `M` whose induced metric topology `TopSpaceMetr M` is compact has a unique fixed point, established via a centered nested family of closed sublevel sets of `x ↦ dist(x, f(x))`, `COMPTS_1.th4`, Bernoulli's inequality, and the Archimedean property (`SEQ_4.th3`).

### `BHSP_1` (index 203): Real Unitary Space. Preliminary Concepts

We formalized Mizar `BHSP_1` in `MizarCCL/BHSP_1.lean` (1223 lines: 1 structure `UNITSTR`, 7 definitions, 2 registrations, and all 63 theorems `th1`–`th63`). We define real unitary spaces extending `RLVECT_1.RLSStruct` with a symmetric positive-definite bilinear scalar product `inner X x y`, prove inner-product algebra and the Cauchy–Schwarz inequality (`th19`), develop orthogonality and the Pythagorean theorems (`th20`–`th25`), construct the induced norm `norm` and metric `dist` satisfying the triangle and reverse triangle inequalities (`th26`–`th43`), and establish all 20 vector-sequence algebraic identities (`th44`–`th63`).

### `BHSP_2` (index 204): Introduction to Banach and Hilbert Spaces - Part II

We formalized Mizar `BHSP_2` in `MizarCCL/BHSP_2.lean` (987 lines: all 7 definitions, 1 lemma `lm1`, and all 56 theorems `th1`–`th56`). We define sequence convergence and limits in real unitary spaces, prove uniqueness and linearity of limits (`th1`–`th19`), construct the real-valued norm and distance sequences `normSeq` and `distSeq` and establish continuity of the norm and metric under sequence operations (`th20`–`th39`), and develop open balls, closed balls, and spheres including translation invariance and `Ball(x, r) ∪ Sphere(x, r) = cl_Ball(x, r)` (`th40`–`th56`).

### `ENS_1` (index 205): Category Ens

We formalized Mizar `ENS_1` in `MizarCCL/ENS_1.lean` (1677 lines: all 26 active definitions, 5 registrations, and all 65 active theorems `th1`–`th20`, `th22`–`th66`; `def12` and `th21` canceled). We define `Funcs(V)`, `Maps(V)`, `Maps(A, B)`, identity mappings, and mapping composition (`th1`–`th20`), construct the category `Ens(V)` of sets and mappings for any non-empty set `V` (`th22`–`th40`), characterize its initial objects (empty set), terminal objects (singletons), monomorphisms (injective maps), epimorphisms (surjective maps), and full subcategories, and develop the covariant, contravariant, and bifunctorial hom-functors `hom?-(V, a)`, `hom-?(V, a)`, and `hom??(V, C)` together with their object actions and currying identities (`th41`–`th66`).

### `BORSUK_1` (index 206): Retracts and Decompositions

We formalized Mizar `BORSUK_1` in `MizarCCL/BORSUK_1.lean` (1875 lines: all 18 definitions, 11 registrations, and all 43 theorems `th1`–`th43`). We establish the neighborhood characterization of continuity and preimages of neighborhoods (`th1`–`th4`), construct the product topological space `[:X, Y:]`, `Base-Appr A`, and projection image functions `Pr1`/`Pr2`, and prove the Tube Lemma (`th5`–`th25`). We then construct quotient spaces `space D`, canonical projections `Proj D`, trivial extensions `TrivExt D`, upper semicontinuous decompositions into compacta (`DECOMPOSITION`), and the closed subspace embedding of `space D` into `space (TrivExt D)` (`th26`–`th39`), culminating in the unit interval `I[01]` and Borsuk's quotient retract and strong deformation retract theorems (`th40`–`th43`).

We formalized Mizar `TBSP_1` in `MizarCCL/TBSP_1.lean` (1356 lines: all 8 definitions, 9 registrations, and all 26 theorems `th1`–`th26`). We establish real-power estimates for `0 < L < 1` via Bernoulli's inequality (`th1`–`th3`), define totally bounded metric spaces, sequences, convergence, limits, Cauchy sequences, and completeness (`th4`–`th6`), and prove the Banach Fixed Point Theorem (`th7`) as well as that compactness of `TopSpaceMetr T` implies completeness (`th8`) and total boundedness (`th9`). We then develop bounded metric spaces and subsets (`th10`–`th19`), including that total boundedness implies boundedness, and formalize the diameter of bounded subsets (`th20`–`th25`) and boundedness of the range of any Cauchy sequence (`th26`).


We formalized Mizar `GRCAT_1` in `MizarCCL/GRCAT_1.lean` (1160 lines: 1 structure `GroupMorphismStr`, 30 definitions, 13 registrations, and all 31 active theorems). We establish universe closure for tuples and `Trivial-addLoopStr` (`th1`–`th3`, `th6`), full subcategories `cat(O)`, zero maps, additive composition, group morphisms, and associative composition (`th7`, `th9`–`th22`). We then construct the set-encoded `GroupObjects(UN)`, `Morphs(V)`, `dom(V)`, `cod(V)`, `comp(V)`, prove that `GroupCat(UN)` is a category (`th24`–`th36`), construct the full subcategories `AbGroupCat(UN)` (`th37`) and `MidOpGroupCat(UN)`, and prove the trailing bijection-inverse theorem (`th_waybel29_1`).


We formalized Mizar `GROUP_6` in `MizarCCL/GROUP_6.lean` (1922 lines: all 11 definitions, 5 registrations, and all 81 theorems `th1`–`th81`). We establish subgroup-relative coset and intersection compatibility, derived-subgroup containment, normality of `B ∩ N` in `B`, and trivial-group cardinality (`th1`–`th12`). We construct the quotient group `G ./. N` via coset multiplication `CosOp N`, prove the group registration, subgroup and normal-subgroup inheritance (`th28`–`th29`), and the abelianization criterion `G ./. N` commutative iff `G' ≤ N` (`th30`). We then formalize group homomorphisms, trivial and natural homomorphisms, kernels `Ker g` and images `Image g`, injectivity/surjectivity/bijectivity characterizations (`th31`–`th65`), and group isomorphisms culminating in the First (`th78`–`th79`), Third (`th80`), and Second (`th81`) Isomorphism Theorems.



We formalized Mizar `MATRIX_2` in `MizarCCL/MATRIX_2.lean` (1013 lines: all 14 definitions, registrations, and all 26 theorems `th1`–`th26`). We establish entries and addition of constant `n × m` matrices `(n, m) --> a`, dimensions, indices, and entries of 2×2 matrices `(a, b)][(c, d)` and 1×1 matrices `<*<*a*>*>` (`th1`–`th6`), together with row, column, and transpose laws including `(M@)@ = M`, `Line(M, i) = Col(M@, i)`, and `Line(M@, j) = Col(M, j)` (`th7`–`th16`). We define upper and lower triangular matrices (showing diagonal matrices are both), column/row deletion `DelCol`, `DelLine`, and `Deleting`, permutational sets and `Permutations n` (`th17`–`th19`), the symmetric group `Group_of_Perm n` with identity `idseq n` (`th20`–`th24`), transpositions, even permutations (`th25`), signed elements `-(x, p)`, `FinOmega`, and finiteness of `Permutations n` (`th26`).



We formalized Mizar `MONOID_0` in `MizarCCL/MONOID_0.lean` (1251 lines: all definitions, registrations, and all 44 active theorems). We define `constituted-Functions` and `constituted-FinSeqs` structures, binary-operation and `MultMagma` invertibility, cancelability, idempotence, and unique decomposability (`th1`–`th4`, `th6`–`th7`, `th10`, `th13`–`th14`), and prove that an associative magma is invertible iff it is unital and has an inverse operation (`th15`). We formalize monoids, well-unital `MonoidalExtension` uniqueness (`th16`–`th20`), and `SubStr` / `MonoidalSubStr` restriction and algebraic inheritance (`th21`, `th23`–`th37`), followed by the concrete monoids `<REAL,+>`, `<NAT,+>`, `<REAL,*>`, `<NAT,*>`, the free monoid `D*+^`, partial and total function monoids `GPFuncs X` and `GFuncs X`, and the permutation group `GPerms X` (`th39`–`th40`, `th43`, `th50`, `th52`, `th54`, `th60`, `th63`, `th69`–`th71`, `th74`–`th75`, `th77`–`th78`).



We formalized Mizar `RUSUB_1` in `MizarCCL/RUSUB_1.lean` (490 lines: all 5 definitions, subspace registration, and all 43 active theorems). We define subspaces of real unitary spaces by lifting `RLSUB_1.isSubspace` with the restricted inner product `W.scalar = restrictBinOp V.scalar W.carrier`, prove that every subspace of a real unitary space is itself a real unitary space inheriting all vector-space and inner-product operations (`th2`–`th3`, `th6`–`th7`, `th9`–`th11`, `th14`–`th18`), establish reflexivity, antisymmetry, transitivity, extensionality, and carrier characterization of subspaces (`th19`–`th22`, `th24`–`th25`), construct the zero and full subspaces `(0).V` and `(Omega).V` (`th29`–`th31`), and prove the complete coset theory for `v + W` (`th36`–`th37`, `th39`–`th41`, `th43`–`th46`, `th48`–`th50`, `th52`–`th53`, `th55`, `th57`, `th59`–`th63`, `th72`).


We formalized Mizar `RUSUB_2` in `MizarCCL/RUSUB_2.lean` (734 lines: all 8 definitions, `SubspaceLattice`, and all 63 theorems `th1`–`th63`). Lifting the linear-subspace operations of `RLSUB_2` via inner-product restriction, we define subspace sum `W1 + W2` and intersection `W1 /\ W2` and prove their algebraic laws including idempotence, commutativity, associativity, absorption, modularity (`th29`), and the union-of-subspaces criterion (`th32`). We formalize `Subspaces(V)`, direct sums `V is_the_direct_sum_of W1, W2`, linear complements `Linear_Compl of W` (with existence), coset intersection characterizations (`th42`–`th43`), and unique direct-sum decompositions `v |-- (W1, W2)` (`th45`–`th53`). Finally, we prove that `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)` is a bounded (`01_Lattice`), modular, complemented lattice (`th54`–`th59`), together with meet monotonicity and coset corollaries (`th60`–`th63`).


We formalized Mizar `RLVECT_4` in `MizarCCL/RLVECT_4.lean` (1491 lines: scheme `LambdaSep3` and all 39 theorems `th1`–`th39`). We establish vector subtraction cancellation, scalar negation, and coset monotonicity/equality (`th1`–`th5`), prove the function-construction scheme `sch_LambdaSep3` and existence of linear combinations with prescribed coefficients on 1-, 2-, and 3-element sets (`th37`–`th39`), derive the 3-element `Sum(L)` formula and linear-independence criterion (`th6`–`th7`), and characterize spans `Lin{...}` and affine cosets `v + Lin{...}` for 1-, 2-, and 3-element sets (`th8`–`th16`). We prove invariance of linear independence of pairs and triples under elementary operations and dependence of proportional pairs/triples (`th17`–`th32`), 1D and 2D span equality (`th33`–`th34`, proving `Lin{w1, w2} = Lin{v1, v2}`, independence of `{w1, w2}`, and `w1 ≠ w2` via the 2×2 determinant), and linear-dependence characterizations for pairs and triples (`th35`–`th36`).


We formalized Mizar `RUSUB_3` in `MizarCCL/RUSUB_3.lean` (722 lines: both definitions `Lin` and `isBasis`, and all 45 theorems `th1`–`th45`). Lifting `RLVECT_3.Lin` via inner-product restriction, we establish span characterization, monotonicity, union and intersection laws, basis extension, and basis extraction (`th1`–`th15`). We prove that finite sums and linear combinations restrict and extend faithfully between a subspace `W` and its ambient space `V` (`th16`–`th20`), transfer linear independence between `W` and `V` (`th22`–`th23`), extend any basis of `W` to a basis of `V` (`th24`), establish non-redundancy `v ∉ Lin(A \ {v})` and maximality of bases (`th25`–`th26`), and prove `Lin_V(A) = Lin_W(A)` (`th27`–`th28`). Finally, we lift the 1-, 2-, and 3-element span, coset, and span-equality theorems (`th29`–`th39`) together with zero-subspace, meet/join, and coset corollaries (`th40`–`th45`).


We formalized Mizar `RLVECT_5` in `MizarCCL/RLVECT_5.lean` (1537 lines: all 3 definitions `isFiniteDimensional`, `dim`, `nSubspacesOf`, and all 41 theorems `th1`–`th41`). We establish permutation and superset-enumeration invariance of linear-combination sums (`th1`–`th6`), faithful restriction and extension of linear combinations between subspaces and ambient spaces (`th7`–`th13`), transfer of linear independence, basis extension, non-redundancy, maximality, and span invariance (`th14`–`th20`). We prove the Steinitz exchange lemma (`th21`) and finite Steinitz exchange theorem (`th22`), deduce that every basis of a finite-dimensional space is finite and all bases share the same cardinality (`th23`–`th25`), and define `dim V` with monotonicity, full-subspace equality `dim W = dim V ↔ W = V`, and 0-/1-dimensional characterizations (`th26`–`th32`). Finally, we prove Grassmann's formula `dim(W1 + W2) + dim(W1 /\ W2) = dim W1 + dim W2` (`th35`), the intersection dimension bound (`th36`), direct-sum additivity (`th37`), and the family `n Subspaces_of V` (`th38`–`th41`).



We formalized Mizar `RUSUB_4` in `MizarCCL/RUSUB_4.lean` (778 lines: all 9 definitions `isFiniteDimensional`, `dim`, `nSubspacesOf`, `isAffine`, `UpRLS`, `Up`, `isSubspaceLike`, `setAddVec`, `setAdd` with commutativity, and all 36 theorems `th1`–`th36`). Lifting `RLVECT_5` to real unitary spaces via `RUSUB_2` and `RUSUB_3`, we establish the Steinitz exchange lemma and theorem (`th1`–`th2`), finiteness and equal cardinality of bases in finite-dimensional real unitary spaces (`th3`–`th7`), dimension monotonicity, 0-/1-/2-dimensional characterizations (`th8`–`th14`), Grassmann's formula (`th15`), the intersection dimension bound (`th16`), direct-sum additivity (`th17`), and the family `n Subspaces_of V` (`th18`–`th21`). We then formalize `Affine` subsets, `Up(W)`, and `Subspace-like` subsets, proving that an affine subset containing `0.V` is subspace-like and coincides with the carrier of `Lin(A)` (`th22`–`th29`), and define subset translation `v + M` and Minkowski sum `M + N`, establishing `v + W = v + Up(W)`, `{v} + M = v + M`, and closure of `Affine` subsets under translation, intersection, and Minkowski addition (`th30`–`th36`).



We formalized Mizar `T_0TOPSP` in `MizarCCL/T_0TOPSP.lean` (704 lines: all 8 definitions, registrations, and all 13 theorems `th1`–`th13`). We establish the saturation preimage identity `f"(f.:A) = A` (`th1`), define homeomorphism and open maps, construct the indiscernibility equivalence relation `Indiscernibility(T)`, its partition `Indiscernible(T)`, the quotient space `T_0-reflex(T) = space Indiscernible(T)`, and the continuous open canonical map `T_0-canonical_map(T)` (`th2`–`th8`). We prove the `T_0` separation compatibility `def7`, show that `T_0-reflex(T)` is a `T_0-TopSpace` (`th9`), prove homeomorphism lifting from `T_0`-reflexes under fiberwise equipotence (`th10`), and establish the universal factorization property of `T_0-reflex(T)` for continuous maps into `T_0`-spaces (`th11`–`th13`).

We formalized Mizar `CANTOR_1` in `MizarCCL/CANTOR_1.lean` (467 lines: all 7 definitions, registrations, and all 18 theorems `th1`–`th18`). We define the union closure `UniCl`, finite-intersection closure `FinMeetCl`, topological bases and prebases, and the Cantor set `theCantorSet` (infinite product of `{0, 1}` with the product prebasis topology), establishing the closure and generation characterizations of bases and prebases (`th1`–`th18`).

We formalized Mizar `TSEP_1` in `MizarCCL/TSEP_1.lean` (2,040 lines: all 7 definitions, registrations, and all 93 theorems `th1`–`th93`). We establish subspace lattice operations (`subspaceUnion`, `subspaceMeet`, distributivity, closed/open subspaces, `th1`–`th33`), separation and weak separation of subsets including closed-closed-open and open-open-closed decompositions (`th34`–`th62`), and lift all separation and weak-separation characterizations to topological subspaces (`th63`–`th93`).

We formalized Mizar `TDLAT_1` in `MizarCCL/TDLAT_1.lean` (1,533 lines: all 12 definitions, 3 registrations, and all 44 theorems `th1`–`th44`). We prove closure-interior identities (`th1`–`th13`) and properties of condensed, closed-condensed, and open-condensed subsets (`th14`–`th29`), construct the complemented bounded lattice `DomainsLattice T` (`th30`), the Boolean lattices `ClosedDomainsLattice T` (`th31`–`th34`) and `OpenDomainsLattice T` (`th35`–`th38`), and prove both are sublattices of `DomainsLattice T` (`th39`–`th44`).

**LATTICE3** (`MizarCCL/LATTICE3.lean`, 1,639 lines) formalizes complete lattices and their poset counterparts: all 22 definitions (`Def1`–`Def22`, including `BoolePoset`, `LattPOSet`, `latt`, `Sup`, `Inf`, and infinite join/meet distributivity), registrations, both schemes (`SingleFraenkel` and `FuncFraenkel`), and all 55 theorems (`th1`–`th55`), including completeness and infinite distributivity of `BooleLatt X`, join-distributivity of complete implicative lattices, and the monadic supremum-map construction of complete lattices.

**TDLAT_2** (`MizarCCL/TDLAT_2.lean`, 1,637 lines) formalizes complete lattices of topological domains: all 4 definitions (`IntFam`, `isDomainsFamily`, `isClosedDomainsFamily`, `isOpenDomainsFamily`), the `ClFam` synonym for `PCOMPS_1.clf`, and all 110 non-canceled theorems (`th1`–`th16`, `th18`–`th111`; `Th17` is canceled in MML), establishing completeness and explicit supremum/infimum formulas for `DomainsLattice T`, `ClosedDomainsLattice T`, and `OpenDomainsLattice T`.

**TDLAT_3** (`MizarCCL/TDLAT_3.lean`, 1,227 lines) formalizes discrete, anti-discrete, almost-discrete, extremally disconnected, and hereditarily extremally disconnected topological spaces: all 5 definitions (`Def1`–`Def5`), registrations for spaces and subspaces, and all 53 theorems (`th1`–`th53`), culminating in the lattice-theoretic characterizations showing that `X` is extremally disconnected iff `DomainsLattice X` is modular (`th49`) iff it is Boolean (`th53`).

**TOPS_3** (`MizarCCL/TOPS_3.lean`, 1,218 lines) formalizes special subsets of topological spaces: redefinition characterizations of boundary, dense, and nowhere-dense subsets (`Def1`–`Def3`), everywhere-dense subsets (`Def4`), and all 85 theorems (`th1`–`th85`) covering decompositions, subspace preservation, and `TopStruct` extensionality from open/closed/interior/closure operators.

- **226. `URYSOHN1`** (`MizarCCL/URYSOHN1.lean`, 1,176 lines): Dyadic rationals `dyadic(n)`, `DYADIC`, `DOM`, `dyad(n)`, `axis(n, x)`, neighborhood/`T_1` redefinitions, `isBetween`, and all 24 theorems (`th1`–`th24`), culminating in the Urysohn inductive open-set extension step for normal spaces (`th24`).


- **227. `UNIALG_1`** (`MizarCCL/UNIALG_1.lean`, 242 lines): Universal algebra structure `UAStr`, attributes `isPartial`/`isQuasiTotal`/`isNonEmptyUAStr`, mode `Universal_Algebra`, `signature U1` (`def4`), theorem `th1`, and all cluster registrations.


- **228. `UNIALG_2`** (`MizarCCL/UNIALG_2.lean`): Subalgebras of universal algebras — similarity, `Operations`, closure, restricted operations `o/.A` and `Opers(U0, A)`, `SubAlgebra`, `UniAlgSetClosed`, `Constants`, `with_const_op`, `GenUnivAlg`, join/meet of subalgebras, `Sub(U0)`, `UniAlg_join`, `UniAlg_meet`, `UnSubAlLattice(U0)` (`isLattice`), and all 27 theorems (`th1`–`th27`).


- **229. `LANG1`** (`MizarCCL/LANG1.lean`): Context-free grammars (`DTConstrStr`, `GrammarStr`), productions, `Terminals`/`NonTerminals`, string derivation and derivability, `Lang(G)`, canonical grammars (`EmptyGrammar`, `SingleGrammar`, `IterGrammar`, `TotalGrammar`), `isEfective`, `isFiniteGrammar`, `finSeqMap` `f*`, `R[*]` relation closure, `imageGrammar` `G.f`, and all 18 theorems (`th1`–`th18`).



- **230. `DTCONSTR`** (`MizarCCL/DTCONSTR.lean`, 1491 lines): Decorated tree constructors and structural induction — `TS(G)`, `DTConstrInd`/`DTConstrIndDef`/`DTConstrUniqDef` schemes, `PeanoNat` with `PN-to-NAT`/`NAT-to-PN` bijection (`th11`–`th12`), `TerminalString`, `PreTraversal`, `PostTraversal`, their languages, and all 18 theorems (`th1`–`th18`).


- **231. `PRALG_1`** (`MizarCCL/PRALG_1.lean`, 1485 lines): Product of families of universal algebras — binary product `[:U1, U2:]` and `Inv(A, B)` (`th1`–`th7`), `TrivialOp`/`TrivialOps`/`Trivial_Algebra` (`th8`–`th10`), `Univ_Alg-yielding`/`1-sorted-yielding`/`equal-signature` families, `Carrier`, `ComSign`, `ManySortedOperation`/`equal-arity` (`th11`), `F..f`, `ComAr`, `EmptySeq`, `[[: O :]]`, `ProdOp`, `ProdOpSeq`, and `ProdUnivAlg A`.


- **232. `YELLOW_0`** (`MizarCCL/YELLOW_0.lean`, 973 lines): Bounds in posets and relational substructures — `sch_RelStrEx`, lower/upper-bounded and bounded `RelStr`, `ex_sup_of`/`ex_inf_of`, `sup`/`inf`, `Bottom`/`Top`, `SubRelStr`/`full`/`subrelstr`, meet/join/infs/sups-inheriting substructures, and all 70 theorems (`th1`–`th70`).

- **233. `CAT_5`** (`MizarCCL/CAT_5.lean`, 3338 lines): Categorial categories and slice categories — triple-like morphisms and the `CatEx`/`CatUniq`/`FunctorEx` schemes, meets of subcategories, images of functors, categorial sets and Categorial categories, `cat a`, full Categorial categories, `Hom o` and `o Hom`, slice and co-slice categories, slice functors and contrafunctors, and all 34 theorems.

- **234. `ALTCAT_1`** (`MizarCCL/ALTCAT_1.lean`, 1376 lines): Alternative categories — many-sorted lambda schemes, `AltGraph` and `AltCatStr`, binary compositions, compositional functions and `FuncComp`, quasi-, semi- and pseudo-functional categories, `EnsCat A`, units and identities `idm o`, discrete categories and `DiscrCat A`, and theorems `th1`–`th25`.

- **235. `ORDERS_3`** (`MizarCCL/ORDERS_3.lean`, 677 lines): On the category of posets — discrete relation structures, disconnected and connected subsets, monotone functions and `MonFuncs`, `Carr`, the `AltCatEx`/`AltCatUniq` schemes, and `POSAltCat P` with transitivity, associativity and units.

- **236. `YELLOW_1`** (`MizarCCL/YELLOW_1.lean`, 1158 lines): Boolean posets, posets under inclusion, and products of relational structures — `InclPoset`, `BoolePoset`, completeness/suprema/infima of `BoolePoset X` and `InclPoset T.topology`, `RelStr`-yielding families, `product J`, power structures `T|^I`, `MonMaps(S, T)`, and all 28 theorems (`th1`–`th28`).

- **237. `WAYBEL_0`** (`MizarCCL/WAYBEL_0.lean`, 1812 lines): Directed sets, nets, ideals, filters, and maps — directed/filtered subsets (`th1`–`th7`), `NetStr`/prenets/nets and `HoldsEventually` (`th8`–`th12`), `downarrow`/`uparrow` and lower/upper subsets (`th13`–`th39`), ideals, filters, `Ids`/`Filt`, `finsups`/`fininfs` (`th40`–`th62`), chains and semilattices (`th63`–`th64`), bound-preserving maps and order isomorphisms (`th65`–`th74`), and up-complete / meet-complete semilattices (`th75`–`th76`).

- **238. `QUANTAL1`** (`MizarCCL/QUANTAL1.lean`, 1173 lines): Quantales — `QuantaleStr`, `QuasiNetStr`, `GirardQuantaleStr`, Fraenkel/LUB-distributivity schemes, Blikle nets (`th7`), residuations `-r>` and `-l>` (`th11`–`th14`), cyclic and dualizing elements (`th15`–`th20`), Girard quantales, De Morgan laws, `delta` (`th21`–`th33`), and the complete lattice on the range of a monotone idempotent `\/`-distributive operator (`th34`).
- **YELLOW_2** (index 239/368, 1438 lines): Complete lattices (CCL Ch. 0, Sec. 2) — pointwise function order, `Image f`, monotone and idempotent maps, Knaster-Tarski fixed-point theorem, infs/sups-inheriting sublattices, ideal lattice `InclPoset (Ids L)`, `SupMap`, `IdsMap`, and indexed suprema/infima (6 definitions, 55 theorems `th1`–`th55`, all cluster registrations).
- **WAYBEL_1** (index 240/368, 2563 lines): Galois connections (CCL Ch. 0, Sec. 3) — distributivity, order isomorphism equivalence, Galois connections, upper/lower adjoints and adjoint functor theorems, projections, closure/kernel operators, `corestr`/`inclusion`, Heyting algebras, pseudocomplements, complements, and Boolean lattices (25 definitions, `lm1`–`lm7`, 87 theorems `th1`–`th87`, all cluster registrations).
- **YELLOW_3** (index 241/368, 1229 lines): Cartesian products of relational structures — `relProd` `["P, R"]`, `prodRelStr` `[:X, Y:]`, `isVoid`, sup/inf union schemes, directed/filtered/upper/lower product projections, and suprema/infima/completeness in products (6 schemes, 3 definitions, `lm1`, 49 theorems `th1`–`th49`, all cluster registrations).
- **YELLOW_4** (index 242/368, 1279 lines): Definitions and properties of the join and meet of subsets — `isFinerThan`, `isCoarserThan`, pointwise subset join `subsetJoin` and subset meet `subsetMeet`, associativity, commutativity, distributivity over union, cluster registrations, sup/inf formulas, ideal lattice operations in `InclPoset (Ids L)`, product projections, and `downarrow`/`uparrow` stability (4 definitions, `lm1`–`lm4`, 64 theorems `th1`–`th64`).
- **TMAP_1** (index 243/368, 2887 lines): Continuity of mappings over the union of subspaces — compatible function union `funcUnion`, subspace union/meet/neighborhood properties, pointwise continuity `isContinuousAt`, restriction `restrictMap` and inclusion `incl`, topological extension `extTopology` / `modifiedTop` / `modid` (and subspace variants), pasting lemmas for weakly separated, closed, and open subspaces, characterization of separated subspaces via pasting, and union of continuous mappings `mapUnion` (11 definitions, 141 theorems `th1`–`th141`).
- `TEX_1` (244/368, `MizarCCL/TEX_1.lean`, 1166 lines): discrete and almost discrete topological spaces, `cobool`, anti-discrete spaces `ADTS(D)`, single-point spaces `STS(D, d0)`, and all 37 theorems (`th1`–`th37`).

### `WAYBEL_2` (245/368) — Meet-continuous Lattices
- **Source:** `vendor/mml/waybel_2.miz` (Artur Korniłowicz)
- **Lean module:** `MizarCCL/WAYBEL_2.lean` (2791 lines)
- **Summary:** Translates scheme `ExNet`, net suprema `sup N`, finite-suprema nets `FinSups f`, pointwise-meet nets `x "/\" N`, binary operations `inf_op L` and `sup_op L`, meet-continuity (`satisfying_MC`, `meet-continuous`), all 56 theorems (`th1`–`th56`), lemma `lm1`, and all cluster registrations, culminating in the characterization of complete Heyting lattices as complete meet-continuous distributive posets (`th56`).

### `WAYBEL_3` (246/368) — The "Way-Below" Relation
- **Source:** `vendor/mml/waybel_3.miz` (Grzegorz Bancerek)
- **Lean module:** `MizarCCL/WAYBEL_3.lean` (1787 lines)
- **Summary:** Translates the way-below relation `<<`, compact elements, `waybelow`/`wayabove`, the axiom of approximation, continuous lattices, directed powers (`product J`), locally compact topological spaces, all 42 theorems (`th1`–`th42`), and all cluster registrations, including the characterization of `<<` in products of complete lattices (`th33`) and the equivalence between local compactness and continuity of the open-set lattice for regular spaces (`th41`–`th42`).

### `TEX_2` (247/368) — Maximal Discrete Subspaces of Almost Discrete Topological Spaces
- **Source:** `vendor/mml/tex_2.miz` (Zbigniew Karno)
- **Lean module:** `MizarCCL/TEX_2.lean` (1794 lines)
- **Summary:** Translates proper subspaces, singleton subspaces `Sspace(y)`, discrete and maximal discrete subsets/subspaces, choice scheme `sch_ExChoiceFCol`, all 73 theorems (`th1`–`th73`), and all cluster registrations, culminating in the existence of maximal discrete extensions (`th59`–`th61`) and continuous retractions from almost-discrete spaces onto their discrete and maximal discrete subspaces (`th68`–`th73`).

### `TEX_4` (248/368) — Maximal Anti-Discrete Subspaces of Topological Spaces
- **Source:** `vendor/mml/tex_4.miz` (Zbigniew Karno)
- **Lean module:** `MizarCCL/TEX_4.lean` (1375 lines)
- **Summary:** Translates anti-discrete subsets and set families, maximal anti-discrete sets `MaxADSet(x)` and `MaxADSet(A)`, maximal anti-discrete subspaces `MaxADSspace(x)` and `MaxADSspace(A)`, all 18 definitions/redefinitions, and all 89 theorems (`th1`–`th89`), including the identity `MaxADSet(x) = Cl {x} ∩ ⋂{G open | x ∈ G}` and open/closed separation of distinct maximal anti-discrete components (`th53`–`th54`).

### `TSP_1` (249/368) — On Kolmogorov Topological Spaces
- **Source:** `vendor/mml/tsp_1.miz` (Zbigniew Karno)
- **Lean module:** `MizarCCL/TSP_1.lean` (683 lines)
- **Summary:** Translates open/closed subspace characterizations, `T_0` (Kolmogorov) space, subset, and subspace characterizations (via separating open/closed sets and singleton closures), all 19 theorems (`th1`–`th19`), and registrations for discrete and anti-discrete spaces.

### `YELLOW_8` (250/368) — Baire Spaces and Sober Spaces
- **Source:** `vendor/mml/yellow_8.miz` (Andrzej Trybulec)
- **Lean module:** `MizarCCL/YELLOW_8.lean` (898 lines)
- **Summary:** Translates local bases (`x-quasi_basis`, `Basis of x`), Baire spaces and their characterization by countable unions of nowhere dense sets, irreducible closed sets, dense points, sober spaces (Hausdorff → sober → `T_0`), the cofinite topology `CofinTop X` with its closed-set characterization and the `T_1` non-sober example for infinite `X`, and the closed-neighbourhood characterization of regular spaces used for local compactness, covering all 6 definitions and all 28 theorems (`th1`–`th28`).

### `TOPMETR` (251/368) — Metric Spaces as Topological Spaces, Fundamental Concepts
- **Source:** `vendor/mml/topmetr.miz` (Agata Darmochwał and Yatsuka Nakamura)
- **Lean module:** `MizarCCL/TOPMETR.lean` (928 lines)
- **Summary:** Translates metric subspaces and restrictions `M|A`, closed-interval metric and topological spaces, ball families, compactness of metric spaces via finite ball-family subcovers, the real line `R^1` and `Closed-Interval-TSpace(a,b)` with `Closed-Interval-TSpace(0,1) = I[01]`, continuity of affine maps of `R^1`, subspace relations between restricted topologies and nested closed intervals, and the real-membered attribute, covering all definitions and all 24 theorems (`th1`–`th24`).

### `HEINE` (252/368) — The Heine-Borel Theorem
- **Source:** `vendor/mml/heine.miz`
- **Lean module:** `MizarCCL/HEINE.lean` (567 lines)
- **Summary:** Translates the distance formula in subspaces of RealSpace, the lower bound `n ≤ seq.n` for increasing natural-valued real sequences, the sequence `k to_power seq` and divergence of `2 to_power seq` to +∞, and the Heine-Borel theorem that every closed interval space `Closed-Interval-TSpace(a,b)` is compact, proved from the supremum of the finitely coverable initial segments.

### `TREAL_1` (253/368) — The Brouwer Fixed Point Theorem for Intervals
- **Source:** `vendor/mml/treal_1.miz` (Toshihiko Watanabe)
- **Lean module:** `MizarCCL/TREAL_1.lean` (1779 lines)
- **Summary:** Translates closed-interval subspaces of `R^1` (closedness, union, and meet), interval endpoints `(#)(a,b)` and `(a,b)(#)`, the affine maps `L[01](t1,t2)` and `P[01](a,b,t1,t2)` establishing homeomorphisms between `I[01]` and `Closed-Interval-TSpace(a,b)`, connectedness of `I[01]` and every `Closed-Interval-TSpace(a,b)`, and the Brouwer fixed point theorem for `I[01]`, `Closed-Interval-TSpace(a,b)`, and subspaces of `R^1` (`th1`–`th24`, `lm1`–`lm2`).

### `BORSUK_2` (254/368) — Introduction to Homotopy Theory
- **Source:** `vendor/mml/borsuk_2.miz` (Adam Grabowski)
- **Lean module:** `MizarCCL/BORSUK_2.lean` (1281 lines)
- **Summary:** Translates the Fraenkel cardinality scheme `FrCard`, the pasting lemma for compact subspaces of Hausdorff spaces (`th1`), openness of homeomorphism inverses (`th2`), paths, pathwise connected spaces (implying connectedness), path concatenation `P + Q` and reversal `-P` with constant-path identities (`th5`–`th7`, `th13`–`th15`), continuity of product maps `[:f,g:]` (`th8`–`th10`), product separation axioms (`T_0`, `T_1`, `T_2`), compactness/`T_2`/pathwise connectedness of `I[01]`, and path homotopy with reflexivity and symmetry (`th12`).

- **`YELLOW_6`** (*Moore-Smith Convergence*, A. Trybulec): `MizarCCL/YELLOW_6.lean` (1547 lines) — universe of nets `NetUniv`, parametrized families `net_set` and iterated nets `Iterated J`, poset of open neighborhoods, net limits `Lim N`, Hausdorff uniqueness of limits (`Th35`), convergence classes, `ConvergenceSpace`, and Kelley's theorem (`Th44`).

- **`MSUALG_1`** (*Many Sorted Algebras*, A. Trybulec): `MizarCCL/MSUALG_1.lean` (602 lines) — many-sorted signatures `ManySortedSign`, `ManySorted`, `MSAlgebra`, `Args`/`Result`/`Den`, and equivalence with one-sorted universal algebras via `MSSign`/`MSAlg` and `1-Alg` (`Th1`–`Th10`).

- **`PRALG_2`** (*Products of Many Sorted Algebras*, B. Madras): `MizarCCL/PRALG_2.lean` (871 lines) — `Commute`, `Frege`, binary products `[:U1, U2:]`, `MSAlgebra-Family`, `Carrier`, `SORTS`, `OPER`, `OPS`, and arbitrary direct products `product A` (`Th1`–`Th12`).

- **`MSUALG_2`** (*Subalgebras of a Many Sorted Algebra. Lattice of Subalgebras*, E. Burakowska): `MizarCCL/MSUALG_2.lean` (1373 lines) — constants of a many-sorted algebra, opers-closed many-sorted subsets, subalgebras `MSSubAlgebra` and their meets and joins, generated subalgebras `GenMSAlg`, the set `MSSub(U0)` of subalgebras, and the bounded lattice `MSSubAlLattice(U0)` (`Th1`–`Th33`, `Th35`).

- **`MSUALG_3`** (*Homomorphisms of Many Sorted Algebras*, M. Korolkiewicz): `MizarCCL/MSUALG_3.lean` (1102 lines) — many-sorted identity, inverse and composition, the action `F # x` on argument tuples, homomorphisms, epimorphisms, monomorphisms, isomorphisms, and the image subalgebra `Image F` with the epi–mono factorization (`Th1`–`Th16`, `Th20`, `Th22`).

- **`WAYBEL_5`** (*The Equational Characterization of Continuous Lattices*, M. Żynel): `MizarCCL/WAYBEL_5.lean` (2543 lines) — Theorem 2.1 characterizations of continuous lattices via ideal suprema, double-indexed sets and the Frege operator, componentwise `Sups`/`Infs`, Theorem 2.3 equational characterizations of continuous lattices, completely-distributive lattices and Heyting algebras (Corollary 2.5, `Th24`–`Th26`), and closure of continuous lattices under `CLSubFrame` subframes and infs-/directed-sups-preserving surjections (Theorem 2.7 (ii)–(iii), `Th27`–`Th32`).

- **`YELLOW_5`** (*Miscellaneous Facts about Relation Structure*, A. J. Marasik): `MizarCCL/YELLOW_5.lean` (824 lines) — lattice join/meet laws, difference `a \ b`, symmetric difference `a \+\ b`, `meets`/`misses` predicates, uniqueness of complements, dual distributivity, De Morgan laws, and Boolean lattice identities (`Th1`–`Th69`).

- **`YELLOW_7`** (*Duality in Relation Structures*, G. Bancerek): `MizarCCL/YELLOW_7.lean` (704 lines) — order duality `L opp`, duality of sups/infs, completeness, distributivity, complements, Boolean self-duality via `ComplMap L`, monotone/antitone maps and Galois connections, and dual characterization and self-duality of completely-distributive lattices (`Th1`–`Th51`).

- **`ALG_1`** (*Homomorphisms of algebras. Quotient Universal Algebra*, M. Korolkiewicz): `MizarCCL/ALG_1.lean` (1058 lines) — universal algebra homomorphisms, monomorphisms, epimorphisms, isomorphisms, and the isomorphism equivalence relation (`Th1`–`Th14`), image subalgebra `Image f` (`Th15`–`Th16`), congruences, quotient operations `QuotOp(o, E)`, quotient universal algebras `QuotUnivAlg(U1, E)`, and natural epimorphism `Nat_Hom(U1, E)` (`Th17`–`Th18`), kernel congruence `Cng(f)`, induced map `HomQuot(f)`, and First Isomorphism Theorem (`Th19`–`Th21`).

- **`WAYBEL_4`** (*Auxiliary and Approximating Relations*, A. Grabowski): `MizarCCL/WAYBEL_4.lean` (1801 lines) — auxiliary relations `Aux L`, `IntRel L`, `AuxBottom L`, and completeness of `InclPoset (Aux L)` (`Th1`–`Th15`); order isomorphism `Rel2Map L : InclPoset (Aux L) ≅ MonSet L` (`Th16`–`Th33`); `DownMap I`, approximating relations `App L`, meet-continuity of continuous lattices, and the characterization of continuous lattices via least approximating relations (`Th34`–`Th46`); strong interpolation `SI`, interpolation `INT`, and maximality/directedness exercises (`Th47`–`Th61`).

- **`WAYBEL_6`** (*Irreducible and Prime Elements*, B. Madras): `MizarCCL/WAYBEL_6.lean` (1689 lines) — inheritance of distributivity and meet-continuity along embeddings (`Th1`–`Th4`); open upper sets, open filters, and maximal elements in complements (`Th5`–`Th9`); meet-/join-irreducible elements `IRR L` and separation by irreducibles in continuous lattices (`Th10`–`Th14`); order-generating sets and `IRR L \ {Top L}` (`Th15`–`Th19`); prime/co-prime elements `PRIME L` and characteristic maps `chi((downarrow p)', L.carrier)` (`Th20`–`Th33`); Theorem 3.13 (`PRIME L` order-generating implies distributive and meet-continuous, `Th34`); Theorem 3.14 (distributive iff `PRIME L` order-generating iff Heyting, `Th35`–`Th36`); and Theorem 3.15 (completely-distributive iff continuous with every element a sup of co-primes iff distributive continuous with `L opp` continuous, `Th37`–`Th39`).
- **`WAYBEL_7`** (*Prime Ideals and Filters*, G. Bancerek): `MizarCCL/WAYBEL_7.lean` (2401 lines) — `BoolePoset X` properties (`Th1`–`Th11`); prime ideals and filters (`Th12`–`Th21`); ultrafilters, the Prime Ideal Theorem via Zorn's Lemma, and the Ultrafilter Lemma (`Th22`–`Th26`); cluster/convergence points, Proposition 3.20, Alexander's Lemma, and Proposition 3.22 (`Th27`–`Th33`); pseudoprime elements and Proposition 3.24 (`Th34`–`Th39`); and multiplicative auxiliary relations, Lemma 3.25, and the characterization of multiplicativity of `L-waybelow` (`Th40`–`Th46`).
- **`WAYBEL_8`** (*Algebraic Lattices*, R. Milewski): `MizarCCL/WAYBEL_8.lean` (948 lines) — `CompactSublatt L`, `compactbelow x`, axiom K, algebraic lattices, and Proposition 4.5 (`Th1`–`Th7`); structure-equality invariance (`Th8`–`Th18`); arithmetic lattices, Proposition 4.7, and Corollary 4.8 (`Th19`–`Th22`); directed-sups-preserving closure operators and Proposition 4.9 (`Th23`–`Th25`); and compactness of finite subsets and algebraicity of `BoolePoset X` (`Th26`–`Th31`).

### WAYBEL_9 — Topological Semilattices (index 268/368)
- `MizarCCL/WAYBEL_9.lean` (1,312 lines): formalizes `TopRelStr`, `isTopLattice`, net truncation (`truncateNet`), cluster points of nets (`isAClusterPointOfNet`), `limInf`, all 9 definitions, `lm1`–`lm8`, and all 41 theorems (`th1`–`th41`), culminating in the completeness, boundedness, and meet-continuity of compact Hausdorff topological semilattices with continuous left-meet translations (`th37`–`th41`).

### WAYBEL11 — The Scott Topology (index 269/368)
- `MizarCCL/WAYBEL11.lean` (1,409 lines): formalizes Scott-open/closed subsets, `property(S)`, `limInf`, `isSLimitOf`, `ScottConvergence`, `sigma`, `ScottConvergence_isTopological`, and all 48 theorems (`th1`–`th48`), including Remark 1.4, Lemma 1.2, Proposition 1.6 corollary, Lemma 1.7 (`(ITERATED_LIMITS)` implies continuity), Theorem 1.8 (`T` continuous iff `Convergence T = Scott-Convergence T`), and Proposition 1.10 (bases of `wayabove` sets and interior formulas).

### YELLOW_9 — Bases and Refinements of Topologies (index 270/368)
- `MizarCCL/YELLOW_9.lean` (1646 lines): formalizes inclusion nets (`incl`, `plusId`, `oppPlusId`), `FinMeetCl`/`UniCl` closure identities, bases and prebases of topologies and product spaces, topological augmentations (`isTopAugmentation`), topological extensions (`isTopExtension`), refinements (`isRefinement`), `exists_Refinement`, and all 61 theorems (`th1`–`th61`).

### TOPGRP_1 — The Definition and Basic Properties of Topological Groups (index 271/368)
- `MizarCCL/TOPGRP_1.lean` (1920 lines): formalizes group subset translations (`leftMult`, `rightMult`), homeomorphism characterizations, `HomeoGroup T` (`HomeoGroup_isGroup`), homogeneous spaces (`isHomogeneous`, `th35`–`th36`), `TopGrStr`, `isUnContinuous`, `isBinContinuous`, `isTopGroup`, `isTopologicalGroup`, `lm1`–`lm2`, and all 60 non-canceled theorems (`th1`–`th7`, `th9`–`th61`), including regularity of topological groups (`th60`).

### RUSUB_5 — Parallelity of Affine Subsets, Orthogonal Complements, and the Topology of Real Unitary Spaces (index 272/368)
- `MizarCCL/RUSUB_5.lean` (1213 lines): formalizes affine parallelism (`isParallelTo`), Minkowski difference (`setSub`), orthogonal complements (`OrtCompSub`, `OrtCompSet`), the Pythagorean theorem (`th30`), parallelogram law (`th31`), `FamilyOpenSet`, `TopUnitSpace`, and all 54 theorems (`th1`–`th54`).

### CONVEX1 (Index 273/368)
Formalized `CONVEX1` (Convex Sets and Convex Combinations) in `MizarCCL/CONVEX1.lean` (1,726 lines): subset scalar multiplication (`Def1`), convex sets (`Def2`), closure under scaling, Minkowski sums/differences, affine translations, arbitrary intersections, and closed/open half-spaces in real unitary spaces (`th1`–`th20`, `lm1`–`lm10`); convex linear combinations and 1-, 2-, and 3-element carrier formulas (`Def3`, `lm11`–`lm15`, `th21`–`th29`); and the convex hull `conv(M)` (`Def4`–`Def5`, `th30`–`th41`, `isConvex_inter`).

### MSAFREE (Index 274/368)
Formalized `MSAFREE` (Free Many Sorted Algebras) in `MizarCCL/MSAFREE.lean` (1,393 lines): many-sorted restriction `F || C` (`Def1`), disjoint union `coprod(X)` (`Def2`–`Def3`, `th2`), generator sets and freeness (`Def4`–`Def6`, `th3`), the term-tree grammar `DTConMSA(X)` and `FreeSort(X)` (`Def7`–`Def11`, `th4`–`th12`), the free many-sorted algebra `FreeMSA(X)`, free generator set `FreeGen(X)`, `Reverse(X)`, and the universal property and epimorphic representation of every non-empty many-sorted algebra (`Def12`–`Def21`, `th13`–`th19`).

### MSUALG_4 — Congruences and Quotient Many-Sorted Algebras (275/368)
Translated `vendor/mml/msualg_4.miz` into `MizarCCL/MSUALG_4.lean` (795 lines), covering all 6 theorems (`th1`–`th6`) and all 20 definitions on many-sorted equivalence relations, congruences, quotient algebras `QuotMSAlg`, natural epimorphisms `MSNatHom`, kernel congruences `MSCng`, induced quotient homomorphisms `MSHomQuot`, and the First Isomorphism Theorem (`th4`–`th6`).

### `MSAFREE1` (index 276/368)
Translated `vendor/mml/msafree1.miz` into `MizarCCL/MSAFREE1.lean` (661 lines): `th1`–`th5`, schemes `DTConstrUniq`, `FreeSortUniq`, and `ExtFreeGen`, definitions `Flatten` (Def1), `isDisjointValuedAlg` (Def2), and `SingleAlg` (Def3), `lm1`, and the disjoint-valuedness registrations for `FreeSort` and `FreeMSA`.

### `MSAFREE2` (index 277/368)
Translated `vendor/mml/msafree2.miz` into `MizarCCL/MSAFREE2.lean` (878 lines): `th1`–`th12`, definitions `SortsWithConstants`, `InputVertices`, `InnerVertices`, `isWithInputV`, `isInputValues`, `isCircuitLike`, `actionAt`, `FreeEnv`, `Eval`, `isFinitelyGenerated`, `isFiniteYieldingAlg`, `TrivialAlgebra`, `isMonotonic`, and `depth`, plus the monotonicity and free-term finiteness registrations.

### `MSUALG_5` (index 278/368)
Translated `vendor/mml/msualg_5.miz` into `MizarCCL/MSUALG_5.lean` (1248 lines): `th1`–`th21`, single- and many-sorted equivalence closure and equivalence-relation lattices `EqRelLatt` and `EqRelLattMS`, congruence join/meet closure (`th12`–`th16`), and the bounded congruence sublattice `CongrLatt A` with `Bottom = id A.Sorts` and `Top = [|A.Sorts, A.Sorts|]`.

### `CLOSURE2` (index 279/368)
Translated `vendor/mml/closure2.miz` into `MizarCCL/CLOSURE2.lean` (1163 lines): `th1`–`th42`, many-sorted powerset `Bool M`, `|.S.|` and `|:S:|`, subset-family and set-operator attributes, `ClosureStr`, and the mutual inverse correspondence between many-sorted closure operators and closure systems (`ClOpToClSys` and `ClSysToClOp`, `th41`–`th42`).

### `LATTICE4` (index 280/368)
Translated `vendor/mml/lattice4.miz` into `MizarCCL/LATTICE4.lean` (1392 lines): `th1`–`th43`, lattice homomorphisms and bijective isomorphism characterization (`isHomomorphism`, `def2`), preservation of implication/top/bottom/complement, `ClosedSubset`, `FinJoinId`/`FinMeetId` with distributive join-over-meet (`th25`), Boolean lattice subfields `isField`/`fieldBy`, `SetImp`, `compMap`, De Morgan laws for finite joins and meets (`th39`, `th41`), and the `field_by` characterization `th43`.

### WAYBEL12 (281/368): On the Baire Category Theorem
- `MizarCCL/WAYBEL12.lean` (1,623 lines): 44 theorems (`th1`–`th44`), 6 definitions (`def1`–`def6`), 4 lemmas (`lm1`–`lm4`), and 6 cluster registrations formalizing countable dense families, generator sets, Scott-open filter bases, the continuous-lattice Baire Category Theorem (`th43`), and the locally compact topological Baire Category Theorem (`th44`). Verified with `lake build`, zero warnings, zero `sorry`/`admit`/`axiom`.


### WAYBEL14 (282/368): The Scott Topology, Part II
- `MizarCCL/WAYBEL14.lean` (1969 lines): 45 theorems (`th1`–`th45`), 1 definition (`isJointlyScottContinuous`), and 3 cluster registrations formalizing joint Scott-continuity of `sup_op L`, sobriety/compactness/Baireness of continuous lattices, Theorem II-1.14 (seven-way characterization of continuous lattices via `InclPoset (sigma L)`), and Corollary II-1.15 (characterization of algebraic lattices). Verified with `lake build`, zero warnings, zero `sorry`/`admit`/`axiom`.


- **`YELLOW12`** (index 283/368): Translated *On the Characterization of Hausdorff Spaces* (`MizarCCL/YELLOW12.lean`, 1176 lines) covering all 50 theorems (`th1`–`th50`) and 7 cluster registrations, including inf/sup preservation of `inf_op` and `sup_op`, open/closed subsets of products and projections, Hausdorff equalizer/diagonal characterizations (`th45`–`th46`), and refinements of product topologies (`th47`–`th50`).

### `LATTICE5` (index 284/368)
Translated *On the Lattice of Equivalence Relations* (`MizarCCL/LATTICE5.lean`, 3189 lines): all 44 theorems (`th1`–`th44`), all 21 definitions (`EqRelLATT`, `isHomomorphism`, `isSublattice`, `are_joint_by`, `type_of`, `DistEsti` distance functions, `new_set`/`new_bi_fun`, transfinite one-step extensions `NextSet`/`NextDelta`, `isExtensionSeq`, `BasicDF`), and `lm2`–`lm4`, culminating in the Jónsson–Nation–Whitman theorem (`th44`) that every lattice is isomorphic to a sublattice of the lattice of equivalence relations on some set. Verified with `lake build`, zero warnings, zero `sorry`/`admit`/`axiom`.

### `YELLOW11` (index 285/368)
Translated *On the Characterization of Modular and Distributive Lattices* (`MizarCCL/YELLOW11.lean`, 1732 lines): all 14 theorems (`th1`–`th14`), all 5 definitions (`N_5`, `M_3`, `isModular`, `intervalSet`, `isInterval`), `lm1`–`lm3`, and all cluster registrations, formalizing the pentagon (`N_5`) and diamond (`M_3`) sublattice characterizations of modular and distributive lattices (`th9`–`th12`), the Diamond Isomorphism Theorem (`th14`), and completeness of finite lattices. Verified with `lake build`, zero warnings, zero `sorry`/`admit`/`axiom`.

### `YELLOW13` (index 286/368)
Translated *Introduction to Meet-Continuous Topological Lattices* (`MizarCCL/YELLOW13.lean`, 803 lines): all 28 theorems (`th1`–`th28`), all 5 definitions (`isLocalBasis`, `isCorrectBasis`, `isSpaceBasis`, `isTopologicalSemilattice`), `lm1`–`lm3`, and all cluster registrations, covering finite/discrete separation properties, `N ≅ InclPoset (Ids N)` for finite lattices (`th10`), inf-preservation of `x "/\"` in complete posets (`th11`–`th12`), neighborhood bases (`th13`–`th27`), and continuity of `x "/\"` in topological semilattices (`th28`). Verified with `lake build`, zero warnings, zero `sorry`/`admit`/`axiom`.

### `RLTOPSP1` (index 287/368)
Translated *Real Linear Topological Spaces* (`MizarCCL/RLTOPSP1.lean`, 2583 lines): all 71 theorems (`th1`–`th71`), `RLTopStruct`, `isLinearTopSpace`, all 13 definitions (`LSeg`, `isConvexMembered`, `setNeg`, `isSymmetric`, `isCircled`, `isCircledMembered`, `isAddContinuous`, `isMultContinuous`, `transl`, `isLocallyConvex`, `isBounded`, `mlt`), and all cluster registrations, covering translation and scaling homeomorphisms, compact–closed separation (`th57`), Hausdorffness of `T_1` linear topological spaces, `Cl A = meet {A + V}` (`th60`), circled and convex local bases (`th64`–`th67`), and `LSeg` addenda (`th68`–`th71`). Verified with `lake build`, zero warnings, zero `sorry`/`admit`/`axiom`.
- **RSSPACE** (288/368): `MizarCCL/RSSPACE.lean` (1040 lines; 13 definitions, 42 theorems) — Real Linear Space of Real Sequences (`Linear_Space_of_RealSequences`, `the_set_of_l2RealSequences`, `l_scalar`, `l2_Space`).

- **EUCLID** (289/368): `MizarCCL/EUCLID.lean` (1234 lines; 7 definitions, 80 theorems) — The Euclidean Space (`REAL n`, Euclidean norm `|.f.|`, `Pitag_dist`, `Euclid n`, `TOP-REAL n`, plane `TOP-REAL 2`, metric subspaces).

- **TOPMETR2** (290/368): `MizarCCL/TOPMETR2.lean` (689 lines; 0 definitions, 3 theorems) — Union of two functions and gluing two homeomorphisms on `I[01]`.

- **TOPREAL1** (291/368): `MizarCCL/TOPREAL1.lean` (2,148 lines; 13 definitions, 38 theorems, 3 schemes) — The topological space `E^2_T` and simple curves (arcs, `R^2-unit_square`, line-segment homeomorphisms, `LSeg(f, i)`, `L~f`, `being_S-Seq`, `being_S-P_arc`, and cardinal halflines).

- **TOPREAL3** (292/368): `MizarCCL/TOPREAL3.lean` (2,153 lines; 0 definitions, 46 theorems) — Special polygons in `TOP-REAL 2` (Euclidean distance in `Euclid 2`, axis-aligned segment characterizations and midpoints, ball convexity and orthogonal projections, `L~(f|i)` recursion, `being_S-Seq` prefix preservation and 3-point constructions, and L-shaped intersections).

- **TOPREAL2** (293/368): `MizarCCL/TOPREAL2.lean` (1749 lines; 2 definitions, 6 theorems, 3 cluster registrations) — Simple closed curves in `TOP-REAL 2` (`being_simple_closed_curve`, `Simple_closed_curve`, two-arc decomposition and compactness of `R^2-unit_square`, and two-arc characterizations `th5`–`th6`).

- **TOPREAL4** (294/368): `MizarCCL/TOPREAL4.lean` (2,246 lines; 3 definitions, 29 theorems, 1 lemma) — Connectedness conditions using polygonal arcs (`is_S-P_arc_joining`, `being_special_polygon`, `being_Region`, S-Seq truncation/extension `th11`–`th23`, and polygonal-arc connectedness of regions in `TOP-REAL 2` `th24`–`th29`).


- **GOBOARD1** (295/368): `MizarCCL/GOBOARD1.lean` (2,580 lines; 9 definitions, 37 theorems, 2 lemmas, 2 cluster registrations) — Introduction to Go-boards, Part I (`X_axis`, `Y_axis`, `Go-board`, `DelCol(G, i)`, `is_sequence_on`, row/column crossing theorems `th26`–`th37`).


- **GOBOARD2** (296/368): `MizarCCL/GOBOARD2.lean` (1,943 lines; 2 definitions, 18 theorems, 4 cluster registrations) — Introduction to Go-boards, Part II (`GoB(v1, v2)`, `GoB(f)`, `s.n.c.` criteria `th1`–`th8`, special-sequence refinement onto a Go-board `th11`–`th12`, and extremal row/column properties `th13`–`th18`).

- **SPPOL_1** (297/368): `MizarCCL/SPPOL_1.lean` (2,424 lines; 5 definitions, 41 theorems, 5 lemmas, 2 schemes, 5 cluster registrations) — Extremal properties of vertices on special polygons, Part I (`is_extremal_in`, `horizontal`, `vertical`, `alternating`, `are_generators_of`, compactness/closedness of `LSeg` and `L~f`, L-corner open-ball escape `th37`, and extremality of interior vertices of special-polygon generators `th38`).

- **SPPOL_2** (298/368): `MizarCCL/SPPOL_2.lean` (4,310 lines; 5 definitions/modes, 59 theorems, 17 lemmas, 23 cluster registrations) — Special polygons in `TOP-REAL 2` (`LSeg`/`L~` algebra, `unfolded`/`s.n.c.`/`special`/`being_S-Seq` preservation, `p1, p2 split P` and arbitrary two-point splitting `th50`–`th53`/`th58`–`th59`, axis-aligned rectangles `[.r1,r2,r1',r2'.]`, and compactness of `being_S-P_arc` and `Special_polygon_in_R2`).

- **GOBOARD5** (299/368): `MizarCCL/GOBOARD5.lean` (1881 lines; 8 definitions/modes, 31 theorems, 2 lemmas, 1 cluster registration) — Properties of Go-boards, Part I (`v_strip`, `h_strip`, `cell`, `s.c.c.`, `standard`, `special_circular_sequence`, `right_cell`, `left_cell`, strip/cell intersections `th23`–`th26`, and `left_cell(f, k) ∩ right_cell(f, k) = LSeg(f, k)` `th31`).

- **GOBOARD6** (300/368): `MizarCCL/GOBOARD6.lean` (3,341 lines; 93 theorems, 7 lemmas) — Properties of Go-boards, Part II (open-ball neighborhoods and `Int`/`Cl` characterizations in `TopSpaceMetr`/`TOP-REAL n`, interiors of all strip and cell types `th12`–`th30`, cell centers `th31`–`th39`, center-to-boundary and adjacent-center segments `th40`–`th81`, and `LSeg`–cell-interior meets `th82`–`th90`).

- **MOD_2** (301/368): `MizarCCL/MOD_2.lean` (1158 lines; 20 definitions/modes/structures, 29 theorems, 9 lemmas, 10 cluster registrations) — Morphisms of left modules (`TrivialLMod`, `homogeneous`, `LModMorphismStr`, `ZERO`, `ID`, composition `G*F`/`G*'F`, associativity and identity laws `th16`–`th18`) and the 3-element Fanoian field `Z_3` on `{0, 1, 2}` (`th22`–`th29`).

- **VECTSP_8** (302/368): `MizarCCL/VECTSP_8.lean` (621 lines; 9 definitions/modes, 15 theorems, 2 cluster registrations) — On the lattice of subspaces of a vector space (`lattice VS`, `SubVS-Family`, `carr`, `meet G`, completeness `th9`, `Lin S ⊆ S` `th10`, and `FuncLatt f` homomorphism/injectivity/identity theorems `th11`–`th15`).

- **MSUALG_7** (303/368): `MizarCCL/MSUALG_7.lean` (1,029 lines; 4 definitions, 24 theorems, 6 cluster registrations) — More on the lattice of congruences in a many sorted algebra (boundedness and completeness of `EqRelLattMS`, meet- and join-inheriting sublattices `th11`–`th19`, completeness of `RealSubLatt(r1, r2)` `th20`, and counterexamples separating meet- and join-inheriting sublattices `th21`–`th24`).

- **BORSUK_3** (304/368): `MizarCCL/BORSUK_3.lean` (1176 lines; 0 definitions, 23 theorems, 6 lemmas, 7 cluster registrations) — Properties of the product of compact topological spaces (`pr1`/`pr2` homeomorphisms `[:Y, X|{x}:] ≅ Y`, Tube Lemma open-slice theorem `th12`, product subspaces `th15`/`th21`/`th22`, compactness of `[:T1, T2:]` `th20`, and compactness of products of compact subsets `th23`).

- **ISOCAT_1** (305/368): `MizarCCL/ISOCAT_1.lean` (1,531 lines; 12 definitions/modes, 49 theorems) — Isomorphisms of categories (inverse functors `F"` `th10`–`th14`, product category isomorphisms `th16`–`th19`, left/right whiskering and horizontal composition / interchange law `th20`–`th44`, category equivalences being full, faithful, and essentially surjective `th45`–`th51`, and `IdMap C` `Def12`).

- **METRIC_6** (306/368): `MizarCCL/METRIC_6.lean` (1,082 lines; 7 definitions, 29 theorems, 3 cluster registrations) — Sequences in metric spaces (`bounded_metric` `th6`, `dist_to_point` and `sequence_of_dist` `th14`/`th21`, neighborhood and `Family_open_set` convergence characterizations `th15`–`th20`, subsequences of convergent/Cauchy sequences `th24`–`th25`, Cauchy implies bounded `th28`, and re-centered boundedness `th29`).

- **COH_SP** (307/368): `MizarCCL/COH_SP.lean` (1,512 lines; 27 definitions/modes/redefinitions, 46 theorems, 2 lemmas, 20 cluster registrations) — Coherent spaces, webs, and tolerance spaces (`Web`/`CohSp` bijection `th12`–`th15`, category of coherent spaces `CohCat(X)` `CohCat_isCategory`, and category of tolerance spaces `TolCat(X)` `TolCat_isCategory`).

- **MONOID_1** (308/368): `MizarCCL/MONOID_1.lean` (1737 lines; 9 definitions, 57 theorems, 1 lemma, 1 scheme, 10 cluster registrations/redefinitions) — Monoid of functions `.:(G, A)` (`th2`–`th25`), multisets and finitely-supported multisets `MultiSet_over A` / `finite-MultiSet_over A` (`th26`–`th43`), and subset monoids `bool G` (`th44`–`th57`).

- **MSATERM** (309/368): `MizarCCL/MSATERM.lean` (1,624 lines; 10 definitions/modes, 43 theorems, 1 lemma, 3 schemes, 5 cluster registrations/redefinitions) — Terms over many-sorted universal algebra (`S-Terms V`, term induction schemes, `the_sort_of t` `Def5`/`th14`–`th27`, compound terms and subtrees `th28`–`th29`, and evaluation trees `vt is_an_evaluation_of t, f` / `t@f` `th30`–`th43`).

- **MSUHOM_1** (310/368): `MizarCCL/MSUHOM_1.lean` (578 lines; 3 definitions, 26 theorems) — Correspondence between universal algebra and many-sorted algebra homomorphisms (sub-signature order `S <= S'`, algebra restriction `A Over S` `Def2`/`th9`, `MSAlg h = 0 .--> h` `Def3`, `(MSAlg h)#y = h * y` `th15`, forward and converse homomorphism/epimorphism/monomorphism/isomorphism theorems `th16`–`th24`, and functoriality `th25`–`th26`).

- **AUTALG_1** (311/368): `MizarCCL/AUTALG_1.lean` (788 lines; 7 definitions/modes, 35 theorems, 1 lemma, 3 cluster registrations) — Groups of automorphisms of universal algebras and many-sorted algebras (`UAAutGroup UA` `th1`–`th9`, `MSFuncs(A, B)` and bijections `th10`–`th20`, `MSAAutGroup U1` `th21`–`th30`, and the group isomorphism `UAAutGroup UA ≅ MSAAutGroup (MSAlg UA)` `th31`–`th35`).
- **312 `CIRCUIT1`** (`MizarCCL/CIRCUIT1.lean`, 1,440 lines): 7 definitions + 3 modes (`isCircuit`, `SetConstants`, `isInputFuncs`, `nthInputValues`, `isState`, `dependsOnIn`, `size`, `depthTree`, `depthVertex`, `depthCircuit`), 19 theorems (`th1`–`th19`), 2 cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.
- **313 `EXTENS_1`** (`MizarCCL/EXTENS_1.lean`, 808 lines): 1 lemma (`lm1`), 19 theorems (`th1`–`th19`), 1 cluster registration (`exists_nonEmpty_GeneratorSet`); zero `sorry`/`admit`/axioms, zero warnings.
- **314 `GRAPH_2`** (`MizarCCL/GRAPH_2.lean`, 3,573 lines): 13 definitions (`cut`, `glue`, `isTwoValued`, `isAlternating`, `VSet`, `isVertexSeqOf`, `alternatesVerticesIn`, `vertexSeq`, `isSimple`, `orientedVertexSeq`, `minAt`, `isNonDecreasingOn`, `isSplitAt`), 63 theorems (`th1`–`th63`), 8 lemmas (`lm1`–`lm8`), 5 cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.
- **315 `WEIERSTR`** (`MizarCCL/WEIERSTR.lean`, 1,344 lines): 10 definitions (`carrierOf`, `upperBound`, `lowerBound`, `distPoint`, `distMax`, `distMin`, `minDistMin`, `maxDistMin`, `minDistMax`, `maxDistMax`), 34 theorems (`th1`–`th34`), 2 lemmas (`lm1`–`lm2`); zero `sorry`/`admit`/axioms, zero warnings.
- **316 `COHSP_1`** (`MizarCCL/COHSP_1.lean`, 2943 lines): 25 definitions (`FlatCoh`, `Sub_of_Fin`, directed/filtered/d.union-closed/lattice predicates, `U-continuous`/`U-stable`/`U-linear`, `graph`, `Trace`, `StabCoh`, `LinTrace`, `LinCoh`, `'not'`, `U+`, `"/\"`, `"\/"`, `[*]`), 99 theorems (`th1`–`th99`), 7 lemmas (`lm1`–`lm7`), 1 scheme (`sch_MinimalElementwrtIncl`), and all cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.

- **317 `PUA2MSS1`** (`MizarCCL/PUA2MSS1.lean`, 2,286 lines): 16 definitions/modes (`DenUA`, `isIndexedPartition`, `indexOf`, `DomRel`, `relStep`, `relIter`, `LimDomRel`, `isPartitableWrt`, `isExactlyPartitableWrt`, `isAlgebraPartition`, `isAlgebraIndexedPartition`, `formMorphismBetween`, `isRougherThan`, `MSSign`, `canBeCharacterizedBy3`, `canBeCharacterizedBy`), 32 theorems (`th1`–`th2`, `th4`–`th33`; `Th3` canceled), 3 lemmas (`lm1`–`lm3`), 4 schemes, and all cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.

- **318 `ALTCAT_2`** (`MizarCCL/ALTCAT_2.lean`, 1007 lines): 15 definitions/modes (`ccSub`, `theHomSetsOf`, `theCompsOf`, `Alter`, `isReflexive`, `theEmptyCategory`, `isSubCatStr`, `ObCat`, `isFull`, `isIdInheriting`, `isSubcategory`), 34 theorems (`th1`–`th34`), 1 lemma (`lm1`), 3 schemes, and all cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.

- **319 `CLOSURE1`** (`MizarCCL/CLOSURE1.lean`, 1441 lines): 14 definitions/modes/structures (`MSSetOp`, `MSClosureStr`, `MSFull`, `MSClosureSystem`, `MSClosureOperator`, `MSFixPoints`, `ClOp->ClSys`, `ClSys->ClOp`, and attributes), 40 theorems (`th1`–`th40`), 2 lemmas (`lm1`–`lm2`), 1 scheme (`sch_MSSUBSET`), and all cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.

- **320 `MSUALG_6`** (`MizarCCL/MSUALG_6.lean`, 1,792 lines): 15 definitions/modes (many-sorted relations, elementary translations, translations, invariant/compatible/stable relations, `InvCl`, `StabCl`, `EqCl`, `CongCl`, congruence closures), 54 theorems (`th1`–`th54`), 2 lemmas (`lm1`–`lm2`), 4 schemes (`sch_TranslationInd`, `sch_MSRExistence`, `sch_MSRLambdaU`, `sch_MSRelCl`), and all cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.
- **321 `MSSCYC_1`** (`MizarCCL/MSSCYC_1.lean`, 1,706 lines): 5 definitions (`def1`, `isCyclic`, `isDirectedCycleLess`/`isWithDirectedCycle`, `isWellFounded`, `isFinitelyOperated`, plus `isDirected` synonym), 26 theorems (`th2`–`th27`; `Th1` canceled), 1 lemma (`lm1`), and all cluster registrations; zero `sorry`/`admit`/axioms, zero warnings.
- **322 `MSUALG_8`** (`MizarCCL/MSUALG_8.lean`, 1263 lines): 3 definitions (`CongrCl_elem`, `CongrCl_set`, `EqRelSet`), 20 theorems (`th1`–`th20`), 1 scheme (`sch_NonUniqSeqEx`), and all cluster registrations (`EqRelLatt` bounded & complete, `CongrLatt` meet- and join-inheriting); zero `sorry`/`admit`/axioms, zero warnings.
- **FUNCTOR0** (index 323, `MizarCCL/FUNCTOR0.lean`, 2497 lines): Functors for alternative categories (40 definitions/modes/structures, 49 theorems, 1 scheme, and cluster registrations), verified standalone with zero `sorry`/`admit`/`axiom`.
- **324 `FUNCTOR1`** (`MizarCCL/FUNCTOR1.lean`, 968 lines): 4 cluster registrations (`exists_transitive_withUnits_reflexive_AltCatStr`, `exists_nonEmpty_reflexive_SubCatStr`, `restrictFunctor_feasible`, `id_isOnto`), 21 theorems (`th1`–`th21`), and 1 lemma (`lm1`) covering set/inclusion composition, composition of one-to-one/faithful/onto/full/injective/surjective/bijective functors, restriction transitivity, full/faithful pointwise characterizations, and inverse functor identities; zero `sorry`/`admit`/axioms, zero warnings.
- **325 `PRALG_3`** (`MizarCCL/PRALG_3.lean`, 1,283 lines): 5 definitions/modes (`const` `Def1`, `proj` `Def2`, `isMSAlgebraClass` `Def3`, `quotFamily` `Def4`, `prodClass` `Def5`), 3 cluster registrations (`product_isNonEmpty`, `id_isNonEmpty`, `const_product_isFunction`), 1 lemma (`lm1`), and all 30 theorems (`th1`–`th30`) covering products/restrictions/equivalence classes, constants of product algebras, argument tuples, projections and universal property of products (`th29`), and the partition isomorphism theorem `product A ≅ product (product (A / EqR))` (`th30`); zero `sorry`/`admit`/axioms, zero warnings.
- **326 `MSALIMIT`** (`MizarCCL/MSALIMIT.lean`, 717 lines): 10 definitions (`Def1`–`Def10`), 6 cluster registrations, 2 lemmas (`lm1`–`lm2`), 6 theorems (`th1`–`th6`) covering ordered families of many-sorted algebras, normalized binding families, inverse limits (`InvLim`, including `InvLim B = product OAF` for discrete posets), trivial/MSS-membered signatures, `MSS_set`, and `MSS_morph`.
- **327 `MSUALG_9`** (`MizarCCL/MSUALG_9.lean`, 1313 lines): 2 definitions (`Mpr1`, `Mpr2`), 9 cluster registrations, 1 lemma (`lm1`), 36 theorems (`th1`–`th36`) covering many-sorted projections, trivial many-sorted algebras, congruence meets, quotient algebras, and the homomorphism factorization theorem.
- **328 `INSTALG1`** (`MizarCCL/INSTALG1.lean`, 1,760 lines): 5 definitions/modes, 10 cluster registrations, 1 lemma, 1 scheme, and 44 theorems covering feasible signatures, subsignatures, algebra reducts, and free-algebra translation homomorphisms.
- **329 `WAYBEL10`** (`MizarCCL/WAYBEL10.lean`, 1448 lines): 8 definitions/modes, 17 cluster registrations, 4 schemes, and 29 theorems covering closure operators, closure systems, and subalgebras.
- **330 `ALTCAT_3`** (`MizarCCL/ALTCAT_3.lean`, 760 lines): 12 definitions, 7 cluster registrations, 1 lemma, and 30 theorems covering inverses, retractions, coretractions, mono/epi/iso morphisms, and initial/terminal/zero objects and morphisms in `AltCatStr`.

- **331 `WAYBEL13`** (`MizarCCL/WAYBEL13.lean`, 1,541 lines): 2 cluster registrations, 5 lemmas (`lm1`–`lm5`), and 35 theorems (`th1`–`th35`) on algebraic and arithmetic lattices, ideal completions, products of algebraic lattices, isomorphism invariance, and Theorem 4.15.

- **332 `EQUATION`** (`MizarCCL/EQUATION.lean`, 1,923 lines): 8 definitions/modes, 7 cluster registrations, 1 lemma (`lm1`), and 38 theorems (`th1`–`th38`) on many-sorted inverse images, finitely-generated and free subalgebras, term algebras, and equation satisfaction under subalgebras, isomorphisms, quotients, and direct products.

- **333 `FUNCTOR2`** (`MizarCCL/FUNCTOR2.lean`, 754 lines): 11 definitions/modes, 3 cluster registrations, 2 lemmas (`lm1`–`lm2`), and 11 theorems (`th1`–`th11`) on transformations, natural transformations, and the category of covariant functors `Functors(A, B)`.
- `ALTCAT_4` (334/368): 5 definitions, 9 cluster registrations, 59 theorems (`MizarCCL/ALTCAT_4.lean`, 1,448 lines).
- `WAYBEL15` (335/368): 2 definitions, 2 cluster registrations, 6 lemmas, 32 theorems (`MizarCCL/WAYBEL15.lean`, 1,631 lines).
- `FUNCTOR3` (336/368): 6 definitions/modes, 8 cluster registrations, 2 lemmas, 43 theorems (`MizarCCL/FUNCTOR3.lean`, 1,995 lines).
- `WAYBEL16` (337/368): 4 definitions/modes, 2 cluster registrations, 36 theorems (`MizarCCL/WAYBEL16.lean`, 997 lines).
- `WAYBEL17` (338/368): 4 definitions, 3 schemes, 19 lemmas, 29 theorems, cluster registrations (`MizarCCL/WAYBEL17.lean`, 1,793 lines).
- `YELLOW10` (339/368): 1 predicate symmetry, 13 cluster registrations, 70 theorems (`MizarCCL/YELLOW10.lean`, 2,254 lines).
- `WAYBEL18` (340/368): 9 definitions, 1 lemma, cluster registrations, 19 theorems (`MizarCCL/WAYBEL18.lean`, 2,284 lines).
- `FRECHET` (341/368): 8 definitions, 3 lemmas, cluster registrations, 36 theorems (`MizarCCL/FRECHET.lean`, 1,806 lines).
- `WAYBEL19` (342/368): 5 definitions/modes, 1 scheme, 4 lemmas, 9 cluster registrations, 43 theorems (`MizarCCL/WAYBEL19.lean`, 2,205 lines).
- `WAYBEL20` (343/368): 5 definitions, 1 cluster registration, 44 theorems (`MizarCCL/WAYBEL20.lean`, 2,241 lines).
- `WAYBEL21` (344/368): 4 definitions/modes, 9 cluster registrations, 54 theorems (`MizarCCL/WAYBEL21.lean`, 2,559 lines).
- **WAYBEL22** (article 345/368, 1,427 lines): Representation Theorem for Free Continuous Lattices (`MizarCCL/WAYBEL22.lean`, 2 lemmas, 3 definitions, 4 cluster registrations, 18 theorems).
- **WAYBEL23** (article 346/368, 2,497 lines): Bases of Continuous Lattices (`MizarCCL/WAYBEL23.lean`, 12 definitions, 5 lemmas, cluster registrations, 75 theorems).
- **YELLOW15** (article 347/368, 1004 lines): Components and Basis of Topological Spaces (`MizarCCL/YELLOW15.lean`, 1 scheme, 3 definitions, 3 cluster registrations, 28 theorems).
- **YELLOW18** (article 348/368, 3,620 lines): Concrete Categories (`MizarCCL/YELLOW18.lean`, 1 lemma, 23 schemes, 9 definitions, 11 cluster registrations, 46 theorems).
- **YELLOW20** (article 349/368, 2,284 lines): Miscellaneous Facts about Functors (`MizarCCL/YELLOW20.lean`, 8 definitions/redefinitions, 3 schemes, 3 cluster registrations, 57 theorems).

- **350. `FRECHET2`**: Sequential closure `Cl_Seq`, unique topological limits `lim`, cluster points `is_a_cluster_point_of`, metric-vs-topological convergence equivalence, permutation invariance schemes `PermSeq`/`PermSeq2`, and Kuratowski characterization of Fréchet spaces among sequential spaces (`MizarCCL/FRECHET2.lean`, 1790 lines; 5 lemmas, 3 definitions, 2 schemes, 45 theorems).

- **351. `WAYBEL24`**: Scott-continuous function projections `Proj1`/`Proj2`, Lemma 2.9 on separate vs. joint directed-sup preservation, the poset of continuous maps `ContMaps(S, T)`, pointwise sup/inf interchange, Lemma 2.4 (`ContMaps(S, T)` is sups-inheriting and a complete lattice), and `SCMaps(S, T) = ContMaps(S, T)` (`MizarCCL/WAYBEL24.lean`, 1,654 lines; 3 definitions, 2 schemes, 1 lemma, 15 cluster registrations, 38 theorems).

- **352. `YELLOW14`**: Function-yielding nets, isomorphism preservation of infima/suprema/bounds/sup-inf existence, closure of singletons in Tychonoff products (`x ∈ Cl {y} ↔ ∀ i, x.i ∈ Cl {y.i}` and `pi(Cl {x}, i) = Cl {x.i}`), retract/corestriction homeomorphisms, and `T_0`/`T_1` preservation under arbitrary products (`MizarCCL/YELLOW14.lean`, 1,045 lines; 4 definitions/redefinitions, 14 cluster registrations, 38 theorems).
- `WAYBEL25` (353/368, 2,328 lines): Injective Spaces, Part II — Scott augmentation of complete continuous lattice is injective (`th12`), specialization order `Omega T` (`def2`, `th13`–`th23`), fiber nets `commute(N, i, S)` (`def3`, `th24`–`th26`), monotone convergence (d-)spaces (`def4`, `th27`–`th43`), injective `T_0` spaces have Scott topology (`th37`), are compact/locally-compact/sober (`th38`), and `ContMaps(X, Omega Y)` is directed-sups-inheriting (`th43`).

- **354. YELLOW16** — *Retracts and Inheritance* (2,109 lines; 7 definitions, 4 schemes, 2 lemmas, 16 cluster registrations, 56 theorems `th2`–`th57`).

- **355. WAYBEL26** — *Continuous Lattices between T0 Spaces* (2,228 lines; 5 definitions/redefinitions, 2 synonyms, 1 lemma, 9 cluster registrations, 45 theorems (th1–th45)).

- **356. WAYBEL27** — *Function Spaces in the Category of Directed Suprema Preserving Maps* (2,517 lines; 5 definitions, 2 redefinitions, 1 lemma, 12 cluster registrations, and 47 theorems).

- **357. WAYBEL28** — *Lim-inf Convergence* (714 lines; 4 definitions, 1 redefinition, 4 cluster registrations, and 30 theorems).

- **358. WAYBEL29** — *The Characterization of Continuity of Topologies* (2,477 lines; 5 definitions, 11 lemmas, 14 cluster registrations, and 33 theorems).

- **359. WAYBEL30** — *Meet Continuous Lattices Revisited* (1,836 lines; 4 definitions, 1 scheme, 3 lemmas, 24 cluster registrations, and 40 theorems).

- **360. WAYBEL31** — *Weights of Continuous Lattices* (1,331 lines; 2 definitions, 2 schemes, 3 lemmas, 4 cluster registrations, and 29 theorems).

- **361. LATTICE7** — *Representation Theorem For Finite Distributive Lattices* (879 lines; 8 definitions, redefinitions, or modes, 1 scheme, 3 lemmas, 4 cluster registrations, and 16 theorems).

- **362. YELLOW17** — *The Tichonov Theorem* (534 lines; 1 scheme, 1 lemma, and 23 theorems).

- **363. WAYBEL32** — *On the Order-consistent Topology of Complete and Uncomplete Lattices* (1,195 lines; 4 definitions, 16 cluster registrations, and 29 theorems).

- **364. YELLOW19** — *On the characterizations of compactness* (1,250 lines; 5 definitions, 2 lemmas, 9 cluster registrations, and 36 theorems).

- **365. WAYBEL33** — *Compactness of Lim-inf Topology* (984 lines; 3 definitions, 4 lemmas, 7 cluster registrations, and 27 theorems).

- **366. YELLOW21** — *Categorial Background for Duality Theory* (1,548 lines; 11 definitions, 2 redefinitions, 2 synonyms, 10 schemes, 1 lemma, 24 cluster registrations, and 19 theorems).

- **367. WAYBEL34** — *Duality Based on Galois Connection. Part I* (2,690 lines; 18 definitions, 1 redefinition, 4 lemmas, 28 cluster registrations, and 67 theorems).

- **368. WAYBEL35** — *Morphisms Into Chains, Part I* (1,006 lines; 10 definitions, 2 redefinitions, 1 synonym, 2 lemmas, 14 cluster registrations, and 26 theorems).
