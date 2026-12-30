module

public import MizarCCL.SETFAM_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.CLASSES1

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/pboole.miz`.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Manysorted Sets

1–1 Lean rendering of Mizar article `PBOOLE`
(`vendor/mml/pboole.miz`, Mizar 7.13.01 / MML 4.181.1147).

Covers:
- `isManySortedSet`, `msMem`, `msSub`, `msEmpty` (`[[0]]I`), pointwise
  Boolean operations (`msUnion`, `msInter`, `msDiff`, `msSymDiff`),
  `msOverlaps`, `msMisses`, `msSubMem` (`[=`);
- Schemes `sch_KuratowskiFunction`, `sch_PSeparation`, `sch_MSSEx`,
  `sch_MSSLambda`, `sch_LambdaDMS`, `sch_MSSExD`;
- `isManySortedFunction`, `isComponent`, `isElementOf`,
  `isManySortedFunctionOf`, `msProd`, `msFuncs`, `isManySortedSubset`,
  `msComp` (`**`), `msImage` (`F.:.:A`);
- All 146 theorem slots (`th1`–`th146`), `lm1`, definitions `def1`–`def20`,
  registrations, and redefinitions. No canceled slots.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace PBOOLE

private theorem def10_mp {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}}
    (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hne =>
    h (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => hne ⟨x, hx⟩)

/-! ## Preliminary function theorems (`Th1`–`Th2`) -/

/-- `PBOOLE:1` (`Th1`): range of a non-empty function has no empty elements. -/
theorem th1 {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f)
    (hne : RELAT_1.isEmptyYielding f) :
    SETFAM_1.withNonemptyElements (RELAT_1.rng f) :=
  hne

/-- `PBOOLE:2` (`Th2`): `f` is empty-yielding iff `f = ∅` or `rng f = {∅}`. -/
theorem th2 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.isEmptyYieldingSet f ↔
      f = (∅ : TarskiSet.{u}) ∨ RELAT_1.rng f = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  rw [RELAT_1.def15]
  constructor
  · intro hsub
    rcases Classical.em (f = (∅ : TarskiSet.{u})) with rfl | hne
    · exact Or.inl rfl
    · right
      apply def10_mp hsub
      intro y hy
      rw [(TARSKI.def1 _ y).mp hy]
      have hdne : RELAT_1.dom f ≠ (∅ : TarskiSet.{u}) := fun h =>
        hne (RELAT_1.th41 hf.1 (Or.inl h))
      obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hdne
      have hfx : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
        (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩
      have heq : FUNCT_1.apply f x = (∅ : TarskiSet.{u}) :=
        (TARSKI.def1 _ _).mp (hsub _ hfx)
      exact heq ▸ hfx
  · rintro (rfl | heq)
    · rw [RELAT_1.th38.2]; exact XBOOLE_1.th2
    · exact heq ▸ TARSKI.subset_refl _

/-! ## Mode `ManySortedSet of I` and core schemes -/

/-- Mode `ManySortedSet of I`: total `I`-defined function. -/
def isManySortedSet (I X : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction X ∧ RELAT_1.dom X = I

/-- Registration: there exists a `ManySortedSet of I`. -/
theorem exists_manySortedSet (I : TarskiSet.{u}) :
    ∃ X : TarskiSet.{u}, isManySortedSet I X :=
  ⟨FUNCOP_1.mapsTo I (∅ : TarskiSet.{u}),
    FUNCOP_1.mapsTo_isFunction I _, FUNCOP_1.mapsTo_dom I _⟩

/-- `PBOOLE:sch 1` (`KuratowskiFunction`). -/
theorem sch_KuratowskiFunction (A : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u})
    (h : ∀ e, e ∈ A → F e ≠ (∅ : TarskiSet.{u})) :
    ∃ f, isManySortedSet A f ∧ ∀ e, e ∈ A → FUNCT_1.apply f e ∈ F e := by
  obtain ⟨f, hf, hdom, happ⟩ := CLASSES1.sch_NonUniqFuncEx A (fun e u => u ∈ F e)
    (fun e he => exists_mem_of_ne_empty (h e he))
  exact ⟨f, ⟨hf, hdom⟩, happ⟩

/-! ## Membership, inclusion, and separation (`Def1`–`Def2`, `Th3`, `PSeparation`) -/

/-- `PBOOLE:def 1` (`Def1`): pointwise membership `X in Y`. -/
def msMem (I X Y : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → FUNCT_1.apply X i ∈ FUNCT_1.apply Y i

/-- `PBOOLE:def 1` (`Def1`). -/
theorem def1 (I X Y : TarskiSet.{u}) :
    msMem I X Y ↔ ∀ i, i ∈ I → FUNCT_1.apply X i ∈ FUNCT_1.apply Y i := Iff.rfl

/-- `PBOOLE:def 2` (`Def2`): pointwise inclusion `X c= Y`. -/
def msSub (I X Y : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → FUNCT_1.apply X i ⊆ FUNCT_1.apply Y i

/-- `PBOOLE:def 2` (`Def2`). -/
theorem def2 (I X Y : TarskiSet.{u}) :
    msSub I X Y ↔ ∀ i, i ∈ I → FUNCT_1.apply X i ⊆ FUNCT_1.apply Y i := Iff.rfl

/-- Reflexivity of `msSub`. -/
theorem msSub_refl (I X : TarskiSet.{u}) : msSub I X X :=
  fun _ _ => TARSKI.subset_refl _

/-- Asymmetry of `msMem` over a nonempty index set `I`. -/
theorem msMem_asymm {I X Y : TarskiSet.{u}}
    (hI : I ≠ (∅ : TarskiSet.{u})) (hXY : msMem I X Y) : ¬ msMem I Y X := by
  intro hYX
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  exact ORDINAL1.not_two_cycle ⟨hXY i hi, hYX i hi⟩

/-- `PBOOLE:sch 2` (`PSeparation`). -/
theorem sch_PSeparation (I A : TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ X, isManySortedSet I X ∧
      ∀ i, i ∈ I → ∀ e, e ∈ FUNCT_1.apply X i ↔ e ∈ FUNCT_1.apply A i ∧ P i e := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    Classical.choose (XBOOLE_0.sch_separation (FUNCT_1.apply A i) (P i))
  obtain ⟨X, hX, hdom, happ⟩ := FUNCT_1.sch_Lambda I F
  refine ⟨X, ⟨hX, hdom⟩, fun i hi e => ?_⟩
  rw [happ i hi]
  exact Classical.choose_spec (XBOOLE_0.sch_separation (FUNCT_1.apply A i) (P i)) e

/-- `PBOOLE:3` (`Th3`): extensionality for `ManySortedSet of I`. -/
theorem th3 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (h : ∀ i, i ∈ I → FUNCT_1.apply X i = FUNCT_1.apply Y i) :
    X = Y :=
  FUNCT_1.th2 hX.1 hY.1 (hX.2.trans hY.2.symm) (fun i hi => h i (hX.2 ▸ hi))

/-! ## Pointwise empty set and Boolean operations (`Def3`–`Def9`, `Th4`–`Th12`) -/

/-- `PBOOLE:def 3`: `[[0]]I = I --> ∅`. -/
noncomputable def msEmpty (I : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo I (∅ : TarskiSet.{u})

theorem msEmpty_isManySortedSet (I : TarskiSet.{u}) :
    isManySortedSet I (msEmpty I) :=
  ⟨FUNCOP_1.mapsTo_isFunction I _, FUNCOP_1.mapsTo_dom I _⟩

/-- Helper: construct a `ManySortedSet of I` from a Lean function `F`. -/
noncomputable def msLambda (I : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda I F)

theorem msLambda_isManySortedSet (I : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    isManySortedSet I (msLambda I F) :=
  let h := Classical.choose_spec (FUNCT_1.sch_Lambda I F)
  ⟨h.1, h.2.1⟩

theorem msLambda_apply {I : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    {i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msLambda I F) i = F i :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda I F)).2.2 i hi

/-- `PBOOLE:def 4` (`Def4`): pointwise union `X \/ Y`. -/
noncomputable def msUnion (I X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda I (fun i => FUNCT_1.apply X i ∪ FUNCT_1.apply Y i)

theorem msUnion_isManySortedSet (I X Y : TarskiSet.{u}) :
    isManySortedSet I (msUnion I X Y) := msLambda_isManySortedSet _ _

theorem def4 {I X Y i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msUnion I X Y) i = FUNCT_1.apply X i ∪ FUNCT_1.apply Y i :=
  msLambda_apply _ hi

theorem msUnion_comm (I X Y : TarskiSet.{u}) :
    msUnion I X Y = msUnion I Y X :=
  th3 (msUnion_isManySortedSet I X Y) (msUnion_isManySortedSet I Y X) fun i hi => by
    rw [def4 hi, def4 hi, XBOOLE_0.union_comm]

theorem msUnion_idem (I X : TarskiSet.{u}) (hX : isManySortedSet I X) :
    msUnion I X X = X :=
  th3 (msUnion_isManySortedSet I X X) hX fun i hi => by
    rw [def4 hi, XBOOLE_0.union_idem]

/-- `PBOOLE:def 5` (`Def5`): pointwise intersection `X /\ Y`. -/
noncomputable def msInter (I X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda I (fun i => FUNCT_1.apply X i ∩ FUNCT_1.apply Y i)

theorem msInter_isManySortedSet (I X Y : TarskiSet.{u}) :
    isManySortedSet I (msInter I X Y) := msLambda_isManySortedSet _ _

theorem def5 {I X Y i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msInter I X Y) i = FUNCT_1.apply X i ∩ FUNCT_1.apply Y i :=
  msLambda_apply _ hi

theorem msInter_comm (I X Y : TarskiSet.{u}) :
    msInter I X Y = msInter I Y X :=
  th3 (msInter_isManySortedSet I X Y) (msInter_isManySortedSet I Y X) fun i hi => by
    rw [def5 hi, def5 hi, XBOOLE_0.inter_comm]

theorem msInter_idem (I X : TarskiSet.{u}) (hX : isManySortedSet I X) :
    msInter I X X = X :=
  th3 (msInter_isManySortedSet I X X) hX fun i hi => by
    rw [def5 hi, XBOOLE_0.inter_idem]

/-- `PBOOLE:def 6` (`Def6`): pointwise difference `X \ Y`. -/
noncomputable def msDiff (I X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda I (fun i => FUNCT_1.apply X i \ FUNCT_1.apply Y i)

theorem msDiff_isManySortedSet (I X Y : TarskiSet.{u}) :
    isManySortedSet I (msDiff I X Y) := msLambda_isManySortedSet _ _

theorem def6 {I X Y i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msDiff I X Y) i = FUNCT_1.apply X i \ FUNCT_1.apply Y i :=
  msLambda_apply _ hi

/-- `PBOOLE:def 7` (`Def7`): `X overlaps Y`. -/
def msOverlaps (I X Y : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → XBOOLE_0.meets (FUNCT_1.apply X i) (FUNCT_1.apply Y i)

theorem def7 (I X Y : TarskiSet.{u}) :
    msOverlaps I X Y ↔
      ∀ i, i ∈ I → XBOOLE_0.meets (FUNCT_1.apply X i) (FUNCT_1.apply Y i) := Iff.rfl

theorem msOverlaps_symm {I X Y : TarskiSet.{u}} (h : msOverlaps I X Y) :
    msOverlaps I Y X := fun i hi => fun h0 => h i hi ((XBOOLE_0.inter_comm _ _).trans h0)

/-- `PBOOLE:def 8` (`Def8`): `X misses Y`. -/
def msMisses (I X Y : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → XBOOLE_0.misses (FUNCT_1.apply X i) (FUNCT_1.apply Y i)

theorem def8 (I X Y : TarskiSet.{u}) :
    msMisses I X Y ↔
      ∀ i, i ∈ I → XBOOLE_0.misses (FUNCT_1.apply X i) (FUNCT_1.apply Y i) := Iff.rfl

theorem msMisses_symm {I X Y : TarskiSet.{u}} (h : msMisses I X Y) :
    msMisses I Y X := fun i hi => XBOOLE_0.misses_symm (h i hi)

/-- Antonym `X meets Y` for many-sorted sets. -/
def msMeets (I X Y : TarskiSet.{u}) : Prop := ¬ msMisses I X Y

/-- `PBOOLE:def 9`: pointwise symmetric difference `X \+\ Y`. -/
noncomputable def msSymDiff (I X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  msUnion I (msDiff I X Y) (msDiff I Y X)

theorem msSymDiff_isManySortedSet (I X Y : TarskiSet.{u}) :
    isManySortedSet I (msSymDiff I X Y) := msUnion_isManySortedSet _ _ _

theorem msSymDiff_comm (I X Y : TarskiSet.{u}) :
    msSymDiff I X Y = msSymDiff I Y X :=
  msUnion_comm I (msDiff I X Y) (msDiff I Y X)

/-- `PBOOLE:4` (`Th4`): `(X \+\ Y).i = X.i \+\ Y.i`. -/
theorem th4 {I X Y i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msSymDiff I X Y) i =
      (FUNCT_1.apply X i) ∆ (FUNCT_1.apply Y i) := by
  unfold msSymDiff
  rw [def4 hi, def6 hi, def6 hi]
  rfl

/-- `PBOOLE:5` (`Th5`): `[[0]]I.i = ∅`. -/
theorem th5 {I i : TarskiSet.{u}} :
    FUNCT_1.apply (msEmpty I) i = (∅ : TarskiSet.{u}) := by
  unfold msEmpty
  rcases Classical.em (i ∈ I) with hi | hni
  · exact FUNCOP_1.th7 hi
  · exact FUNCT_1.apply_of_not_mem (by rw [FUNCOP_1.mapsTo_dom]; exact hni)

/-- `PBOOLE:6` (`Th6`): `(∀ i ∈ I, X.i = ∅) → X = [[0]]I`. -/
theorem th6 {I X : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : ∀ i, i ∈ I → FUNCT_1.apply X i = (∅ : TarskiSet.{u})) :
    X = msEmpty I :=
  th3 hX (msEmpty_isManySortedSet I) fun i hi => (h i hi).trans th5.symm

/-- `PBOOLE:7` (`Th7`): `x in X ∨ x in Y → x in X \/ Y`. -/
theorem th7 {I x X Y : TarskiSet.{u}}
    (h : msMem I x X ∨ msMem I x Y) : msMem I x (msUnion I X Y) := by
  intro i hi; rw [def4 hi, XBOOLE_0.def3]
  rcases h with h1 | h2
  · exact Or.inl (h1 i hi)
  · exact Or.inr (h2 i hi)

/-- `PBOOLE:8` (`Th8`): `x in X /\ Y ↔ x in X ∧ x in Y`. -/
theorem th8 {I x X Y : TarskiSet.{u}} :
    msMem I x (msInter I X Y) ↔ msMem I x X ∧ msMem I x Y := by
  constructor
  · intro h; exact ⟨fun i hi => ((XBOOLE_0.def4 _ _ _).mp (def5 hi ▸ h i hi)).1,
                    fun i hi => ((XBOOLE_0.def4 _ _ _).mp (def5 hi ▸ h i hi)).2⟩
  · rintro ⟨h1, h2⟩ i hi; rw [def5 hi, XBOOLE_0.def4]; exact ⟨h1 i hi, h2 i hi⟩

/-- `PBOOLE:9` (`Th9`): `x in X ∧ X c= Y → x in Y`. -/
theorem th9 {I x X Y : TarskiSet.{u}}
    (h1 : msMem I x X) (h2 : msSub I X Y) : msMem I x Y :=
  fun i hi => h2 i hi _ (h1 i hi)

/-- `PBOOLE:10` (`Th10`): `x in X ∧ x in Y → X overlaps Y`. -/
theorem th10 {I x X Y : TarskiSet.{u}}
    (h1 : msMem I x X) (h2 : msMem I x Y) : msOverlaps I X Y :=
  fun i hi => (XBOOLE_0.th3 _ _).mpr ⟨FUNCT_1.apply x i, h1 i hi, h2 i hi⟩

/-- `PBOOLE:11` (`Th11`): `X overlaps Y → ∃ x, isManySortedSet I x ∧ x in X ∧ x in Y`. -/
theorem th11 {I X Y : TarskiSet.{u}} (h : msOverlaps I X Y) :
    ∃ x, isManySortedSet I x ∧ msMem I x X ∧ msMem I x Y := by
  obtain ⟨x, hx, happ⟩ := sch_KuratowskiFunction I
    (fun i => FUNCT_1.apply X i ∩ FUNCT_1.apply Y i)
    (fun i hi => h i hi)
  refine ⟨x, hx, fun i hi => ((XBOOLE_0.def4 _ _ _).mp (happ i hi)).1,
    fun i hi => ((XBOOLE_0.def4 _ _ _).mp (happ i hi)).2⟩

/-- `PBOOLE:12` (`Th12`): `x in X \ Y → x in X`. -/
theorem th12 {I x X Y : TarskiSet.{u}}
    (h : msMem I x (msDiff I X Y)) : msMem I x X :=
  fun i hi => ((XBOOLE_0.def5 _ _ _).mp (def6 hi ▸ h i hi)).1

/-- `PBOOLE:Lm1` & `PBOOLE:146` (`Th146`): antisymmetry of `msSub`. -/
theorem lm1 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (h1 : msSub I X Y) (h2 : msSub I Y X) : X = Y :=
  th3 hX hY fun i hi => def10_mp (h1 i hi) (h2 i hi)

/-! ## Pointwise Boolean algebra laws (`Th13`–`Th97`) -/

/-- `PBOOLE:13` (`Th13`): transitivity of `msSub`. -/
theorem th13 {I X Y Z : TarskiSet.{u}}
    (h1 : msSub I X Y) (h2 : msSub I Y Z) : msSub I X Z :=
  fun i hi => XBOOLE_1.th1 (h1 i hi) (h2 i hi)

/-- `PBOOLE:14` (`Th14`): `X c= X \/ Y`. -/
theorem th14 {I X Y : TarskiSet.{u}} : msSub I X (msUnion I X Y) :=
  fun _ hi => def4 hi ▸ XBOOLE_1.th7

/-- `PBOOLE:15` (`Th15`): `X /\ Y c= X`. -/
theorem th15 {I X Y : TarskiSet.{u}} : msSub I (msInter I X Y) X :=
  fun _ hi => def5 hi ▸ XBOOLE_1.th17

/-- `PBOOLE:16` (`Th16`): `X c= Z ∧ Y c= Z → X \/ Y c= Z`. -/
theorem th16 {I X Y Z : TarskiSet.{u}}
    (h1 : msSub I X Z) (h2 : msSub I Y Z) : msSub I (msUnion I X Y) Z :=
  fun i hi => def4 hi ▸ XBOOLE_1.th8 (h1 i hi) (h2 i hi)

/-- `PBOOLE:17` (`Th17`): `Z c= X ∧ Z c= Y → Z c= X /\ Y`. -/
theorem th17 {I X Y Z : TarskiSet.{u}}
    (h1 : msSub I Z X) (h2 : msSub I Z Y) : msSub I Z (msInter I X Y) :=
  fun i hi => def5 hi ▸ XBOOLE_1.th19 (h1 i hi) (h2 i hi)

/-- `PBOOLE:18` (`Th18`): `X c= Y → X \/ Z c= Y \/ Z`. -/
theorem th18 {I X Y Z : TarskiSet.{u}} (h : msSub I X Y) :
    msSub I (msUnion I X Z) (msUnion I Y Z) :=
  fun i hi => by rw [def4 hi, def4 hi]; exact XBOOLE_1.th9 (h i hi)

/-- `PBOOLE:19` (`Th19`): `X c= Y → X /\ Z c= Y /\ Z`. -/
theorem th19 {I X Y Z : TarskiSet.{u}} (h : msSub I X Y) :
    msSub I (msInter I X Z) (msInter I Y Z) :=
  fun i hi => by rw [def5 hi, def5 hi]; exact XBOOLE_1.th26 (h i hi)

/-- `PBOOLE:20` (`Th20`): `X c= Y ∧ Z c= V → X \/ Z c= Y \/ V`. -/
theorem th20 {I X Y Z V : TarskiSet.{u}}
    (h1 : msSub I X Y) (h2 : msSub I Z V) :
    msSub I (msUnion I X Z) (msUnion I Y V) :=
  fun i hi => by rw [def4 hi, def4 hi]; exact XBOOLE_1.th13 (h1 i hi) (h2 i hi)

/-- `PBOOLE:21` (`Th21`): `X c= Y ∧ Z c= V → X /\ Z c= Y /\ V`. -/
theorem th21 {I X Y Z V : TarskiSet.{u}}
    (h1 : msSub I X Y) (h2 : msSub I Z V) :
    msSub I (msInter I X Z) (msInter I Y V) :=
  fun i hi => by rw [def5 hi, def5 hi]; exact XBOOLE_1.th27 (h1 i hi) (h2 i hi)

/-- `PBOOLE:22` (`Th22`): `X c= Y → X \/ Y = Y`. -/
theorem th22 {I X Y : TarskiSet.{u}} (hY : isManySortedSet I Y)
    (h : msSub I X Y) : msUnion I X Y = Y :=
  th3 (msUnion_isManySortedSet I X Y) hY fun i hi => by
    rw [def4 hi]; exact XBOOLE_1.th12 (h i hi)

/-- `PBOOLE:23` (`Th23`): `X c= Y → X /\ Y = X`. -/
theorem th23 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msSub I X Y) : msInter I X Y = X :=
  th3 (msInter_isManySortedSet I X Y) hX fun i hi => by
    rw [def5 hi]; exact XBOOLE_1.th28 (h i hi)

/-- `PBOOLE:24` (`Th24`): `X /\ Y c= X \/ Z`. -/
theorem th24 {I X Y Z : TarskiSet.{u}} :
    msSub I (msInter I X Y) (msUnion I X Z) :=
  th13 th15 th14

/-- `PBOOLE:25` (`Th25`): `X c= Z → X \/ (Y /\ Z) = (X \/ Y) /\ Z`. -/
theorem th25 {I X Y Z : TarskiSet.{u}} (h : msSub I X Z) :
    msUnion I X (msInter I Y Z) = msInter I (msUnion I X Y) Z :=
  th3 (msUnion_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def5 hi, def5 hi, def4 hi]; exact XBOOLE_1.th30 (h i hi)

/-- `PBOOLE:26` (`Th26`): supremum characterization of `msUnion`. -/
theorem th26 {I X Y Z : TarskiSet.{u}} (hX : isManySortedSet I X) :
    X = msUnion I Y Z ↔
      msSub I Y X ∧ msSub I Z X ∧
      ∀ V, isManySortedSet I V → msSub I Y V → msSub I Z V → msSub I X V := by
  constructor
  · rintro rfl
    exact ⟨th14, fun i hi => def4 hi ▸ fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx),
      fun _ _ hY hZ => th16 hY hZ⟩
  · rintro ⟨hY, hZ, hmin⟩
    exact lm1 hX (msUnion_isManySortedSet I Y Z)
      (hmin _ (msUnion_isManySortedSet I Y Z) th14
        (fun i hi => def4 hi ▸ fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)))
      (th16 hY hZ)

/-- `PBOOLE:27` (`Th27`): infimum characterization of `msInter`. -/
theorem th27 {I X Y Z : TarskiSet.{u}} (hX : isManySortedSet I X) :
    X = msInter I Y Z ↔
      msSub I X Y ∧ msSub I X Z ∧
      ∀ V, isManySortedSet I V → msSub I V Y → msSub I V Z → msSub I V X := by
  constructor
  · rintro rfl
    exact ⟨th15, fun i hi => def5 hi ▸ fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2,
      fun _ _ hY hZ => th17 hY hZ⟩
  · rintro ⟨hY, hZ, hmax⟩
    exact lm1 hX (msInter_isManySortedSet I Y Z)
      (th17 hY hZ)
      (hmax _ (msInter_isManySortedSet I Y Z) th15
        (fun i hi => def5 hi ▸ fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2))

/-- `PBOOLE:28` (`Th28`): associativity of `msUnion`. -/
theorem th28 (I X Y Z : TarskiSet.{u}) :
    msUnion I (msUnion I X Y) Z = msUnion I X (msUnion I Y Z) :=
  th3 (msUnion_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def4 hi, def4 hi, def4 hi]; exact XBOOLE_1.th4

/-- `PBOOLE:29` (`Th29`): associativity of `msInter`. -/
theorem th29 (I X Y Z : TarskiSet.{u}) :
    msInter I (msInter I X Y) Z = msInter I X (msInter I Y Z) :=
  th3 (msInter_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, def5 hi, def5 hi, def5 hi]; exact XBOOLE_1.th16

/-- `PBOOLE:30` (`Th30`): absorption `X /\ (X \/ Y) = X`. -/
theorem th30 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msInter I X (msUnion I X Y) = X :=
  th23 hX th14

/-- `PBOOLE:31` (`Th31`): absorption `X \/ (X /\ Y) = X`. -/
theorem th31 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msUnion I X (msInter I X Y) = X := by
  rw [msUnion_comm]; exact th22 hX th15

/-- `PBOOLE:32` (`Th32`): distributivity `X /\ (Y \/ Z) = (X /\ Y) \/ (X /\ Z)`. -/
theorem th32 (I X Y Z : TarskiSet.{u}) :
    msInter I X (msUnion I Y Z) = msUnion I (msInter I X Y) (msInter I X Z) :=
  th3 (msInter_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, def4 hi, def4 hi, def5 hi, def5 hi]; exact XBOOLE_1.th23

/-- `PBOOLE:33` (`Th33`): distributivity `X \/ (Y /\ Z) = (X \/ Y) /\ (X \/ Z)`. -/
theorem th33 (I X Y Z : TarskiSet.{u}) :
    msUnion I X (msInter I Y Z) = msInter I (msUnion I X Y) (msUnion I X Z) :=
  th3 (msUnion_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def5 hi, def5 hi, def4 hi, def4 hi]; exact XBOOLE_1.th24

/-- `PBOOLE:34` (`Th34`). -/
theorem th34 {I X Y Z : TarskiSet.{u}}
    (h : msUnion I (msInter I X Y) (msInter I X Z) = X) :
    msSub I X (msUnion I Y Z) := by
  rw [← h, ← th32]; exact fun i hi => def5 hi ▸ fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2

/-- `PBOOLE:35` (`Th35`). -/
theorem th35 {I X Y Z : TarskiSet.{u}}
    (h : msInter I (msUnion I X Y) (msUnion I X Z) = X) :
    msSub I (msInter I Y Z) X := by
  rw [← h, ← th33]; exact fun i hi => def4 hi ▸ fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)

/-- `PBOOLE:36` (`Th36`): median law. -/
theorem th36 (I X Y Z : TarskiSet.{u}) :
    msUnion I (msUnion I (msInter I X Y) (msInter I Y Z)) (msInter I Z X) =
      msInter I (msInter I (msUnion I X Y) (msUnion I Y Z)) (msUnion I Z X) :=
  th3 (msUnion_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def4 hi, def5 hi, def5 hi, def5 hi,
        def5 hi, def5 hi, def4 hi, def4 hi, def4 hi]
    exact XBOOLE_1.th25

/-- `PBOOLE:37` (`Th37`): `X \/ Y c= Z → X c= Z`. -/
theorem th37 {I X Y Z : TarskiSet.{u}} (h : msSub I (msUnion I X Y) Z) :
    msSub I X Z := th13 th14 h

/-- `PBOOLE:38` (`Th38`): `X c= Y /\ Z → X c= Y`. -/
theorem th38 {I X Y Z : TarskiSet.{u}} (h : msSub I X (msInter I Y Z)) :
    msSub I X Y := th13 h th15

/-- `PBOOLE:39` (`Th39`): `(X \/ Y) \/ Z = (X \/ Z) \/ (Y \/ Z)`. -/
theorem th39 (I X Y Z : TarskiSet.{u}) :
    msUnion I (msUnion I X Y) Z = msUnion I (msUnion I X Z) (msUnion I Y Z) :=
  th3 (msUnion_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def4 hi, def4 hi, def4 hi, def4 hi]
    apply TARSKI.th1; intro x; simp only [XBOOLE_0.def3]
    exact ⟨fun h => h.elim (fun h1 => h1.elim (fun hx => Or.inl (Or.inl hx)) (fun hy => Or.inr (Or.inl hy))) (fun hz => Or.inl (Or.inr hz)),
           fun h => h.elim (fun h1 => h1.elim (fun hx => Or.inl (Or.inl hx)) Or.inr) (fun h2 => h2.elim (fun hy => Or.inl (Or.inr hy)) Or.inr)⟩

/-- `PBOOLE:40` (`Th40`): `(X /\ Y) /\ Z = (X /\ Z) /\ (Y /\ Z)`. -/
theorem th40 (I X Y Z : TarskiSet.{u}) :
    msInter I (msInter I X Y) Z = msInter I (msInter I X Z) (msInter I Y Z) :=
  th3 (msInter_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, def5 hi, def5 hi, def5 hi, def5 hi]
    apply TARSKI.th1; intro x; simp only [XBOOLE_0.def4]
    exact ⟨fun ⟨⟨hx, hy⟩, hz⟩ => ⟨⟨hx, hz⟩, ⟨hy, hz⟩⟩, fun ⟨⟨hx, hz⟩, ⟨hy, _⟩⟩ => ⟨⟨hx, hy⟩, hz⟩⟩

/-- `PBOOLE:41` (`Th41`): `X \/ (X \/ Y) = X \/ Y`. -/
theorem th41 (I X Y : TarskiSet.{u}) :
    msUnion I X (msUnion I X Y) = msUnion I X Y :=
  th3 (msUnion_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def4 hi]; exact XBOOLE_1.th6

/-- `PBOOLE:42` (`Th42`): `X /\ (X /\ Y) = X /\ Y`. -/
theorem th42 (I X Y : TarskiSet.{u}) :
    msInter I X (msInter I X Y) = msInter I X Y :=
  th3 (msInter_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, def5 hi]
    apply TARSKI.th1; intro x; simp only [XBOOLE_0.def4]
    exact ⟨fun ⟨hx, _, hy⟩ => ⟨hx, hy⟩, fun ⟨hx, hy⟩ => ⟨hx, hx, hy⟩⟩

/-- `PBOOLE:43` (`Th43`): `[[0]]I c= X`. -/
theorem th43 (I X : TarskiSet.{u}) : msSub I (msEmpty I) X :=
  fun _ _ => th5.symm ▸ XBOOLE_1.th2

/-- `PBOOLE:44` (`Th44`): `X c= [[0]]I → X = [[0]]I`. -/
theorem th44 {I X : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msSub I X (msEmpty I)) : X = msEmpty I :=
  lm1 hX (msEmpty_isManySortedSet I) h (th43 I X)

/-- `PBOOLE:45` (`Th45`). -/
theorem th45 {I X Y Z : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h1 : msSub I X Y) (h2 : msSub I X Z) (h3 : msInter I Y Z = msEmpty I) :
    X = msEmpty I :=
  th44 hX (h3 ▸ th17 h1 h2)

/-- `PBOOLE:46` (`Th46`). -/
theorem th46 {I X Y Z : TarskiSet.{u}}
    (h1 : msSub I X Y) (h2 : msInter I Y Z = msEmpty I) :
    msInter I X Z = msEmpty I :=
  th44 (msInter_isManySortedSet I X Z) (h2 ▸ th19 h1)

/-- `PBOOLE:47` (`Th47`): `X \/ [[0]]I = X ∧ [[0]]I \/ X = X`. -/
theorem th47 {I X : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msUnion I X (msEmpty I) = X ∧ msUnion I (msEmpty I) X = X :=
  ⟨by rw [msUnion_comm]; exact th22 hX (th43 I X), th22 hX (th43 I X)⟩

/-- `PBOOLE:48` (`Th48`): `X \/ Y = [[0]]I → X = [[0]]I`. -/
theorem th48 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msUnion I X Y = msEmpty I) : X = msEmpty I :=
  th44 hX (h ▸ th14)

/-- `PBOOLE:49` (`Th49`): `X /\ [[0]]I = [[0]]I`. -/
theorem th49 (I X : TarskiSet.{u}) : msInter I X (msEmpty I) = msEmpty I := by
  rw [msInter_comm]; exact th23 (msEmpty_isManySortedSet I) (th43 I X)

/-- `PBOOLE:50` (`Th50`). -/
theorem th50 {I X Y Z : TarskiSet.{u}}
    (h1 : msSub I X (msUnion I Y Z)) (h2 : msInter I X Z = msEmpty I) :
    msSub I X Y := fun i hi => by
  have h1i := h1 i hi; rw [def4 hi] at h1i
  have h2i : FUNCT_1.apply X i ∩ FUNCT_1.apply Z i = (∅ : TarskiSet.{u}) := by
    rw [← def5 hi, h2, th5]
  exact XBOOLE_1.th73 h1i h2i

/-- `PBOOLE:51` (`Th51`). -/
theorem th51 {I X Y : TarskiSet.{u}} (hY : isManySortedSet I Y)
    (h1 : msSub I Y X) (h2 : msInter I X Y = msEmpty I) : Y = msEmpty I := by
  rw [msInter_comm] at h2; rw [← th23 hY h1]; exact h2

/-- `PBOOLE:52` (`Th52`): `X \ Y = [[0]]I ↔ X c= Y`. -/
theorem th52 {I X Y : TarskiSet.{u}} :
    msDiff I X Y = msEmpty I ↔ msSub I X Y := by
  constructor
  · intro h i hi
    have hi' : FUNCT_1.apply X i \ FUNCT_1.apply Y i = (∅ : TarskiSet.{u}) := by
      rw [← def6 hi, h, th5]
    exact XBOOLE_1.th37.mp hi'
  · intro h
    exact th3 (msDiff_isManySortedSet I X Y) (msEmpty_isManySortedSet I) fun i hi => by
      rw [def6 hi, th5]; exact XBOOLE_1.th37.mpr (h i hi)

/-- `PBOOLE:53` (`Th53`): `X c= Y → X \ Z c= Y \ Z`. -/
theorem th53 {I X Y Z : TarskiSet.{u}} (h : msSub I X Y) :
    msSub I (msDiff I X Z) (msDiff I Y Z) :=
  fun i hi => by rw [def6 hi, def6 hi]; exact XBOOLE_1.th33 (h i hi)

/-- `PBOOLE:54` (`Th54`): `X c= Y → Z \ Y c= Z \ X`. -/
theorem th54 {I X Y Z : TarskiSet.{u}} (h : msSub I X Y) :
    msSub I (msDiff I Z Y) (msDiff I Z X) :=
  fun i hi => by rw [def6 hi, def6 hi]; exact XBOOLE_1.th34 (h i hi)

/-- `PBOOLE:55` (`Th55`): `X c= Y ∧ Z c= V → X \ V c= Y \ Z`. -/
theorem th55 {I X Y Z V : TarskiSet.{u}}
    (h1 : msSub I X Y) (h2 : msSub I Z V) :
    msSub I (msDiff I X V) (msDiff I Y Z) :=
  th13 (th53 h1) (th54 h2)

/-- `PBOOLE:56` (`Th56`): `X \ Y c= X`. -/
theorem th56 {I X Y : TarskiSet.{u}} : msSub I (msDiff I X Y) X :=
  fun _ hi => def6 hi ▸ XBOOLE_1.th36

/-- `PBOOLE:57` (`Th57`): `X c= Y \ X → X = [[0]]I`. -/
theorem th57 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msSub I X (msDiff I Y X)) : X = msEmpty I :=
  th3 hX (msEmpty_isManySortedSet I) fun i hi => by
    rw [th5]; exact XBOOLE_1.th38 (def6 hi ▸ h i hi)

/-- `PBOOLE:58` (`Th58`): `X \ X = [[0]]I`. -/
theorem th58 (I X : TarskiSet.{u}) : msDiff I X X = msEmpty I :=
  th52.mpr (msSub_refl I X)

/-- `PBOOLE:59` (`Th59`): `X \ [[0]]I = X`. -/
theorem th59 {I X : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msDiff I X (msEmpty I) = X :=
  th3 (msDiff_isManySortedSet I X _) hX fun i hi => by
    rw [def6 hi, th5]
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def5]
    exact ⟨And.left, fun hx => ⟨hx, (XBOOLE_0.empty_iff x).mp⟩⟩

/-- `PBOOLE:60` (`Th60`): `[[0]]I \ X = [[0]]I`. -/
theorem th60 (I X : TarskiSet.{u}) : msDiff I (msEmpty I) X = msEmpty I :=
  th52.mpr (th43 I X)

/-- `PBOOLE:61` (`Th61`): `X \ (X \/ Y) = [[0]]I`. -/
theorem th61 (I X Y : TarskiSet.{u}) : msDiff I X (msUnion I X Y) = msEmpty I :=
  th52.mpr th14

/-- `PBOOLE:62` (`Th62`): `X /\ (Y \ Z) = (X /\ Y) \ Z`. -/
theorem th62 (I X Y Z : TarskiSet.{u}) :
    msInter I X (msDiff I Y Z) = msDiff I (msInter I X Y) Z :=
  th3 (msInter_isManySortedSet _ _ _) (msDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, def6 hi, def6 hi, def5 hi]; exact XBOOLE_1.th49

/-- `PBOOLE:63` (`Th63`): `(X \ Y) /\ Y = [[0]]I`. -/
theorem th63 (I X Y : TarskiSet.{u}) : msInter I (msDiff I X Y) Y = msEmpty I :=
  th3 (msInter_isManySortedSet _ _ _) (msEmpty_isManySortedSet I) fun i hi => by
    rw [def5 hi, def6 hi, th5]; exact XBOOLE_1.th79

/-- `PBOOLE:64` (`Th64`): `X \ (Y \ Z) = (X \ Y) \/ (X /\ Z)`. -/
theorem th64 (I X Y Z : TarskiSet.{u}) :
    msDiff I X (msDiff I Y Z) = msUnion I (msDiff I X Y) (msInter I X Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def6 hi, def4 hi, def6 hi, def5 hi]; exact XBOOLE_1.th52

/-- `PBOOLE:65` (`Th65`): `(X \ Y) \/ (X /\ Y) = X`. -/
theorem th65 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msUnion I (msDiff I X Y) (msInter I X Y) = X :=
  th3 (msUnion_isManySortedSet _ _ _) hX fun i hi => by
    rw [def4 hi, def6 hi, def5 hi, XBOOLE_0.union_comm]; exact XBOOLE_1.th51

/-- `PBOOLE:66` (`Th66`): `X c= Y → Y = X \/ (Y \ X)`. -/
theorem th66 {I X Y : TarskiSet.{u}} (hY : isManySortedSet I Y)
    (h : msSub I X Y) : Y = msUnion I X (msDiff I Y X) :=
  th3 hY (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def6 hi]; exact XBOOLE_1.th45 (h i hi)

/-- `PBOOLE:67` (`Th67`): `X \/ (Y \ X) = X \/ Y`. -/
theorem th67 (I X Y : TarskiSet.{u}) :
    msUnion I X (msDiff I Y X) = msUnion I X Y :=
  th3 (msUnion_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def6 hi, def4 hi]; exact XBOOLE_1.th39

/-- `PBOOLE:68` (`Th68`): `X \ (X \ Y) = X /\ Y`. -/
theorem th68 (I X Y : TarskiSet.{u}) :
    msDiff I X (msDiff I X Y) = msInter I X Y :=
  th3 (msDiff_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def6 hi, def5 hi]; exact XBOOLE_1.th48

/-- `PBOOLE:69` (`Th69`): `X \ (Y /\ Z) = (X \ Y) \/ (X \ Z)`. -/
theorem th69 (I X Y Z : TarskiSet.{u}) :
    msDiff I X (msInter I Y Z) = msUnion I (msDiff I X Y) (msDiff I X Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def5 hi, def4 hi, def6 hi, def6 hi]; exact XBOOLE_1.th54

/-- `PBOOLE:70` (`Th70`): `X \ (X /\ Y) = X \ Y`. -/
theorem th70 (I X Y : TarskiSet.{u}) :
    msDiff I X (msInter I X Y) = msDiff I X Y :=
  th3 (msDiff_isManySortedSet _ _ _) (msDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def5 hi, def6 hi]; exact XBOOLE_1.th47

/-- `PBOOLE:71` (`Th71`): `X /\ Y = [[0]]I ↔ X \ Y = X`. -/
theorem th71 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msInter I X Y = msEmpty I ↔ msDiff I X Y = X := by
  constructor
  · intro h
    exact th3 (msDiff_isManySortedSet I X Y) hX fun i hi => by
      have hi' : FUNCT_1.apply X i ∩ FUNCT_1.apply Y i = (∅ : TarskiSet.{u}) := by
        rw [← def5 hi, h, th5]
      rw [def6 hi]; exact XBOOLE_1.th83.mp hi'
  · intro h
    exact th3 (msInter_isManySortedSet I X Y) (msEmpty_isManySortedSet I) fun i hi => by
      have hi' : FUNCT_1.apply X i \ FUNCT_1.apply Y i = FUNCT_1.apply X i := by
        rw [← def6 hi, h]
      rw [def5 hi, th5]; exact XBOOLE_1.th83.mpr hi'

/-- `PBOOLE:72` (`Th72`): `(X \/ Y) \ Z = (X \ Z) \/ (Y \ Z)`. -/
theorem th72 (I X Y Z : TarskiSet.{u}) :
    msDiff I (msUnion I X Y) Z = msUnion I (msDiff I X Z) (msDiff I Y Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def4 hi, def4 hi, def6 hi, def6 hi]; exact XBOOLE_1.th42

/-- `PBOOLE:73` (`Th73`): `(X \ Y) \ Z = X \ (Y \/ Z)`. -/
theorem th73 (I X Y Z : TarskiSet.{u}) :
    msDiff I (msDiff I X Y) Z = msDiff I X (msUnion I Y Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def6 hi, def6 hi, def4 hi]; exact XBOOLE_1.th41

/-- `PBOOLE:74` (`Th74`): `(X /\ Y) \ Z = (X \ Z) /\ (Y \ Z)`. -/
theorem th74 (I X Y Z : TarskiSet.{u}) :
    msDiff I (msInter I X Y) Z = msInter I (msDiff I X Z) (msDiff I Y Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def5 hi, def5 hi, def6 hi, def6 hi]
    apply TARSKI.th1; intro x; simp only [XBOOLE_0.def4, XBOOLE_0.def5]
    exact ⟨fun ⟨⟨hx, hy⟩, hnz⟩ => ⟨⟨hx, hnz⟩, ⟨hy, hnz⟩⟩, fun ⟨⟨hx, hnz⟩, ⟨hy, _⟩⟩ => ⟨⟨hx, hy⟩, hnz⟩⟩

/-- `PBOOLE:75` (`Th75`): `(X \/ Y) \ Y = X \ Y`. -/
theorem th75 (I X Y : TarskiSet.{u}) :
    msDiff I (msUnion I X Y) Y = msDiff I X Y :=
  th3 (msDiff_isManySortedSet _ _ _) (msDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def4 hi, def6 hi]; exact XBOOLE_1.th40

/-- `PBOOLE:76` (`Th76`): `X c= Y \/ Z → X \ Y c= Z ∧ X \ Z c= Y`. -/
theorem th76 {I X Y Z : TarskiSet.{u}} (h : msSub I X (msUnion I Y Z)) :
    msSub I (msDiff I X Y) Z ∧ msSub I (msDiff I X Z) Y :=
  ⟨fun i hi => by rw [def6 hi]; exact XBOOLE_1.th43 (def4 hi ▸ h i hi),
   fun i hi => by rw [def6 hi]; exact XBOOLE_1.th43 (XBOOLE_0.union_comm _ _ ▸ def4 hi ▸ h i hi)⟩

/-- `PBOOLE:77` (`Th77`): `(X \/ Y) \ (X /\ Y) = (X \ Y) \/ (Y \ X)`. -/
theorem th77 (I X Y : TarskiSet.{u}) :
    msDiff I (msUnion I X Y) (msInter I X Y) = msUnion I (msDiff I X Y) (msDiff I Y X) :=
  th3 (msDiff_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def4 hi, def5 hi, def4 hi, def6 hi, def6 hi]; exact XBOOLE_1.th55

/-- `PBOOLE:78` (`Th78`): `(X \ Y) \ Y = X \ Y`. -/
theorem th78 (I X Y : TarskiSet.{u}) :
    msDiff I (msDiff I X Y) Y = msDiff I X Y :=
  th3 (msDiff_isManySortedSet _ _ _) (msDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def6 hi]
    apply TARSKI.th1; intro x; simp only [XBOOLE_0.def5]
    exact ⟨fun ⟨⟨hx, hny⟩, _⟩ => ⟨hx, hny⟩, fun ⟨hx, hny⟩ => ⟨⟨hx, hny⟩, hny⟩⟩

/-- `PBOOLE:79` (`Th79`): `X \ (Y \/ Z) = (X \ Y) /\ (X \ Z)`. -/
theorem th79 (I X Y Z : TarskiSet.{u}) :
    msDiff I X (msUnion I Y Z) = msInter I (msDiff I X Y) (msDiff I X Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msInter_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, def4 hi, def5 hi, def6 hi, def6 hi]; exact XBOOLE_1.th53

/-- `PBOOLE:80` (`Th80`): `X \ Y = Y \ X → X = Y`. -/
theorem th80 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (h : msDiff I X Y = msDiff I Y X) : X = Y :=
  th3 hX hY fun i hi => by
    have hi' : FUNCT_1.apply X i \ FUNCT_1.apply Y i = FUNCT_1.apply Y i \ FUNCT_1.apply X i := by
      rw [← def6 hi, ← def6 hi, h]
    apply TARSKI.th1; intro x
    constructor
    · intro hx
      exact Classical.byContradiction fun hny =>
        ((XBOOLE_0.def5 _ _ x).mp (hi' ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hny⟩)).2 hx
    · intro hy
      exact Classical.byContradiction fun hnx =>
        ((XBOOLE_0.def5 _ _ x).mp (hi'.symm ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hy, hnx⟩)).2 hy

/-- `PBOOLE:81` (`Th81`): `X /\ (Y \ Z) = (X /\ Y) \ (X /\ Z)`. -/
theorem th81 (I X Y Z : TarskiSet.{u}) :
    msInter I X (msDiff I Y Z) = msDiff I (msInter I X Y) (msInter I X Z) :=
  th3 (msInter_isManySortedSet _ _ _) (msDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, def6 hi, def6 hi, def5 hi, def5 hi]; exact XBOOLE_1.th50

/-- `PBOOLE:82` (`Th82`): `X \ Y c= Z → X c= Y \/ Z`. -/
theorem th82 {I X Y Z : TarskiSet.{u}} (h : msSub I (msDiff I X Y) Z) :
    msSub I X (msUnion I Y Z) :=
  fun i hi => by rw [def4 hi]; exact XBOOLE_1.th44 (def6 hi ▸ h i hi)

/-- `PBOOLE:83` (`Th83`): `X \ Y c= X \+\ Y`. -/
theorem th83 {I X Y : TarskiSet.{u}} : msSub I (msDiff I X Y) (msSymDiff I X Y) := th14

/-- `PBOOLE:84` (`Th84`): `X \+\ [[0]]I = X`. -/
theorem th84 {I X : TarskiSet.{u}} (hX : isManySortedSet I X) :
    msSymDiff I X (msEmpty I) = X := by
  unfold msSymDiff; rw [th59 hX, th60, (th47 hX).1]

/-- `PBOOLE:85` (`Th85`): `X \+\ X = [[0]]I`. -/
theorem th85 (I X : TarskiSet.{u}) : msSymDiff I X X = msEmpty I := by
  unfold msSymDiff; rw [th58, (th47 (msEmpty_isManySortedSet I)).1]

/-- `PBOOLE:86` (`Th86`): `X \/ Y = (X \+\ Y) \/ (X /\ Y)`. -/
theorem th86 (I X Y : TarskiSet.{u}) :
    msUnion I X Y = msUnion I (msSymDiff I X Y) (msInter I X Y) :=
  th3 (msUnion_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, def4 hi, th4 hi, def5 hi]; exact XBOOLE_1.th93

/-- `PBOOLE:87` (`Th87`): `X \+\ Y = (X \/ Y) \ (X /\ Y)`. -/
theorem th87 (I X Y : TarskiSet.{u}) :
    msSymDiff I X Y = msDiff I (msUnion I X Y) (msInter I X Y) :=
  (th77 I X Y).symm

/-- `PBOOLE:88` (`Th88`): `(X \+\ Y) \ Z = (X \ (Y \/ Z)) \/ (Y \ (X \/ Z))`. -/
theorem th88 (I X Y Z : TarskiSet.{u}) :
    msDiff I (msSymDiff I X Y) Z =
      msUnion I (msDiff I X (msUnion I Y Z)) (msDiff I Y (msUnion I X Z)) := by
  unfold msSymDiff; rw [th72, th73, th73]

/-- `PBOOLE:89` (`Th89`): `X \ (Y \+\ Z) = (X \ (Y \/ Z)) \/ ((X /\ Y) /\ Z)`. -/
theorem th89 (I X Y Z : TarskiSet.{u}) :
    msDiff I X (msSymDiff I Y Z) =
      msUnion I (msDiff I X (msUnion I Y Z)) (msInter I (msInter I X Y) Z) :=
  th3 (msDiff_isManySortedSet _ _ _) (msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, th4 hi, def4 hi, def6 hi, def4 hi, def5 hi, def5 hi]
    exact XBOOLE_1.th102

/-- `PBOOLE:90` (`Th90`): associativity of `msSymDiff`. -/
theorem th90 (I X Y Z : TarskiSet.{u}) :
    msSymDiff I (msSymDiff I X Y) Z = msSymDiff I X (msSymDiff I Y Z) :=
  th3 (msSymDiff_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [th4 hi, th4 hi, th4 hi, th4 hi]; exact XBOOLE_1.th91

/-- `PBOOLE:91` (`Th91`): `X \ Y c= Z ∧ Y \ X c= Z → X \+\ Y c= Z`. -/
theorem th91 {I X Y Z : TarskiSet.{u}}
    (h1 : msSub I (msDiff I X Y) Z) (h2 : msSub I (msDiff I Y X) Z) :
    msSub I (msSymDiff I X Y) Z := th16 h1 h2

/-- `PBOOLE:92` (`Th92`): `X \/ Y = X \+\ (Y \ X)`. -/
theorem th92 (I X Y : TarskiSet.{u}) :
    msUnion I X Y = msSymDiff I X (msDiff I Y X) :=
  th3 (msUnion_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, th4 hi, def6 hi]; exact XBOOLE_1.th98

/-- `PBOOLE:93` (`Th93`): `X /\ Y = X \+\ (X \ Y)`. -/
theorem th93 (I X Y : TarskiSet.{u}) :
    msInter I X Y = msSymDiff I X (msDiff I X Y) :=
  th3 (msInter_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, th4 hi, def6 hi]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def6, XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def5]
    exact ⟨fun ⟨hx, hy⟩ => Or.inl ⟨hx, fun h => h.2 hy⟩,
      fun h => h.elim (fun ⟨hx, hn⟩ => ⟨hx, Classical.byContradiction fun hny => hn ⟨hx, hny⟩⟩)
        (fun ⟨⟨hx, _⟩, hnx⟩ => (hnx hx).elim)⟩

/-- `PBOOLE:94` (`Th94`): `X \ Y = X \+\ (X /\ Y)`. -/
theorem th94 (I X Y : TarskiSet.{u}) :
    msDiff I X Y = msSymDiff I X (msInter I X Y) :=
  th3 (msDiff_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, th4 hi, def5 hi]; exact XBOOLE_1.th100

/-- `PBOOLE:95` (`Th95`): `Y \ X = X \+\ (X \/ Y)`. -/
theorem th95 (I X Y : TarskiSet.{u}) :
    msDiff I Y X = msSymDiff I X (msUnion I X Y) :=
  th3 (msDiff_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def6 hi, th4 hi, def4 hi]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def6, XBOOLE_0.def3, XBOOLE_0.def5]
    exact ⟨fun ⟨hy, hnx⟩ => Or.inr ⟨Or.inr hy, hnx⟩,
      fun h => h.elim (fun ⟨hx, hn⟩ => (hn (Or.inl hx)).elim)
        (fun ⟨hxy, hnx⟩ => ⟨hxy.resolve_left hnx, hnx⟩)⟩

/-- `PBOOLE:96` (`Th96`): `X \/ Y = (X \+\ Y) \+\ (X /\ Y)`. -/
theorem th96 (I X Y : TarskiSet.{u}) :
    msUnion I X Y = msSymDiff I (msSymDiff I X Y) (msInter I X Y) :=
  th3 (msUnion_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def4 hi, th4 hi, th4 hi, def5 hi]; exact XBOOLE_1.th94

/-- `PBOOLE:97` (`Th97`): `X /\ Y = (X \+\ Y) \+\ (X \/ Y)`. -/
theorem th97 (I X Y : TarskiSet.{u}) :
    msInter I X Y = msSymDiff I (msSymDiff I X Y) (msUnion I X Y) :=
  th3 (msInter_isManySortedSet _ _ _) (msSymDiff_isManySortedSet _ _ _) fun i hi => by
    rw [def5 hi, th4 hi, th4 hi, def4 hi]; exact XBOOLE_1.th95

/-! ## Overlaps, misses, and `[=` (`Th98`–`Th128`, `Def11`) -/

/-- `PBOOLE:98` (`Th98`). -/
theorem th98 {I X Y Z : TarskiSet.{u}}
    (h : msOverlaps I X Y ∨ msOverlaps I X Z) : msOverlaps I X (msUnion I Y Z) := by
  intro i hi; rw [def4 hi]
  rcases h with h1 | h2
  · exact XBOOLE_1.th70.mpr (Or.inl (h1 i hi))
  · exact XBOOLE_1.th70.mpr (Or.inr (h2 i hi))

/-- `PBOOLE:99` (`Th99`). -/
theorem th99 {I X Y Z : TarskiSet.{u}}
    (h1 : msOverlaps I X Y) (h2 : msSub I Y Z) : msOverlaps I X Z := by
  intro i hi
  obtain ⟨e, heX, heY⟩ := (XBOOLE_0.th3 _ _).mp (h1 i hi)
  exact (XBOOLE_0.th3 _ _).mpr ⟨e, heX, h2 i hi e heY⟩

/-- `PBOOLE:100` (`Th100`). -/
theorem th100 {I X Y Z : TarskiSet.{u}}
    (h1 : msOverlaps I X Y) (h2 : msSub I X Z) : msOverlaps I Z Y :=
  msOverlaps_symm (th99 (msOverlaps_symm h1) h2)

/-- `PBOOLE:101` (`Th101`). -/
theorem th101 {I X Y Z V : TarskiSet.{u}}
    (h1 : msSub I X Y) (h2 : msSub I Z V) (h3 : msOverlaps I X Z) :
    msOverlaps I Y V := th99 (th100 h3 h1) h2

/-- `PBOOLE:102` (`Th102`). -/
theorem th102 {I X Y Z : TarskiSet.{u}}
    (h : msOverlaps I X (msInter I Y Z)) : msOverlaps I X Y ∧ msOverlaps I X Z :=
  ⟨th99 h th15, th99 h (fun _ hi => def5 hi ▸ fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)⟩

/-- `PBOOLE:103` (`Th103`). -/
theorem th103 {I X Z V : TarskiSet.{u}}
    (h1 : msOverlaps I X Z) (h2 : msSub I X V) : msOverlaps I X (msInter I Z V) := by
  intro i hi; rw [def5 hi]
  obtain ⟨e, heX, heZ⟩ := (XBOOLE_0.th3 _ _).mp (h1 i hi)
  exact (XBOOLE_0.th3 _ _).mpr ⟨e, heX, (XBOOLE_0.def4 _ _ e).mpr ⟨heZ, h2 i hi e heX⟩⟩

/-- `PBOOLE:104` (`Th104`). -/
theorem th104 {I X Y Z : TarskiSet.{u}}
    (h : msOverlaps I X (msDiff I Y Z)) : msOverlaps I X Y :=
  th99 h th56

/-- `PBOOLE:105` (`Th105`). -/
theorem th105 {I X Y Z : TarskiSet.{u}}
    (h : ¬ msOverlaps I Y Z) : ¬ msOverlaps I (msInter I X Y) (msInter I X Z) :=
  fun hov => h (th101 (fun _ hi => def5 hi ▸ fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
    (fun _ hi => def5 hi ▸ fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) hov)

/-- `PBOOLE:106` (`Th106`). -/
theorem th106 {I X Y Z : TarskiSet.{u}}
    (h : msOverlaps I X (msDiff I Y Z)) : msOverlaps I Y (msDiff I X Z) := by
  intro i hi; rw [def6 hi]
  obtain ⟨e, heX, heYZ⟩ := (XBOOLE_0.th3 _ _).mp (def6 hi ▸ h i hi)
  have ⟨heY, henZ⟩ := (XBOOLE_0.def5 _ _ e).mp heYZ
  exact (XBOOLE_0.th3 _ _).mpr ⟨e, heY, (XBOOLE_0.def5 _ _ e).mpr ⟨heX, henZ⟩⟩

/-- `PBOOLE:107` (`Th107`): `X meets Y ∧ Y c= Z → X meets Z`. -/
theorem th107 {I X Y Z : TarskiSet.{u}}
    (h1 : msMeets I X Y) (h2 : msSub I Y Z) : msMeets I X Z := by
  intro hm; apply h1; intro i hi
  exact XBOOLE_0.misses_symm (XBOOLE_1.th63 (h2 i hi) (XBOOLE_0.misses_symm (hm i hi)))

/-- `PBOOLE:108` (`Th108`): `Y misses X \ Y`. -/
theorem th108 (I X Y : TarskiSet.{u}) : msMisses I Y (msDiff I X Y) :=
  fun _ hi => def6 hi ▸ XBOOLE_0.misses_symm XBOOLE_1.th79

/-- `PBOOLE:109` (`Th109`): `X /\ Y misses X \ Y`. -/
theorem th109 (I X Y : TarskiSet.{u}) : msMisses I (msInter I X Y) (msDiff I X Y) :=
  fun i hi => by rw [def5 hi, def6 hi]; exact XBOOLE_1.th89

/-- `PBOOLE:110` (`Th110`): `X /\ Y misses X \+\ Y`. -/
theorem th110 (I X Y : TarskiSet.{u}) : msMisses I (msInter I X Y) (msSymDiff I X Y) :=
  fun i hi => by rw [def5 hi, th4 hi]; exact XBOOLE_1.th103

/-- `PBOOLE:111` (`Th111`): `X misses Y → X /\ Y = [[0]]I`. -/
theorem th111 {I X Y : TarskiSet.{u}} (h : msMisses I X Y) :
    msInter I X Y = msEmpty I :=
  th3 (msInter_isManySortedSet I X Y) (msEmpty_isManySortedSet I) fun i hi => by
    rw [def5 hi, th5]; exact h i hi

/-- `PBOOLE:112` (`Th112`): `X ≠ [[0]]I → X meets X`. -/
theorem th112 {I X : TarskiSet.{u}} (hX : isManySortedSet I X)
    (hne : X ≠ msEmpty I) : msMeets I X X := by
  intro hm; apply hne
  exact th3 hX (msEmpty_isManySortedSet I) fun i hi => by
    rw [th5]; exact (XBOOLE_0.inter_idem _).symm.trans (hm i hi)

/-- `PBOOLE:113` (`Th113`). -/
theorem th113 {I X Y Z : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h1 : msSub I X Y) (h2 : msSub I X Z) (h3 : msMisses I Y Z) : X = msEmpty I :=
  th45 hX h1 h2 (th111 h3)

/-- `PBOOLE:114` (`Th114`). -/
theorem th114 {I X Y Z V : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (hZ : isManySortedSet I Z) (hV : isManySortedSet I V)
    (heq : msUnion I Z V = msUnion I X Y)
    (h1 : msMisses I X Z) (h2 : msMisses I Y V) :
    X = V ∧ Y = Z := by
  have hpt : ∀ i, i ∈ I → FUNCT_1.apply X i = FUNCT_1.apply V i ∧
      FUNCT_1.apply Y i = FUNCT_1.apply Z i := by
    intro i hi
    have heqi : FUNCT_1.apply Z i ∪ FUNCT_1.apply V i =
        FUNCT_1.apply X i ∪ FUNCT_1.apply Y i := by
      rw [← def4 hi, ← def4 hi, heq]
    have hXZ : ∀ e, e ∈ FUNCT_1.apply X i → e ∉ FUNCT_1.apply Z i := fun e h1e h2e =>
      (XBOOLE_0.empty_iff e).mp (h1 i hi ▸ (XBOOLE_0.def4 _ _ e).mpr ⟨h1e, h2e⟩)
    have hYV : ∀ e, e ∈ FUNCT_1.apply Y i → e ∉ FUNCT_1.apply V i := fun e h1e h2e =>
      (XBOOLE_0.empty_iff e).mp (h2 i hi ▸ (XBOOLE_0.def4 _ _ e).mpr ⟨h1e, h2e⟩)
    constructor
    · apply TARSKI.th1; intro e; constructor
      · intro heX
        have hZV : e ∈ FUNCT_1.apply Z i ∪ FUNCT_1.apply V i :=
          heqi.symm ▸ (XBOOLE_0.def3 _ _ e).mpr (Or.inl heX)
        exact ((XBOOLE_0.def3 _ _ e).mp hZV).resolve_left (hXZ e heX)
      · intro heV
        have hXY : e ∈ FUNCT_1.apply X i ∪ FUNCT_1.apply Y i :=
          heqi ▸ (XBOOLE_0.def3 _ _ e).mpr (Or.inr heV)
        exact ((XBOOLE_0.def3 _ _ e).mp hXY).resolve_right (fun heY => hYV e heY heV)
    · apply TARSKI.th1; intro e; constructor
      · intro heY
        have hZV : e ∈ FUNCT_1.apply Z i ∪ FUNCT_1.apply V i :=
          heqi.symm ▸ (XBOOLE_0.def3 _ _ e).mpr (Or.inr heY)
        exact ((XBOOLE_0.def3 _ _ e).mp hZV).resolve_right (hYV e heY)
      · intro heZ
        have hXY : e ∈ FUNCT_1.apply X i ∪ FUNCT_1.apply Y i :=
          heqi ▸ (XBOOLE_0.def3 _ _ e).mpr (Or.inl heZ)
        exact ((XBOOLE_0.def3 _ _ e).mp hXY).resolve_left (fun heX => hXZ e heX heZ)
  exact ⟨th3 hX hV fun i hi => (hpt i hi).1, th3 hY hZ fun i hi => (hpt i hi).2⟩

/-- `PBOOLE:115` (`Th115`): `X misses Y → X \ Y = X`. -/
theorem th115 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msMisses I X Y) : msDiff I X Y = X :=
  (th71 hX).mp (th111 h)

/-- `PBOOLE:116` (`Th116`): `X misses Y → (X \/ Y) \ Y = X`. -/
theorem th116 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msMisses I X Y) : msDiff I (msUnion I X Y) Y = X := by
  rw [th75]; exact th115 hX h

/-- `PBOOLE:117` (`Th117`): `X \ Y = X → X misses Y`. -/
theorem th117 {I X Y : TarskiSet.{u}} (hX : isManySortedSet I X)
    (h : msDiff I X Y = X) : msMisses I X Y := by
  have hi := (th71 hX).mpr h
  intro i hiI
  have := congrArg (fun f => FUNCT_1.apply f i) hi
  rw [def5 hiI, th5] at this
  exact this

/-- `PBOOLE:118` (`Th118`): `X \ Y misses Y \ X`. -/
theorem th118 (I X Y : TarskiSet.{u}) : msMisses I (msDiff I X Y) (msDiff I Y X) :=
  fun i hi => by rw [def6 hi, def6 hi]; exact XBOOLE_1.th82

/-- `PBOOLE:def 11` (`Def11`): `X [= Y` (`∀ x, isManySortedSet I x → x in X → x in Y`). -/
def msSubMem (I X Y : TarskiSet.{u}) : Prop :=
  ∀ x, isManySortedSet I x → msMem I x X → msMem I x Y

theorem def11 (I X Y : TarskiSet.{u}) :
    msSubMem I X Y ↔ ∀ x, isManySortedSet I x → msMem I x X → msMem I x Y := Iff.rfl

theorem msSubMem_refl (I X : TarskiSet.{u}) : msSubMem I X X := fun _ _ h => h

/-- `PBOOLE:119` (`Th119`): `X c= Y → X [= Y`. -/
theorem th119 {I X Y : TarskiSet.{u}} (h : msSub I X Y) : msSubMem I X Y :=
  fun _ _ hx => th9 hx h

/-- `PBOOLE:120` (`Th120`): transitivity of `[=`. -/
theorem th120 {I X Y Z : TarskiSet.{u}}
    (h1 : msSubMem I X Y) (h2 : msSubMem I Y Z) : msSubMem I X Z :=
  fun x hx h => h2 x hx (h1 x hx h)

/-- `PBOOLE:121` (`Th121`): `[[0]]∅ in [[0]]∅`. -/
theorem th121 : msMem (∅ : TarskiSet.{u}) (msEmpty ∅) (msEmpty ∅) :=
  fun i hi => ((XBOOLE_0.empty_iff i).mp hi).elim

/-- `PBOOLE:122` (`Th122`): any `ManySortedSet of ∅` is `∅`. -/
theorem th122 {X : TarskiSet.{u}} (hX : isManySortedSet (∅ : TarskiSet.{u}) X) :
    X = (∅ : TarskiSet.{u}) :=
  RELAT_1.th41 hX.1.1 (Or.inl hX.2)

/-- `PBOOLE:123` (`Th123`): over nonempty `I`, `X overlaps Y → X meets Y`. -/
theorem th123 {I X Y : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : msOverlaps I X Y) : msMeets I X Y := by
  intro hm
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  exact h i hi (hm i hi)

/-- `PBOOLE:124` (`Th124`): over nonempty `I`, `¬ ∃ x, x in [[0]]I`. -/
theorem th124 {I : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u})) :
    ¬ ∃ x, isManySortedSet I x ∧ msMem I x (msEmpty I) := by
  rintro ⟨x, _, hx⟩
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h := hx i hi
  rw [th5] at h
  exact (XBOOLE_0.empty_iff _).mp h

/-- `PBOOLE:125` (`Th125`): over nonempty `I`, `x in X ∧ x in Y → X /\ Y ≠ [[0]]I`. -/
theorem th125 {I x X Y : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hx : isManySortedSet I x) (h1 : msMem I x X) (h2 : msMem I x Y) :
    msInter I X Y ≠ msEmpty I := fun heq =>
  th124 hI ⟨x, hx, heq ▸ th8.mpr ⟨h1, h2⟩⟩

/-- `PBOOLE:126` (`Th126`): over nonempty `I`, `¬ X overlaps [[0]]I`. -/
theorem th126 {I X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u})) :
    ¬ msOverlaps I X (msEmpty I) := fun hov => by
  obtain ⟨x, hx, _, h2⟩ := th11 hov
  exact th124 hI ⟨x, hx, h2⟩

/-- `PBOOLE:127` (`Th127`): over nonempty `I`, `X /\ Y = [[0]]I → ¬ X overlaps Y`. -/
theorem th127 {I X Y : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : msInter I X Y = msEmpty I) : ¬ msOverlaps I X Y := fun hov => by
  obtain ⟨x, hx, h1, h2⟩ := th11 hov
  exact th124 hI ⟨x, hx, h ▸ th8.mpr ⟨h1, h2⟩⟩

/-- `PBOOLE:128` (`Th128`): over nonempty `I`, `X overlaps X → X ≠ [[0]]I`. -/
theorem th128 {I X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hX : isManySortedSet I X) (hov : msOverlaps I X X) : X ≠ msEmpty I :=
  fun heq => th127 hI ((msInter_idem I X hX).trans heq) hov

/-! ## Empty-yielding and non-empty ManySortedSets (`Def12`–`Def13`, `Th129`–`Th137`) -/

/-- `PBOOLE:def 12` redefinition: `X is empty-yielding ↔ ∀ i ∈ I, X.i = ∅`. -/
theorem def12_redef {I X : TarskiSet.{u}} (hX : isManySortedSet I X) :
    RELAT_1.isEmptyYieldingSet X ↔ ∀ i, i ∈ I → FUNCT_1.apply X i = (∅ : TarskiSet.{u}) := by
  rw [FUNCT_1.def8 hX.1.2, hX.2]
  exact ⟨fun h i hi => XBOOLE_0.empty_eq (h i hi), fun h i hi => (h i hi).symm ▸ XBOOLE_0.emptySet_isEmpty⟩

/-- `PBOOLE:def 13` (`Def13`) redefinition: `X is non-empty ↔ ∀ i ∈ I, X.i ≠ ∅`. -/
theorem def13_redef {I X : TarskiSet.{u}} (hX : isManySortedSet I X) :
    RELAT_1.isEmptyYielding X ↔ ∀ i, i ∈ I → FUNCT_1.apply X i ≠ (∅ : TarskiSet.{u}) := by
  rw [FUNCT_1.def9 hX.1.2, hX.2]
  exact ⟨fun h i hi heq => h i hi (heq.symm ▸ XBOOLE_0.emptySet_isEmpty), fun h i hi he => h i hi (XBOOLE_0.empty_eq he)⟩

/-- Registration: `[[0]]I` is empty-yielding. -/
theorem msEmpty_isEmptyYieldingSet (I : TarskiSet.{u}) :
    RELAT_1.isEmptyYieldingSet (msEmpty I) :=
  (def12_redef (msEmpty_isManySortedSet I)).mpr fun _ _ => th5

/-- Registration: over nonempty `I`, non-empty implies not empty-yielding. -/
theorem nonEmpty_not_emptyYielding {I X : TarskiSet.{u}}
    (hI : I ≠ (∅ : TarskiSet.{u})) (hX : isManySortedSet I X)
    (hne : RELAT_1.isEmptyYielding X) : ¬ RELAT_1.isEmptyYieldingSet X := by
  intro he
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  exact (def13_redef hX).mp hne i hi ((def12_redef hX).mp he i hi)

/-- `PBOOLE:129` (`Th129`): `X is empty-yielding ↔ X = [[0]]I`. -/
theorem th129 {I X : TarskiSet.{u}} (hX : isManySortedSet I X) :
    RELAT_1.isEmptyYieldingSet X ↔ X = msEmpty I := by
  rw [def12_redef hX]
  exact ⟨th6 hX, fun heq i _ => heq ▸ th5⟩

/-- `PBOOLE:130` (`Th130`): subset of empty-yielding is empty-yielding. -/
theorem th130 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (hYe : RELAT_1.isEmptyYieldingSet Y) (hXY : msSub I X Y) :
    RELAT_1.isEmptyYieldingSet X := by
  rw [th129 hY] at hYe; rw [th129 hX]
  exact th44 hX (hYe ▸ hXY)

/-- `PBOOLE:131` (`Th131`): superset of non-empty is non-empty. -/
theorem th131 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (hXne : RELAT_1.isEmptyYielding X) (hXY : msSub I X Y) :
    RELAT_1.isEmptyYielding Y := by
  rw [def13_redef hY]
  intro i hi hYi0
  have hXi0 : FUNCT_1.apply X i = (∅ : TarskiSet.{u}) :=
    XBOOLE_1.th3 (hYi0 ▸ hXY i hi)
  exact (def13_redef hX).mp hXne i hi hXi0

/-- `PBOOLE:132` (`Th132`): for non-empty `X`, `X [= Y → X c= Y`. -/
theorem th132 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hXne : RELAT_1.isEmptyYielding X)
    (hsub : msSubMem I X Y) : msSub I X Y := by
  obtain ⟨f, _hf, hfm⟩ := sch_KuratowskiFunction I (FUNCT_1.apply X)
    ((def13_redef hX).mp hXne)
  intro i hi e he
  let g := msLambda I (fun u => if u = i then e else FUNCT_1.apply f u)
  have hgm : msMem I g X := by
    intro u hu
    rw [msLambda_apply _ hu]
    rcases Classical.em (u = i) with rfl | hne
    · rw [ite_eq_left rfl]; exact he
    · rw [ite_eq_right hne]; exact hfm u hu
  have hgy := hsub g (msLambda_isManySortedSet _ _) hgm i hi
  rw [msLambda_apply _ hi, ite_eq_left rfl] at hgy
  exact hgy

/-- `PBOOLE:133` (`Th133`): `X is non-empty ∧ X [= Y → Y is non-empty`. -/
theorem th133 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (hXne : RELAT_1.isEmptyYielding X) (hsub : msSubMem I X Y) :
    RELAT_1.isEmptyYielding Y :=
  th131 hX hY hXne (th132 hX hXne hsub)

/-- `PBOOLE:134` (`Th134`): every non-empty `X` has an element `x in X`. -/
theorem th134 {I X : TarskiSet.{u}} (hX : isManySortedSet I X)
    (hXne : RELAT_1.isEmptyYielding X) :
    ∃ x, isManySortedSet I x ∧ msMem I x X :=
  sch_KuratowskiFunction I (FUNCT_1.apply X) ((def13_redef hX).mp hXne)

/-- `PBOOLE:135` (`Th135`): extensionality via `msMem` for non-empty `X`. -/
theorem th135 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (hXne : RELAT_1.isEmptyYielding X)
    (h : ∀ x, isManySortedSet I x → (msMem I x X ↔ msMem I x Y)) :
    X = Y := by
  have hXY : msSub I X Y := th132 hX hXne (fun x hx h1 => (h x hx).mp h1)
  have hYne : RELAT_1.isEmptyYielding Y := th131 hX hY hXne hXY
  have hYX : msSub I Y X := th132 hY hYne (fun x hx h1 => (h x hx).mpr h1)
  exact lm1 hX hY hXY hYX

/-- `PBOOLE:136` (`Th136`): characterization of `X = Y /\ Z` via `msMem`. -/
theorem th136 {I X Y Z : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hXne : RELAT_1.isEmptyYielding X)
    (h : ∀ x, isManySortedSet I x → (msMem I x X ↔ msMem I x Y ∧ msMem I x Z)) :
    X = msInter I Y Z :=
  th135 hX (msInter_isManySortedSet I Y Z) hXne fun x hx =>
    (h x hx).trans th8.symm

/-- `PBOOLE:137` (`Th137`): no non-empty `ManySortedSet` has `∅ ∈ rng M`. -/
theorem th137 {I M : TarskiSet.{u}} (_hM : isManySortedSet I M)
    (hMne : RELAT_1.isEmptyYielding M) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng M := hMne

/-! ## Additional schemes, modes, products, function spaces, and composition
(`Def14`–`Def20`, `Th138`–`Th146`) -/

/-- `PBOOLE:sch 3` (`MSSEx`). -/
theorem sch_MSSEx (I : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ i, i ∈ I → ∃ j, P i j) :
    ∃ f, isManySortedSet I f ∧ ∀ i, i ∈ I → P i (FUNCT_1.apply f i) := by
  obtain ⟨f, hf, hdom, happ⟩ := CLASSES1.sch_NonUniqFuncEx I P h
  exact ⟨f, ⟨hf, hdom⟩, happ⟩

/-- `PBOOLE:sch 4` (`MSSLambda`). -/
theorem sch_MSSLambda (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f, isManySortedSet I f ∧ ∀ i, i ∈ I → FUNCT_1.apply f i = F i :=
  ⟨msLambda I F, msLambda_isManySortedSet I F, fun _ hi => msLambda_apply F hi⟩

/-- Mode `ManySortedFunction of I`: `Function-yielding ManySortedSet of I`. -/
def isManySortedFunction (I F : TarskiSet.{u}) : Prop :=
  isManySortedSet I F ∧ FUNCOP_1.isFunctionYielding F

/-- Registration: there exists a `ManySortedFunction of I`. -/
theorem exists_manySortedFunction (I : TarskiSet.{u}) :
    ∃ F : TarskiSet.{u}, isManySortedFunction I F :=
  ⟨msEmpty I, msEmpty_isManySortedSet I, fun _ _ => by
    rw [th5]; exact FUNCT_1.empty_isFunction⟩

/-- Mode `Component of M`: `Element of rng M`. -/
def isComponent (M A : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement A (RELAT_1.rng M)

/-- `PBOOLE:138` (`Th138`): for nonempty `I`, every component of `M` is `M.i`. -/
theorem th138 {I M A : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hM : isManySortedSet I M) (hA : isComponent M A) :
    ∃ i, i ∈ I ∧ A = FUNCT_1.apply M i := by
  have hrne : RELAT_1.rng M ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
    intro h0
    have hmem : FUNCT_1.apply M i ∈ RELAT_1.rng M :=
      (FUNCT_1.def3 hM.1.2).mpr ⟨i, hM.2.symm ▸ hi, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  have hArng : A ∈ RELAT_1.rng M := SUBSET_1.isElement_mem (fun h => hrne (XBOOLE_0.empty_eq h)) hA
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hM.1.2).mp hArng
  exact ⟨i, hM.2 ▸ hi, rfl⟩

/-- `PBOOLE:139` (`Th139`): for `i ∈ I`, `M.i` is a `Component of M`. -/
theorem th139 {I M i : TarskiSet.{u}} (hM : isManySortedSet I M) (hi : i ∈ I) :
    isComponent M (FUNCT_1.apply M i) := by
  have hmem : FUNCT_1.apply M i ∈ RELAT_1.rng M :=
    (FUNCT_1.def3 hM.1.2).mpr ⟨i, hM.2.symm ▸ hi, rfl⟩
  exact SUBSET_1.isElement_of hmem

/-- `PBOOLE:def 14`: mode `Element of B`. -/
def isElementOf (I B x : TarskiSet.{u}) : Prop :=
  isManySortedSet I x ∧ ∀ i, i ∈ I → SUBSET_1.isElement (FUNCT_1.apply x i) (FUNCT_1.apply B i)

/-- `PBOOLE:def 15` (`Def15`): mode `ManySortedFunction of A, B`. -/
def isManySortedFunctionOf (I A B F : TarskiSet.{u}) : Prop :=
  isManySortedSet I F ∧
    ∀ i, i ∈ I → FUNCT_2.isFunctionOf (FUNCT_1.apply F i) (FUNCT_1.apply A i) (FUNCT_1.apply B i)

/-- Registration: every `ManySortedFunction of A, B` is `Function-yielding`. -/
theorem manySortedFunctionOf_isFunctionYielding {I A B F : TarskiSet.{u}}
    (hF : isManySortedFunctionOf I A B F) : FUNCOP_1.isFunctionYielding F :=
  fun i hi => (hF.2 i (hF.1.2 ▸ hi)).1.1

/-- Registration: `F * O` is a `ManySortedSet of I` for `O : Function of I, J`. -/
theorem comp_isManySortedSet {I J O F : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u}))
    (hO : FUNCT_2.isFunctionOf O I J) (hF : isManySortedSet J F) :
    isManySortedSet I (RELAT_1.comp O F) :=
  ⟨FUNCT_1.comp_isFunction hO.1.1 hF.1,
    (RELAT_1.th27 (hF.2.symm ▸ FUNCT_2.functionOf_rng_sub hO)).trans (hO.2.1 hJ)⟩

/-- `PBOOLE:sch 5` (`LambdaDMS`). -/
theorem sch_LambdaDMS (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ X, isManySortedSet D X ∧ ∀ d, d ∈ D → FUNCT_1.apply X d = F d :=
  sch_MSSLambda D F

/-- `PBOOLE:def 16`: pointwise product `[|X, Y|]`. -/
noncomputable def msProd (I X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda I (fun i => ZFMISC_1.product (FUNCT_1.apply X i) (FUNCT_1.apply Y i))

theorem msProd_isManySortedSet (I X Y : TarskiSet.{u}) :
    isManySortedSet I (msProd I X Y) := msLambda_isManySortedSet _ _

theorem def16 {I X Y i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msProd I X Y) i =
      ZFMISC_1.product (FUNCT_1.apply X i) (FUNCT_1.apply Y i) :=
  msLambda_apply _ hi

/-- `PBOOLE:def 17`: pointwise function space `(Funcs)(X, Y)`. -/
noncomputable def msFuncs (I X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda I (fun i => FUNCT_2.Funcs (FUNCT_1.apply X i) (FUNCT_1.apply Y i))

theorem msFuncs_isManySortedSet (I X Y : TarskiSet.{u}) :
    isManySortedSet I (msFuncs I X Y) := msLambda_isManySortedSet _ _

theorem def17 {I X Y i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msFuncs I X Y) i =
      FUNCT_2.Funcs (FUNCT_1.apply X i) (FUNCT_1.apply Y i) :=
  msLambda_apply _ hi

/-- `PBOOLE:def 18` (`Def18`): mode `ManySortedSubset of M`. -/
def isManySortedSubset (I M X : TarskiSet.{u}) : Prop :=
  isManySortedSet I X ∧ msSub I X M

/-- `PBOOLE:def 19` (`Def19`): pointwise composition `G ** F`. -/
noncomputable def msComp (G F : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda (RELAT_1.dom F ∩ RELAT_1.dom G)
    (fun i => RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i))

theorem msComp_isFunction (G F : TarskiSet.{u}) :
    FUNCT_1.isFunction (msComp G F) := (msLambda_isManySortedSet _ _).1

theorem def19 (G F : TarskiSet.{u}) :
    RELAT_1.dom (msComp G F) = RELAT_1.dom F ∩ RELAT_1.dom G ∧
      ∀ i, i ∈ RELAT_1.dom (msComp G F) →
        FUNCT_1.apply (msComp G F) i =
          RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i) := by
  have hd : RELAT_1.dom (msComp G F) = RELAT_1.dom F ∩ RELAT_1.dom G :=
    (msLambda_isManySortedSet _ _).2
  exact ⟨hd, fun i hi => msLambda_apply _ (hd ▸ hi)⟩

/-- Registration: `G ** F` is `Function-yielding`. -/
theorem msComp_isFunctionYielding {G F : TarskiSet.{u}}
    (_hF : FUNCT_1.isFunction F) (_hG : FUNCT_1.isFunction G)
    (hFy : FUNCOP_1.isFunctionYielding F) (hGy : FUNCOP_1.isFunctionYielding G) :
    FUNCOP_1.isFunctionYielding (msComp G F) := by
  intro i hi
  rw [(def19 G F).2 i hi]
  rw [(def19 G F).1, XBOOLE_0.def4] at hi
  exact FUNCT_1.comp_isFunction (hFy i hi.1) (hGy i hi.2)

/-- `PBOOLE:def 20`: pointwise image `F.:.:A`. -/
noncomputable def msImage (I F A : TarskiSet.{u}) : TarskiSet.{u} :=
  msLambda I (fun i => RELAT_1.image (FUNCT_1.apply F i) (FUNCT_1.apply A i))

theorem msImage_isManySortedSet (I F A : TarskiSet.{u}) :
    isManySortedSet I (msImage I F A) := msLambda_isManySortedSet _ _

theorem def20 {I F A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msImage I F A) i =
      RELAT_1.image (FUNCT_1.apply F i) (FUNCT_1.apply A i) :=
  msLambda_apply _ hi

/-- `PBOOLE:sch 6` (`MSSExD`). -/
theorem sch_MSSExD (I : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ i, i ∈ I → ∃ j, P i j) :
    ∃ f, isManySortedSet I f ∧ ∀ i, i ∈ I → P i (FUNCT_1.apply f i) :=
  sch_MSSEx I P h

/-- `PBOOLE:140` (`Th140`): associativity of `G ** F`. -/
theorem th140 (F G H : TarskiSet.{u}) :
    msComp (msComp H G) F = msComp H (msComp G F) := by
  have h1 := def19 (msComp H G) F
  have h2 := def19 H (msComp G F)
  have hdom : RELAT_1.dom (msComp (msComp H G) F) = RELAT_1.dom (msComp H (msComp G F)) := by
    rw [h1.1, h2.1, (def19 H G).1, (def19 G F).1, XBOOLE_1.th16]
  apply FUNCT_1.th2 (msComp_isFunction _ _) (msComp_isFunction _ _) hdom
  intro i hi
  have hi2 : i ∈ RELAT_1.dom (msComp H (msComp G F)) := hdom ▸ hi
  rw [h1.2 i hi, h2.2 i hi2]
  rw [h1.1, XBOOLE_0.def4] at hi
  rw [h2.1, XBOOLE_0.def4] at hi2
  rw [(def19 H G).2 i hi.2, (def19 G F).2 i hi2.1, RELAT_1.th36]

/-- Registration: existence of an `f`-compatible `ManySortedSet of I`. -/
theorem exists_compatible_manySortedSet {I f : TarskiSet.{u}}
    (hf : isManySortedSet I f) (hfne : RELAT_1.isEmptyYielding f) :
    ∃ g, isManySortedSet I g ∧ FUNCT_1.isCompatible g f := by
  obtain ⟨g, hg, hgm⟩ := th134 hf hfne
  exact ⟨g, hg, (FUNCT_1.def14_compatible).mpr fun x hx => hgm x (hg.2 ▸ hx)⟩

/-- `PBOOLE:141` (`Th141`): extending an `f`-compatible `I`-defined function. -/
theorem th141 {I f p : TarskiSet.{u}}
    (hf : isManySortedSet I f) (hfne : RELAT_1.isEmptyYielding f)
    (hp : FUNCT_1.isFunction p) (hpdom : RELAT_1.dom p ⊆ I)
    (hpcomp : FUNCT_1.isCompatible p f) :
    ∃ s, isManySortedSet I s ∧ FUNCT_1.isCompatible s f ∧ p ⊆ s := by
  obtain ⟨h, hh, hhcomp⟩ := exists_compatible_manySortedSet hf hfne
  refine ⟨FUNCT_4.override h p, ?_, FUNCT_4.override_isCompatible hh.1 hp hhcomp hpcomp,
    FUNCT_4.th25 hp⟩
  refine ⟨FUNCT_4.override_isFunction h p, ?_⟩
  rw [FUNCT_4.override_dom h p, hh.2]
  exact XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th12 hpdom

/-- `PBOOLE:142` (`Th142`): `(ss +* s | A) | A = s | A`. -/
theorem th142 {I A s ss : TarskiSet.{u}}
    (hs : isManySortedSet I s) (hss : isManySortedSet I ss) :
    RELAT_1.restrict (FUNCT_4.override ss (RELAT_1.restrict s A)) A =
      RELAT_1.restrict s A := by
  exact FUNCT_4.th88 hss.1 hs.1 (by rw [hss.2, hs.2])

/-- `PBOOLE:143` (`Th143`): for `Y`-valued `M`, `M.x = M/.x`. -/
theorem th143 {I M x : TarskiSet.{u}}
    (_hM : isManySortedSet I M) (_hx : x ∈ I) :
    FUNCT_1.apply M x = PARTFUN1.apply_at M x := rfl

/-- `PBOOLE:144` (`Th144`): `(f +* M) | I = M`. -/
theorem th144 {I f M : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (hM : isManySortedSet I M) :
    RELAT_1.restrict (FUNCT_4.override f M) I = M := by
  rw [← hM.2]
  exact FUNCT_4.th23 hM.1

/-- `PBOOLE:145` (`Th145`): extending a `Y`-valued `I`-defined function. -/
theorem th145 {I Y p : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u}))
    (hp : FUNCT_1.isFunction p) (hpdom : RELAT_1.dom p ⊆ I)
    (hpval : RELAT_1.rng p ⊆ Y) :
    ∃ s, isManySortedSet I s ∧ RELAT_1.rng s ⊆ Y ∧ p ⊆ s := by
  obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hY
  let h := FUNCOP_1.mapsTo I y
  have hh : isManySortedSet I h :=
    ⟨FUNCOP_1.mapsTo_isFunction I y, FUNCOP_1.mapsTo_dom I y⟩
  have hrng : RELAT_1.rng h ⊆ Y :=
    XBOOLE_1.th1 ((FUNCOP_1.th13 I y).2) (ZFMISC_1.lm1.mpr hy)
  refine ⟨FUNCT_4.override h p, ?_, ?_, FUNCT_4.th25 hp⟩
  · refine ⟨FUNCT_4.override_isFunction h p, ?_⟩
    rw [FUNCT_4.override_dom h p, hh.2]
    exact XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th12 hpdom
  · exact XBOOLE_1.th1 (FUNCT_4.th17 hh.1 hp) (XBOOLE_1.th8 hrng hpval)

/-- `PBOOLE:146` (`Th146`): `X c= Y ∧ Y c= X → X = Y`. -/
theorem th146 {I X Y : TarskiSet.{u}}
    (hX : isManySortedSet I X) (hY : isManySortedSet I Y)
    (h1 : msSub I X Y) (h2 : msSub I Y X) : X = Y :=
  lm1 hX hY h1 h2

end PBOOLE
