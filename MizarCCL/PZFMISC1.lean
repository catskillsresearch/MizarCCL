module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.PBOOLE
public import MizarCCL.MBOOLEAN

/-!
# PZFMISC1 — Some Basic Properties of Many Sorted Sets

Faithful translation of Mizar MML article `PZFMISC1` (index 126, by Artur Korniłowicz,
`vendor/mml/pzfmisc1.miz`).

Covers:
- Preliminaries (`th1`–`th3`).
- Pointwise singleton `msSingleton` (`{A}`, `def1`), unordered pair `msPair` (`{A, B}`, `def2`),
  and their `non-empty` and `finite-yielding` cluster registrations.
- Many-sorted lifts of `TARSKI`, `ENUMSET1`, `ZFMISC_1`, `SETWISEO` identities for singletons,
  pairs, Boolean/union operations, and Cartesian products (`th4`–`th80`).
- Transformability predicate `is_transformable_to` (`def3`, reflexive).
-/

@[expose] public section

namespace PZFMISC1

open Classical

/-! ## Local Helpers -/

private theorem exists_mem_of_ne_empty {A : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ A :=
  XBOOLE_0.th7 hA

private theorem singleton_ne_empty (a : TarskiSet.{u}) :
    TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff a).mp (h ▸ (TARSKI.def1 a a).mpr rfl)

private theorem upair_ne_empty (a b : TarskiSet.{u}) :
    TARSKI.upair a b ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff a).mp (h ▸ (TARSKI.def2 a b a).mpr (Or.inl rfl))

private theorem finiteYielding_iff_apply {I f : TarskiSet.{u}}
    (hf : PBOOLE.isManySortedSet I f) :
    FINSET_1.isFiniteYielding f ↔ ∀ i, i ∈ I → FINSET_1.isFinite (FUNCT_1.apply f i) := by
  constructor
  · intro h i hi
    have hmem : FUNCT_1.apply f i ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hf.1.2).mpr ⟨i, hf.2.symm ▸ hi, rfl⟩
    exact h _ hmem
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hx
    exact h i (hf.2 ▸ hi)

/-! ## Preliminaries (`Th1`–`Th3`) -/

/-- `PZFMISC1:1` (`Th1`): `i ∈ I → dom (M +* (i .--> X)) = I`. -/
theorem th1 {I i X M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) (hi : i ∈ I) :
    RELAT_1.dom (FUNCT_4.override M (FUNCOP_1.dotArrow i X)) = I := by
  rw [FUNCT_4.override_dom, hM.2]
  have hdom : RELAT_1.dom (FUNCOP_1.dotArrow i X) = TARSKI.singleton i :=
    (FUNCOP_1.th13 (TARSKI.singleton i) X).1
  rw [hdom, XBOOLE_0.union_comm]
  exact ZFMISC_1.th40 hi

/-- `PZFMISC1:2`: `f = ∅ → f is ManySortedSet of ∅`. -/
theorem th2 {f : TarskiSet.{u}} (hf : f = (∅ : TarskiSet.{u})) :
    PBOOLE.isManySortedSet (∅ : TarskiSet.{u}) f := by
  subst hf
  exact ⟨FUNCT_1.empty_isFunction, RELAT_1.th38.1⟩

/-- `PZFMISC1:3`: over nonempty `I`, no `ManySortedSet of I` is both empty-yielding and non-empty. -/
theorem th3 {I : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u})) :
    ¬ ∃ X, PBOOLE.isManySortedSet I X ∧
      RELAT_1.isEmptyYieldingSet X ∧ RELAT_1.isEmptyYielding X := by
  rintro ⟨X, hX, he, hne⟩
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  exact (PBOOLE.def13_redef hX).mp hne i hi ((PBOOLE.def12_redef hX).mp he i hi)

/-! ## Singleton and Unordered Pair (`Def1`–`Def2`, Registrations) -/

/-- `PZFMISC1:def 1`: pointwise singleton `{A}` of a `ManySortedSet of I`. -/
noncomputable def msSingleton (I A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => TARSKI.singleton (FUNCT_1.apply A i))

theorem msSingleton_isManySortedSet (I A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (msSingleton I A) :=
  PBOOLE.msLambda_isManySortedSet _ _

/-- `PZFMISC1:def 1` characterization. -/
theorem def1 {I A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msSingleton I A) i = TARSKI.singleton (FUNCT_1.apply A i) :=
  PBOOLE.msLambda_apply _ hi

theorem def1_uniq {I A X : TarskiSet.{u}} (hX : PBOOLE.isManySortedSet I X)
    (hspec : ∀ i, i ∈ I → FUNCT_1.apply X i = TARSKI.singleton (FUNCT_1.apply A i)) :
    X = msSingleton I A :=
  PBOOLE.th3 hX (msSingleton_isManySortedSet I A) fun i hi => (hspec i hi).trans (def1 hi).symm

/-- Registration: `{A}` is `non-empty` and `finite-yielding`. -/
theorem msSingleton_isNonEmpty (I A : TarskiSet.{u}) :
    RELAT_1.isEmptyYielding (msSingleton I A) :=
  (PBOOLE.def13_redef (msSingleton_isManySortedSet I A)).mpr fun _ hi =>
    (def1 hi).symm ▸ singleton_ne_empty _

theorem msSingleton_isFiniteYielding (I A : TarskiSet.{u}) :
    FINSET_1.isFiniteYielding (msSingleton I A) :=
  (finiteYielding_iff_apply (msSingleton_isManySortedSet I A)).mpr fun _ hi =>
    (def1 hi).symm ▸ FINSET_1.singleton_isFinite _

/-- `PZFMISC1:def 2`: pointwise unordered pair `{A, B}` of `ManySortedSet of I`. -/
noncomputable def msPair (I A B : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => TARSKI.upair (FUNCT_1.apply A i) (FUNCT_1.apply B i))

theorem msPair_isManySortedSet (I A B : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (msPair I A B) :=
  PBOOLE.msLambda_isManySortedSet _ _

/-- `PZFMISC1:def 2` characterization. -/
theorem def2 {I A B i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msPair I A B) i = TARSKI.upair (FUNCT_1.apply A i) (FUNCT_1.apply B i) :=
  PBOOLE.msLambda_apply _ hi

theorem def2_uniq {I A B X : TarskiSet.{u}} (hX : PBOOLE.isManySortedSet I X)
    (hspec : ∀ i, i ∈ I → FUNCT_1.apply X i = TARSKI.upair (FUNCT_1.apply A i) (FUNCT_1.apply B i)) :
    X = msPair I A B :=
  PBOOLE.th3 hX (msPair_isManySortedSet I A B) fun i hi => (hspec i hi).trans (def2 hi).symm

/-- Commutativity of `{A, B}`. -/
theorem msPair_comm (I A B : TarskiSet.{u}) : msPair I A B = msPair I B A :=
  PBOOLE.th3 (msPair_isManySortedSet I A B) (msPair_isManySortedSet I B A) fun i hi => by
    rw [def2 hi, def2 hi, TARSKI.upair_comm]

/-- Registration: `{A, B}` is `non-empty` and `finite-yielding`. -/
theorem msPair_isNonEmpty (I A B : TarskiSet.{u}) :
    RELAT_1.isEmptyYielding (msPair I A B) :=
  (PBOOLE.def13_redef (msPair_isManySortedSet I A B)).mpr fun _ hi =>
    (def2 hi).symm ▸ upair_ne_empty _ _

theorem msPair_isFiniteYielding (I A B : TarskiSet.{u}) :
    FINSET_1.isFiniteYielding (msPair I A B) :=
  (finiteYielding_iff_apply (msPair_isManySortedSet I A B)).mpr fun _ hi =>
    (def2 hi).symm ▸ FINSET_1.upair_isFinite _ _

/-! ## Singleton and Pair Theorems (`Th4`–`Th56`) -/

/-- `PZFMISC1:4`: `X = {y} ↔ ∀ x, x ∈ X ↔ x = y`. -/
theorem th4 {I X y : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hy : PBOOLE.isManySortedSet I y) :
    X = msSingleton I y ↔
      ∀ x, PBOOLE.isManySortedSet I x → (PBOOLE.msMem I x X ↔ x = y) := by
  constructor
  · rintro rfl x hx
    constructor
    · intro hmem
      exact PBOOLE.th3 hx hy fun i hi =>
        (TARSKI.def1 _ _).mp ((def1 hi) ▸ hmem i hi)
    · rintro rfl i hi
      rw [def1 hi]; exact (TARSKI.def1 _ _).mpr rfl
  · intro hall
    have hyX : PBOOLE.msMem I y X := (hall y hy).mpr rfl
    refine PBOOLE.th3 hX (msSingleton_isManySortedSet I y) fun i hi => ?_
    rw [def1 hi]
    refine TARSKI.th1 fun a => ?_
    rw [TARSKI.def1]
    constructor
    · intro ha
      let z := PBOOLE.msLambda I (fun j => if j = i then a else FUNCT_1.apply y j)
      have hzX : PBOOLE.msMem I z X := fun j hj => by
        rw [PBOOLE.msLambda_apply _ hj]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl]; exact ha
        · rw [ite_eq_right hji]; exact hyX j hj
      have hzy : z = y := (hall z (PBOOLE.msLambda_isManySortedSet _ _)).mp hzX
      have hzi : FUNCT_1.apply z i = a := by rw [PBOOLE.msLambda_apply _ hi, ite_eq_left rfl]
      exact hzi.symm.trans (congrArg (fun f => FUNCT_1.apply f i) hzy)
    · rintro rfl; exact hyX i hi

/-- `PZFMISC1:5`: `(∀ x, x ∈ X ↔ x = x1 ∨ x = x2) → X = {x1, x2}`. -/
theorem th5 {I X x1 x2 : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hx1 : PBOOLE.isManySortedSet I x1)
    (hx2 : PBOOLE.isManySortedSet I x2)
    (hall : ∀ x, PBOOLE.isManySortedSet I x → (PBOOLE.msMem I x X ↔ x = x1 ∨ x = x2)) :
    X = msPair I x1 x2 := by
  have hx1X : PBOOLE.msMem I x1 X := (hall x1 hx1).mpr (Or.inl rfl)
  have hx2X : PBOOLE.msMem I x2 X := (hall x2 hx2).mpr (Or.inr rfl)
  refine PBOOLE.th3 hX (msPair_isManySortedSet I x1 x2) fun i hi => ?_
  rw [def2 hi]
  refine TARSKI.th1 fun a => ?_
  rw [TARSKI.def2]
  constructor
  · intro ha
    let z := PBOOLE.msLambda I (fun j => if j = i then a else FUNCT_1.apply x1 j)
    have hzX : PBOOLE.msMem I z X := fun j hj => by
      rw [PBOOLE.msLambda_apply _ hj]
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl]; exact ha
      · rw [ite_eq_right hji]; exact hx1X j hj
    have hzi : FUNCT_1.apply z i = a := by rw [PBOOLE.msLambda_apply _ hi, ite_eq_left rfl]
    rcases (hall z (PBOOLE.msLambda_isManySortedSet _ _)).mp hzX with hz1 | hz2
    · exact Or.inl (hzi.symm.trans (congrArg (fun f => FUNCT_1.apply f i) hz1))
    · exact Or.inr (hzi.symm.trans (congrArg (fun f => FUNCT_1.apply f i) hz2))
  · rintro (rfl | rfl)
    · exact hx1X i hi
    · exact hx2X i hi

/-- `PZFMISC1:6`: `X = {x1, x2} → ∀ x, (x = x1 ∨ x = x2) → x ∈ X`. -/
theorem th6 {I X x1 x2 : TarskiSet.{u}} (h : X = msPair I x1 x2) :
    ∀ x, (x = x1 ∨ x = x2) → PBOOLE.msMem I x X := by
  rintro x (rfl | rfl) i hi <;> rw [h, def2 hi]
  · exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  · exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)

/-- `PZFMISC1:7`: `x ∈ {A} → x = A`. -/
theorem th7 {I x A : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hA : PBOOLE.isManySortedSet I A)
    (h : PBOOLE.msMem I x (msSingleton I A)) : x = A :=
  PBOOLE.th3 hx hA fun i hi => (TARSKI.def1 _ _).mp ((def1 hi) ▸ h i hi)

/-- `PZFMISC1:8`: `x ∈ {x}`. -/
theorem th8 (I x : TarskiSet.{u}) : PBOOLE.msMem I x (msSingleton I x) :=
  fun _ hi => (def1 hi).symm ▸ (TARSKI.def1 _ _).mpr rfl

/-- `PZFMISC1:9`: `x = A ∨ x = B → x ∈ {A, B}`. -/
theorem th9 {I x A B : TarskiSet.{u}} (h : x = A ∨ x = B) :
    PBOOLE.msMem I x (msPair I A B) :=
  th6 rfl x h

/-- `PZFMISC1:10`: `{A} ∪ {B} = {A, B}`. -/
theorem th10 (I A B : TarskiSet.{u}) :
    PBOOLE.msUnion I (msSingleton I A) (msSingleton I B) = msPair I A B :=
  PBOOLE.th3 (PBOOLE.msUnion_isManySortedSet _ _ _) (msPair_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.def4 hi, def1 hi, def1 hi, def2 hi]
    exact ENUMSET1.th1.symm

/-- `PZFMISC1:11`: `{x, x} = {x}`. -/
theorem th11 (I x : TarskiSet.{u}) : msPair I x x = msSingleton I x :=
  PBOOLE.th3 (msPair_isManySortedSet I x x) (msSingleton_isManySortedSet I x) fun i hi => by
    rw [def2 hi, def1 hi]
    exact ENUMSET1.th29

/-- `PZFMISC1:12`: `{A} ⊆ {B} → A = B`. -/
theorem th12 {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (h : PBOOLE.msSub I (msSingleton I A) (msSingleton I B)) : A = B :=
  PBOOLE.th3 hA hB fun i hi => by
    have h1 := h i hi; rw [def1 hi, def1 hi] at h1
    exact ZFMISC_1.th3 h1

/-- `PZFMISC1:13`: `{x} = {y} → x = y`. -/
theorem th13 {I x y : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hy : PBOOLE.isManySortedSet I y)
    (h : msSingleton I x = msSingleton I y) : x = y :=
  PBOOLE.th3 hx hy fun i hi => by
    have h1 := congrArg (fun f => FUNCT_1.apply f i) h
    rw [def1 hi, def1 hi] at h1
    exact ZFMISC_1.th3 (h1 ▸ fun _ hz => hz)

/-- `PZFMISC1:14`: `{x} = {A, B} → x = A ∧ x = B`. -/
theorem th14 {I x A B : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hA : PBOOLE.isManySortedSet I A)
    (hB : PBOOLE.isManySortedSet I B)
    (h : msSingleton I x = msPair I A B) : x = A ∧ x = B := by
  constructor
  · exact PBOOLE.th3 hx hA fun i hi => by
      have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [def1 hi, def2 hi] at h1; exact ZFMISC_1.th4 h1
  · exact PBOOLE.th3 hx hB fun i hi => by
      have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [def1 hi, def2 hi] at h1; exact (ZFMISC_1.th4 h1).trans (ZFMISC_1.th5 h1)

/-- `PZFMISC1:15`: `{x} = {A, B} → A = B`. -/
theorem th15 {I x A B : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hA : PBOOLE.isManySortedSet I A)
    (hB : PBOOLE.isManySortedSet I B)
    (h : msSingleton I x = msPair I A B) : A = B := by
  obtain ⟨h1, h2⟩ := th14 hx hA hB h
  exact h1.symm.trans h2

/-- `PZFMISC1:16`: `{x} ⊆ {x, y} ∧ {y} ⊆ {x, y}`. -/
theorem th16 (I x y : TarskiSet.{u}) :
    PBOOLE.msSub I (msSingleton I x) (msPair I x y) ∧
    PBOOLE.msSub I (msSingleton I y) (msPair I x y) :=
  ⟨fun i hi => by rw [def1 hi, def2 hi]; exact ZFMISC_1.th7,
   fun i hi => by rw [def1 hi, def2 hi, TARSKI.upair_comm]; exact ZFMISC_1.th7⟩

/-- `PZFMISC1:17`: `{x} ∪ {y} = {x} ∨ {x} ∪ {y} = {y} → x = y`. -/
theorem th17 {I x y : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hy : PBOOLE.isManySortedSet I y)
    (h : PBOOLE.msUnion I (msSingleton I x) (msSingleton I y) = msSingleton I x ∨
         PBOOLE.msUnion I (msSingleton I x) (msSingleton I y) = msSingleton I y) :
    x = y :=
  PBOOLE.th3 hx hy fun i hi => by
    rcases h with h1 | h1
    · have := congrArg (fun f => FUNCT_1.apply f i) h1
      rw [PBOOLE.def4 hi, def1 hi, def1 hi] at this
      exact ZFMISC_1.th8 this
    · have := congrArg (fun f => FUNCT_1.apply f i) h1
      rw [PBOOLE.def4 hi, def1 hi, def1 hi, XBOOLE_0.union_comm] at this
      exact (ZFMISC_1.th8 this).symm

/-- `PZFMISC1:18`: `{x} ∪ {x, y} = {x, y}`. -/
theorem th18 (I x y : TarskiSet.{u}) :
    PBOOLE.msUnion I (msSingleton I x) (msPair I x y) = msPair I x y :=
  PBOOLE.th3 (PBOOLE.msUnion_isManySortedSet _ _ _) (msPair_isManySortedSet I x y) fun i hi => by
    rw [PBOOLE.def4 hi, def1 hi, def2 hi]; exact ZFMISC_1.th9

/-- `PZFMISC1:19`: `I ≠ ∅ → {x} ∩ {y} = [[0]]I → x ≠ y`. -/
theorem th19 {I x y : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msInter I (msSingleton I x) (msSingleton I y) = PBOOLE.msEmpty I) :
    x ≠ y := by
  rintro rfl
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def5 hi, def1 hi, PBOOLE.th5, XBOOLE_0.inter_idem] at h1
  exact singleton_ne_empty _ h1

/-- `PZFMISC1:20`: `{x} ∩ {y} = {x} ∨ {x} ∩ {y} = {y} → x = y`. -/
theorem th20 {I x y : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hy : PBOOLE.isManySortedSet I y)
    (h : PBOOLE.msInter I (msSingleton I x) (msSingleton I y) = msSingleton I x ∨
         PBOOLE.msInter I (msSingleton I x) (msSingleton I y) = msSingleton I y) :
    x = y :=
  PBOOLE.th3 hx hy fun i hi => by
    rcases h with h1 | h1
    · have := congrArg (fun f => FUNCT_1.apply f i) h1
      rw [PBOOLE.def5 hi, def1 hi, def1 hi] at this
      exact ZFMISC_1.th12 this
    · have := congrArg (fun f => FUNCT_1.apply f i) h1
      rw [PBOOLE.def5 hi, def1 hi, def1 hi, XBOOLE_0.inter_comm] at this
      exact (ZFMISC_1.th12 this).symm

/-- `PZFMISC1:21`: `{x} ∩ {x, y} = {x} ∧ {y} ∩ {x, y} = {y}`. -/
theorem th21 (I x y : TarskiSet.{u}) :
    PBOOLE.msInter I (msSingleton I x) (msPair I x y) = msSingleton I x ∧
    PBOOLE.msInter I (msSingleton I y) (msPair I x y) = msSingleton I y :=
  ⟨PBOOLE.th3 (PBOOLE.msInter_isManySortedSet _ _ _) (msSingleton_isManySortedSet I x) fun i hi => by
     rw [PBOOLE.def5 hi, def1 hi, def2 hi]; exact ZFMISC_1.th13,
   PBOOLE.th3 (PBOOLE.msInter_isManySortedSet _ _ _) (msSingleton_isManySortedSet I y) fun i hi => by
     rw [PBOOLE.def5 hi, def1 hi, def2 hi, TARSKI.upair_comm]; exact ZFMISC_1.th13⟩

/-- `PZFMISC1:22`: `I ≠ ∅ → {x} \ {y} = {x} → x ≠ y`. -/
theorem th22 {I x y : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msDiff I (msSingleton I x) (msSingleton I y) = msSingleton I x) :
    x ≠ y := by
  rintro rfl
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def6 hi, def1 hi, (XBOOLE_1.th37).mpr (fun _ hz => hz)] at h1
  exact singleton_ne_empty _ h1.symm

/-- `PZFMISC1:23`: `{x} \ {y} = [[0]]I → x = y`. -/
theorem th23 {I x y : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hy : PBOOLE.isManySortedSet I y)
    (h : PBOOLE.msDiff I (msSingleton I x) (msSingleton I y) = PBOOLE.msEmpty I) :
    x = y :=
  PBOOLE.th3 hx hy fun i hi => by
    have h1 := congrArg (fun f => FUNCT_1.apply f i) h
    rw [PBOOLE.def6 hi, def1 hi, def1 hi, PBOOLE.th5] at h1
    exact ZFMISC_1.th15 h1

/-- `PZFMISC1:24`: `{x} \ {x, y} = [[0]]I ∧ {y} \ {x, y} = [[0]]I`. -/
theorem th24 (I x y : TarskiSet.{u}) :
    PBOOLE.msDiff I (msSingleton I x) (msPair I x y) = PBOOLE.msEmpty I ∧
    PBOOLE.msDiff I (msSingleton I y) (msPair I x y) = PBOOLE.msEmpty I :=
  ⟨PBOOLE.th3 (PBOOLE.msDiff_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
     rw [PBOOLE.def6 hi, def1 hi, def2 hi, PBOOLE.th5]; exact ZFMISC_1.th16,
   PBOOLE.th3 (PBOOLE.msDiff_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
     rw [PBOOLE.def6 hi, def1 hi, def2 hi, PBOOLE.th5, TARSKI.upair_comm]; exact ZFMISC_1.th16⟩

/-- `PZFMISC1:25`: `{x} ⊆ {y} → {x} = {y}`. -/
theorem th25 {I x y : TarskiSet.{u}}
    (h : PBOOLE.msSub I (msSingleton I x) (msSingleton I y)) :
    msSingleton I x = msSingleton I y :=
  PBOOLE.th3 (msSingleton_isManySortedSet I x) (msSingleton_isManySortedSet I y) fun i hi => by
    have h1 := h i hi; rw [def1 hi, def1 hi] at h1 ⊢
    rw [ZFMISC_1.th3 h1]

/-- `PZFMISC1:26`: `{x, y} ⊆ {A} → x = A ∧ y = A`. -/
theorem th26 {I x y A : TarskiSet.{u}}
    (hx : PBOOLE.isManySortedSet I x) (hy : PBOOLE.isManySortedSet I y)
    (hA : PBOOLE.isManySortedSet I A)
    (h : PBOOLE.msSub I (msPair I x y) (msSingleton I A)) : x = A ∧ y = A :=
  ⟨PBOOLE.th3 hx hA fun i hi => by
     have h1 := h i hi; rw [def2 hi, def1 hi] at h1; exact ZFMISC_1.th20 h1,
   PBOOLE.th3 hy hA fun i hi => by
     have h1 := h i hi; rw [def2 hi, def1 hi, TARSKI.upair_comm] at h1; exact ZFMISC_1.th20 h1⟩

/-- `PZFMISC1:27`: `{x, y} ⊆ {A} → {x, y} = {A}`. -/
theorem th27 {I x y A : TarskiSet.{u}}
    (h : PBOOLE.msSub I (msPair I x y) (msSingleton I A)) :
    msPair I x y = msSingleton I A :=
  PBOOLE.th3 (msPair_isManySortedSet I x y) (msSingleton_isManySortedSet I A) fun i hi => by
    have h1 := h i hi; rw [def2 hi, def1 hi] at h1 ⊢
    exact ZFMISC_1.th21 h1

/-- `PZFMISC1:28`: `bool {x} = {[[0]]I, {x}}`. -/
theorem th28 (I x : TarskiSet.{u}) :
    MBOOLEAN.msBool I (msSingleton I x) = msPair I (PBOOLE.msEmpty I) (msSingleton I x) :=
  PBOOLE.th3 (MBOOLEAN.msBool_isManySortedSet _ _) (msPair_isManySortedSet _ _ _) fun i hi => by
    rw [MBOOLEAN.def1 hi, def1 hi, def2 hi, PBOOLE.th5, def1 hi]
    exact ZFMISC_1.th24

/-- `PZFMISC1:29`: `{A} ⊆ bool A`. -/
theorem th29 (I A : TarskiSet.{u}) :
    PBOOLE.msSub I (msSingleton I A) (MBOOLEAN.msBool I A) :=
  fun i hi => by rw [def1 hi, MBOOLEAN.def1 hi]; exact ZFMISC_1.th68

/-- `PZFMISC1:30`: `union {x} = x`. -/
theorem th30 {I x : TarskiSet.{u}} (hx : PBOOLE.isManySortedSet I x) :
    MBOOLEAN.msUnion I (msSingleton I x) = x :=
  PBOOLE.th3 (MBOOLEAN.msUnion_isManySortedSet _ _) hx fun i hi => by
    rw [MBOOLEAN.def2 hi, def1 hi]; exact ZFMISC_1.th25

/-- `PZFMISC1:31`: `union {{x}, {y}} = {x, y}`. -/
theorem th31 (I x y : TarskiSet.{u}) :
    MBOOLEAN.msUnion I (msPair I (msSingleton I x) (msSingleton I y)) = msPair I x y :=
  PBOOLE.th3 (MBOOLEAN.msUnion_isManySortedSet _ _) (msPair_isManySortedSet I x y) fun i hi => by
    rw [MBOOLEAN.def2 hi, def2 hi, def1 hi, def1 hi, def2 hi]; exact ZFMISC_1.th26

/-- `PZFMISC1:32`: `union {A, B} = A ∪ B`. -/
theorem th32 (I A B : TarskiSet.{u}) :
    MBOOLEAN.msUnion I (msPair I A B) = PBOOLE.msUnion I A B :=
  PBOOLE.th3 (MBOOLEAN.msUnion_isManySortedSet _ _) (PBOOLE.msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [MBOOLEAN.def2 hi, def2 hi, PBOOLE.def4 hi]; exact ZFMISC_1.th75

/-- `PZFMISC1:33`: `{x} ⊆ X ↔ x ∈ X`. -/
theorem th33 (I x X : TarskiSet.{u}) :
    PBOOLE.msSub I (msSingleton I x) X ↔ PBOOLE.msMem I x X := by
  constructor
  · intro h i hi; exact ZFMISC_1.th31.mp ((def1 hi) ▸ h i hi)
  · intro h i hi; rw [def1 hi]; exact ZFMISC_1.th31.mpr (h i hi)

/-- `PZFMISC1:34`: `{x1, x2} ⊆ X ↔ x1 ∈ X ∧ x2 ∈ X`. -/
theorem th34 (I x1 x2 X : TarskiSet.{u}) :
    PBOOLE.msSub I (msPair I x1 x2) X ↔ PBOOLE.msMem I x1 X ∧ PBOOLE.msMem I x2 X := by
  constructor
  · intro h
    exact ⟨fun i hi => (ZFMISC_1.th32.mp ((def2 hi) ▸ h i hi)).1,
           fun i hi => (ZFMISC_1.th32.mp ((def2 hi) ▸ h i hi)).2⟩
  · rintro ⟨h1, h2⟩ i hi; rw [def2 hi]; exact ZFMISC_1.th32.mpr ⟨h1 i hi, h2 i hi⟩

/-- `PZFMISC1:35`: `A = [[0]]I ∨ A = {x1} ∨ A = {x2} ∨ A = {x1, x2} → A ⊆ {x1, x2}`. -/
theorem th35 {I A x1 x2 : TarskiSet.{u}}
    (h : A = PBOOLE.msEmpty I ∨ A = msSingleton I x1 ∨ A = msSingleton I x2 ∨ A = msPair I x1 x2) :
    PBOOLE.msSub I A (msPair I x1 x2) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact fun i hi => by rw [PBOOLE.th5]; exact XBOOLE_1.th2
  · exact (th16 I x1 x2).1
  · exact (th16 I x1 x2).2
  · exact PBOOLE.msSub_refl I _

/-- `PZFMISC1:36`: `x ∈ A ∨ x = B → x ∈ A ∪ {B}`. -/
theorem th36 {I x A B : TarskiSet.{u}} (h : PBOOLE.msMem I x A ∨ x = B) :
    PBOOLE.msMem I x (PBOOLE.msUnion I A (msSingleton I B)) := fun i hi => by
  rw [PBOOLE.def4 hi, def1 hi]
  rcases h with h1 | rfl
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (h1 i hi))
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))

/-- `PZFMISC1:37`: `A ∪ {x} ⊆ B ↔ x ∈ B ∧ A ⊆ B`. -/
theorem th37 (I A x B : TarskiSet.{u}) :
    PBOOLE.msSub I (PBOOLE.msUnion I A (msSingleton I x)) B ↔
      PBOOLE.msMem I x B ∧ PBOOLE.msSub I A B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi a ha => ?_⟩
    · have hsub := h i hi
      rw [PBOOLE.def4 hi, def1 hi] at hsub
      exact hsub _ ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
    · have hsub := h i hi
      rw [PBOOLE.def4 hi] at hsub
      exact hsub a ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ha))
  · rintro ⟨hxB, hAB⟩ i hi a ha
    rw [PBOOLE.def4 hi, def1 hi] at ha
    rcases (XBOOLE_0.def3 _ _ _).mp ha with haA | hax
    · exact hAB i hi a haA
    · rw [(TARSKI.def1 _ _).mp hax]; exact hxB i hi

/-- `PZFMISC1:38`: `{x} ∪ X = X → x ∈ X`. -/
theorem th38 {I x X : TarskiSet.{u}}
    (h : PBOOLE.msUnion I (msSingleton I x) X = X) : PBOOLE.msMem I x X := fun i hi => by
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def4 hi, def1 hi] at h1
  exact ZFMISC_1.th39 (fun _ hz => h1 ▸ hz)

/-- `PZFMISC1:39`: `x ∈ X → {x} ∪ X = X`. -/
theorem th39 {I x X : TarskiSet.{u}} (hX : PBOOLE.isManySortedSet I X)
    (h : PBOOLE.msMem I x X) : PBOOLE.msUnion I (msSingleton I x) X = X :=
  PBOOLE.th3 (PBOOLE.msUnion_isManySortedSet _ _ _) hX fun i hi => by
    rw [PBOOLE.def4 hi, def1 hi]; exact ZFMISC_1.th40 (h i hi)

/-- `PZFMISC1:40`: `{x, y} ∪ A = A ↔ x ∈ A ∧ y ∈ A`. -/
theorem th40 {I x y A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    PBOOLE.msUnion I (msPair I x y) A = A ↔ PBOOLE.msMem I x A ∧ PBOOLE.msMem I y A := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [PBOOLE.def4 hi, def2 hi] at h1
      exact ZFMISC_1.th41 (fun _ hz => h1 ▸ hz)
    · have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [PBOOLE.def4 hi, def2 hi, TARSKI.upair_comm] at h1
      exact ZFMISC_1.th41 (fun _ hz => h1 ▸ hz)
  · rintro ⟨hx, hy⟩
    exact PBOOLE.th3 (PBOOLE.msUnion_isManySortedSet _ _ _) hA fun i hi => by
      rw [PBOOLE.def4 hi, def2 hi]; exact ZFMISC_1.th42 (hx i hi) (hy i hi)

/-- `PZFMISC1:41`: `I ≠ ∅ → {x} ∪ X ≠ [[0]]I`. -/
theorem th41 {I x X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u})) :
    PBOOLE.msUnion I (msSingleton I x) X ≠ PBOOLE.msEmpty I := fun h => by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def4 hi, def1 hi, PBOOLE.th5] at h1
  exact ZFMISC_1.th43 h1

/-- `PZFMISC1:42`: `I ≠ ∅ → {x, y} ∪ X ≠ [[0]]I`. -/
theorem th42 {I x y X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u})) :
    PBOOLE.msUnion I (msPair I x y) X ≠ PBOOLE.msEmpty I := fun h => by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def4 hi, def2 hi, PBOOLE.th5] at h1
  exact ZFMISC_1.th44 h1

/-- `PZFMISC1:43`: `X ∩ {x} = {x} → x ∈ X`. -/
theorem th43 {I X x : TarskiSet.{u}}
    (h : PBOOLE.msInter I X (msSingleton I x) = msSingleton I x) : PBOOLE.msMem I x X := fun i hi => by
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def5 hi, def1 hi] at h1
  exact ZFMISC_1.th45 h1

/-- `PZFMISC1:44`: `x ∈ X → X ∩ {x} = {x}`. -/
theorem th44 {I X x : TarskiSet.{u}} (h : PBOOLE.msMem I x X) :
    PBOOLE.msInter I X (msSingleton I x) = msSingleton I x :=
  PBOOLE.th3 (PBOOLE.msInter_isManySortedSet _ _ _) (msSingleton_isManySortedSet I x) fun i hi => by
    rw [PBOOLE.def5 hi, def1 hi]; exact ZFMISC_1.th46 (h i hi)

/-- `PZFMISC1:45`: `x ∈ X ∧ y ∈ X ↔ {x, y} ∩ X = {x, y}`. -/
theorem th45 (I x y X : TarskiSet.{u}) :
    (PBOOLE.msMem I x X ∧ PBOOLE.msMem I y X) ↔
      PBOOLE.msInter I (msPair I x y) X = msPair I x y := by
  constructor
  · rintro ⟨hx, hy⟩
    exact PBOOLE.th3 (PBOOLE.msInter_isManySortedSet _ _ _) (msPair_isManySortedSet I x y) fun i hi => by
      rw [PBOOLE.def5 hi, def2 hi]; exact ZFMISC_1.th47 (hx i hi) (hy i hi)
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [PBOOLE.def5 hi, def2 hi] at h1; exact ZFMISC_1.th55 h1
    · have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [PBOOLE.def5 hi, def2 hi, TARSKI.upair_comm] at h1; exact ZFMISC_1.th55 h1

/-- `PZFMISC1:46`: `I ≠ ∅ → {x} ∩ X = [[0]]I → ¬ x ∈ X`. -/
theorem th46 {I x X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msInter I (msSingleton I x) X = PBOOLE.msEmpty I) :
    ¬ PBOOLE.msMem I x X := fun hmem => by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def5 hi, def1 hi, PBOOLE.th5] at h1
  exact ZFMISC_1.th48 h1 (hmem i hi)

/-- `PZFMISC1:47`: `I ≠ ∅ → {x, y} ∩ X = [[0]]I → ¬ x ∈ X ∧ ¬ y ∈ X`. -/
theorem th47 {I x y X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msInter I (msPair I x y) X = PBOOLE.msEmpty I) :
    ¬ PBOOLE.msMem I x X ∧ ¬ PBOOLE.msMem I y X := by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def5 hi, def2 hi, PBOOLE.th5] at h1
  exact ⟨fun hx => ZFMISC_1.th49 h1 (hx i hi),
         fun hy => ZFMISC_1.th49 (TARSKI.upair_comm _ _ ▸ h1) (hy i hi)⟩

/-- `PZFMISC1:48`: `y ∈ X \ {x} → y ∈ X`. -/
theorem th48 {I y X x : TarskiSet.{u}}
    (h : PBOOLE.msMem I y (PBOOLE.msDiff I X (msSingleton I x))) :
    PBOOLE.msMem I y X := fun i hi => by
  have h1 := h i hi; rw [PBOOLE.def6 hi, def1 hi] at h1
  exact (ZFMISC_1.th56.mp h1).1

/-- `PZFMISC1:49`: `I ≠ ∅ → y ∈ X \ {x} → y ≠ x`. -/
theorem th49 {I y X x : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msMem I y (PBOOLE.msDiff I X (msSingleton I x))) : y ≠ x := by
  rintro rfl
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := h i hi; rw [PBOOLE.def6 hi, def1 hi] at h1
  exact (ZFMISC_1.th56.mp h1).2 rfl

/-- `PZFMISC1:50`: `I ≠ ∅ → X \ {x} = X → ¬ x ∈ X`. -/
theorem th50 {I X x : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msDiff I X (msSingleton I x) = X) : ¬ PBOOLE.msMem I x X := fun hx => by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def6 hi, def1 hi] at h1
  exact ZFMISC_1.th57.mp h1 (hx i hi)

/-- `PZFMISC1:51`: `I ≠ ∅ → {x} \ X = {x} → ¬ x ∈ X`. -/
theorem th51 {I x X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msDiff I (msSingleton I x) X = msSingleton I x) :
    ¬ PBOOLE.msMem I x X := fun hx => by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def6 hi, def1 hi] at h1
  exact ZFMISC_1.th59.mp h1 (hx i hi)

/-- `PZFMISC1:52`: `{x} \ X = [[0]]I ↔ x ∈ X`. -/
theorem th52 (I x X : TarskiSet.{u}) :
    PBOOLE.msDiff I (msSingleton I x) X = PBOOLE.msEmpty I ↔ PBOOLE.msMem I x X := by
  constructor
  · intro h i hi
    have h1 := congrArg (fun f => FUNCT_1.apply f i) h
    rw [PBOOLE.def6 hi, def1 hi, PBOOLE.th5] at h1
    exact ZFMISC_1.th60.mp h1
  · intro h
    exact PBOOLE.th3 (PBOOLE.msDiff_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
      rw [PBOOLE.def6 hi, def1 hi, PBOOLE.th5]; exact ZFMISC_1.th60.mpr (h i hi)

/-- `PZFMISC1:53`: `I ≠ ∅ → {x, y} \ X = {x} → ¬ x ∈ X`. -/
theorem th53 {I x y X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msDiff I (msPair I x y) X = msSingleton I x) :
    ¬ PBOOLE.msMem I x X := fun hx => by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def6 hi, def2 hi, def1 hi] at h1
  exact (ZFMISC_1.th62.mp h1).1 (hx i hi)

/-- `PZFMISC1:54`: `I ≠ ∅ → {x, y} \ X = {x, y} → ¬ x ∈ X ∧ ¬ y ∈ X`. -/
theorem th54 {I x y X : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (h : PBOOLE.msDiff I (msPair I x y) X = msPair I x y) :
    ¬ PBOOLE.msMem I x X ∧ ¬ PBOOLE.msMem I y X := by
  obtain ⟨i, hi⟩ := exists_mem_of_ne_empty hI
  have h1 := congrArg (fun f => FUNCT_1.apply f i) h
  rw [PBOOLE.def6 hi, def2 hi] at h1
  have h63 := ZFMISC_1.th63.mp h1
  exact ⟨fun hx => h63.1 (hx i hi), fun hy => h63.2 (hy i hi)⟩

/-- `PZFMISC1:55`: `{x, y} \ X = [[0]]I ↔ x ∈ X ∧ y ∈ X`. -/
theorem th55 (I x y X : TarskiSet.{u}) :
    PBOOLE.msDiff I (msPair I x y) X = PBOOLE.msEmpty I ↔
      PBOOLE.msMem I x X ∧ PBOOLE.msMem I y X := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [PBOOLE.def6 hi, def2 hi, PBOOLE.th5] at h1; exact (ZFMISC_1.th64.mp h1).1
    · have h1 := congrArg (fun f => FUNCT_1.apply f i) h
      rw [PBOOLE.def6 hi, def2 hi, PBOOLE.th5] at h1; exact (ZFMISC_1.th64.mp h1).2
  · rintro ⟨hx, hy⟩
    exact PBOOLE.th3 (PBOOLE.msDiff_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
      rw [PBOOLE.def6 hi, def2 hi, PBOOLE.th5]; exact ZFMISC_1.th64.mpr ⟨hx i hi, hy i hi⟩

/-- `PZFMISC1:56`: `X = [[0]]I ∨ X = {x} ∨ X = {y} ∨ X = {x, y} → X \ {x, y} = [[0]]I`. -/
theorem th56 {I X x y : TarskiSet.{u}}
    (h : X = PBOOLE.msEmpty I ∨ X = msSingleton I x ∨ X = msSingleton I y ∨ X = msPair I x y) :
    PBOOLE.msDiff I X (msPair I x y) = PBOOLE.msEmpty I :=
  PBOOLE.th3 (PBOOLE.msDiff_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [PBOOLE.def6 hi, def2 hi, PBOOLE.th5]
    rcases h with rfl | rfl | rfl | rfl
    · rw [PBOOLE.th5]; exact XBOOLE_1.th37.mpr XBOOLE_1.th2
    · rw [def1 hi]; exact ZFMISC_1.th16
    · rw [def1 hi, TARSKI.upair_comm]; exact ZFMISC_1.th16
    · rw [def2 hi]; exact XBOOLE_1.th37.mpr (fun _ hz => hz)

/-! ## Cartesian Products of Many Sorted Sets (`Th57`–`Th80`) -/

/-- `PZFMISC1:57`: `X = [[0]]I ∨ Y = [[0]]I → [|X, Y|] = [[0]]I`. -/
theorem th57 {I X Y : TarskiSet.{u}}
    (h : X = PBOOLE.msEmpty I ∨ Y = PBOOLE.msEmpty I) :
    PBOOLE.msProd I X Y = PBOOLE.msEmpty I :=
  PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [PBOOLE.def16 hi, PBOOLE.th5]
    rcases h with rfl | rfl
    · rw [PBOOLE.th5]; exact ZFMISC_1.th90.mpr (Or.inl rfl)
    · rw [PBOOLE.th5]; exact ZFMISC_1.th90.mpr (Or.inr rfl)

/-- `PZFMISC1:58`: `X non-empty → Y non-empty → [|X, Y|] = [|Y, X|] → X = Y`. -/
theorem th58 {I X Y : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hY : PBOOLE.isManySortedSet I Y)
    (hXne : RELAT_1.isEmptyYielding X) (hYne : RELAT_1.isEmptyYielding Y)
    (h : PBOOLE.msProd I X Y = PBOOLE.msProd I Y X) : X = Y :=
  PBOOLE.th3 hX hY fun i hi => by
    have h1 := congrArg (fun f => FUNCT_1.apply f i) h
    rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at h1
    exact ZFMISC_1.th91 ((PBOOLE.def13_redef hX).mp hXne i hi) ((PBOOLE.def13_redef hY).mp hYne i hi) h1

/-- `PZFMISC1:59`: `[|X, X|] = [|Y, Y|] → X = Y`. -/
theorem th59 {I X Y : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hY : PBOOLE.isManySortedSet I Y)
    (h : PBOOLE.msProd I X X = PBOOLE.msProd I Y Y) : X = Y :=
  PBOOLE.th3 hX hY fun i hi => by
    have h1 := congrArg (fun f => FUNCT_1.apply f i) h
    rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at h1
    exact ZFMISC_1.th92 h1

/-- `PZFMISC1:60`: `Z non-empty → ([|X, Z|] ⊆ [|Y, Z|] ∨ [|Z, X|] ⊆ [|Z, Y|]) → X ⊆ Y`. -/
theorem th60 {I X Y Z : TarskiSet.{u}}
    (hZ : PBOOLE.isManySortedSet I Z) (hZne : RELAT_1.isEmptyYielding Z)
    (h : PBOOLE.msSub I (PBOOLE.msProd I X Z) (PBOOLE.msProd I Y Z) ∨
         PBOOLE.msSub I (PBOOLE.msProd I Z X) (PBOOLE.msProd I Z Y)) :
    PBOOLE.msSub I X Y := fun i hi => by
  have hZi := (PBOOLE.def13_redef hZ).mp hZne i hi
  rcases h with h1 | h1
  · have := h1 i hi; rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at this
    exact ZFMISC_1.th94 hZi (Or.inl this)
  · have := h1 i hi; rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at this
    exact ZFMISC_1.th94 hZi (Or.inr this)

/-- `PZFMISC1:61`: `X ⊆ Y → [|X, Z|] ⊆ [|Y, Z|] ∧ [|Z, X|] ⊆ [|Z, Y|]`. -/
theorem th61 {I X Y Z : TarskiSet.{u}} (h : PBOOLE.msSub I X Y) :
    PBOOLE.msSub I (PBOOLE.msProd I X Z) (PBOOLE.msProd I Y Z) ∧
    PBOOLE.msSub I (PBOOLE.msProd I Z X) (PBOOLE.msProd I Z Y) :=
  ⟨fun i hi => by rw [PBOOLE.def16 hi, PBOOLE.def16 hi]; exact (ZFMISC_1.th95 (h i hi)).1,
   fun i hi => by rw [PBOOLE.def16 hi, PBOOLE.def16 hi]; exact (ZFMISC_1.th95 (h i hi)).2⟩

/-- `PZFMISC1:62`: `x1 ⊆ A ∧ x2 ⊆ B → [|x1, x2|] ⊆ [|A, B|]`. -/
theorem th62 {I x1 x2 A B : TarskiSet.{u}}
    (h1 : PBOOLE.msSub I x1 A) (h2 : PBOOLE.msSub I x2 B) :
    PBOOLE.msSub I (PBOOLE.msProd I x1 x2) (PBOOLE.msProd I A B) :=
  fun i hi => by rw [PBOOLE.def16 hi, PBOOLE.def16 hi]; exact ZFMISC_1.th96 (h1 i hi) (h2 i hi)

/-- `PZFMISC1:63`: `[|X ∪ Y, Z|] = [|X, Z|] ∪ [|Y, Z|] ∧ [|Z, X ∪ Y|] = [|Z, X|] ∪ [|Z, Y|]`. -/
theorem th63 (I X Y Z : TarskiSet.{u}) :
    PBOOLE.msProd I (PBOOLE.msUnion I X Y) Z =
      PBOOLE.msUnion I (PBOOLE.msProd I X Z) (PBOOLE.msProd I Y Z) ∧
    PBOOLE.msProd I Z (PBOOLE.msUnion I X Y) =
      PBOOLE.msUnion I (PBOOLE.msProd I Z X) (PBOOLE.msProd I Z Y) :=
  ⟨PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msUnion_isManySortedSet _ _ _) fun i hi => by
     rw [PBOOLE.def16 hi, PBOOLE.def4 hi, PBOOLE.def4 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
     exact ZFMISC_1.th97.1,
   PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msUnion_isManySortedSet _ _ _) fun i hi => by
     rw [PBOOLE.def16 hi, PBOOLE.def4 hi, PBOOLE.def4 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
     exact ZFMISC_1.th97.2⟩

/-- `PZFMISC1:64`: `[|x1 ∪ x2, A ∪ B|] = [|x1, A|] ∪ [|x1, B|] ∪ [|x2, A|] ∪ [|x2, B|]`. -/
theorem th64 (I x1 x2 A B : TarskiSet.{u}) :
    PBOOLE.msProd I (PBOOLE.msUnion I x1 x2) (PBOOLE.msUnion I A B) =
      PBOOLE.msUnion I
        (PBOOLE.msUnion I
          (PBOOLE.msUnion I (PBOOLE.msProd I x1 A) (PBOOLE.msProd I x1 B))
          (PBOOLE.msProd I x2 A))
        (PBOOLE.msProd I x2 B) :=
  PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [PBOOLE.def16 hi, PBOOLE.def4 hi, PBOOLE.def4 hi, PBOOLE.def4 hi, PBOOLE.def4 hi,
        PBOOLE.def4 hi, PBOOLE.def16 hi, PBOOLE.def16 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
    exact ZFMISC_1.th98

/-- `PZFMISC1:65`: `[|X ∩ Y, Z|] = [|X, Z|] ∩ [|Y, Z|] ∧ [|Z, X ∩ Y|] = [|Z, X|] ∩ [|Z, Y|]`. -/
theorem th65 (I X Y Z : TarskiSet.{u}) :
    PBOOLE.msProd I (PBOOLE.msInter I X Y) Z =
      PBOOLE.msInter I (PBOOLE.msProd I X Z) (PBOOLE.msProd I Y Z) ∧
    PBOOLE.msProd I Z (PBOOLE.msInter I X Y) =
      PBOOLE.msInter I (PBOOLE.msProd I Z X) (PBOOLE.msProd I Z Y) :=
  ⟨PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msInter_isManySortedSet _ _ _) fun i hi => by
     rw [PBOOLE.def16 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
     exact ZFMISC_1.th99.1,
   PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msInter_isManySortedSet _ _ _) fun i hi => by
     rw [PBOOLE.def16 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
     exact ZFMISC_1.th99.2⟩

/-- `PZFMISC1:66`: `[|x1 ∩ x2, A ∩ B|] = [|x1, A|] ∩ [|x2, B|]`. -/
theorem th66 (I x1 x2 A B : TarskiSet.{u}) :
    PBOOLE.msProd I (PBOOLE.msInter I x1 x2) (PBOOLE.msInter I A B) =
      PBOOLE.msInter I (PBOOLE.msProd I x1 A) (PBOOLE.msProd I x2 B) :=
  PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msInter_isManySortedSet _ _ _) fun i hi => by
    rw [PBOOLE.def16 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def5 hi,
        PBOOLE.def16 hi, PBOOLE.def16 hi]
    exact ZFMISC_1.th100

/-- `PZFMISC1:67`: `A ⊆ X ∧ B ⊆ Y → [|A, Y|] ∩ [|X, B|] = [|A, B|]`. -/
theorem th67 {I A X B Y : TarskiSet.{u}}
    (h1 : PBOOLE.msSub I A X) (h2 : PBOOLE.msSub I B Y) :
    PBOOLE.msInter I (PBOOLE.msProd I A Y) (PBOOLE.msProd I X B) = PBOOLE.msProd I A B :=
  PBOOLE.th3 (PBOOLE.msInter_isManySortedSet _ _ _) (PBOOLE.msProd_isManySortedSet _ _ _) fun i hi => by
    rw [PBOOLE.def5 hi, PBOOLE.def16 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
    exact ZFMISC_1.th101 (h1 i hi) (h2 i hi)

/-- `PZFMISC1:68`: `[|X \ Y, Z|] = [|X, Z|] \ [|Y, Z|] ∧ [|Z, X \ Y|] = [|Z, X|] \ [|Z, Y|]`. -/
theorem th68 (I X Y Z : TarskiSet.{u}) :
    PBOOLE.msProd I (PBOOLE.msDiff I X Y) Z =
      PBOOLE.msDiff I (PBOOLE.msProd I X Z) (PBOOLE.msProd I Y Z) ∧
    PBOOLE.msProd I Z (PBOOLE.msDiff I X Y) =
      PBOOLE.msDiff I (PBOOLE.msProd I Z X) (PBOOLE.msProd I Z Y) :=
  ⟨PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msDiff_isManySortedSet _ _ _) fun i hi => by
     rw [PBOOLE.def16 hi, PBOOLE.def6 hi, PBOOLE.def6 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
     exact ZFMISC_1.th102.1,
   PBOOLE.th3 (PBOOLE.msProd_isManySortedSet _ _ _) (PBOOLE.msDiff_isManySortedSet _ _ _) fun i hi => by
     rw [PBOOLE.def16 hi, PBOOLE.def6 hi, PBOOLE.def6 hi, PBOOLE.def16 hi, PBOOLE.def16 hi]
     exact ZFMISC_1.th102.2⟩

/-- `PZFMISC1:69`: `[|x1, x2|] \ [|A, B|] = [|x1 \ A, x2|] ∪ [|x1, x2 \ B|]`. -/
theorem th69 (I x1 x2 A B : TarskiSet.{u}) :
    PBOOLE.msDiff I (PBOOLE.msProd I x1 x2) (PBOOLE.msProd I A B) =
      PBOOLE.msUnion I (PBOOLE.msProd I (PBOOLE.msDiff I x1 A) x2)
                       (PBOOLE.msProd I x1 (PBOOLE.msDiff I x2 B)) :=
  PBOOLE.th3 (PBOOLE.msDiff_isManySortedSet _ _ _) (PBOOLE.msUnion_isManySortedSet _ _ _) fun i hi => by
    rw [PBOOLE.def6 hi, PBOOLE.def4 hi, PBOOLE.def16 hi, PBOOLE.def16 hi,
        PBOOLE.def16 hi, PBOOLE.def16 hi, PBOOLE.def6 hi, PBOOLE.def6 hi]
    exact ZFMISC_1.th103

/-- `PZFMISC1:70`: `x1 ∩ x2 = [[0]]I ∨ A ∩ B = [[0]]I → [|x1, A|] ∩ [|x2, B|] = [[0]]I`. -/
theorem th70 {I x1 x2 A B : TarskiSet.{u}}
    (h : PBOOLE.msInter I x1 x2 = PBOOLE.msEmpty I ∨ PBOOLE.msInter I A B = PBOOLE.msEmpty I) :
    PBOOLE.msInter I (PBOOLE.msProd I x1 A) (PBOOLE.msProd I x2 B) = PBOOLE.msEmpty I :=
  PBOOLE.th3 (PBOOLE.msInter_isManySortedSet _ _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [PBOOLE.def5 hi, PBOOLE.def16 hi, PBOOLE.def16 hi, PBOOLE.th5]
    rcases h with h1 | h1
    · have := congrArg (fun f => FUNCT_1.apply f i) h1
      rw [PBOOLE.def5 hi, PBOOLE.th5] at this
      exact ZFMISC_1.th104 (Or.inl this)
    · have := congrArg (fun f => FUNCT_1.apply f i) h1
      rw [PBOOLE.def5 hi, PBOOLE.th5] at this
      exact ZFMISC_1.th104 (Or.inr this)

/-- `PZFMISC1:71`: `X non-empty → [|{x}, X|] non-empty ∧ [|X, {x}|] non-empty`. -/
theorem th71 {I X x : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hXne : RELAT_1.isEmptyYielding X) :
    RELAT_1.isEmptyYielding (PBOOLE.msProd I (msSingleton I x) X) ∧
    RELAT_1.isEmptyYielding (PBOOLE.msProd I X (msSingleton I x)) := by
  refine ⟨(PBOOLE.def13_redef (PBOOLE.msProd_isManySortedSet _ _ _)).mpr fun i hi => ?_,
          (PBOOLE.def13_redef (PBOOLE.msProd_isManySortedSet _ _ _)).mpr fun i hi => ?_⟩
  · rw [PBOOLE.def16 hi, def1 hi]
    exact (ZFMISC_1.th107 ((PBOOLE.def13_redef hX).mp hXne i hi)).1
  · rw [PBOOLE.def16 hi, def1 hi]
    exact (ZFMISC_1.th107 ((PBOOLE.def13_redef hX).mp hXne i hi)).2

/-- `PZFMISC1:72`: `[|{x, y}, X|] = [|{x}, X|] ∪ [|{y}, X|] ∧ [|X, {x, y}|] = [|X, {x}|] ∪ [|X, {y}|]`. -/
theorem th72 (I x y X : TarskiSet.{u}) :
    PBOOLE.msProd I (msPair I x y) X =
      PBOOLE.msUnion I (PBOOLE.msProd I (msSingleton I x) X) (PBOOLE.msProd I (msSingleton I y) X) ∧
    PBOOLE.msProd I X (msPair I x y) =
      PBOOLE.msUnion I (PBOOLE.msProd I X (msSingleton I x)) (PBOOLE.msProd I X (msSingleton I y)) :=
  ⟨by rw [← th10 I x y]; exact (th63 I (msSingleton I x) (msSingleton I y) X).1,
   by rw [← th10 I x y]; exact (th63 I (msSingleton I x) (msSingleton I y) X).2⟩

/-- `PZFMISC1:73`: `x1 non-empty → A non-empty → [|x1, A|] = [|x2, B|] → x1 = x2 ∧ A = B`. -/
theorem th73 {I x1 A x2 B : TarskiSet.{u}}
    (hx1 : PBOOLE.isManySortedSet I x1) (hA : PBOOLE.isManySortedSet I A)
    (hx2 : PBOOLE.isManySortedSet I x2) (hB : PBOOLE.isManySortedSet I B)
    (hx1ne : RELAT_1.isEmptyYielding x1) (hAne : RELAT_1.isEmptyYielding A)
    (h : PBOOLE.msProd I x1 A = PBOOLE.msProd I x2 B) : x1 = x2 ∧ A = B := by
  have h1 : ∀ i, i ∈ I →
      FUNCT_1.apply x1 i = FUNCT_1.apply x2 i ∧ FUNCT_1.apply A i = FUNCT_1.apply B i := by
    intro i hi
    have hi_eq := congrArg (fun f => FUNCT_1.apply f i) h
    rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at hi_eq
    exact ZFMISC_1.th110 ((PBOOLE.def13_redef hx1).mp hx1ne i hi) ((PBOOLE.def13_redef hA).mp hAne i hi) hi_eq
  exact ⟨PBOOLE.th3 hx1 hx2 fun i hi => (h1 i hi).1,
         PBOOLE.th3 hA hB fun i hi => (h1 i hi).2⟩

/-- `PZFMISC1:74`: `X ⊆ [|X, Y|] ∨ X ⊆ [|Y, X|] → X = [[0]]I`. -/
theorem th74 {I X Y : TarskiSet.{u}} (hX : PBOOLE.isManySortedSet I X)
    (h : PBOOLE.msSub I X (PBOOLE.msProd I X Y) ∨ PBOOLE.msSub I X (PBOOLE.msProd I Y X)) :
    X = PBOOLE.msEmpty I :=
  PBOOLE.th3 hX (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [PBOOLE.th5]
    rcases h with h1 | h1
    · have := h1 i hi; rw [PBOOLE.def16 hi] at this; exact ZFMISC_1.th111 (Or.inl this)
    · have := h1 i hi; rw [PBOOLE.def16 hi] at this; exact ZFMISC_1.th111 (Or.inr this)

/-- `PZFMISC1:75`: `A ∈ [|x, y|] ∧ A ∈ [|X, Y|] → A ∈ [|x ∩ X, y ∩ Y|]`. -/
theorem th75 {I A x y X Y : TarskiSet.{u}}
    (h1 : PBOOLE.msMem I A (PBOOLE.msProd I x y))
    (h2 : PBOOLE.msMem I A (PBOOLE.msProd I X Y)) :
    PBOOLE.msMem I A (PBOOLE.msProd I (PBOOLE.msInter I x X) (PBOOLE.msInter I y Y)) := by
  rw [th66 I x X y Y]
  intro i hi
  rw [PBOOLE.def5 hi]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨h1 i hi, h2 i hi⟩

/-- `PZFMISC1:76`: `[|x, X|] ⊆ [|y, Y|] ∧ [|x, X|] non-empty → x ⊆ y ∧ X ⊆ Y`. -/
theorem th76 {I x X y Y : TarskiSet.{u}}
    (hsub : PBOOLE.msSub I (PBOOLE.msProd I x X) (PBOOLE.msProd I y Y))
    (hne : RELAT_1.isEmptyYielding (PBOOLE.msProd I x X)) :
    PBOOLE.msSub I x y ∧ PBOOLE.msSub I X Y := by
  have h1 : ∀ i, i ∈ I →
      FUNCT_1.apply x i ⊆ FUNCT_1.apply y i ∧ FUNCT_1.apply X i ⊆ FUNCT_1.apply Y i := by
    intro i hi
    have hsi := hsub i hi; rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at hsi
    have hni := (PBOOLE.def13_redef (PBOOLE.msProd_isManySortedSet I x X)).mp hne i hi
    rw [PBOOLE.def16 hi] at hni
    exact ZFMISC_1.th114 hsi hni
  exact ⟨fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2⟩

/-- `PZFMISC1:77`: `A ⊆ X → [|A, A|] ⊆ [|X, X|]`. -/
theorem th77 {I A X : TarskiSet.{u}} (h : PBOOLE.msSub I A X) :
    PBOOLE.msSub I (PBOOLE.msProd I A A) (PBOOLE.msProd I X X) :=
  th62 h h

/-- `PZFMISC1:78`: `X ∩ Y = [[0]]I → [|X, Y|] ∩ [|Y, X|] = [[0]]I`. -/
theorem th78 {I X Y : TarskiSet.{u}}
    (h : PBOOLE.msInter I X Y = PBOOLE.msEmpty I) :
    PBOOLE.msInter I (PBOOLE.msProd I X Y) (PBOOLE.msProd I Y X) = PBOOLE.msEmpty I :=
  th70 (Or.inl h)

/-- `PZFMISC1:79`: `A non-empty → ([|A, B|] ⊆ [|X, Y|] ∨ [|B, A|] ⊆ [|Y, X|]) → B ⊆ Y`. -/
theorem th79 {I A B X Y : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (h : PBOOLE.msSub I (PBOOLE.msProd I A B) (PBOOLE.msProd I X Y) ∨
         PBOOLE.msSub I (PBOOLE.msProd I B A) (PBOOLE.msProd I Y X)) :
    PBOOLE.msSub I B Y := fun i hi => by
  have hAi : ¬ XBOOLE_0.isEmpty (FUNCT_1.apply A i) := fun he =>
    (PBOOLE.def13_redef hA).mp hAne i hi (XBOOLE_0.empty_eq he)
  rcases h with h1 | h1
  · have hsi := h1 i hi; rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at hsi
    exact ZFMISC_1.th115 hAi (Or.inl hsi)
  · have hsi := h1 i hi; rw [PBOOLE.def16 hi, PBOOLE.def16 hi] at hsi
    exact ZFMISC_1.th115 hAi (Or.inr hsi)

/-- `PZFMISC1:80`: `x ⊆ [|A, B|] ∧ y ⊆ [|X, Y|] → x ∪ y ⊆ [|A ∪ X, B ∪ Y|]`. -/
theorem th80 {I x y A B X Y : TarskiSet.{u}}
    (h1 : PBOOLE.msSub I x (PBOOLE.msProd I A B))
    (h2 : PBOOLE.msSub I y (PBOOLE.msProd I X Y)) :
    PBOOLE.msSub I (PBOOLE.msUnion I x y)
      (PBOOLE.msProd I (PBOOLE.msUnion I A X) (PBOOLE.msUnion I B Y)) := fun i hi z hz => by
  rw [PBOOLE.def4 hi] at hz
  rw [PBOOLE.def16 hi, PBOOLE.def4 hi, PBOOLE.def4 hi]
  rcases (XBOOLE_0.def3 _ _ _).mp hz with hzx | hzy
  · have := h1 i hi z hzx; rw [PBOOLE.def16 hi] at this
    exact ZFMISC_1.th96 XBOOLE_1.th7 XBOOLE_1.th7 z this
  · have := h2 i hi z hzy; rw [PBOOLE.def16 hi] at this
    exact ZFMISC_1.th96 (XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th7) (XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th7) z this

/-! ## Transformability Predicate (`Def3`) -/

/-- `PZFMISC1:def 3`: `A is_transformable_to B` means `∀ i ∈ I, B.i = ∅ → A.i = ∅`. -/
def is_transformable_to (I A B : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → FUNCT_1.apply B i = (∅ : TarskiSet.{u}) → FUNCT_1.apply A i = (∅ : TarskiSet.{u})

/-- Reflexivity of `is_transformable_to`. -/
theorem is_transformable_to_refl (I A : TarskiSet.{u}) : is_transformable_to I A A :=
  fun _ _ h => h

end PZFMISC1
