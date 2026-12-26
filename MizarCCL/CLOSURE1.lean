module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCT_6
public import MizarCCL.PBOOLE
public import MizarCCL.MBOOLEAN
public import MizarCCL.PZFMISC1
public import MizarCCL.PRALG_1
public import MizarCCL.MSSUBFAM
public import MizarCCL.STRUCT_0
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3

/-!
# CLOSURE1: On the Many Sorted Closure Operator and the Many Sorted Closure System

Faithful translation of Mizar MML article `CLOSURE1` (`vendor/mml/closure1.miz`,
Artur Kornilowicz, 1996) into standalone Lean 4 `TarskiSet`.
-/

@[expose] public section

namespace CLOSURE1

/-! ## Preliminaries -/

/-- Helper: `X ≠ ∅ → ¬ XBOOLE_0.isEmpty X`. -/
private theorem not_isEmpty_of_ne {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun he => h (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ he, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)

/-- Helper: `apply (doms F) i = dom (apply F i)` for `F : ManySortedFunction of I`. -/
private theorem doms_apply {I F i : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F) (hi : i ∈ I) :
    FUNCT_1.apply (FUNCT_6.doms F) i = RELAT_1.dom (FUNCT_1.apply F i) := by
  have hFi : FUNCT_1.isFunction (FUNCT_1.apply F i) := hF.2 i (hF.1.2.symm ▸ hi)
  have hi_dom : i ∈ RELAT_1.dom F := hF.1.2.symm ▸ hi
  have hmem_rng : FUNCT_1.apply F i ∈ RELAT_1.rng F :=
    (FUNCT_1.def3 hF.1.1.2).mpr ⟨i, hi_dom, rfl⟩
  have hmem_sub : FUNCT_1.apply F i ∈ FUNCT_6.SubFuncs (RELAT_1.rng F) :=
    (FUNCT_6.def1 (RELAT_1.rng F) (FUNCT_1.apply F i)).mpr ⟨hmem_rng, hFi⟩
  have hi_inv : i ∈ RELAT_1.invimage F (FUNCT_6.SubFuncs (RELAT_1.rng F)) :=
    (RELAT_1.th131).mpr ⟨FUNCT_1.apply F i, hmem_rng, (FUNCT_1.th1 hF.1.1.2).mpr ⟨hi_dom, rfl⟩, hmem_sub⟩
  exact (FUNCT_6.def2 F).2 i hi_inv

/-- Helper: updating a `ManySortedSet of I` at `i ∈ I` with `x` yields a `ManySortedSet of I`. -/
private theorem update_isManySortedSet {I K i x : TarskiSet.{u}}
    (hK : PBOOLE.isManySortedSet I K) (hi : i ∈ I) :
    PBOOLE.isManySortedSet I (FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)) :=
  ⟨FUNCT_4.override_isFunction K (FUNCOP_1.mapsTo (TARSKI.singleton i) x), PZFMISC1.th1 hK hi⟩

/-- Helper: value of `K +* (i .--> x)` at `i`. -/
private theorem update_apply_eq (K i x : TarskiSet.{u}) :
    FUNCT_1.apply (FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)) i = x := by
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo (TARSKI.singleton i) x) = TARSKI.singleton i :=
    (FUNCOP_1.th13 (TARSKI.singleton i) x).1
  have hi_dom : i ∈ RELAT_1.dom (FUNCOP_1.mapsTo (TARSKI.singleton i) x) := by
    rw [hdom]; exact (TARSKI.def1 i i).mpr rfl
  rw [FUNCT_4.th13 hi_dom]
  exact FUNCOP_1.th7 ((TARSKI.def1 i i).mpr rfl)

/-- Helper: value of `K +* (i .--> x)` at `j ≠ i`. -/
private theorem update_apply_ne {K i j x : TarskiSet.{u}} (hne : j ≠ i) :
    FUNCT_1.apply (FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)) j =
      FUNCT_1.apply K j := by
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo (TARSKI.singleton i) x) = TARSKI.singleton i :=
    (FUNCOP_1.th13 (TARSKI.singleton i) x).1
  have hj_not : j ∉ RELAT_1.dom (FUNCOP_1.mapsTo (TARSKI.singleton i) x) := by
    rw [hdom]; intro h; exact hne ((TARSKI.def1 i j).mp h)
  exact FUNCT_4.th11 hj_not

/-- Helper: `X ∈ A` for `ManySortedSet` iff `X` is `Element of A` when `A` is non-empty. -/
private theorem isElementOf_iff_msMem {I A X : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hne : RELAT_1.isEmptyYielding A)
    (hX : PBOOLE.isManySortedSet I X) :
    PBOOLE.isElementOf I A X ↔ PBOOLE.msMem I X A := by
  constructor
  · intro h i hi
    have hAi_ne : FUNCT_1.apply A i ≠ (∅ : TarskiSet.{u}) := by
      intro h0
      exact hne ((FUNCT_1.def3 hA.1.2).mpr ⟨i, hA.2.symm ▸ hi, h0.symm⟩)
    exact SUBSET_1.isElement_mem (not_isEmpty_of_ne hAi_ne) (h.2 i hi)
  · intro h
    refine ⟨hX, fun i hi => ?_⟩
    exact SUBSET_1.isElement_of (h i hi)

/-- Separation subset helper `{ t ∈ X | P t }`. -/
noncomputable def sepSet (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem mem_sepSet (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (a : TarskiSet.{u}) :
    a ∈ sepSet X P ↔ a ∈ X ∧ P a :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) a

/-- Scheme `MSSUBSET` (`CLOSURE1:sch 1`): if every `X` has `X ∈ A ↔ X ∈ B ∧ P X`, then `A ⊆ B`. -/
theorem sch_MSSUBSET {I A B : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (_hB : PBOOLE.isManySortedSet I B)
    (h : ∀ X, PBOOLE.isManySortedSet I X → (PBOOLE.msMem I X A ↔ PBOOLE.msMem I X B ∧ P X)) :
    PBOOLE.msSub I A B := by
  obtain ⟨K, hK, hKA⟩ := PBOOLE.th134 hA hAne
  intro i hi x hx
  let X := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  have hX : PBOOLE.isManySortedSet I X := update_isManySortedSet hK hi
  have hXi : FUNCT_1.apply X i = x := update_apply_eq K i x
  have hXA : PBOOLE.msMem I X A := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hXi]; exact hx
    · rw [update_apply_ne hji]; exact hKA j hj
  have hXB : PBOOLE.msMem I X B := ((h X hX).mp hXA).1
  rw [← hXi]
  exact hXB i hi

/-- `CLOSURE1:1` (`Th1`): if `x ⊆ y`, then `{ t ∈ X | y ⊆ t } ⊆ { z ∈ X | x ⊆ z }`. -/
theorem th1 {X x y : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u})) (hxy : x ⊆ y) :
    sepSet X (fun t => y ⊆ t) ⊆ sepSet X (fun z => x ⊆ z) := by
  intro a ha
  have ha' := (mem_sepSet X (fun t => y ⊆ t) a).mp ha
  exact (mem_sepSet X (fun z => x ⊆ z) a).mpr ⟨ha'.1, XBOOLE_1.th1 hxy ha'.2⟩

/-- `CLOSURE1:2`: if `∃ A, A ∈ M`, then `M` is non-empty (has no empty component). -/
theorem th2 {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M)
    (hex : ∃ A, PBOOLE.isManySortedSet I A ∧ PBOOLE.msMem I A M) :
    RELAT_1.isEmptyYielding M := by
  obtain ⟨A, _, hAM⟩ := hex
  intro h0
  obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hM.1.2).mp h0
  rw [hM.2] at hi
  have hmem := hAM i hi
  rw [← heq] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- Registration: `F..A` is a total `I`-defined function (`ManySortedSet of I`). -/
theorem applyFamily_isManySortedSet {I F A : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F) :
    PBOOLE.isManySortedSet I (PRALG_1.applyFamily F A) :=
  (PRALG_1.def18 hF).1

/-- `Lm1` and redefine `F..X -> Element of B`. -/
theorem lm1 {I A B F X : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hX : PBOOLE.isElementOf I A X) :
    PBOOLE.isElementOf I B (PRALG_1.applyFamily F X) := by
  have hFf : PBOOLE.isManySortedFunction I F :=
    ⟨hF.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hF⟩
  refine ⟨(PRALG_1.def18 hFf).1, fun i hi => ?_⟩
  rw [(PRALG_1.def18 hFf).2 i hi]
  have hAi_ne : FUNCT_1.apply A i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; exact hAne ((FUNCT_1.def3 hA.1.2).mpr ⟨i, hA.2.symm ▸ hi, h0.symm⟩)
  have hBi_ne : FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; exact hBne ((FUNCT_1.def3 hB.1.2).mpr ⟨i, hB.2.symm ▸ hi, h0.symm⟩)
  have hXi : FUNCT_1.apply X i ∈ FUNCT_1.apply A i :=
    SUBSET_1.isElement_mem (not_isEmpty_of_ne hAi_ne) (hX.2 i hi)
  exact SUBSET_1.isElement_of (FUNCT_2.th5 (hF.2 i hi) hBi_ne hXi)

/-- `CLOSURE1:3`: if `X ∈ A` and `F : ManySortedFunction of A, B`, then `F..X ∈ B`. -/
theorem th3 {I A B F X : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hX : PBOOLE.isManySortedSet I X)
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hXA : PBOOLE.msMem I X A) :
    PBOOLE.msMem I (PRALG_1.applyFamily F X) B := by
  have hAne : RELAT_1.isEmptyYielding A := th2 hA ⟨X, hX, hXA⟩
  have hXel : PBOOLE.isElementOf I A X := (isElementOf_iff_msMem hA hAne hX).mpr hXA
  exact (isElementOf_iff_msMem hB hBne (applyFamily_isManySortedSet ⟨hF.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hF⟩)).mp
    (lm1 hA hAne hB hBne hF hXel)

/-- `CLOSURE1:4` (`Th4`): for `A ∈ doms G`, `F..(G..A) = (F ** G)..A`. -/
theorem th4 {I F G A : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F)
    (hG : PBOOLE.isManySortedFunction I G)
    (_hA : PBOOLE.isManySortedSet I A)
    (hAdom : PBOOLE.msMem I A (FUNCT_6.doms G)) :
    PRALG_1.applyFamily F (PRALG_1.applyFamily G A) =
      PRALG_1.applyFamily (PBOOLE.msComp F G) A := by
  have h2 := MSUALG_3.th2 hG.1 hF.1
  have hFG_ms : PBOOLE.isManySortedSet I (PBOOLE.msComp F G) :=
    ⟨(PBOOLE.msLambda_isManySortedSet _ _).1, h2.1⟩
  have hFG_fy : FUNCOP_1.isFunctionYielding (PBOOLE.msComp F G) := by
    intro i hi
    rw [hFG_ms.2] at hi
    rw [h2.2 i hi]
    exact FUNCT_1.comp_isFunction (hG.2 i (hG.1.2.symm ▸ hi)) (hF.2 i (hF.1.2.symm ▸ hi))
  have hFG : PBOOLE.isManySortedFunction I (PBOOLE.msComp F G) := ⟨hFG_ms, hFG_fy⟩
  apply PBOOLE.th3 (applyFamily_isManySortedSet hF) (applyFamily_isManySortedSet hFG)
  intro i hi
  rw [(PRALG_1.def18 hF).2 i hi, (PRALG_1.def18 hG).2 i hi, (PRALG_1.def18 hFG).2 i hi, h2.2 i hi]
  have hGi : FUNCT_1.isFunction (FUNCT_1.apply G i) := hG.2 i (hG.1.2.symm ▸ hi)
  have hFi : FUNCT_1.isFunction (FUNCT_1.apply F i) := hF.2 i (hF.1.2.symm ▸ hi)
  have hAi_dom : FUNCT_1.apply A i ∈ RELAT_1.dom (FUNCT_1.apply G i) :=
    doms_apply hG hi ▸ hAdom i hi
  exact (FUNCT_1.th13 hGi.2 hFi.2 hAi_dom).symm

/-- `CLOSURE1:5`: if `F` is `"1-1"`, then `A, B ∈ doms F ∧ F..A = F..B → A = B`. -/
theorem th5 {I F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F)
    (h11 : MSUALG_3.isMSOneToOne F) :
    ∀ A B, PBOOLE.isManySortedSet I A → PBOOLE.isManySortedSet I B →
      PBOOLE.msMem I A (FUNCT_6.doms F) → PBOOLE.msMem I B (FUNCT_6.doms F) →
      PRALG_1.applyFamily F A = PRALG_1.applyFamily F B → A = B := by
  intro A B hA hB hAd hBd heq
  apply PBOOLE.th3 hA hB
  intro i hi
  have hFi11 : FUNCT_1.isOneToOne (FUNCT_1.apply F i) := (MSUALG_3.th1 hF.1).mp h11 i hi
  have hAi : FUNCT_1.apply A i ∈ RELAT_1.dom (FUNCT_1.apply F i) := doms_apply hF hi ▸ hAd i hi
  have hBi : FUNCT_1.apply B i ∈ RELAT_1.dom (FUNCT_1.apply F i) := doms_apply hF hi ▸ hBd i hi
  have hfa : FUNCT_1.apply (FUNCT_1.apply F i) (FUNCT_1.apply A i) =
      FUNCT_1.apply (FUNCT_1.apply F i) (FUNCT_1.apply B i) := by
    rw [← (PRALG_1.def18 hF).2 i hi, ← (PRALG_1.def18 hF).2 i hi, heq]
  exact hFi11 (FUNCT_1.apply A i) (FUNCT_1.apply B i) hAi hBi hfa

/-- `CLOSURE1:6`: converse of `th5`: if `doms F` is non-empty and `F..` is injective on `doms F`, then `F` is `"1-1"`. -/
theorem th6 {I F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F)
    (hne : RELAT_1.isEmptyYielding (FUNCT_6.doms F))
    (hinj : ∀ A B, PBOOLE.isManySortedSet I A → PBOOLE.isManySortedSet I B →
      PBOOLE.msMem I A (FUNCT_6.doms F) → PBOOLE.msMem I B (FUNCT_6.doms F) →
      PRALG_1.applyFamily F A = PRALG_1.applyFamily F B → A = B) :
    MSUALG_3.isMSOneToOne F := by
  have hdoms_ms : PBOOLE.isManySortedSet I (FUNCT_6.doms F) := MSSUBFAM.doms_isManySortedSet hF
  obtain ⟨K, hK, hKdom⟩ := PBOOLE.th134 hdoms_ms hne
  apply (MSUALG_3.th1 hF.1).mpr
  intro i hi x y hx hy hfx
  let A := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  let B := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) y)
  have hA : PBOOLE.isManySortedSet I A := update_isManySortedSet hK hi
  have hB : PBOOLE.isManySortedSet I B := update_isManySortedSet hK hi
  have hAi : FUNCT_1.apply A i = x := update_apply_eq K i x
  have hBi : FUNCT_1.apply B i = y := update_apply_eq K i y
  have hAdom : PBOOLE.msMem I A (FUNCT_6.doms F) := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hAi, doms_apply hF hi]; exact hx
    · rw [update_apply_ne hji]; exact hKdom j hj
  have hBdom : PBOOLE.msMem I B (FUNCT_6.doms F) := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hBi, doms_apply hF hi]; exact hy
    · rw [update_apply_ne hji]; exact hKdom j hj
  have hFAFB : PRALG_1.applyFamily F A = PRALG_1.applyFamily F B := by
    apply PBOOLE.th3 (applyFamily_isManySortedSet hF) (applyFamily_isManySortedSet hF)
    intro j hj
    rw [(PRALG_1.def18 hF).2 j hj, (PRALG_1.def18 hF).2 j hj]
    by_cases hji : j = i
    · subst hji; rw [hAi, hBi]; exact hfx
    · rw [update_apply_ne hji, update_apply_ne hji]
  have hAB : A = B := hinj A B hA hB hAdom hBdom hFAFB
  rw [← hAi, ← hBi, hAB]

/-- `CLOSURE1:7` (`Th7`): extensionality for `ManySortedFunction of A, B` via `F..M = G..M`. -/
theorem th7 {I A B F G : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (_hB : PBOOLE.isManySortedSet I B) (_hBne : RELAT_1.isEmptyYielding B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hG : PBOOLE.isManySortedFunctionOf I A B G)
    (heq : ∀ M, PBOOLE.isManySortedSet I M → PBOOLE.msMem I M A →
      PRALG_1.applyFamily F M = PRALG_1.applyFamily G M) :
    F = G := by
  have hFf : PBOOLE.isManySortedFunction I F :=
    ⟨hF.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hF⟩
  have hGf : PBOOLE.isManySortedFunction I G :=
    ⟨hG.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hG⟩
  obtain ⟨K, hK, hKA⟩ := PBOOLE.th134 hA hAne
  apply PBOOLE.th3 hF.1 hG.1
  intro i hi
  apply FUNCT_2.th12 (hF.2 i hi) (hG.2 i hi)
  intro x hx
  let X := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  have hX : PBOOLE.isManySortedSet I X := update_isManySortedSet hK hi
  have hXi : FUNCT_1.apply X i = x := update_apply_eq K i x
  have hXA : PBOOLE.msMem I X A := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hXi]; exact hx
    · rw [update_apply_ne hji]; exact hKA j hj
  have hFXGX := heq X hX hXA
  rw [← hXi, ← (PRALG_1.def18 hFf).2 i hi, ← (PRALG_1.def18 hGf).2 i hi, hFXGX]

/-- Registration: there exists an `empty-yielding finite-yielding Element of bool M`. -/
theorem exists_empty_finite_elem_bool (I M : TarskiSet.{u}) :
    ∃ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X ∧
      RELAT_1.isEmptyYieldingSet X ∧ FINSET_1.isFiniteYielding X := by
  refine ⟨PBOOLE.msEmpty I, ?_, (MSSUBFAM.msEmpty_isEmptyYielding_finiteYielding I).1,
    (MSSUBFAM.msEmpty_isEmptyYielding_finiteYielding I).2⟩
  refine ⟨PBOOLE.msEmpty_isManySortedSet I, fun i hi => ?_⟩
  rw [MBOOLEAN.def1 hi, PBOOLE.th5]
  exact SUBSET_1.isElement_of ((ZFMISC_1.def1 (FUNCT_1.apply M i) (∅ : TarskiSet.{u})).mpr XBOOLE_1.th2)

/-! ## Properties of Many Sorted Closure Operators -/

/-- `CLOSURE1:mode MSSetOp of M`: `ManySortedFunction of bool M, bool M`. -/
def isMSSetOp (I M O : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedFunctionOf I (MBOOLEAN.msBool I M) (MBOOLEAN.msBool I M) O

/-- Redefine `O..X -> Element of bool M`. -/
theorem msSetOp_apply_elem {I M O X : TarskiSet.{u}}
    (hO : isMSSetOp I M O) (hX : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X) :
    PBOOLE.isElementOf I (MBOOLEAN.msBool I M) (PRALG_1.applyFamily O X) :=
  lm1 (MBOOLEAN.msBool_isManySortedSet I M) (MSSUBFAM.msBool_isMSSubsetFamily I M).2
    (MBOOLEAN.msBool_isManySortedSet I M) (MSSUBFAM.msBool_isMSSubsetFamily I M).2 hO hX

/-- Helper: `X` is `Element of bool M` iff `X` is `ManySortedSet of I` and `X ⊆ M`. -/
theorem elem_bool_iff_msSub {I M X : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) :
    PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X ↔ PBOOLE.msSub I X M := by
  rw [isElementOf_iff_msMem (MBOOLEAN.msBool_isManySortedSet I M)
    (MSSUBFAM.msBool_isMSSubsetFamily I M).2 hX]
  exact ((MBOOLEAN.th1 (MBOOLEAN.msBool_isManySortedSet I M)).mp rfl) X hX

/-- `CLOSURE1:def 1` (`Def1`): `IT is reflexive`. -/
def isReflexive (I M IT : TarskiSet.{u}) : Prop :=
  ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
    PBOOLE.msSub I X (PRALG_1.applyFamily IT X)

/-- `CLOSURE1:def 2` (`Def2`): `IT is monotonic`. -/
def isMonotonic (I M IT : TarskiSet.{u}) : Prop :=
  ∀ X Y, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
    PBOOLE.isElementOf I (MBOOLEAN.msBool I M) Y →
    PBOOLE.msSub I X Y →
    PBOOLE.msSub I (PRALG_1.applyFamily IT X) (PRALG_1.applyFamily IT Y)

/-- `CLOSURE1:def 3` (`Def3`): `IT is idempotent`. -/
def isIdempotent (I M IT : TarskiSet.{u}) : Prop :=
  ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
    PRALG_1.applyFamily IT X = PRALG_1.applyFamily IT (PRALG_1.applyFamily IT X)

/-- `CLOSURE1:def 4` (`Def4`): `IT is topological`. -/
def isTopological (I M IT : TarskiSet.{u}) : Prop :=
  ∀ X Y, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
    PBOOLE.isElementOf I (MBOOLEAN.msBool I M) Y →
    PRALG_1.applyFamily IT (PBOOLE.msUnion I X Y) =
      PBOOLE.msUnion I (PRALG_1.applyFamily IT X) (PRALG_1.applyFamily IT Y)

/-- `CLOSURE1:8` (`Th8`): `X = (id M)..X`. -/
theorem th8 {I M X : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M)
    (hX : PBOOLE.isElementOf I M X) :
    X = PRALG_1.applyFamily (MSUALG_3.msId I M) X := by
  have hid := MSUALG_3.msId_isMSFunOf I hM
  have hidf : PBOOLE.isManySortedFunction I (MSUALG_3.msId I M) :=
    ⟨hid.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hid⟩
  apply PBOOLE.th3 hX.1 (applyFamily_isManySortedSet hidf)
  intro i hi
  rw [(PRALG_1.def18 hidf).2 i hi, MSUALG_3.def1 hi]
  have hMi_ne : FUNCT_1.apply M i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; exact hMne ((FUNCT_1.def3 hM.1.2).mpr ⟨i, hM.2.symm ▸ hi, h0.symm⟩)
  have hXi : FUNCT_1.apply X i ∈ FUNCT_1.apply M i :=
    SUBSET_1.isElement_mem (not_isEmpty_of_ne hMi_ne) (hX.2 i hi)
  exact (FUNCT_1.th18 hXi).symm

/-- `CLOSURE1:9` (`Th9`): if `X ⊆ Y`, then `(id M)..X ⊆ (id M)..Y`. -/
theorem th9 {I M X Y : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M)
    (hX : PBOOLE.isElementOf I M X) (hY : PBOOLE.isElementOf I M Y)
    (hXY : PBOOLE.msSub I X Y) :
    PBOOLE.msSub I (PRALG_1.applyFamily (MSUALG_3.msId I M) X)
      (PRALG_1.applyFamily (MSUALG_3.msId I M) Y) := by
  rw [← th8 hM hMne hX, ← th8 hM hMne hY]
  exact hXY

/-- `CLOSURE1:10` (`Th10`): if `X ∪ Y` is `Element of M`, then `(id M)..(X ∪ Y) = (id M)..X ∪ (id M)..Y`. -/
theorem th10 {I M X Y : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M)
    (hX : PBOOLE.isElementOf I M X) (hY : PBOOLE.isElementOf I M Y)
    (hXY : PBOOLE.isElementOf I M (PBOOLE.msUnion I X Y)) :
    PRALG_1.applyFamily (MSUALG_3.msId I M) (PBOOLE.msUnion I X Y) =
      PBOOLE.msUnion I (PRALG_1.applyFamily (MSUALG_3.msId I M) X)
        (PRALG_1.applyFamily (MSUALG_3.msId I M) Y) := by
  rw [← th8 hM hMne hXY, ← th8 hM hMne hX, ← th8 hM hMne hY]

/-- `CLOSURE1:11`: finitary property of `id (bool M)`. -/
theorem th11 {I M X i x : TarskiSet.{u}}
    (hX : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X)
    (hi : i ∈ I) (hx : x ∈ FUNCT_1.apply (PRALG_1.applyFamily (MSUALG_3.msId I (MBOOLEAN.msBool I M)) X) i) :
    ∃ Y, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) Y ∧ FINSET_1.isFiniteYielding Y ∧
      PBOOLE.msSub I Y X ∧
      x ∈ FUNCT_1.apply (PRALG_1.applyFamily (MSUALG_3.msId I (MBOOLEAN.msBool I M)) Y) i := by
  have hbM := MBOOLEAN.msBool_isManySortedSet I M
  have hbMne := (MSSUBFAM.msBool_isMSSubsetFamily I M).2
  rw [← th8 hbM hbMne hX] at hx
  let Y := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) (TARSKI.singleton x))
  have hY : PBOOLE.isManySortedSet I Y := update_isManySortedSet (PBOOLE.msEmpty_isManySortedSet I) hi
  have hYi : FUNCT_1.apply Y i = TARSKI.singleton x := update_apply_eq (PBOOLE.msEmpty I) i (TARSKI.singleton x)
  have hYX : PBOOLE.msSub I Y X := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hYi]
      intro a ha
      rw [(TARSKI.def1 x a).mp ha]; exact hx
    · rw [update_apply_ne hji, PBOOLE.th5]
      exact XBOOLE_1.th2
  have hYel : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) Y := by
    rw [elem_bool_iff_msSub hY]
    exact PBOOLE.th13 hYX ((elem_bool_iff_msSub hX.1).mp hX)
  have hYfin : FINSET_1.isFiniteYielding Y := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hY.1.2).mp hz
    rw [hY.2] at hj
    by_cases hji : j = i
    · subst hji; rw [hYi]; exact FINSET_1.singleton_isFinite x
    · rw [update_apply_ne hji, PBOOLE.th5]
      exact FINSET_1.empty_isFinite
  refine ⟨Y, hYel, hYfin, hYX, ?_⟩
  rw [← th8 hbM hbMne hYel, hYi]
  exact (TARSKI.def1 x x).mpr rfl

/-- `CLOSURE1:12`: `id (bool A)` is a reflexive `MSSetOp of A`. -/
theorem th12 (I A : TarskiSet.{u}) :
    isMSSetOp I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) ∧
    isReflexive I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) := by
  have hbA := MBOOLEAN.msBool_isManySortedSet I A
  have hbAne := (MSSUBFAM.msBool_isMSSubsetFamily I A).2
  refine ⟨MSUALG_3.msId_isMSFunOf I hbA, fun X hX => ?_⟩
  rw [← th8 hbA hbAne hX]
  exact PBOOLE.msSub_refl I X

/-- `CLOSURE1:13`: `id (bool A)` is a monotonic `MSSetOp of A`. -/
theorem th13 (I A : TarskiSet.{u}) :
    isMSSetOp I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) ∧
    isMonotonic I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) := by
  have hbA := MBOOLEAN.msBool_isManySortedSet I A
  have hbAne := (MSSUBFAM.msBool_isMSSubsetFamily I A).2
  exact ⟨MSUALG_3.msId_isMSFunOf I hbA, fun X Y hX hY hXY => th9 hbA hbAne hX hY hXY⟩

/-- `CLOSURE1:14`: `id (bool A)` is an idempotent `MSSetOp of A`. -/
theorem th14 (I A : TarskiSet.{u}) :
    isMSSetOp I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) ∧
    isIdempotent I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) := by
  have hbA := MBOOLEAN.msBool_isManySortedSet I A
  have hbAne := (MSSUBFAM.msBool_isMSSubsetFamily I A).2
  refine ⟨MSUALG_3.msId_isMSFunOf I hbA, fun X hX => ?_⟩
  rw [← th8 hbA hbAne hX, ← th8 hbA hbAne hX]

/-- `CLOSURE1:15`: `id (bool A)` is a topological `MSSetOp of A`. -/
theorem th15 (I A : TarskiSet.{u}) :
    isMSSetOp I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) ∧
    isTopological I A (MSUALG_3.msId I (MBOOLEAN.msBool I A)) := by
  have hbA := MBOOLEAN.msBool_isManySortedSet I A
  have hbAne := (MSSUBFAM.msBool_isMSSubsetFamily I A).2
  refine ⟨MSUALG_3.msId_isMSFunOf I hbA, fun X Y hX hY => ?_⟩
  have hXY : PBOOLE.isElementOf I (MBOOLEAN.msBool I A) (PBOOLE.msUnion I X Y) := by
    rw [elem_bool_iff_msSub (PBOOLE.msUnion_isManySortedSet I X Y)]
    exact PBOOLE.th16 ((elem_bool_iff_msSub hX.1).mp hX) ((elem_bool_iff_msSub hY.1).mp hY)
  exact th10 hbA hbAne hX hY hXY

/-- Registration: there exists a `reflexive monotonic idempotent topological MSSetOp of M`. -/
theorem exists_all_attrs_MSSetOp (I M : TarskiSet.{u}) :
    ∃ O, isMSSetOp I M O ∧ isReflexive I M O ∧ isMonotonic I M O ∧
      isIdempotent I M O ∧ isTopological I M O :=
  ⟨MSUALG_3.msId I (MBOOLEAN.msBool I M),
    (th12 I M).1, (th12 I M).2, (th13 I M).2, (th14 I M).2, (th15 I M).2⟩

/-- `CLOSURE1:16`: if `E = M` and `P` is reflexive, then `E = P..E`. -/
theorem th16 {I M P E : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hE : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) E)
    (hEM : E = M) (hrefl : isReflexive I M P) :
    E = PRALG_1.applyFamily P E := by
  have hPE := msSetOp_apply_elem hP hE
  have h1 : PBOOLE.msSub I E (PRALG_1.applyFamily P E) := hrefl E hE
  have h2 : PBOOLE.msSub I (PRALG_1.applyFamily P E) E := by
    have h2' := (elem_bool_iff_msSub hPE.1).mp hPE
    rwa [← hEM] at h2'
  exact PBOOLE.th146 hE.1 hPE.1 h1 h2

/-- `CLOSURE1:17`: if `P` is reflexive and `P..X ⊆ X` for all `X`, then `P` is idempotent. -/
theorem th17 {I M P : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hrefl : isReflexive I M P)
    (hsub : ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
      PBOOLE.msSub I (PRALG_1.applyFamily P X) X) :
    isIdempotent I M P := by
  intro X hX
  have hPX := msSetOp_apply_elem hP hX
  have hPPX := msSetOp_apply_elem hP hPX
  exact PBOOLE.th146 hPX.1 hPPX.1 (hrefl (PRALG_1.applyFamily P X) hPX)
    (hsub (PRALG_1.applyFamily P X) hPX)

/-- `CLOSURE1:18`: if `P` is monotonic, then `P..(E ∩ T) ⊆ P..E ∩ P..T`. -/
theorem th18 {I M P E T : TarskiSet.{u}}
    (hE : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) E)
    (hT : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) T)
    (hmono : isMonotonic I M P) :
    PBOOLE.msSub I (PRALG_1.applyFamily P (PBOOLE.msInter I E T))
      (PBOOLE.msInter I (PRALG_1.applyFamily P E) (PRALG_1.applyFamily P T)) := by
  have hET : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) (PBOOLE.msInter I E T) := by
    rw [elem_bool_iff_msSub (PBOOLE.msInter_isManySortedSet I E T)]
    exact PBOOLE.th13 (PBOOLE.th15 (I := I) (X := E) (Y := T)) ((elem_bool_iff_msSub hE.1).mp hE)
  have h1 := hmono (PBOOLE.msInter I E T) E hET hE (PBOOLE.th15 (I := I) (X := E) (Y := T))
  have h2 := hmono (PBOOLE.msInter I E T) T hET hT
    (PBOOLE.msInter_comm I E T ▸ PBOOLE.th15 (I := I) (X := T) (Y := E))
  exact PBOOLE.th17 h1 h2

/-- Registration: `topological → monotonic` for `MSSetOp of M`. -/
theorem topological_isMonotonic {I M P : TarskiSet.{u}}
    (htop : isTopological I M P) : isMonotonic I M P := by
  intro X Y hX hY hXY
  have hU : PBOOLE.msUnion I X Y = Y := PBOOLE.th22 hY.1 hXY
  have h1 : PRALG_1.applyFamily P Y =
      PBOOLE.msUnion I (PRALG_1.applyFamily P X) (PRALG_1.applyFamily P Y) := by
    have h := htop X Y hX hY
    rwa [hU] at h
  rw [h1]
  exact PBOOLE.th14 (I := I) (X := PRALG_1.applyFamily P X) (Y := PRALG_1.applyFamily P Y)

/-- `CLOSURE1:19`: if `P` is topological, then `P..E \ P..T ⊆ P..(E \ T)`. -/
theorem th19 {I M P E T : TarskiSet.{u}}
    (hE : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) E)
    (hT : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) T)
    (htop : isTopological I M P) :
    PBOOLE.msSub I (PBOOLE.msDiff I (PRALG_1.applyFamily P E) (PRALG_1.applyFamily P T))
      (PRALG_1.applyFamily P (PBOOLE.msDiff I E T)) := by
  have hET : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) (PBOOLE.msDiff I E T) := by
    rw [elem_bool_iff_msSub (PBOOLE.msDiff_isManySortedSet I E T)]
    intro i hi x hx
    rw [PBOOLE.def6 hi] at hx
    exact (elem_bool_iff_msSub hE.1).mp hE i hi x ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hU : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) (PBOOLE.msUnion I (PBOOLE.msDiff I E T) T) := by
    rw [elem_bool_iff_msSub (PBOOLE.msUnion_isManySortedSet I _ _)]
    exact PBOOLE.th16 ((elem_bool_iff_msSub hET.1).mp hET) ((elem_bool_iff_msSub hT.1).mp hT)
  have hsub : PBOOLE.msSub I E (PBOOLE.msUnion I (PBOOLE.msDiff I E T) T) := by
    intro i hi x hx
    rw [PBOOLE.def4 hi, PBOOLE.def6 hi]
    exact (XBOOLE_0.def3 _ _ x).mpr (by
      by_cases hxt : x ∈ FUNCT_1.apply T i
      · exact Or.inr hxt
      · exact Or.inl ((XBOOLE_0.def5 _ _ x).mpr ⟨hx, hxt⟩))
  have hmono := topological_isMonotonic htop E _ hE hU hsub
  rw [htop (PBOOLE.msDiff I E T) T hET hT] at hmono
  intro i hi x hx
  rw [PBOOLE.def6 hi] at hx
  have hx' := (XBOOLE_0.def5 _ _ x).mp hx
  have hmem := hmono i hi x hx'.1
  rw [PBOOLE.def4 hi] at hmem
  rcases (XBOOLE_0.def3 _ _ x).mp hmem with h1 | h2
  · exact h1
  · exact absurd h2 hx'.2

/-- Redefine `P ** R -> MSSetOp of M`. -/
theorem msComp_isMSSetOp {I M P R : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hR : isMSSetOp I M R) :
    isMSSetOp I M (PBOOLE.msComp P R) := by
  have hbM := MBOOLEAN.msBool_isManySortedSet I M
  have hbMne := (MSSUBFAM.msBool_isMSSubsetFamily I M).2
  have hne : ∀ i, i ∈ I → FUNCT_1.apply (MBOOLEAN.msBool I M) i ≠ (∅ : TarskiSet.{u}) :=
    fun i hi h0 => hbMne ((FUNCT_1.def3 hbM.1.2).mpr ⟨i, hbM.2.symm ▸ hi, h0.symm⟩)
  exact MSUALG_3.msComp_isMSFunOf hR hP hne hne

/-- Helper: `X ∈ doms R` when `R : MSSetOp of M` and `X : Element of bool M`. -/
private theorem elem_mem_doms_msSetOp {I M R X : TarskiSet.{u}}
    (hR : isMSSetOp I M R) (hX : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X) :
    PBOOLE.msMem I X (FUNCT_6.doms R) := by
  have hbM := MBOOLEAN.msBool_isManySortedSet I M
  have hbMne := (MSSUBFAM.msBool_isMSSubsetFamily I M).2
  have hRf : PBOOLE.isManySortedFunction I R := ⟨hR.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hR⟩
  have hXmem : PBOOLE.msMem I X (MBOOLEAN.msBool I M) :=
    (isElementOf_iff_msMem hbM hbMne hX.1).mp hX
  intro i hi
  have hRi := hR.2 i hi
  have hbi_ne : FUNCT_1.apply (MBOOLEAN.msBool I M) i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; exact hbMne ((FUNCT_1.def3 hbM.1.2).mpr ⟨i, hbM.2.symm ▸ hi, h0.symm⟩)
  have hdom_Ri : RELAT_1.dom (FUNCT_1.apply R i) = FUNCT_1.apply (MBOOLEAN.msBool I M) i :=
    FUNCT_2.functionOf_dom_eq' hRi (fun h => (hbi_ne h).elim)
  rw [doms_apply hRf hi, hdom_Ri]
  exact hXmem i hi

/-- `CLOSURE1:20`: composition of reflexive `MSSetOp`s is reflexive. -/
theorem th20 {I M P R : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hR : isMSSetOp I M R)
    (hPr : isReflexive I M P) (hRr : isReflexive I M R) :
    isReflexive I M (PBOOLE.msComp P R) := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  have hRf : PBOOLE.isManySortedFunction I R := ⟨hR.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hR⟩
  intro X hX
  rw [← th4 hPf hRf hX.1 (elem_mem_doms_msSetOp hR hX)]
  exact PBOOLE.th13 (hRr X hX) (hPr (PRALG_1.applyFamily R X) (msSetOp_apply_elem hR hX))

/-- `CLOSURE1:21`: composition of monotonic `MSSetOp`s is monotonic. -/
theorem th21 {I M P R : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hR : isMSSetOp I M R)
    (hPm : isMonotonic I M P) (hRm : isMonotonic I M R) :
    isMonotonic I M (PBOOLE.msComp P R) := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  have hRf : PBOOLE.isManySortedFunction I R := ⟨hR.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hR⟩
  intro X Y hX hY hXY
  rw [← th4 hPf hRf hX.1 (elem_mem_doms_msSetOp hR hX),
      ← th4 hPf hRf hY.1 (elem_mem_doms_msSetOp hR hY)]
  exact hPm _ _ (msSetOp_apply_elem hR hX) (msSetOp_apply_elem hR hY) (hRm X Y hX hY hXY)

/-- `CLOSURE1:22`: commuting idempotent `MSSetOp`s compose to an idempotent `MSSetOp`. -/
theorem th22 {I M P R : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hR : isMSSetOp I M R)
    (hPi : isIdempotent I M P) (hRi : isIdempotent I M R)
    (hcomm : PBOOLE.msComp P R = PBOOLE.msComp R P) :
    isIdempotent I M (PBOOLE.msComp P R) := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  have hRf : PBOOLE.isManySortedFunction I R := ⟨hR.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hR⟩
  have hPR : isMSSetOp I M (PBOOLE.msComp P R) := msComp_isMSSetOp hP hR
  intro X hX
  have hRX := msSetOp_apply_elem hR hX
  have hPRX := msSetOp_apply_elem hPR hX
  rw [← th4 hPf hRf hPRX.1 (elem_mem_doms_msSetOp hR hPRX)]
  rw [← th4 hPf hRf hX.1 (elem_mem_doms_msSetOp hR hX)]
  have h1 : PRALG_1.applyFamily R (PRALG_1.applyFamily P (PRALG_1.applyFamily R X)) =
      PRALG_1.applyFamily P (PRALG_1.applyFamily R (PRALG_1.applyFamily R X)) := by
    rw [th4 hRf hPf hRX.1 (elem_mem_doms_msSetOp hP hRX), ← hcomm,
        ← th4 hPf hRf hRX.1 (elem_mem_doms_msSetOp hR hRX)]
  rw [h1, ← hRi X hX, ← hPi (PRALG_1.applyFamily R X) hRX]

/-- `CLOSURE1:23`: composition of topological `MSSetOp`s is topological. -/
theorem th23 {I M P R : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hR : isMSSetOp I M R)
    (hPt : isTopological I M P) (hRt : isTopological I M R) :
    isTopological I M (PBOOLE.msComp P R) := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  have hRf : PBOOLE.isManySortedFunction I R := ⟨hR.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hR⟩
  intro X Y hX hY
  have hXY : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) (PBOOLE.msUnion I X Y) := by
    rw [elem_bool_iff_msSub (PBOOLE.msUnion_isManySortedSet I X Y)]
    exact PBOOLE.th16 ((elem_bool_iff_msSub hX.1).mp hX) ((elem_bool_iff_msSub hY.1).mp hY)
  rw [← th4 hPf hRf hXY.1 (elem_mem_doms_msSetOp hR hXY),
      ← th4 hPf hRf hX.1 (elem_mem_doms_msSetOp hR hX),
      ← th4 hPf hRf hY.1 (elem_mem_doms_msSetOp hR hY),
      hRt X Y hX hY, hPt _ _ (msSetOp_apply_elem hR hX) (msSetOp_apply_elem hR hY)]

/-- `Lm2`: for `i ∈ I` and `x : Element of bool (M.i)`, updating `[[0]]I` at `i` with `x`
    gives an `Element of bool M`. -/
theorem lm2 {I M i x : TarskiSet.{u}}
    (hi : i ∈ I) (hx : SUBSET_1.isElement x (ZFMISC_1.bool (FUNCT_1.apply M i))) :
    PBOOLE.isElementOf I (MBOOLEAN.msBool I M)
      (FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) x)) := by
  have h0 := PBOOLE.msEmpty_isManySortedSet I
  have hX : PBOOLE.isManySortedSet I
      (FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) x)) :=
    update_isManySortedSet h0 hi
  refine ⟨hX, fun j hj => ?_⟩
  rw [MBOOLEAN.def1 hj]
  by_cases hji : j = i
  · subst hji; rw [update_apply_eq]; exact hx
  · rw [update_apply_ne hji, PBOOLE.th5]
    exact SUBSET_1.isElement_of ((ZFMISC_1.def1 _ _).mpr XBOOLE_1.th2)

/-- `CLOSURE1:24` (`Th24`): componentwise reflexivity. -/
theorem th24 {I M P i f : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hPr : isReflexive I M P)
    (hi : i ∈ I) (hf : f = FUNCT_1.apply P i) :
    ∀ x, SUBSET_1.isElement x (ZFMISC_1.bool (FUNCT_1.apply M i)) → x ⊆ FUNCT_1.apply f x := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  intro x hx
  let X := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  have hX := lm2 hi hx
  have hXi : FUNCT_1.apply X i = x := update_apply_eq (PBOOLE.msEmpty I) i x
  have h := hPr X hX i hi
  rw [(PRALG_1.def18 hPf).2 i hi, hXi, ← hf] at h
  exact h

/-- `CLOSURE1:25` (`Th25`): componentwise monotonicity. -/
theorem th25 {I M P i f : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hPm : isMonotonic I M P)
    (hi : i ∈ I) (hf : f = FUNCT_1.apply P i) :
    ∀ x y, SUBSET_1.isElement x (ZFMISC_1.bool (FUNCT_1.apply M i)) →
      SUBSET_1.isElement y (ZFMISC_1.bool (FUNCT_1.apply M i)) →
      x ⊆ y → FUNCT_1.apply f x ⊆ FUNCT_1.apply f y := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  intro x y hx hy hxy
  let X := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  let Y := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) y)
  have hX := lm2 hi hx
  have hY := lm2 hi hy
  have hXi : FUNCT_1.apply X i = x := update_apply_eq (PBOOLE.msEmpty I) i x
  have hYi : FUNCT_1.apply Y i = y := update_apply_eq (PBOOLE.msEmpty I) i y
  have hXY : PBOOLE.msSub I X Y := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hXi, hYi]; exact hxy
    · rw [update_apply_ne hji, update_apply_ne hji]
  have h := hPm X Y hX hY hXY i hi
  rw [(PRALG_1.def18 hPf).2 i hi, (PRALG_1.def18 hPf).2 i hi, hXi, hYi, ← hf] at h
  exact h

/-- `CLOSURE1:26` (`Th26`): componentwise idempotence. -/
theorem th26 {I M P i f : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hPi : isIdempotent I M P)
    (hi : i ∈ I) (hf : f = FUNCT_1.apply P i) :
    ∀ x, SUBSET_1.isElement x (ZFMISC_1.bool (FUNCT_1.apply M i)) →
      FUNCT_1.apply f x = FUNCT_1.apply f (FUNCT_1.apply f x) := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  intro x hx
  let X := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  have hX := lm2 hi hx
  have hXi : FUNCT_1.apply X i = x := update_apply_eq (PBOOLE.msEmpty I) i x
  have h := congrArg (fun g => FUNCT_1.apply g i) (hPi X hX)
  rw [(PRALG_1.def18 hPf).2 i hi, (PRALG_1.def18 hPf).2 i hi,
      (PRALG_1.def18 hPf).2 i hi, hXi, ← hf] at h
  exact h

/-- `CLOSURE1:27`: componentwise topological property. -/
theorem th27 {I M P i f : TarskiSet.{u}}
    (hP : isMSSetOp I M P) (hPt : isTopological I M P)
    (hi : i ∈ I) (hf : f = FUNCT_1.apply P i) :
    ∀ x y, SUBSET_1.isElement x (ZFMISC_1.bool (FUNCT_1.apply M i)) →
      SUBSET_1.isElement y (ZFMISC_1.bool (FUNCT_1.apply M i)) →
      FUNCT_1.apply f (XBOOLE_0.unionSet x y) = XBOOLE_0.unionSet (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have hPf : PBOOLE.isManySortedFunction I P := ⟨hP.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hP⟩
  intro x y hx hy
  let X := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
  let Y := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.mapsTo (TARSKI.singleton i) y)
  have hX := lm2 hi hx
  have hY := lm2 hi hy
  have hXi : FUNCT_1.apply X i = x := update_apply_eq (PBOOLE.msEmpty I) i x
  have hYi : FUNCT_1.apply Y i = y := update_apply_eq (PBOOLE.msEmpty I) i y
  have h := congrArg (fun g => FUNCT_1.apply g i) (hPt X Y hX hY)
  rw [(PRALG_1.def18 hPf).2 i hi, PBOOLE.def4 hi, PBOOLE.def4 hi,
      (PRALG_1.def18 hPf).2 i hi, (PRALG_1.def18 hPf).2 i hi, hXi, hYi, ← hf] at h
  exact h


/-! ## On the Many Sorted Closure Operator -/

/-- `CLOSURE1:struct MSClosureStr over S`: a `many-sorted over S` structure equipped with
    a `Family : MSSubsetFamily of Sorts`. -/
structure MSClosureStr (S : STRUCT_0.OneSorted.{u}) extends MSUALG_1.ManySorted S where
  Family : TarskiSet.{u}
  Family_isMSSubsetFamily : MSSUBFAM.isMSSubsetFamily S.carrier Sorts Family

/-- `CLOSURE1:def 5` (`Def5`): `IT is additive`. -/
def isAdditive {S : STRUCT_0.OneSorted.{u}} (IT : MSClosureStr S) : Prop :=
  MSSUBFAM.isAdditive S.carrier IT.Family

/-- `CLOSURE1:def 6` (`Def6`): `IT is absolutely-additive`. -/
def isAbsolutelyAdditive {S : STRUCT_0.OneSorted.{u}} (IT : MSClosureStr S) : Prop :=
  MSSUBFAM.isAbsolutelyAdditive S.carrier IT.Sorts IT.Family

/-- `CLOSURE1:def 7` (`Def7`): `IT is multiplicative`. -/
def isMultiplicative {S : STRUCT_0.OneSorted.{u}} (IT : MSClosureStr S) : Prop :=
  MSSUBFAM.isMultiplicative S.carrier IT.Family

/-- `CLOSURE1:def 8` (`Def8`): `IT is absolutely-multiplicative`. -/
def isAbsolutelyMultiplicative {S : STRUCT_0.OneSorted.{u}} (IT : MSClosureStr S) : Prop :=
  MSSUBFAM.isAbsolutelyMultiplicative S.carrier IT.Sorts IT.Family

/-- `CLOSURE1:def 9` (`Def9`): `IT is properly-upper-bound`. -/
def isProperlyUpperBound {S : STRUCT_0.OneSorted.{u}} (IT : MSClosureStr S) : Prop :=
  MSSUBFAM.isProperlyUpperBound S.carrier IT.Sorts IT.Family

/-- `CLOSURE1:def 10` (`Def10`): `IT is properly-lower-bound`. -/
def isProperlyLowerBound {S : STRUCT_0.OneSorted.{u}} (IT : MSClosureStr S) : Prop :=
  MSSUBFAM.isProperlyLowerBound S.carrier IT.Family

/-- `CLOSURE1:def 11`: `MSFull MS = MSClosureStr (# the Sorts of MS, bool the Sorts of MS #)`. -/
noncomputable def MSFull {S : STRUCT_0.OneSorted.{u}} (MS : MSUALG_1.ManySorted S) :
    MSClosureStr S where
  toManySorted := MS
  Family := MBOOLEAN.msBool S.carrier MS.Sorts
  Family_isMSSubsetFamily := (MSSUBFAM.msBool_isMSSubsetFamily S.carrier MS.Sorts).1

/-- Registration: `MSFull MS` has all 6 closure-structure attributes. -/
theorem MSFull_all_attrs {S : STRUCT_0.OneSorted.{u}} (MS : MSUALG_1.ManySorted S) :
    isAdditive (MSFull MS) ∧ isAbsolutelyAdditive (MSFull MS) ∧
    isMultiplicative (MSFull MS) ∧ isAbsolutelyMultiplicative (MSFull MS) ∧
    isProperlyUpperBound (MSFull MS) ∧ isProperlyLowerBound (MSFull MS) := by
  have h := MSSUBFAM.msBool_all_attrs S.carrier MS.Sorts
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Registration: `MSFull MS` is `non-empty` when `MS` is `non-empty`. -/
theorem MSFull_isNonEmpty {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S}
    (hne : MSUALG_1.isNonEmpty MS) :
    MSUALG_1.isNonEmpty (MSFull MS).toManySorted := hne

/-- Registration: existence of a non-empty `MSClosureStr over S` with all 6 attributes. -/
theorem exists_all_attrs_MSClosureStr (S : STRUCT_0.OneSorted.{u}) :
    ∃ CS : MSClosureStr S, MSUALG_1.isNonEmpty CS.toManySorted ∧
      isAdditive CS ∧ isAbsolutelyAdditive CS ∧ isMultiplicative CS ∧
      isAbsolutelyMultiplicative CS ∧ isProperlyUpperBound CS ∧ isProperlyLowerBound CS := by
  obtain ⟨MS, hne⟩ := MSUALG_1.exists_nonEmpty_ManySorted S
  exact ⟨MSFull MS, MSFull_isNonEmpty hne, MSFull_all_attrs MS⟩

/-- Registrations: `the Family of CS` inherits each attribute from `CS`. -/
theorem family_isAdditive {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAdditive CS) : MSSUBFAM.isAdditive S.carrier CS.Family := h

theorem family_isAbsolutelyAdditive {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAbsolutelyAdditive CS) : MSSUBFAM.isAbsolutelyAdditive S.carrier CS.Sorts CS.Family := h

theorem family_isMultiplicative {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isMultiplicative CS) : MSSUBFAM.isMultiplicative S.carrier CS.Family := h

theorem family_isAbsolutelyMultiplicative {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAbsolutelyMultiplicative CS) :
    MSSUBFAM.isAbsolutelyMultiplicative S.carrier CS.Sorts CS.Family := h

theorem family_isProperlyUpperBound {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isProperlyUpperBound CS) : MSSUBFAM.isProperlyUpperBound S.carrier CS.Sorts CS.Family := h

theorem family_isProperlyLowerBound {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isProperlyLowerBound CS) : MSSUBFAM.isProperlyLowerBound S.carrier CS.Family := h

/-- Registrations: `MSClosureStr (# M, F #)` inherits non-empty and each attribute from `M`/`F`. -/
theorem mk_isNonEmpty {S : STRUCT_0.OneSorted.{u}} {M F : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet S.carrier M) (hne : RELAT_1.isEmptyYielding M)
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier M F) :
    MSUALG_1.isNonEmpty (MSClosureStr.mk ⟨M, hM⟩ F hF).toManySorted := hne

theorem mk_isAdditive {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S} {F : TarskiSet.{u}}
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier MS.Sorts F)
    (ha : MSSUBFAM.isAdditive S.carrier F) :
    isAdditive (MSClosureStr.mk MS F hF) := ha

theorem mk_isAbsolutelyAdditive {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S} {F : TarskiSet.{u}}
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier MS.Sorts F)
    (ha : MSSUBFAM.isAbsolutelyAdditive S.carrier MS.Sorts F) :
    isAbsolutelyAdditive (MSClosureStr.mk MS F hF) := ha

theorem mk_isMultiplicative {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S} {F : TarskiSet.{u}}
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier MS.Sorts F)
    (hm : MSSUBFAM.isMultiplicative S.carrier F) :
    isMultiplicative (MSClosureStr.mk MS F hF) := hm

theorem mk_isAbsolutelyMultiplicative {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S} {F : TarskiSet.{u}}
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier MS.Sorts F)
    (hm : MSSUBFAM.isAbsolutelyMultiplicative S.carrier MS.Sorts F) :
    isAbsolutelyMultiplicative (MSClosureStr.mk MS F hF) := hm

theorem mk_isProperlyUpperBound {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S} {F : TarskiSet.{u}}
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier MS.Sorts F)
    (hu : MSSUBFAM.isProperlyUpperBound S.carrier MS.Sorts F) :
    isProperlyUpperBound (MSClosureStr.mk MS F hF) := hu

theorem mk_isProperlyLowerBound {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S} {F : TarskiSet.{u}}
    (hF : MSSUBFAM.isMSSubsetFamily S.carrier MS.Sorts F)
    (hl : MSSUBFAM.isProperlyLowerBound S.carrier F) :
    isProperlyLowerBound (MSClosureStr.mk MS F hF) := hl

/-- Conditional cluster registrations on `MSClosureStr over S`. -/
theorem absolutelyAdditive_isAdditive {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAbsolutelyAdditive CS) : isAdditive CS :=
  MSSUBFAM.absolutelyAdditive_isAdditive CS.Family_isMSSubsetFamily h

theorem absolutelyMultiplicative_isMultiplicative {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAbsolutelyMultiplicative CS) : isMultiplicative CS :=
  MSSUBFAM.absolutelyMultiplicative_isMultiplicative CS.Family_isMSSubsetFamily h

theorem absolutelyMultiplicative_isProperlyUpperBound {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAbsolutelyMultiplicative CS) : isProperlyUpperBound CS :=
  MSSUBFAM.absolutelyMultiplicative_isProperlyUpperBound CS.sorts_ms h

theorem absolutelyAdditive_isProperlyLowerBound {S : STRUCT_0.OneSorted.{u}} {CS : MSClosureStr S}
    (h : isAbsolutelyAdditive CS) : isProperlyLowerBound CS :=
  MSSUBFAM.absolutelyAdditive_isProperlyLowerBound h

/-- `CLOSURE1:mode MSClosureSystem of S`: `absolutely-multiplicative MSClosureStr over S`. -/
def isMSClosureSystem {S : STRUCT_0.OneSorted.{u}} (CS : MSClosureStr S) : Prop :=
  isAbsolutelyMultiplicative CS

/-- `CLOSURE1:mode MSClosureOperator of M`: `reflexive monotonic idempotent MSSetOp of M`. -/
def isMSClosureOperator (I M O : TarskiSet.{u}) : Prop :=
  isMSSetOp I M O ∧ isReflexive I M O ∧ isMonotonic I M O ∧ isIdempotent I M O

/-- `CLOSURE1:def 12` (`Def12`): `MSFixPoints F`, the many-sorted subset of fixed points of `F`. -/
noncomputable def MSFixPoints (I M F : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i =>
    sepSet (FUNCT_1.apply M i) (fun x =>
      ∃ f, FUNCT_1.isFunction f ∧ f = FUNCT_1.apply F i ∧
        x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = x))

theorem MSFixPoints_isManySortedSubset {I M F : TarskiSet.{u}} :
    PBOOLE.isManySortedSubset I M (MSFixPoints I M F) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet I _, fun i hi x hx => ?_⟩
  unfold MSFixPoints at hx
  rw [PBOOLE.msLambda_apply _ hi] at hx
  exact ((mem_sepSet _ _ x).mp hx).1

theorem def12 {I M F i x : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I M M F) (hi : i ∈ I) :
    x ∈ FUNCT_1.apply (MSFixPoints I M F) i ↔
      ∃ f, FUNCT_1.isFunction f ∧ f = FUNCT_1.apply F i ∧
        x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = x := by
  unfold MSFixPoints
  rw [PBOOLE.msLambda_apply _ hi, mem_sepSet]
  constructor
  · exact fun h => h.2
  · rintro ⟨f, hf, hfeq, hxdom, hfx⟩
    refine ⟨?_, f, hf, hfeq, hxdom, hfx⟩
    have hFi := hF.2 i hi
    have hdom_sub : RELAT_1.dom (FUNCT_1.apply F i) ⊆ FUNCT_1.apply M i :=
      FUNCT_2.functionOf_dom_sub hFi
    exact hdom_sub x (hfeq ▸ hxdom)

/-- Registration: if `M` is `empty-yielding`, then `MSFixPoints F` is `empty-yielding`. -/
theorem MSFixPoints_emptyYielding {I M F : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMe : RELAT_1.isEmptyYieldingSet M) :
    RELAT_1.isEmptyYieldingSet (MSFixPoints I M F) := by
  intro y hy
  have hfp := MSFixPoints_isManySortedSubset (I := I) (M := M) (F := F)
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfp.1.1.2).mp hy
  rw [hfp.1.2] at hi
  have hsub := hfp.2 i hi
  have hMi_empty : FUNCT_1.apply M i = (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) _).mp
      (hMe (FUNCT_1.apply M i) ((FUNCT_1.def3 hM.1.2).mpr ⟨i, hM.2.symm ▸ hi, rfl⟩))
  rw [hMi_empty] at hsub
  exact (TARSKI.def1 (∅ : TarskiSet.{u}) _).mpr (XBOOLE_1.th3 hsub)

/-- `CLOSURE1:28` (`Th28`): `A ∈ M ∧ F..A = A ↔ A ∈ MSFixPoints F`. -/
theorem th28 {I M F A : TarskiSet.{u}}
    (_hM : PBOOLE.isManySortedSet I M) (hA : PBOOLE.isManySortedSet I A)
    (hF : PBOOLE.isManySortedFunctionOf I M M F) :
    (PBOOLE.msMem I A M ∧ PRALG_1.applyFamily F A = A) ↔
      PBOOLE.msMem I A (MSFixPoints I M F) := by
  have hFf : PBOOLE.isManySortedFunction I F := ⟨hF.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hF⟩
  constructor
  · rintro ⟨hAM, hFA⟩ i hi
    rw [def12 hF hi]
    have hFi := hF.2 i hi
    have hMi_ne : FUNCT_1.apply M i ≠ (∅ : TarskiSet.{u}) := by
      intro h0
      have := hAM i hi
      rw [h0] at this
      exact (XBOOLE_0.empty_iff _).mp this
    have hdom : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply M i :=
      FUNCT_2.functionOf_dom_eq' hFi (fun h => (hMi_ne h).elim)
    refine ⟨FUNCT_1.apply F i, FUNCT_2.functionOf_isFunction hFi, rfl, hdom.symm ▸ hAM i hi, ?_⟩
    rw [← (PRALG_1.def18 hFf).2 i hi, hFA]
  · intro hAfp
    have hAM : PBOOLE.msMem I A M := fun i hi =>
      (MSFixPoints_isManySortedSubset (I := I) (M := M) (F := F)).2 i hi _ (hAfp i hi)
    refine ⟨hAM, ?_⟩
    apply PBOOLE.th3 (applyFamily_isManySortedSet hFf) hA
    intro i hi
    rw [(PRALG_1.def18 hFf).2 i hi]
    obtain ⟨f, _, rfl, _, hfx⟩ := (def12 hF hi).mp (hAfp i hi)
    exact hfx

/-- `CLOSURE1:29`: `MSFixPoints (id A) = A`. -/
theorem th29 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    MSFixPoints I A (MSUALG_3.msId I A) = A := by
  have hid := MSUALG_3.msId_isMSFunOf I hA
  apply PBOOLE.th3 (MSFixPoints_isManySortedSubset (I := I) (M := A) (F := MSUALG_3.msId I A)).1 hA
  intro i hi
  apply TARSKI.extensionality; intro x
  rw [def12 hid hi, MSUALG_3.def1 hi]
  constructor
  · rintro ⟨f, _, rfl, hxdom, _⟩
    exact RELAT_1.id_dom (FUNCT_1.apply A i) ▸ hxdom
  · intro hx
    exact ⟨RELAT_1.id (FUNCT_1.apply A i), FUNCT_1.id_isFunction (FUNCT_1.apply A i), rfl,
      (RELAT_1.id_dom (FUNCT_1.apply A i)).symm ▸ hx, FUNCT_1.th18 hx⟩

/-- `CLOSURE1:30` (`Th30`): for a reflexive monotonic `MSSetOp J` of `A`,
    `MSClosureStr (# A, MSFixPoints J #)` is an `MSClosureSystem of S`. -/
theorem th30 {S : STRUCT_0.OneSorted.{u}} {A J D : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet S.carrier A)
    (hJ : isMSSetOp S.carrier A J)
    (hJr : isReflexive S.carrier A J) (hJm : isMonotonic S.carrier A J)
    (hD : MSSUBFAM.isMSSubsetFamily S.carrier A D)
    (hDeq : D = MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier A) J) :
    isMSClosureSystem (MSClosureStr.mk ⟨A, hA⟩ D hD) := by
  have hbA := MBOOLEAN.msBool_isManySortedSet S.carrier A
  have hbAne := (MSSUBFAM.msBool_isMSSubsetFamily S.carrier A).2
  intro F hF hFD
  change PBOOLE.msMem S.carrier (MSSUBFAM.msMeet S.carrier A F) D
  rw [hDeq]
  have hmeet_sub : PBOOLE.isManySortedSubset S.carrier A (MSSUBFAM.msMeet S.carrier A F) :=
    MSSUBFAM.msMeet_isManySortedSubset hF
  have hmeet_el : PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier A) (MSSUBFAM.msMeet S.carrier A F) :=
    (elem_bool_iff_msSub hmeet_sub.1).mpr hmeet_sub.2
  have hmeet_mem : PBOOLE.msMem S.carrier (MSSUBFAM.msMeet S.carrier A F) (MBOOLEAN.msBool S.carrier A) :=
    (isElementOf_iff_msMem hbA hbAne hmeet_sub.1).mp hmeet_el
  apply (th28 hbA hmeet_sub.1 hJ).mp
  refine ⟨hmeet_mem, ?_⟩
  have hJmeet := msSetOp_apply_elem hJ hmeet_el
  have h1 : PBOOLE.msSub S.carrier (MSSUBFAM.msMeet S.carrier A F)
      (PRALG_1.applyFamily J (MSSUBFAM.msMeet S.carrier A F)) := hJr _ hmeet_el
  have h2 : PBOOLE.msSub S.carrier (PRALG_1.applyFamily J (MSSUBFAM.msMeet S.carrier A F))
      (MSSUBFAM.msMeet S.carrier A F) := by
    intro i hi x hx
    rw [MSSUBFAM.def1 hi]
    by_cases hFi_empty : FUNCT_1.apply F i = (∅ : TarskiSet.{u})
    · rw [hFi_empty, SETFAM_1.def9_empty]
      exact (elem_bool_iff_msSub hJmeet.1).mp hJmeet i hi x hx
    · rw [SETFAM_1.def9 hFi_empty]
      apply (SETFAM_1.def1 hFi_empty).mpr
      intro Y hY
      have hY_in_D : Y ∈ FUNCT_1.apply D i := hFD i hi Y hY
      rw [hDeq] at hY_in_D
      obtain ⟨f, _, hfeq, _, hfy⟩ := (def12 hJ hi).mp hY_in_D
      have hY_el : SUBSET_1.isElement Y (ZFMISC_1.bool (FUNCT_1.apply A i)) :=
        SUBSET_1.isElement_of (MBOOLEAN.def1 hi ▸ hD.2 i hi Y (hFD i hi Y hY))
      have hmeet_el_i : SUBSET_1.isElement (FUNCT_1.apply (MSSUBFAM.msMeet S.carrier A F) i)
          (ZFMISC_1.bool (FUNCT_1.apply A i)) :=
        MBOOLEAN.def1 hi ▸ hmeet_el.2 i hi
      have hsub_i : FUNCT_1.apply (MSSUBFAM.msMeet S.carrier A F) i ⊆ Y := by
        intro z hz
        rw [MSSUBFAM.def1 hi, SETFAM_1.def9 hFi_empty] at hz
        exact (SETFAM_1.def1 hFi_empty).mp hz Y hY
      have hmono_i := th25 hJ hJm hi hfeq _ _ hmeet_el_i hY_el hsub_i
      have hJf : PBOOLE.isManySortedFunction S.carrier J :=
        ⟨hJ.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hJ⟩
      rw [(PRALG_1.def18 hJf).2 i hi, ← hfeq] at hx
      rw [← hfy]
      exact hmono_i x hx
  exact (PBOOLE.th146 hmeet_sub.1 hJmeet.1 h1 h2).symm

/-- `CLOSURE1:31` (`Th31`): for a properly-upper-bound `MSSubsetFamily D` of `M` and `X : Element of bool M`,
    there exists a non-empty `MSSubsetFamily SF` of `M` with `Y ∈ SF ↔ Y ∈ D ∧ X ⊆ Y`. -/
theorem th31 {I M D X : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDu : MSSUBFAM.isProperlyUpperBound I M D)
    (hX : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X) :
    ∃ SF, MSSUBFAM.isMSSubsetFamily I M SF ∧ RELAT_1.isEmptyYielding SF ∧
      ∀ Y, PBOOLE.isManySortedSet I Y →
        (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y) := by
  let SF := PBOOLE.msLambda I (fun i =>
    sepSet (FUNCT_1.apply D i) (fun z => FUNCT_1.apply X i ⊆ z))
  have hSF_ms : PBOOLE.isManySortedSet I SF := PBOOLE.msLambda_isManySortedSet I _
  have hSF_fam : MSSUBFAM.isMSSubsetFamily I M SF := by
    refine ⟨hSF_ms, fun i hi z hz => ?_⟩
    rw [PBOOLE.msLambda_apply _ hi, mem_sepSet] at hz
    exact hD.2 i hi z hz.1
  have hM_in_SF : PBOOLE.msMem I M SF := by
    intro i hi
    rw [PBOOLE.msLambda_apply _ hi, mem_sepSet]
    exact ⟨hDu i hi, (elem_bool_iff_msSub hX.1).mp hX i hi⟩
  have hSF_ne : RELAT_1.isEmptyYielding SF := th2 hSF_ms ⟨M, hM, hM_in_SF⟩
  refine ⟨SF, hSF_fam, hSF_ne, fun Y _hY => ?_⟩
  constructor
  · intro hYSF
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h := hYSF i hi; rw [PBOOLE.msLambda_apply _ hi, mem_sepSet] at h; exact h.1
    · have h := hYSF i hi; rw [PBOOLE.msLambda_apply _ hi, mem_sepSet] at h; exact h.2
  · rintro ⟨hYD, hXY⟩ i hi
    rw [PBOOLE.msLambda_apply _ hi, mem_sepSet]
    exact ⟨hYD i hi, hXY i hi⟩

/-- `CLOSURE1:32` (`Th32`): componentwise characterization of `SF` from `Th31`. -/
theorem th32 {I M D X SF i Di : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDu : MSSUBFAM.isProperlyUpperBound I M D)
    (_hX : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X)
    (hSF : MSSUBFAM.isMSSubsetFamily I M SF)
    (hSF_ne : RELAT_1.isEmptyYielding SF)
    (hSF_spec : ∀ Y, PBOOLE.isManySortedSet I Y →
      (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y))
    (hi : i ∈ I) (_hDi_ne : Di ≠ (∅ : TarskiSet.{u})) (hDi : Di = FUNCT_1.apply D i) :
    FUNCT_1.apply SF i = sepSet Di (fun z => FUNCT_1.apply X i ⊆ z) := by
  have hD_ne : RELAT_1.isEmptyYielding D := th2 hD.1 ⟨M, hM, hDu⟩
  obtain ⟨K, hK, hKSF⟩ := PBOOLE.th134 hSF.1 hSF_ne
  have hK_D_X := (hSF_spec K hK).mp hKSF
  apply TARSKI.extensionality; intro z
  rw [mem_sepSet, hDi]
  constructor
  · intro hz
    let Y := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) z)
    have hY : PBOOLE.isManySortedSet I Y := update_isManySortedSet hK hi
    have hYi : FUNCT_1.apply Y i = z := update_apply_eq K i z
    have hYSF : PBOOLE.msMem I Y SF := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [hYi]; exact hz
      · rw [update_apply_ne hji]; exact hKSF j hj
    have hY_DX := (hSF_spec Y hY).mp hYSF
    exact ⟨hYi ▸ hY_DX.1 i hi, hYi ▸ hY_DX.2 i hi⟩
  · rintro ⟨hzD, hXz⟩
    let Y := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) z)
    have hY : PBOOLE.isManySortedSet I Y := update_isManySortedSet hK hi
    have hYi : FUNCT_1.apply Y i = z := update_apply_eq K i z
    have hYD : PBOOLE.msMem I Y D := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [hYi]; exact hzD
      · rw [update_apply_ne hji]; exact hK_D_X.1 j hj
    have hXY : PBOOLE.msSub I X Y := by
      intro j hj
      by_cases hji : j = i
      · subst hji; rw [hYi]; exact hXz
      · rw [update_apply_ne hji]; exact hK_D_X.2 j hj
    have hYSF := (hSF_spec Y hY).mpr ⟨hYD, hXY⟩
    exact hYi ▸ hYSF i hi

/-- `CLOSURE1:33` (`Th33`): existence of an `MSSetOp J` realizing `J..X = meet SF`. -/
theorem th33 {I M D : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDu : MSSUBFAM.isProperlyUpperBound I M D) :
    ∃ J, isMSSetOp I M J ∧
      ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
        ∀ SF, MSSUBFAM.isMSSubsetFamily I M SF → RELAT_1.isEmptyYielding SF →
          (∀ Y, PBOOLE.isManySortedSet I Y →
            (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y)) →
          PRALG_1.applyFamily J X = MSSUBFAM.msMeet I M SF := by
  have hbM := MBOOLEAN.msBool_isManySortedSet I M
  let J := PBOOLE.msLambda I (fun i =>
    Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.bool (FUNCT_1.apply M i))
      (fun x => SETFAM_1.meet (sepSet (FUNCT_1.apply D i) (fun z => x ⊆ z)))))
  have hJ_ms : PBOOLE.isManySortedSet I J := PBOOLE.msLambda_isManySortedSet I _
  have hJ_op : isMSSetOp I M J := by
    refine ⟨hJ_ms, fun i hi => ?_⟩
    rw [PBOOLE.msLambda_apply _ hi, MBOOLEAN.def1 hi]
    have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.bool (FUNCT_1.apply M i))
      (fun x => SETFAM_1.meet (sepSet (FUNCT_1.apply D i) (fun z => x ⊆ z))))
    refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
    rw [hspec.2.1] at hx
    rw [hspec.2.2 x hx]
    have hx_sub : x ⊆ FUNCT_1.apply M i := (ZFMISC_1.def1 _ _).mp hx
    have hMi_in : FUNCT_1.apply M i ∈ sepSet (FUNCT_1.apply D i) (fun z => x ⊆ z) :=
      (mem_sepSet _ _ _).mpr ⟨hDu i hi, hx_sub⟩
    have hne : sepSet (FUNCT_1.apply D i) (fun z => x ⊆ z) ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hMi_in)
    apply (ZFMISC_1.def1 (FUNCT_1.apply M i) _).mpr
    intro a ha
    exact (SETFAM_1.def1 hne).mp ha (FUNCT_1.apply M i) hMi_in
  have hJf : PBOOLE.isManySortedFunction I J := ⟨hJ_op.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hJ_op⟩
  refine ⟨J, hJ_op, fun X hX SF hSF hSF_ne hSF_spec => ?_⟩
  apply PBOOLE.th3 (applyFamily_isManySortedSet hJf) (MSSUBFAM.msMeet_isManySortedSet I M SF)
  intro i hi
  rw [(PRALG_1.def18 hJf).2 i hi, PBOOLE.msLambda_apply _ hi]
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.bool (FUNCT_1.apply M i))
    (fun x => SETFAM_1.meet (sepSet (FUNCT_1.apply D i) (fun z => x ⊆ z))))
  have hXi_mem : FUNCT_1.apply X i ∈ ZFMISC_1.bool (FUNCT_1.apply M i) :=
    (ZFMISC_1.def1 _ _).mpr ((elem_bool_iff_msSub hX.1).mp hX i hi)
  rw [hspec.2.2 (FUNCT_1.apply X i) hXi_mem]
  have hDi_ne : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have := hDu i hi; rw [h0] at this; exact (XBOOLE_0.empty_iff _).mp this
  have hSFi : FUNCT_1.apply SF i = sepSet (FUNCT_1.apply D i) (fun z => FUNCT_1.apply X i ⊆ z) :=
    th32 hM hD hDu hX hSF hSF_ne hSF_spec hi hDi_ne rfl
  have hSFi_ne : FUNCT_1.apply SF i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; exact hSF_ne ((FUNCT_1.def3 hSF.1.1.2).mpr ⟨i, hSF.1.2.symm ▸ hi, h0.symm⟩)
  rw [MSSUBFAM.def1 hi, SETFAM_1.def9 hSFi_ne, hSFi]

/-- `CLOSURE1:34` (`Th34`): if `A ∈ D` and `J` is induced by `D`, then `J..A = A`. -/
theorem th34 {I M D A J : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDu : MSSUBFAM.isProperlyUpperBound I M D)
    (hA : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) A)
    (_hJ : isMSSetOp I M J)
    (hAD : PBOOLE.msMem I A D)
    (hJ_spec : ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
      ∀ SF, MSSUBFAM.isMSSubsetFamily I M SF → RELAT_1.isEmptyYielding SF →
        (∀ Y, PBOOLE.isManySortedSet I Y →
          (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y)) →
        PRALG_1.applyFamily J X = MSSUBFAM.msMeet I M SF) :
    PRALG_1.applyFamily J A = A := by
  obtain ⟨SF, hSF, hSF_ne, hSF_spec⟩ := th31 hM hD hDu hA
  rw [hJ_spec A hA SF hSF hSF_ne hSF_spec]
  have hASF : PBOOLE.msMem I A SF := (hSF_spec A hA.1).mpr ⟨hAD, PBOOLE.msSub_refl I A⟩
  have h1 : PBOOLE.msSub I (MSSUBFAM.msMeet I M SF) A := MSSUBFAM.th43 hASF
  have h2 : PBOOLE.msSub I A (MSSUBFAM.msMeet I M SF) := by
    intro i hi x hx
    have hSFi_ne : FUNCT_1.apply SF i ≠ (∅ : TarskiSet.{u}) := by
      intro h0; exact hSF_ne ((FUNCT_1.def3 hSF.1.1.2).mpr ⟨i, hSF.1.2.symm ▸ hi, h0.symm⟩)
    rw [MSSUBFAM.def1 hi, SETFAM_1.def9 hSFi_ne]
    apply (SETFAM_1.def1 hSFi_ne).mpr
    intro Y hY
    have hDi_ne : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := by
      intro h0; have := hDu i hi; rw [h0] at this; exact (XBOOLE_0.empty_iff _).mp this
    rw [th32 hM hD hDu hA hSF hSF_ne hSF_spec hi hDi_ne rfl, mem_sepSet] at hY
    exact hY.2 x hx
  exact PBOOLE.th146 (MSSUBFAM.msMeet_isManySortedSet I M SF) hA.1 h1 h2

/-- `CLOSURE1:35`: if `D` is absolutely-multiplicative, `J..A = A`, and `J` is induced by `D`, then `A ∈ D`. -/
theorem th35 {I M D A J : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDam : MSSUBFAM.isAbsolutelyMultiplicative I M D)
    (hA : PBOOLE.isElementOf I (MBOOLEAN.msBool I M) A)
    (_hJ : isMSSetOp I M J)
    (hJA : PRALG_1.applyFamily J A = A)
    (hJ_spec : ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
      ∀ SF, MSSUBFAM.isMSSubsetFamily I M SF → RELAT_1.isEmptyYielding SF →
        (∀ Y, PBOOLE.isManySortedSet I Y →
          (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y)) →
        PRALG_1.applyFamily J X = MSSUBFAM.msMeet I M SF) :
    PBOOLE.msMem I A D := by
  have hDu := MSSUBFAM.absolutelyMultiplicative_isProperlyUpperBound hM hDam
  obtain ⟨SF, hSF, hSF_ne, hSF_spec⟩ := th31 hM hD hDu hA
  have hSF_sub : PBOOLE.msSub I SF D := sch_MSSUBSET hSF.1 hSF_ne hD.1 hSF_spec
  have hmeet_in_D : PBOOLE.msMem I (MSSUBFAM.msMeet I M SF) D := hDam SF hSF hSF_sub
  rw [← hJ_spec A hA SF hSF hSF_ne hSF_spec, hJA] at hmeet_in_D
  exact hmeet_in_D

/-- `CLOSURE1:36` (`Th36`): `J` induced by a properly-upper-bound `D` is reflexive and monotonic. -/
theorem th36 {I M D J : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDu : MSSUBFAM.isProperlyUpperBound I M D)
    (_hJ : isMSSetOp I M J)
    (hJ_spec : ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
      ∀ SF, MSSUBFAM.isMSSubsetFamily I M SF → RELAT_1.isEmptyYielding SF →
        (∀ Y, PBOOLE.isManySortedSet I Y →
          (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y)) →
        PRALG_1.applyFamily J X = MSSUBFAM.msMeet I M SF) :
    isReflexive I M J ∧ isMonotonic I M J := by
  constructor
  · intro X hX
    obtain ⟨SF, hSF, hSF_ne, hSF_spec⟩ := th31 hM hD hDu hX
    rw [hJ_spec X hX SF hSF hSF_ne hSF_spec]
    intro i hi x hx
    have hSFi_ne : FUNCT_1.apply SF i ≠ (∅ : TarskiSet.{u}) := by
      intro h0; exact hSF_ne ((FUNCT_1.def3 hSF.1.1.2).mpr ⟨i, hSF.1.2.symm ▸ hi, h0.symm⟩)
    rw [MSSUBFAM.def1 hi, SETFAM_1.def9 hSFi_ne]
    apply (SETFAM_1.def1 hSFi_ne).mpr
    intro Y hY
    have hDi_ne : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := by
      intro h0; have := hDu i hi; rw [h0] at this; exact (XBOOLE_0.empty_iff _).mp this
    rw [th32 hM hD hDu hX hSF hSF_ne hSF_spec hi hDi_ne rfl, mem_sepSet] at hY
    exact hY.2 x hx
  · intro X Y hX hY hXY
    obtain ⟨SF1, hSF1, hSF1_ne, hSF1_spec⟩ := th31 hM hD hDu hX
    obtain ⟨SF2, hSF2, hSF2_ne, hSF2_spec⟩ := th31 hM hD hDu hY
    rw [hJ_spec X hX SF1 hSF1 hSF1_ne hSF1_spec, hJ_spec Y hY SF2 hSF2 hSF2_ne hSF2_spec]
    have hsub : PBOOLE.msSub I SF2 SF1 := by
      intro i hi
      have hDi_ne : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := by
        intro h0; have := hDu i hi; rw [h0] at this; exact (XBOOLE_0.empty_iff _).mp this
      rw [th32 hM hD hDu hX hSF1 hSF1_ne hSF1_spec hi hDi_ne rfl,
          th32 hM hD hDu hY hSF2 hSF2_ne hSF2_spec hi hDi_ne rfl]
      exact th1 hDi_ne (hXY i hi)
    exact MSSUBFAM.th46 hSF2 hSF1 hsub

/-- `CLOSURE1:37` (`Th37`): `J` induced by an absolutely-multiplicative `D` is idempotent. -/
theorem th37 {I M D J : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hD : MSSUBFAM.isMSSubsetFamily I M D)
    (hDam : MSSUBFAM.isAbsolutelyMultiplicative I M D)
    (hJ : isMSSetOp I M J)
    (hJ_spec : ∀ X, PBOOLE.isElementOf I (MBOOLEAN.msBool I M) X →
      ∀ SF, MSSUBFAM.isMSSubsetFamily I M SF → RELAT_1.isEmptyYielding SF →
        (∀ Y, PBOOLE.isManySortedSet I Y →
          (PBOOLE.msMem I Y SF ↔ PBOOLE.msMem I Y D ∧ PBOOLE.msSub I X Y)) →
        PRALG_1.applyFamily J X = MSSUBFAM.msMeet I M SF) :
    isIdempotent I M J := by
  have hDu := MSSUBFAM.absolutelyMultiplicative_isProperlyUpperBound hM hDam
  intro X hX
  obtain ⟨SF, hSF, hSF_ne, hSF_spec⟩ := th31 hM hD hDu hX
  have hSF_sub : PBOOLE.msSub I SF D := sch_MSSUBSET hSF.1 hSF_ne hD.1 hSF_spec
  have hJX_in_D : PBOOLE.msMem I (PRALG_1.applyFamily J X) D := by
    rw [hJ_spec X hX SF hSF hSF_ne hSF_spec]
    exact hDam SF hSF hSF_sub
  exact (th34 hM hD hDu (msSetOp_apply_elem hJ hX) hJ hJX_in_D hJ_spec).symm

/-- `CLOSURE1:38`: `J` induced by an `MSClosureSystem D` is an `MSClosureOperator of the Sorts of D`. -/
theorem th38 {S : STRUCT_0.OneSorted.{u}} {D : MSClosureStr S} {J : TarskiSet.{u}}
    (hD : isMSClosureSystem D)
    (hJ : isMSSetOp S.carrier D.Sorts J)
    (hJ_spec : ∀ X, PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) X →
      ∀ SF, MSSUBFAM.isMSSubsetFamily S.carrier D.Sorts SF → RELAT_1.isEmptyYielding SF →
        (∀ Y, PBOOLE.isManySortedSet S.carrier Y →
          (PBOOLE.msMem S.carrier Y SF ↔ PBOOLE.msMem S.carrier Y D.Family ∧ PBOOLE.msSub S.carrier X Y)) →
        PRALG_1.applyFamily J X = MSSUBFAM.msMeet S.carrier D.Sorts SF) :
    isMSClosureOperator S.carrier D.Sorts J := by
  have hDu := absolutelyMultiplicative_isProperlyUpperBound hD
  have h36 := th36 D.sorts_ms D.Family_isMSSubsetFamily hDu hJ hJ_spec
  have h37 := th37 D.sorts_ms D.Family_isMSSubsetFamily hD hJ hJ_spec
  exact ⟨hJ, h36.1, h36.2, h37⟩

/-- `CLOSURE1:def 13` (`Def13`): `ClOp->ClSys C`, the `MSClosureSystem` associated to an
    `MSClosureOperator C`. -/
noncomputable def ClOpToClSys {S : STRUCT_0.OneSorted.{u}} {A C : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet S.carrier A) (_hC : isMSClosureOperator S.carrier A C) :
    MSClosureStr S where
  toManySorted := ⟨A, hA⟩
  Family := MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier A) C
  Family_isMSSubsetFamily := MSFixPoints_isManySortedSubset

theorem ClOpToClSys_isMSClosureSystem {S : STRUCT_0.OneSorted.{u}} {A C : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet S.carrier A) (hC : isMSClosureOperator S.carrier A C) :
    isMSClosureSystem (ClOpToClSys hA hC) :=
  th30 hA hC.1 hC.2.1 hC.2.2.1 MSFixPoints_isManySortedSubset rfl

/-- Registration: `ClOp->ClSys C` is `non-empty` when `A` is `non-empty`. -/
theorem ClOpToClSys_isNonEmpty {S : STRUCT_0.OneSorted.{u}} {A C : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet S.carrier A) (hAne : RELAT_1.isEmptyYielding A)
    (hC : isMSClosureOperator S.carrier A C) :
    MSUALG_1.isNonEmpty (ClOpToClSys hA hC).toManySorted := hAne

/-- `CLOSURE1:def 14` (`Def14`): `ClSys->ClOp D`, the `MSClosureOperator` associated to an
    `MSClosureSystem D`. -/
noncomputable def ClSysToClOp {S : STRUCT_0.OneSorted.{u}} {D : MSClosureStr S}
    (hD : isMSClosureSystem D) : TarskiSet.{u} :=
  Classical.choose (th33 D.sorts_ms D.Family_isMSSubsetFamily
    (absolutelyMultiplicative_isProperlyUpperBound hD))

theorem ClSysToClOp_spec {S : STRUCT_0.OneSorted.{u}} {D : MSClosureStr S}
    (hD : isMSClosureSystem D) :
    isMSClosureOperator S.carrier D.Sorts (ClSysToClOp hD) ∧
      ∀ X, PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) X →
        ∀ SF, MSSUBFAM.isMSSubsetFamily S.carrier D.Sorts SF → RELAT_1.isEmptyYielding SF →
          (∀ Y, PBOOLE.isManySortedSet S.carrier Y →
            (PBOOLE.msMem S.carrier Y SF ↔ PBOOLE.msMem S.carrier Y D.Family ∧ PBOOLE.msSub S.carrier X Y)) →
          PRALG_1.applyFamily (ClSysToClOp hD) X = MSSUBFAM.msMeet S.carrier D.Sorts SF := by
  have hspec := Classical.choose_spec (th33 D.sorts_ms D.Family_isMSSubsetFamily
    (absolutelyMultiplicative_isProperlyUpperBound hD))
  exact ⟨th38 hD hspec.1 hspec.2, hspec.2⟩

theorem ClSysToClOp_uniq {S : STRUCT_0.OneSorted.{u}} {D : MSClosureStr S}
    (hD : isMSClosureSystem D) {J : TarskiSet.{u}}
    (hJ : isMSClosureOperator S.carrier D.Sorts J)
    (hJ_spec : ∀ X, PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) X →
      ∀ SF, MSSUBFAM.isMSSubsetFamily S.carrier D.Sorts SF → RELAT_1.isEmptyYielding SF →
        (∀ Y, PBOOLE.isManySortedSet S.carrier Y →
          (PBOOLE.msMem S.carrier Y SF ↔ PBOOLE.msMem S.carrier Y D.Family ∧ PBOOLE.msSub S.carrier X Y)) →
        PRALG_1.applyFamily J X = MSSUBFAM.msMeet S.carrier D.Sorts SF) :
    J = ClSysToClOp hD := by
  have hb := MBOOLEAN.msBool_isManySortedSet S.carrier D.Sorts
  have hbne := (MSSUBFAM.msBool_isMSSubsetFamily S.carrier D.Sorts).2
  have hspec := ClSysToClOp_spec hD
  apply th7 hb hbne hb hbne hJ.1 hspec.1.1
  intro X hX hXmem
  have hXel : PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) X :=
    (isElementOf_iff_msMem hb hbne hX).mpr hXmem
  obtain ⟨SF, hSF, hSF_ne, hSF_spec⟩ := th31 D.sorts_ms D.Family_isMSSubsetFamily
    (absolutelyMultiplicative_isProperlyUpperBound hD) hXel
  rw [hJ_spec X hXel SF hSF hSF_ne hSF_spec, hspec.2 X hXel SF hSF hSF_ne hSF_spec]

/-- `CLOSURE1:39`: `ClSys->ClOp (ClOp->ClSys J) = J`. -/
theorem th39 {S : STRUCT_0.OneSorted.{u}} {A J : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet S.carrier A)
    (hJ : isMSClosureOperator S.carrier A J) :
    ClSysToClOp (ClOpToClSys_isMSClosureSystem hA hJ) = J := by
  have hbA := MBOOLEAN.msBool_isManySortedSet S.carrier A
  have hbAne := (MSSUBFAM.msBool_isMSSubsetFamily S.carrier A).2
  have hCS := ClOpToClSys_isMSClosureSystem hA hJ
  have hspec := ClSysToClOp_spec hCS
  apply th7 hbA hbAne hbA hbAne hspec.1.1 hJ.1
  intro X hX hXmem
  have hXel : PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier A) X :=
    (isElementOf_iff_msMem hbA hbAne hX).mpr hXmem
  obtain ⟨SF, hSF, hSF_ne, hSF_spec⟩ := th31 hA MSFixPoints_isManySortedSubset
    (absolutelyMultiplicative_isProperlyUpperBound hCS) hXel
  rw [hspec.2 X hXel SF hSF hSF_ne hSF_spec]
  have hJX := msSetOp_apply_elem hJ.1 hXel
  have hJX_mem : PBOOLE.msMem S.carrier (PRALG_1.applyFamily J X) (MBOOLEAN.msBool S.carrier A) :=
    (isElementOf_iff_msMem hbA hbAne hJX.1).mp hJX
  have hJX_fp : PBOOLE.msMem S.carrier (PRALG_1.applyFamily J X)
      (MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier A) J) :=
    (th28 hbA hJX.1 hJ.1).mp ⟨hJX_mem, (hJ.2.2.2 X hXel).symm⟩
  have hJX_SF : PBOOLE.msMem S.carrier (PRALG_1.applyFamily J X) SF :=
    (hSF_spec (PRALG_1.applyFamily J X) hJX.1).mpr ⟨hJX_fp, hJ.2.1 X hXel⟩
  have h1 : PBOOLE.msSub S.carrier (MSSUBFAM.msMeet S.carrier A SF) (PRALG_1.applyFamily J X) :=
    MSSUBFAM.th43 hJX_SF
  have h2 : PBOOLE.msSub S.carrier (PRALG_1.applyFamily J X) (MSSUBFAM.msMeet S.carrier A SF) := by
    intro i hi x hx
    have hSFi_ne : FUNCT_1.apply SF i ≠ (∅ : TarskiSet.{u}) := by
      intro h0; exact hSF_ne ((FUNCT_1.def3 hSF.1.1.2).mpr ⟨i, hSF.1.2.symm ▸ hi, h0.symm⟩)
    rw [MSSUBFAM.def1 hi, SETFAM_1.def9 hSFi_ne]
    apply (SETFAM_1.def1 hSFi_ne).mpr
    intro Y hY
    have hDi_ne : FUNCT_1.apply (MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier A) J) i ≠ (∅ : TarskiSet.{u}) := by
      intro h0
      have := hJX_fp i hi; rw [h0] at this; exact (XBOOLE_0.empty_iff _).mp this
    rw [th32 hA MSFixPoints_isManySortedSubset (absolutelyMultiplicative_isProperlyUpperBound hCS)
        hXel hSF hSF_ne hSF_spec hi hDi_ne rfl, mem_sepSet] at hY
    obtain ⟨f, _, hfeq, _, hfy⟩ := (def12 hJ.1 hi).mp hY.1
    have hY_el : SUBSET_1.isElement Y (ZFMISC_1.bool (FUNCT_1.apply A i)) :=
      SUBSET_1.isElement_of (MBOOLEAN.def1 hi ▸ MSFixPoints_isManySortedSubset.2 i hi Y hY.1)
    have hX_el_i : SUBSET_1.isElement (FUNCT_1.apply X i) (ZFMISC_1.bool (FUNCT_1.apply A i)) :=
      MBOOLEAN.def1 hi ▸ hXel.2 i hi
    have hmono_i := th25 hJ.1 hJ.2.2.1 hi hfeq _ _ hX_el_i hY_el hY.2
    have hJf : PBOOLE.isManySortedFunction S.carrier J :=
      ⟨hJ.1.1, PBOOLE.manySortedFunctionOf_isFunctionYielding hJ.1⟩
    rw [(PRALG_1.def18 hJf).2 i hi, ← hfeq] at hx
    rw [← hfy]
    exact hmono_i x hx
  exact PBOOLE.th146 (MSSUBFAM.msMeet_isManySortedSet S.carrier A SF) hJX.1 h1 h2

/-- `CLOSURE1:40`: `ClOp->ClSys (ClSys->ClOp D) = the MSClosureStr of D`. -/
theorem th40 {S : STRUCT_0.OneSorted.{u}} (D : MSClosureStr S)
    (hD : isMSClosureSystem D) :
    ClOpToClSys D.sorts_ms (ClSysToClOp_spec hD).1 = D := by
  have hspec := ClSysToClOp_spec hD
  have hfam : MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) (ClSysToClOp hD) = D.Family := by
    have hb := MBOOLEAN.msBool_isManySortedSet S.carrier D.Sorts
    have hbne := (MSSUBFAM.msBool_isMSSubsetFamily S.carrier D.Sorts).2
    have hDu := absolutelyMultiplicative_isProperlyUpperBound hD
    have hDne : RELAT_1.isEmptyYielding D.Family := th2 D.Family_isMSSubsetFamily.1 ⟨D.Sorts, D.sorts_ms, hDu⟩
    obtain ⟨K, hK, hKD⟩ := PBOOLE.th134 D.Family_isMSSubsetFamily.1 hDne
    have hK_el : PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) K :=
      (isElementOf_iff_msMem hb hbne hK).mpr (fun i hi => D.Family_isMSSubsetFamily.2 i hi _ (hKD i hi))
    have hK_fp : PBOOLE.msMem S.carrier K (MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) (ClSysToClOp hD)) := by
      apply (th28 hb hK hspec.1.1).mp
      refine ⟨(isElementOf_iff_msMem hb hbne hK).mp hK_el, ?_⟩
      exact th34 D.sorts_ms D.Family_isMSSubsetFamily hDu hK_el hspec.1.1 hKD hspec.2
    apply PBOOLE.th3 MSFixPoints_isManySortedSubset.1 D.Family_isMSSubsetFamily.1
    intro i hi
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      let X := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
      have hX : PBOOLE.isManySortedSet S.carrier X := update_isManySortedSet hK hi
      have hXi : FUNCT_1.apply X i = x := update_apply_eq K i x
      have hX_fp : PBOOLE.msMem S.carrier X (MSFixPoints S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) (ClSysToClOp hD)) := by
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hXi]; exact hx
        · rw [update_apply_ne hji]; exact hK_fp j hj
      have hX_mem_eq := (th28 hb hX hspec.1.1).mpr hX_fp
      have hX_el : PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) X :=
        (isElementOf_iff_msMem hb hbne hX).mpr hX_mem_eq.1
      have hXD := th35 D.sorts_ms D.Family_isMSSubsetFamily hD hX_el hspec.1.1 hX_mem_eq.2 hspec.2
      exact hXi ▸ hXD i hi
    · intro hx
      let X := FUNCT_4.override K (FUNCOP_1.mapsTo (TARSKI.singleton i) x)
      have hX : PBOOLE.isManySortedSet S.carrier X := update_isManySortedSet hK hi
      have hXi : FUNCT_1.apply X i = x := update_apply_eq K i x
      have hXD : PBOOLE.msMem S.carrier X D.Family := by
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hXi]; exact hx
        · rw [update_apply_ne hji]; exact hKD j hj
      have hX_mem : PBOOLE.msMem S.carrier X (MBOOLEAN.msBool S.carrier D.Sorts) :=
        fun j hj => D.Family_isMSSubsetFamily.2 j hj _ (hXD j hj)
      have hX_el : PBOOLE.isElementOf S.carrier (MBOOLEAN.msBool S.carrier D.Sorts) X :=
        (isElementOf_iff_msMem hb hbne hX).mpr hX_mem
      have hJX := th34 D.sorts_ms D.Family_isMSSubsetFamily hDu hX_el hspec.1.1 hXD hspec.2
      have hX_fp := (th28 hb hX hspec.1.1).mp ⟨hX_mem, hJX⟩
      exact hXi ▸ hX_fp i hi
  cases D with
  | mk toMS fam hfam_is =>
    cases toMS with
    | mk sorts hsorts =>
      simp only [ClOpToClSys] at hfam ⊢
      congr

end CLOSURE1
