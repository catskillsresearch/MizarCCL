/-
  MizarCCL.MEASURE2 — Translation of MML article MEASURE2
  "Some Properties of the Measure" by Józef Białas.

  Translates all 23 theorems (th1–th23), 3 definitions (Def1–Def3),
  2 redefinitions, and 2 existential registrations from vendor/mml/measure2.miz
  into pure TarskiSet constructions.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XXREAL_3
public import MizarCCL.VALUED_0
public import MizarCCL.SUPINF_2
public import MizarCCL.PROB_1
public import MizarCCL.PROB_2
public import MizarCCL.MEASURE1

@[expose] public section

namespace MEASURE2

open TARSKI XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᵉ " => XXREAL_3.extAdd

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem eq_of_mem {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isExtReal zero_isReal

private theorem one_isExtReal : XXREAL_0.isExtReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isExtReal one_isReal

private theorem real_zero_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) +ᶜ r = r := by
  have hc := XREAL_0.real_isComplex hr
  have h := XCMPLX_1.th27 hc hc
  rw [XCMPLX_1.th14 hc] at h
  exact h.symm

private theorem real_add_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r +ᶜ (∅ : TarskiSet.{u}) = r := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) zero_isComplex, real_zero_add hr]

private theorem extREAL_ne_empty : (NUMBERS.ExtREAL : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ (NUMBERS.ExtREAL : TarskiSet.{u}) :=
    (XXREAL_0.def1 (∅ : TarskiSet.{u})).mp zero_isExtReal
  rw [h] at h0
  exact not_mem_empty ∅ h0

private theorem nat_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => not_mem_empty ∅ (h ▸ NUMBERS.zero_mem_NAT)

private theorem nonempty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ ∅ :=
  fun h => not_mem_empty x (h ▸ hx)

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h0 | h1
    · exact absurd h0 (not_mem_empty x)
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact ORDINAL1.succ_isNatural ((ORDINAL1.def12 (∅ : TarskiSet.{u})).mp NUMBERS.zero_mem_NAT)

private theorem one_mem_NAT : (FUNCT_3.one : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr one_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨NAT_1.nat_nonneg one_isNatural, ?_⟩
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
    rw [one_eq_succ_zero]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 ∅ ∅).mpr rfl))
  rw [← h] at h0
  exact not_mem_empty ∅ h0

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mpr hn)

private theorem mem_NAT_isReal {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n hn

private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mp hn

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_add_one_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    (k +ᶜ FUNCT_3.one) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hlt : (∅ : TarskiSet.{u}) <ᵉ (k +ᶜ FUNCT_3.one) := by
    have h1 := XREAL_1.th8 zero_isReal one_isReal zero_isReal (nat_isReal hk)
      zero_lt_one (NAT_1.nat_nonneg hk)
    rw [real_zero_add zero_isReal, XCMPLX_0.add_comm (XREAL_0.real_isComplex one_isReal)
      (XREAL_0.real_isComplex (nat_isReal hk))] at h1
    exact h1
  exact hlt.2 h.symm

private theorem nat_add_one_inj {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : a +ᶜ FUNCT_3.one = b +ᶜ FUNCT_3.one) : a = b :=
  XCMPLX_1.th2 (XREAL_0.real_isComplex (nat_isReal ha))
    (XREAL_0.real_isComplex (nat_isReal hb))
    (XREAL_0.real_isComplex one_isReal) h

private theorem nat_le_succ_iff {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    k ≤ᵉ (n +ᶜ FUNCT_3.one) ↔ k ≤ᵉ n ∨ k = n +ᶜ FUNCT_3.one := by
  constructor
  · intro hle
    by_cases heq : k = n +ᶜ FUNCT_3.one
    · exact Or.inr heq
    · left
      have hlt : k <ᵉ (n +ᶜ FUNCT_3.one) := ⟨hle, heq⟩
      exact (NAT_1.th13 hk hn).mp hlt
  · rintro (hle | rfl)
    · have h1 : n ≤ᵉ (n +ᶜ FUNCT_3.one) := by
        have h := XREAL_1.th7 (nat_isReal hn) (nat_isReal hn) zero_isReal one_isReal
          (XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hn))) (NAT_1.nat_nonneg one_isNatural)
        rwa [real_add_zero (nat_isReal hn)] at h
      exact XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hk))
        (XREAL_0.real_isExtReal (nat_isReal hn))
        (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn one_isNatural))) hle h1
    · exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn one_isNatural)))

private theorem nat_le_zero_iff {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k ≤ᵉ (∅ : TarskiSet.{u}) ↔ k = ∅ :=
  ⟨fun h => XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hk)) zero_isExtReal h (NAT_1.nat_nonneg hk),
   fun h => by rw [h]; exact XXREAL_0.le_refl zero_isExtReal⟩

private theorem funcOf_dom {f A B : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.dom f = A :=
  hf.2.1 hB

private theorem funcOf_rng_sub {f A B : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.rng f ⊆ B := by
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2

private theorem funcOf_apply_mem {f A B x : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B := by
  have hdom : x ∈ RELAT_1.dom f := funcOf_dom hB hf ▸ hx
  exact funcOf_rng_sub hf _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hdom, rfl⟩)

private theorem funcOf_apply_isExtReal {f A x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A NUMBERS.ExtREAL) (hx : x ∈ A) :
    XXREAL_0.isExtReal (FUNCT_1.apply f x) :=
  (XXREAL_0.def1 _).mpr (funcOf_apply_mem extREAL_ne_empty hf hx)

private theorem mapsTo_isFunctionOf {A B z : TarskiSet.{u}} (hz : z ∈ B) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A z) A B := by
  have hfun : FUNCT_1.isFunction (FUNCOP_1.mapsTo A z) :=
    ⟨FUNCOP_1.mapsTo_isRelation A z, FUNCOP_1.mapsTo_isFunctionLike A z⟩
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo A z) = A := (FUNCOP_1.th13 A z).1
  have hsub : FUNCOP_1.mapsTo A z ⊆ ZFMISC_1.product A B := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := (FUNCOP_1.mapsTo_isRelation A z) p hp
    have hx : x ∈ RELAT_1.dom (FUNCOP_1.mapsTo A z) := (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
    rw [hdom] at hx
    have hy : y = z := by
      have happ := FUNCT_1.apply_of_mem hfun.2 hp
      rw [FUNCOP_1.th7 hx] at happ
      exact happ.symm
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, hz⟩
  have hB : B ≠ ∅ := nonempty_of_mem hz
  exact ⟨⟨hfun, hsub⟩, fun _ => hdom, fun h => absurd h hB⟩

private theorem comp_isFunctionOf {F M Y S Z : TarskiSet.{u}}
    (hS : S ≠ ∅) (hZ : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F Y S) (hM : FUNCT_2.isFunctionOf M S Z) :
    FUNCT_2.isFunctionOf (RELAT_1.comp F M) Y Z := by
  have hfun : FUNCT_1.isFunction (RELAT_1.comp F M) :=
    ⟨RELAT_1.comp_isRelation F M, FUNCT_1.comp_isFunctionLike hF.1.1.2 hM.1.1.2⟩
  have hdom : RELAT_1.dom (RELAT_1.comp F M) = Y := by
    apply eq_of_mem; intro x
    rw [FUNCT_1.th11 hF.1.1.2, funcOf_dom hS hF, funcOf_dom hZ hM]
    exact ⟨And.left, fun hx => ⟨hx, funcOf_apply_mem hS hF hx⟩⟩
  have hsub : RELAT_1.comp F M ⊆ ZFMISC_1.product Y Z := by
    intro p hp
    obtain ⟨x, z, rfl⟩ := (RELAT_1.comp_isRelation F M) p hp
    have hx : x ∈ Y := hdom ▸ (RELAT_1.dom_iff _ _).mpr ⟨z, hp⟩
    have hz : z ∈ Z :=
      funcOf_rng_sub hM _ (RELAT_1.th26 _ ((RELAT_1.rng_iff _ _).mpr ⟨x, hp⟩))
    exact ZFMISC_1.th87.mpr ⟨hx, hz⟩
  exact ⟨⟨hfun, hsub⟩, fun _ => hdom, fun h => absurd h hZ⟩

private theorem comp_apply {F M Y S Z x : TarskiSet.{u}}
    (hS : S ≠ ∅) (hZ : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F Y S) (hM : FUNCT_2.isFunctionOf M S Z)
    (hx : x ∈ Y) :
    FUNCT_1.apply (RELAT_1.comp F M) x = FUNCT_1.apply M (FUNCT_1.apply F x) := by
  have hdomF : x ∈ RELAT_1.dom F := funcOf_dom hS hF ▸ hx
  have hdomC : x ∈ RELAT_1.dom (RELAT_1.comp F M) := by
    rw [FUNCT_1.th11 hF.1.1.2, funcOf_dom hZ hM]
    exact ⟨hdomF, funcOf_apply_mem hS hF hx⟩
  exact FUNCT_1.th12 hF.1.1.2 hM.1.1.2 hdomC

private theorem sigmaField_isFieldSubset {X S : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) : PROB_1.isFieldSubset X S := by
  have hcup := MEASURE1.reg_sigmaAdditive_complClosed_cupClosed hS.1 hS.2.1
    (MEASURE1.reg_complClosed_sigmaMultiplicative_sigmaAdditive hS.1 hS.2.2.1 hS.2.2.2) hS.2.2.1
  exact ⟨hS.1, hS.2.1, hS.2.2.1, MEASURE1.reg_cupClosed_complClosed_capClosed hS.1 hcup hS.2.2.1⟩

private theorem nat_pred_exists {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) :
    ∃ k, ORDINAL1.isNatural k ∧ n = k +ᶜ FUNCT_3.one := by
  rcases NAT_1.th6 hn with rfl | h
  · exact absurd rfl hne
  · exact h

private noncomputable def natPred (n : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ k, ORDINAL1.isNatural k ∧ n = k +ᶜ FUNCT_3.one then Classical.choose h else ∅

private theorem natPred_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    natPred (k +ᶜ FUNCT_3.one) = k := by
  have hex : ∃ m, ORDINAL1.isNatural m ∧ k +ᶜ FUNCT_3.one = m +ᶜ FUNCT_3.one := ⟨k, hk, rfl⟩
  have hspec := Classical.choose_spec hex
  have heq : natPred (k +ᶜ FUNCT_3.one) = Classical.choose hex := dite_eq_left hex
  rw [heq]
  exact (nat_add_one_inj hk hspec.1 hspec.2).symm

-- ============================================================================
-- Theorem 1, Def1 (N_Measure_fam of S), Theorem 2, and Redefinitions
-- ============================================================================

/-- MEASURE2:1: For sigma_Measure M of S and F : Function of NAT, S, M * F is nonnegative. -/
theorem th1 {X S M F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : MEASURE1.isSigmaMeasure S M)
    (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S) :
    SUPINF_2.isNonNegativeRel (RELAT_1.comp F M) :=
  MEASURE1.th25 nat_ne_empty hS.2.1 hF hM.1 hM.2.1

/-- MEASURE2:def 1 (Def1): Mode N_Measure_fam of S: N_Sub_set_fam of X contained in S. -/
def isNMeasureFam (X S IT : TarskiSet.{u}) : Prop :=
  MEASURE1.isNSubSetFam X IT ∧ IT ⊆ S

theorem def1 (X S IT : TarskiSet.{u}) :
    isNMeasureFam X S IT ↔ MEASURE1.isNSubSetFam X IT ∧ IT ⊆ S := Iff.rfl

/-- Existence of N_Measure_fam of S: {∅} is an N_Measure_fam of S. -/
theorem reg_nMeasureFam_exists {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ T, isNMeasureFam X S T := by
  have h0S : (∅ : TarskiSet.{u}) ∈ S := PROB_1.th4 (sigmaField_isFieldSubset hS)
  refine ⟨TARSKI.singleton (∅ : TarskiSet.{u}), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [(TARSKI.def1 ∅ x).mp hx]
    exact (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
  · exact nonempty_of_mem ((TARSKI.def1 ∅ ∅).mpr rfl)
  · exact CARD_3.finite_isCountable (FINSET_1.singleton_isFinite ∅)
  · intro x hx
    rw [(TARSKI.def1 ∅ x).mp hx]
    exact h0S

/-- MEASURE2:2 (Th2): For T : N_Measure_fam of S, meet T ∈ S ∧ union T ∈ S. -/
theorem th2 {X S T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hT : isNMeasureFam X S T) :
    SETFAM_1.meet T ∈ S ∧ TARSKI.union T ∈ S :=
  ⟨((MEASURE1.th22 hS.1 hS.2.1).mpr hS).2 T hT.1 hT.2,
   MEASURE1.reg_complClosed_sigmaMultiplicative_sigmaAdditive hS.1 hS.2.2.1 hS.2.2.2 T hT.1 hT.2⟩

/-- Redefinition: meet T ∈ S for T : N_Measure_fam of S. -/
theorem redef_meet_elem {X S T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hT : isNMeasureFam X S T) :
    SETFAM_1.meet T ∈ S := (th2 hS hT).1

/-- Redefinition: union T ∈ S for T : N_Measure_fam of S. -/
theorem redef_union_elem {X S T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hT : isNMeasureFam X S T) :
    TARSKI.union T ∈ S := (th2 hS hT).2

-- ============================================================================
-- Theorems 3–10: Sequence Constructions, Cumulative Unions, Disjointification
-- ============================================================================

/-- MEASURE2:3 (Th3): Existence of difference sequence F.0 = N.0, F.(n+1) = N.(n+1) \ N.n. -/
theorem th3 {X S N : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}) ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
        FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply N n := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if n = ∅ then FUNCT_1.apply N ∅ else FUNCT_1.apply N n \ FUNCT_1.apply N (natPred n)
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ S := by
    intro n hn; dsimp [g]
    by_cases h0 : n = ∅
    · rw [ite_eq_left h0]; exact funcOf_apply_mem hS.2.1 hN NUMBERS.zero_mem_NAT
    · rw [ite_eq_right h0]
      obtain ⟨k, hk, rfl⟩ := nat_pred_exists (mem_NAT_nat hn) h0
      rw [natPred_succ hk]
      exact MEASURE1.th6 (sigmaField_isFieldSubset hS)
        (funcOf_apply_mem hS.2.1 hN hn) (funcOf_apply_mem hS.2.1 hN (nat_mem_NAT hk))
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT S g hg
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hFapp ∅ NUMBERS.zero_mem_NAT]; dsimp [g]; rw [ite_eq_left rfl]
  · intro n hn
    have hnat := mem_NAT_nat hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural hnat one_isNatural)
    rw [hFapp _ hn1]; dsimp [g]
    rw [ite_eq_right (nat_add_one_ne_zero hnat), natPred_succ hnat]

/-- MEASURE2:4 (Th4): Existence of cumulative union sequence F.0 = N.0, F.(n+1) = N.(n+1) ∪ F.n. -/
theorem th4 {X S N : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}) ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
        FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ∪ FUNCT_1.apply F n := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    Classical.choose (XBOOLE_0.sch_separation X
      (fun r => ∃ k, k ∈ (NUMBERS.NAT : TarskiSet.{u}) ∧ k ≤ᵉ n ∧ r ∈ FUNCT_1.apply N k))
  have hg_mem : ∀ n r, r ∈ g n ↔
      r ∈ X ∧ ∃ k, k ∈ (NUMBERS.NAT : TarskiSet.{u}) ∧ k ≤ᵉ n ∧ r ∈ FUNCT_1.apply N k :=
    fun n => Classical.choose_spec (XBOOLE_0.sch_separation X
      (fun r => ∃ k, k ∈ (NUMBERS.NAT : TarskiSet.{u}) ∧ k ≤ᵉ n ∧ r ∈ FUNCT_1.apply N k))
  have hg0 : g (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro r
    rw [hg_mem]
    constructor
    · rintro ⟨_, k, hk, hle, hr⟩
      rwa [(nat_le_zero_iff (mem_NAT_nat hk)).mp hle] at hr
    · intro hr
      have hN0X : FUNCT_1.apply N ∅ ⊆ X :=
        (ZFMISC_1.def1 X _).mp (hS.1 _ (funcOf_apply_mem hS.2.1 hN NUMBERS.zero_mem_NAT))
      exact ⟨hN0X r hr, ∅, NUMBERS.zero_mem_NAT, XXREAL_0.le_refl zero_isExtReal, hr⟩
  have hgstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      g (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ∪ g n := by
    intro n hn
    have hnat := mem_NAT_nat hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural hnat one_isNatural)
    apply eq_of_mem; intro r
    rw [hg_mem, XBOOLE_0.def3, hg_mem]
    constructor
    · rintro ⟨hrX, k, hk, hle, hrk⟩
      rcases (nat_le_succ_iff (mem_NAT_nat hk) hnat).mp hle with hkn | rfl
      · exact Or.inr ⟨hrX, k, hk, hkn, hrk⟩
      · exact Or.inl hrk
    · rintro (hr | ⟨hrX, k, hk, hkn, hrk⟩)
      · have hsub : FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ⊆ X :=
          (ZFMISC_1.def1 X _).mp (hS.1 _ (funcOf_apply_mem hS.2.1 hN hn1))
        exact ⟨hsub r hr, n +ᶜ FUNCT_3.one, hn1,
          XXREAL_0.le_refl (XREAL_0.real_isExtReal (mem_NAT_isReal hn1)), hr⟩
      · exact ⟨hrX, k, hk, (nat_le_succ_iff (mem_NAT_nat hk) hnat).mpr (Or.inl hkn), hrk⟩
  have hgS : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ S := by
    intro n hn
    refine NAT_1.sch_NatInd (fun m => g m ∈ S) ?_ ?_ n (mem_NAT_nat hn)
    · rw [hg0]; exact funcOf_apply_mem hS.2.1 hN NUMBERS.zero_mem_NAT
    · intro k hk ih
      have hk_in := nat_mem_NAT hk
      have hk1 := nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)
      rw [hgstep k hk_in]
      exact PROB_1.th3 (sigmaField_isFieldSubset hS) (funcOf_apply_mem hS.2.1 hN hk1) ih
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT S g hgS
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hFapp ∅ NUMBERS.zero_mem_NAT, hg0]
  · intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural)
    rw [hFapp _ hn1, hFapp n hn, hgstep n hn]

/-- MEASURE2:5 (Th5): Membership characterization of cumulative union sequence F. -/
theorem th5 {X S N F : TarskiSet.{u}}
    (_hS : SETFAM_1.isSubsetFamily S X) (_hne : S ≠ ∅)
    (_hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (_hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (h0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ∪ FUNCT_1.apply F n)
    (r n : TarskiSet.{u}) (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    r ∈ FUNCT_1.apply F n ↔
      ∃ k, k ∈ (NUMBERS.NAT : TarskiSet.{u}) ∧ k ≤ᵉ n ∧ r ∈ FUNCT_1.apply N k := by
  refine NAT_1.sch_NatInd (fun m => r ∈ FUNCT_1.apply F m ↔
      ∃ k, k ∈ (NUMBERS.NAT : TarskiSet.{u}) ∧ k ≤ᵉ m ∧ r ∈ FUNCT_1.apply N k)
    ?_ ?_ n (mem_NAT_nat hn)
  · rw [h0]
    constructor
    · intro hr; exact ⟨∅, NUMBERS.zero_mem_NAT, XXREAL_0.le_refl zero_isExtReal, hr⟩
    · rintro ⟨k, hk, hle, hr⟩
      rwa [(nat_le_zero_iff (mem_NAT_nat hk)).mp hle] at hr
  · intro m hm ih
    have hm_in := nat_mem_NAT hm
    have hm1 := nat_mem_NAT (NAT_1.add_isNatural hm one_isNatural)
    rw [hstep m hm_in, XBOOLE_0.def3, ih]
    constructor
    · rintro (hr | ⟨k, hk, hkm, hrk⟩)
      · exact ⟨m +ᶜ FUNCT_3.one, hm1,
          XXREAL_0.le_refl (XREAL_0.real_isExtReal (mem_NAT_isReal hm1)), hr⟩
      · exact ⟨k, hk, (nat_le_succ_iff (mem_NAT_nat hk) hm).mpr (Or.inl hkm), hrk⟩
    · rintro ⟨k, hk, hle, hrk⟩
      rcases (nat_le_succ_iff (mem_NAT_nat hk) hm).mp hle with hkm | rfl
      · exact Or.inr ⟨k, hk, hkm, hrk⟩
      · exact Or.inl hrk

/-- MEASURE2:6 (Th6): Cumulative union sequence F is monotone: n < m → F.n ⊆ F.m. -/
theorem th6 {X S N F : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hne : S ≠ ∅)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (h0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ∪ FUNCT_1.apply F n)
    {n m : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u}))
    (hnm : n <ᵉ m) :
    FUNCT_1.apply F n ⊆ FUNCT_1.apply F m := by
  intro r hr
  obtain ⟨k, hk, hkn, hrk⟩ := (th5 hS hne hN hF h0 hstep r n hn).mp hr
  refine (th5 hS hne hN hF h0 hstep r m hm).mpr ⟨k, hk, ?_, hrk⟩
  exact XXREAL_0.th2 (XREAL_0.real_isExtReal (mem_NAT_isReal hk))
    (XREAL_0.real_isExtReal (mem_NAT_isReal hn))
    (XREAL_0.real_isExtReal (mem_NAT_isReal hm)) hkn hnm.1

/-- MEASURE2:7 (Th7): If G is cumulative union of N and F.(n+1) = N.(n+1) \ G.n,
then n ≤ m → F.n ⊆ G.m. -/
theorem th7 {X S N G F : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hne : S ≠ ∅)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S)
    (hG : FUNCT_2.isFunctionOf G NUMBERS.NAT S)
    (_hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hG0 : FUNCT_1.apply G (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hGstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply G (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ∪ FUNCT_1.apply G n)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hFstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply G n)
    {n m : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u}))
    (hnm : n ≤ᵉ m) :
    FUNCT_1.apply F n ⊆ FUNCT_1.apply G m := by
  have hFnSubNn : FUNCT_1.apply F n ⊆ FUNCT_1.apply N n := by
    rcases NAT_1.th6 (mem_NAT_nat hn) with rfl | ⟨k, hk, rfl⟩
    · rw [hF0]
    · rw [hFstep k (nat_mem_NAT hk)]; exact XBOOLE_1.th36
  intro r hr
  exact (th5 hS hne hN hG hG0 hGstep r m hm).mpr ⟨n, hn, hnm, hFnSubNn r hr⟩

/-- MEASURE2:8 (Th8): Existence of F with F.0 = N.0 and F.(n+1) = N.(n+1) \ G.n. -/
theorem th8 {X S N G : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (hG : FUNCT_2.isFunctionOf G NUMBERS.NAT S) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}) ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
        FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply G n := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if n = ∅ then FUNCT_1.apply N ∅ else FUNCT_1.apply N n \ FUNCT_1.apply G (natPred n)
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ S := by
    intro n hn; dsimp [g]
    by_cases h0 : n = ∅
    · rw [ite_eq_left h0]; exact funcOf_apply_mem hS.2.1 hN NUMBERS.zero_mem_NAT
    · rw [ite_eq_right h0]
      obtain ⟨k, hk, rfl⟩ := nat_pred_exists (mem_NAT_nat hn) h0
      rw [natPred_succ hk]
      exact MEASURE1.th6 (sigmaField_isFieldSubset hS)
        (funcOf_apply_mem hS.2.1 hN hn) (funcOf_apply_mem hS.2.1 hG (nat_mem_NAT hk))
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT S g hg
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hFapp ∅ NUMBERS.zero_mem_NAT]; dsimp [g]; rw [ite_eq_left rfl]
  · intro n hn
    have hnat := mem_NAT_nat hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural hnat one_isNatural)
    rw [hFapp _ hn1]; dsimp [g]
    rw [ite_eq_right (nat_add_one_ne_zero hnat), natPred_succ hnat]

/-- MEASURE2:9: Existence of F with F.0 = ∅ and F.(n+1) = N.0 \ N.n. -/
theorem th9 {X S N : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = ∅ ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
        FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (∅ : TarskiSet.{u}) \ FUNCT_1.apply N n := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if n = ∅ then ∅ else FUNCT_1.apply N ∅ \ FUNCT_1.apply N (natPred n)
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ S := by
    intro n hn; dsimp [g]
    by_cases h0 : n = ∅
    · rw [ite_eq_left h0]; exact PROB_1.th4 (sigmaField_isFieldSubset hS)
    · rw [ite_eq_right h0]
      obtain ⟨k, hk, rfl⟩ := nat_pred_exists (mem_NAT_nat hn) h0
      rw [natPred_succ hk]
      exact MEASURE1.th6 (sigmaField_isFieldSubset hS)
        (funcOf_apply_mem hS.2.1 hN NUMBERS.zero_mem_NAT) (funcOf_apply_mem hS.2.1 hN (nat_mem_NAT hk))
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT S g hg
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hFapp ∅ NUMBERS.zero_mem_NAT]; dsimp [g]; rw [ite_eq_left rfl]
  · intro n hn
    have hnat := mem_NAT_nat hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural hnat one_isNatural)
    rw [hFapp _ hn1]; dsimp [g]
    rw [ite_eq_right (nat_add_one_ne_zero hnat), natPred_succ hnat]

/-- MEASURE2:10 (Th10): Pairwise disjointness of the disjointified sequence F. -/
theorem th10 {X S N G F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S)
    (hG : FUNCT_2.isFunctionOf G NUMBERS.NAT S)
    (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hG0 : FUNCT_1.apply G (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hGstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply G (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ∪ FUNCT_1.apply G n)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hFstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply G n)
    {n m : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u}))
    (hnm : n <ᵉ m) :
    XBOOLE_0.misses (FUNCT_1.apply F n) (FUNCT_1.apply F m) := by
  have hmne : m ≠ ∅ := by
    intro h; rw [h] at hnm
    exact hnm.2 ((nat_le_zero_iff (mem_NAT_nat hn)).mp hnm.1)
  obtain ⟨k, hk, rfl⟩ := nat_pred_exists (mem_NAT_nat hm) hmne
  have hnk : n ≤ᵉ k := (NAT_1.th13 (mem_NAT_nat hn) hk).mp hnm
  have hsub : FUNCT_1.apply F n ⊆ FUNCT_1.apply G k :=
    th7 hS.1 hS.2.1 hN hG hF hG0 hGstep hF0 hFstep hn (nat_mem_NAT hk) hnk
  rw [hFstep k (nat_mem_NAT hk), XBOOLE_0.def7]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def4, XBOOLE_0.def5]
  exact ⟨fun ⟨hxFn, _, hnxGk⟩ => absurd (hsub x hxFn) hnxGk, fun h => absurd h (not_mem_empty x)⟩

-- ============================================================================
-- Theorems 11–16: Countable Subadditivity, Surjections, Null Sets
-- ============================================================================

/-- MEASURE2:11 (Th11): Countable subadditivity of sigma_Measure: M.(union T) ≤ SUM (M * F). -/
theorem th11 {X S M T F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : MEASURE1.isSigmaMeasure S M)
    (_hT : isNMeasureFam X S T) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hTrng : T = RELAT_1.rng F) :
    FUNCT_1.apply M (TARSKI.union T) ≤ᵉ SUPINF_2.SUMF (RELAT_1.comp F M) := by
  obtain ⟨G, hG, hG0, hGstep⟩ := th4 hS hF
  obtain ⟨H, hH, hH0, hHstep⟩ := th8 hS hF hG
  have hHsep : MEASURE1.isSepSequence S H := by
    refine ⟨hH, ?_⟩
    intro x y hxy
    by_cases hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})
    · by_cases hy : y ∈ (NUMBERS.NAT : TarskiSet.{u})
      · rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (mem_NAT_isReal hx))
            (XREAL_0.real_isExtReal (mem_NAT_isReal hy)) with hle | hle
        · exact th10 hS hF hG hH hG0 hGstep hH0 hHstep hx hy ⟨hle, hxy⟩
        · exact XBOOLE_0.misses_symm (th10 hS hF hG hH hG0 hGstep hH0 hHstep hy hx ⟨hle, Ne.symm hxy⟩)
      · have hnd : y ∉ RELAT_1.dom H := by rw [funcOf_dom hS.2.1 hH]; exact hy
        rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_1.th65
    · have hnd : x ∉ RELAT_1.dom H := by rw [funcOf_dom hS.2.1 hH]; exact hx
      rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_0.misses_symm XBOOLE_1.th65
  have hHsubF : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → FUNCT_1.apply H n ⊆ FUNCT_1.apply F n := by
    intro n hn
    rcases NAT_1.th6 (mem_NAT_nat hn) with rfl | ⟨k, hk, rfl⟩
    · rw [hH0]
    · rw [hHstep k (nat_mem_NAT hk)]; exact XBOOLE_1.th36
  have hunion : TARSKI.union (RELAT_1.rng H) = TARSKI.union (RELAT_1.rng F) := by
    apply eq_of_mem; intro x
    rw [TARSKI.def4, TARSKI.def4]
    constructor
    · rintro ⟨A, hxA, hA⟩
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hH.1.1.2).mp hA
      have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := funcOf_dom hS.2.1 hH ▸ hn
      exact ⟨FUNCT_1.apply F n, hHsubF n hnN x hxA,
        (FUNCT_1.def3 hF.1.1.2).mpr ⟨n, (funcOf_dom hS.2.1 hF).symm ▸ hnN, rfl⟩⟩
    · rintro ⟨A, hxA, hA⟩
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hA
      have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := funcOf_dom hS.2.1 hF ▸ hn
      -- Take minimal k with x ∈ F.k via NAT_1.sch_Min
      obtain ⟨k, hk, hxk, hmin⟩ := NAT_1.sch_Min (fun m => x ∈ FUNCT_1.apply F m)
        ⟨n, mem_NAT_nat hnN, hxA⟩
      have hk_in := nat_mem_NAT hk
      have hxHk : x ∈ FUNCT_1.apply H k := by
        rcases NAT_1.th6 hk with rfl | ⟨j, hj, rfl⟩
        · rw [hH0]; exact hxk
        · rw [hHstep j (nat_mem_NAT hj), XBOOLE_0.def5]
          refine ⟨hxk, ?_⟩
          intro hxGj
          obtain ⟨i, hi, hij, hxi⟩ := (th5 hS.1 hS.2.1 hF hG hG0 hGstep x j (nat_mem_NAT hj)).mp hxGj
          have hle_j : (j +ᶜ FUNCT_3.one) ≤ᵉ i := hmin i (mem_NAT_nat hi) hxi
          have hlt : j <ᵉ (j +ᶜ FUNCT_3.one) := by
            have h := XREAL_1.th8 zero_isReal one_isReal (nat_isReal hj) (nat_isReal hj)
              zero_lt_one (XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hj)))
            rw [real_zero_add (nat_isReal hj),
                XCMPLX_0.add_comm (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex (nat_isReal hj))] at h
            exact h
          have hj_lt_i : j <ᵉ i :=
            ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hj))
               (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hj one_isNatural)))
               (XREAL_0.real_isExtReal (mem_NAT_isReal hi)) hlt.1 hle_j,
             fun heq => hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hj))
               (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hj one_isNatural)))
               hlt.1 (heq ▸ hle_j))⟩
          exact hj_lt_i.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hj))
            (XREAL_0.real_isExtReal (mem_NAT_isReal hi)) hj_lt_i.1 hij)
      exact ⟨FUNCT_1.apply H k, hxHk,
        (FUNCT_1.def3 hH.1.1.2).mpr ⟨k, (funcOf_dom hS.2.1 hH).symm ▸ hk_in, rfl⟩⟩
  have hsum : SUPINF_2.SUMF (RELAT_1.comp H M) = FUNCT_1.apply M (TARSKI.union T) := by
    rw [hTrng, ← hunion]
    exact hM.2.2.1 H hHsep
  rw [← hsum]
  refine SUPINF_2.th43 (comp_isFunctionOf hS.2.1 extREAL_ne_empty hH hM.1)
    (comp_isFunctionOf hS.2.1 extREAL_ne_empty hF hM.1) ?_
  intro n hn
  rw [comp_apply hS.2.1 extREAL_ne_empty hH hM.1 hn,
      comp_apply hS.2.1 extREAL_ne_empty hF hM.1 hn]
  exact MEASURE1.th31 hS hM (funcOf_apply_mem hS.2.1 hH hn)
    (funcOf_apply_mem hS.2.1 hF hn) (hHsubF n hn)

/-- MEASURE2:12 (Th12): Every N_Measure_fam of S is the range of some F : Function of NAT, S. -/
theorem th12 {X S T : TarskiSet.{u}}
    (_hS : PROB_1.isSigmaField X S) (hT : isNMeasureFam X S T) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧ T = RELAT_1.rng F := by
  obtain ⟨f, hf, hdom, hsub⟩ := (CARD_3.th93 T).mp hT.1.2.2
  obtain ⟨A0, hA0⟩ := XBOOLE_0.th7 hT.1.2.1
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if FUNCT_1.apply f n ∈ T then FUNCT_1.apply f n else A0
  have hg_pos : ∀ n, FUNCT_1.apply f n ∈ T → g n = FUNCT_1.apply f n := fun _ h => ite_eq_left h
  have hg_neg : ∀ n, FUNCT_1.apply f n ∉ T → g n = A0 := fun _ h => ite_eq_right h
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ S := by
    intro n _
    by_cases h : FUNCT_1.apply f n ∈ T
    · rw [hg_pos n h]; exact hT.2 _ h
    · rw [hg_neg n h]; exact hT.2 _ hA0
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT S g hg
  refine ⟨F, hF, ?_⟩
  apply eq_of_mem; intro y
  rw [FUNCT_1.def3 hF.1.1.2, funcOf_dom _hS.2.1 hF]
  constructor
  · intro hy
    obtain ⟨n, hn, hfn⟩ := (FUNCT_1.def3 hf.2).mp (hsub y hy)
    have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := by change n ∈ ORDINAL1.omega; rw [← hdom]; exact hn
    have hfnT : FUNCT_1.apply f n ∈ T := hfn ▸ hy
    exact ⟨n, hnN, by rw [hFapp n hnN, hg_pos n hfnT, ← hfn]⟩
  · rintro ⟨n, hn, rfl⟩
    rw [hFapp n hn]
    by_cases h : FUNCT_1.apply f n ∈ T
    · rw [hg_pos n h]; exact h
    · rw [hg_neg n h]; exact hA0

/-- MEASURE2:13 (Th13): If F.0 = ∅, F.(n+1) = N.0 \ N.n, and N.(n+1) ⊆ N.n,
then F.n ⊆ F.(n+1) for all n. -/
theorem th13 {N F : TarskiSet.{u}}
    (_hN : FUNCT_1.isFunction N) (_hF : FUNCT_1.isFunction F)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = ∅)
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (∅ : TarskiSet.{u}) \ FUNCT_1.apply N n ∧
      FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ⊆ FUNCT_1.apply N n)
    (n : TarskiSet.{u}) (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    FUNCT_1.apply F n ⊆ FUNCT_1.apply F (n +ᶜ FUNCT_3.one) := by
  rcases NAT_1.th6 (mem_NAT_nat hn) with rfl | ⟨k, hk, rfl⟩
  · rw [hF0]; exact XBOOLE_1.th2
  · have hk_in := nat_mem_NAT hk
    rw [(hstep k hk_in).1, (hstep (k +ᶜ FUNCT_3.one) hn).1]
    exact XBOOLE_1.th34 (hstep k hk_in).2

/-- MEASURE2:14: Countable union of measure-zero sets is measure-zero. -/
theorem th14 {X S M T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : MEASURE1.isSigmaMeasure S M)
    (hT : isNMeasureFam X S T)
    (hz : ∀ A, A ∈ T → MEASURE1.isSigmaMeasureZero S M A) :
    MEASURE1.isSigmaMeasureZero S M (TARSKI.union T) := by
  obtain ⟨F, hF, hTrng⟩ := th12 hS hT
  have huS : TARSKI.union T ∈ S := (th2 hS hT).2
  have hC := comp_isFunctionOf hS.2.1 extREAL_ne_empty hF hM.1
  have hCnn := th1 hS hM hF
  have hC0 : ∀ r, r ∈ (NUMBERS.NAT : TarskiSet.{u}) → (∅ : TarskiSet.{u}) ≤ᵉ r →
      FUNCT_1.apply (RELAT_1.comp F M) r = ∅ := by
    intro r hr _
    rw [comp_apply hS.2.1 extREAL_ne_empty hF hM.1 hr]
    have hFrT : FUNCT_1.apply F r ∈ T := by
      rw [hTrng]
      exact (FUNCT_1.def3 hF.1.1.2).mpr ⟨r, (funcOf_dom hS.2.1 hF).symm ▸ hr, rfl⟩
    exact (hz _ hFrT).2
  have hsum0 : SUPINF_2.SUMF (RELAT_1.comp F M) = ∅ := by
    rw [SUPINF_2.th48 hC hCnn ORDINAL1.empty_isNatural hC0,
        (SUPINF_2.th44 hC).1,
        hC0 ∅ NUMBERS.zero_mem_NAT (XXREAL_0.le_refl zero_isExtReal)]
  have hle : FUNCT_1.apply M (TARSKI.union T) ≤ᵉ (∅ : TarskiSet.{u}) := by
    rw [← hsum0]; exact th11 hS hM hT hF hTrng
  have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply M (TARSKI.union T) :=
    (MEASURE1.def2 hS.2.1 hM.1).mp hM.2.1 (TARSKI.union T) huS
  exact ⟨huS, XXREAL_0.th1 (funcOf_apply_isExtReal hM.1 huS) zero_isExtReal hle hge⟩

/-- MEASURE2:15: If some member of T is measure-zero, then meet T is measure-zero. -/
theorem th15 {X S M T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : MEASURE1.isSigmaMeasure S M)
    (hT : isNMeasureFam X S T)
    (hex : ∃ A, A ∈ T ∧ MEASURE1.isSigmaMeasureZero S M A) :
    MEASURE1.isSigmaMeasureZero S M (SETFAM_1.meet T) := by
  obtain ⟨A, hAT, hAz⟩ := hex
  exact MEASURE1.th36 hS hM (th2 hS hT).1 hAz (SETFAM_1.th3 hAT)

/-- MEASURE2:16: If every member of T is measure-zero, then meet T is measure-zero. -/
theorem th16 {X S M T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : MEASURE1.isSigmaMeasure S M)
    (hT : isNMeasureFam X S T)
    (hz : ∀ A, A ∈ T → MEASURE1.isSigmaMeasureZero S M A) :
    MEASURE1.isSigmaMeasureZero S M (SETFAM_1.meet T) := by
  obtain ⟨A, hAT⟩ := XBOOLE_0.th7 hT.1.2.1
  exact th15 hS hM hT ⟨A, hAT, hz A hAT⟩

-- ============================================================================
-- Def2 (non-decreasing), Def3 (non-increasing), Registrations, Theorems 17–23
-- ============================================================================

/-- MEASURE2:def 2 (Def2): IT is non-decreasing for N_Measure_fam of S. -/
def isNonDecreasing (S IT : TarskiSet.{u}) : Prop :=
  ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧ IT = RELAT_1.rng F ∧
    ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F n ⊆ FUNCT_1.apply F (n +ᶜ FUNCT_3.one)

theorem def2 (S IT : TarskiSet.{u}) :
    isNonDecreasing S IT ↔
      ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧ IT = RELAT_1.rng F ∧
        ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
          FUNCT_1.apply F n ⊆ FUNCT_1.apply F (n +ᶜ FUNCT_3.one) := Iff.rfl

/-- Registration: Existence of a non-decreasing N_Measure_fam of S. -/
theorem reg_nonDecreasing_exists {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ T, isNMeasureFam X S T ∧ isNonDecreasing S T := by
  have h0S : (∅ : TarskiSet.{u}) ∈ S := PROB_1.th4 (sigmaField_isFieldSubset hS)
  let F := FUNCOP_1.mapsTo (NUMBERS.NAT : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S := mapsTo_isFunctionOf h0S
  refine ⟨RELAT_1.rng F, ⟨MEASURE1.th23 hS hF, funcOf_rng_sub hF⟩, F, hF, rfl, ?_⟩
  intro n hn
  have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural)
  rw [FUNCOP_1.th7 hn, FUNCOP_1.th7 hn1]

/-- MEASURE2:def 3 (Def3): IT is non-increasing for N_Measure_fam of S. -/
def isNonIncreasing (S IT : TarskiSet.{u}) : Prop :=
  ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧ IT = RELAT_1.rng F ∧
    ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) ⊆ FUNCT_1.apply F n

theorem def3 (S IT : TarskiSet.{u}) :
    isNonIncreasing S IT ↔
      ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧ IT = RELAT_1.rng F ∧
        ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
          FUNCT_1.apply F (n +ᶜ FUNCT_3.one) ⊆ FUNCT_1.apply F n := Iff.rfl

/-- Registration: Existence of a non-increasing N_Measure_fam of S. -/
theorem reg_nonIncreasing_exists {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ T, isNMeasureFam X S T ∧ isNonIncreasing S T := by
  have h0S : (∅ : TarskiSet.{u}) ∈ S := PROB_1.th4 (sigmaField_isFieldSubset hS)
  let F := FUNCOP_1.mapsTo (NUMBERS.NAT : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S := mapsTo_isFunctionOf h0S
  refine ⟨RELAT_1.rng F, ⟨MEASURE1.th23 hS hF, funcOf_rng_sub hF⟩, F, hF, rfl, ?_⟩
  intro n hn
  have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural)
  rw [FUNCOP_1.th7 hn, FUNCOP_1.th7 hn1]

/-- MEASURE2:17: For non-increasing N, the difference sequence F.(n+1) = N.0 \ N.n
has non-decreasing range. -/
theorem th17 {X S N F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = ∅)
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (∅ : TarskiSet.{u}) \ FUNCT_1.apply N n ∧
      FUNCT_1.apply N (n +ᶜ FUNCT_3.one) ⊆ FUNCT_1.apply N n) :
    isNMeasureFam X S (RELAT_1.rng F) ∧ isNonDecreasing S (RELAT_1.rng F) :=
  ⟨⟨MEASURE1.th23 hS hF, funcOf_rng_sub hF⟩,
   F, hF, rfl, fun n hn => th13 hN.1.1 hF.1.1 hF0 hstep n hn⟩

/-- MEASURE2:18 (Th18): Monotonicity by induction: (∀ n, N.n ⊆ N.(n+1)) → n ≤ m → N.n ⊆ N.m. -/
theorem th18 {N : TarskiSet.{u}} (_hN : FUNCT_1.isFunction N)
    (hinc : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply N n ⊆ FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    {m n : TarskiSet.{u}} (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u})) (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u}))
    (hnm : n ≤ᵉ m) :
    FUNCT_1.apply N n ⊆ FUNCT_1.apply N m := by
  obtain ⟨k, hk, rfl⟩ := NAT_1.th10 (mem_NAT_nat hn) (mem_NAT_nat hm) hnm
  refine NAT_1.sch_NatInd (fun j => FUNCT_1.apply N n ⊆ FUNCT_1.apply N (n +ᶜ j)) ?_ ?_ k hk
  · rw [real_add_zero (mem_NAT_isReal hn)]
  · intro j hj ih
    have hnj := NAT_1.add_isNatural (mem_NAT_nat hn) hj
    have hassoc : n +ᶜ (j +ᶜ FUNCT_3.one) = (n +ᶜ j) +ᶜ FUNCT_3.one :=
      XCMPLX_1.th1 (XREAL_0.real_isComplex (mem_NAT_isReal hn))
        (XREAL_0.real_isComplex (nat_isReal hj))
        (XREAL_0.real_isComplex one_isReal)
    rw [hassoc]
    exact XBOOLE_1.th1 ih (hinc (n +ᶜ j) (nat_mem_NAT hnj))

/-- MEASURE2:19 (Th19): Disjointness of F.(n+1) = N.(n+1) \ N.n for non-decreasing N. -/
theorem th19 {N F : TarskiSet.{u}}
    (hN : FUNCT_1.isFunction N) (_hF : FUNCT_1.isFunction F)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply N n ∧
      FUNCT_1.apply N n ⊆ FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    {n m : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) (hm : m ∈ (NUMBERS.NAT : TarskiSet.{u}))
    (hnm : n <ᵉ m) :
    XBOOLE_0.misses (FUNCT_1.apply F n) (FUNCT_1.apply F m) := by
  have hmne : m ≠ ∅ := by
    intro h; rw [h] at hnm
    exact hnm.2 ((nat_le_zero_iff (mem_NAT_nat hn)).mp hnm.1)
  obtain ⟨k, hk, rfl⟩ := nat_pred_exists (mem_NAT_nat hm) hmne
  have hnk : n ≤ᵉ k := (NAT_1.th13 (mem_NAT_nat hn) hk).mp hnm
  have hFnSubNn : FUNCT_1.apply F n ⊆ FUNCT_1.apply N n := by
    rcases NAT_1.th6 (mem_NAT_nat hn) with rfl | ⟨j, hj, rfl⟩
    · rw [hF0]
    · rw [(hstep j (nat_mem_NAT hj)).1]; exact XBOOLE_1.th36
  have hNnSubNk : FUNCT_1.apply N n ⊆ FUNCT_1.apply N k :=
    th18 hN (fun j hj => (hstep j hj).2) (nat_mem_NAT hk) hn hnk
  have hsub : FUNCT_1.apply F n ⊆ FUNCT_1.apply N k := XBOOLE_1.th1 hFnSubNn hNnSubNk
  rw [(hstep k (nat_mem_NAT hk)).1, XBOOLE_0.def7]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def4, XBOOLE_0.def5]
  exact ⟨fun ⟨hxFn, _, hnxNk⟩ => absurd (hsub x hxFn) hnxNk, fun h => absurd h (not_mem_empty x)⟩

/-- MEASURE2:20 (Th20): union (rng F) = union (rng N) for the disjointification F of non-decreasing N. -/
theorem th20 {X S N F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply N n ∧
      FUNCT_1.apply N n ⊆ FUNCT_1.apply N (n +ᶜ FUNCT_3.one)) :
    TARSKI.union (RELAT_1.rng F) = TARSKI.union (RELAT_1.rng N) := by
  have hFnSubNn : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → FUNCT_1.apply F n ⊆ FUNCT_1.apply N n := by
    intro n hn
    rcases NAT_1.th6 (mem_NAT_nat hn) with rfl | ⟨j, hj, rfl⟩
    · rw [hF0]
    · rw [(hstep j (nat_mem_NAT hj)).1]; exact XBOOLE_1.th36
  apply eq_of_mem; intro x
  rw [TARSKI.def4, TARSKI.def4]
  constructor
  · rintro ⟨A, hxA, hA⟩
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hA
    have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := funcOf_dom hS.2.1 hF ▸ hn
    exact ⟨FUNCT_1.apply N n, hFnSubNn n hnN x hxA,
      (FUNCT_1.def3 hN.1.1.2).mpr ⟨n, (funcOf_dom hS.2.1 hN).symm ▸ hnN, rfl⟩⟩
  · rintro ⟨A, hxA, hA⟩
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hN.1.1.2).mp hA
    have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := funcOf_dom hS.2.1 hN ▸ hn
    obtain ⟨k, hk, hxk, hmin⟩ := NAT_1.sch_Min (fun m => x ∈ FUNCT_1.apply N m)
      ⟨n, mem_NAT_nat hnN, hxA⟩
    have hxFk : x ∈ FUNCT_1.apply F k := by
      rcases NAT_1.th6 hk with rfl | ⟨j, hj, rfl⟩
      · rw [hF0]; exact hxk
      · rw [(hstep j (nat_mem_NAT hj)).1, XBOOLE_0.def5]
        refine ⟨hxk, fun hxj => ?_⟩
        have hle : (j +ᶜ FUNCT_3.one) ≤ᵉ j := hmin j hj hxj
        have hlt : j <ᵉ (j +ᶜ FUNCT_3.one) := by
          have h := XREAL_1.th8 zero_isReal one_isReal (nat_isReal hj) (nat_isReal hj)
            zero_lt_one (XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hj)))
          rw [real_zero_add (nat_isReal hj),
              XCMPLX_0.add_comm (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex (nat_isReal hj))] at h
          exact h
        exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hj))
          (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hj one_isNatural))) hlt.1 hle)
    exact ⟨FUNCT_1.apply F k, hxFk,
      (FUNCT_1.def3 hF.1.1.2).mpr ⟨k, (funcOf_dom hS.2.1 hF).symm ▸ nat_mem_NAT hk, rfl⟩⟩

/-- MEASURE2:21 (Th21): Disjointification F of non-decreasing N is a Sep_Sequence of S. -/
theorem th21 {X S N F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S)
    (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply N n ∧
      FUNCT_1.apply N n ⊆ FUNCT_1.apply N (n +ᶜ FUNCT_3.one)) :
    MEASURE1.isSepSequence S F := by
  refine ⟨hF, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})
  · by_cases hy : y ∈ (NUMBERS.NAT : TarskiSet.{u})
    · rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (mem_NAT_isReal hx))
          (XREAL_0.real_isExtReal (mem_NAT_isReal hy)) with hle | hle
      · exact th19 hN.1.1 hF.1.1 hF0 hstep hx hy ⟨hle, hxy⟩
      · exact XBOOLE_0.misses_symm (th19 hN.1.1 hF.1.1 hF0 hstep hy hx ⟨hle, Ne.symm hxy⟩)
    · have hnd : y ∉ RELAT_1.dom F := by rw [funcOf_dom hS.2.1 hF]; exact hy
      rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_1.th65
  · have hnd : x ∉ RELAT_1.dom F := by rw [funcOf_dom hS.2.1 hF]; exact hx
    rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_0.misses_symm XBOOLE_1.th65

/-- MEASURE2:22: Recovering N from its disjointification F: N.(n+1) = F.(n+1) ∪ N.n. -/
theorem th22 {X S N F : TarskiSet.{u}}
    (_hS : PROB_1.isSigmaField X S)
    (_hN : FUNCT_2.isFunctionOf N NUMBERS.NAT S) (_hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}))
    (hstep : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = FUNCT_1.apply N (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply N n ∧
      FUNCT_1.apply N n ⊆ FUNCT_1.apply N (n +ᶜ FUNCT_3.one)) :
    FUNCT_1.apply N (∅ : TarskiSet.{u}) = FUNCT_1.apply F (∅ : TarskiSet.{u}) ∧
    ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply N (n +ᶜ FUNCT_3.one) = FUNCT_1.apply F (n +ᶜ FUNCT_3.one) ∪ FUNCT_1.apply N n := by
  refine ⟨hF0.symm, fun n hn => ?_⟩
  rw [(hstep n hn).1, XBOOLE_0.union_comm]
  exact XBOOLE_1.th45 (hstep n hn).2

/-- MEASURE2:23: Continuity of sigma_Measure from below:
for non-decreasing F : Function of NAT, S, M.(union rng F) = sup (rng (M * F)). -/
theorem th23 {X S M F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : MEASURE1.isSigmaMeasure S M)
    (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S)
    (hinc : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply F n ⊆ FUNCT_1.apply F (n +ᶜ FUNCT_3.one)) :
    FUNCT_1.apply M (TARSKI.union (RELAT_1.rng F)) = XXREAL_2.sup (RELAT_1.rng (RELAT_1.comp F M)) := by
  obtain ⟨G, hG, hG0, hGstep⟩ := th3 hS hF
  have hboth : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply G (n +ᶜ FUNCT_3.one) = FUNCT_1.apply F (n +ᶜ FUNCT_3.one) \ FUNCT_1.apply F n ∧
      FUNCT_1.apply F n ⊆ FUNCT_1.apply F (n +ᶜ FUNCT_3.one) :=
    fun n hn => ⟨hGstep n hn, hinc n hn⟩
  have hGsep : MEASURE1.isSepSequence S G := th21 hS hF hG hG0 hboth
  have hunion : TARSKI.union (RELAT_1.rng G) = TARSKI.union (RELAT_1.rng F) :=
    th20 hS hF hG hG0 hboth
  have hMG := comp_isFunctionOf hS.2.1 extREAL_ne_empty hG hM.1
  have hMF := comp_isFunctionOf hS.2.1 extREAL_ne_empty hF hM.1
  have hSer_eq : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      FUNCT_1.apply (SUPINF_2.SerF (RELAT_1.comp G M)) n =
      FUNCT_1.apply (RELAT_1.comp F M) n := by
    intro n hn
    refine NAT_1.sch_NatInd
      (fun k => FUNCT_1.apply (SUPINF_2.SerF (RELAT_1.comp G M)) k =
                FUNCT_1.apply (RELAT_1.comp F M) k)
      ?_ ?_ n (mem_NAT_nat hn)
    · rw [(SUPINF_2.th44 hMG).1,
          comp_apply hS.2.1 extREAL_ne_empty hG hM.1 NUMBERS.zero_mem_NAT,
          comp_apply hS.2.1 extREAL_ne_empty hF hM.1 NUMBERS.zero_mem_NAT, hG0]
    · intro k hk ih
      have hk_in := nat_mem_NAT hk
      have hk1 := nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)
      rw [(SUPINF_2.th44 hMG).2 k hk, ih,
          comp_apply hS.2.1 extREAL_ne_empty hF hM.1 hk_in,
          comp_apply hS.2.1 extREAL_ne_empty hG hM.1 hk1,
          comp_apply hS.2.1 extREAL_ne_empty hF hM.1 hk1,
          hGstep k hk_in]
      have hdisj : XBOOLE_0.misses (FUNCT_1.apply F k)
          (FUNCT_1.apply F (k +ᶜ FUNCT_3.one) \ FUNCT_1.apply F k) :=
        XBOOLE_0.misses_symm XBOOLE_1.th79
      have hu : FUNCT_1.apply F k ∪ (FUNCT_1.apply F (k +ᶜ FUNCT_3.one) \ FUNCT_1.apply F k) =
          FUNCT_1.apply F (k +ᶜ FUNCT_3.one) := (XBOOLE_1.th45 (hinc k hk_in)).symm
      rw [← MEASURE1.th30 hS hM (funcOf_apply_mem hS.2.1 hF hk_in)
            (MEASURE1.th6 (sigmaField_isFieldSubset hS)
              (funcOf_apply_mem hS.2.1 hF hk1) (funcOf_apply_mem hS.2.1 hF hk_in)) hdisj, hu]
  have hSerF := (SUPINF_2.def11 hMG).1
  have hrng_eq : RELAT_1.rng (SUPINF_2.SerF (RELAT_1.comp G M)) = RELAT_1.rng (RELAT_1.comp F M) := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hSerF.1.1.2, FUNCT_1.def3 hMF.1.1.2,
        funcOf_dom extREAL_ne_empty hSerF, funcOf_dom extREAL_ne_empty hMF]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, hSer_eq n hn⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, (hSer_eq n hn).symm⟩
  calc FUNCT_1.apply M (TARSKI.union (RELAT_1.rng F))
      = FUNCT_1.apply M (TARSKI.union (RELAT_1.rng G)) := by rw [hunion]
    _ = SUPINF_2.SUMF (RELAT_1.comp G M) := (hM.2.2.1 G hGsep).symm
    _ = XXREAL_2.sup (RELAT_1.rng (SUPINF_2.SerF (RELAT_1.comp G M))) := rfl
    _ = XXREAL_2.sup (RELAT_1.rng (RELAT_1.comp F M)) := by rw [hrng_eq]

end MEASURE2
