module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.ARYTM_0
public import MizarCCL.XREAL_0
public import MizarCCL.BINOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.SETWOP_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.RLSUB_2
public import MizarCCL.RLVECT_2
public import MizarCCL.RLVECT_3

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/

/-!
# Mizar RLVECT_4 — Linear Independence and Spans of Small Sets in Real Linear Spaces

Lean 4 translation of Mizar article `RLVECT_4` (`vendor/mml/rlvect_4.miz`,
"Linear Independence of Subset of Family of Subset" / small-set linear
independence and spans in real linear spaces by Eugeniusz Kusak & Wojciech Leonczuk).
Covers `sch_LambdaSep3` and all 39 theorems (`th1`–`th39`).
-/

@[expose] public section

namespace RLVECT_4

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp zero_isReal

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => Or.inr ((TARSKI.def1 _ _).mp h),
      fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff _).mp)
        (fun h0 => (TARSKI.def1 _ _).mpr h0)⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNat

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ zero_mem_REAL)

private theorem mem_elem {V : STRUCT_0.OneSorted.{u}} {v : TarskiSet.{u}}
    (hv : v ∈ V.carrier) : STRUCT_0.isElement v V :=
  SUBSET_1.isElement_of hv

private theorem elem_mem {V : STRUCT_0.OneSorted.{u}} (hne : V.carrier ≠ ∅)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V) : v ∈ V.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hv

private theorem zero_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hV.1 V.zeroF_elem

private theorem add_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x : TarskiSet.{u}} :
    ALGSTR_0.neg V.toAddLoopStr x ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.neg_isElement V.toAddLoopStr x)

private theorem sub_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr x y ∈ V.carrier :=
  add_mem hV hx (neg_mem hV)

private theorem smul_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) :
    RLVECT_1.smul V a x ∈ V.carrier :=
  FUNCT_2.th5 V.Mult_isFunctionOf hV.1 (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 a).mp ha, hx⟩)

private theorem lc_apply_isReal {V : STRUCT_0.ZeroStr.{u}} {L v : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V L) (hv : v ∈ V.carrier) :
    XREAL_0.isReal (FUNCT_1.apply L v) :=
  (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1 REAL_ne_empty hv)

private theorem rls_hab {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isAbelian V.toAddMagma := hV.2.1
private theorem rls_hadd {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isAddAssociative V.toAddMagma := hV.2.2.1
private theorem rls_hrz {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isRightZeroed V.toAddLoopStr := hV.2.2.2.1
private theorem rls_hrc {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    ALGSTR_0.isRightComplementable V.toAddLoopStr := hV.2.2.2.2.1
private theorem rls_hvs {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isVectorDistributive V ∧ RLVECT_1.isScalarDistributive V ∧
    RLVECT_1.isScalarAssociative V ∧ RLVECT_1.isScalarUnital V := hV.2.2.2.2.2

private theorem vdist {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a v w : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : RLVECT_1.VECTOR V v) (hw : RLVECT_1.VECTOR V w) :
    RLVECT_1.smul V a (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V a w) :=
  hV.2.2.2.2.2.1 a v w ha hv hw

private theorem sdist {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a b v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hv : RLVECT_1.VECTOR V v) :
    RLVECT_1.smul V (a +ᶜ b) v =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V b v) :=
  hV.2.2.2.2.2.2.1 a b v ha hb hv

private theorem sassoc {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a b v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hv : RLVECT_1.VECTOR V v) :
    RLVECT_1.smul V a (RLVECT_1.smul V b v) = RLVECT_1.smul V (a *ᶜ b) v :=
  (hV.2.2.2.2.2.2.2.1 a b v ha hb hv).symm

private theorem sunital {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V v) :
    RLVECT_1.smul V FUNCT_3.one v = v :=
  hV.2.2.2.2.2.2.2.2 v hv

-- Real arithmetic helpers
private theorem real_neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_mem_REAL, ARYTM_0.opp_zero]

private theorem real_add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ((XREAL_0.def1 a).mp ha) zero_mem_REAL,
      ARYTM_0.th11 ((XREAL_0.def1 a).mp ha) zero_mem_REAL rfl]

private theorem real_zero_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a :=
  (XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex ha)).trans
    (real_add_zero ha)

private theorem real_add_comm {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a +ᶜ b = b +ᶜ a :=
  XCMPLX_0.add_comm (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)

private theorem real_add_assoc {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a +ᶜ b) +ᶜ c = a +ᶜ (b +ᶜ c) :=
  (XCMPLX_1.th1 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)
    (XREAL_0.real_isComplex hc)).symm

private theorem real_mul_comm {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a *ᶜ b = b *ᶜ a :=
  XCMPLX_0.mul_comm (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)

private theorem real_mul_assoc {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a *ᶜ b) *ᶜ c = a *ᶜ (b *ᶜ c) :=
  (XCMPLX_1.th4 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)
    (XREAL_0.real_isComplex hc)).symm

private theorem real_mul_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ((XREAL_0.def1 a).mp ha) ((XREAL_0.def1 _).mp one_isReal),
      ARYTM_0.th19 ((XREAL_0.def1 a).mp ha) ((XREAL_0.def1 _).mp one_isReal) rfl]

private theorem real_one_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    FUNCT_3.one *ᶜ a = a :=
  (real_mul_comm one_isReal ha).trans (real_mul_one ha)

private theorem real_mul_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  rw [XCMPLX_0.mul_real ((XREAL_0.def1 a).mp ha) zero_mem_REAL,
      ARYTM_0.th12 ((XREAL_0.def1 a).mp ha) zero_mem_REAL rfl]

private theorem real_zero_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) *ᶜ a = ∅ :=
  (real_mul_comm zero_isReal ha).trans (real_mul_zero ha)

private theorem real_neg_eq_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : -ᶜ a = (∅ : TarskiSet.{u})) : a = ∅ := by
  have h1 : -ᶜ (-ᶜ a) = a := XCMPLX_0.neg_involutive (XREAL_0.real_isComplex ha)
  rw [h] at h1
  exact h1.symm.trans real_neg_zero

private theorem real_add_neg_self {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ (-ᶜ a) = ∅ :=
  XCMPLX_0.def6 (XREAL_0.real_isComplex ha)

private theorem real_sub_eq_zero_iff {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a -ᶜ b = (∅ : TarskiSet.{u}) ↔ a = b := by
  constructor
  · intro h
    have h1 : (a -ᶜ b) +ᶜ b = a := (XCMPLX_1.th27 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)).symm
    rw [h, real_zero_add hb] at h1
    exact h1.symm
  · rintro rfl
    exact XCMPLX_1.th14 (XREAL_0.real_isComplex ha)

private theorem real_mul_eq_zero_iff {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a *ᶜ b = (∅ : TarskiSet.{u}) ↔ a = ∅ ∨ b = ∅ :=
  ⟨XCMPLX_1.th6 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb),
   fun h => h.elim (fun h0 => h0 ▸ real_zero_mul hb) (fun h0 => h0 ▸ real_mul_zero ha)⟩

private theorem real_mul_neg {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a *ᶜ (-ᶜ b) = -ᶜ (a *ᶜ b) := by
  rw [real_mul_comm ha (XREAL_0.neg_isReal hb),
      XCMPLX_1.th174 (XREAL_0.real_isComplex hb) (XREAL_0.real_isComplex ha),
      real_mul_comm hb ha]

private theorem real_inv_mul_cancel {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hne : a ≠ ∅) :
    XCMPLX_0.inv a *ᶜ a = FUNCT_3.one := by
  have h1 := (XCMPLX_0.def7 (XREAL_0.real_isComplex ha)).1 hne
  exact (real_mul_comm (XREAL_0.inv_isReal ha) ha).trans h1

-- ============================================================================
-- Scheme LambdaSep3 & Existence of Small Linear Combinations (Th37 - Th39)
-- ============================================================================

/-- Mizar `RLVECT_4:sch 1` (`LambdaSep3`):
    Given distinct `A1, A2, A3 ∈ D`, values `B1, B2, B3 ∈ R`, and a default function `F : D → R`,
    there exists a function `f : D → R` with `f(A1) = B1`, `f(A2) = B2`, `f(A3) = B3`,
    and `f(x) = F(x)` for all `x ∈ D \ {A1, A2, A3}`. -/
theorem sch_LambdaSep3 {D R A1 A2 A3 B1 B2 B3 : TarskiSet.{u}}
    {F : TarskiSet.{u} → TarskiSet.{u}}
    (_hR : R ≠ ∅) (hA1 : A1 ∈ D) (hA2 : A2 ∈ D) (hA3 : A3 ∈ D)
    (hB1 : B1 ∈ R) (hB2 : B2 ∈ R) (hB3 : B3 ∈ R)
    (hF : ∀ x, x ∈ D → F x ∈ R)
    (h12 : A1 ≠ A2) (h13 : A1 ≠ A3) (h23 : A2 ≠ A3) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f D R ∧
      FUNCT_1.apply f A1 = B1 ∧ FUNCT_1.apply f A2 = B2 ∧ FUNCT_1.apply f A3 = B3 ∧
      ∀ x, x ∈ D → x ≠ A1 → x ≠ A2 → x ≠ A3 → FUNCT_1.apply f x = F x := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if x = A1 then B1 else if x = A2 then B2 else if x = A3 then B3 else F x
  have hG : ∀ x, x ∈ D → G x ∈ R := by
    intro x hx
    dsimp only [G]
    by_cases h1 : x = A1
    · rw [ite_eq_left h1]; exact hB1
    · rw [ite_eq_right h1]
      by_cases h2 : x = A2
      · rw [ite_eq_left h2]; exact hB2
      · rw [ite_eq_right h2]
        by_cases h3 : x = A3
        · rw [ite_eq_left h3]; exact hB3
        · rw [ite_eq_right h3]; exact hF x hx
  rcases FUNCT_2.sch_Lambda1 D R G hG with ⟨f, hf, happ⟩
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [happ A1 hA1]; dsimp only [G]; simp
  · rw [happ A2 hA2]; dsimp only [G]; simp [h12.symm]
  · rw [happ A3 hA3]; dsimp only [G]; simp [h13.symm, h23.symm]
  · intro x hx hx1 hx2 hx3
    rw [happ x hx]; dsimp only [G]; simp [hx1, hx2, hx3]

/-- Mizar `RLVECT_4:37`: For any `v ∈ V` and `a ∈ ℝ`, there exists a linear combination `L`
    of `{v}` with `L.v = a`. -/
theorem th37 {V : RLVECT_1.RLSStruct.{u}} (_hV : RLVECT_1.isRealLinearSpace V)
    {v a : TarskiSet.{u}} (hv : v ∈ V.carrier) (ha : XREAL_0.isReal a) :
    ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.singleton v) L ∧
      FUNCT_1.apply L v = a := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} := fun x => if x = v then a else ∅
  have hG : ∀ x, x ∈ V.carrier → G x ∈ NUMBERS.REAL := by
    intro x _; dsimp only [G]
    by_cases h1 : x = v
    · rw [ite_eq_left h1]; exact (XREAL_0.def1 a).mp ha
    · rw [ite_eq_right h1]; exact zero_mem_REAL
  rcases FUNCT_2.sch_Lambda1 V.carrier NUMBERS.REAL G hG with ⟨L, hLfn, happ⟩
  have hCsub : RLVECT_2.Carrier V.toOneSorted L ⊆ TARSKI.singleton v := by
    intro x hx
    rcases (RLVECT_2.mem_Carrier_iff).mp hx with ⟨hxV, hne⟩
    rw [happ x hxV] at hne
    dsimp only [G] at hne
    by_cases hxv : x = v
    · exact (TARSKI.def1 v x).mpr hxv
    · rw [ite_eq_right hxv] at hne; exact absurd rfl hne
  have hLC : RLVECT_2.isLinearCombination V.toZeroStr L := by
    refine ⟨hLfn, TARSKI.singleton v, ?_, ?_⟩
    · exact SETWISEO.singleton_mem_Fin_aux hv
    · intro x hxV hxnot
      rw [happ x hxV]; dsimp only [G]
      rw [ite_eq_right (fun h => hxnot ((TARSKI.def1 v x).mpr h))]
  exact ⟨L, ⟨hLC, hCsub⟩, by rw [happ v hv]; dsimp only [G]; simp⟩

/-- Mizar `RLVECT_4:38`: For `v1 ≠ v2 ∈ V` and `a, b ∈ ℝ`, there exists a linear combination `L`
    of `{v1, v2}` with `L.v1 = a` and `L.v2 = b`. -/
theorem th38 {V : RLVECT_1.RLSStruct.{u}} (_hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 a b : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier)
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h12 : v1 ≠ v2) :
    ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.upair v1 v2) L ∧
      FUNCT_1.apply L v1 = a ∧ FUNCT_1.apply L v2 = b := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} := fun x => if x = v1 then a else if x = v2 then b else ∅
  have hG : ∀ x, x ∈ V.carrier → G x ∈ NUMBERS.REAL := by
    intro x _; dsimp only [G]
    by_cases h1 : x = v1
    · rw [ite_eq_left h1]; exact (XREAL_0.def1 a).mp ha
    · rw [ite_eq_right h1]
      by_cases h2 : x = v2
      · rw [ite_eq_left h2]; exact (XREAL_0.def1 b).mp hb
      · rw [ite_eq_right h2]; exact zero_mem_REAL
  rcases FUNCT_2.sch_Lambda1 V.carrier NUMBERS.REAL G hG with ⟨L, hLfn, happ⟩
  have hCsub : RLVECT_2.Carrier V.toOneSorted L ⊆ TARSKI.upair v1 v2 := by
    intro x hx
    rcases (RLVECT_2.mem_Carrier_iff).mp hx with ⟨hxV, hne⟩
    rw [happ x hxV] at hne; dsimp only [G] at hne
    by_cases h1 : x = v1
    · exact (TARSKI.def2 v1 v2 x).mpr (Or.inl h1)
    · by_cases h2 : x = v2
      · exact (TARSKI.def2 v1 v2 x).mpr (Or.inr h2)
      · rw [ite_eq_right h1, ite_eq_right h2] at hne; exact absurd rfl hne
  have hTfin : TARSKI.upair v1 v2 ∈ FINSUB_1.Fin V.carrier := by
    have heq : TARSKI.upair v1 v2 = TARSKI.singleton v1 ∪ TARSKI.singleton v2 := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, TARSKI.def1]
    rw [heq]; exact SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hv1) (SETWISEO.singleton_mem_Fin_aux hv2)
  have hLC : RLVECT_2.isLinearCombination V.toZeroStr L := by
    refine ⟨hLfn, TARSKI.upair v1 v2, hTfin, ?_⟩
    intro x hxV hxnot
    rw [happ x hxV]; dsimp only [G]
    rw [ite_eq_right (fun h => hxnot ((TARSKI.def2 v1 v2 x).mpr (Or.inl h))),
        ite_eq_right (fun h => hxnot ((TARSKI.def2 v1 v2 x).mpr (Or.inr h)))]
  refine ⟨L, ⟨hLC, hCsub⟩, ?_, ?_⟩
  · rw [happ v1 hv1]; dsimp only [G]; simp
  · rw [happ v2 hv2]; dsimp only [G]; simp [h12.symm]

/-- Mizar `RLVECT_4:39`: For distinct `v1, v2, v3 ∈ V` and `a, b, c ∈ ℝ`, there exists a
    linear combination `L` of `{v1, v2, v3}` with `L.v1 = a`, `L.v2 = b`, `L.v3 = c`. -/
theorem th39 {V : RLVECT_1.RLSStruct.{u}} (_hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 v3 a b c : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier)
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr (ENUMSET1.enumset3 v1 v2 v3) L ∧
      FUNCT_1.apply L v1 = a ∧ FUNCT_1.apply L v2 = b ∧ FUNCT_1.apply L v3 = c := by
  rcases sch_LambdaSep3 (D := V.carrier) (R := NUMBERS.REAL) (F := fun _ => ∅)
    REAL_ne_empty hv1 hv2 hv3 ((XREAL_0.def1 a).mp ha) ((XREAL_0.def1 b).mp hb)
    ((XREAL_0.def1 c).mp hc) (fun _ _ => zero_mem_REAL) h12 h13 h23 with
    ⟨L, hLfn, ha1, ha2, ha3, hrest⟩
  have hTfin : ENUMSET1.enumset3 v1 v2 v3 ∈ FINSUB_1.Fin V.carrier := by
    have heq : ENUMSET1.enumset3 v1 v2 v3 = (TARSKI.singleton v1 ∪ TARSKI.singleton v2) ∪ TARSKI.singleton v3 := by
      apply TARSKI.extensionality; intro x
      rw [ENUMSET1.def1, XBOOLE_0.def3, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def1]
      exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr), fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun h3 => Or.inr (Or.inr h3))⟩
    rw [heq]
    exact SETWISEO.union_mem_Fin
      (SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hv1) (SETWISEO.singleton_mem_Fin_aux hv2))
      (SETWISEO.singleton_mem_Fin_aux hv3)
  have hCsub : RLVECT_2.Carrier V.toOneSorted L ⊆ ENUMSET1.enumset3 v1 v2 v3 := by
    intro x hx
    rcases (RLVECT_2.mem_Carrier_iff).mp hx with ⟨hxV, hne⟩
    by_cases h1 : x = v1
    · exact (ENUMSET1.def1 v1 v2 v3 x).mpr (Or.inl h1)
    · by_cases h2 : x = v2
      · exact (ENUMSET1.def1 v1 v2 v3 x).mpr (Or.inr (Or.inl h2))
      · by_cases h3 : x = v3
        · exact (ENUMSET1.def1 v1 v2 v3 x).mpr (Or.inr (Or.inr h3))
        · exact absurd (hrest x hxV h1 h2 h3) hne
  have hLC : RLVECT_2.isLinearCombination V.toZeroStr L := by
    refine ⟨hLfn, ENUMSET1.enumset3 v1 v2 v3, hTfin, ?_⟩
    intro x hxV hxnot
    have h1 : x ≠ v1 := fun h => hxnot ((ENUMSET1.def1 v1 v2 v3 x).mpr (Or.inl h))
    have h2 : x ≠ v2 := fun h => hxnot ((ENUMSET1.def1 v1 v2 v3 x).mpr (Or.inr (Or.inl h)))
    have h3 : x ≠ v3 := fun h => hxnot ((ENUMSET1.def1 v1 v2 v3 x).mpr (Or.inr (Or.inr h)))
    exact hrest x hxV h1 h2 h3
  exact ⟨L, ⟨hLC, hCsub⟩, ha1, ha2, ha3⟩

-- ============================================================================
-- Section 1: Basic Vector & Coset Identities (Th1 - Th5)
-- ============================================================================

/-- Mizar `RLVECT_4:1`: Seven cancellation identities for addition and subtraction. -/
theorem th1 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v w) v = w ∧
    ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma w v) v = w ∧
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V.toAddLoopStr v v) w = w ∧
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V.toAddLoopStr w v) v = w ∧
    ALGSTR_0.add V.toAddMagma v (ALGSTR_0.sub V.toAddLoopStr w v) = w ∧
    ALGSTR_0.add V.toAddMagma w (ALGSTR_0.sub V.toAddLoopStr v v) = w ∧
    ALGSTR_0.sub V.toAddLoopStr v (ALGSTR_0.sub V.toAddLoopStr v w) = w := by
  have hvE := mem_elem hv
  have hwE := mem_elem hw
  have hab := rls_hab hV
  have hadd := rls_hadd hV
  have hrz := rls_hrz hV
  have hrc := rls_hrc hV
  have hsub_vv : ALGSTR_0.sub V.toAddLoopStr v v = STRUCT_0.zero V.toZeroStr :=
    RLVECT_1.th15 hadd hrz hrc hvE
  have hsub_wv_v : ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V.toAddLoopStr w v) v = w := by
    unfold ALGSTR_0.sub
    rw [hadd w _ v hwE (ALGSTR_0.neg_isElement V.toAddLoopStr v) hvE,
        hab _ v (ALGSTR_0.neg_isElement V.toAddLoopStr v) hvE,
        (RLVECT_1.th5 hadd hrz hrc hvE).1, hrz w hwE]
  have h1 : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v w) v = w := by
    unfold ALGSTR_0.sub
    rw [hab v w hvE hwE, hadd w v _ hwE hvE (ALGSTR_0.neg_isElement V.toAddLoopStr v),
        (RLVECT_1.th5 hadd hrz hrc hvE).1, hrz w hwE]
  have h2 : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma w v) v = w := by
    rw [hab w v hwE hvE]; exact h1
  have h3 : ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V.toAddLoopStr v v) w = w := by
    rw [hsub_vv, hab _ w (mem_elem (zero_mem hV)) hwE, hrz w hwE]
  have h5 : ALGSTR_0.add V.toAddMagma v (ALGSTR_0.sub V.toAddLoopStr w v) = w := by
    rw [hab v _ hvE (mem_elem (sub_mem hV hw))]; exact hsub_wv_v
  have h6 : ALGSTR_0.add V.toAddMagma w (ALGSTR_0.sub V.toAddLoopStr v v) = w := by
    rw [hsub_vv, hrz w hwE]
  have h7 : ALGSTR_0.sub V.toAddLoopStr v (ALGSTR_0.sub V.toAddLoopStr v w) = w := by
    change ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.sub V.toAddLoopStr v w)) = w
    rw [RLVECT_1.th33 hadd hrz hrc hvE hwE]
    exact h5
  exact ⟨h1, h2, h3, hsub_wv_v, h5, h6, h7⟩

/-- Mizar `RLVECT_4:2`: `v1 - w = v2 - w → v1 = v2`. -/
theorem th2 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 w : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hw : w ∈ V.carrier)
    (heq : ALGSTR_0.sub V.toAddLoopStr v1 w = ALGSTR_0.sub V.toAddLoopStr v2 w) :
    v1 = v2 := by
  have h1 := (th1 hV hw hv1).2.2.2.1
  have h2 := (th1 hV hw hv2).2.2.2.1
  rw [← h1, heq, h2]

/-- Mizar `RLVECT_4:3`: `-(a * v) = (-a) * v`. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : v ∈ V.carrier) :
    ALGSTR_0.neg V.toAddLoopStr (RLVECT_1.smul V a v) = RLVECT_1.smul V (-ᶜ a) v :=
  (RLVECT_1.th25 hV ha (mem_elem hv)).symm.trans (RLVECT_1.th24 hV ha (mem_elem hv))

/-- Mizar `RLVECT_4:4`: `W1 is Subspace of W2 → v + W1 ⊆ v + W2`. -/
theorem th4 {V W1 W2 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (h12 : RLSUB_1.isSubspace W1 W2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    RLSUB_1.coset V v W1 ⊆ RLSUB_1.coset V v W2 := by
  intro x hx
  rcases (RLSUB_1.th63 hV h1 (mem_elem hv)).mp hx with ⟨u, hu, rfl⟩
  exact (RLSUB_1.th63 hV h2 (mem_elem hv)).mpr ⟨u, h12.2.1 u hu, rfl⟩

/-- Mizar `RLVECT_4:5`: `u ∈ v + W → v + W = u + W`. -/
theorem th5 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {u v : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hu : u ∈ RLSUB_1.coset V v W) :
    RLSUB_1.coset V v W = RLSUB_1.coset V u W :=
  (RLSUB_1.th78 hV hW ⟨v, mem_elem hv, rfl⟩ (mem_elem (RLSUB_1.th63 hV hW (mem_elem hv) |>.mp hu |> fun ⟨_, huW, heq⟩ => heq ▸ add_mem hV hv (hW.2.1 _ huW)))).mp hu

-- ============================================================================
-- Section 2: 3-Element SumLC and Linear Independence (Th6 - Th7)
-- ============================================================================

/-- Mizar `RLVECT_4:6`: For distinct `u, v, w ∈ V` and a linear combination `L` of `{u, v, w}`,
    `Sum(L) = L.u * u + L.v * v + L.w * w`. -/
theorem th6 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v w L : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hL : RLVECT_2.isLinearCombinationOf V.toZeroStr (ENUMSET1.enumset3 u v w) L) :
    RLVECT_2.SumLC V L =
      ALGSTR_0.add V.toAddMagma
        (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (FUNCT_1.apply L u) u)
          (RLVECT_1.smul V (FUNCT_1.apply L v) v))
        (RLVECT_1.smul V (FUNCT_1.apply L w) w) := by
  have hLuR := lc_apply_isReal hL.1 hu
  have hLvR := lc_apply_isReal hL.1 hv
  have hLwR := lc_apply_isReal hL.1 hw
  rcases th38 hV hu hv hLuR hLvR huv with ⟨L1, hL1, hL1u, hL1v⟩
  rcases th37 hV hw hLwR with ⟨L2, hL2, hL2w⟩
  have hL12 : L = RLVECT_2.lcAdd V.toOneSorted L1 L2 := by
    apply RLVECT_2.lc_ext hL.1 (RLVECT_2.lcAdd_isLinearCombination hL1.1 hL2.1)
    intro x hx
    rw [(RLVECT_2.lcAdd_spec V.toOneSorted L1 L2).2.2 x hx]
    by_cases hxu : x = u
    · rw [hxu]
      have h20 : FUNCT_1.apply L2 u = ∅ := (RLVECT_2.th19 hu).mpr fun h =>
        huw ((TARSKI.def1 w u).mp (hL2.2 u h))
      rw [hL1u, h20, real_add_zero hLuR]
    · by_cases hxv : x = v
      · rw [hxv]
        have h20 : FUNCT_1.apply L2 v = ∅ := (RLVECT_2.th19 hv).mpr fun h =>
          hvw ((TARSKI.def1 w v).mp (hL2.2 v h))
        rw [hL1v, h20, real_add_zero hLvR]
      · by_cases hxw : x = w
        · rw [hxw]
          have h10 : FUNCT_1.apply L1 w = ∅ := (RLVECT_2.th19 hw).mpr fun h =>
            ((TARSKI.def2 u v w).mp (hL1.2 w h)).elim (fun h1 => huw h1.symm) (fun h2 => hvw h2.symm)
          rw [h10, hL2w, real_zero_add hLwR]
        · have h0 : FUNCT_1.apply L x = ∅ := (RLVECT_2.th19 hx).mpr fun h => by
            rcases (ENUMSET1.def1 u v w x).mp (hL.2 x h) with rfl | rfl | rfl
            · exact hxu rfl
            · exact hxv rfl
            · exact hxw rfl
          have h10 : FUNCT_1.apply L1 x = ∅ := (RLVECT_2.th19 hx).mpr fun h =>
            ((TARSKI.def2 u v x).mp (hL1.2 x h)).elim hxu hxv
          have h20 : FUNCT_1.apply L2 x = ∅ := (RLVECT_2.th19 hx).mpr fun h =>
            hxw ((TARSKI.def1 w x).mp (hL2.2 x h))
          rw [h0, h10, h20, real_add_zero zero_isReal]
  have hSum := congrArg (RLVECT_2.SumLC V) hL12
  rw [hSum, RLVECT_3.th1 hV hL1.1 hL2.1, RLVECT_2.th33 hV hu hv huv hL1,
      RLVECT_2.th32 hV hw hL2, hL1u, hL1v, hL2w]

/-- Mizar `RLVECT_4:7`: `u, v, w` are pairwise distinct and `{u, v, w}` is linearly independent
    iff `a * u + b * v + c * w = 0.V → a = 0 ∧ b = 0 ∧ c = 0`. -/
theorem th7 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v w : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u v w)) ↔
      (∀ a b c, XREAL_0.isReal a → XREAL_0.isReal b → XREAL_0.isReal c →
        ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V b v))
          (RLVECT_1.smul V c w) = STRUCT_0.zero V.toZeroStr →
        a = ∅ ∧ b = ∅ ∧ c = ∅) := by
  constructor
  · rintro ⟨huv, huw, hvw, hind⟩ a b c ha hb hc hsum
    rcases th39 hV hu hv hw ha hb hc huv huw hvw with ⟨L, hL, hLu, hLv, hLw⟩
    have hSum0 : RLVECT_2.SumLC V L = STRUCT_0.zero V.toZeroStr := by
      rw [th6 hV hu hv hw huv huw hvw hL, hLu, hLv, hLw]; exact hsum
    have hC0 := hind L hL hSum0
    have hnot : ∀ x, x ∈ V.carrier → FUNCT_1.apply L x = ∅ := fun x hx =>
      (RLVECT_2.th19 hx).mpr (by rw [hC0]; exact (XBOOLE_0.empty_iff x).mp)
    exact ⟨hLu ▸ hnot u hu, hLv ▸ hnot v hv, hLw ▸ hnot w hw⟩
  · intro hall
    have huv : u ≠ v := by
      rintro rfl
      have hsum : ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V FUNCT_3.one u) (RLVECT_1.smul V (-ᶜ FUNCT_3.one) u))
          (RLVECT_1.smul V ∅ w) = STRUCT_0.zero V.toZeroStr := by
        rw [RLVECT_1.th10 hV zero_isReal (mem_elem hw) (Or.inl rfl),
            rls_hrz hV _ (mem_elem (add_mem hV (smul_mem hV one_isReal hu) (smul_mem hV neg_one_isReal hu))),
            ← sdist hV one_isReal neg_one_isReal (mem_elem hu),
            real_add_neg_self one_isReal,
            RLVECT_1.th10 hV zero_isReal (mem_elem hu) (Or.inl rfl)]
      exact one_ne_zero (hall FUNCT_3.one (-ᶜ FUNCT_3.one) ∅ one_isReal neg_one_isReal zero_isReal hsum).1
    have huw : u ≠ w := by
      rintro rfl
      have hsum : ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V FUNCT_3.one u) (RLVECT_1.smul V ∅ v))
          (RLVECT_1.smul V (-ᶜ FUNCT_3.one) u) = STRUCT_0.zero V.toZeroStr := by
        rw [RLVECT_1.th10 hV zero_isReal (mem_elem hv) (Or.inl rfl),
            rls_hrz hV _ (mem_elem (smul_mem hV one_isReal hu)),
            ← sdist hV one_isReal neg_one_isReal (mem_elem hu),
            real_add_neg_self one_isReal,
            RLVECT_1.th10 hV zero_isReal (mem_elem hu) (Or.inl rfl)]
      exact one_ne_zero (hall FUNCT_3.one ∅ (-ᶜ FUNCT_3.one) one_isReal zero_isReal neg_one_isReal hsum).1
    have hvw : v ≠ w := by
      rintro rfl
      have hsum : ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ∅ u) (RLVECT_1.smul V FUNCT_3.one v))
          (RLVECT_1.smul V (-ᶜ FUNCT_3.one) v) = STRUCT_0.zero V.toZeroStr := by
        rw [RLVECT_1.th10 hV zero_isReal (mem_elem hu) (Or.inl rfl),
            rls_hab hV _ _ (mem_elem (zero_mem hV)) (mem_elem (smul_mem hV one_isReal hv)),
            rls_hrz hV _ (mem_elem (smul_mem hV one_isReal hv)),
            ← sdist hV one_isReal neg_one_isReal (mem_elem hv),
            real_add_neg_self one_isReal,
            RLVECT_1.th10 hV zero_isReal (mem_elem hv) (Or.inl rfl)]
      exact one_ne_zero (hall ∅ FUNCT_3.one (-ᶜ FUNCT_3.one) zero_isReal one_isReal neg_one_isReal hsum).2.1
    refine ⟨huv, huw, hvw, fun L hL hsum => ?_⟩
    rw [th6 hV hu hv hw huv huw hvw hL] at hsum
    have ⟨hLu, hLv, hLw⟩ := hall _ _ _
      (lc_apply_isReal hL.1 hu) (lc_apply_isReal hL.1 hv) (lc_apply_isReal hL.1 hw) hsum
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (XBOOLE_0.empty_iff x).mp⟩
    have hxC := (RLVECT_2.mem_Carrier_iff).mp hx
    rcases (ENUMSET1.def1 u v w x).mp (hL.2 x hx) with rfl | rfl | rfl
    · exact absurd hLu hxC.2
    · exact absurd hLv hxC.2
    · exact absurd hLw hxC.2

-- ============================================================================
-- Section 3: Spans and Cosets of 1-, 2-, and 3-Element Sets (Th8 - Th16)
-- ============================================================================

/-- Mizar `RLVECT_4:8`: `x ∈ Lin{v} ↔ ∃ a ∈ ℝ, x = a * v`. -/
theorem th8 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v x : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    x ∈ (RLVECT_3.Lin hV (TARSKI.singleton v)).carrier ↔
      ∃ a, XREAL_0.isReal a ∧ x = RLVECT_1.smul V a v := by
  rw [RLVECT_3.th14 hV]
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨FUNCT_1.apply L v, lc_apply_isReal hL.1 hv, RLVECT_2.th32 hV hv hL⟩
  · rintro ⟨a, ha, rfl⟩
    rcases th37 hV hv ha with ⟨L, hL, hLv⟩
    exact ⟨L, hL, by rw [RLVECT_2.th32 hV hv hL, hLv]⟩

/-- Mizar `RLVECT_4:9`: `v ∈ Lin{v}`. -/
theorem th9 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    v ∈ (RLVECT_3.Lin hV (TARSKI.singleton v)).carrier :=
  RLVECT_3.th15 hV (fun x hx => by rw [(TARSKI.def1 v x).mp hx]; exact hv) ((TARSKI.def1 v v).mpr rfl)

/-- Mizar `RLVECT_4:10`: `x ∈ v + Lin{w} ↔ ∃ a ∈ ℝ, x = v + a * w`. -/
theorem th10 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v w x : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    x ∈ RLSUB_1.coset V v (RLVECT_3.Lin hV (TARSKI.singleton w)) ↔
      ∃ a, XREAL_0.isReal a ∧ x = ALGSTR_0.add V.toAddMagma v (RLVECT_1.smul V a w) := by
  rw [RLSUB_1.th63 hV (RLVECT_3.Lin_isSubspace hV (TARSKI.singleton w)) (mem_elem hv)]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases (th8 hV hw).mp hu with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨RLVECT_1.smul V a w, (th8 hV hw).mpr ⟨a, ha, rfl⟩, rfl⟩

/-- Mizar `RLVECT_4:11`: `x ∈ Lin{w1, w2} ↔ ∃ a b ∈ ℝ, x = a * w1 + b * w2`. -/
theorem th11 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {w1 w2 x : TarskiSet.{u}} (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) :
    x ∈ (RLVECT_3.Lin hV (TARSKI.upair w1 w2)).carrier ↔
      ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
        x = ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a w1) (RLVECT_1.smul V b w2) := by
  by_cases h12 : w1 = w2
  · subst h12
    have hup : TARSKI.upair w1 w1 = TARSKI.singleton w1 := ENUMSET1.th29
    rw [hup, th8 hV hw1]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ∅, ha, zero_isReal, by
        rw [RLVECT_1.th10 hV zero_isReal (mem_elem hw1) (Or.inl rfl),
            rls_hrz hV _ (mem_elem (smul_mem hV ha hw1))]⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a +ᶜ b, XREAL_0.add_isReal ha hb, (sdist hV ha hb (mem_elem hw1)).symm⟩
  · rw [RLVECT_3.th14 hV]
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨FUNCT_1.apply L w1, FUNCT_1.apply L w2,
        lc_apply_isReal hL.1 hw1, lc_apply_isReal hL.1 hw2,
        RLVECT_2.th33 hV hw1 hw2 h12 hL⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      rcases th38 hV hw1 hw2 ha hb h12 with ⟨L, hL, hL1, hL2⟩
      exact ⟨L, hL, by rw [RLVECT_2.th33 hV hw1 hw2 h12 hL, hL1, hL2]⟩

/-- Mizar `RLVECT_4:12`: `w1 ∈ Lin{w1, w2} ∧ w2 ∈ Lin{w1, w2}`. -/
theorem th12 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {w1 w2 : TarskiSet.{u}} (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) :
    w1 ∈ (RLVECT_3.Lin hV (TARSKI.upair w1 w2)).carrier ∧
    w2 ∈ (RLVECT_3.Lin hV (TARSKI.upair w1 w2)).carrier := by
  have hsub : TARSKI.upair w1 w2 ⊆ V.carrier := fun x hx =>
    ((TARSKI.def2 w1 w2 x).mp hx).elim (fun h => h ▸ hw1) (fun h => h ▸ hw2)
  exact ⟨RLVECT_3.th15 hV hsub ((TARSKI.def2 w1 w2 w1).mpr (Or.inl rfl)),
         RLVECT_3.th15 hV hsub ((TARSKI.def2 w1 w2 w2).mpr (Or.inr rfl))⟩

/-- Mizar `RLVECT_4:13`: `x ∈ v + Lin{w1, w2} ↔ ∃ a b ∈ ℝ, x = v + a * w1 + b * w2`. -/
theorem th13 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v w1 w2 x : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) :
    x ∈ RLSUB_1.coset V v (RLVECT_3.Lin hV (TARSKI.upair w1 w2)) ↔
      ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
        x = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v (RLVECT_1.smul V a w1))
          (RLVECT_1.smul V b w2) := by
  rw [RLSUB_1.th63 hV (RLVECT_3.Lin_isSubspace hV (TARSKI.upair w1 w2)) (mem_elem hv)]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases (th11 hV hw1 hw2).mp hu with ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb,
      (rls_hadd hV v _ _ (mem_elem hv) (mem_elem (smul_mem hV ha hw1)) (mem_elem (smul_mem hV hb hw2))).symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a w1) (RLVECT_1.smul V b w2),
      (th11 hV hw1 hw2).mpr ⟨a, b, ha, hb, rfl⟩,
      rls_hadd hV v _ _ (mem_elem hv) (mem_elem (smul_mem hV ha hw1)) (mem_elem (smul_mem hV hb hw2))⟩

/-- Mizar `RLVECT_4:14`: `x ∈ Lin{v1, v2, v3} ↔ ∃ a b c ∈ ℝ, x = a * v1 + b * v2 + c * v3`. -/
theorem th14 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 v3 x : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier) :
    x ∈ (RLVECT_3.Lin hV (ENUMSET1.enumset3 v1 v2 v3)).carrier ↔
      ∃ a b c, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ XREAL_0.isReal c ∧
        x = ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v1) (RLVECT_1.smul V b v2))
          (RLVECT_1.smul V c v3) := by
  by_cases h12 : v1 = v2
  · subst h12
    have htr : ENUMSET1.enumset3 v1 v1 v3 = TARSKI.upair v1 v3 := by
      apply TARSKI.extensionality; intro y
      rw [ENUMSET1.def1, TARSKI.def2]; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inl Or.inr), fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2))⟩
    rw [htr, th11 hV hv1 hv3]
    constructor
    · rintro ⟨a, c, ha, hc, rfl⟩
      exact ⟨a, ∅, c, ha, zero_isReal, hc, by
        rw [RLVECT_1.th10 hV zero_isReal (mem_elem hv1) (Or.inl rfl),
            rls_hrz hV _ (mem_elem (smul_mem hV ha hv1))]⟩
    · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
      exact ⟨a +ᶜ b, c, XREAL_0.add_isReal ha hb, hc, by
        rw [sdist hV ha hb (mem_elem hv1)]⟩
  · by_cases h13 : v1 = v3
    · subst h13
      have htr : ENUMSET1.enumset3 v1 v2 v1 = TARSKI.upair v1 v2 := by
        apply TARSKI.extensionality; intro y
        rw [ENUMSET1.def1, TARSKI.def2]
        exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr Or.inl), fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
      rw [htr, th11 hV hv1 hv2]
      constructor
      · rintro ⟨a, b, ha, hb, rfl⟩
        exact ⟨a, b, ∅, ha, hb, zero_isReal, by
          rw [RLVECT_1.th10 hV zero_isReal (mem_elem hv1) (Or.inl rfl),
              rls_hrz hV _ (mem_elem (add_mem hV (smul_mem hV ha hv1) (smul_mem hV hb hv2)))]⟩
      · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
        refine ⟨a +ᶜ c, b, XREAL_0.add_isReal ha hc, hb, ?_⟩
        rw [sdist hV ha hc (mem_elem hv1),
            rls_hadd hV _ _ _ (mem_elem (smul_mem hV ha hv1)) (mem_elem (smul_mem hV hc hv1))
              (mem_elem (smul_mem hV hb hv2)),
            rls_hab hV _ _ (mem_elem (smul_mem hV hc hv1)) (mem_elem (smul_mem hV hb hv2)),
            ← rls_hadd hV _ _ _ (mem_elem (smul_mem hV ha hv1)) (mem_elem (smul_mem hV hb hv2))
              (mem_elem (smul_mem hV hc hv1))]
    · by_cases h23 : v2 = v3
      · subst h23
        have htr : ENUMSET1.enumset3 v1 v2 v2 = TARSKI.upair v1 v2 := by
          apply TARSKI.extensionality; intro y
          rw [ENUMSET1.def1, TARSKI.def2]
          exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr Or.inr), fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
        rw [htr, th11 hV hv1 hv2]
        constructor
        · rintro ⟨a, b, ha, hb, rfl⟩
          exact ⟨a, b, ∅, ha, hb, zero_isReal, by
            rw [RLVECT_1.th10 hV zero_isReal (mem_elem hv2) (Or.inl rfl),
                rls_hrz hV _ (mem_elem (add_mem hV (smul_mem hV ha hv1) (smul_mem hV hb hv2)))]⟩
        · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
          refine ⟨a, b +ᶜ c, ha, XREAL_0.add_isReal hb hc, ?_⟩
          rw [sdist hV hb hc (mem_elem hv2),
              ← rls_hadd hV _ _ _ (mem_elem (smul_mem hV ha hv1)) (mem_elem (smul_mem hV hb hv2))
                (mem_elem (smul_mem hV hc hv2))]
      · rw [RLVECT_3.th14 hV]
        constructor
        · rintro ⟨L, hL, rfl⟩
          exact ⟨FUNCT_1.apply L v1, FUNCT_1.apply L v2, FUNCT_1.apply L v3,
            lc_apply_isReal hL.1 hv1, lc_apply_isReal hL.1 hv2, lc_apply_isReal hL.1 hv3,
            th6 hV hv1 hv2 hv3 h12 h13 h23 hL⟩
        · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
          rcases th39 hV hv1 hv2 hv3 ha hb hc h12 h13 h23 with ⟨L, hL, h1, h2, h3⟩
          exact ⟨L, hL, by rw [th6 hV hv1 hv2 hv3 h12 h13 h23 hL, h1, h2, h3]⟩

/-- Mizar `RLVECT_4:15`: `w1, w2, w3 ∈ Lin{w1, w2, w3}`. -/
theorem th15 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {w1 w2 w3 : TarskiSet.{u}}
    (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) (hw3 : w3 ∈ V.carrier) :
    w1 ∈ (RLVECT_3.Lin hV (ENUMSET1.enumset3 w1 w2 w3)).carrier ∧
    w2 ∈ (RLVECT_3.Lin hV (ENUMSET1.enumset3 w1 w2 w3)).carrier ∧
    w3 ∈ (RLVECT_3.Lin hV (ENUMSET1.enumset3 w1 w2 w3)).carrier := by
  have hsub : ENUMSET1.enumset3 w1 w2 w3 ⊆ V.carrier := fun x hx => by
    rcases (ENUMSET1.def1 w1 w2 w3 x).mp hx with rfl | rfl | rfl <;> assumption
  exact ⟨RLVECT_3.th15 hV hsub ((ENUMSET1.def1 w1 w2 w3 w1).mpr (Or.inl rfl)),
         RLVECT_3.th15 hV hsub ((ENUMSET1.def1 w1 w2 w3 w2).mpr (Or.inr (Or.inl rfl))),
         RLVECT_3.th15 hV hsub ((ENUMSET1.def1 w1 w2 w3 w3).mpr (Or.inr (Or.inr rfl)))⟩

/-- Mizar `RLVECT_4:16`: `x ∈ v + Lin{w1, w2, w3} ↔ ∃ a b c ∈ ℝ, x = v + a * w1 + b * w2 + c * w3`. -/
theorem th16 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v w1 w2 w3 x : TarskiSet.{u}}
    (hv : v ∈ V.carrier) (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) (hw3 : w3 ∈ V.carrier) :
    x ∈ RLSUB_1.coset V v (RLVECT_3.Lin hV (ENUMSET1.enumset3 w1 w2 w3)) ↔
      ∃ a b c, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ XREAL_0.isReal c ∧
        x = ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma
            (ALGSTR_0.add V.toAddMagma v (RLVECT_1.smul V a w1))
            (RLVECT_1.smul V b w2))
          (RLVECT_1.smul V c w3) := by
  rw [RLSUB_1.th63 hV (RLVECT_3.Lin_isSubspace hV (ENUMSET1.enumset3 w1 w2 w3)) (mem_elem hv)]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases (th14 hV hw1 hw2 hw3).mp hu with ⟨a, b, c, ha, hb, hc, rfl⟩
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    rw [← rls_hadd hV v _ _ (mem_elem hv)
          (mem_elem (add_mem hV (smul_mem hV ha hw1) (smul_mem hV hb hw2)))
          (mem_elem (smul_mem hV hc hw3)),
        ← rls_hadd hV v _ _ (mem_elem hv) (mem_elem (smul_mem hV ha hw1)) (mem_elem (smul_mem hV hb hw2))]
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    refine ⟨ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a w1) (RLVECT_1.smul V b w2))
      (RLVECT_1.smul V c w3), (th14 hV hw1 hw2 hw3).mpr ⟨a, b, c, ha, hb, hc, rfl⟩, ?_⟩
    rw [← rls_hadd hV v _ _ (mem_elem hv)
          (mem_elem (add_mem hV (smul_mem hV ha hw1) (smul_mem hV hb hw2)))
          (mem_elem (smul_mem hV hc hw3)),
        ← rls_hadd hV v _ _ (mem_elem hv) (mem_elem (smul_mem hV ha hw1)) (mem_elem (smul_mem hV hb hw2))]

-- ============================================================================
-- Section 4: Elementary Operations & Linear Independence (Th17 - Th32)
-- ============================================================================

-- Helper: `a * (x - y) = a * x + (-a) * y`
private theorem smul_sub_eq {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a x y : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    RLVECT_1.smul V a (ALGSTR_0.sub V.toAddLoopStr x y) =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a x) (RLVECT_1.smul V (-ᶜ a) y) := by
  unfold ALGSTR_0.sub
  rw [vdist hV ha (mem_elem hx) (ALGSTR_0.neg_isElement V.toAddLoopStr y),
      ← RLVECT_1.th24 hV ha (mem_elem hy)]

/-- Mizar `RLVECT_4:17`: `{u, v}` linearly independent ∧ `u ≠ v` → `{u, v - u}` linearly independent. -/
theorem th17 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (TARSKI.upair u v)) (huv : u ≠ v) :
    RLVECT_3.isLinearlyIndependent V (TARSKI.upair u (ALGSTR_0.sub V.toAddLoopStr v u)) := by
  have hcrit := (RLVECT_3.th13 hV hu hv).mp ⟨huv, hind⟩
  refine ((RLVECT_3.th13 hV hu (sub_mem hV hv)).mpr ?_).2
  intro a b ha hb hsum
  rw [smul_sub_eq hV hb hv hu,
      rls_hab hV (RLVECT_1.smul V b v) (RLVECT_1.smul V (-ᶜ b) u)
        (mem_elem (smul_mem hV hb hv)) (mem_elem (smul_mem hV (XREAL_0.neg_isReal hb) hu)),
      ← rls_hadd hV _ _ _ (mem_elem (smul_mem hV ha hu))
        (mem_elem (smul_mem hV (XREAL_0.neg_isReal hb) hu)) (mem_elem (smul_mem hV hb hv)),
      ← sdist hV ha (XREAL_0.neg_isReal hb) (mem_elem hu)] at hsum
  have ⟨hab0, hb0⟩ := hcrit (a +ᶜ (-ᶜ b)) b (XREAL_0.add_isReal ha (XREAL_0.neg_isReal hb)) hb hsum
  rw [hb0, real_neg_zero, real_add_zero ha] at hab0
  exact ⟨hab0, hb0⟩

/-- Mizar `RLVECT_4:18`: `{u, v}` linearly independent ∧ `u ≠ v` → `{u, v + u}` linearly independent. -/
theorem th18 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (TARSKI.upair u v)) (huv : u ≠ v) :
    RLVECT_3.isLinearlyIndependent V (TARSKI.upair u (ALGSTR_0.add V.toAddMagma v u)) := by
  have hcrit := (RLVECT_3.th13 hV hu hv).mp ⟨huv, hind⟩
  refine ((RLVECT_3.th13 hV hu (add_mem hV hv hu)).mpr ?_).2
  intro a b ha hb hsum
  rw [vdist hV hb (mem_elem hv) (mem_elem hu),
      rls_hab hV (RLVECT_1.smul V b v) (RLVECT_1.smul V b u)
        (mem_elem (smul_mem hV hb hv)) (mem_elem (smul_mem hV hb hu)),
      ← rls_hadd hV _ _ _ (mem_elem (smul_mem hV ha hu))
        (mem_elem (smul_mem hV hb hu)) (mem_elem (smul_mem hV hb hv)),
      ← sdist hV ha hb (mem_elem hu)] at hsum
  have ⟨hab0, hb0⟩ := hcrit (a +ᶜ b) b (XREAL_0.add_isReal ha hb) hb hsum
  rw [hb0, real_add_zero ha] at hab0
  exact ⟨hab0, hb0⟩

/-- Mizar `RLVECT_4:19`: `{u, v}` linearly independent ∧ `u ≠ v` ∧ `a ≠ 0` → `{u, a * v}` linearly independent. -/
theorem th19 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v a : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier)
    (ha : XREAL_0.isReal a) (ha0 : a ≠ ∅)
    (hind : RLVECT_3.isLinearlyIndependent V (TARSKI.upair u v)) (huv : u ≠ v) :
    RLVECT_3.isLinearlyIndependent V (TARSKI.upair u (RLVECT_1.smul V a v)) := by
  have hcrit := (RLVECT_3.th13 hV hu hv).mp ⟨huv, hind⟩
  refine ((RLVECT_3.th13 hV hu (smul_mem hV ha hv)).mpr ?_).2
  intro b c hb hc hsum
  rw [sassoc hV hc ha (mem_elem hv)] at hsum
  have ⟨hb0, hca0⟩ := hcrit b (c *ᶜ a) hb (XREAL_0.mul_isReal hc ha) hsum
  rcases (real_mul_eq_zero_iff hc ha).mp hca0 with hc0 | ha'
  · exact ⟨hb0, hc0⟩
  · exact absurd ha' ha0

/-- Mizar `RLVECT_4:20`: `{u, v}` linearly independent ∧ `u ≠ v` → `{u, -v}` linearly independent. -/
theorem th20 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (TARSKI.upair u v)) (huv : u ≠ v) :
    RLVECT_3.isLinearlyIndependent V (TARSKI.upair u (ALGSTR_0.neg V.toAddLoopStr v)) := by
  have hneg : ALGSTR_0.neg V.toAddLoopStr v = RLVECT_1.smul V (-ᶜ FUNCT_3.one) v :=
    RLVECT_1.th16 hV (mem_elem hv)
  rw [hneg]
  exact th19 hV hu hv neg_one_isReal (fun h => one_ne_zero (real_neg_eq_zero one_isReal h)) hind huv

/-- Mizar `RLVECT_4:21`: `a ≠ b → {a * v, b * v}` is linearly dependent. -/
theorem th21 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a b v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hv : v ∈ V.carrier) (hab : a ≠ b) :
    ¬ RLVECT_3.isLinearlyIndependent V (TARSKI.upair (RLVECT_1.smul V a v) (RLVECT_1.smul V b v)) := by
  intro hind
  by_cases h0 : v = STRUCT_0.zero V.toZeroStr
  · subst h0
    have hsm : RLVECT_1.smul V a (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr :=
      RLVECT_1.th10 hV ha (mem_elem hv) (Or.inr rfl)
    exact (RLVECT_3.th10 hV hind).1 hsm
  · have hne : RLVECT_1.smul V a v ≠ RLVECT_1.smul V b v := by
      intro heq
      have hsub : RLVECT_1.smul V (a -ᶜ b) v = STRUCT_0.zero V.toZeroStr := by
        rw [RLVECT_1.th35 hV ha hb (mem_elem hv), heq]
        exact RLVECT_1.th15 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem (smul_mem hV hb hv))
      rcases RLVECT_1.th11 hV (XREAL_0.sub_isReal ha hb) (mem_elem hv) hsub with hdiff | hv0
      · exact hab ((real_sub_eq_zero_iff ha hb).mp hdiff)
      · exact h0 hv0
    have hcrit := (RLVECT_3.th13 hV (smul_mem hV ha hv) (smul_mem hV hb hv)).mp ⟨hne, hind⟩
    have hsum : ALGSTR_0.add V.toAddMagma
        (RLVECT_1.smul V b (RLVECT_1.smul V a v))
        (RLVECT_1.smul V (-ᶜ a) (RLVECT_1.smul V b v)) = STRUCT_0.zero V.toZeroStr := by
      rw [sassoc hV hb ha (mem_elem hv),
          sassoc hV (XREAL_0.neg_isReal ha) hb (mem_elem hv),
          ← sdist hV (XREAL_0.mul_isReal hb ha) (XREAL_0.mul_isReal (XREAL_0.neg_isReal ha) hb) (mem_elem hv),
          real_mul_comm hb ha, XCMPLX_1.th174 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb),
          real_add_neg_self (XREAL_0.mul_isReal ha hb),
          RLVECT_1.th10 hV zero_isReal (mem_elem hv) (Or.inl rfl)]
    have ⟨hb0, hna0⟩ := hcrit b (-ᶜ a) hb (XREAL_0.neg_isReal ha) hsum
    exact hab ((real_neg_eq_zero ha hna0).trans hb0.symm)

/-- Mizar `RLVECT_4:22`: `a ≠ 1 → {v, a * v}` is linearly dependent. -/
theorem th22 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : v ∈ V.carrier) (ha1 : a ≠ FUNCT_3.one) :
    ¬ RLVECT_3.isLinearlyIndependent V (TARSKI.upair v (RLVECT_1.smul V a v)) := by
  have hv1 : v = RLVECT_1.smul V FUNCT_3.one v := (sunital hV (mem_elem hv)).symm
  conv => arg 1; arg 2; arg 1; rw [hv1]
  exact th21 hV one_isReal ha hv ha1.symm

/-- Mizar `RLVECT_4:23`: `{u, w, v}` lin. ind. (distinct) → `{u, w, v - u}` lin. ind. -/
theorem th23 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w (ALGSTR_0.sub V.toAddLoopStr v u)) := by
  have hcrit := (th7 hV hu hw hv).mp ⟨huw, huv, hvw.symm, hind⟩
  refine ((th7 hV hu hw (sub_mem hV hv)).mpr ?_).2.2.2
  intro a b c ha hb hc hsum
  have hA := smul_mem hV ha hu
  have hB := smul_mem hV hb hw
  have hCv := smul_mem hV hc hv
  have hCnu := smul_mem hV (XREAL_0.neg_isReal hc) hu
  have heq : ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (a +ᶜ (-ᶜ c)) u) (RLVECT_1.smul V b w))
      (RLVECT_1.smul V c v) = STRUCT_0.zero V.toZeroStr := by
    rw [← hsum, smul_sub_eq hV hc hv hu, sdist hV ha (XREAL_0.neg_isReal hc) (mem_elem hu)]
    rw [rls_hadd hV _ _ _ (mem_elem hA) (mem_elem hCnu) (mem_elem hB),
        rls_hab hV _ _ (mem_elem hCnu) (mem_elem hB),
        ← rls_hadd hV _ _ _ (mem_elem hA) (mem_elem hB) (mem_elem hCnu),
        rls_hadd hV _ _ _ (mem_elem (add_mem hV hA hB)) (mem_elem hCnu) (mem_elem hCv),
        rls_hab hV _ _ (mem_elem hCnu) (mem_elem hCv)]
  have ⟨hac, hb0, hc0⟩ := hcrit (a +ᶜ (-ᶜ c)) b c (XREAL_0.add_isReal ha (XREAL_0.neg_isReal hc)) hb hc heq
  rw [hc0, real_neg_zero, real_add_zero ha] at hac
  exact ⟨hac, hb0, hc0⟩

/-- Mizar `RLVECT_4:24`: `{u, w, v}` lin. ind. (distinct) → `{u, w - u, v - u}` lin. ind. -/
theorem th24 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V
      (ENUMSET1.enumset3 u (ALGSTR_0.sub V.toAddLoopStr w u) (ALGSTR_0.sub V.toAddLoopStr v u)) := by
  have hcrit := (th7 hV hu hw hv).mp ⟨huw, huv, hvw.symm, hind⟩
  refine ((th7 hV hu (sub_mem hV hw) (sub_mem hV hv)).mpr ?_).2.2.2
  intro a b c ha hb hc hsum
  have hA := smul_mem hV ha hu
  have hBw := smul_mem hV hb hw
  have hBnu := smul_mem hV (XREAL_0.neg_isReal hb) hu
  have hCv := smul_mem hV hc hv
  have hCnu := smul_mem hV (XREAL_0.neg_isReal hc) hu
  have heq : ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ((a +ᶜ (-ᶜ b)) +ᶜ (-ᶜ c)) u) (RLVECT_1.smul V b w))
      (RLVECT_1.smul V c v) = STRUCT_0.zero V.toZeroStr := by
    rw [← hsum, smul_sub_eq hV hb hw hu, smul_sub_eq hV hc hv hu,
        sdist hV (XREAL_0.add_isReal ha (XREAL_0.neg_isReal hb)) (XREAL_0.neg_isReal hc) (mem_elem hu),
        sdist hV ha (XREAL_0.neg_isReal hb) (mem_elem hu)]
    have hAB : ALGSTR_0.add V.toAddMagma
        (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V (-ᶜ b) u))
        (RLVECT_1.smul V b w) =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u)
        (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V b w) (RLVECT_1.smul V (-ᶜ b) u)) := by
      rw [rls_hadd hV _ _ _ (mem_elem hA) (mem_elem hBnu) (mem_elem hBw),
          rls_hab hV _ _ (mem_elem hBnu) (mem_elem hBw)]
    rw [rls_hadd hV _ _ _ (mem_elem (add_mem hV hA hBnu)) (mem_elem hCnu) (mem_elem hBw),
        rls_hab hV _ _ (mem_elem hCnu) (mem_elem hBw),
        ← rls_hadd hV _ _ _ (mem_elem (add_mem hV hA hBnu)) (mem_elem hBw) (mem_elem hCnu),
        hAB,
        rls_hadd hV _ _ _ (mem_elem (add_mem hV hA (add_mem hV hBw hBnu))) (mem_elem hCnu) (mem_elem hCv),
        rls_hab hV _ _ (mem_elem hCnu) (mem_elem hCv)]
  have ⟨habc, hb0, hc0⟩ := hcrit _ b c
    (XREAL_0.add_isReal (XREAL_0.add_isReal ha (XREAL_0.neg_isReal hb)) (XREAL_0.neg_isReal hc)) hb hc heq
  rw [hb0, hc0, real_neg_zero, real_add_zero ha, real_add_zero ha] at habc
  exact ⟨habc, hb0, hc0⟩

/-- Mizar `RLVECT_4:25`: `{u, w, v}` lin. ind. (distinct) → `{u, w, v + u}` lin. ind. -/
theorem th25 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w (ALGSTR_0.add V.toAddMagma v u)) := by
  have hcrit := (th7 hV hu hw hv).mp ⟨huw, huv, hvw.symm, hind⟩
  refine ((th7 hV hu hw (add_mem hV hv hu)).mpr ?_).2.2.2
  intro a b c ha hb hc hsum
  have hA := smul_mem hV ha hu
  have hB := smul_mem hV hb hw
  have hCv := smul_mem hV hc hv
  have hCu := smul_mem hV hc hu
  have heq : ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (a +ᶜ c) u) (RLVECT_1.smul V b w))
      (RLVECT_1.smul V c v) = STRUCT_0.zero V.toZeroStr := by
    rw [← hsum, vdist hV hc (mem_elem hv) (mem_elem hu),
        sdist hV ha hc (mem_elem hu),
        rls_hadd hV _ _ _ (mem_elem hA) (mem_elem hCu) (mem_elem hB),
        rls_hab hV _ _ (mem_elem hCu) (mem_elem hB),
        ← rls_hadd hV _ _ _ (mem_elem hA) (mem_elem hB) (mem_elem hCu),
        rls_hadd hV _ _ _ (mem_elem (add_mem hV hA hB)) (mem_elem hCu) (mem_elem hCv),
        rls_hab hV _ _ (mem_elem hCu) (mem_elem hCv)]
  have ⟨hac, hb0, hc0⟩ := hcrit (a +ᶜ c) b c (XREAL_0.add_isReal ha hc) hb hc heq
  rw [hc0, real_add_zero ha] at hac
  exact ⟨hac, hb0, hc0⟩

/-- Mizar `RLVECT_4:26`: `{u, w, v}` lin. ind. (distinct) → `{u, w + u, v + u}` lin. ind. -/
theorem th26 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V
      (ENUMSET1.enumset3 u (ALGSTR_0.add V.toAddMagma w u) (ALGSTR_0.add V.toAddMagma v u)) := by
  have hcrit := (th7 hV hu hw hv).mp ⟨huw, huv, hvw.symm, hind⟩
  refine ((th7 hV hu (add_mem hV hw hu) (add_mem hV hv hu)).mpr ?_).2.2.2
  intro a b c ha hb hc hsum
  have hA := smul_mem hV ha hu
  have hBw := smul_mem hV hb hw
  have hBu := smul_mem hV hb hu
  have hCv := smul_mem hV hc hv
  have hCu := smul_mem hV hc hu
  have heq : ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ((a +ᶜ b) +ᶜ c) u) (RLVECT_1.smul V b w))
      (RLVECT_1.smul V c v) = STRUCT_0.zero V.toZeroStr := by
    rw [← hsum, vdist hV hb (mem_elem hw) (mem_elem hu),
        vdist hV hc (mem_elem hv) (mem_elem hu),
        sdist hV (XREAL_0.add_isReal ha hb) hc (mem_elem hu),
        sdist hV ha hb (mem_elem hu)]
    have hAB : ALGSTR_0.add V.toAddMagma
        (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V b u))
        (RLVECT_1.smul V b w) =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u)
        (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V b w) (RLVECT_1.smul V b u)) := by
      rw [rls_hadd hV _ _ _ (mem_elem hA) (mem_elem hBu) (mem_elem hBw),
          rls_hab hV _ _ (mem_elem hBu) (mem_elem hBw)]
    rw [rls_hadd hV _ _ _ (mem_elem (add_mem hV hA hBu)) (mem_elem hCu) (mem_elem hBw),
        rls_hab hV _ _ (mem_elem hCu) (mem_elem hBw),
        ← rls_hadd hV _ _ _ (mem_elem (add_mem hV hA hBu)) (mem_elem hBw) (mem_elem hCu),
        hAB,
        rls_hadd hV _ _ _ (mem_elem (add_mem hV hA (add_mem hV hBw hBu))) (mem_elem hCu) (mem_elem hCv),
        rls_hab hV _ _ (mem_elem hCu) (mem_elem hCv)]
  have ⟨habc, hb0, hc0⟩ := hcrit _ b c (XREAL_0.add_isReal (XREAL_0.add_isReal ha hb) hc) hb hc heq
  rw [hb0, hc0, real_add_zero ha, real_add_zero ha] at habc
  exact ⟨habc, hb0, hc0⟩

/-- Mizar `RLVECT_4:27`: `{u, w, v}` lin. ind. (distinct) ∧ `a ≠ 0` → `{u, w, a * v}` lin. ind. -/
theorem th27 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v a : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (ha : XREAL_0.isReal a) (ha0 : a ≠ ∅)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w (RLVECT_1.smul V a v)) := by
  have hcrit := (th7 hV hu hw hv).mp ⟨huw, huv, hvw.symm, hind⟩
  refine ((th7 hV hu hw (smul_mem hV ha hv)).mpr ?_).2.2.2
  intro b c d hb hc hd hsum
  rw [sassoc hV hd ha (mem_elem hv)] at hsum
  have ⟨hb0, hc0, hda0⟩ := hcrit b c (d *ᶜ a) hb hc (XREAL_0.mul_isReal hd ha) hsum
  rcases (real_mul_eq_zero_iff hd ha).mp hda0 with hd0 | ha'
  · exact ⟨hb0, hc0, hd0⟩
  · exact absurd ha' ha0

/-- Mizar `RLVECT_4:28`: `{u, w, v}` lin. ind. (distinct) ∧ `a ≠ 0 ∧ b ≠ 0` → `{u, a * w, b * v}` lin. ind. -/
theorem th28 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v a b : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (ha0 : a ≠ ∅) (hb0 : b ≠ ∅)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V
      (ENUMSET1.enumset3 u (RLVECT_1.smul V a w) (RLVECT_1.smul V b v)) := by
  have hcrit := (th7 hV hu hw hv).mp ⟨huw, huv, hvw.symm, hind⟩
  refine ((th7 hV hu (smul_mem hV ha hw) (smul_mem hV hb hv)).mpr ?_).2.2.2
  intro c d e hc hd he hsum
  rw [sassoc hV hd ha (mem_elem hw), sassoc hV he hb (mem_elem hv)] at hsum
  have ⟨hc0, hda0, heb0⟩ := hcrit c (d *ᶜ a) (e *ᶜ b) hc
    (XREAL_0.mul_isReal hd ha) (XREAL_0.mul_isReal he hb) hsum
  have hd0 : d = ∅ := ((real_mul_eq_zero_iff hd ha).mp hda0).elim id (fun h => absurd h ha0)
  have he0 : e = ∅ := ((real_mul_eq_zero_iff he hb).mp heb0).elim id (fun h => absurd h hb0)
  exact ⟨hc0, hd0, he0⟩

/-- Mizar `RLVECT_4:29`: `{u, w, v}` lin. ind. (distinct) → `{u, w, -v}` lin. ind. -/
theorem th29 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w (ALGSTR_0.neg V.toAddLoopStr v)) := by
  rw [RLVECT_1.th16 hV (mem_elem hv)]
  exact th27 hV hu hw hv neg_one_isReal (fun h => one_ne_zero (real_neg_eq_zero one_isReal h))
    hind huv huw hvw

/-- Mizar `RLVECT_4:30`: `{u, w, v}` lin. ind. (distinct) → `{u, -w, -v}` lin. ind. -/
theorem th30 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u w v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (hv : v ∈ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u w v))
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    RLVECT_3.isLinearlyIndependent V
      (ENUMSET1.enumset3 u (ALGSTR_0.neg V.toAddLoopStr w) (ALGSTR_0.neg V.toAddLoopStr v)) := by
  rw [RLVECT_1.th16 hV (mem_elem hw), RLVECT_1.th16 hV (mem_elem hv)]
  have hm1 : -ᶜ (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h => one_ne_zero (real_neg_eq_zero one_isReal h)
  exact th28 hV hu hw hv neg_one_isReal neg_one_isReal hm1 hm1 hind huv huw hvw

/-- Mizar `RLVECT_4:31`: `a ≠ b → {a * v, b * v, w}` is linearly dependent. -/
theorem th31 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a b v w : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hv : v ∈ V.carrier) (hab : a ≠ b) :
    ¬ RLVECT_3.isLinearlyIndependent V
      (ENUMSET1.enumset3 (RLVECT_1.smul V a v) (RLVECT_1.smul V b v) w) := by
  intro hind
  have hsub : TARSKI.upair (RLVECT_1.smul V a v) (RLVECT_1.smul V b v) ⊆
      ENUMSET1.enumset3 (RLVECT_1.smul V a v) (RLVECT_1.smul V b v) w := fun x hx => by
    rcases (TARSKI.def2 _ _ x).mp hx with rfl | rfl
    · exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)
    · exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
  exact th21 hV ha hb hv hab (RLVECT_3.th5 hsub hind)

/-- Mizar `RLVECT_4:32`: `a ≠ 1 → {v, a * v, w}` is linearly dependent. -/
theorem th32 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a v w : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : v ∈ V.carrier) (ha1 : a ≠ FUNCT_3.one) :
    ¬ RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 v (RLVECT_1.smul V a v) w) := by
  have hv1 : v = RLVECT_1.smul V FUNCT_3.one v := (sunital hV (mem_elem hv)).symm
  conv => arg 1; arg 2; arg 1; rw [hv1]
  exact th31 hV one_isReal ha hv ha1.symm

-- ============================================================================
-- Section 5: 1D & 2D Span Equality and Linear Dependence Criteria (Th33 - Th36)
-- ============================================================================

/-- Mizar `RLVECT_4:33`: `v ∈ Lin{w} ∧ v ≠ 0.V → Lin{v} = Lin{w}`. -/
theorem th33 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (hvw : v ∈ (RLVECT_3.Lin hV (TARSKI.singleton w)).carrier)
    (hv0 : v ≠ STRUCT_0.zero V.toZeroStr) :
    RLVECT_3.Lin hV (TARSKI.singleton v) = RLVECT_3.Lin hV (TARSKI.singleton w) := by
  rcases (th8 hV hw).mp hvw with ⟨a, ha, hv_eq⟩
  have ha0 : a ≠ ∅ := by
    rintro rfl
    rw [RLVECT_1.th10 hV zero_isReal (mem_elem hw) (Or.inl rfl)] at hv_eq
    exact hv0 hv_eq
  have hw_eq : w = RLVECT_1.smul V (XCMPLX_0.inv a) v := by
    rw [hv_eq, sassoc hV (XREAL_0.inv_isReal ha) ha (mem_elem hw),
        real_inv_mul_cancel ha ha0, sunital hV (mem_elem hw)]
  apply RLSUB_1.th30 (RLVECT_3.Lin_isSubspace hV _) (RLVECT_3.Lin_isSubspace hV _)
  apply TARSKI.extensionality; intro x
  rw [th8 hV hv, th8 hV hw]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b *ᶜ a, XREAL_0.mul_isReal hb ha, by rw [hv_eq, sassoc hV hb ha (mem_elem hw)]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b *ᶜ XCMPLX_0.inv a, XREAL_0.mul_isReal hb (XREAL_0.inv_isReal ha), by
      rw [← sassoc hV hb (XREAL_0.inv_isReal ha) (mem_elem hv), ← hw_eq]⟩

/-- Mizar `RLVECT_4:34`: If `v1 ≠ v2`, `{v1, v2}` is linearly independent, and `v1, v2 ∈ Lin{w1, w2}`,
    then `Lin{w1, w2} = Lin{v1, v2}`, `{w1, w2}` is linearly independent, and `w1 ≠ w2`. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 w1 w2 : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier)
    (hv12 : v1 ≠ v2)
    (hind : RLVECT_3.isLinearlyIndependent V (TARSKI.upair v1 v2))
    (h1 : v1 ∈ (RLVECT_3.Lin hV (TARSKI.upair w1 w2)).carrier)
    (h2 : v2 ∈ (RLVECT_3.Lin hV (TARSKI.upair w1 w2)).carrier) :
    RLVECT_3.Lin hV (TARSKI.upair w1 w2) = RLVECT_3.Lin hV (TARSKI.upair v1 v2) ∧
    RLVECT_3.isLinearlyIndependent V (TARSKI.upair w1 w2) ∧
    w1 ≠ w2 := by
  have hcritV := (RLVECT_3.th13 hV hv1 hv2).mp ⟨hv12, hind⟩
  rcases (th11 hV hw1 hw2).mp h1 with ⟨a1, b1, ha1, hb1, hv1_eq⟩
  rcases (th11 hV hw1 hw2).mp h2 with ⟨a2, b2, ha2, hb2, hv2_eq⟩
  -- Determinant `det = a1 * b2 - a2 * b1` is nonzero (else `v1, v2` would be linearly dependent).
  let det := (a1 *ᶜ b2) -ᶜ (a2 *ᶜ b1)
  have hdetR : XREAL_0.isReal det :=
    XREAL_0.sub_isReal (XREAL_0.mul_isReal ha1 hb2) (XREAL_0.mul_isReal ha2 hb1)
  -- Helper identity: `b2 * v1 + (-b1) * v2 = det * w1`
  have hElim1 : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V b2 v1) (RLVECT_1.smul V (-ᶜ b1) v2) =
      RLVECT_1.smul V det w1 := by
    have hnb1 := XREAL_0.neg_isReal hb1
    rw [hv1_eq, hv2_eq,
        vdist hV hb2 (mem_elem (smul_mem hV ha1 hw1)) (mem_elem (smul_mem hV hb1 hw2)),
        vdist hV hnb1 (mem_elem (smul_mem hV ha2 hw1)) (mem_elem (smul_mem hV hb2 hw2)),
        sassoc hV hb2 ha1 (mem_elem hw1),
        sassoc hV hb2 hb1 (mem_elem hw2),
        sassoc hV hnb1 ha2 (mem_elem hw1),
        sassoc hV hnb1 hb2 (mem_elem hw2)]
    have hp1 := smul_mem hV (XREAL_0.mul_isReal hb2 ha1) hw1
    have hp2 := smul_mem hV (XREAL_0.mul_isReal hb2 hb1) hw2
    have hq1 := smul_mem hV (XREAL_0.mul_isReal hnb1 ha2) hw1
    have hq2 := smul_mem hV (XREAL_0.mul_isReal hnb1 hb2) hw2
    rw [rls_hadd hV _ _ _ (mem_elem hp1) (mem_elem hp2) (mem_elem (add_mem hV hq1 hq2)),
        ← rls_hadd hV _ _ _ (mem_elem hp2) (mem_elem hq1) (mem_elem hq2),
        rls_hab hV _ _ (mem_elem hp2) (mem_elem hq1),
        rls_hadd hV _ _ _ (mem_elem hq1) (mem_elem hp2) (mem_elem hq2),
        ← rls_hadd hV _ _ _ (mem_elem hp1) (mem_elem hq1) (mem_elem (add_mem hV hp2 hq2)),
        ← sdist hV (XREAL_0.mul_isReal hb2 hb1) (XREAL_0.mul_isReal hnb1 hb2) (mem_elem hw2),
        real_mul_comm hb2 hb1,
        XCMPLX_1.th174 (XREAL_0.real_isComplex hb1) (XREAL_0.real_isComplex hb2),
        real_add_neg_self (XREAL_0.mul_isReal hb1 hb2),
        RLVECT_1.th10 hV zero_isReal (mem_elem hw2) (Or.inl rfl),
        rls_hrz hV _ (mem_elem (add_mem hV hp1 hq1)),
        ← sdist hV (XREAL_0.mul_isReal hb2 ha1) (XREAL_0.mul_isReal hnb1 ha2) (mem_elem hw1),
        real_mul_comm hb2 ha1,
        XCMPLX_1.th174 (XREAL_0.real_isComplex hb1) (XREAL_0.real_isComplex ha2),
        real_mul_comm hb1 ha2]
    rfl
  -- Helper identity: `(-a2) * v1 + a1 * v2 = det * w2`
  have hElim2 : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (-ᶜ a2) v1) (RLVECT_1.smul V a1 v2) =
      RLVECT_1.smul V det w2 := by
    have hna2 := XREAL_0.neg_isReal ha2
    rw [hv1_eq, hv2_eq,
        vdist hV hna2 (mem_elem (smul_mem hV ha1 hw1)) (mem_elem (smul_mem hV hb1 hw2)),
        vdist hV ha1 (mem_elem (smul_mem hV ha2 hw1)) (mem_elem (smul_mem hV hb2 hw2)),
        sassoc hV hna2 ha1 (mem_elem hw1),
        sassoc hV hna2 hb1 (mem_elem hw2),
        sassoc hV ha1 ha2 (mem_elem hw1),
        sassoc hV ha1 hb2 (mem_elem hw2)]
    have hp1 := smul_mem hV (XREAL_0.mul_isReal hna2 ha1) hw1
    have hp2 := smul_mem hV (XREAL_0.mul_isReal hna2 hb1) hw2
    have hq1 := smul_mem hV (XREAL_0.mul_isReal ha1 ha2) hw1
    have hq2 := smul_mem hV (XREAL_0.mul_isReal ha1 hb2) hw2
    rw [rls_hadd hV _ _ _ (mem_elem hp1) (mem_elem hp2) (mem_elem (add_mem hV hq1 hq2)),
        ← rls_hadd hV _ _ _ (mem_elem hp2) (mem_elem hq1) (mem_elem hq2),
        rls_hab hV _ _ (mem_elem hp2) (mem_elem hq1),
        rls_hadd hV _ _ _ (mem_elem hq1) (mem_elem hp2) (mem_elem hq2),
        ← rls_hadd hV _ _ _ (mem_elem hp1) (mem_elem hq1) (mem_elem (add_mem hV hp2 hq2)),
        ← sdist hV (XREAL_0.mul_isReal hna2 ha1) (XREAL_0.mul_isReal ha1 ha2) (mem_elem hw1),
        real_mul_comm ha1 ha2,
        XCMPLX_1.th174 (XREAL_0.real_isComplex ha2) (XREAL_0.real_isComplex ha1),
        real_add_comm (XREAL_0.neg_isReal (XREAL_0.mul_isReal ha2 ha1)) (XREAL_0.mul_isReal ha2 ha1),
        real_add_neg_self (XREAL_0.mul_isReal ha2 ha1),
        RLVECT_1.th10 hV zero_isReal (mem_elem hw1) (Or.inl rfl),
        rls_hab hV _ _ (mem_elem (zero_mem hV)) (mem_elem (add_mem hV hp2 hq2)),
        rls_hrz hV _ (mem_elem (add_mem hV hp2 hq2)),
        ← sdist hV (XREAL_0.mul_isReal hna2 hb1) (XREAL_0.mul_isReal ha1 hb2) (mem_elem hw2),
        XCMPLX_1.th174 (XREAL_0.real_isComplex ha2) (XREAL_0.real_isComplex hb1),
        real_add_comm (XREAL_0.neg_isReal (XREAL_0.mul_isReal ha2 hb1)) (XREAL_0.mul_isReal ha1 hb2)]
    rfl
  have hdet_ne : det ≠ ∅ := by
    intro hdet0
    rw [hdet0, RLVECT_1.th10 hV zero_isReal (mem_elem hw1) (Or.inl rfl)] at hElim1
    rw [hdet0, RLVECT_1.th10 hV zero_isReal (mem_elem hw2) (Or.inl rfl)] at hElim2
    have ⟨hb20, hnb10⟩ := hcritV b2 (-ᶜ b1) hb2 (XREAL_0.neg_isReal hb1) hElim1
    have ⟨hna20, ha10⟩ := hcritV (-ᶜ a2) a1 (XREAL_0.neg_isReal ha2) ha1 hElim2
    have hb10 := real_neg_eq_zero hb1 hnb10
    rw [ha10, hb10,
        RLVECT_1.th10 hV zero_isReal (mem_elem hw1) (Or.inl rfl),
        RLVECT_1.th10 hV zero_isReal (mem_elem hw2) (Or.inl rfl),
        rls_hrz hV _ (mem_elem (zero_mem hV))] at hv1_eq
    exact (RLVECT_3.th10 hV hind).1 hv1_eq
  -- Invert `det` to express `w1, w2 ∈ Lin{v1, v2}`
  have hinvR := XREAL_0.inv_isReal hdetR
  have hw1_in : w1 ∈ (RLVECT_3.Lin hV (TARSKI.upair v1 v2)).carrier := by
    refine (th11 hV hv1 hv2).mpr ⟨XCMPLX_0.inv det *ᶜ b2, XCMPLX_0.inv det *ᶜ (-ᶜ b1),
      XREAL_0.mul_isReal hinvR hb2, XREAL_0.mul_isReal hinvR (XREAL_0.neg_isReal hb1), ?_⟩
    rw [← sassoc hV hinvR hb2 (mem_elem hv1),
        ← sassoc hV hinvR (XREAL_0.neg_isReal hb1) (mem_elem hv2),
        ← vdist hV hinvR (mem_elem (smul_mem hV hb2 hv1))
            (mem_elem (smul_mem hV (XREAL_0.neg_isReal hb1) hv2)),
        hElim1, sassoc hV hinvR hdetR (mem_elem hw1),
        real_inv_mul_cancel hdetR hdet_ne, sunital hV (mem_elem hw1)]
  have hw2_in : w2 ∈ (RLVECT_3.Lin hV (TARSKI.upair v1 v2)).carrier := by
    refine (th11 hV hv1 hv2).mpr ⟨XCMPLX_0.inv det *ᶜ (-ᶜ a2), XCMPLX_0.inv det *ᶜ a1,
      XREAL_0.mul_isReal hinvR (XREAL_0.neg_isReal ha2), XREAL_0.mul_isReal hinvR ha1, ?_⟩
    rw [← sassoc hV hinvR (XREAL_0.neg_isReal ha2) (mem_elem hv1),
        ← sassoc hV hinvR ha1 (mem_elem hv2),
        ← vdist hV hinvR (mem_elem (smul_mem hV (XREAL_0.neg_isReal ha2) hv1))
            (mem_elem (smul_mem hV ha1 hv2)),
        hElim2, sassoc hV hinvR hdetR (mem_elem hw2),
        real_inv_mul_cancel hdetR hdet_ne, sunital hV (mem_elem hw2)]
  -- 1. Span equality
  have hLinEq : RLVECT_3.Lin hV (TARSKI.upair w1 w2) = RLVECT_3.Lin hV (TARSKI.upair v1 v2) := by
    apply RLSUB_1.th30 (RLVECT_3.Lin_isSubspace hV _) (RLVECT_3.Lin_isSubspace hV _)
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (th11 hV hw1 hw2).mp hx with ⟨a, b, ha, hb, rfl⟩
      exact RLSUB_1.th20 (RLVECT_3.Lin_isSubspace hV (TARSKI.upair v1 v2))
        (RLSUB_1.th21 (RLVECT_3.Lin_isSubspace hV (TARSKI.upair v1 v2)) ha hw1_in)
        (RLSUB_1.th21 (RLVECT_3.Lin_isSubspace hV (TARSKI.upair v1 v2)) hb hw2_in)
    · intro hx
      rcases (th11 hV hv1 hv2).mp hx with ⟨a, b, ha, hb, rfl⟩
      exact RLSUB_1.th20 (RLVECT_3.Lin_isSubspace hV (TARSKI.upair w1 w2))
        (RLSUB_1.th21 (RLVECT_3.Lin_isSubspace hV (TARSKI.upair w1 w2)) ha h1)
        (RLSUB_1.th21 (RLVECT_3.Lin_isSubspace hV (TARSKI.upair w1 w2)) hb h2)
  -- 2. `w1 ≠ w2` and `{w1, w2}` is linearly independent
  have hW_ind_and_ne : w1 ≠ w2 ∧ RLVECT_3.isLinearlyIndependent V (TARSKI.upair w1 w2) := by
    refine (RLVECT_3.th13 hV hw1 hw2).mpr ?_
    intro c1 c2 hc1 hc2 hsumW
    -- Substitute `w1, w2` in terms of `v1, v2`:
    -- `det * (c1 * w1 + c2 * w2) = 0` gives `(c1 * b2 - c2 * a2) * v1 + (-c1 * b1 + c2 * a1) * v2 = 0`
    have hDetSum : ALGSTR_0.add V.toAddMagma
        (RLVECT_1.smul V ((c1 *ᶜ b2) +ᶜ (c2 *ᶜ (-ᶜ a2))) v1)
        (RLVECT_1.smul V ((c1 *ᶜ (-ᶜ b1)) +ᶜ (c2 *ᶜ a1)) v2) = STRUCT_0.zero V.toZeroStr := by
      have h0 : RLVECT_1.smul V det (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V c1 w1) (RLVECT_1.smul V c2 w2)) =
          STRUCT_0.zero V.toZeroStr := by
        rw [hsumW]; exact RLVECT_1.th10 hV hdetR (mem_elem (zero_mem hV)) (Or.inr rfl)
      rw [← h0, vdist hV hdetR (mem_elem (smul_mem hV hc1 hw1)) (mem_elem (smul_mem hV hc2 hw2)),
          sassoc hV hdetR hc1 (mem_elem hw1), real_mul_comm hdetR hc1,
          ← sassoc hV hc1 hdetR (mem_elem hw1), ← hElim1,
          sassoc hV hdetR hc2 (mem_elem hw2), real_mul_comm hdetR hc2,
          ← sassoc hV hc2 hdetR (mem_elem hw2), ← hElim2,
          vdist hV hc1 (mem_elem (smul_mem hV hb2 hv1)) (mem_elem (smul_mem hV (XREAL_0.neg_isReal hb1) hv2)),
          vdist hV hc2 (mem_elem (smul_mem hV (XREAL_0.neg_isReal ha2) hv1)) (mem_elem (smul_mem hV ha1 hv2)),
          sassoc hV hc1 hb2 (mem_elem hv1),
          sassoc hV hc1 (XREAL_0.neg_isReal hb1) (mem_elem hv2),
          sassoc hV hc2 (XREAL_0.neg_isReal ha2) (mem_elem hv1),
          sassoc hV hc2 ha1 (mem_elem hv2),
          sdist hV (XREAL_0.mul_isReal hc1 hb2) (XREAL_0.mul_isReal hc2 (XREAL_0.neg_isReal ha2)) (mem_elem hv1),
          sdist hV (XREAL_0.mul_isReal hc1 (XREAL_0.neg_isReal hb1)) (XREAL_0.mul_isReal hc2 ha1) (mem_elem hv2)]
      have hp1 := smul_mem hV (XREAL_0.mul_isReal hc1 hb2) hv1
      have hp2 := smul_mem hV (XREAL_0.mul_isReal hc1 (XREAL_0.neg_isReal hb1)) hv2
      have hq1 := smul_mem hV (XREAL_0.mul_isReal hc2 (XREAL_0.neg_isReal ha2)) hv1
      have hq2 := smul_mem hV (XREAL_0.mul_isReal hc2 ha1) hv2
      rw [rls_hadd hV _ _ _ (mem_elem hp1) (mem_elem hq1) (mem_elem (add_mem hV hp2 hq2)),
          ← rls_hadd hV _ _ _ (mem_elem hq1) (mem_elem hp2) (mem_elem hq2),
          rls_hab hV _ _ (mem_elem hq1) (mem_elem hp2),
          rls_hadd hV _ _ _ (mem_elem hp2) (mem_elem hq1) (mem_elem hq2),
          ← rls_hadd hV _ _ _ (mem_elem hp1) (mem_elem hp2) (mem_elem (add_mem hV hq1 hq2))]
    have ⟨he1, he2⟩ := hcritV _ _
      (XREAL_0.add_isReal (XREAL_0.mul_isReal hc1 hb2) (XREAL_0.mul_isReal hc2 (XREAL_0.neg_isReal ha2)))
      (XREAL_0.add_isReal (XREAL_0.mul_isReal hc1 (XREAL_0.neg_isReal hb1)) (XREAL_0.mul_isReal hc2 ha1))
      hDetSum
    -- Eliminate `c2`: `a1 * he1 + a2 * he2 = c1 * det = 0`
    have hc1_det : c1 *ᶜ det = ∅ := by
      have hcomb : (a1 *ᶜ ((c1 *ᶜ b2) +ᶜ (c2 *ᶜ (-ᶜ a2)))) +ᶜ
          (a2 *ᶜ ((c1 *ᶜ (-ᶜ b1)) +ᶜ (c2 *ᶜ a1))) = ∅ := by
        rw [he1, he2, real_mul_zero ha1, real_mul_zero ha2, real_add_zero zero_isReal]
      have hC1 := XREAL_0.real_isComplex hc1
      have hC2 := XREAL_0.real_isComplex hc2
      have hA1 := XREAL_0.real_isComplex ha1
      have hA2 := XREAL_0.real_isComplex ha2
      have hB1 := XREAL_0.real_isComplex hb1
      have hB2 := XREAL_0.real_isComplex hb2
      rw [XCMPLX_1.th8 hA1 (XCMPLX_0.mul_isComplex hC1 hB2) (XCMPLX_0.mul_isComplex hC2 (XCMPLX_0.neg_isComplex hA2)),
          XCMPLX_1.th8 hA2 (XCMPLX_0.mul_isComplex hC1 (XCMPLX_0.neg_isComplex hB1)) (XCMPLX_0.mul_isComplex hC2 hA1)] at hcomb
      have hr1 : a1 *ᶜ (c1 *ᶜ b2) = c1 *ᶜ (a1 *ᶜ b2) := by
        rw [← real_mul_assoc ha1 hc1 hb2, real_mul_comm ha1 hc1, real_mul_assoc hc1 ha1 hb2]
      have hr2 : a2 *ᶜ (c1 *ᶜ (-ᶜ b1)) = c1 *ᶜ (-ᶜ (a2 *ᶜ b1)) := by
        rw [← real_mul_assoc ha2 hc1 (XREAL_0.neg_isReal hb1), real_mul_comm ha2 hc1,
            real_mul_assoc hc1 ha2 (XREAL_0.neg_isReal hb1),
            real_mul_neg ha2 hb1]
      have hr3 : (a1 *ᶜ (c2 *ᶜ (-ᶜ a2))) +ᶜ (a2 *ᶜ (c2 *ᶜ a1)) = ∅ := by
        rw [← real_mul_assoc ha1 hc2 (XREAL_0.neg_isReal ha2),
            real_mul_neg (XREAL_0.mul_isReal ha1 hc2) ha2,
            ← real_mul_assoc ha2 hc2 ha1, real_mul_comm ha2 hc2,
            real_mul_assoc hc2 ha2 ha1, real_mul_comm ha2 ha1,
            ← real_mul_assoc hc2 ha1 ha2, real_mul_comm hc2 ha1,
            real_add_comm (XREAL_0.neg_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal ha1 hc2) ha2))
              (XREAL_0.mul_isReal (XREAL_0.mul_isReal ha1 hc2) ha2),
            real_add_neg_self (XREAL_0.mul_isReal (XREAL_0.mul_isReal ha1 hc2) ha2)]
      have ht1 := XREAL_0.mul_isReal ha1 (XREAL_0.mul_isReal hc1 hb2)
      have ht2 := XREAL_0.mul_isReal ha1 (XREAL_0.mul_isReal hc2 (XREAL_0.neg_isReal ha2))
      have ht3 := XREAL_0.mul_isReal ha2 (XREAL_0.mul_isReal hc1 (XREAL_0.neg_isReal hb1))
      have ht4 := XREAL_0.mul_isReal ha2 (XREAL_0.mul_isReal hc2 ha1)
      rw [real_add_assoc ht1 ht2 (XREAL_0.add_isReal ht3 ht4),
          ← real_add_assoc ht2 ht3 ht4, real_add_comm ht2 ht3,
          real_add_assoc ht3 ht2 ht4, hr3, real_add_zero ht3,
          hr1, hr2,
          ← XCMPLX_1.th8 hC1 (XCMPLX_0.mul_isComplex hA1 hB2) (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hA2 hB1))] at hcomb
      exact hcomb
    have hc1_0 : c1 = ∅ := ((real_mul_eq_zero_iff hc1 hdetR).mp hc1_det).elim id (fun h => absurd h hdet_ne)
    -- Eliminate `c1`: `b1 * he1 + b2 * he2 = c2 * det = 0`
    have hc2_det : c2 *ᶜ det = ∅ := by
      rw [hc1_0, real_zero_mul hb2, real_zero_add (XREAL_0.mul_isReal hc2 (XREAL_0.neg_isReal ha2))] at he1
      rw [hc1_0, real_zero_mul (XREAL_0.neg_isReal hb1), real_zero_add (XREAL_0.mul_isReal hc2 ha1)] at he2
      have hC2 := XREAL_0.real_isComplex hc2
      have hA1 := XREAL_0.real_isComplex ha1
      have hA2 := XREAL_0.real_isComplex ha2
      have hB1 := XREAL_0.real_isComplex hb1
      have hB2 := XREAL_0.real_isComplex hb2
      have hcomb : (b1 *ᶜ (c2 *ᶜ (-ᶜ a2))) +ᶜ (b2 *ᶜ (c2 *ᶜ a1)) = ∅ := by
        rw [he1, he2, real_mul_zero hb1, real_mul_zero hb2, real_add_zero zero_isReal]
      have hr1 : b2 *ᶜ (c2 *ᶜ a1) = c2 *ᶜ (a1 *ᶜ b2) := by
        rw [← real_mul_assoc hb2 hc2 ha1, real_mul_comm hb2 hc2,
            real_mul_assoc hc2 hb2 ha1, real_mul_comm hb2 ha1]
      have hr2 : b1 *ᶜ (c2 *ᶜ (-ᶜ a2)) = c2 *ᶜ (-ᶜ (a2 *ᶜ b1)) := by
        rw [← real_mul_assoc hb1 hc2 (XREAL_0.neg_isReal ha2), real_mul_comm hb1 hc2,
            real_mul_assoc hc2 hb1 (XREAL_0.neg_isReal ha2),
            real_mul_neg hb1 ha2, real_mul_comm hb1 ha2]
      rw [hr1, hr2,
          real_add_comm (XREAL_0.mul_isReal hc2 (XREAL_0.neg_isReal (XREAL_0.mul_isReal ha2 hb1)))
            (XREAL_0.mul_isReal hc2 (XREAL_0.mul_isReal ha1 hb2)),
          ← XCMPLX_1.th8 hC2 (XCMPLX_0.mul_isComplex hA1 hB2) (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hA2 hB1))] at hcomb
      exact hcomb
    have hc2_0 : c2 = ∅ := ((real_mul_eq_zero_iff hc2 hdetR).mp hc2_det).elim id (fun h => absurd h hdet_ne)
    exact ⟨hc1_0, hc2_0⟩
  exact ⟨hLinEq, hW_ind_and_ne.2, hW_ind_and_ne.1⟩

/-- Mizar `RLVECT_4:35`: `w ≠ 0.V ∧ {v, w}` linearly dependent → `∃ a ∈ ℝ, v = a * w`. -/
theorem th35 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (hw0 : w ≠ STRUCT_0.zero V.toZeroStr)
    (hdep : ¬ RLVECT_3.isLinearlyIndependent V (TARSKI.upair v w)) :
    ∃ a, XREAL_0.isReal a ∧ v = RLVECT_1.smul V a w := by
  by_cases hvw : v = w
  · exact ⟨FUNCT_3.one, one_isReal, hvw.trans (sunital hV (mem_elem hw)).symm⟩
  · have hnot : ¬ (∀ a b, XREAL_0.isReal a → XREAL_0.isReal b →
        ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V b w) =
          STRUCT_0.zero V.toZeroStr → a = ∅ ∧ b = ∅) := fun hall =>
      hdep ((RLVECT_3.th13 hV hv hw).mpr hall).2
    have ⟨a, b, ha, hb, hsum, hne⟩ : ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
        ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V b w) =
          STRUCT_0.zero V.toZeroStr ∧ ¬ (a = ∅ ∧ b = ∅) := by
      exact Classical.byContradiction fun hc => hnot fun a b ha hb hs =>
        Classical.byContradiction fun hnab => hc ⟨a, b, ha, hb, hs, hnab⟩
    have ha0 : a ≠ ∅ := by
      rintro rfl
      rw [RLVECT_1.th10 hV zero_isReal (mem_elem hv) (Or.inl rfl),
          rls_hab hV _ _ (mem_elem (zero_mem hV)) (mem_elem (smul_mem hV hb hw)),
          rls_hrz hV _ (mem_elem (smul_mem hV hb hw))] at hsum
      rcases RLVECT_1.th11 hV hb (mem_elem hw) hsum with hb0 | hw'
      · exact hne ⟨rfl, hb0⟩
      · exact hw0 hw'
    have hinvR := XREAL_0.inv_isReal ha
    refine ⟨-ᶜ (XCMPLX_0.inv a *ᶜ b), XREAL_0.neg_isReal (XREAL_0.mul_isReal hinvR hb), ?_⟩
    have h1 : RLVECT_1.smul V a v = ALGSTR_0.neg V.toAddLoopStr (RLVECT_1.smul V b w) :=
      RLVECT_1.th6 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
        (mem_elem (smul_mem hV ha hv)) (mem_elem (smul_mem hV hb hw)) hsum
    have h2 : v = RLVECT_1.smul V (XCMPLX_0.inv a) (RLVECT_1.smul V a v) := by
      rw [sassoc hV hinvR ha (mem_elem hv), real_inv_mul_cancel ha ha0,
          sunital hV (mem_elem hv)]
    rw [h2, h1, th3 hV hb hw, sassoc hV hinvR (XREAL_0.neg_isReal hb) (mem_elem hw),
        real_mul_neg hinvR hb]

/-- Mizar `RLVECT_4:36`: `v ≠ w ∧ {v, w}` lin. ind. ∧ `{u, v, w}` lin. dep. → `∃ a b ∈ ℝ, u = a * v + b * w`. -/
theorem th36 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {u v w : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (hvw : v ≠ w) (hind : RLVECT_3.isLinearlyIndependent V (TARSKI.upair v w))
    (hdep : ¬ RLVECT_3.isLinearlyIndependent V (ENUMSET1.enumset3 u v w)) :
    ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
      u = ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V b w) := by
  by_cases huv : u = v
  · exact ⟨FUNCT_3.one, ∅, one_isReal, zero_isReal, by
      rw [huv, sunital hV (mem_elem hv),
          RLVECT_1.th10 hV zero_isReal (mem_elem hw) (Or.inl rfl),
          rls_hrz hV _ (mem_elem hv)]⟩
  · by_cases huw : u = w
    · exact ⟨∅, FUNCT_3.one, zero_isReal, one_isReal, by
        rw [huw, RLVECT_1.th10 hV zero_isReal (mem_elem hv) (Or.inl rfl),
            sunital hV (mem_elem hw),
            rls_hab hV _ _ (mem_elem (zero_mem hV)) (mem_elem hw),
            rls_hrz hV _ (mem_elem hw)]⟩
    · have hnot : ¬ (∀ a b c, XREAL_0.isReal a → XREAL_0.isReal b → XREAL_0.isReal c →
          ALGSTR_0.add V.toAddMagma
            (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V b v))
            (RLVECT_1.smul V c w) = STRUCT_0.zero V.toZeroStr →
          a = ∅ ∧ b = ∅ ∧ c = ∅) := fun hall =>
        hdep ((th7 hV hu hv hw).mpr hall).2.2.2
      have ⟨a, b, c, ha, hb, hc, hsum, hne⟩ : ∃ a b c,
          XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ XREAL_0.isReal c ∧
          ALGSTR_0.add V.toAddMagma
            (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V b v))
            (RLVECT_1.smul V c w) = STRUCT_0.zero V.toZeroStr ∧
          ¬ (a = ∅ ∧ b = ∅ ∧ c = ∅) := by
        exact Classical.byContradiction fun hno => hnot fun a b c ha hb hc hs =>
          Classical.byContradiction fun hnabc => hno ⟨a, b, c, ha, hb, hc, hs, hnabc⟩
      have ha0 : a ≠ ∅ := by
        rintro rfl
        rw [RLVECT_1.th10 hV zero_isReal (mem_elem hu) (Or.inl rfl),
            rls_hab hV _ _ (mem_elem (zero_mem hV)) (mem_elem (smul_mem hV hb hv)),
            rls_hrz hV _ (mem_elem (smul_mem hV hb hv))] at hsum
        have ⟨hb0, hc0⟩ := ((RLVECT_3.th13 hV hv hw).mp ⟨hvw, hind⟩) b c hb hc hsum
        exact hne ⟨rfl, hb0, hc0⟩
      have hinvR := XREAL_0.inv_isReal ha
      refine ⟨-ᶜ (XCMPLX_0.inv a *ᶜ b), -ᶜ (XCMPLX_0.inv a *ᶜ c),
        XREAL_0.neg_isReal (XREAL_0.mul_isReal hinvR hb),
        XREAL_0.neg_isReal (XREAL_0.mul_isReal hinvR hc), ?_⟩
      rw [rls_hadd hV _ _ _ (mem_elem (smul_mem hV ha hu))
            (mem_elem (smul_mem hV hb hv)) (mem_elem (smul_mem hV hc hw))] at hsum
      have h1 : RLVECT_1.smul V a u =
          ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V b v) (RLVECT_1.smul V c w)) :=
        RLVECT_1.th6 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
          (mem_elem (smul_mem hV ha hu))
          (mem_elem (add_mem hV (smul_mem hV hb hv) (smul_mem hV hc hw))) hsum
      have h2 : u = RLVECT_1.smul V (XCMPLX_0.inv a) (RLVECT_1.smul V a u) := by
        rw [sassoc hV hinvR ha (mem_elem hu), real_inv_mul_cancel ha ha0,
            sunital hV (mem_elem hu)]
      rw [h2, h1,
          RLVECT_1.th31 (rls_hab hV) (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
            (mem_elem (smul_mem hV hb hv)) (mem_elem (smul_mem hV hc hw))]
      unfold ALGSTR_0.sub
      rw [th3 hV hb hv, th3 hV hc hw,
          vdist hV hinvR (mem_elem (smul_mem hV (XREAL_0.neg_isReal hb) hv))
            (mem_elem (smul_mem hV (XREAL_0.neg_isReal hc) hw)),
          sassoc hV hinvR (XREAL_0.neg_isReal hb) (mem_elem hv),
          sassoc hV hinvR (XREAL_0.neg_isReal hc) (mem_elem hw),
          real_mul_neg hinvR hb,
          real_mul_neg hinvR hc]

end RLVECT_4

