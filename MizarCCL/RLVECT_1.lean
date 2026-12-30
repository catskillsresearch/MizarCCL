/-
Copyright (c) 1989-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_5
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_0
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0

/-!
# RLVECT_1 — Vectors in Real Linear Space

1–1 translation of Mizar's `RLVECT_1` (`vendor/mml/rlvect_1.miz`,
*Vectors in Real Linear Space*, by Wojciech A. Trybulec).

Defines `RLSStruct`, real linear space axioms (`isAbelian`, `isAddAssociative`,
`isRightZeroed`, `isVectorDistributive`, `isScalarDistributive`,
`isScalarAssociative`, `isScalarUnital`, `TrivialRLSStruct`,
`isRealLinearSpace`, `isZeroed`), scalar multiplication (`smul`),
finite sums (`Sum`), and proves all 83 theorems (`th1`–`th83`).
-/

@[expose] public section

namespace RLVECT_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:50 " ≤ᵉ " => XXREAL_0.le
local infixl:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {T : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hne : T.carrier ≠ (∅ : TarskiSet.{u})) (hx : STRUCT_0.isElement x T) :
    x ∈ T.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (by
    apply TARSKI.extensionality; intro z
    exact ⟨fun hz => False.elim ((XBOOLE_0.def1 _).mp h ⟨z, hz⟩),
           fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)) hx

private theorem mem_elem {T : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ T.carrier) : STRUCT_0.isElement x T :=
  SUBSET_1.isElement_of hx

private theorem zero_isElem (M : ALGSTR_0.AddLoopStr.{u}) :
    STRUCT_0.isElement (STRUCT_0.zero M.toZeroStr) M.toOneSorted :=
  STRUCT_0.zero_isElement M.toZeroStr

private theorem zero_mem {M : ALGSTR_0.AddLoopStr.{u}}
    (hne : M.carrier ≠ (∅ : TarskiSet.{u})) :
    STRUCT_0.zero M.toZeroStr ∈ M.carrier :=
  elem_mem hne (zero_isElem M)

private theorem add_isElem {M : ALGSTR_0.AddMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) (hy : STRUCT_0.isElement y M.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.add M x y) M.toOneSorted :=
  ALGSTR_0.add_isElement M hx hy

private theorem neg_isElem (M : ALGSTR_0.AddLoopStr.{u}) (x : TarskiSet.{u}) :
    STRUCT_0.isElement (ALGSTR_0.neg M x) M.toOneSorted :=
  ALGSTR_0.neg_isElement M x

private theorem sub_isElem {M : ALGSTR_0.AddLoopStr.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.sub M x y) M.toOneSorted :=
  ALGSTR_0.sub_isElement M hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem succ_ne_empty (x : TarskiSet.{u}) : ORDINAL1.succ x ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ ORDINAL1.th6 x)



private theorem restrict_isFunction {f A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunction (RELAT_1.restrict f A) :=
  ⟨RELAT_1.restrict_isRelation f A, fun x y1 y2 h1 h2 =>
    hf.2 x y1 y2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩

private theorem singletonSeq_rng (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅)
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem one_ne_empty : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact succ_ne_empty _

private theorem nat_one : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem nat_two : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem nat_three : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural nat_two

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal nat_one

private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  XREAL_0.natural_isReal nat_two

private theorem three_isReal : XREAL_0.isReal (CARD_1.num3 : TarskiSet.{u}) :=
  XREAL_0.natural_isReal nat_three

private theorem real_isComplex {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  have h1 := XCMPLX_1.th26 ha (XCMPLX_0.neg_isComplex ha)
  rw [XCMPLX_0.def6 ha, XCMPLX_0.def8, XCMPLX_0.neg_involutive ha] at h1
  rw [XCMPLX_0.add_comm ha (real_isComplex zero_isReal)]
  exact h1.symm

private theorem mul_one_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]
  exact ARYTM_0.th19 ha one_isReal rfl

private theorem succ_eq_add_one_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnw : n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn
  have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 FUNCT_3.one).mp nat_one
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 n hnw
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real (XREAL_0.natural_isReal hn) one_isReal,
      ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n hnw) (ARYTM_2.lm5 FUNCT_3.one h1w),
      ← ARYTM_2.lm45 hnw h1w, NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal ORDINAL1.empty_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal hn)]

private theorem one_add_one :
    (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have h := succ_eq_add_one_nat nat_one
  have h2 : ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num2 := by
    rw [one_eq_num1]; rfl
  exact h.symm.trans h2

private theorem two_add_one :
    (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 :=
  (succ_eq_add_one_nat nat_two).symm

-- ============================================================================
-- Structures & Definitions (Def1 - Def9, Def13)
-- ============================================================================

/-- Mizar `RLVECT_1:struct 1` (`RLSStruct`). -/
structure RLSStruct.{u} extends ALGSTR_0.AddLoopStr.{u} where
  Mult : TarskiSet.{u}
  Mult_isFunctionOf :
    FUNCT_2.isFunctionOf Mult (ZFMISC_1.product NUMBERS.REAL carrier) carrier

/-- Mizar `RLVECT_1:mode 1` (`VECTOR of V`). -/
def VECTOR (V : RLSStruct.{u}) (v : TarskiSet.{u}) : Prop :=
  STRUCT_0.isElement v V.toOneSorted

/-- Mizar `RLVECT_1:1`: element of a nonempty 1-sorted structure belongs to its carrier. -/
theorem th1 {V : STRUCT_0.OneSorted.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V) :
    v ∈ V.carrier :=
  elem_mem hne hv

/-- Mizar `RLVECT_1:def 1`: scalar multiplication `a * v`. -/
noncomputable def smul (V : RLSStruct.{u}) (a v : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 V.Mult a v

theorem smul_isElement (V : RLSStruct.{u}) {a v : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hv : VECTOR V v) :
    VECTOR V (smul V a v) := by
  by_cases hV : V.carrier = (∅ : TarskiSet.{u})
  · have hM0 : V.Mult = (∅ : TarskiSet.{u}) := V.Mult_isFunctionOf.2.2 hV
    have h0 : smul V a v = (∅ : TarskiSet.{u}) := by
      unfold smul BINOP_1.apply2; rw [hM0]
      exact FUNCT_1.apply_of_not_mem (fun hm =>
        (XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hm))
    rw [h0]; change SUBSET_1.isElement ∅ V.carrier; rw [hV]
    exact (SUBSET_1.isElement_iff_empty (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)).mpr
      (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)
  · have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
      intro h
      have ha0 : a ∈ (∅ : TarskiSet.{u}) := by rw [← h]; exact ha
      exact (XBOOLE_0.empty_iff a).mp ha0
    exact BINOP_1.apply2_isElement hRne hV V.Mult_isFunctionOf (SUBSET_1.isElement_of ha) hv

/-- Mizar `RLVECT_1:2`: addition equals `(the addF of V).(v, w)`. -/
theorem th2 {V : ALGSTR_0.AddMagma.{u}} (_hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {v w : TarskiSet.{u}} (_hv : STRUCT_0.isElement v V.toOneSorted)
    (_hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.add V v w = BINOP_1.apply2 V.addF v w :=
  rfl

/-- Mizar `RLVECT_1:def 2` (`Abelian`). -/
def isAbelian (M : ALGSTR_0.AddMagma.{u}) : Prop :=
  ∀ v w : TarskiSet.{u},
    STRUCT_0.isElement v M.toOneSorted →
    STRUCT_0.isElement w M.toOneSorted →
    ALGSTR_0.add M v w = ALGSTR_0.add M w v

/-- Mizar `RLVECT_1:def 3` (`add-associative`). -/
def isAddAssociative (M : ALGSTR_0.AddMagma.{u}) : Prop :=
  ∀ u v w : TarskiSet.{u},
    STRUCT_0.isElement u M.toOneSorted →
    STRUCT_0.isElement v M.toOneSorted →
    STRUCT_0.isElement w M.toOneSorted →
    ALGSTR_0.add M (ALGSTR_0.add M u v) w = ALGSTR_0.add M u (ALGSTR_0.add M v w)

/-- Mizar `RLVECT_1:def 4` (`right_zeroed`). -/
def isRightZeroed (M : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ∀ v : TarskiSet.{u},
    STRUCT_0.isElement v M.toOneSorted →
    ALGSTR_0.add M.toAddMagma v (STRUCT_0.zero M.toZeroStr) = v

/-- Mizar `RLVECT_1:def 5` (`vector-distributive`). -/
def isVectorDistributive (V : RLSStruct.{u}) : Prop :=
  ∀ a v w : TarskiSet.{u},
    XREAL_0.isReal a → VECTOR V v → VECTOR V w →
    smul V a (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.add V.toAddMagma (smul V a v) (smul V a w)

/-- Mizar `RLVECT_1:def 6` (`scalar-distributive`). -/
def isScalarDistributive (V : RLSStruct.{u}) : Prop :=
  ∀ a b v : TarskiSet.{u},
    XREAL_0.isReal a → XREAL_0.isReal b → VECTOR V v →
    smul V (a +ᶜ b) v = ALGSTR_0.add V.toAddMagma (smul V a v) (smul V b v)

/-- Mizar `RLVECT_1:def 7` (`scalar-associative`). -/
def isScalarAssociative (V : RLSStruct.{u}) : Prop :=
  ∀ a b v : TarskiSet.{u},
    XREAL_0.isReal a → XREAL_0.isReal b → VECTOR V v →
    smul V (a *ᶜ b) v = smul V a (smul V b v)

/-- Mizar `RLVECT_1:def 8` (`scalar-unital`). -/
def isScalarUnital (V : RLSStruct.{u}) : Prop :=
  ∀ v : TarskiSet.{u}, VECTOR V v → smul V FUNCT_3.one v = v

/-- Mizar `RLVECT_1:def 9` (`Trivial-RLSStruct`). -/
noncomputable def TrivialRLSStruct : RLSStruct.{u} :=
  { toAddLoopStr := ALGSTR_0.TrivialAddLoopStr
    Mult := FUNCT_3.pr2 NUMBERS.REAL CARD_1.num1
    Mult_isFunctionOf := FUNCT_3.pr2_isFunctionOf NUMBERS.REAL CARD_1.num1 }

/-- Mizar `RLVECT_1:mode 2` (`RealLinearSpace`). -/
def isRealLinearSpace (V : RLSStruct.{u}) : Prop :=
  V.carrier ≠ (∅ : TarskiSet.{u}) ∧
  isAbelian V.toAddMagma ∧
  isAddAssociative V.toAddMagma ∧
  isRightZeroed V.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable V.toAddLoopStr ∧
  isVectorDistributive V ∧
  isScalarDistributive V ∧
  isScalarAssociative V ∧
  isScalarUnital V

/-- Mizar `RLVECT_1:def 13` (`zeroed`). -/
def isZeroed (L : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ∀ a : TarskiSet.{u}, STRUCT_0.isElement a L.toOneSorted →
    ALGSTR_0.add L.toAddMagma a (STRUCT_0.zero L.toZeroStr) = a ∧
    ALGSTR_0.add L.toAddMagma (STRUCT_0.zero L.toZeroStr) a = a

-- ============================================================================
-- Additive Loop & Group Theorems (Th3 - Th9, Th12 - Th15, Th17 - Th18, Th21 - Th23, Th27 - Th33)
-- ============================================================================

/-- Mizar `RLVECT_1:3`: add-associative right_zeroed right_complementable implies right_add-cancelable. -/
theorem th3 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V) :
    ALGSTR_0.isRightAddCancelable V.toAddMagma := by
  intro w hw y z hy hz heq
  rcases hrc w hw with ⟨u, hu, hwu⟩
  calc
    y = ALGSTR_0.add V.toAddMagma y (STRUCT_0.zero V.toZeroStr) := (h0 y hy).symm
    _ = ALGSTR_0.add V.toAddMagma y (ALGSTR_0.add V.toAddMagma w u) := by rw [hwu]
    _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma y w) u := (hass y w u hy hw hu).symm
    _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma z w) u := by rw [heq]
    _ = ALGSTR_0.add V.toAddMagma z (ALGSTR_0.add V.toAddMagma w u) := hass z w u hz hw hu
    _ = ALGSTR_0.add V.toAddMagma z (STRUCT_0.zero V.toZeroStr) := by rw [hwu]
    _ = z := h0 z hz

/-- Mizar `RLVECT_1:4`: `v + 0.V = v ∧ 0.V + v = v`. -/
theorem th4 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.add V.toAddMagma v (STRUCT_0.zero V.toZeroStr) = v ∧
    ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) v = v := by
  refine ⟨h0 v hv, ?_⟩
  rcases hrc v hv with ⟨w, hw, hvw⟩
  have hcancel := th3 hass h0 hrc w hw
  have h0e := zero_isElem V
  apply hcancel (ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) v) v
    (add_isElem h0e hv) hv
  calc
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) v) w
      = ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) (ALGSTR_0.add V.toAddMagma v w) :=
          hass _ _ _ h0e hv hw
    _ = ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) (STRUCT_0.zero V.toZeroStr) := by
          rw [hvw]
    _ = STRUCT_0.zero V.toZeroStr := h0 _ h0e
    _ = ALGSTR_0.add V.toAddMagma v w := hvw.symm

private theorem isLeftComplementable_of_right {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V) :
    ALGSTR_0.isLeftComplementable V := by
  intro v hv
  rcases hrc v hv with ⟨w, hw, hvw⟩
  rcases hrc w hw with ⟨u, hu, hwu⟩
  have huv : u = v := by
    calc
      u = ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) u := (th4 hass h0 hrc hu).2.symm
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v w) u := by rw [hvw]
      _ = ALGSTR_0.add V.toAddMagma v (ALGSTR_0.add V.toAddMagma w u) := hass v w u hv hw hu
      _ = ALGSTR_0.add V.toAddMagma v (STRUCT_0.zero V.toZeroStr) := by rw [hwu]
      _ = v := h0 v hv
  exact ⟨w, hw, huv ▸ hwu⟩

/-- Mizar `RLVECT_1:def 10` compatibility: `v + (-v) = 0.V`. -/
theorem def10 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V v) = STRUCT_0.zero V.toZeroStr := by
  have hlc := isLeftComplementable_of_right hass h0 hrc v hv
  have hnv : STRUCT_0.isElement (ALGSTR_0.neg V v) V.toOneSorted := neg_isElem V v
  have hleft : ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V v) v = STRUCT_0.zero V.toZeroStr :=
    ALGSTR_0.neg_spec hlc
  rcases hrc v hv with ⟨w, hw, hvw⟩
  have hcancel := th3 hass h0 hrc v hv
  have hw_eq : ALGSTR_0.neg V v = w := by
    apply hcancel _ _ hnv hw
    rw [hleft]
    rcases hrc w hw with ⟨u, hu, hwu⟩
    have huv : u = v := by
      calc
        u = ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) u := (th4 hass h0 hrc hu).2.symm
        _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v w) u := by rw [hvw]
        _ = ALGSTR_0.add V.toAddMagma v (ALGSTR_0.add V.toAddMagma w u) := hass v w u hv hw hu
        _ = ALGSTR_0.add V.toAddMagma v (STRUCT_0.zero V.toZeroStr) := by rw [hwu]
        _ = v := h0 v hv
    exact (huv ▸ hwu).symm
  rw [hw_eq]; exact hvw

/-- Mizar `RLVECT_1:5`: `v + (-v) = 0.V ∧ (-v) + v = 0.V`. -/
theorem th5 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V v) = STRUCT_0.zero V.toZeroStr ∧
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V v) v = STRUCT_0.zero V.toZeroStr :=
  ⟨def10 hass h0 hrc hv, ALGSTR_0.neg_spec (isLeftComplementable_of_right hass h0 hrc v hv)⟩

/-- Mizar `RLVECT_1:6`: `v + w = 0.V → v = -w`. -/
theorem th6 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted)
    (heq : ALGSTR_0.add V.toAddMagma v w = STRUCT_0.zero V.toZeroStr) :
    v = ALGSTR_0.neg V w := by
  have hcancel := th3 hass h0 hrc w hw
  exact hcancel v (ALGSTR_0.neg V w) hv (neg_isElem V w) (heq.trans (th5 hass h0 hrc hw).2.symm)

/-- Mizar `RLVECT_1:7`: `∃ w, v + w = u`. -/
theorem th7 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted) :
    ∃ w : TarskiSet.{u}, STRUCT_0.isElement w V.toOneSorted ∧
      ALGSTR_0.add V.toAddMagma v w = u := by
  refine ⟨ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V v) u, add_isElem (neg_isElem V v) hu, ?_⟩
  rw [← hass v (ALGSTR_0.neg V v) u hv (neg_isElem V v) hu,
      (th5 hass h0 hrc hv).1, (th4 hass h0 hrc hu).2]

/-- Mizar `RLVECT_1:8`: left and right cancellation. -/
theorem th8 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {w v1 v2 : TarskiSet.{u}}
    (hw : STRUCT_0.isElement w V.toOneSorted)
    (hv1 : STRUCT_0.isElement v1 V.toOneSorted)
    (hv2 : STRUCT_0.isElement v2 V.toOneSorted)
    (h : ALGSTR_0.add V.toAddMagma w v1 = ALGSTR_0.add V.toAddMagma w v2 ∨
         ALGSTR_0.add V.toAddMagma v1 w = ALGSTR_0.add V.toAddMagma v2 w) :
    v1 = v2 := by
  rcases h with hl | hr
  · calc
      v1 = ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) v1 := (th4 hass h0 hrc hv1).2.symm
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) w) v1 := by
            rw [(th5 hass h0 hrc hw).2]
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) (ALGSTR_0.add V.toAddMagma w v1) :=
            hass _ _ _ (neg_isElem V w) hw hv1
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) (ALGSTR_0.add V.toAddMagma w v2) := by
            rw [hl]
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) w) v2 :=
            (hass _ _ _ (neg_isElem V w) hw hv2).symm
      _ = ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) v2 := by
            rw [(th5 hass h0 hrc hw).2]
      _ = v2 := (th4 hass h0 hrc hv2).2
  · exact th3 hass h0 hrc w hw v1 v2 hv1 hv2 hr

/-- Mizar `RLVECT_1:9`: `v + w = v ∨ w + v = v → w = 0.V`. -/
theorem th9 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted)
    (h : ALGSTR_0.add V.toAddMagma v w = v ∨ ALGSTR_0.add V.toAddMagma w v = v) :
    w = STRUCT_0.zero V.toZeroStr := by
  rcases h with hl | hr
  · exact th8 hass h0 hrc hv hw (zero_isElem V) (Or.inl (hl.trans (h0 v hv).symm))
  · exact th8 hass h0 hrc hv hw (zero_isElem V)
      (Or.inr (hr.trans (th4 hass h0 hrc hv).2.symm))

/-- Mizar `RLVECT_1:10`: `a = 0 ∨ v = 0.V → a * v = 0.V`. -/
theorem th10 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v)
    (h : a = (∅ : TarskiSet.{u}) ∨ v = STRUCT_0.zero V.toZeroStr) :
    smul V a v = STRUCT_0.zero V.toZeroStr := by
  rcases hV with ⟨_, _, hass, h0, hrc, hvd, hsd, _, _⟩
  rcases h with rfl | rfl
  · have hadd : ALGSTR_0.add V.toAddMagma (smul V ∅ v) (smul V ∅ v) = smul V ∅ v := by
      rw [← hsd ∅ ∅ v zero_isReal zero_isReal hv, add_zero_c (real_isComplex zero_isReal)]
    exact th9 hass h0 hrc (smul_isElement V zero_isReal hv) (smul_isElement V zero_isReal hv)
      (Or.inl hadd)
  · have h0e := zero_isElem V.toAddLoopStr
    have hadd : ALGSTR_0.add V.toAddMagma (smul V a (STRUCT_0.zero V.toZeroStr))
        (smul V a (STRUCT_0.zero V.toZeroStr)) = smul V a (STRUCT_0.zero V.toZeroStr) := by
      rw [← hvd a _ _ ha h0e h0e, h0 _ h0e]
    exact th9 hass h0 hrc (smul_isElement V ha h0e) (smul_isElement V ha h0e) (Or.inl hadd)

/-- Mizar `RLVECT_1:11`: `a * v = 0.V → a = 0 ∨ v = 0.V`. -/
theorem th11 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v)
    (h : smul V a v = STRUCT_0.zero V.toZeroStr) :
    a = (∅ : TarskiSet.{u}) ∨ v = STRUCT_0.zero V.toZeroStr := by
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · exact Or.inl ha0
  · right
    have hinv : XREAL_0.isReal (XCMPLX_0.inv a) := XREAL_0.inv_isReal ha
    have h1 : (XCMPLX_0.inv a) *ᶜ a = FUNCT_3.one := by
      rw [XCMPLX_0.mul_comm (real_isComplex hinv) (real_isComplex ha)]
      exact (XCMPLX_0.def7 (real_isComplex ha)).1 ha0
    calc
      v = smul V FUNCT_3.one v := (hV.2.2.2.2.2.2.2.2 v hv).symm
      _ = smul V ((XCMPLX_0.inv a) *ᶜ a) v := by rw [h1]
      _ = smul V (XCMPLX_0.inv a) (smul V a v) := hV.2.2.2.2.2.2.2.1 _ _ v hinv ha hv
      _ = smul V (XCMPLX_0.inv a) (STRUCT_0.zero V.toZeroStr) := by rw [h]
      _ = STRUCT_0.zero V.toZeroStr := th10 hV hinv (zero_isElem V.toAddLoopStr) (Or.inr rfl)

/-- Mizar `RLVECT_1:12`: `- 0.V = 0.V`. -/
theorem th12 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V) :
    ALGSTR_0.neg V (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr :=
  (th6 hass h0 hrc (zero_isElem V) (zero_isElem V) (h0 _ (zero_isElem V))).symm

/-- Mizar `RLVECT_1:13`: `v - 0.V = v`. -/
theorem th13 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.sub V v (STRUCT_0.zero V.toZeroStr) = v := by
  unfold ALGSTR_0.sub
  rw [th12 hass h0 hrc, h0 v hv]

/-- Mizar `RLVECT_1:14`: `0.V - v = -v`. -/
theorem th14 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (_hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.sub V (STRUCT_0.zero V.toZeroStr) v = ALGSTR_0.neg V v :=
  (th4 hass h0 hrc (neg_isElem V v)).2

/-- Mizar `RLVECT_1:15`: `v - v = 0.V`. -/
theorem th15 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.sub V v v = STRUCT_0.zero V.toZeroStr :=
  def10 hass h0 hrc hv

/-- Mizar `RLVECT_1:16`: `-v = (-1) * v`. -/
theorem th16 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    ALGSTR_0.neg V.toAddLoopStr v = smul V (-ᶜ FUNCT_3.one) v := by
  have hm1 : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) := XREAL_0.neg_isReal one_isReal
  symm
  apply th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (smul_isElement V hm1 hv) hv
  calc
    ALGSTR_0.add V.toAddMagma (smul V (-ᶜ FUNCT_3.one) v) v
      = ALGSTR_0.add V.toAddMagma (smul V (-ᶜ FUNCT_3.one) v) (smul V FUNCT_3.one v) := by
          rw [hV.2.2.2.2.2.2.2.2 v hv]
    _ = smul V ((-ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) v :=
          (hV.2.2.2.2.2.2.1 _ _ v hm1 one_isReal hv).symm
    _ = smul V (∅ : TarskiSet.{u}) v := by
          rw [XCMPLX_0.add_comm (real_isComplex hm1) (real_isComplex one_isReal),
              XCMPLX_0.def6 (real_isComplex one_isReal)]
    _ = STRUCT_0.zero V.toZeroStr := th10 hV zero_isReal hv (Or.inl rfl)

/-- Mizar `RLVECT_1:17`: `-(-v) = v`. -/
theorem th17 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.neg V (ALGSTR_0.neg V v) = v :=
  (th6 hass h0 hrc hv (neg_isElem V v) (th5 hass h0 hrc hv).1).symm

/-- Mizar `RLVECT_1:18`: `-v = -w → v = w`. -/
theorem th18 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted)
    (heq : ALGSTR_0.neg V v = ALGSTR_0.neg V w) :
    v = w := by
  rw [← th17 hass h0 hrc hv, ← th17 hass h0 hrc hw, heq]

/-- Mizar `RLVECT_1:19`: `v = -v → v = 0.V` (in a RealLinearSpace). -/
theorem th19 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v)
    (heq : v = ALGSTR_0.neg V.toAddLoopStr v) :
    v = STRUCT_0.zero V.toZeroStr := by
  have h2 : smul V CARD_1.num2 v = STRUCT_0.zero V.toZeroStr := by
    calc
      smul V CARD_1.num2 v = smul V ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) v := by
        rw [one_add_one]
      _ = ALGSTR_0.add V.toAddMagma (smul V FUNCT_3.one v) (smul V FUNCT_3.one v) :=
        hV.2.2.2.2.2.2.1 _ _ v one_isReal one_isReal hv
      _ = ALGSTR_0.add V.toAddMagma v v := by rw [hV.2.2.2.2.2.2.2.2 v hv]
      _ = ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr v) := congrArg (ALGSTR_0.add V.toAddMagma v) heq
      _ = STRUCT_0.zero V.toZeroStr := (th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).1
  rcases th11 hV two_isReal hv h2 with h20 | hv0
  · exact False.elim (succ_ne_empty _ h20)
  · exact hv0

/-- Mizar `RLVECT_1:20`: `v + v = 0.V → v = 0.V`. -/
theorem th20 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v)
    (heq : ALGSTR_0.add V.toAddMagma v v = STRUCT_0.zero V.toZeroStr) :
    v = STRUCT_0.zero V.toZeroStr :=
  th19 hV hv (th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv heq)

/-- Mizar `RLVECT_1:21`: `v - w = 0.V → v = w`. -/
theorem th21 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted)
    (heq : ALGSTR_0.sub V v w = STRUCT_0.zero V.toZeroStr) :
    v = w := by
  have h1 := th6 hass h0 hrc hv (neg_isElem V w) heq
  rw [th17 hass h0 hrc hw] at h1
  exact h1

/-- Mizar `RLVECT_1:22`: `∃ w, v - w = u`. -/
theorem th22 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v : TarskiSet.{u}} (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    ∃ w : TarskiSet.{u}, STRUCT_0.isElement w V.toOneSorted ∧
      ALGSTR_0.sub V v w = u := by
  rcases th7 hass h0 hrc hv hu with ⟨w0, hw0, hvw0⟩
  refine ⟨ALGSTR_0.neg V w0, neg_isElem V w0, ?_⟩
  unfold ALGSTR_0.sub
  rw [th17 hass h0 hrc hw0]
  exact hvw0

/-- Mizar `RLVECT_1:23`: `w - v1 = w - v2 → v1 = v2`. -/
theorem th23 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {w v1 v2 : TarskiSet.{u}}
    (hw : STRUCT_0.isElement w V.toOneSorted)
    (hv1 : STRUCT_0.isElement v1 V.toOneSorted)
    (hv2 : STRUCT_0.isElement v2 V.toOneSorted)
    (heq : ALGSTR_0.sub V w v1 = ALGSTR_0.sub V w v2) :
    v1 = v2 :=
  th18 hass h0 hrc hv1 hv2
    (th8 hass h0 hrc hw (neg_isElem V v1) (neg_isElem V v2) (Or.inl heq))

/-- Mizar `RLVECT_1:24`: `a * (-v) = (-a) * v`. -/
theorem th24 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) :
    smul V a (ALGSTR_0.neg V.toAddLoopStr v) = smul V (-ᶜ a) v := by
  have hm1 : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) := XREAL_0.neg_isReal one_isReal
  have hma : a *ᶜ (-ᶜ FUNCT_3.one) = -ᶜ a := by
    rw [XCMPLX_0.mul_comm (real_isComplex ha) (real_isComplex hm1),
        XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex ha),
        XCMPLX_0.mul_comm (real_isComplex one_isReal) (real_isComplex ha),
        mul_one_real ha]
  rw [th16 hV hv, ← hV.2.2.2.2.2.2.2.1 a (-ᶜ FUNCT_3.one) v ha hm1 hv, hma]

/-- Mizar `RLVECT_1:25`: `a * (-v) = -(a * v)`. -/
theorem th25 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) :
    smul V a (ALGSTR_0.neg V.toAddLoopStr v) = ALGSTR_0.neg V.toAddLoopStr (smul V a v) := by
  have h1 : ALGSTR_0.add V.toAddMagma (smul V a (ALGSTR_0.neg V.toAddLoopStr v)) (smul V a v) =
      STRUCT_0.zero V.toZeroStr := by
    rw [← hV.2.2.2.2.2.1 a _ v ha (neg_isElem V.toAddLoopStr v) hv,
        (th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).2,
        th10 hV ha (zero_isElem V.toAddLoopStr) (Or.inr rfl)]
  exact th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
    (smul_isElement V ha (neg_isElem V.toAddLoopStr v)) (smul_isElement V ha hv) h1

/-- Mizar `RLVECT_1:26`: `(-a) * (-v) = a * v`. -/
theorem th26 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) :
    smul V (-ᶜ a) (ALGSTR_0.neg V.toAddLoopStr v) = smul V a v := by
  have hna : XREAL_0.isReal (-ᶜ a) := XREAL_0.neg_isReal ha
  rw [th25 hV hna hv, ← th24 hV ha hv, th25 hV ha hv,
      th17 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (smul_isElement V ha hv)]

/-- Mizar `RLVECT_1:27`: `v - (u + w) = (v - w) - u`. -/
theorem th27 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.sub V v (ALGSTR_0.add V.toAddMagma u w) =
      ALGSTR_0.sub V (ALGSTR_0.sub V v w) u := by
  have hneg : ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma u w) =
      ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) (ALGSTR_0.neg V u) := by
    symm
    apply th6 hass h0 hrc (add_isElem (neg_isElem V w) (neg_isElem V u)) (add_isElem hu hw)
    calc
      ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) (ALGSTR_0.neg V u))
          (ALGSTR_0.add V.toAddMagma u w)
        = ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w)
            (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V u) (ALGSTR_0.add V.toAddMagma u w)) :=
            hass _ _ _ (neg_isElem V w) (neg_isElem V u) (add_isElem hu hw)
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w)
            (ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V u) u) w) := by
            rw [hass _ _ _ (neg_isElem V u) hu hw]
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w)
            (ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) w) := by
            rw [(th5 hass h0 hrc hu).2]
      _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V w) w := by rw [(th4 hass h0 hrc hw).2]
      _ = STRUCT_0.zero V.toZeroStr := (th5 hass h0 hrc hw).2
  unfold ALGSTR_0.sub
  rw [hneg, hass v (ALGSTR_0.neg V w) (ALGSTR_0.neg V u) hv (neg_isElem V w) (neg_isElem V u)]

/-- Mizar `RLVECT_1:28`: `(v + u) - w = v + (u - w)`. -/
theorem th28 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    {v u w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (_hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.sub V (ALGSTR_0.add V.toAddMagma v u) w =
      ALGSTR_0.add V.toAddMagma v (ALGSTR_0.sub V u w) :=
  hass v u (ALGSTR_0.neg V w) hv hu (neg_isElem V w)

/-- Mizar `RLVECT_1:29`: `v - (u - w) = (v - u) + w`. -/
theorem th29 {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.sub V v (ALGSTR_0.sub V u w) =
      ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V v u) w := by
  have h1 := th27 hass h0 hrc hv hu (neg_isElem V w)
  unfold ALGSTR_0.sub at h1 ⊢
  rw [h1, th17 hass h0 hrc hw,
      hass v w (ALGSTR_0.neg V u) hv hw (neg_isElem V u),
      hab w (ALGSTR_0.neg V u) hw (neg_isElem V u),
      ← hass v (ALGSTR_0.neg V u) w hv (neg_isElem V u) hw]

/-- Mizar `RLVECT_1:30`: `-(v + w) = (-w) - v`. -/
theorem th30 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.sub V (ALGSTR_0.neg V w) v := by
  have h1 := th27 hass h0 hrc (zero_isElem V) hv hw
  rw [th14 hass h0 hrc (add_isElem hv hw), th14 hass h0 hrc hw] at h1
  exact h1

/-- Mizar `RLVECT_1:31`: `-(v + w) = (-v) - w` (Abelian). -/
theorem th31 {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.sub V (ALGSTR_0.neg V v) w := by
  rw [hab v w hv hw]
  exact th30 hass h0 hrc hw hv

/-- Mizar `RLVECT_1:32`: `(-v) - w = (-w) - v` (Abelian). -/
theorem th32 {V : ALGSTR_0.AddLoopStr.{u}}
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.sub V (ALGSTR_0.neg V v) w = ALGSTR_0.sub V (ALGSTR_0.neg V w) v := by
  rw [← th31 hab hass h0 hrc hv hw, th30 hass h0 hrc hv hw]

/-- Mizar `RLVECT_1:33`: `-(v - w) = w + (-v)`. -/
theorem th33 {V : ALGSTR_0.AddLoopStr.{u}}
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V (ALGSTR_0.sub V v w) = ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V v) := by
  unfold ALGSTR_0.sub
  rw [th30 hass h0 hrc hv (neg_isElem V w), th17 hass h0 hrc hw]
  rfl

/-- Mizar `RLVECT_1:34`: `a * (v - w) = a * v - a * w`. -/
theorem th34 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v w : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) (hw : VECTOR V w) :
    smul V a (ALGSTR_0.sub V.toAddLoopStr v w) =
      ALGSTR_0.sub V.toAddLoopStr (smul V a v) (smul V a w) := by
  unfold ALGSTR_0.sub
  rw [hV.2.2.2.2.2.1 a v (ALGSTR_0.neg V.toAddLoopStr w) ha hv (neg_isElem V.toAddLoopStr w),
      th25 hV ha hw]

/-- Mizar `RLVECT_1:35`: `(a - b) * v = a * v - b * v`. -/
theorem th35 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a b v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hv : VECTOR V v) :
    smul V (a -ᶜ b) v = ALGSTR_0.sub V.toAddLoopStr (smul V a v) (smul V b v) := by
  have hnb : XREAL_0.isReal (-ᶜ b) := XREAL_0.neg_isReal hb
  rw [XCMPLX_0.def8, hV.2.2.2.2.2.2.1 a (-ᶜ b) v ha hnb hv, ← th24 hV hb hv, th25 hV hb hv]
  rfl

/-- Mizar `RLVECT_1:36`: `a ≠ 0 ∧ a * v = a * w → v = w`. -/
theorem th36 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v w : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) (hw : VECTOR V w)
    (ha0 : a ≠ (∅ : TarskiSet.{u})) (heq : smul V a v = smul V a w) :
    v = w := by
  have hsub : smul V a (ALGSTR_0.sub V.toAddLoopStr v w) = STRUCT_0.zero V.toZeroStr := by
    rw [th34 hV ha hv hw, heq]
    exact th15 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (smul_isElement V ha hw)
  rcases th11 hV ha (sub_isElem hv) hsub with h0 | hvw0
  · exact False.elim (ha0 h0)
  · exact th21 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hw hvw0

/-- Mizar `RLVECT_1:37`: `v ≠ 0.V ∧ a * v = b * v → a = b`. -/
theorem th37 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a b v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hv : VECTOR V v)
    (hv0 : v ≠ STRUCT_0.zero V.toZeroStr) (heq : smul V a v = smul V b v) :
    a = b := by
  have hsub : smul V (a -ᶜ b) v = STRUCT_0.zero V.toZeroStr := by
    rw [th35 hV ha hb hv, heq]
    exact th15 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (smul_isElement V hb hv)
  rcases th11 hV (XREAL_0.sub_isReal ha hb) hv hsub with hab0 | h0
  · exact XCMPLX_1.th15 (real_isComplex ha) (real_isComplex hb) hab0
  · exact False.elim (hv0 h0)

-- ============================================================================
-- Finite Sums (Def12 & Th38 - Th83)
-- ============================================================================

private theorem nat_le_of_lt_succ {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : a <ᵉ (b +ᶜ FUNCT_3.one)) : a ≤ᵉ b :=
  (NAT_1.th13 ha hb).mp h

private theorem nat_succ_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : a <ᵉ b) : (a +ᶜ FUNCT_3.one) ≤ᵉ b := by
  rcases NAT_1.th6 hb with rfl | ⟨n, hn, rfl⟩
  · exfalso
    have h0 : (∅ : TarskiSet.{u}) ≤ᵉ a := NAT_1.th2 ha
    exact h.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ha))
      (XREAL_0.real_isExtReal zero_isReal) h.1 h0)
  · have hale : a ≤ᵉ n := (NAT_1.th13 ha hn).mp h
    exact XREAL_1.th7 (XREAL_0.natural_isReal ha) (XREAL_0.natural_isReal hn)
      one_isReal one_isReal hale (XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal))

private theorem nat_lt_succ_self {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a <ᵉ (a +ᶜ FUNCT_3.one) :=
  (NAT_1.th13 ha ha).mpr (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ha)))

private theorem lt_of_lt_of_le_e {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc hab.1 hbc,
   fun hac => hab.2 (XXREAL_0.th1 ha hb hab.1 (hac ▸ hbc))⟩

private theorem lt_trans_e {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le_e ha hb hc hab hbc.1

private theorem lt_of_not_le_e {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h : ¬ (a ≤ᵉ b)) : b <ᵉ a := by
  rcases XXREAL_0.le_connected ha hb with h1 | h2
  · exact False.elim (h h1)
  · exact ⟨h2, fun heq => h (heq ▸ XXREAL_0.le_refl hb)⟩

private theorem lt_len_succ_mem_dom {F j : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequence F) (hj : ORDINAL1.isNatural j)
    (hjt : j <ᵉ FINSEQ_1.len F) :
    (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
  rw [← FINSEQ_1.def3 hF]
  have hj1 := NAT_1.add_isNatural hj nat_one
  refine (FINSEQ_1.th1 hj1).mpr ⟨?_, nat_succ_le_of_lt hj (FINSEQ_1.len_isNatural hF) hjt⟩
  rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hj)) (real_isComplex one_isReal)]
  exact NAT_1.th11 nat_one hj

private theorem apply_mem_carrier {V : ALGSTR_0.AddLoopStr.{u}} {F k : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) (hk : k ∈ RELAT_1.dom F) :
    FUNCT_1.apply F k ∈ V.carrier :=
  hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hk, rfl⟩)

theorem sum_seq_exists {V : ALGSTR_0.AddLoopStr.{u}}
    (hne : V.carrier ≠ (∅ : TarskiSet.{u})) {F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) :
    ∃ f : TarskiSet.{u},
      FUNCT_2.isFunctionOf f ORDINAL1.omega V.carrier ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr ∧
      ∀ j : TarskiSet.{u}, ORDINAL1.isNatural j →
        j <ᵉ FINSEQ_1.len F →
        FUNCT_1.apply f (j +ᶜ FUNCT_3.one) =
          ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) := by
  classical
  let recF : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun j x =>
    if FUNCT_1.apply F (j +ᶜ FUNCT_3.one) ∈ V.carrier then
      ALGSTR_0.add V.toAddMagma x (FUNCT_1.apply F (j +ᶜ FUNCT_3.one))
    else
      STRUCT_0.zero V.toZeroStr
  have hRec : ∀ n x : TarskiSet.{u}, ORDINAL1.isNatural n → x ∈ V.carrier → recF n x ∈ V.carrier := by
    intro n x _ hx
    dsimp only [recF]
    split
    · next hmem => exact elem_mem hne (add_isElem (mem_elem hx) (mem_elem hmem))
    · exact zero_mem hne
  rcases NAT_1.sch_LambdaRecExD hne (zero_mem hne) recF hRec with ⟨f, hf, hf0, hfstep⟩
  refine ⟨f, hf, hf0, fun j hj hlt => ?_⟩
  rw [hfstep j hj]
  dsimp only [recF]
  have hmem : FUNCT_1.apply F (j +ᶜ FUNCT_3.one) ∈ V.carrier :=
    apply_mem_carrier hF (lt_len_succ_mem_dom hF.1 hj hlt)
  rw [ite_eq_left hmem]

private theorem sum_seq_agree {V : ALGSTR_0.AddLoopStr.{u}} {F f1 f2 : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequence F)
    (h10 : FUNCT_1.apply f1 (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr)
    (h20 : FUNCT_1.apply f2 (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr)
    (h1s : ∀ j, ORDINAL1.isNatural j → j <ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f1 (j +ᶜ FUNCT_3.one) =
        ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f1 j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)))
    (h2s : ∀ j, ORDINAL1.isNatural j → j <ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f2 (j +ᶜ FUNCT_3.one) =
        ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f2 j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one))) :
    ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → k ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f1 k = FUNCT_1.apply f2 k := by
  have hInd := NAT_1.sch_Ind (fun k => k ≤ᵉ FINSEQ_1.len F → FUNCT_1.apply f1 k = FUNCT_1.apply f2 k)
    (fun _ => h10.trans h20.symm)
    (fun k hk ih hk1le => by
      have hklt : k <ᵉ FINSEQ_1.len F :=
        lt_of_lt_of_le_e
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hk))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hk nat_one)))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF)))
          (nat_lt_succ_self hk) hk1le
      rw [h1s k hk hklt, h2s k hk hklt, ih hklt.1])
  intro k hk hle
  exact hInd k ((ORDINAL1.def12 _).mp hk) hle

/-- Mizar `RLVECT_1:def 12`: `Sum(F)` of a finite sequence of elements of `V`. -/
noncomputable def Sum (V : ALGSTR_0.AddLoopStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : V.carrier ≠ (∅ : TarskiSet.{u}) ∧ FINSEQ_1.isFinSequenceOf V.carrier F then
    FUNCT_1.apply (Classical.choose (sum_seq_exists h.1 h.2)) (FINSEQ_1.len F)
  else
    STRUCT_0.zero V.toZeroStr

theorem Sum_isElement (V : ALGSTR_0.AddLoopStr.{u}) (F : TarskiSet.{u}) :
    STRUCT_0.isElement (Sum V F) V.toOneSorted := by
  classical
  unfold Sum
  split
  · next h =>
    have hf := (Classical.choose_spec (sum_seq_exists h.1 h.2)).1
    have hlen : FINSEQ_1.len F ∈ ORDINAL1.omega :=
      (ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural h.2.1)
    exact mem_elem (FUNCT_2.th5 hf h.1 hlen)
  · exact zero_isElem V

/-- Mizar `RLVECT_1:def 12` characterization: existence and uniqueness of `Sum(F)`. -/
theorem def12_exists {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F) :
    ∃ f : TarskiSet.{u},
      FUNCT_2.isFunctionOf f ORDINAL1.omega V.carrier ∧
      Sum V F = FUNCT_1.apply f (FINSEQ_1.len F) ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr ∧
      ∀ j : TarskiSet.{u}, ORDINAL1.isNatural j →
        j <ᵉ FINSEQ_1.len F →
        FUNCT_1.apply f (j +ᶜ FUNCT_3.one) =
          ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) := by
  classical
  have h : V.carrier ≠ (∅ : TarskiSet.{u}) ∧ FINSEQ_1.isFinSequenceOf V.carrier F := ⟨hne, hF⟩
  have hspec := Classical.choose_spec (sum_seq_exists h.1 h.2)
  refine ⟨Classical.choose (sum_seq_exists h.1 h.2), hspec.1, ?_, hspec.2.1, hspec.2.2⟩
  unfold Sum; rw [dite_eq_left h]

theorem def12_eq {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {F f : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hf0 : FUNCT_1.apply f (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr)
    (hfs : ∀ j : TarskiSet.{u}, ORDINAL1.isNatural j →
      j <ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f (j +ᶜ FUNCT_3.one) =
        ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f j) (FUNCT_1.apply F (j +ᶜ FUNCT_3.one))) :
    Sum V F = FUNCT_1.apply f (FINSEQ_1.len F) := by
  rcases def12_exists hne hF with ⟨g, _, hSum, hg0, hgs⟩
  rw [hSum]
  exact sum_seq_agree hF.1 hg0 hf0 hgs hfs (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1)
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF.1))))

/-- Mizar `RLVECT_1:38`: `len F = len G + 1 ∧ G = F | dom G ∧ v = F.(len F) → Sum F = Sum G + v`. -/
theorem th38 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {F G v : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G +ᶜ FUNCT_3.one)
    (hres : G = RELAT_1.restrict F (RELAT_1.dom G))
    (hv : v = FUNCT_1.apply F (FINSEQ_1.len F)) :
    Sum V F = ALGSTR_0.add V.toAddMagma (Sum V G) v := by
  rcases def12_exists hne hF with ⟨f, _, hSumF, hf0, hfs⟩
  have hGlen := FINSEQ_1.len_isNatural hG.1
  have hSumG : Sum V G = FUNCT_1.apply f (FINSEQ_1.len G) := by
    apply def12_eq hne hG hf0
    intro j hj hlt
    have hltF : j <ᵉ FINSEQ_1.len F := by
      rw [hlen]
      exact lt_trans_e
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hj))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hGlen))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hGlen nat_one)))
        hlt (nat_lt_succ_self hGlen)
    have hdomG : (j +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := lt_len_succ_mem_dom hG.1 hj hlt
    have hFG : FUNCT_1.apply G (j +ᶜ FUNCT_3.one) = FUNCT_1.apply F (j +ᶜ FUNCT_3.one) := by
      have h1 := FUNCT_1.th49 hF.1.1.2 hdomG
      exact hres ▸ h1
    rw [hFG]
    exact hfs j hj hltF
  rw [hSumF, hSumG, hlen, hv, hlen]
  exact hfs (FINSEQ_1.len G) hGlen (by rw [hlen]; exact nat_lt_succ_self hGlen)

private theorem sum_concat_singleton {V : ALGSTR_0.AddLoopStr.{u}}
    (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {G v : TarskiSet.{u}}
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (G ^ᶠ FINSEQ_1.singletonSeq v) = ALGSTR_0.add V.toAddMagma (Sum V G) v := by
  have hvmem : v ∈ V.carrier := elem_mem hne hv
  have hs : FINSEQ_1.isFinSequenceOf V.carrier (FINSEQ_1.singletonSeq v) := FINSEQ_1.th74 hvmem
  have hF : FINSEQ_1.isFinSequenceOf V.carrier (G ^ᶠ FINSEQ_1.singletonSeq v) := FINSEQ_1.th75 hG hs
  have hlen : FINSEQ_1.len (G ^ᶠ FINSEQ_1.singletonSeq v) = FINSEQ_1.len G +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hG.1 hs.1, FINSEQ_1.len_singletonSeq]
  have hres : G = RELAT_1.restrict (G ^ᶠ FINSEQ_1.singletonSeq v) (RELAT_1.dom G) := by
    apply FUNCT_1.th2 hG.1.1 (restrict_isFunction hF.1.1)
    · rw [RELAT_1.th61]
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4]
      exact ⟨fun hx => ⟨FINSEQ_1.th26 hG.1 hs.1 x hx, hx⟩, fun h => h.2⟩
    · intro x hx
      rw [FUNCT_1.th49 hF.1.1.2 hx]
      exact (FINSEQ_1.def7 hG.1 hs.1).2.1 x hx |>.symm
  have hval : v = FUNCT_1.apply (G ^ᶠ FINSEQ_1.singletonSeq v)
      (FINSEQ_1.len (G ^ᶠ FINSEQ_1.singletonSeq v)) := by
    rw [hlen]; exact (FINSEQ_1.th42 hG.1 v).symm
  exact th38 hne hF hG hlen hres hval

/-- Mizar `RLVECT_1:43`: `Sum(<*>(the carrier of V)) = 0.V`. -/
theorem th43 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) :
    Sum V (FINSEQ_1.emptySeq V.carrier) = STRUCT_0.zero V.toZeroStr := by
  rcases def12_exists hne (FINSEQ_1.emptySeq_isFinSequenceOf V.carrier) with ⟨f, _, hSum, hf0, _⟩
  rw [hSum]
  change FUNCT_1.apply f (FINSEQ_1.len (∅ : TarskiSet.{u})) = STRUCT_0.zero V.toZeroStr
  rw [FINSEQ_1.len_empty, hf0]

/-- Mizar `RLVECT_1:39`: scalar linearity of `Sum`. -/
theorem th39 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a F G : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ k : TarskiSet.{u}, k ∈ RELAT_1.dom F →
      FUNCT_1.apply F k = smul V a (FUNCT_1.apply G k)) :
    Sum V.toAddLoopStr F = smul V a (Sum V.toAddLoopStr G) := by
  rcases def12_exists hV.1 hF with ⟨f, hf, hSumF, hf0, hfs⟩
  rcases def12_exists hV.1 hG with ⟨g, hg, hSumG, hg0, hgs⟩
  have hInd := NAT_1.sch_Ind
    (fun k => k ≤ᵉ FINSEQ_1.len F → FUNCT_1.apply f k = smul V a (FUNCT_1.apply g k))
    (fun _ => by
      rw [hf0, hg0]
      exact (th10 hV ha (zero_isElem V.toAddLoopStr) (Or.inr rfl)).symm)
    (fun k hk ih hk1le => by
      have hklt : k <ᵉ FINSEQ_1.len F :=
        lt_of_lt_of_le_e
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hk))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hk nat_one)))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF.1)))
          (nat_lt_succ_self hk) hk1le
      have hkltG : k <ᵉ FINSEQ_1.len G := hlen ▸ hklt
      have hk1domF : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := lt_len_succ_mem_dom hF.1 hk hklt
      have hk1domG : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := lt_len_succ_mem_dom hG.1 hk hkltG
      have hgk : VECTOR V (FUNCT_1.apply g k) :=
        mem_elem (FUNCT_2.th5 hg hV.1 ((ORDINAL1.def12 _).mp hk))
      have hGk : VECTOR V (FUNCT_1.apply G (k +ᶜ FUNCT_3.one)) :=
        mem_elem (apply_mem_carrier hG hk1domG)
      rw [hfs k hk hklt, hgs k hk hkltG, ih hklt.1, hpt _ hk1domF,
          hV.2.2.2.2.2.1 a _ _ ha hgk hGk])
  rw [hSumF, hSumG, ← hlen]
  exact hInd (FINSEQ_1.len F) ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hF.1))
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF.1))))

/-- Mizar `RLVECT_1:40`: negation of `Sum`. -/
theorem th40 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hlen : FINSEQ_1.len F = FINSEQ_1.len G)
    (hpt : ∀ k : TarskiSet.{u}, k ∈ RELAT_1.dom F →
      FUNCT_1.apply F k = ALGSTR_0.neg V (FUNCT_1.apply G k)) :
    Sum V F = ALGSTR_0.neg V (Sum V G) := by
  rcases def12_exists hne hF with ⟨f, _, hSumF, hf0, hfs⟩
  rcases def12_exists hne hG with ⟨g, hg, hSumG, hg0, hgs⟩
  have hInd := NAT_1.sch_Ind
    (fun k => k ≤ᵉ FINSEQ_1.len F → FUNCT_1.apply f k = ALGSTR_0.neg V (FUNCT_1.apply g k))
    (fun _ => by rw [hf0, hg0, th12 hass h0 hrc])
    (fun k hk ih hk1le => by
      have hklt : k <ᵉ FINSEQ_1.len F :=
        lt_of_lt_of_le_e
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hk))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hk nat_one)))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF.1)))
          (nat_lt_succ_self hk) hk1le
      have hkltG : k <ᵉ FINSEQ_1.len G := hlen ▸ hklt
      have hk1domF : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := lt_len_succ_mem_dom hF.1 hk hklt
      have hk1domG : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := lt_len_succ_mem_dom hG.1 hk hkltG
      have hgk : STRUCT_0.isElement (FUNCT_1.apply g k) V.toOneSorted :=
        mem_elem (FUNCT_2.th5 hg hne ((ORDINAL1.def12 _).mp hk))
      have hGk : STRUCT_0.isElement (FUNCT_1.apply G (k +ᶜ FUNCT_3.one)) V.toOneSorted :=
        mem_elem (apply_mem_carrier hG hk1domG)
      rw [hfs k hk hklt, hgs k hk hkltG, ih hklt.1, hpt _ hk1domF, th31 hab hass h0 hrc hgk hGk]
      rfl)
  rw [hSumF, hSumG, ← hlen]
  exact hInd (FINSEQ_1.len F) ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hF.1))
    (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF.1))))

/-- Mizar `RLVECT_1:41`: `Sum(F ^ G) = Sum(F) + Sum(G)`. -/
theorem th41 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    {F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G) :
    Sum V (F ^ᶠ G) = ALGSTR_0.add V.toAddMagma (Sum V F) (Sum V G) := by
  have hInd := NAT_1.sch_Ind
    (fun n => ∀ G : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf V.carrier G →
      FINSEQ_1.len G = n → Sum V (F ^ᶠ G) = ALGSTR_0.add V.toAddMagma (Sum V F) (Sum V G))
    (fun G hG hlen0 => by
      have hG0 : G = (∅ : TarskiSet.{u}) := by
        apply Classical.byContradiction; intro hneG
        have h1le := (FINSEQ_1.th20 hG.1).mp hneG
        rw [hlen0] at h1le
        exact one_ne_empty
          (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
            (XREAL_0.real_isExtReal zero_isReal) h1le (NAT_1.th2 nat_one))
      rw [hG0, (FINSEQ_1.th34 hF.1).1]
      have h0S : Sum V (∅ : TarskiSet.{u}) = STRUCT_0.zero V.toZeroStr := th43 hne
      rw [h0S, h0 _ (Sum_isElement V F)])
    (fun n hn ih G hG hlenn1 => by
      have hGne : G ≠ (∅ : TarskiSet.{u}) := by
        intro h0G; rw [h0G, FINSEQ_1.len_empty] at hlenn1
        have hle := NAT_1.th11 nat_one hn
        rw [XCMPLX_0.add_comm (real_isComplex one_isReal) (real_isComplex (XREAL_0.natural_isReal hn)),
            ← hlenn1] at hle
        exact one_ne_empty
          (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
            (XREAL_0.real_isExtReal zero_isReal) hle (NAT_1.th2 nat_one))
      rcases FINSEQ_1.th46 hG.1 hGne with ⟨q, x, hq, hGeq⟩
      have hqsub : RELAT_1.rng q ⊆ V.carrier := fun y hy =>
        hG.2 y (hGeq ▸ (FINSEQ_1.th31 hq (FINSEQ_1.singletonSeq_isFinSequence x) ▸
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)))
      have hqOf : FINSEQ_1.isFinSequenceOf V.carrier q := ⟨hq, hqsub⟩
      have hxmem : x ∈ V.carrier := by
        have hxrng : x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
          rw [singletonSeq_rng x]; exact (TARSKI.def1 _ _).mpr rfl
        exact hG.2 x (hGeq ▸ (FINSEQ_1.th31 hq (FINSEQ_1.singletonSeq_isFinSequence x) ▸
          (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxrng)))
      have hqlen : FINSEQ_1.len q = n := by
        have h1 : FINSEQ_1.len q +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := by
          rw [← hlenn1, hGeq, FINSEQ_1.th22 hq (FINSEQ_1.singletonSeq_isFinSequence x),
              FINSEQ_1.len_singletonSeq]
        exact XCMPLX_1.th2 (real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hq)))
          (real_isComplex (XREAL_0.natural_isReal hn)) (real_isComplex one_isReal) h1
      rw [hGeq, ← FINSEQ_1.th32 hF.1 hq (FINSEQ_1.singletonSeq_isFinSequence x),
          sum_concat_singleton hne (FINSEQ_1.th75 hF hqOf) (mem_elem hxmem),
          sum_concat_singleton hne hqOf (mem_elem hxmem),
          ih q hqOf hqlen,
          hass _ _ _ (Sum_isElement V F) (Sum_isElement V q) (mem_elem hxmem)])
  exact hInd (FINSEQ_1.len G) ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hG.1)) G hG rfl

private theorem finseq_split_at {V : ALGSTR_0.AddLoopStr.{u}} {G i : TarskiSet.{u}}
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hi : i ∈ RELAT_1.dom G) :
    ∃ G1 G2 : TarskiSet.{u},
      FINSEQ_1.isFinSequenceOf V.carrier G1 ∧
      FINSEQ_1.isFinSequenceOf V.carrier G2 ∧
      G = (G1 ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply G i)) ^ᶠ G2 := by
  have hGfin := hG.1
  have hlenG := FINSEQ_1.len_isNatural hGfin
  have hiSeg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len G) := FINSEQ_1.def3 hGfin ▸ hi
  have hiNat : ORDINAL1.isNatural i :=
    (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp hiSeg).1
  have h1lei : FUNCT_3.one ≤ᵉ i := ((FINSEQ_1.def1 _ _).mp hiSeg).2.1
  have hilen : i ≤ᵉ FINSEQ_1.len G := ((FINSEQ_1.def1 _ _).mp hiSeg).2.2
  have hine0 : i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0] at h1lei
    exact one_ne_empty
      (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
        (XREAL_0.real_isExtReal zero_isReal) h1lei (NAT_1.th2 nat_one))
  rcases NAT_1.th6 hiNat with h0 | ⟨m, hm, himeq⟩
  · exact False.elim (hine0 h0)
  · -- G1 = G | Seg m
    let G1 := RELAT_1.restrict G (FINSEQ_1.Seg m)
    have hmlen : m ≤ᵉ FINSEQ_1.len G :=
      XXREAL_0.th2
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hm))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hiNat))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hlenG))
        (himeq ▸ (nat_lt_succ_self hm).1) hilen
    have hSegSub : FINSEQ_1.Seg m ⊆ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hGfin]
      exact (FINSEQ_1.th5 hm hlenG).mp hmlen
    have hG1fun : FUNCT_1.isFunction G1 := restrict_isFunction hGfin.1
    have hG1dom : RELAT_1.dom G1 = FINSEQ_1.Seg m := by
      rw [RELAT_1.th61]
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4]
      exact ⟨fun h => h.2, fun hx => ⟨hSegSub x hx, hx⟩⟩
    have hG1fin : FINSEQ_1.isFinSequence G1 := ⟨hG1fun, ⟨m, hm, hG1dom⟩⟩
    have hG1len : FINSEQ_1.len G1 = m := FINSEQ_1.len_eq_of_dom hG1fin hm hG1dom
    have hG1Of : FINSEQ_1.isFinSequenceOf V.carrier G1 :=
      ⟨hG1fin, fun y hy => hG.2 y (RELAT_1.th70 y hy)⟩
    -- G2 of length k = len G - i with G2.j = G.(i + j)
    rcases NAT_1.th10 hiNat hlenG hilen with ⟨k, hk, hlenEq⟩
    let mkG2 : TarskiSet.{u} → TarskiSet.{u} := fun j => FUNCT_1.apply G (i +ᶜ j)
    rcases FUNCT_1.sch_Lambda (FINSEQ_1.Seg k) mkG2 with ⟨G2, hG2fun, hG2dom, hG2val⟩
    have hG2fin : FINSEQ_1.isFinSequence G2 := ⟨hG2fun, ⟨k, hk, hG2dom⟩⟩
    have hG2len : FINSEQ_1.len G2 = k := FINSEQ_1.len_eq_of_dom hG2fin hk hG2dom
    have hG2domIn : ∀ j, j ∈ FINSEQ_1.Seg k → (i +ᶜ j) ∈ RELAT_1.dom G := by
      intro j hj
      have hjNat : ORDINAL1.isNatural j :=
        (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp hj).1
      have h1lej := ((FINSEQ_1.def1 _ _).mp hj).2.1
      have hjlek := ((FINSEQ_1.def1 _ _).mp hj).2.2
      rw [← FINSEQ_1.def3 hGfin]
      refine (FINSEQ_1.th1 (NAT_1.add_isNatural hiNat hjNat)).mpr ⟨?_, ?_⟩
      · exact XXREAL_0.th2 (XREAL_0.real_isExtReal one_isReal)
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hjNat))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hiNat hjNat)))
          h1lej (by rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hiNat))
            (real_isComplex (XREAL_0.natural_isReal hjNat))]; exact NAT_1.th11 hjNat hiNat)
      · rw [hlenEq]
        exact XREAL_1.th7 (XREAL_0.natural_isReal hiNat) (XREAL_0.natural_isReal hiNat)
          (XREAL_0.natural_isReal hjNat) (XREAL_0.natural_isReal hk)
          (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hiNat))) hjlek
    have hG2Of : FINSEQ_1.isFinSequenceOf V.carrier G2 := by
      refine ⟨hG2fin, fun y hy => ?_⟩
      rcases (FUNCT_1.def3 hG2fun.2).mp hy with ⟨j, hjdom, rfl⟩
      rw [hG2dom] at hjdom
      rw [hG2val j hjdom]
      exact apply_mem_carrier hG (hG2domIn j hjdom)
    refine ⟨G1, G2, hG1Of, hG2Of, ?_⟩
    let RHS := (G1 ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply G i)) ^ᶠ G2
    have hRHSfin : FINSEQ_1.isFinSequence RHS :=
      FINSEQ_1.concat_isFinSequence
        (FINSEQ_1.concat_isFinSequence hG1fin (FINSEQ_1.singletonSeq_isFinSequence _)) hG2fin
    have hRHSlen : FINSEQ_1.len RHS = FINSEQ_1.len G := by
      dsimp only [RHS]
      rw [FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence hG1fin (FINSEQ_1.singletonSeq_isFinSequence _)) hG2fin,
          FINSEQ_1.th22 hG1fin (FINSEQ_1.singletonSeq_isFinSequence _),
          hG1len, FINSEQ_1.len_singletonSeq, hG2len, ← himeq, hlenEq]
    apply FUNCT_1.th2 hGfin.1 hRHSfin.1
    · rw [← FINSEQ_1.def3 hGfin, ← FINSEQ_1.def3 hRHSfin, hRHSlen]
    · intro x hx
      have hxSeg : x ∈ FINSEQ_1.Seg (FINSEQ_1.len G) := FINSEQ_1.def3 hGfin ▸ hx
      have hxNat : ORDINAL1.isNatural x :=
        (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp hxSeg).1
      have h1lex := ((FINSEQ_1.def1 _ _).mp hxSeg).2.1
      have hxlen := ((FINSEQ_1.def1 _ _).mp hxSeg).2.2
      have hLlen : FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply G i)) = i := by
        rw [FINSEQ_1.th22 hG1fin (FINSEQ_1.singletonSeq_isFinSequence _),
            hG1len, FINSEQ_1.len_singletonSeq, ← himeq]
      have hLfin := FINSEQ_1.concat_isFinSequence hG1fin (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply G i))
      by_cases hxi : x ≤ᵉ i
      · have hxdomL : x ∈ RELAT_1.dom (G1 ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply G i)) := by
          rw [← FINSEQ_1.def3 hLfin, hLlen]
          exact (FINSEQ_1.th1 hxNat).mpr ⟨h1lex, hxi⟩
        dsimp only [RHS]
        rw [(FINSEQ_1.def7 hLfin hG2fin).2.1 x hxdomL]
        by_cases hxeq : x = i
        · rw [hxeq]
          have hlast := FINSEQ_1.th42 hG1fin (FUNCT_1.apply G i)
          rw [hG1len, ← himeq] at hlast
          exact hlast.symm
        · have hxlt : x <ᵉ i := ⟨hxi, hxeq⟩
          have hxlem : x ≤ᵉ m := nat_le_of_lt_succ hxNat hm (himeq ▸ hxlt)
          have hxdom1 : x ∈ RELAT_1.dom G1 := by
            rw [hG1dom]; exact (FINSEQ_1.th1 hxNat).mpr ⟨h1lex, hxlem⟩
          rw [(FINSEQ_1.def7 hG1fin (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 x hxdom1]
          dsimp only [G1]
          exact (FUNCT_1.th49 hGfin.1.2 (hG1dom ▸ hxdom1)).symm
      · have hilt : i <ᵉ x :=
          lt_of_not_le_e (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hxNat))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hiNat)) hxi
        have hi1lex : (i +ᶜ FUNCT_3.one) ≤ᵉ x := nat_succ_le_of_lt hiNat hxNat hilt
        have hxleik : x ≤ᵉ (i +ᶜ k) := hlenEq.symm ▸ hxlen
        dsimp only [RHS]
        rw [FINSEQ_1.th23 hLfin hG2fin hxNat (hLlen.symm ▸ hi1lex) (by rw [hLlen, hG2len]; exact hxleik),
            hLlen]
        rcases NAT_1.th10 hiNat hxNat hilt.1 with ⟨j, hj, hjEq⟩
        have hsub : x -ᶜ i = j := by
          rw [hjEq, XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hiNat))
            (real_isComplex (XREAL_0.natural_isReal hj))]
          exact (XCMPLX_1.th26 (real_isComplex (XREAL_0.natural_isReal hj))
            (real_isComplex (XREAL_0.natural_isReal hiNat))).symm
        have hjne0 : j ≠ (∅ : TarskiSet.{u}) := by
          intro h0; rw [h0, add_zero_c (real_isComplex (XREAL_0.natural_isReal hiNat))] at hjEq
          exact hilt.2 hjEq.symm
        have h1lej : FUNCT_3.one ≤ᵉ j := by
          rcases NAT_1.th6 hj with h0 | ⟨j0, hj0, rfl⟩
          · exact False.elim (hjne0 h0)
          · rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hj0)) (real_isComplex one_isReal)]
            exact NAT_1.th11 nat_one hj0
        have hjlek : j ≤ᵉ k := by
          have hle2 : (i +ᶜ j) ≤ᵉ (i +ᶜ k) := hjEq.symm ▸ hxleik
          rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hiNat)) (real_isComplex (XREAL_0.natural_isReal hj)),
              XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hiNat)) (real_isComplex (XREAL_0.natural_isReal hk))] at hle2
          exact (XREAL_1.th6 (XREAL_0.natural_isReal hj) (XREAL_0.natural_isReal hk)
            (XREAL_0.natural_isReal hiNat)).mpr hle2
        have hjSeg : j ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hj).mpr ⟨h1lej, hjlek⟩
        rw [hsub, hG2val j hjSeg, hjEq]

/-- Mizar `RLVECT_1:42`: permutation invariance of `Sum` for injective sequences with equal range. -/
theorem th42 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    {F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hrng : RELAT_1.rng F = RELAT_1.rng G)
    (hFinj : FUNCT_1.isOneToOne F)
    (hGinj : FUNCT_1.isOneToOne G) :
    Sum V F = Sum V G := by
  have hInd := NAT_1.sch_Ind
    (fun n => ∀ F G : TarskiSet.{u},
      FINSEQ_1.isFinSequenceOf V.carrier F →
      FINSEQ_1.isFinSequenceOf V.carrier G →
      FINSEQ_1.len F = n →
      RELAT_1.rng F = RELAT_1.rng G →
      FUNCT_1.isOneToOne F →
      FUNCT_1.isOneToOne G →
      Sum V F = Sum V G)
    (fun F G hF hG hlen0 hrng _ _ => by
      have hF0 : F = (∅ : TarskiSet.{u}) := by
        apply Classical.byContradiction; intro hneF
        have h1le := (FINSEQ_1.th20 hF.1).mp hneF
        rw [hlen0] at h1le
        exact one_ne_empty
          (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
            (XREAL_0.real_isExtReal zero_isReal) h1le (NAT_1.th2 nat_one))
      have hG0 : G = (∅ : TarskiSet.{u}) := by
        apply Classical.byContradiction; intro hneG
        have h1le := (FINSEQ_1.th20 hG.1).mp hneG
        have h1d : FUNCT_3.one ∈ RELAT_1.dom G := by
          rw [← FINSEQ_1.def3 hG.1]
          exact (FINSEQ_1.th1 nat_one).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal), h1le⟩
        have hmem : FUNCT_1.apply G FUNCT_3.one ∈ RELAT_1.rng G :=
          (FUNCT_1.def3 hG.1.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩
        rw [← hrng, hF0, RELAT_1.th38.2] at hmem
        exact (XBOOLE_0.empty_iff _).mp hmem
      rw [hF0, hG0])
    (fun n hn ih F G hF hG hlenn1 hrng hFinj hGinj => by
      have hFne : F ≠ (∅ : TarskiSet.{u}) := by
        intro h0F; rw [h0F, FINSEQ_1.len_empty] at hlenn1
        have hle := NAT_1.th11 nat_one hn
        rw [XCMPLX_0.add_comm (real_isComplex one_isReal) (real_isComplex (XREAL_0.natural_isReal hn)),
            ← hlenn1] at hle
        exact one_ne_empty
          (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
            (XREAL_0.real_isExtReal zero_isReal) hle (NAT_1.th2 nat_one))
      rcases FINSEQ_1.th46 hF.1 hFne with ⟨F', x, hF'fin, hFeq⟩
      have hF'Of : FINSEQ_1.isFinSequenceOf V.carrier F' :=
        ⟨hF'fin, fun y hy => hF.2 y (hFeq ▸ (FINSEQ_1.th31 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x) ▸
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)))⟩
      have hxRngF : x ∈ RELAT_1.rng F := by
        rw [hFeq, FINSEQ_1.th31 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x),
            singletonSeq_rng x, XBOOLE_0.def3]
        exact Or.inr ((TARSKI.def1 _ _).mpr rfl)
      have hxMem : x ∈ V.carrier := hF.2 x hxRngF
      have hF'len : FINSEQ_1.len F' = n := by
        have h1 : FINSEQ_1.len F' +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := by
          rw [← hlenn1, hFeq, FINSEQ_1.th22 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x),
              FINSEQ_1.len_singletonSeq]
        exact XCMPLX_1.th2 (real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF'fin)))
          (real_isComplex (XREAL_0.natural_isReal hn)) (real_isComplex one_isReal) h1
      have hF'inj : FUNCT_1.isOneToOne F' := by
        intro a b ha hb heq
        have haF : a ∈ RELAT_1.dom F := hFeq ▸ FINSEQ_1.th26 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x) a ha
        have hbF : b ∈ RELAT_1.dom F := hFeq ▸ FINSEQ_1.th26 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x) b hb
        apply hFinj a b haF hbF
        rw [hFeq, (FINSEQ_1.def7 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 a ha,
            (FINSEQ_1.def7 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 b hb]
        exact heq
      have hxNotF' : x ∉ RELAT_1.rng F' := by
        intro hx'
        rcases (FUNCT_1.def3 hF'fin.1.2).mp hx' with ⟨a, ha, hax⟩
        have haF : a ∈ RELAT_1.dom F := hFeq ▸ FINSEQ_1.th26 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x) a ha
        have hlastD : (FINSEQ_1.len F' +ᶜ FUNCT_3.one) ∈ RELAT_1.dom F := by
          rw [hFeq, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hF'fin (FINSEQ_1.singletonSeq_isFinSequence x)),
              FINSEQ_1.th22 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq]
          exact FINSEQ_1.th4 (FINSEQ_1.len_isNatural hF'fin)
        have heqA : a = FINSEQ_1.len F' +ᶜ FUNCT_3.one := by
          apply hFinj a (FINSEQ_1.len F' +ᶜ FUNCT_3.one) haF hlastD
          rw [hFeq, (FINSEQ_1.def7 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 a ha,
              FINSEQ_1.th42 hF'fin x, hax]
        have haSeg : a ∈ FINSEQ_1.Seg (FINSEQ_1.len F') := FINSEQ_1.def3 hF'fin ▸ ha
        have haLe := ((FINSEQ_1.def1 _ _).mp haSeg).2.2
        rw [heqA] at haLe
        have hlt := nat_lt_succ_self (FINSEQ_1.len_isNatural hF'fin)
        exact hlt.2 (XXREAL_0.th1
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hF'fin)))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hF'fin) nat_one)))
          hlt.1 haLe)
      have hxRngG : x ∈ RELAT_1.rng G := hrng ▸ hxRngF
      rcases (FUNCT_1.def3 hG.1.1.2).mp hxRngG with ⟨i, hi, hix⟩
      rcases finseq_split_at hG hi with ⟨G1, G2, hG1, hG2, hGeq⟩
      rw [← hix] at hGeq
      let G' := G1 ^ᶠ G2
      have hG'Of : FINSEQ_1.isFinSequenceOf V.carrier G' := FINSEQ_1.th75 hG1 hG2
      have hG'inj : FUNCT_1.isOneToOne G' := by
        intro a b ha hb heq
        have hLfin := FINSEQ_1.concat_isFinSequence hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)
        have hLlen : FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) = FINSEQ_1.len G1 +ᶜ FUNCT_3.one := by
          rw [FINSEQ_1.th22 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq]
        have haNat : ORDINAL1.isNatural a :=
          (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG'Of.1 ▸ ha)).1
        have hbNat : ORDINAL1.isNatural b :=
          (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG'Of.1 ▸ hb)).1
        rcases FINSEQ_1.th25 hG1.1 hG2.1 haNat ha with ha1 | ⟨na, hna, hnad, rfl⟩
        · rcases FINSEQ_1.th25 hG1.1 hG2.1 hbNat hb with hb1 | ⟨nb, hnb, hnbd, rfl⟩
          · have haG : a ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th26 hLfin hG2.1 a (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) a ha1)
            have hbG : b ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th26 hLfin hG2.1 b (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) b hb1)
            apply hGinj a b haG hbG
            rw [hGeq,
                (FINSEQ_1.def7 hLfin hG2.1).2.1 a (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) a ha1),
                (FINSEQ_1.def7 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 a ha1,
                (FINSEQ_1.def7 hLfin hG2.1).2.1 b (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) b hb1),
                (FINSEQ_1.def7 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 b hb1]
            rw [(FINSEQ_1.def7 hG1.1 hG2.1).2.1 a ha1, (FINSEQ_1.def7 hG1.1 hG2.1).2.1 b hb1] at heq
            exact heq
          · exfalso
            have haG : a ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th26 hLfin hG2.1 a (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) a ha1)
            have hbG : (FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ nb) ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th28 hLfin hG2.1 hnbd
            have haEq : a = FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ nb := by
              apply hGinj _ _ haG hbG
              rw [hGeq,
                  (FINSEQ_1.def7 hLfin hG2.1).2.1 a (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) a ha1),
                  (FINSEQ_1.def7 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 a ha1,
                  (FINSEQ_1.def7 hLfin hG2.1).2.2 nb hnbd]
              rw [(FINSEQ_1.def7 hG1.1 hG2.1).2.1 a ha1, (FINSEQ_1.def7 hG1.1 hG2.1).2.2 nb hnbd] at heq
              exact heq
            have haLe := ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG1.1 ▸ ha1)).2.2
            rw [haEq, hLlen] at haLe
            have hlt1 := nat_lt_succ_self (FINSEQ_1.len_isNatural hG1.1)
            have hle2 := NAT_1.th11 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one) hnb
            have hlt3 := lt_of_lt_of_le_e
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG1.1)))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one)))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one) hnb)))
              hlt1 hle2
            exact hlt3.2 (XXREAL_0.th1
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG1.1)))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one) hnb)))
              hlt3.1 haLe)
        · rcases FINSEQ_1.th25 hG1.1 hG2.1 hbNat hb with hb1 | ⟨nb, hnb, hnbd, rfl⟩
          · exfalso
            have hbG : b ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th26 hLfin hG2.1 b (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) b hb1)
            have haG : (FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ na) ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th28 hLfin hG2.1 hnad
            have hbEq : b = FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ na := by
              apply hGinj _ _ hbG haG
              rw [hGeq,
                  (FINSEQ_1.def7 hLfin hG2.1).2.1 b (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) b hb1),
                  (FINSEQ_1.def7 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 b hb1,
                  (FINSEQ_1.def7 hLfin hG2.1).2.2 na hnad]
              rw [(FINSEQ_1.def7 hG1.1 hG2.1).2.2 na hnad, (FINSEQ_1.def7 hG1.1 hG2.1).2.1 b hb1] at heq
              exact heq.symm
            have hbLe := ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG1.1 ▸ hb1)).2.2
            rw [hbEq, hLlen] at hbLe
            have hlt1 := nat_lt_succ_self (FINSEQ_1.len_isNatural hG1.1)
            have hle2 := NAT_1.th11 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one) hna
            have hlt3 := lt_of_lt_of_le_e
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG1.1)))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one)))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one) hna)))
              hlt1 hle2
            exact hlt3.2 (XXREAL_0.th1
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG1.1)))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one) hna)))
              hlt3.1 hbLe)
          · have haG : (FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ na) ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th28 hLfin hG2.1 hnad
            have hbG : (FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ nb) ∈ RELAT_1.dom G :=
              hGeq ▸ FINSEQ_1.th28 hLfin hG2.1 hnbd
            have hEq : FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ na =
                FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ nb := by
              apply hGinj _ _ haG hbG
              rw [hGeq, (FINSEQ_1.def7 hLfin hG2.1).2.2 na hnad, (FINSEQ_1.def7 hLfin hG2.1).2.2 nb hnbd]
              rw [(FINSEQ_1.def7 hG1.1 hG2.1).2.2 na hnad, (FINSEQ_1.def7 hG1.1 hG2.1).2.2 nb hnbd] at heq
              exact heq
            have hnab : na = nb := by
              rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLfin)))
                    (real_isComplex (XREAL_0.natural_isReal hna)),
                  XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLfin)))
                    (real_isComplex (XREAL_0.natural_isReal hnb))] at hEq
              exact XCMPLX_1.th2 (real_isComplex (XREAL_0.natural_isReal hna))
                (real_isComplex (XREAL_0.natural_isReal hnb))
                (real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLfin))) hEq
            rw [hnab]
      have hxNotG' : x ∉ RELAT_1.rng G' := by
        intro hx'
        have hLfin := FINSEQ_1.concat_isFinSequence hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)
        have hLlen : FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) = FINSEQ_1.len G1 +ᶜ FUNCT_3.one := by
          rw [FINSEQ_1.th22 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq]
        have hmidD : (FINSEQ_1.len G1 +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := by
          rw [hGeq]
          apply FINSEQ_1.th26 hLfin hG2.1
          rw [← FINSEQ_1.def3 hLfin, hLlen]
          exact FINSEQ_1.th4 (FINSEQ_1.len_isNatural hG1.1)
        have hmidVal : FUNCT_1.apply G (FINSEQ_1.len G1 +ᶜ FUNCT_3.one) = x := by
          rw [hGeq, (FINSEQ_1.def7 hLfin hG2.1).2.1 _ (by rw [← FINSEQ_1.def3 hLfin, hLlen]; exact FINSEQ_1.th4 (FINSEQ_1.len_isNatural hG1.1)),
              FINSEQ_1.th42 hG1.1 x]
        rcases (XBOOLE_0.def3 _ _ _).mp (FINSEQ_1.th31 hG1.1 hG2.1 ▸ hx') with hx1 | hx2
        · rcases (FUNCT_1.def3 hG1.1.1.2).mp hx1 with ⟨a, ha1, hax⟩
          have haG : a ∈ RELAT_1.dom G :=
            hGeq ▸ FINSEQ_1.th26 hLfin hG2.1 a (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) a ha1)
          have hEq : a = FINSEQ_1.len G1 +ᶜ FUNCT_3.one := by
            apply hGinj _ _ haG hmidD
            rw [hmidVal, hGeq,
                (FINSEQ_1.def7 hLfin hG2.1).2.1 a (FINSEQ_1.th26 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x) a ha1),
                (FINSEQ_1.def7 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 a ha1, hax]
          have haLe := ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG1.1 ▸ ha1)).2.2
          rw [hEq] at haLe
          have hlt := nat_lt_succ_self (FINSEQ_1.len_isNatural hG1.1)
          exact hlt.2 (XXREAL_0.th1
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG1.1)))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one)))
            hlt.1 haLe)
        · rcases (FUNCT_1.def3 hG2.1.1.2).mp hx2 with ⟨b, hb2, hbx⟩
          have hbNat : ORDINAL1.isNatural b :=
            (ORDINAL1.def12 _).mpr ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG2.1 ▸ hb2)).1
          have h1leb := ((FINSEQ_1.def1 _ _).mp (FINSEQ_1.def3 hG2.1 ▸ hb2)).2.1
          have hbG : (FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ b) ∈ RELAT_1.dom G :=
            hGeq ▸ FINSEQ_1.th28 hLfin hG2.1 hb2
          have hEq : FINSEQ_1.len (G1 ^ᶠ FINSEQ_1.singletonSeq x) +ᶜ b = FINSEQ_1.len G1 +ᶜ FUNCT_3.one := by
            apply hGinj _ _ hbG hmidD
            rw [hmidVal, hGeq, (FINSEQ_1.def7 hLfin hG2.1).2.2 b hb2, hbx]
          rw [hLlen] at hEq
          have hb0 : b = (∅ : TarskiSet.{u}) := by
            have hL1c := real_isComplex (XREAL_0.natural_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG1.1) nat_one))
            have hEq2 := hEq.trans (add_zero_c hL1c).symm
            rw [XCMPLX_0.add_comm hL1c (real_isComplex (XREAL_0.natural_isReal hbNat)),
                XCMPLX_0.add_comm hL1c (real_isComplex zero_isReal)] at hEq2
            exact XCMPLX_1.th2 (real_isComplex (XREAL_0.natural_isReal hbNat))
              (real_isComplex zero_isReal) hL1c hEq2
          rw [hb0] at h1leb
          exact one_ne_empty
            (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
              (XREAL_0.real_isExtReal zero_isReal) h1leb (NAT_1.th2 nat_one))
      have hrngEq : RELAT_1.rng F' = RELAT_1.rng G' := by
        apply TARSKI.extensionality; intro y
        have hRF : RELAT_1.rng F = RELAT_1.rng F' ∪ TARSKI.singleton x := by
          rw [hFeq, FINSEQ_1.th31 hF'fin (FINSEQ_1.singletonSeq_isFinSequence x), singletonSeq_rng x]
        have hRG : RELAT_1.rng G = RELAT_1.rng G' ∪ TARSKI.singleton x := by
          rw [hGeq, FINSEQ_1.th31 (FINSEQ_1.concat_isFinSequence hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x)) hG2.1,
              FINSEQ_1.th31 hG1.1 (FINSEQ_1.singletonSeq_isFinSequence x), singletonSeq_rng x,
              FINSEQ_1.th31 hG1.1 hG2.1]
          apply TARSKI.extensionality; intro z
          rw [XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3]
          exact ⟨fun h => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl a)) Or.inr) (fun b => Or.inl (Or.inr b)),
                 fun h => h.elim (fun h1 => h1.elim (fun a => Or.inl (Or.inl a)) Or.inr) (fun c => Or.inl (Or.inr c))⟩
        constructor
        · intro hy
          have hneX : y ≠ x := fun h => hxNotF' (h ▸ hy)
          have hyG : y ∈ RELAT_1.rng G' ∪ TARSKI.singleton x :=
            hRG ▸ hrng ▸ hRF ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)
          rcases (XBOOLE_0.def3 _ _ _).mp hyG with h1 | h2
          · exact h1
          · exact False.elim (hneX ((TARSKI.def1 _ _).mp h2))
        · intro hy
          have hneX : y ≠ x := fun h => hxNotG' (h ▸ hy)
          have hyF : y ∈ RELAT_1.rng F' ∪ TARSKI.singleton x :=
            hRF ▸ hrng.symm ▸ hRG ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)
          rcases (XBOOLE_0.def3 _ _ _).mp hyF with h1 | h2
          · exact h1
          · exact False.elim (hneX ((TARSKI.def1 _ _).mp h2))
      have hIH := ih F' G' hF'Of hG'Of hF'len hrngEq hF'inj hG'inj
      have hSumF : Sum V F = ALGSTR_0.add V.toAddMagma (Sum V F') x :=
        hFeq ▸ sum_concat_singleton hne hF'Of (mem_elem hxMem)
      have hSumG : Sum V G = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (Sum V G1) x) (Sum V G2) := by
        rw [hGeq, th41 hne hass h0 (FINSEQ_1.th75 hG1 (FINSEQ_1.th74 hxMem)) hG2,
            sum_concat_singleton hne hG1 (mem_elem hxMem)]
      have hSumG' : Sum V G' = ALGSTR_0.add V.toAddMagma (Sum V G1) (Sum V G2) :=
        th41 hne hass h0 hG1 hG2
      rw [hSumF, hSumG, hIH, hSumG',
          hass _ _ _ (Sum_isElement V G1) (Sum_isElement V G2) (mem_elem hxMem),
          hab _ _ (Sum_isElement V G2) (mem_elem hxMem),
          ← hass _ _ _ (Sum_isElement V G1) (mem_elem hxMem) (Sum_isElement V G2)])
  exact hInd (FINSEQ_1.len F) ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hF.1)) F G hF hG rfl hrng hFinj hGinj

/-- Mizar `RLVECT_1:44`: `Sum<* v *> = v`. -/
theorem th44 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (FINSEQ_1.singletonSeq v) = v := by
  have h1 : FINSEQ_1.singletonSeq v = (FINSEQ_1.emptySeq V.carrier) ^ᶠ FINSEQ_1.singletonSeq v :=
    ((FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence v)).2).symm
  rw [h1, sum_concat_singleton hne (FINSEQ_1.emptySeq_isFinSequenceOf V.carrier) hv,
      th43 hne, (th4 hass h0 hrc hv).2]

/-- Mizar `RLVECT_1:45`: `Sum<* v, u *> = v + u`. -/
theorem th45 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v u) = ALGSTR_0.add V.toAddMagma v u := by
  unfold FINSEQ_1.pairSeq
  rw [sum_concat_singleton hne (FINSEQ_1.th74 (elem_mem hne hv)) hu, th44 hne hass h0 hrc hv]

/-- Mizar `RLVECT_1:46`: `Sum<* v, u, w *> = v + u + w`. -/
theorem th46 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq v u w) =
      ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v u) w := by
  have hp : FINSEQ_1.isFinSequenceOf V.carrier (FINSEQ_1.pairSeq v u) :=
    FINSEQ_1.th75 (FINSEQ_1.th74 (elem_mem hne hv)) (FINSEQ_1.th74 (elem_mem hne hu))
  rw [(FINSEQ_1.th43 v u w).2, sum_concat_singleton hne hp hw, th45 hne hass h0 hrc hv hu]

/-- Mizar `RLVECT_1:47`: `a * Sum(<*>(the carrier of V)) = 0.V`. -/
theorem th47 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    smul V a (Sum V.toAddLoopStr (FINSEQ_1.emptySeq V.carrier)) = STRUCT_0.zero V.toZeroStr := by
  rw [th43 hV.1]
  exact th10 hV ha (zero_isElem V.toAddLoopStr) (Or.inr rfl)

/-- Mizar `RLVECT_1:48`: `a * Sum<* v, u *> = a * v + a * u`. -/
theorem th48 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v u : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) (hu : VECTOR V u) :
    smul V a (Sum V.toAddLoopStr (FINSEQ_1.pairSeq v u)) =
      ALGSTR_0.add V.toAddMagma (smul V a v) (smul V a u) := by
  rw [th45 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hu]
  exact hV.2.2.2.2.2.1 a v u ha hv hu

/-- Mizar `RLVECT_1:49`: `a * Sum<* v, u, w *> = a * v + a * u + a * w`. -/
theorem th49 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v u w : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hv : VECTOR V v) (hu : VECTOR V u) (hw : VECTOR V w) :
    smul V a (Sum V.toAddLoopStr (FINSEQ_1.tripleSeq v u w)) =
      ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (smul V a v) (smul V a u)) (smul V a w) := by
  rw [th46 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hu hw,
      hV.2.2.2.2.2.1 a _ w ha (add_isElem (M := V.toAddMagma) hv hu) hw,
      hV.2.2.2.2.2.1 a v u ha hv hu]

/-- Mizar `RLVECT_1:50`: `- Sum(<*>(the carrier of V)) = 0.V`. -/
theorem th50 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.emptySeq V.carrier)) = STRUCT_0.zero V.toZeroStr := by
  rw [th43 hne, th12 hass h0 hrc]

/-- Mizar `RLVECT_1:51`: `- Sum<* v *> = -v`. -/
theorem th51 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.singletonSeq v)) = ALGSTR_0.neg V v := by
  rw [th44 hne hass h0 hrc hv]

/-- Mizar `RLVECT_1:52`: `- Sum<* v, u *> = (-v) - u`. -/
theorem th52 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.pairSeq v u)) = ALGSTR_0.sub V (ALGSTR_0.neg V v) u := by
  rw [th45 hne hass h0 hrc hv hu, th31 hab hass h0 hrc hv hu]

/-- Mizar `RLVECT_1:53`: `- Sum<* v, u, w *> = ((-v) - u) - w`. -/
theorem th53 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.tripleSeq v u w)) =
      ALGSTR_0.sub V (ALGSTR_0.sub V (ALGSTR_0.neg V v) u) w := by
  rw [th46 hne hass h0 hrc hv hu hw,
      th31 hab hass h0 hrc (add_isElem hv hu) hw,
      th31 hab hass h0 hrc hv hu]

/-- Mizar `RLVECT_1:54`: `Sum<* v, w *> = Sum<* w, v *>`. -/
theorem th54 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v w) = Sum V (FINSEQ_1.pairSeq w v) := by
  rw [th45 hne hass h0 hrc hv hw, th45 hne hass h0 hrc hw hv, hab v w hv hw]

/-- Mizar `RLVECT_1:55`: `Sum<* v, w *> = Sum<* v *> + Sum<* w *>`. -/
theorem th55 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v w) =
      ALGSTR_0.add V.toAddMagma (Sum V (FINSEQ_1.singletonSeq v)) (Sum V (FINSEQ_1.singletonSeq w)) := by
  rw [th45 hne hass h0 hrc hv hw, th44 hne hass h0 hrc hv, th44 hne hass h0 hrc hw]

/-- Mizar `RLVECT_1:56`: `Sum<* 0.V, v *> = v ∧ Sum<* v, 0.V *> = v`. -/
theorem th56 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq (STRUCT_0.zero V.toZeroStr) v) = v ∧
    Sum V (FINSEQ_1.pairSeq v (STRUCT_0.zero V.toZeroStr)) = v := by
  rw [th45 hne hass h0 hrc (zero_isElem V) hv, th45 hne hass h0 hrc hv (zero_isElem V)]
  exact ⟨(th4 hass h0 hrc hv).2, h0 v hv⟩

/-- Mizar `RLVECT_1:57`: `Sum<* v, -v *> = 0.V ∧ Sum<* -v, v *> = 0.V`. -/
theorem th57 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v (ALGSTR_0.neg V v)) = STRUCT_0.zero V.toZeroStr ∧
    Sum V (FINSEQ_1.pairSeq (ALGSTR_0.neg V v) v) = STRUCT_0.zero V.toZeroStr := by
  rw [th45 hne hass h0 hrc hv (neg_isElem V v), th45 hne hass h0 hrc (neg_isElem V v) hv]
  exact th5 hass h0 hrc hv

/-- Mizar `RLVECT_1:58`: `Sum<* v, -w *> = v - w`. -/
theorem th58 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (_hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v (ALGSTR_0.neg V w)) = ALGSTR_0.sub V v w :=
  th45 hne hass h0 hrc hv (neg_isElem V w)

/-- Mizar `RLVECT_1:59`: `Sum<* -v, -w *> = -(w + v)`. -/
theorem th59 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq (ALGSTR_0.neg V v) (ALGSTR_0.neg V w)) =
      ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma w v) := by
  rw [th45 hne hass h0 hrc (neg_isElem V v) (neg_isElem V w), th30 hass h0 hrc hw hv]
  rfl

/-- Mizar `RLVECT_1:60`: `Sum<* v, v *> = 2 * v`. -/
theorem th60 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    Sum V.toAddLoopStr (FINSEQ_1.pairSeq v v) = smul V CARD_1.num2 v := by
  rw [th45 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv, ← one_add_one,
      hV.2.2.2.2.2.2.1 _ _ v one_isReal one_isReal hv, hV.2.2.2.2.2.2.2.2 v hv]

/-- Mizar `RLVECT_1:61`: `Sum<* -v, -v *> = (-2) * v`. -/
theorem th61 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    Sum V.toAddLoopStr (FINSEQ_1.pairSeq (ALGSTR_0.neg V.toAddLoopStr v) (ALGSTR_0.neg V.toAddLoopStr v)) =
      smul V (-ᶜ CARD_1.num2) v := by
  rw [th59 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv,
      ← th45 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv,
      th60 hV hv, ← th25 hV two_isReal hv, th24 hV two_isReal hv]

/-- Mizar `RLVECT_1:62`: `Sum<* u, v, w *> = Sum<* u *> + Sum<* v *> + Sum<* w *>`. -/
theorem th62 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) =
      ALGSTR_0.add V.toAddMagma
        (ALGSTR_0.add V.toAddMagma (Sum V (FINSEQ_1.singletonSeq u)) (Sum V (FINSEQ_1.singletonSeq v)))
        (Sum V (FINSEQ_1.singletonSeq w)) := by
  rw [th46 hne hass h0 hrc hu hv hw,
      th44 hne hass h0 hrc hu, th44 hne hass h0 hrc hv, th44 hne hass h0 hrc hw]

/-- Mizar `RLVECT_1:63`: `Sum<* u, v, w *> = Sum<* u, v *> + w`. -/
theorem th63 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) =
      ALGSTR_0.add V.toAddMagma (Sum V (FINSEQ_1.pairSeq u v)) w := by
  rw [th46 hne hass h0 hrc hu hv hw, th45 hne hass h0 hrc hu hv]

/-- Mizar `RLVECT_1:64`: `Sum<* u, v, w *> = Sum<* v, w *> + u`. -/
theorem th64 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) =
      ALGSTR_0.add V.toAddMagma (Sum V (FINSEQ_1.pairSeq v w)) u := by
  rw [th46 hne hass h0 hrc hu hv hw, th45 hne hass h0 hrc hv hw,
      hass u v w hu hv hw, hab u _ hu (add_isElem hv hw)]

/-- Mizar `RLVECT_1:65`: `Sum<* u, v, w *> = Sum<* u, w *> + v`. -/
theorem th65 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) =
      ALGSTR_0.add V.toAddMagma (Sum V (FINSEQ_1.pairSeq u w)) v := by
  rw [th46 hne hass h0 hrc hu hv hw, th45 hne hass h0 hrc hu hw,
      hass u v w hu hv hw, hab v w hv hw, ← hass u w v hu hw hv]

/-- Mizar `RLVECT_1:66`: `Sum<* u, v, w *> = Sum<* u, w, v *>`. -/
theorem th66 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) = Sum V (FINSEQ_1.tripleSeq u w v) := by
  rw [th65 hne hab hass h0 hrc hu hv hw, th63 hne hass h0 hrc hu hw hv]

/-- Mizar `RLVECT_1:67`: `Sum<* u, v, w *> = Sum<* v, u, w *>`. -/
theorem th67 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) = Sum V (FINSEQ_1.tripleSeq v u w) := by
  rw [th46 hne hass h0 hrc hu hv hw, th46 hne hass h0 hrc hv hu hw, hab u v hu hv]

/-- Mizar `RLVECT_1:68`: `Sum<* u, v, w *> = Sum<* v, w, u *>`. -/
theorem th68 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) = Sum V (FINSEQ_1.tripleSeq v w u) := by
  rw [th64 hne hab hass h0 hrc hu hv hw, th63 hne hass h0 hrc hv hw hu]

/-- Mizar `RLVECT_1:69`: `Sum<* u, v, w *> = Sum<* w, v, u *>`. -/
theorem th69 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq u v w) = Sum V (FINSEQ_1.tripleSeq w v u) := by
  rw [th68 hne hab hass h0 hrc hu hv hw, th67 hne hab hass h0 hrc hv hw hu]

/-- Mizar `RLVECT_1:70`: `Sum<* 0.V, 0.V, v *> = v ∧ Sum<* 0.V, v, 0.V *> = v ∧ Sum<* v, 0.V, 0.V *> = v`. -/
theorem th70 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq (STRUCT_0.zero V.toZeroStr) (STRUCT_0.zero V.toZeroStr) v) = v ∧
    Sum V (FINSEQ_1.tripleSeq (STRUCT_0.zero V.toZeroStr) v (STRUCT_0.zero V.toZeroStr)) = v ∧
    Sum V (FINSEQ_1.tripleSeq v (STRUCT_0.zero V.toZeroStr) (STRUCT_0.zero V.toZeroStr)) = v := by
  have hz := zero_isElem V
  rw [th46 hne hass h0 hrc hz hz hv, th46 hne hass h0 hrc hz hv hz, th46 hne hass h0 hrc hv hz hz,
      h0 _ hz, (th4 hass h0 hrc hv).2, h0 v hv]
  exact ⟨rfl, rfl, h0 v hv⟩

/-- Mizar `RLVECT_1:71`: `Sum<* 0.V, u, v *> = u + v ∧ Sum<* u, v, 0.V *> = u + v ∧ Sum<* u, 0.V, v *> = u + v`. -/
theorem th71 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (FINSEQ_1.tripleSeq (STRUCT_0.zero V.toZeroStr) u v) = ALGSTR_0.add V.toAddMagma u v ∧
    Sum V (FINSEQ_1.tripleSeq u v (STRUCT_0.zero V.toZeroStr)) = ALGSTR_0.add V.toAddMagma u v ∧
    Sum V (FINSEQ_1.tripleSeq u (STRUCT_0.zero V.toZeroStr) v) = ALGSTR_0.add V.toAddMagma u v := by
  have hz := zero_isElem V
  rw [th46 hne hass h0 hrc hz hu hv, th46 hne hass h0 hrc hu hv hz, th46 hne hass h0 hrc hu hz hv,
      (th4 hass h0 hrc hu).2, h0 _ (add_isElem hu hv), h0 u hu]
  exact ⟨rfl, rfl, rfl⟩

/-- Mizar `RLVECT_1:72`: `Sum<* v, v, v *> = 3 * v`. -/
theorem th72 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    Sum V.toAddLoopStr (FINSEQ_1.tripleSeq v v v) = smul V CARD_1.num3 v := by
  rw [th46 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv hv,
      ← th45 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv, th60 hV hv,
      ← two_add_one, hV.2.2.2.2.2.2.1 _ _ v two_isReal one_isReal hv, hV.2.2.2.2.2.2.2.2 v hv]

/-- Mizar `RLVECT_1:73`: `len F = 0 → Sum(F) = 0.V`. -/
theorem th73 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (h0 : FINSEQ_1.len F = (∅ : TarskiSet.{u})) :
    Sum V F = STRUCT_0.zero V.toZeroStr := by
  rcases def12_exists hne hF with ⟨f, _, hSum, hf0, _⟩
  rw [hSum, h0, hf0]

/-- Mizar `RLVECT_1:74`: `len F = 1 → Sum(F) = F.1`. -/
theorem th74 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (h1 : FINSEQ_1.len F = FUNCT_3.one) :
    Sum V F = FUNCT_1.apply F FUNCT_3.one := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom F := by
    rw [← FINSEQ_1.def3 hF.1, h1]
    exact (FINSEQ_1.th1 nat_one).mpr
      ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal),
       XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal)⟩
  have hFeq : F = FINSEQ_1.singletonSeq (FUNCT_1.apply F FUNCT_3.one) := by
    apply FUNCT_1.th2 hF.1.1 (FINSEQ_1.singletonSeq_isFinSequence _).1
    · rw [← FINSEQ_1.def3 hF.1, h1, (FINSEQ_1.def8 _).1]
    · intro x hx
      have hx1 : x = FUNCT_3.one := by
        rw [← FINSEQ_1.def3 hF.1, h1, FINSEQ_1.th2.1] at hx
        exact (TARSKI.def1 _ _).mp hx
      rw [hx1]
      have hpair : TARSKI.pair FUNCT_3.one (FUNCT_1.apply F FUNCT_3.one) ∈
          FINSEQ_1.singletonSeq (FUNCT_1.apply F FUNCT_3.one) :=
        (TARSKI.def1 _ _).mpr rfl
      exact ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence _).1.2).mp hpair).2
  have hS := th44 hne hass h0 hrc (mem_elem (apply_mem_carrier hF h1d))
  exact (congrArg (Sum V) hFeq).trans hS

/-- Mizar `RLVECT_1:75`: `len F = 2 ∧ v1 = F.1 ∧ v2 = F.2 → Sum(F) = v1 + v2`. -/
theorem th75 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {F v1 v2 : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (h2 : FINSEQ_1.len F = CARD_1.num2)
    (hv1 : v1 = FUNCT_1.apply F FUNCT_3.one)
    (hv2 : v2 = FUNCT_1.apply F CARD_1.num2) :
    Sum V F = ALGSTR_0.add V.toAddMagma v1 v2 := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom F := by
    rw [← FINSEQ_1.def3 hF.1, h2]
    exact (FINSEQ_1.th1 nat_one).mpr
      ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal),
       by rw [← one_add_one]; exact NAT_1.th11 nat_one nat_one⟩
  have h2d : CARD_1.num2 ∈ RELAT_1.dom F := by
    rw [← FINSEQ_1.def3 hF.1, h2]
    exact (FINSEQ_1.th1 nat_two).mpr
      ⟨by rw [← one_add_one]; exact NAT_1.th11 nat_one nat_one,
       XXREAL_0.le_refl (XREAL_0.real_isExtReal two_isReal)⟩
  have hFeq : F = FINSEQ_1.pairSeq v1 v2 :=
    (FINSEQ_1.th44 hF.1).mpr ⟨h2, hv1.symm, hv2.symm⟩
  rw [hFeq]
  exact th45 hne hass h0 hrc (mem_elem (hv1 ▸ apply_mem_carrier hF h1d))
    (mem_elem (hv2 ▸ apply_mem_carrier hF h2d))

/-- Mizar `RLVECT_1:76`: `len F = 3 ∧ v1 = F.1 ∧ v2 = F.2 ∧ v3 = F.3 → Sum(F) = v1 + v2 + v3`. -/
theorem th76 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {F v1 v2 v3 : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (h3 : FINSEQ_1.len F = CARD_1.num3)
    (hv1 : v1 = FUNCT_1.apply F FUNCT_3.one)
    (hv2 : v2 = FUNCT_1.apply F CARD_1.num2)
    (hv3 : v3 = FUNCT_1.apply F CARD_1.num3) :
    Sum V F = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 v2) v3 := by
  have h1le2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
    rw [← one_add_one]; exact NAT_1.th11 nat_one nat_one
  have h2le3 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ CARD_1.num3 := by
    rw [← two_add_one]; exact NAT_1.th11 nat_two nat_one
  have h1le3 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num3 :=
    XXREAL_0.th2 (XREAL_0.real_isExtReal one_isReal) (XREAL_0.real_isExtReal two_isReal)
      (XREAL_0.real_isExtReal three_isReal) h1le2 h2le3
  have h1d : FUNCT_3.one ∈ RELAT_1.dom F := by
    rw [← FINSEQ_1.def3 hF.1, h3]
    exact (FINSEQ_1.th1 nat_one).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal), h1le3⟩
  have h2d : CARD_1.num2 ∈ RELAT_1.dom F := by
    rw [← FINSEQ_1.def3 hF.1, h3]
    exact (FINSEQ_1.th1 nat_two).mpr ⟨h1le2, h2le3⟩
  have h3d : CARD_1.num3 ∈ RELAT_1.dom F := by
    rw [← FINSEQ_1.def3 hF.1, h3]
    exact (FINSEQ_1.th1 nat_three).mpr ⟨h1le3, XXREAL_0.le_refl (XREAL_0.real_isExtReal three_isReal)⟩
  have hFeq : F = FINSEQ_1.tripleSeq v1 v2 v3 :=
    (FINSEQ_1.th45 hF.1).mpr ⟨h3, hv1.symm, hv2.symm, hv3.symm⟩
  have hS := th46 hne hass h0 hrc (mem_elem (hv1 ▸ apply_mem_carrier hF h1d))
    (mem_elem (hv2 ▸ apply_mem_carrier hF h2d)) (mem_elem (hv3 ▸ apply_mem_carrier hF h3d))
  exact (congrArg (Sum V) hFeq).trans hS

/-- Mizar `RLVECT_1:77`: `(-a) * v = -(a * v)`. -/
theorem th77 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) :
    smul V (-ᶜ a) v = ALGSTR_0.neg V.toAddLoopStr (smul V a v) := by
  rw [← th24 hV ha hv, th25 hV ha hv]

/-- Mizar `RLVECT_1:78`: `- Sum(<*>(the carrier of V)) = 0.V` (Abelian). -/
theorem th78 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (_hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.emptySeq V.carrier)) = STRUCT_0.zero V.toZeroStr :=
  th50 hne hass h0 hrc

/-- Mizar `RLVECT_1:79`: `- Sum<* v, u *> = (-v) - u`. -/
theorem th79 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.pairSeq v u)) = ALGSTR_0.sub V (ALGSTR_0.neg V v) u :=
  th52 hne hab hass h0 hrc hv hu

/-- Mizar `RLVECT_1:80`: `- Sum<* v, u, w *> = ((-v) - u) - w`. -/
theorem th80 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v u w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V (Sum V (FINSEQ_1.tripleSeq v u w)) =
      ALGSTR_0.sub V (ALGSTR_0.sub V (ALGSTR_0.neg V v) u) w :=
  th53 hne hab hass h0 hrc hv hu hw

/-- Mizar `RLVECT_1:81`: `Sum<* v, -v *> = 0.V ∧ Sum<* -v, v *> = 0.V`. -/
theorem th81 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (_hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v (ALGSTR_0.neg V v)) = STRUCT_0.zero V.toZeroStr ∧
    Sum V (FINSEQ_1.pairSeq (ALGSTR_0.neg V v) v) = STRUCT_0.zero V.toZeroStr :=
  th57 hne hass h0 hrc hv

/-- Mizar `RLVECT_1:82`: `Sum<* v, -w *> = v - w ∧ Sum<* -w, v *> = v - w`. -/
theorem th82 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq v (ALGSTR_0.neg V w)) = ALGSTR_0.sub V v w ∧
    Sum V (FINSEQ_1.pairSeq (ALGSTR_0.neg V w) v) = ALGSTR_0.sub V v w := by
  refine ⟨th58 hne hass h0 hrc hv hw, ?_⟩
  rw [th54 hne hab hass h0 hrc (neg_isElem V w) hv]
  exact th58 hne hass h0 hrc hv hw

/-- Mizar `RLVECT_1:83`: `Sum<* -v, -w *> = -(v + w) ∧ Sum<* -w, -v *> = -(v + w)`. -/
theorem th83 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : isAbelian V.toAddMagma)
    (hass : isAddAssociative V.toAddMagma)
    (h0 : isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    Sum V (FINSEQ_1.pairSeq (ALGSTR_0.neg V v) (ALGSTR_0.neg V w)) =
      ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma v w) ∧
    Sum V (FINSEQ_1.pairSeq (ALGSTR_0.neg V w) (ALGSTR_0.neg V v)) =
      ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma v w) := by
  refine ⟨?_, th59 hne hass h0 hrc hw hv⟩
  rw [th59 hne hass h0 hrc hv hw, hab w v hw hv]

end RLVECT_1
