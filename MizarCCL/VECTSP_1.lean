module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.GROUP_1

@[expose] public section

namespace VECTSP_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:50 " ≤ᵉ " => XXREAL_0.le
local infixl:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

theorem elem_mem {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  SUBSET_1.isElement_mem (fun h => hne (by
    apply TARSKI.extensionality; intro z
    exact ⟨fun hz => False.elim ((XBOOLE_0.def1 _).mp h ⟨z, hz⟩),
           fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)) hx

theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  SUBSET_1.isElement_of hx

theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅)
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNatural

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  rw [one_eq_num1]; intro h
  have hm : (∅ : TarskiSet.{u}) ∈ CARD_1.num1 := ORDINAL1.th6 ∅
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
  rw [h] at h0R
  exact (XBOOLE_0.empty_iff _).mp h0R

private theorem add_isElem {V : ALGSTR_0.AddMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x V.toOneSorted) (hy : STRUCT_0.isElement y V.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.add V x y) V.toOneSorted :=
  ALGSTR_0.add_isElement V hx hy

private theorem mul_isElem {M : ALGSTR_0.MultMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) (hy : STRUCT_0.isElement y M.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.mul M x y) M.toOneSorted :=
  ALGSTR_0.mul_isElement M hx hy

private theorem add_comm_c {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) : a +ᶜ b = b +ᶜ a :=
  XCMPLX_0.add_comm ha hb

private theorem mul_comm_c {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) : a *ᶜ b = b *ᶜ a :=
  XCMPLX_0.mul_comm ha hb

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

-- ============================================================================
-- Section 1: G_Real, AddGroup, AbGroup (Def1 & Th1)
-- ============================================================================

/-- Mizar `VECTSP_1:def 1`: `G_Real = addLoopStr (# REAL, addreal, 0 #)`. -/
noncomputable def G_Real : ALGSTR_0.AddLoopStr.{u} :=
  { carrier := NUMBERS.REAL
    ZeroF := (∅ : TarskiSet.{u})
    zeroF_elem := mem_elem zero_isReal
    addF := BINOP_2.addreal
    addF_binOp := BINOP_2.addreal_isBinOp }

theorem G_Real_nonempty : (G_Real.{u}).carrier ≠ (∅ : TarskiSet.{u}) := real_nonempty

theorem G_Real_add {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (G_Real.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (G_Real.{u}).toOneSorted) :
    ALGSTR_0.add (G_Real.{u}).toAddMagma x y = x +ᶜ y :=
  BINOP_2.def9 (elem_mem real_nonempty hx) (elem_mem real_nonempty hy)

theorem G_Real_isAbelian : RLVECT_1.isAbelian (G_Real.{u}).toAddMagma := by
  intro x y hx hy
  rw [G_Real_add hx hy, G_Real_add hy hx,
      add_comm_c (real_isComplex (elem_mem real_nonempty hx))
        (real_isComplex (elem_mem real_nonempty hy))]

theorem G_Real_isAddAssociative : RLVECT_1.isAddAssociative (G_Real.{u}).toAddMagma := by
  intro x y z hx hy hz
  have hxr := elem_mem real_nonempty hx
  have hyr := elem_mem real_nonempty hy
  have hzr := elem_mem real_nonempty hz
  rw [G_Real_add (add_isElem hx hy) hz, G_Real_add hx (add_isElem hy hz),
      G_Real_add hx hy, G_Real_add hy hz,
      XCMPLX_1.th1 (real_isComplex hxr) (real_isComplex hyr) (real_isComplex hzr)]

theorem G_Real_isRightZeroed : RLVECT_1.isRightZeroed (G_Real.{u}) := by
  intro x hx
  have hxr := elem_mem real_nonempty hx
  rw [G_Real_add hx (STRUCT_0.zero_isElement (G_Real.{u}).toZeroStr)]
  exact add_zero_r hxr

theorem G_Real_isRightComplementable : ALGSTR_0.isRightComplementable (G_Real.{u}) := by
  intro x hx
  have hxr := elem_mem real_nonempty hx
  refine ⟨-ᶜ x, mem_elem (XREAL_0.neg_isReal hxr), ?_⟩
  rw [G_Real_add hx (mem_elem (XREAL_0.neg_isReal hxr))]
  exact XCMPLX_0.def6 (real_isComplex hxr)

theorem G_Real_neg {x : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (G_Real.{u}).toOneSorted) :
    ALGSTR_0.neg (G_Real.{u}) x = -ᶜ x := by
  have hxr := elem_mem real_nonempty hx
  have hneg : STRUCT_0.isElement (-ᶜ x) (G_Real.{u}).toOneSorted := mem_elem (XREAL_0.neg_isReal hxr)
  have hsum : ALGSTR_0.add (G_Real.{u}).toAddMagma (-ᶜ x) x = STRUCT_0.zero (G_Real.{u}).toZeroStr := by
    rw [G_Real_add hneg hx, add_comm_c (real_isComplex (XREAL_0.neg_isReal hxr)) (real_isComplex hxr)]
    exact XCMPLX_0.def6 (real_isComplex hxr)
  exact (RLVECT_1.th6 G_Real_isAddAssociative G_Real_isRightZeroed G_Real_isRightComplementable
    hneg hx hsum).symm

/-- Mizar `VECTSP_1:1`: additive abelian group axioms for `G_Real`. -/
theorem th1 {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (G_Real.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (G_Real.{u}).toOneSorted)
    (hz : STRUCT_0.isElement z (G_Real.{u}).toOneSorted) :
    ALGSTR_0.add (G_Real.{u}).toAddMagma x y = ALGSTR_0.add (G_Real.{u}).toAddMagma y x ∧
    ALGSTR_0.add (G_Real.{u}).toAddMagma (ALGSTR_0.add (G_Real.{u}).toAddMagma x y) z =
      ALGSTR_0.add (G_Real.{u}).toAddMagma x (ALGSTR_0.add (G_Real.{u}).toAddMagma y z) ∧
    ALGSTR_0.add (G_Real.{u}).toAddMagma x (STRUCT_0.zero (G_Real.{u}).toZeroStr) = x ∧
    ALGSTR_0.add (G_Real.{u}).toAddMagma x (ALGSTR_0.neg (G_Real.{u}) x) =
      STRUCT_0.zero (G_Real.{u}).toZeroStr :=
  ⟨G_Real_isAbelian x y hx hy,
   G_Real_isAddAssociative x y z hx hy hz,
   G_Real_isRightZeroed x hx,
   (RLVECT_1.th5 G_Real_isAddAssociative G_Real_isRightZeroed G_Real_isRightComplementable hx).1⟩

/-- Mizar mode `AddGroup`. -/
def isAddGroup (G : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  G.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAddAssociative G.toAddMagma ∧
  RLVECT_1.isRightZeroed G ∧
  ALGSTR_0.isRightComplementable G

/-- Mizar mode `AbGroup`. -/
def isAbGroup (G : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  RLVECT_1.isAbelian G.toAddMagma ∧ isAddGroup G

-- ============================================================================
-- Section 2: Distributivity, Unitality, F_Real, Field (Def2 - Def9)
-- ============================================================================

/-- Mizar `VECTSP_1:def 2`: `IT is right-distributive`. -/
def isRightDistributive (L : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  ∀ a b c, STRUCT_0.isElement a L.toOneSorted →
    STRUCT_0.isElement b L.toOneSorted → STRUCT_0.isElement c L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma a (ALGSTR_0.add L.toAddMagma b c) =
      ALGSTR_0.add L.toAddMagma (ALGSTR_0.mul L.toMultMagma a b) (ALGSTR_0.mul L.toMultMagma a c)

/-- Mizar `VECTSP_1:def 3`: `IT is left-distributive`. -/
def isLeftDistributive (L : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  ∀ a b c, STRUCT_0.isElement a L.toOneSorted →
    STRUCT_0.isElement b L.toOneSorted → STRUCT_0.isElement c L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma (ALGSTR_0.add L.toAddMagma b c) a =
      ALGSTR_0.add L.toAddMagma (ALGSTR_0.mul L.toMultMagma b a) (ALGSTR_0.mul L.toMultMagma c a)

/-- Mizar `VECTSP_1:def 4`: `IT is right_unital`. -/
def isRightUnital (L : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma x (STRUCT_0.one L.toOneStr) = x

/-- Mizar `VECTSP_1:def 5`: `F_Real = doubleLoopStr (# REAL, addreal, multreal, 1, 0 #)`. -/
noncomputable def F_Real : ALGSTR_0.DoubleLoopStr.{u} :=
  { carrier := NUMBERS.REAL
    ZeroF := (∅ : TarskiSet.{u})
    zeroF_elem := mem_elem zero_isReal
    addF := BINOP_2.addreal
    addF_binOp := BINOP_2.addreal_isBinOp
    OneF := FUNCT_3.one
    oneF_elem := mem_elem one_isReal
    multF := BINOP_2.multreal
    multF_binOp := BINOP_2.multreal_isBinOp }

/-- Mizar `VECTSP_1:def 6`: `IT is well-unital`. -/
def isWellUnital (L : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma x (STRUCT_0.one L.toOneStr) = x ∧
    ALGSTR_0.mul L.toMultMagma (STRUCT_0.one L.toOneStr) x = x

theorem isWellUnital_isUnital {L : ALGSTR_0.MultLoopStr.{u}} (hwu : isWellUnital L) :
    GROUP_1.isUnital L.toMultMagma :=
  ⟨STRUCT_0.one L.toOneStr, STRUCT_0.one_isElement L.toOneStr, fun x hx => hwu x hx⟩

/-- Mizar `VECTSP_1:def 7`: `IT is distributive`. -/
def isDistributive (L : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  ∀ x y z, STRUCT_0.isElement x L.toOneSorted →
    STRUCT_0.isElement y L.toOneSorted → STRUCT_0.isElement z L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma x (ALGSTR_0.add L.toAddMagma y z) =
      ALGSTR_0.add L.toAddMagma (ALGSTR_0.mul L.toMultMagma x y) (ALGSTR_0.mul L.toMultMagma x z) ∧
    ALGSTR_0.mul L.toMultMagma (ALGSTR_0.add L.toAddMagma y z) x =
      ALGSTR_0.add L.toAddMagma (ALGSTR_0.mul L.toMultMagma y x) (ALGSTR_0.mul L.toMultMagma z x)

theorem isDistributive_iff {L : ALGSTR_0.DoubleLoopStr.{u}} :
    isDistributive L ↔ isRightDistributive L ∧ isLeftDistributive L :=
  ⟨fun h => ⟨fun a b c ha hb hc => (h a b c ha hb hc).1,
             fun a b c ha hb hc => (h a b c ha hb hc).2⟩,
   fun ⟨hr, hl⟩ x y z hx hy hz => ⟨hr x y z hx hy hz, hl x y z hx hy hz⟩⟩

/-- Mizar `VECTSP_1:def 8`: `IT is left_unital`. -/
def isLeftUnital (L : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma (STRUCT_0.one L.toOneStr) x = x

theorem isWellUnital_iff {L : ALGSTR_0.MultLoopStr.{u}} :
    isWellUnital L ↔ isRightUnital L ∧ isLeftUnital L :=
  ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
   fun ⟨hr, hl⟩ x hx => ⟨hr x hx, hl x hx⟩⟩

/-- Mizar `VECTSP_1:def 9` (redefinition compatibility for `almost_left_invertible`). -/
theorem def9 {L : ALGSTR_0.MultLoopStr0.{u}} :
    ALGSTR_0.isAlmostLeftInvertible L ↔
      ∀ x, STRUCT_0.isElement x L.toOneSorted →
        x ≠ STRUCT_0.zero L.toZeroStr →
        ∃ y, STRUCT_0.isElement y L.toOneSorted ∧
          ALGSTR_0.mul L.toMultMagma y x = STRUCT_0.one L.toOneStr :=
  Iff.rfl

theorem F_Real_add {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (F_Real.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (F_Real.{u}).toOneSorted) :
    ALGSTR_0.add (F_Real.{u}).toAddMagma x y = x +ᶜ y :=
  BINOP_2.def9 (elem_mem real_nonempty hx) (elem_mem real_nonempty hy)

theorem F_Real_mul {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (F_Real.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (F_Real.{u}).toOneSorted) :
    ALGSTR_0.mul (F_Real.{u}).toMultMagma x y = x *ᶜ y :=
  BINOP_2.def11 (elem_mem real_nonempty hx) (elem_mem real_nonempty hy)

/-- Mizar mode `Field`. -/
def isField (F : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  F.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAddAssociative F.toAddMagma ∧
  RLVECT_1.isRightZeroed F.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable F.toAddLoopStr ∧
  RLVECT_1.isAbelian F.toAddMagma ∧
  GROUP_1.isCommutative F.toMultMagma ∧
  GROUP_1.isAssociative F.toMultMagma ∧
  isWellUnital F.toMultLoopStr ∧
  isDistributive F ∧
  ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0 ∧
  ¬ STRUCT_0.isDegenerated F.toZeroOneStr

theorem F_Real_isField : isField (F_Real.{u}) := by
  refine ⟨real_nonempty, G_Real_isAddAssociative, G_Real_isRightZeroed,
    G_Real_isRightComplementable, G_Real_isAbelian, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [F_Real_mul hx hy, F_Real_mul hy hx,
        mul_comm_c (real_isComplex (elem_mem real_nonempty hx))
          (real_isComplex (elem_mem real_nonempty hy))]
  · intro x y z hx hy hz
    have hxr := elem_mem real_nonempty hx
    have hyr := elem_mem real_nonempty hy
    have hzr := elem_mem real_nonempty hz
    rw [F_Real_mul (mul_isElem hx hy) hz, F_Real_mul hx (mul_isElem hy hz),
        F_Real_mul hx hy, F_Real_mul hy hz,
        XCMPLX_1.th4 (real_isComplex hxr) (real_isComplex hyr) (real_isComplex hzr)]
  · intro x hx
    have hxr := elem_mem real_nonempty hx
    rw [F_Real_mul hx (STRUCT_0.one_isElement (F_Real.{u}).toOneStr),
        F_Real_mul (STRUCT_0.one_isElement (F_Real.{u}).toOneStr) hx]
    have h1 : (STRUCT_0.one (F_Real.{u}).toOneStr) = FUNCT_3.one := rfl
    rw [h1]
    exact ⟨mul_one_r hxr,
           (mul_comm_c (real_isComplex one_isReal) (real_isComplex hxr)).trans
             (mul_one_r hxr)⟩
  · intro x y z hx hy hz
    have hxr := elem_mem real_nonempty hx
    have hyr := elem_mem real_nonempty hy
    have hzr := elem_mem real_nonempty hz
    rw [F_Real_mul hx (add_isElem hy hz), F_Real_mul (add_isElem hy hz) hx,
        F_Real_add (mul_isElem (M := (F_Real.{u}).toMultMagma) hx hy)
          (mul_isElem (M := (F_Real.{u}).toMultMagma) hx hz),
        F_Real_add (mul_isElem (M := (F_Real.{u}).toMultMagma) hy hx)
          (mul_isElem (M := (F_Real.{u}).toMultMagma) hz hx),
        F_Real_add hy hz, F_Real_mul hx hy, F_Real_mul hx hz, F_Real_mul hy hx, F_Real_mul hz hx]
    have hl := XCMPLX_1.th8 (real_isComplex hxr) (real_isComplex hyr) (real_isComplex hzr)
    refine ⟨hl, ?_⟩
    rw [mul_comm_c (XCMPLX_0.add_isComplex (real_isComplex hyr) (real_isComplex hzr)) (real_isComplex hxr),
        hl, mul_comm_c (real_isComplex hxr) (real_isComplex hyr),
        mul_comm_c (real_isComplex hxr) (real_isComplex hzr)]
  · intro x hx hne
    have hxr := elem_mem real_nonempty hx
    have hinvR : XREAL_0.isReal (XCMPLX_0.inv x) := XREAL_0.inv_isReal hxr
    refine ⟨XCMPLX_0.inv x, mem_elem hinvR, ?_⟩
    rw [F_Real_mul (mem_elem hinvR) hx,
        mul_comm_c (real_isComplex hinvR) (real_isComplex hxr)]
    exact (XCMPLX_0.def7 (real_isComplex hxr)).1 hne
  · intro hdeg
    exact one_ne_zero hdeg.symm

-- ============================================================================
-- Section 3: Field theorems & division (Th2 - Th13, Def10 - Def11)
-- ============================================================================

/-- Mizar `VECTSP_1:2`: `1.F_Real = 1`. -/
theorem th2 : STRUCT_0.one (F_Real.{u}).toOneStr = FUNCT_3.one := rfl

/-- Mizar `VECTSP_1:3`: all field axioms for `F_Real`. -/
theorem th3 {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (F_Real.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (F_Real.{u}).toOneSorted)
    (hz : STRUCT_0.isElement z (F_Real.{u}).toOneSorted) :
    ALGSTR_0.add (F_Real.{u}).toAddMagma x y = ALGSTR_0.add (F_Real.{u}).toAddMagma y x ∧
    ALGSTR_0.add (F_Real.{u}).toAddMagma (ALGSTR_0.add (F_Real.{u}).toAddMagma x y) z =
      ALGSTR_0.add (F_Real.{u}).toAddMagma x (ALGSTR_0.add (F_Real.{u}).toAddMagma y z) ∧
    ALGSTR_0.add (F_Real.{u}).toAddMagma x (STRUCT_0.zero (F_Real.{u}).toZeroStr) = x ∧
    ALGSTR_0.add (F_Real.{u}).toAddMagma x (ALGSTR_0.neg (F_Real.{u}).toAddLoopStr x) =
      STRUCT_0.zero (F_Real.{u}).toZeroStr ∧
    ALGSTR_0.mul (F_Real.{u}).toMultMagma x y = ALGSTR_0.mul (F_Real.{u}).toMultMagma y x ∧
    ALGSTR_0.mul (F_Real.{u}).toMultMagma (ALGSTR_0.mul (F_Real.{u}).toMultMagma x y) z =
      ALGSTR_0.mul (F_Real.{u}).toMultMagma x (ALGSTR_0.mul (F_Real.{u}).toMultMagma y z) ∧
    ALGSTR_0.mul (F_Real.{u}).toMultMagma (STRUCT_0.one (F_Real.{u}).toOneStr) x = x ∧
    (x ≠ STRUCT_0.zero (F_Real.{u}).toZeroStr →
      ∃ u, STRUCT_0.isElement u (F_Real.{u}).toOneSorted ∧
        ALGSTR_0.mul (F_Real.{u}).toMultMagma u x = STRUCT_0.one (F_Real.{u}).toOneStr) ∧
    ALGSTR_0.mul (F_Real.{u}).toMultMagma x (ALGSTR_0.add (F_Real.{u}).toAddMagma y z) =
      ALGSTR_0.add (F_Real.{u}).toAddMagma (ALGSTR_0.mul (F_Real.{u}).toMultMagma x y)
        (ALGSTR_0.mul (F_Real.{u}).toMultMagma x z) ∧
    ALGSTR_0.mul (F_Real.{u}).toMultMagma (ALGSTR_0.add (F_Real.{u}).toAddMagma y z) x =
      ALGSTR_0.add (F_Real.{u}).toAddMagma (ALGSTR_0.mul (F_Real.{u}).toMultMagma y x)
        (ALGSTR_0.mul (F_Real.{u}).toMultMagma z x) := by
  have hF := F_Real_isField.{u}
  exact ⟨hF.2.2.2.2.1 x y hx hy,
         hF.2.1 x y z hx hy hz,
         hF.2.2.1 x hx,
         (RLVECT_1.th5 hF.2.1 hF.2.2.1 hF.2.2.2.1 hx).1,
         hF.2.2.2.2.2.1 x y hx hy,
         hF.2.2.2.2.2.2.1 x y z hx hy hz,
         (hF.2.2.2.2.2.2.2.1 x hx).2,
         hF.2.2.2.2.2.2.2.2.2.1 x hx,
         (hF.2.2.2.2.2.2.2.2.1 x y z hx hy hz).1,
         (hF.2.2.2.2.2.2.2.2.1 x y z hx hy hz).2⟩

/-- Mizar `VECTSP_1:4`: characterization of distributive almost-left-invertible doubleLoopStr. -/
theorem th4 {FS : ALGSTR_0.DoubleLoopStr.{u}} :
    (∀ x y z, STRUCT_0.isElement x FS.toOneSorted →
      STRUCT_0.isElement y FS.toOneSorted → STRUCT_0.isElement z FS.toOneSorted →
      (x ≠ STRUCT_0.zero FS.toZeroStr →
        ∃ u, STRUCT_0.isElement u FS.toOneSorted ∧
          ALGSTR_0.mul FS.toMultMagma u x = STRUCT_0.one FS.toOneStr) ∧
      ALGSTR_0.mul FS.toMultMagma x (ALGSTR_0.add FS.toAddMagma y z) =
        ALGSTR_0.add FS.toAddMagma (ALGSTR_0.mul FS.toMultMagma x y)
          (ALGSTR_0.mul FS.toMultMagma x z) ∧
      ALGSTR_0.mul FS.toMultMagma (ALGSTR_0.add FS.toAddMagma y z) x =
        ALGSTR_0.add FS.toAddMagma (ALGSTR_0.mul FS.toMultMagma y x)
          (ALGSTR_0.mul FS.toMultMagma z x)) ↔
    isDistributive FS ∧ ALGSTR_0.isAlmostLeftInvertible FS.toMultLoopStr0 := by
  constructor
  · intro h
    exact ⟨fun x y z hx hy hz => ⟨(h x y z hx hy hz).2.1, (h x y z hx hy hz).2.2⟩,
           fun x hx hne => (h x x x hx hx hx).1 hne⟩
  · rintro ⟨hd, hi⟩ x y z hx hy hz
    exact ⟨hi x hx, (hd x y z hx hy hz).1, (hd x y z hx hy hz).2⟩

/-- Mizar `VECTSP_1:5`: left cancellation of multiplication by a nonzero element. -/
theorem th5 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hass : GROUP_1.isAssociative F.toMultMagma)
    (hwu : isWellUnital F.toMultLoopStr)
    (hinv : ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted)
    (hz : STRUCT_0.isElement z F.toOneSorted)
    (hne : x ≠ STRUCT_0.zero F.toZeroStr)
    (heq : ALGSTR_0.mul F.toMultMagma x y = ALGSTR_0.mul F.toMultMagma x z) :
    y = z := by
  rcases hinv x hx hne with ⟨u, hu, hux⟩
  calc y = ALGSTR_0.mul F.toMultMagma (STRUCT_0.one F.toOneStr) y := (hwu y hy).2.symm
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma u x) y := by rw [hux]
    _ = ALGSTR_0.mul F.toMultMagma u (ALGSTR_0.mul F.toMultMagma x y) := hass u x y hu hx hy
    _ = ALGSTR_0.mul F.toMultMagma u (ALGSTR_0.mul F.toMultMagma x z) := by rw [heq]
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma u x) z := (hass u x z hu hx hz).symm
    _ = ALGSTR_0.mul F.toMultMagma (STRUCT_0.one F.toOneStr) z := by rw [hux]
    _ = z := (hwu z hz).2

private theorem right_cancel_nonzero {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hass : GROUP_1.isAssociative F.toMultMagma)
    (hcomm : GROUP_1.isCommutative F.toMultMagma)
    (hwu : isWellUnital F.toMultLoopStr)
    (hinv : ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted)
    (hne : x ≠ STRUCT_0.zero F.toZeroStr) :
    ALGSTR_0.isRightMultCancelableElem F.toMultMagma x := by
  intro y z hy hz heq
  rw [hcomm y x hy hx, hcomm z x hz hx] at heq
  exact th5 hass hwu hinv hx hy hz hne heq

/-- Mizar `VECTSP_1:def 10` (redefinition compatibility for `x"`). -/
theorem def10 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hass : GROUP_1.isAssociative F.toMultMagma)
    (hcomm : GROUP_1.isCommutative F.toMultMagma)
    (hwu : isWellUnital F.toMultLoopStr)
    (hinv : ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted)
    (hne : x ≠ STRUCT_0.zero F.toZeroStr) :
    y = ALGSTR_0.inv0 F.toMultLoopStr0 x ↔
      ALGSTR_0.mul F.toMultMagma y x = STRUCT_0.one F.toOneStr := by
  have hli : ALGSTR_0.isLeftInvertibleElem F.toMultLoopStr x := hinv x hx hne
  have hrc : ALGSTR_0.isRightMultCancelableElem F.toMultMagma x :=
    right_cancel_nonzero hass hcomm hwu hinv hx hne
  constructor
  · intro heq; rw [heq]; exact ALGSTR_0.inv0_spec_of_inv hli hrc
  · intro heq; exact ALGSTR_0.inv0_unique hli hrc hy heq

/-- Mizar `VECTSP_1:def 11`: `x / y = x * y"`. -/
noncomputable def divF (F : ALGSTR_0.DoubleLoopStr.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.inv0 F.toMultLoopStr0 y)

theorem divF_isElement (F : ALGSTR_0.DoubleLoopStr.{u}) {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted) :
    STRUCT_0.isElement (divF F x y) F.toOneSorted :=
  mul_isElem hx (ALGSTR_0.inv0_isElement F.toMultLoopStr0 y)

/-- Mizar `VECTSP_1:6`: `x * 0.F = 0.F`. -/
theorem th6 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hrd : isRightDistributive F)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma x (STRUCT_0.zero F.toZeroStr) = STRUCT_0.zero F.toZeroStr := by
  have h0 := STRUCT_0.zero_isElement F.toZeroStr
  have hx0 := mul_isElem (M := F.toMultMagma) hx h0
  have h1 : ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma x (STRUCT_0.zero F.toZeroStr))
      (ALGSTR_0.mul F.toMultMagma x (STRUCT_0.zero F.toZeroStr)) =
      ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma x (STRUCT_0.zero F.toZeroStr))
        (STRUCT_0.zero F.toZeroStr) := by
    rw [← hrd x _ _ hx h0 h0, hrz _ h0, hrz _ hx0]
  exact RLVECT_1.th8 hadd hrz hrc hx0 hx0 h0 (Or.inl h1)

/-- Mizar `VECTSP_1:7`: `0.F * x = 0.F`. -/
theorem th7 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hld : isLeftDistributive F)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma (STRUCT_0.zero F.toZeroStr) x = STRUCT_0.zero F.toZeroStr := by
  have h0 := STRUCT_0.zero_isElement F.toZeroStr
  have h0x := mul_isElem (M := F.toMultMagma) h0 hx
  have h1 : ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma (STRUCT_0.zero F.toZeroStr) x)
      (ALGSTR_0.mul F.toMultMagma (STRUCT_0.zero F.toZeroStr) x) =
      ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma (STRUCT_0.zero F.toZeroStr) x)
        (STRUCT_0.zero F.toZeroStr) := by
    rw [← hld x _ _ hx h0 h0, hrz _ h0, hrz _ h0x]
  exact RLVECT_1.th8 hadd hrz hrc h0x h0x h0 (Or.inl h1)

/-- Mizar `VECTSP_1:8`: `x * (-y) = -(x * y)`. -/
theorem th8 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hrd : isRightDistributive F)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.neg F.toAddLoopStr y) =
      ALGSTR_0.neg F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma x y) := by
  have hny := ALGSTR_0.neg_isElement F.toAddLoopStr y
  have hsum : ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.neg F.toAddLoopStr y))
      (ALGSTR_0.mul F.toMultMagma x y) = STRUCT_0.zero F.toZeroStr := by
    rw [← hrd x _ _ hx hny hy, (RLVECT_1.th5 hadd hrz hrc hy).2]
    exact th6 hadd hrz hrc hrd hx
  exact RLVECT_1.th6 hadd hrz hrc (mul_isElem hx hny) (mul_isElem hx hy) hsum

/-- Mizar `VECTSP_1:9`: `(-x) * y = -(x * y)`. -/
theorem th9 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hld : isLeftDistributive F)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma (ALGSTR_0.neg F.toAddLoopStr x) y =
      ALGSTR_0.neg F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma x y) := by
  have hnx := ALGSTR_0.neg_isElement F.toAddLoopStr x
  have hsum : ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma (ALGSTR_0.neg F.toAddLoopStr x) y)
      (ALGSTR_0.mul F.toMultMagma x y) = STRUCT_0.zero F.toZeroStr := by
    rw [← hld y _ _ hy hnx hx]
    rw [(RLVECT_1.th5 hadd hrz hrc hx).2]; exact th7 hadd hrz hrc hld hy
  exact RLVECT_1.th6 hadd hrz hrc (mul_isElem hnx hy) (mul_isElem hx hy) hsum

/-- Mizar `VECTSP_1:10`: `(-x) * (-y) = x * y`. -/
theorem th10 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hd : isDistributive F)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma (ALGSTR_0.neg F.toAddLoopStr x) (ALGSTR_0.neg F.toAddLoopStr y) =
      ALGSTR_0.mul F.toMultMagma x y := by
  rcases isDistributive_iff.mp hd with ⟨hrd, hld⟩
  rw [th8 hadd hrz hrc hrd (ALGSTR_0.neg_isElement F.toAddLoopStr x) hy,
      th9 hadd hrz hrc hld hx hy,
      RLVECT_1.th17 hadd hrz hrc (mul_isElem hx hy)]

/-- Mizar `VECTSP_1:11`: `x * (y - z) = x * y - x * z`. -/
theorem th11 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hrd : isRightDistributive F)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted)
    (hz : STRUCT_0.isElement z F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.sub F.toAddLoopStr y z) =
      ALGSTR_0.sub F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma x y)
        (ALGSTR_0.mul F.toMultMagma x z) := by
  change ALGSTR_0.mul F.toMultMagma x
      (ALGSTR_0.add F.toAddMagma y (ALGSTR_0.neg F.toAddLoopStr z)) = _
  rw [hrd x y (ALGSTR_0.neg F.toAddLoopStr z) hx hy (ALGSTR_0.neg_isElement F.toAddLoopStr z),
      th8 hadd hrz hrc hrd hx hz]
  rfl

/-- Mizar `VECTSP_1:12`: `x * y = 0.F ↔ x = 0.F ∨ y = 0.F`. -/
theorem th12 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hass : GROUP_1.isAssociative F.toMultMagma)
    (hwu : isWellUnital F.toMultLoopStr)
    (hinv : ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0)
    (hd : isDistributive F)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma x y = STRUCT_0.zero F.toZeroStr ↔
      x = STRUCT_0.zero F.toZeroStr ∨ y = STRUCT_0.zero F.toZeroStr := by
  rcases isDistributive_iff.mp hd with ⟨hrd, hld⟩
  constructor
  · intro hxy
    by_cases hx0 : x = STRUCT_0.zero F.toZeroStr
    · exact Or.inl hx0
    · right
      have h0 := STRUCT_0.zero_isElement F.toZeroStr
      exact th5 hass hwu hinv hx hy h0 hx0 (hxy.trans (th6 hadd hrz hrc hrd hx).symm)
  · rintro (rfl | rfl)
    · exact th7 hadd hrz hrc hld hy
    · exact th6 hadd hrz hrc hrd hx

/-- Mizar `VECTSP_1:13`: `(a - b) * c = a * c - b * c`. -/
theorem th13 {K : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative K.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed K.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable K.toAddLoopStr)
    (hld : isLeftDistributive K)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a K.toOneSorted)
    (hb : STRUCT_0.isElement b K.toOneSorted)
    (hc : STRUCT_0.isElement c K.toOneSorted) :
    ALGSTR_0.mul K.toMultMagma (ALGSTR_0.sub K.toAddLoopStr a b) c =
      ALGSTR_0.sub K.toAddLoopStr (ALGSTR_0.mul K.toMultMagma a c)
        (ALGSTR_0.mul K.toMultMagma b c) := by
  change ALGSTR_0.mul K.toMultMagma
      (ALGSTR_0.add K.toAddMagma a (ALGSTR_0.neg K.toAddLoopStr b)) c = _
  rw [hld c a (ALGSTR_0.neg K.toAddLoopStr b) hc ha (ALGSTR_0.neg_isElement K.toAddLoopStr b),
      th9 hadd hrz hrc hld hb hc]
  rfl

-- ============================================================================
-- Section 4: Vector Space Structure (VectSpStr, Def12 - Def17)
-- ============================================================================

/-- Mizar `struct(addLoopStr) VectSpStr over F`. -/
structure VectSpStr (F : STRUCT_0.OneSorted.{u}) extends ALGSTR_0.AddLoopStr.{u} where
  lmult : TarskiSet.{u}
  lmult_func : FUNCT_2.isFunctionOf lmult (ZFMISC_1.product F.carrier carrier) carrier

/-- Mizar `VECTSP_1:def 12`: scalar multiplication `x * v = (the lmult of V).(x, v)`. -/
noncomputable def smul {F : STRUCT_0.OneSorted.{u}} (V : VectSpStr F) (x v : TarskiSet.{u}) :
    TarskiSet.{u} :=
  BINOP_1.apply2 V.lmult x v

theorem smul_isElement {F : STRUCT_0.OneSorted.{u}} (V : VectSpStr F)
    (hFne : F.carrier ≠ (∅ : TarskiSet.{u})) (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F) (hv : STRUCT_0.isElement v V.toOneSorted) :
    STRUCT_0.isElement (smul V x v) V.toOneSorted := by
  have hp : TARSKI.pair x v ∈ ZFMISC_1.product F.carrier V.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨x, v, elem_mem hFne hx, elem_mem hVne hv, rfl⟩
  exact mem_elem (FUNCT_2.th5 V.lmult_func hVne hp)

/-- Existence of `comp F : UnOp of the carrier of F`. -/
theorem comp_ex (F : ALGSTR_0.AddLoopStr.{u}) (hne : F.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f F.carrier ∧
      ∀ x, x ∈ F.carrier → FUNCT_1.apply f x = ALGSTR_0.neg F x := by
  rcases FUNCT_2.sch_LambdaD F.carrier F.carrier hne hne (fun x => ALGSTR_0.neg F x)
      (fun x _ => elem_mem hne (ALGSTR_0.neg_isElement F x)) with ⟨f, hf, hval⟩
  exact ⟨f, hf, hval⟩

/-- Mizar `VECTSP_1:def 13`: `comp F : UnOp of the carrier of F`, `(comp F).x = -x`. -/
noncomputable def comp (F : ALGSTR_0.AddLoopStr.{u}) : TarskiSet.{u} := by
  classical
  exact if hne : F.carrier ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (comp_ex F hne)
  else
    (∅ : TarskiSet.{u})

theorem comp_isUnOp {F : ALGSTR_0.AddLoopStr.{u}} (hne : F.carrier ≠ (∅ : TarskiSet.{u})) :
    BINOP_1.isUnOp (comp F) F.carrier := by
  classical
  unfold comp; rw [dite_eq_left hne]
  exact (Classical.choose_spec (comp_ex F hne)).1

theorem comp_apply {F : ALGSTR_0.AddLoopStr.{u}} (hne : F.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted) :
    FUNCT_1.apply (comp F) x = ALGSTR_0.neg F x := by
  classical
  unfold comp; rw [dite_eq_left hne]
  exact (Classical.choose_spec (comp_ex F hne)).2 x (elem_mem hne hx)

/-- Mizar `VECTSP_1:def 14`: `IT is vector-distributive`. -/
def isVectorDistributive {F : ALGSTR_0.DoubleLoopStr.{u}} (V : VectSpStr F.toOneSorted) : Prop :=
  ∀ x v w, STRUCT_0.isElement x F.toOneSorted →
    STRUCT_0.isElement v V.toOneSorted → STRUCT_0.isElement w V.toOneSorted →
    smul V x (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.add V.toAddMagma (smul V x v) (smul V x w)

/-- Mizar `VECTSP_1:def 15`: `IT is scalar-distributive`. -/
def isScalarDistributive {F : ALGSTR_0.DoubleLoopStr.{u}} (V : VectSpStr F.toOneSorted) : Prop :=
  ∀ x y v, STRUCT_0.isElement x F.toOneSorted →
    STRUCT_0.isElement y F.toOneSorted → STRUCT_0.isElement v V.toOneSorted →
    smul V (ALGSTR_0.add F.toAddMagma x y) v =
      ALGSTR_0.add V.toAddMagma (smul V x v) (smul V y v)

/-- Mizar `VECTSP_1:def 16`: `IT is scalar-associative`. -/
def isScalarAssociative {F : ALGSTR_0.DoubleLoopStr.{u}} (V : VectSpStr F.toOneSorted) : Prop :=
  ∀ x y v, STRUCT_0.isElement x F.toOneSorted →
    STRUCT_0.isElement y F.toOneSorted → STRUCT_0.isElement v V.toOneSorted →
    smul V (ALGSTR_0.mul F.toMultMagma x y) v = smul V x (smul V y v)

/-- Mizar `VECTSP_1:def 17`: `IT is scalar-unital`. -/
def isScalarUnital {F : ALGSTR_0.DoubleLoopStr.{u}} (V : VectSpStr F.toOneSorted) : Prop :=
  ∀ v, STRUCT_0.isElement v V.toOneSorted →
    smul V (STRUCT_0.one F.toOneStr) v = v

/-- Mizar mode `VectSp of F`. -/
def isVectSp {F : ALGSTR_0.DoubleLoopStr.{u}} (V : VectSpStr F.toOneSorted) : Prop :=
  V.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAbelian V.toAddMagma ∧
  RLVECT_1.isAddAssociative V.toAddMagma ∧
  RLVECT_1.isRightZeroed V.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable V.toAddLoopStr ∧
  isVectorDistributive V ∧
  isScalarDistributive V ∧
  isScalarAssociative V ∧
  isScalarUnital V

-- ============================================================================
-- Section 5: Vector Space & AddLoopStr Theorems (Th14 - Th26)
-- ============================================================================

/-- Mizar `VECTSP_1:14`: `0.F * v = 0.V ∧ (-1.F) * v = -v ∧ x * 0.V = 0.V`. -/
theorem th14 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ (∅ : TarskiSet.{u}))
    (hFadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hFrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hFrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    {V : VectSpStr F.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hvd : isVectorDistributive V) (hsd : isScalarDistributive V)
    (hsu : isScalarUnital V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    smul V (STRUCT_0.zero F.toZeroStr) v = STRUCT_0.zero V.toZeroStr ∧
    smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) v =
      ALGSTR_0.neg V.toAddLoopStr v ∧
    smul V x (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr := by
  have h0F := STRUCT_0.zero_isElement F.toZeroStr
  have h1F := STRUCT_0.one_isElement F.toOneStr
  have h0V := STRUCT_0.zero_isElement V.toZeroStr
  have h0v : smul V (STRUCT_0.zero F.toZeroStr) v = STRUCT_0.zero V.toZeroStr := by
    have hs := smul_isElement V hFne hVne h0F hv
    have h1 : ALGSTR_0.add V.toAddMagma (smul V (STRUCT_0.zero F.toZeroStr) v)
        (smul V (STRUCT_0.zero F.toZeroStr) v) =
        ALGSTR_0.add V.toAddMagma (smul V (STRUCT_0.zero F.toZeroStr) v)
          (STRUCT_0.zero V.toZeroStr) := by
      rw [← hsd _ _ v h0F h0F hv, hFrz _ h0F, hVrz _ hs]
    exact RLVECT_1.th8 hVadd hVrz hVrc hs hs h0V (Or.inl h1)
  have hneg1 : smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) v =
      ALGSTR_0.neg V.toAddLoopStr v := by
    have hn1 := ALGSTR_0.neg_isElement F.toAddLoopStr (STRUCT_0.one F.toOneStr)
    have hsum : ALGSTR_0.add V.toAddMagma
        (smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) v) v =
        STRUCT_0.zero V.toZeroStr := by
      calc ALGSTR_0.add V.toAddMagma
              (smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) v) v
          = ALGSTR_0.add V.toAddMagma
              (smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) v)
              (smul V (STRUCT_0.one F.toOneStr) v) := by rw [hsu v hv]
        _ = smul V (ALGSTR_0.add F.toAddMagma
              (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) (STRUCT_0.one F.toOneStr)) v :=
            (hsd _ _ v hn1 h1F hv).symm
        _ = smul V (STRUCT_0.zero F.toZeroStr) v := by rw [(RLVECT_1.th5 hFadd hFrz hFrc h1F).2]
        _ = STRUCT_0.zero V.toZeroStr := h0v
    exact RLVECT_1.th6 hVadd hVrz hVrc (smul_isElement V hFne hVne hn1 hv) hv hsum
  have hx0 : smul V x (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr := by
    have hs := smul_isElement V hFne hVne hx h0V
    have h1 : ALGSTR_0.add V.toAddMagma (smul V x (STRUCT_0.zero V.toZeroStr))
        (smul V x (STRUCT_0.zero V.toZeroStr)) =
        ALGSTR_0.add V.toAddMagma (smul V x (STRUCT_0.zero V.toZeroStr))
          (STRUCT_0.zero V.toZeroStr) := by
      rw [← hvd x _ _ hx h0V h0V, hVrz _ h0V, hVrz _ hs]
    exact RLVECT_1.th8 hVadd hVrz hVrc hs hs h0V (Or.inl h1)
  exact ⟨h0v, hneg1, hx0⟩

/-- Mizar `VECTSP_1:15`: `x * v = 0.V ↔ x = 0.F ∨ v = 0.V`. -/
theorem th15 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isField F)
    {V : VectSpStr F.toOneSorted} (hV : isVectSp V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    smul V x v = STRUCT_0.zero V.toZeroStr ↔
      x = STRUCT_0.zero F.toZeroStr ∨ v = STRUCT_0.zero V.toZeroStr := by
  have h14 : ∀ {a b : TarskiSet.{u}},
      STRUCT_0.isElement a F.toOneSorted → STRUCT_0.isElement b V.toOneSorted →
      smul V (STRUCT_0.zero F.toZeroStr) b = STRUCT_0.zero V.toZeroStr ∧
      smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) b =
        ALGSTR_0.neg V.toAddLoopStr b ∧
      smul V a (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr :=
    fun ha hb => th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
      hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1
      hV.2.2.2.2.2.2.2.2 ha hb
  constructor
  · intro hxv
    by_cases hx0 : x = STRUCT_0.zero F.toZeroStr
    · exact Or.inl hx0
    · right
      rcases hF.2.2.2.2.2.2.2.2.2.1 x hx hx0 with ⟨y, hy, hyx⟩
      calc v = smul V (STRUCT_0.one F.toOneStr) v := (hV.2.2.2.2.2.2.2.2 v hv).symm
        _ = smul V (ALGSTR_0.mul F.toMultMagma y x) v := by rw [hyx]
        _ = smul V y (smul V x v) := hV.2.2.2.2.2.2.2.1 y x v hy hx hv
        _ = smul V y (STRUCT_0.zero V.toZeroStr) := by rw [hxv]
        _ = STRUCT_0.zero V.toZeroStr := (h14 hy hv).2.2
  · rintro (rfl | rfl)
    · exact (h14 hx hv).1
    · exact (h14 hx hv).2.2

/-- Mizar `VECTSP_1:16`: `v + w = 0.V ↔ -v = w`. -/
theorem th16 {V : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.add V.toAddMagma v w = STRUCT_0.zero V.toZeroStr ↔
      ALGSTR_0.neg V v = w := by
  constructor
  · intro h
    have h1 := RLVECT_1.th6 hadd hrz hrc hv hw h
    rw [← RLVECT_1.th17 hadd hrz hrc hw, ← h1]
  · intro h; rw [← h]; exact (RLVECT_1.th5 hadd hrz hrc hv).1

/-- Mizar `VECTSP_1:17`: subtraction and negation identities in an `AddGroup`. -/
theorem th17 {V : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u V.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.sub V (ALGSTR_0.neg V w) v ∧
    ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V v)) =
      ALGSTR_0.sub V v w ∧
    ALGSTR_0.neg V (ALGSTR_0.sub V v w) =
      ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V v) ∧
    ALGSTR_0.neg V (ALGSTR_0.sub V (ALGSTR_0.neg V v) w) =
      ALGSTR_0.add V.toAddMagma w v ∧
    ALGSTR_0.sub V u (ALGSTR_0.add V.toAddMagma w v) =
      ALGSTR_0.sub V (ALGSTR_0.sub V u v) w := by
  have hnv := ALGSTR_0.neg_isElement V v
  have hnw := ALGSTR_0.neg_isElement V w
  have h1 : ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma v w) =
      ALGSTR_0.sub V (ALGSTR_0.neg V w) v := RLVECT_1.th30 hadd hrz hrc hv hw
  have h2 : ALGSTR_0.neg V (ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V v)) =
      ALGSTR_0.sub V v w := by
    rw [RLVECT_1.th30 hadd hrz hrc hw hnv, RLVECT_1.th17 hadd hrz hrc hv]
  have h3 : ALGSTR_0.neg V (ALGSTR_0.sub V v w) =
      ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V v) := RLVECT_1.th33 hadd hrz hrc hv hw
  have h4 : ALGSTR_0.neg V (ALGSTR_0.sub V (ALGSTR_0.neg V v) w) =
      ALGSTR_0.add V.toAddMagma w v := by
    rw [RLVECT_1.th33 hadd hrz hrc hnv hw, RLVECT_1.th17 hadd hrz hrc hv]
  have h5 : ALGSTR_0.sub V u (ALGSTR_0.add V.toAddMagma w v) =
      ALGSTR_0.sub V (ALGSTR_0.sub V u v) w := RLVECT_1.th27 hadd hrz hrc hu hw hv
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Mizar `VECTSP_1:18`: `0.V - v = -v ∧ v - 0.V = v`. -/
theorem th18 {V : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V.toOneSorted) :
    ALGSTR_0.sub V (STRUCT_0.zero V.toZeroStr) v = ALGSTR_0.neg V v ∧
    ALGSTR_0.sub V v (STRUCT_0.zero V.toZeroStr) = v :=
  ⟨RLVECT_1.th14 hadd hrz hrc hv, RLVECT_1.th13 hadd hrz hrc hv⟩

/-- Mizar `VECTSP_1:19`: `(x + (-y) = 0.F ↔ x = y) ∧ (x - y = 0.F ↔ x = y)`. -/
theorem th19 {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F)
    (hrc : ALGSTR_0.isRightComplementable F)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted) :
    (ALGSTR_0.add F.toAddMagma x (ALGSTR_0.neg F y) = STRUCT_0.zero F.toZeroStr ↔ x = y) ∧
    (ALGSTR_0.sub F x y = STRUCT_0.zero F.toZeroStr ↔ x = y) := by
  have h : ALGSTR_0.add F.toAddMagma x (ALGSTR_0.neg F y) = STRUCT_0.zero F.toZeroStr ↔ x = y := by
    constructor
    · intro h0
      have h1 := (th16 hadd hrz hrc hx (ALGSTR_0.neg_isElement F y)).mp h0
      rw [← RLVECT_1.th17 hadd hrz hrc hx, h1, RLVECT_1.th17 hadd hrz hrc hy]
    · intro hxy; rw [hxy]; exact (RLVECT_1.th5 hadd hrz hrc hy).1
  exact ⟨h, h⟩

/-- Mizar `VECTSP_1:20`: `x ≠ 0.F → x" * (x * v) = v`. -/
theorem th20 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isField F)
    {V : VectSpStr F.toOneSorted} (hV : isVectSp V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hne : x ≠ STRUCT_0.zero F.toZeroStr) :
    smul V (ALGSTR_0.inv0 F.toMultLoopStr0 x) (smul V x v) = v := by
  have hinvx := ALGSTR_0.inv0_isElement F.toMultLoopStr0 x
  have hmul : ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 x) x =
      STRUCT_0.one F.toOneStr :=
    (def10 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
      hx hinvx hne).mp rfl
  rw [← hV.2.2.2.2.2.2.2.1 _ _ v hinvx hx hv, hmul, hV.2.2.2.2.2.2.2.2 v hv]

/-- Mizar `VECTSP_1:21`: `-(x * v) = (-x) * v ∧ w - x * v = w + (-x) * v`. -/
theorem th21 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ (∅ : TarskiSet.{u}))
    (hFadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hFrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hFrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    {V : VectSpStr F.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hvd : isVectorDistributive V) (hsd : isScalarDistributive V)
    (hsu : isScalarUnital V)
    {x v w : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (_hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V.toAddLoopStr (smul V x v) = smul V (ALGSTR_0.neg F.toAddLoopStr x) v ∧
    ALGSTR_0.sub V.toAddLoopStr w (smul V x v) =
      ALGSTR_0.add V.toAddMagma w (smul V (ALGSTR_0.neg F.toAddLoopStr x) v) := by
  have hnx := ALGSTR_0.neg_isElement F.toAddLoopStr x
  have hsum : ALGSTR_0.add V.toAddMagma (smul V x v) (smul V (ALGSTR_0.neg F.toAddLoopStr x) v) =
      STRUCT_0.zero V.toZeroStr := by
    rw [← hsd x (ALGSTR_0.neg F.toAddLoopStr x) v hx hnx hv,
        (RLVECT_1.th5 hFadd hFrz hFrc hx).1,
        (th14 hFne hFadd hFrz hFrc hVne hVadd hVrz hVrc hvd hsd hsu hx hv).1]
  have h1 : ALGSTR_0.neg V.toAddLoopStr (smul V x v) =
      smul V (ALGSTR_0.neg F.toAddLoopStr x) v :=
    (th16 hVadd hVrz hVrc (smul_isElement V hFne hVne hx hv)
      (smul_isElement V hFne hVne hnx hv)).mp hsum
  refine ⟨h1, ?_⟩
  change ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V.toAddLoopStr (smul V x v)) = _
  rw [h1]

/-- Mizar `VECTSP_1:22`: `x * (-v) = -(x * v)`. -/
theorem th22 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ (∅ : TarskiSet.{u}))
    (hFadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hFrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hFrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    {V : VectSpStr F.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hvd : isVectorDistributive V) (hsd : isScalarDistributive V)
    (hsu : isScalarUnital V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    smul V x (ALGSTR_0.neg V.toAddLoopStr v) = ALGSTR_0.neg V.toAddLoopStr (smul V x v) := by
  have hnv := ALGSTR_0.neg_isElement V.toAddLoopStr v
  have hsum : ALGSTR_0.add V.toAddMagma (smul V x v) (smul V x (ALGSTR_0.neg V.toAddLoopStr v)) =
      STRUCT_0.zero V.toZeroStr := by
    rw [← hvd x v (ALGSTR_0.neg V.toAddLoopStr v) hx hv hnv,
        (RLVECT_1.th5 hVadd hVrz hVrc hv).1,
        (th14 hFne hFadd hFrz hFrc hVne hVadd hVrz hVrc hvd hsd hsu hx hv).2.2]
  exact ((th16 hVadd hVrz hVrc (smul_isElement V hFne hVne hx hv)
    (smul_isElement V hFne hVne hx hnv)).mp hsum).symm

/-- Mizar `VECTSP_1:23`: `x * (v - w) = x * v - x * w`. -/
theorem th23 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ (∅ : TarskiSet.{u}))
    (hFadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hFrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hFrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    {V : VectSpStr F.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hvd : isVectorDistributive V) (hsd : isScalarDistributive V)
    (hsu : isScalarUnital V)
    {x v w : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    smul V x (ALGSTR_0.sub V.toAddLoopStr v w) =
      ALGSTR_0.sub V.toAddLoopStr (smul V x v) (smul V x w) := by
  change smul V x (ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr w)) = _
  rw [hvd x v (ALGSTR_0.neg V.toAddLoopStr w) hx hv (ALGSTR_0.neg_isElement V.toAddLoopStr w),
      th22 hFne hFadd hFrz hFrc hVne hVadd hVrz hVrc hvd hsd hsu hx hw]
  rfl

/-- Mizar `VECTSP_1:24`: `x ≠ 0.F → (x")" = x`. -/
theorem th24 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hcomm : GROUP_1.isCommutative F.toMultMagma)
    (hass : GROUP_1.isAssociative F.toMultMagma)
    (hwu : isWellUnital F.toMultLoopStr)
    (hndeg : ¬ STRUCT_0.isDegenerated F.toZeroOneStr)
    (hinv : ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0)
    (hd : isDistributive F)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted)
    (hne : x ≠ STRUCT_0.zero F.toZeroStr) :
    ALGSTR_0.inv0 F.toMultLoopStr0 (ALGSTR_0.inv0 F.toMultLoopStr0 x) = x := by
  have hinvx := ALGSTR_0.inv0_isElement F.toMultLoopStr0 x
  have hmul : ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 x) x =
      STRUCT_0.one F.toOneStr :=
    (def10 hass hcomm hwu hinv hx hinvx hne).mp rfl
  have hinvne : ALGSTR_0.inv0 F.toMultLoopStr0 x ≠ STRUCT_0.zero F.toZeroStr := by
    intro h0
    rw [h0, th7 hadd hrz hrc (isDistributive_iff.mp hd).2 hx] at hmul
    exact hndeg hmul
  have hmul2 : ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.inv0 F.toMultLoopStr0 x) =
      STRUCT_0.one F.toOneStr :=
    (hcomm x _ hx hinvx).trans hmul
  exact ((def10 hass hcomm hwu hinv hinvx hx hinvne).mpr hmul2).symm

/-- Mizar `VECTSP_1:25`: `x ≠ 0.F → x" ≠ 0.F ∧ -x" ≠ 0.F`. -/
theorem th25 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isField F)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted)
    (hne : x ≠ STRUCT_0.zero F.toZeroStr) :
    ALGSTR_0.inv0 F.toMultLoopStr0 x ≠ STRUCT_0.zero F.toZeroStr ∧
    ALGSTR_0.neg F.toAddLoopStr (ALGSTR_0.inv0 F.toMultLoopStr0 x) ≠
      STRUCT_0.zero F.toZeroStr := by
  have hinvx := ALGSTR_0.inv0_isElement F.toMultLoopStr0 x
  have hmul : ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 x) x =
      STRUCT_0.one F.toOneStr :=
    (def10 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
      hx hinvx hne).mp rfl
  have h1 : ALGSTR_0.inv0 F.toMultLoopStr0 x ≠ STRUCT_0.zero F.toZeroStr := by
    intro h0
    rw [h0, th7 hF.2.1 hF.2.2.1 hF.2.2.2.1 (isDistributive_iff.mp hF.2.2.2.2.2.2.2.2.1).2 hx] at hmul
    exact hF.2.2.2.2.2.2.2.2.2.2 hmul
  refine ⟨h1, ?_⟩
  intro hneg0
  have h2 := congrArg (ALGSTR_0.neg F.toAddLoopStr) hneg0
  rw [RLVECT_1.th17 hF.2.1 hF.2.2.1 hF.2.2.2.1 hinvx,
      RLVECT_1.th12 hF.2.1 hF.2.2.1 hF.2.2.2.1] at h2
  exact h1 h2

/-- Mizar `VECTSP_1:26`: `1.F_Real + 1.F_Real ≠ 0.F_Real`. -/
theorem th26 :
    ALGSTR_0.add (F_Real.{u}).toAddMagma (STRUCT_0.one (F_Real.{u}).toOneStr)
      (STRUCT_0.one (F_Real.{u}).toOneStr) ≠ STRUCT_0.zero (F_Real.{u}).toZeroStr := by
  rw [F_Real_add (STRUCT_0.one_isElement (F_Real.{u}).toOneStr)
        (STRUCT_0.one_isElement (F_Real.{u}).toOneStr)]
  intro h0
  have hpos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
    ⟨NAT_1.th2 one_isNatural, one_ne_zero.symm⟩
  have hsumPos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) := by
    have h1 := XREAL_1.th34 one_isReal one_isReal (NAT_1.th2 one_isNatural) hpos
    exact h1
  exact hsumPos.2 h0.symm

-- ============================================================================
-- Section 6: Fanoian, AddLoopStr Identities, AbGroup as Group, Addenda
-- (Def18 - Def20 & Th27 - Th37)
-- ============================================================================

/-- Mizar `VECTSP_1:def 18`: `IT is Fanoian` iff `∀ a, a + a = 0 → a = 0`. -/
def isFanoian (G : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ∀ a, STRUCT_0.isElement a G.toOneSorted →
    ALGSTR_0.add G.toAddMagma a a = STRUCT_0.zero G.toZeroStr →
    a = STRUCT_0.zero G.toZeroStr

/-- Mizar `VECTSP_1:def 19` (redefinition compatibility for `Fanoian` on fields). -/
theorem def19 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isField F) :
    isFanoian F.toAddLoopStr ↔
      ALGSTR_0.add F.toAddMagma (STRUCT_0.one F.toOneStr) (STRUCT_0.one F.toOneStr) ≠
        STRUCT_0.zero F.toZeroStr := by
  have h1F := STRUCT_0.one_isElement F.toOneStr
  constructor
  · intro hfan h20
    exact hF.2.2.2.2.2.2.2.2.2.2 (hfan _ h1F h20).symm
  · intro h2ne a ha haa
    have hmul : ALGSTR_0.mul F.toMultMagma
        (ALGSTR_0.add F.toAddMagma (STRUCT_0.one F.toOneStr) (STRUCT_0.one F.toOneStr)) a =
        STRUCT_0.zero F.toZeroStr := by
      rw [(hF.2.2.2.2.2.2.2.2.1 a _ _ ha h1F h1F).2, (hF.2.2.2.2.2.2.2.1 a ha).2, haa]
    rcases (th12 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
      hF.2.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1 (add_isElem h1F h1F) ha).mp hmul with h | h
    · exact False.elim (h2ne h)
    · exact h

/-- Mizar `VECTSP_1:27`: `a - b = 0.F → a = b`. -/
theorem th27 {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F)
    (hrc : ALGSTR_0.isRightComplementable F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (h : ALGSTR_0.sub F a b = STRUCT_0.zero F.toZeroStr) : a = b :=
  (th19 hadd hrz hrc ha hb).2.mp h

/-- Mizar `VECTSP_1:28`: `-a = 0.F → a = 0.F`. -/
theorem th28 {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F)
    (hrc : ALGSTR_0.isRightComplementable F)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a F.toOneSorted)
    (h : ALGSTR_0.neg F a = STRUCT_0.zero F.toZeroStr) :
    a = STRUCT_0.zero F.toZeroStr := by
  have h1 := congrArg (ALGSTR_0.neg F) h
  rw [RLVECT_1.th17 hadd hrz hrc ha, RLVECT_1.th12 hadd hrz hrc] at h1
  exact h1

/-- Mizar `VECTSP_1:29`: `a - b = 0.F → b - a = 0.F`. -/
theorem th29 {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F)
    (hrc : ALGSTR_0.isRightComplementable F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (h : ALGSTR_0.sub F a b = STRUCT_0.zero F.toZeroStr) :
    ALGSTR_0.sub F b a = STRUCT_0.zero F.toZeroStr := by
  rw [th27 hadd hrz hrc ha hb h]
  exact (RLVECT_1.th5 hadd hrz hrc hb).1

/-- Mizar `VECTSP_1:30`: solving `a * c - b = 0.F` and `b - c * a = 0.F` in a Field. -/
theorem th30 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isField F)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted) :
    (a ≠ STRUCT_0.zero F.toZeroStr →
      ALGSTR_0.sub F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma a c) b = STRUCT_0.zero F.toZeroStr →
      c = ALGSTR_0.mul F.toMultMagma b (ALGSTR_0.inv0 F.toMultLoopStr0 a)) ∧
    (a ≠ STRUCT_0.zero F.toZeroStr →
      ALGSTR_0.sub F.toAddLoopStr b (ALGSTR_0.mul F.toMultMagma c a) = STRUCT_0.zero F.toZeroStr →
      c = ALGSTR_0.mul F.toMultMagma b (ALGSTR_0.inv0 F.toMultLoopStr0 a)) := by
  have solve : ∀ (hne : a ≠ STRUCT_0.zero F.toZeroStr),
      ALGSTR_0.mul F.toMultMagma a c = b →
      c = ALGSTR_0.mul F.toMultMagma b (ALGSTR_0.inv0 F.toMultLoopStr0 a) := by
    intro hne hac
    have hinva := ALGSTR_0.inv0_isElement F.toMultLoopStr0 a
    have hmul : ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 a) a =
        STRUCT_0.one F.toOneStr :=
      (def10 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
        ha hinva hne).mp rfl
    calc c = ALGSTR_0.mul F.toMultMagma (STRUCT_0.one F.toOneStr) c :=
          (hF.2.2.2.2.2.2.2.1 c hc).2.symm
      _ = ALGSTR_0.mul F.toMultMagma
            (ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 a) a) c := by rw [hmul]
      _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 a)
            (ALGSTR_0.mul F.toMultMagma a c) := hF.2.2.2.2.2.2.1 _ a c hinva ha hc
      _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.inv0 F.toMultLoopStr0 a) b := by rw [hac]
      _ = ALGSTR_0.mul F.toMultMagma b (ALGSTR_0.inv0 F.toMultLoopStr0 a) :=
          hF.2.2.2.2.2.1 _ b hinva hb
  refine ⟨fun hne h => solve hne (th27 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mul_isElem ha hc) hb h),
          fun hne h => solve hne ((hF.2.2.2.2.2.1 a c ha hc).trans
            (th27 hF.2.1 hF.2.2.1 hF.2.2.2.1 hb (mul_isElem hc ha) h).symm)⟩

/-- Mizar `VECTSP_1:31`: `a + b = -(-b + -a)`. -/
theorem th31 {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F)
    (hrc : ALGSTR_0.isRightComplementable F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted) :
    ALGSTR_0.add F.toAddMagma a b =
      ALGSTR_0.neg F (ALGSTR_0.add F.toAddMagma (ALGSTR_0.neg F b) (ALGSTR_0.neg F a)) := by
  have h1 := RLVECT_1.th30 hadd hrz hrc ha hb
  have h2 := congrArg (ALGSTR_0.neg F) h1
  rw [RLVECT_1.th17 hadd hrz hrc (add_isElem ha hb)] at h2
  exact h2

/-- Mizar `VECTSP_1:32`: `(b + a) - (c + a) = b - c`. -/
theorem th32 {F : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F)
    (hrc : ALGSTR_0.isRightComplementable F)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted) :
    ALGSTR_0.sub F (ALGSTR_0.add F.toAddMagma b a) (ALGSTR_0.add F.toAddMagma c a) =
      ALGSTR_0.sub F b c := by
  have hna := ALGSTR_0.neg_isElement F a
  have hnc := ALGSTR_0.neg_isElement F c
  change ALGSTR_0.add F.toAddMagma (ALGSTR_0.add F.toAddMagma b a)
      (ALGSTR_0.neg F (ALGSTR_0.add F.toAddMagma c a)) = _
  rw [RLVECT_1.th30 hadd hrz hrc hc ha]
  change ALGSTR_0.add F.toAddMagma (ALGSTR_0.add F.toAddMagma b a)
      (ALGSTR_0.add F.toAddMagma (ALGSTR_0.neg F a) (ALGSTR_0.neg F c)) = _
  rw [hadd b a _ hb ha (add_isElem hna hnc),
      ← hadd a (ALGSTR_0.neg F a) (ALGSTR_0.neg F c) ha hna hnc,
      (RLVECT_1.th5 hadd hrz hrc ha).1,
      (RLVECT_1.th4 hadd hrz hrc hnc).2]
  rfl

/-- Mizar `VECTSP_1:33`: `-(-v + w) = -w + v`. -/
theorem th33 {G : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative G.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed G)
    (hrc : ALGSTR_0.isRightComplementable G)
    {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v G.toOneSorted)
    (hw : STRUCT_0.isElement w G.toOneSorted) :
    ALGSTR_0.neg G (ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G v) w) =
      ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G w) v := by
  rw [RLVECT_1.th30 hadd hrz hrc (ALGSTR_0.neg_isElement G v) hw]
  change ALGSTR_0.add G.toAddMagma (ALGSTR_0.neg G w) (ALGSTR_0.neg G (ALGSTR_0.neg G v)) = _
  rw [RLVECT_1.th17 hadd hrz hrc hv]

/-- Mizar `VECTSP_1:34`: `u - v - w = u - w - v` in an abelian add-associative addLoopStr. -/
theorem th34 {G : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian G.toAddMagma)
    (hadd : RLVECT_1.isAddAssociative G.toAddMagma)
    {u v w : TarskiSet.{u}}
    (hu : STRUCT_0.isElement u G.toOneSorted)
    (_hv : STRUCT_0.isElement v G.toOneSorted)
    (_hw : STRUCT_0.isElement w G.toOneSorted) :
    ALGSTR_0.sub G (ALGSTR_0.sub G u v) w = ALGSTR_0.sub G (ALGSTR_0.sub G u w) v := by
  have hnv := ALGSTR_0.neg_isElement G v
  have hnw := ALGSTR_0.neg_isElement G w
  change ALGSTR_0.add G.toAddMagma (ALGSTR_0.add G.toAddMagma u (ALGSTR_0.neg G v))
      (ALGSTR_0.neg G w) =
    ALGSTR_0.add G.toAddMagma (ALGSTR_0.add G.toAddMagma u (ALGSTR_0.neg G w)) (ALGSTR_0.neg G v)
  rw [hadd u _ _ hu hnv hnw, hab _ _ hnv hnw, ← hadd u _ _ hu hnw hnv]

/-- Mizar `VECTSP_1:35`: `multMagma (# the carrier of B, the addF of B #)` is a commutative Group. -/
theorem th35 {B : ALGSTR_0.AddLoopStr.{u}} (hB : isAbGroup B) :
    let G : ALGSTR_0.MultMagma.{u} :=
      { carrier := B.carrier
        multF := B.addF
        multF_binOp := B.addF_binOp }
    GROUP_1.isCommutative G ∧ GROUP_1.isGroup G := by
  intro G
  rcases hB with ⟨hab, hne, hadd, hrz, hrc⟩
  refine ⟨fun a b ha hb => hab a b ha hb, hne, ?_, fun a b c ha hb hc => hadd a b c ha hb hc⟩
  refine ⟨STRUCT_0.zero B.toZeroStr, STRUCT_0.zero_isElement B.toZeroStr, fun a ha => ?_⟩
  refine ⟨hrz a ha, (hab _ a (STRUCT_0.zero_isElement B.toZeroStr) ha).trans (hrz a ha),
          ALGSTR_0.neg B a, ALGSTR_0.neg_isElement B a,
          (RLVECT_1.th5 hadd hrz hrc ha).1,
          (RLVECT_1.th5 hadd hrz hrc ha).2⟩

/-- Mizar `VECTSP_1:36`: for `n > 0`, `(power L).(0.L, n) = 0.L`. -/
theorem th36 {L : ALGSTR_0.DoubleLoopStr.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hadd : RLVECT_1.isAddAssociative L.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed L.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable L.toAddLoopStr)
    (hrd : isRightDistributive L)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hpos : (∅ : TarskiSet.{u}) <ᵉ n) :
    BINOP_1.apply2 (GROUP_1.power L.toMultMagma) (STRUCT_0.zero L.toZeroStr) n =
      STRUCT_0.zero L.toZeroStr := by
  have h0m : STRUCT_0.zero L.toZeroStr ∈ L.carrier :=
    elem_mem hne (STRUCT_0.zero_isElement L.toZeroStr)
  have hne0 : n ≠ (∅ : TarskiSet.{u}) := hpos.2.symm
  rcases (NAT_1.th6 hn).resolve_left hne0 with ⟨k, hk, hnk⟩
  rw [hnk, GROUP_1.power_succ hne h0m hk]
  exact th6 hadd hrz hrc hrd (GROUP_1.power_isElement hne h0m hk)

/-- Mizar `VECTSP_1:37`: if `L is well-unital`, then `1.L = 1_L`. -/
theorem th37 {L : ALGSTR_0.MultLoopStr.{u}} (hwu : isWellUnital L) :
    STRUCT_0.one L.toOneStr = GROUP_1.oneG L.toMultMagma :=
  GROUP_1.th4 (isWellUnital_isUnital hwu) (STRUCT_0.one_isElement L.toOneStr)
    (fun x hx => hwu x hx)

/-- Mizar `VECTSP_1:def 20`: `f is additive` iff `∀ x y, f.(x + y) = f.x + f.y`. -/
def isAdditive (G H : ALGSTR_0.AddMagma.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, STRUCT_0.isElement x G.toOneSorted → STRUCT_0.isElement y G.toOneSorted →
    FUNCT_1.apply f (ALGSTR_0.add G x y) =
      ALGSTR_0.add H (FUNCT_1.apply f x) (FUNCT_1.apply f y)

end VECTSP_1
