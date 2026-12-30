module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL3
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.BINOP_1
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.NORMSP_0

@[expose] public section

namespace NORMSP_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
    rw [CARD_1.th49]; exact ORDINAL3.th15
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNatural

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem two_isReal : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.add_isReal one_isReal one_isReal

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨XREAL_0.lm8, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem add_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x +ᶜ (∅ : TarskiSet.{u}) = x := by
  rw [XCMPLX_0.add_real hx zero_isReal, ARYTM_0.th11 hx zero_isReal rfl]

private theorem add_zero_l {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : (∅ : TarskiSet.{u}) +ᶜ x = x := by
  rw [XCMPLX_0.add_comm zero_isComplex (XREAL_0.real_isComplex hx), add_zero_r hx]

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) := by
  have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal one_isReal zero_lt_one zero_lt_one.1
  rwa [add_zero_r zero_isReal] at h

private theorem nat_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) := ORDINAL1.empty_isNatural
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem nat_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  XREAL_0.natural_isReal hn

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem cabs_isReal (x : TarskiSet.{u}) : XREAL_0.isReal (COMPLEX1.cabs x) :=
  COMPLEX1.cabs_isReal x

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
  have h := XCMPLX_0.def6 zero_isComplex
  rwa [add_zero_l (XREAL_0.neg_isReal zero_isReal)] at h

private theorem sub_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x -ᶜ (∅ : TarskiSet.{u}) = x := by
  rw [XCMPLX_0.def8, neg_zero_c, add_zero_r hx]

private theorem mul_one_l {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    (FUNCT_3.one : TarskiSet.{u}) *ᶜ x = x := by
  rw [XCMPLX_0.mul_comm one_isComplex (XREAL_0.real_isComplex hx),
      XCMPLX_0.mul_real hx one_isReal, ARYTM_0.th19 hx one_isReal rfl]

private theorem mul_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    x *ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have h1 := XCMPLX_1.th8 (XREAL_0.real_isComplex hx) zero_isComplex zero_isComplex
  rw [add_zero_r zero_isReal] at h1
  have h2 : (x *ᶜ (∅ : TarskiSet.{u})) +ᶜ (x *ᶜ (∅ : TarskiSet.{u})) =
      (∅ : TarskiSet.{u}) +ᶜ (x *ᶜ (∅ : TarskiSet.{u})) := by
    rw [← h1, add_zero_l (XREAL_0.mul_isReal hx zero_isReal)]
  exact XCMPLX_1.th2 (XREAL_0.real_isComplex (XREAL_0.mul_isReal hx zero_isReal)) zero_isComplex
    (XREAL_0.real_isComplex (XREAL_0.mul_isReal hx zero_isReal)) h2

private theorem half_pos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    (∅ : TarskiSet.{u}) <ᵉ (r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) :=
  XREAL_1.th139 hr two_isReal hr0 zero_lt_two

private theorem half_add_half {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) +ᶜ
    (r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) = r := by
  have h2ne : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≠ (∅ : TarskiSet.{u}) := zero_lt_two.2.symm
  have h2c := XREAL_0.real_isComplex two_isReal
  have hrc := XREAL_0.real_isComplex hr
  have hdivc := XCMPLX_0.div_isComplex hrc h2c
  have h1 : (r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) +ᶜ
      (r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) =
      (r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) *ᶜ
      ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) := by
    rw [XCMPLX_1.th8 hdivc one_isComplex one_isComplex,
        XCMPLX_0.mul_comm hdivc one_isComplex, mul_one_l (XREAL_0.div_isReal hr two_isReal)]
  exact h1.trans (XCMPLX_1.th87 hrc h2c h2ne)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) h1 h2

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun heq => h2.2 (XXREAL_0.th1 (real_isExtReal hb) (real_isExtReal hc) h2.1 (heq ▸ h1))⟩

private theorem add_mem {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    ALGSTR_0.add X.toAddMagma x y ∈ X.carrier :=
  elem_mem hX.1 (ALGSTR_0.add_isElement X.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {x : TarskiSet.{u}} (_hx : x ∈ X.carrier) :
    ALGSTR_0.neg X.toAddLoopStr x ∈ X.carrier :=
  elem_mem hX.1 (ALGSTR_0.neg_isElement X.toAddLoopStr x)

private theorem sub_mem {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    ALGSTR_0.sub X.toAddLoopStr x y ∈ X.carrier :=
  add_mem hX hx (neg_mem hX hy)

private theorem smul_mem {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) :
    RLVECT_1.smul X a x ∈ X.carrier :=
  elem_mem hX.1 (RLVECT_1.smul_isElement X ha (mem_elem hx))

private theorem zero_mem {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X) :
    STRUCT_0.zero X.toZeroStr ∈ X.carrier :=
  elem_mem hX.1 X.zeroF_elem


-- ============================================================================
-- Section 1: NORMSTR & RealNormSpace (Def1 & Th1 - Th11)
-- ============================================================================

/-- Mizar `NORMSP_1` structure `NORMSTR`, extending `RLSStruct` and `N-ZeroStr`. -/
structure NORMSTR.{u} extends RLVECT_1.RLSStruct.{u}, NORMSP_0.NZeroStr.{u}

private theorem norm_r {X : NORMSTR.{u}} {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    XREAL_0.isReal (NORMSP_0.norm X.toNStr x) :=
  NORMSP_0.norm_isReal (X := X.toNStr) hx



/-- Mizar `NORMSP_1:def 1`: `X is RealNormSpace-like`. -/
def isRealNormSpaceLike (X : NORMSTR.{u}) : Prop :=
  ∀ x y a, x ∈ X.carrier → y ∈ X.carrier → XREAL_0.isReal a →
    NORMSP_0.norm X.toNStr (RLVECT_1.smul X.toRLSStruct a x) =
      COMPLEX1.cabs a *ᶜ NORMSP_0.norm X.toNStr x ∧
    NORMSP_0.norm X.toNStr (ALGSTR_0.add X.toAddMagma x y) ≤ᵉ
      (NORMSP_0.norm X.toNStr x +ᶜ NORMSP_0.norm X.toNStr y)

/-- Mizar `NORMSP_1` mode `RealNormSpace`. -/
def isRealNormSpace (X : NORMSTR.{u}) : Prop :=
  RLVECT_1.isRealLinearSpace X.toRLSStruct ∧
  NORMSP_0.isReflexive X.toNZeroStr ∧
  NORMSP_0.isDiscerning X.toNZeroStr ∧
  isRealNormSpaceLike X

/-- Mizar `NORMSP_1` registration: there exists a `RealNormSpace` (the trivial 1-point space). -/
theorem exists_RealNormSpace : ∃ X : NORMSTR.{u}, isRealNormSpace X := by
  have h01 : (∅ : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := ORDINAL1.th6 ∅
  have h1ne : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h01)
  have h_eq0 : ∀ x, x ∈ (CARD_1.num1 : TarskiSet.{u}) → x = (∅ : TarskiSet.{u}) := by
    intro x hx; rw [CARD_1.th49] at hx; exact (TARSKI.def1 _ x).mp hx
  have haddF : BINOP_1.isBinOp (FUNCOP_1.mapsTo (ZFMISC_1.product CARD_1.num1 CARD_1.num1) (∅ : TarskiSet.{u})) CARD_1.num1 :=
    FUNCOP_1.th46 h01
  have hMult : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo (ZFMISC_1.product NUMBERS.REAL CARD_1.num1) (∅ : TarskiSet.{u}))
      (ZFMISC_1.product NUMBERS.REAL CARD_1.num1) CARD_1.num1 :=
    FUNCOP_1.th46 h01
  have hnormF : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo CARD_1.num1 (∅ : TarskiSet.{u})) CARD_1.num1 NUMBERS.REAL :=
    FUNCOP_1.th46 zero_isReal
  let S : NORMSTR.{u} :=
    { carrier := CARD_1.num1
      ZeroF := (∅ : TarskiSet.{u})
      zeroF_elem := SUBSET_1.isElement_of h01
      addF := FUNCOP_1.mapsTo (ZFMISC_1.product CARD_1.num1 CARD_1.num1) (∅ : TarskiSet.{u})
      addF_binOp := haddF
      Mult := FUNCOP_1.mapsTo (ZFMISC_1.product NUMBERS.REAL CARD_1.num1) (∅ : TarskiSet.{u})
      Mult_isFunctionOf := hMult
      normF := FUNCOP_1.mapsTo CARD_1.num1 (∅ : TarskiSet.{u})
      normF_func := hnormF }
  have hadd0 : ∀ x y, x ∈ S.carrier → y ∈ S.carrier → ALGSTR_0.add S.toAddMagma x y = (∅ : TarskiSet.{u}) := by
    intro x y hx hy
    exact FUNCOP_1.th7 ((ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hx, hy, rfl⟩)
  have hsmul0 : ∀ a x, XREAL_0.isReal a → x ∈ S.carrier → RLVECT_1.smul S.toRLSStruct a x = (∅ : TarskiSet.{u}) := by
    intro a x ha hx
    exact FUNCOP_1.th7 ((ZFMISC_1.def2 _ _ _).mpr ⟨a, x, ha, hx, rfl⟩)
  have hnorm0 : ∀ x, x ∈ S.carrier → NORMSP_0.norm S.toNStr x = (∅ : TarskiSet.{u}) :=
    fun x hx => FUNCOP_1.th7 hx
  refine ⟨S, ⟨h1ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [hadd0 x y (elem_mem h1ne hx) (elem_mem h1ne hy), hadd0 y x (elem_mem h1ne hy) (elem_mem h1ne hx)]
  · intro x y z hx hy hz
    have hx' := elem_mem h1ne hx; have hy' := elem_mem h1ne hy; have hz' := elem_mem h1ne hz
    rw [hadd0 x y hx' hy', hadd0 y z hy' hz', hadd0 _ z h01 hz', hadd0 x _ hx' h01]
  · intro x hx
    have hx' := elem_mem h1ne hx
    change ALGSTR_0.add S.toAddMagma x ∅ = x; rw [hadd0 x ∅ hx' h01, h_eq0 x hx']
  · intro x hx
    exact ⟨∅, mem_elem h01, hadd0 x _ (elem_mem h1ne hx) h01⟩
  · intro a x y ha hx hy
    have hx' := elem_mem h1ne hx; have hy' := elem_mem h1ne hy
    rw [hadd0 x y hx' hy', hsmul0 a _ ha h01, hsmul0 a x ha hx', hsmul0 a y ha hy', hadd0 _ _ h01 h01]
  · intro a b x ha hb hx
    have hx' := elem_mem h1ne hx
    rw [hsmul0 _ x (XREAL_0.add_isReal ha hb) hx', hsmul0 a x ha hx', hsmul0 b x hb hx', hadd0 _ _ h01 h01]
  · intro a b x ha hb hx
    have hx' := elem_mem h1ne hx
    rw [hsmul0 _ x (XREAL_0.mul_isReal ha hb) hx', hsmul0 b x hb hx', hsmul0 a _ ha h01]
  · intro x hx
    have hx' := elem_mem h1ne hx
    rw [hsmul0 _ x one_isReal hx', h_eq0 x hx']
  · exact hnorm0 _ h01
  · intro x hx _; exact h_eq0 x hx
  · intro x y a hx hy ha
    rw [hsmul0 a x ha hx, hnorm0 _ h01, hnorm0 x hx, hnorm0 y hy, hadd0 x y hx hy, hnorm0 _ h01,
        mul_zero_r (cabs_isReal a), add_zero_r zero_isReal]
    exact ⟨rfl, XXREAL_0.le_refl (real_isExtReal zero_isReal)⟩

/-- Mizar `NORMSP_1:1`: `||.0.X.|| = 0`. -/
theorem th1 {X : NORMSTR.{u}} (hX : isRealNormSpace X) :
    NORMSP_0.norm X.toNStr (STRUCT_0.zero X.toZeroStr) = (∅ : TarskiSet.{u}) :=
  hX.2.1

/-- Mizar `NORMSP_1:2`: `||.-x.|| = ||.x.||`. -/
theorem th2 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.neg X.toAddLoopStr x) = NORMSP_0.norm X.toNStr x := by
  have hm1r : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) := XREAL_0.neg_isReal one_isReal
  have hneg : ALGSTR_0.neg X.toAddLoopStr x = RLVECT_1.smul X.toRLSStruct (-ᶜ FUNCT_3.one) x :=
    RLVECT_1.th16 hX.1 (mem_elem hx)
  rw [hneg, (hX.2.2.2 x x (-ᶜ FUNCT_3.one) hx hx hm1r).1,
      COMPLEX1.th52 one_isComplex,
      COMPLEX1.th43 one_isReal XREAL_0.lm8,
      mul_one_l (norm_r hx)]

/-- Mizar `NORMSP_1:3`: `||.x - y.|| ≤ ||.x.|| + ||.y.||`. -/
theorem th3 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) ≤ᵉ
      (NORMSP_0.norm X.toNStr x +ᶜ NORMSP_0.norm X.toNStr y) := by
  change NORMSP_0.norm X.toNStr (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y)) ≤ᵉ _
  have h := (hX.2.2.2 x (ALGSTR_0.neg X.toAddLoopStr y) (∅ : TarskiSet.{u}) hx (neg_mem hX.1 hy) zero_isReal).2
  rwa [th2 hX hy] at h

/-- Mizar `NORMSP_1:4`: `0 ≤ ||.x.||`. -/
theorem th4 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    (∅ : TarskiSet.{u}) ≤ᵉ NORMSP_0.norm X.toNStr x := by
  have hsub0 : ALGSTR_0.sub X.toAddLoopStr x x = STRUCT_0.zero X.toZeroStr :=
    (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hx)).1
  have htri : (∅ : TarskiSet.{u}) ≤ᵉ (NORMSP_0.norm X.toNStr x +ᶜ NORMSP_0.norm X.toNStr x) := by
    have h := th3 hX hx hx
    rwa [hsub0, th1 hX] at h
  have hnx := norm_r hx
  apply Classical.byContradiction; intro hnot
  have hle0 : NORMSP_0.norm X.toNStr x ≤ᵉ (∅ : TarskiSet.{u}) :=
    (XXREAL_0.le_connected (real_isExtReal zero_isReal) (real_isExtReal hnx)).resolve_left hnot
  have hlt : NORMSP_0.norm X.toNStr x <ᵉ (∅ : TarskiSet.{u}) :=
    ⟨hle0, fun heq => hnot (heq.symm ▸ XXREAL_0.le_refl (real_isExtReal zero_isReal))⟩
  have hsumlt : (NORMSP_0.norm X.toNStr x +ᶜ NORMSP_0.norm X.toNStr x) <ᵉ (∅ : TarskiSet.{u}) := by
    have h := XREAL_1.th8 hnx zero_isReal hnx zero_isReal hlt hlt.1
    rwa [add_zero_r zero_isReal] at h
  exact (lt_of_le_of_lt_r zero_isReal (XREAL_0.add_isReal hnx hnx) zero_isReal htri hsumlt).2 rfl

/-- Mizar `NORMSP_1:5`: `||.a * x + b * y.|| ≤ |a| * ||.x.|| + |b| * ||.y.||`. -/
theorem th5 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y a b : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.add X.toAddMagma (RLVECT_1.smul X.toRLSStruct a x)
        (RLVECT_1.smul X.toRLSStruct b y)) ≤ᵉ
      ((COMPLEX1.cabs a *ᶜ NORMSP_0.norm X.toNStr x) +ᶜ
       (COMPLEX1.cabs b *ᶜ NORMSP_0.norm X.toNStr y)) := by
  have h := (hX.2.2.2 (RLVECT_1.smul X.toRLSStruct a x) (RLVECT_1.smul X.toRLSStruct b y)
    (∅ : TarskiSet.{u}) (smul_mem hX.1 ha hx) (smul_mem hX.1 hb hy) zero_isReal).2
  rwa [(hX.2.2.2 x x a hx hx ha).1, (hX.2.2.2 y y b hy hy hb).1] at h

/-- Mizar `NORMSP_1:6`: `||.x - y.|| = 0 ↔ x = y`. -/
theorem th6 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) = (∅ : TarskiSet.{u}) ↔ x = y := by
  constructor
  · intro h0
    have hsub0 : ALGSTR_0.sub X.toAddLoopStr x y = STRUCT_0.zero X.toZeroStr :=
      hX.2.2.1 _ (sub_mem hX.1 hx hy) h0
    exact RLVECT_1.th21 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hx) (mem_elem hy) hsub0
  · rintro rfl
    change NORMSP_0.norm X.toNStr (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr x)) = ∅; rw [(RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hx)).1, th1 hX]

/-- Mizar `NORMSP_1:7`: `||.x - y.|| = ||.y - x.||`. -/
theorem th7 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) =
      NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr y x) := by
  have hneg : ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr x y) =
      ALGSTR_0.sub X.toAddLoopStr y x :=
    RLVECT_1.th33 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hx) (mem_elem hy)
  rw [← hneg, th2 hX (sub_mem hX.1 hx hy)]

/-- Mizar `NORMSP_1:8`: `||.x.|| - ||.y.|| ≤ ||.x - y.||`. -/
theorem th8 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    (NORMSP_0.norm X.toNStr x -ᶜ NORMSP_0.norm X.toNStr y) ≤ᵉ
      NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) := by
  have hxeq : x = ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x y) y := by
    change x = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y)) y
    rw [hX.1.2.2.1 x _ y (mem_elem hx) (ALGSTR_0.neg_isElement X.toAddLoopStr y) (mem_elem hy),
        (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hy)).2,
        hX.1.2.2.2.1 x (mem_elem hx)]
  have htri : NORMSP_0.norm X.toNStr x ≤ᵉ
      (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) +ᶜ NORMSP_0.norm X.toNStr y) := by
    have h := (hX.2.2.2 (ALGSTR_0.sub X.toAddLoopStr x y) y (∅ : TarskiSet.{u})
      (sub_mem hX.1 hx hy) hy zero_isReal).2
    rwa [← hxeq] at h
  have hnx := norm_r hx
  have hny := norm_r hy
  have hnxy := norm_r (sub_mem hX.1 hx hy)
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hnxy) (XREAL_0.real_isComplex hny)] at htri
  exact (XREAL_1.th20 hnx hny hnxy).mp htri

/-- Mizar `NORMSP_1:9`: `| ||.x.|| - ||.y.|| | ≤ ||.x - y.||`. -/
theorem th9 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    COMPLEX1.cabs (NORMSP_0.norm X.toNStr x -ᶜ NORMSP_0.norm X.toNStr y) ≤ᵉ
      NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) := by
  have hnx := norm_r hx
  have hny := norm_r hy
  have hnxy := norm_r (sub_mem hX.1 hx hy)
  have h1 := th8 hX hx hy
  have h2 : (-ᶜ NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y)) ≤ᵉ
      (NORMSP_0.norm X.toNStr x -ᶜ NORMSP_0.norm X.toNStr y) := by
    have h2' := th8 hX hy hx
    rw [← th7 hX hx hy] at h2'
    have hneg := (XREAL_1.th24 (XREAL_0.sub_isReal hny hnx) hnxy).mp h2'
    have hsubneg : -ᶜ (NORMSP_0.norm X.toNStr y -ᶜ NORMSP_0.norm X.toNStr x) =
        NORMSP_0.norm X.toNStr x -ᶜ NORMSP_0.norm X.toNStr y :=
      XCMPLX_1.th142 (XREAL_0.real_isComplex hny) (XREAL_0.real_isComplex hnx)
    rwa [hsubneg] at hneg
  exact (ABSVALUE.th5 (XREAL_0.sub_isReal hnx hny) hnxy).mp ⟨h2, h1⟩

/-- Mizar `NORMSP_1:10`: `||.x - z.|| ≤ ||.x - y.|| + ||.y - z.||`. -/
theorem th10 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y z : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x z) ≤ᵉ
      (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) +ᶜ
       NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr y z)) := by
  have heq : ALGSTR_0.sub X.toAddLoopStr x z =
      ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr y z) := by
    have hye := mem_elem hy; have hxe := mem_elem hx
    have hnze := ALGSTR_0.neg_isElement X.toAddLoopStr z
    have hnye := ALGSTR_0.neg_isElement X.toAddLoopStr y
    change ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr z) =
      ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y))
        (ALGSTR_0.add X.toAddMagma y (ALGSTR_0.neg X.toAddLoopStr z))
    rw [hX.1.2.2.1 x _ _ hxe hnye (ALGSTR_0.add_isElement X.toAddMagma hye hnze),
        ← hX.1.2.2.1 _ y _ hnye hye hnze,
        (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hye).2,
        (RLVECT_1.th4 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hnze).2]
  rw [heq]
  exact (hX.2.2.2 _ _ (∅ : TarskiSet.{u}) (sub_mem hX.1 hx hy) (sub_mem hX.1 hy hz) zero_isReal).2

/-- Mizar `NORMSP_1:11`: `x ≠ y → ||.x - y.|| ≠ 0`. -/
theorem th11 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {x y : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hne : x ≠ y) :
    NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr x y) ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hne ((th6 hX hx hy).mp h0)

-- ============================================================================
-- Section 2: Sequences in 1-sorted, AddLoopStr, RLSStruct (Th12 - Th18 & Def2 - Def5)
-- ============================================================================

/-- Sequence of elements of `X`: `FUNCT_2.isFunctionOf S NAT X.carrier`. -/
def isSequenceOf (S : TarskiSet.{u}) (X : STRUCT_0.OneSorted.{u}) : Prop :=
  FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier

theorem seq_apply_mem {X : STRUCT_0.OneSorted.{u}} {S n : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hS : isSequenceOf S X) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply S n ∈ X.carrier := by
  have hdom : RELAT_1.dom S = NUMBERS.NAT := hS.2.1 hX
  have hrng : FUNCT_1.apply S n ∈ RELAT_1.rng S := FUNCT_1.th3 hS.1.1.2 (hdom.symm ▸ hn)
  rcases (RELAT_1.rng_iff S _).mp hrng with ⟨a, ha⟩
  rcases (ZFMISC_1.def2 _ _ _).mp (hS.1.2 _ ha) with ⟨a', b', _, hb', hpair⟩
  exact (XTUPLE_0.th1 hpair).2 ▸ hb'

/-- Mizar `NORMSP_1:12`: characterization of `sequence of X`. -/
theorem th12 {X : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_1.isFunction f) :
    isSequenceOf f X ↔
      RELAT_1.dom f = NUMBERS.NAT ∧ ∀ d, d ∈ NUMBERS.NAT → FUNCT_1.apply f d ∈ X.carrier := by
  constructor
  · intro hS
    exact ⟨hS.2.1 hX, fun d hd => seq_apply_mem hX hS hd⟩
  · rintro ⟨hdom, hall⟩
    have hrng : RELAT_1.rng f ⊆ X.carrier := by
      intro y hy
      rcases (FUNCT_1.def3 hf.2).mp hy with ⟨d, hd, rfl⟩
      exact hall d (hdom ▸ hd)
    have hrel : RELSET_1.isRelationOf f NUMBERS.NAT X.carrier :=
      RELSET_1.th4 hf.1 (fun _ hx => hdom ▸ hx) hrng
    exact ⟨⟨hf, hrel⟩, fun _ => hdom, fun h => absurd h hX⟩

/-- Mizar `NORMSP_1:13`: for any `x ∈ X`, there exists a sequence `S` of `X` with `rng S = {x}`. -/
theorem th13 {X : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    ∃ S, isSequenceOf S X ∧ RELAT_1.rng S = TARSKI.singleton x := by
  refine ⟨FUNCOP_1.mapsTo NUMBERS.NAT x, FUNCOP_1.th46 hx, FUNCOP_1.th8 nat_nonempty⟩

/-- Mizar `NORMSP_1:14`: a constant sequence has singleton range. -/
theorem th14 {X : STRUCT_0.OneSorted.{u}} {S : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hS : isSequenceOf S X)
    (hconst : ∃ x, x ∈ X.carrier ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n = x) :
    ∃ x, x ∈ X.carrier ∧ RELAT_1.rng S = TARSKI.singleton x := by
  rcases hconst with ⟨x, hx, hall⟩
  refine ⟨x, hx, TARSKI.extensionality (fun y => ?_)⟩
  rw [FUNCT_1.def3 hS.1.1.2, TARSKI.def1, hS.2.1 hX]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact hall n hn
  · intro hy; exact ⟨∅, ORDINAL1.empty_isNatural, hy.trans (hall ∅ ORDINAL1.empty_isNatural).symm⟩

/-- Mizar `NORMSP_1:15`: if `rng S = {x}`, then `S.n = S.(n + 1)` for all `n ∈ NAT`. -/
theorem th15 {X : STRUCT_0.OneSorted.{u}} {S : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hS : isSequenceOf S X)
    (hsing : ∃ x, x ∈ X.carrier ∧ RELAT_1.rng S = TARSKI.singleton x) :
    ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n = FUNCT_1.apply S (n +ᶜ FUNCT_3.one) := by
  rcases hsing with ⟨x, _, hrng⟩
  intro n hn
  have hdom : RELAT_1.dom S = NUMBERS.NAT := hS.2.1 hX
  have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := NAT_1.add_mem_NAT hn one_isNatural
  have h1 : FUNCT_1.apply S n = x := (TARSKI.def1 x _).mp (hrng ▸ FUNCT_1.th3 hS.1.1.2 (hdom.symm ▸ hn))
  have h2 : FUNCT_1.apply S (n +ᶜ FUNCT_3.one) = x := (TARSKI.def1 x _).mp (hrng ▸ FUNCT_1.th3 hS.1.1.2 (hdom.symm ▸ hn1))
  exact h1.trans h2.symm

/-- Mizar `NORMSP_1:16`: if `∀ n, S.n = S.(n + 1)`, then `∀ n k, S.n = S.(n + k)`. -/
theorem th16 {S : TarskiSet.{u}}
    (hstep : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n = FUNCT_1.apply S (n +ᶜ FUNCT_3.one)) :
    ∀ n k, n ∈ NUMBERS.NAT → k ∈ NUMBERS.NAT → FUNCT_1.apply S n = FUNCT_1.apply S (n +ᶜ k) := by
  intro n k hn hk
  refine NAT_1.sch_NatInd (fun m => FUNCT_1.apply S n = FUNCT_1.apply S (n +ᶜ m)) ?_ ?_ k hk
  · rw [add_zero_r (nat_isReal hn)]
  · intro m hm ih
    have hnm : (n +ᶜ m) ∈ NUMBERS.NAT := NAT_1.add_mem_NAT hn hm
    rw [ih, hstep (n +ᶜ m) hnm,
        ← XCMPLX_1.th1 (XREAL_0.real_isComplex (nat_isReal hn))
          (XREAL_0.real_isComplex (nat_isReal hm)) one_isComplex]

/-- Mizar `NORMSP_1:17`: if `∀ n k, S.n = S.(n + k)`, then `∀ n m, S.n = S.m`. -/
theorem th17 {S : TarskiSet.{u}}
    (hadd : ∀ n k, n ∈ NUMBERS.NAT → k ∈ NUMBERS.NAT → FUNCT_1.apply S n = FUNCT_1.apply S (n +ᶜ k)) :
    ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → FUNCT_1.apply S n = FUNCT_1.apply S m := by
  intro n m hn hm
  have h1 := hadd ∅ n ORDINAL1.empty_isNatural hn
  have h2 := hadd ∅ m ORDINAL1.empty_isNatural hm
  rw [add_zero_l (nat_isReal hn)] at h1
  rw [add_zero_l (nat_isReal hm)] at h2
  exact h1.symm.trans h2

/-- Mizar `NORMSP_1:18`: if `∀ n m, S.n = S.m`, then `∃ x ∈ X, ∀ n, S.n = x`. -/
theorem th18 {X : STRUCT_0.OneSorted.{u}} {S : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hS : isSequenceOf S X)
    (heq : ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → FUNCT_1.apply S n = FUNCT_1.apply S m) :
    ∃ x, x ∈ X.carrier ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n = x :=
  ⟨FUNCT_1.apply S ∅, seq_apply_mem hX hS ORDINAL1.empty_isNatural,
   fun n hn => heq n ∅ hn ORDINAL1.empty_isNatural⟩

/-- Mizar `NORMSP_1:def 2`: pointwise sum `S1 + S2` of sequences in an `AddLoopStr`. -/
noncomputable def seqAdd {X : ALGSTR_0.AddLoopStr.{u}} (_hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S1 S2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n)))

theorem seqAdd_apply {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S1 S2 : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (seqAdd hX S1 S2) n =
      ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n)))).2.2 n hn

theorem seqAdd_isSequenceOf {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S1 S2 : TarskiSet.{u}} (h1 : isSequenceOf S1 X.toOneSorted) (h2 : isSequenceOf S2 X.toOneSorted) :
    isSequenceOf (seqAdd hX S1 S2) X.toOneSorted := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n)))
  exact (th12 hX hspec.1).mpr ⟨hspec.2.1, fun n hn => by
    rw [hspec.2.2 n hn]
    exact elem_mem hX (ALGSTR_0.add_isElement X.toAddMagma
      (mem_elem (seq_apply_mem hX h1 hn)) (mem_elem (seq_apply_mem hX h2 hn)))⟩

/-- Mizar `NORMSP_1:def 3`: pointwise difference `S1 - S2` of sequences in an `AddLoopStr`. -/
noncomputable def seqSub {X : ALGSTR_0.AddLoopStr.{u}} (_hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S1 S2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.sub X (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n)))

theorem seqSub_apply {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S1 S2 : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (seqSub hX S1 S2) n =
      ALGSTR_0.sub X (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.sub X (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n)))).2.2 n hn

theorem seqSub_isSequenceOf {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S1 S2 : TarskiSet.{u}} (h1 : isSequenceOf S1 X.toOneSorted) (_h2 : isSequenceOf S2 X.toOneSorted) :
    isSequenceOf (seqSub hX S1 S2) X.toOneSorted := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.sub X (FUNCT_1.apply S1 n) (FUNCT_1.apply S2 n)))
  exact (th12 hX hspec.1).mpr ⟨hspec.2.1, fun n hn => by
    rw [hspec.2.2 n hn]
    exact elem_mem hX (ALGSTR_0.add_isElement X.toAddMagma
      (mem_elem (seq_apply_mem hX h1 hn)) (ALGSTR_0.neg_isElement X (FUNCT_1.apply S2 n)))⟩

/-- Mizar `NORMSP_1:def 4`: shifted sequence `S - x`. -/
noncomputable def seqSubPt {X : ALGSTR_0.AddLoopStr.{u}} (_hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => ALGSTR_0.sub X (FUNCT_1.apply S n) x))

theorem seqSubPt_apply {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S x : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (seqSubPt hX S x) n = ALGSTR_0.sub X (FUNCT_1.apply S n) x :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.sub X (FUNCT_1.apply S n) x))).2.2 n hn

theorem seqSubPt_isSequenceOf {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : isSequenceOf S X.toOneSorted) :
    isSequenceOf (seqSubPt hX S x) X.toOneSorted := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.sub X (FUNCT_1.apply S n) x))
  exact (th12 hX hspec.1).mpr ⟨hspec.2.1, fun n hn => by
    rw [hspec.2.2 n hn]
    exact elem_mem hX (ALGSTR_0.add_isElement X.toAddMagma
      (mem_elem (seq_apply_mem hX hS hn)) (ALGSTR_0.neg_isElement X x))⟩

/-- Mizar `NORMSP_1:def 5`: scalar multiple `a * S` of a sequence in an `RLSStruct`. -/
noncomputable def seqSmul {X : RLVECT_1.RLSStruct.{u}} (_hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (a S : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => RLVECT_1.smul X a (FUNCT_1.apply S n)))

theorem seqSmul_apply {X : RLVECT_1.RLSStruct.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (a S : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (seqSmul hX a S) n = RLVECT_1.smul X a (FUNCT_1.apply S n) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => RLVECT_1.smul X a (FUNCT_1.apply S n)))).2.2 n hn

theorem seqSmul_isSequenceOf {X : RLVECT_1.RLSStruct.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {a S : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hS : isSequenceOf S X.toOneSorted) :
    isSequenceOf (seqSmul hX a S) X.toOneSorted := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => RLVECT_1.smul X a (FUNCT_1.apply S n)))
  exact (th12 hX hspec.1).mpr ⟨hspec.2.1, fun n hn => by
    rw [hspec.2.2 n hn]
    exact elem_mem hX (RLVECT_1.smul_isElement X ha (mem_elem (seq_apply_mem hX hS hn)))⟩

-- ============================================================================
-- Section 3: Convergence and Limits in RealNormSpace (Def6 - Def7 & Th19 - Th28)
-- ============================================================================

/-- Mizar `NORMSP_1:def 6`: `S is convergent` in a `NORMSTR`. -/
def isConvergent (X : NORMSTR.{u}) (S : TarskiSet.{u}) : Prop :=
  ∃ g, g ∈ X.carrier ∧
    ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
        NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g) <ᵉ r

private theorem nat_max {m1 m2 : TarskiSet.{u}} (h1 : m1 ∈ NUMBERS.NAT) (h2 : m2 ∈ NUMBERS.NAT) :
    ∃ m, m ∈ NUMBERS.NAT ∧ m1 ≤ᵉ m ∧ m2 ≤ᵉ m := by
  rcases XXREAL_0.le_connected (real_isExtReal (nat_isReal h1)) (real_isExtReal (nat_isReal h2)) with h12 | h21
  · exact ⟨m2, h2, h12, XXREAL_0.le_refl (real_isExtReal (nat_isReal h2))⟩
  · exact ⟨m1, h1, XXREAL_0.le_refl (real_isExtReal (nat_isReal h1)), h21⟩

/-- Helper: limit uniqueness in a `RealNormSpace`. -/
theorem lim_unique {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S g1 g2 : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (hg1 : g1 ∈ X.carrier) (hg2 : g2 ∈ X.carrier)
    (h1 : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
        NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g1) <ᵉ r)
    (h2 : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
        NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g2) <ᵉ r) :
    g1 = g2 := by
  apply Classical.byContradiction; intro hne
  let d := NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr g1 g2)
  have hd_r : XREAL_0.isReal d := norm_r (sub_mem hX.1 hg1 hg2)
  have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := ⟨th4 hX (sub_mem hX.1 hg1 hg2), (th11 hX hg1 hg2 hne).symm⟩
  let r := d /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
  have hr_r : XREAL_0.isReal r := XREAL_0.div_isReal hd_r two_isReal
  have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r := half_pos hd_r hd_pos
  rcases h1 r hr_r hr_pos with ⟨m1, hm1, hbound1⟩
  rcases h2 r hr_r hr_pos with ⟨m2, hm2, hbound2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  have hsm := seq_apply_mem hX.1.1 hS hm
  have hb1 := hbound1 m hm hm1m
  have hb2 := hbound2 m hm hm2m
  rw [th7 hX hsm hg1] at hb1
  have htri := th10 hX hg1 hsm hg2
  have hsum : (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr g1 (FUNCT_1.apply S m)) +ᶜ
               NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S m) g2)) <ᵉ d := by
    have h := XREAL_1.th8 (norm_r (sub_mem hX.1 hg1 hsm)) hr_r
      (norm_r (sub_mem hX.1 hsm hg2)) hr_r hb1 hb2.1
    rwa [half_add_half hd_r] at h
  exact (lt_of_le_of_lt_r hd_r
    (XREAL_0.add_isReal (norm_r (sub_mem hX.1 hg1 hsm))
      (norm_r (sub_mem hX.1 hsm hg2)))
    hd_r htri hsum).2 rfl

/-- Mizar `NORMSP_1:def 7`: limit `lim S` of a convergent sequence `S` in `X`. -/
noncomputable def lim (X : NORMSTR.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : isConvergent X S then Classical.choose h else STRUCT_0.zero X.toZeroStr

theorem lim_mem {X : NORMSTR.{u}} (_hX : isRealNormSpace X) {S : TarskiSet.{u}}
    (hc : isConvergent X S) : lim X S ∈ X.carrier := by
  unfold lim; rw [dite_eq_left hc]; exact (Classical.choose_spec hc).1

theorem lim_spec {X : NORMSTR.{u}} {S : TarskiSet.{u}} (hc : isConvergent X S) :
    ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
        NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) (lim X S)) <ᵉ r := by
  unfold lim; rw [dite_eq_left hc]; exact (Classical.choose_spec hc).2

theorem lim_eq_of_spec {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S g : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (hc : isConvergent X S) (hg : g ∈ X.carrier)
    (hspec : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
        NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g) <ᵉ r) :
    lim X S = g :=
  lim_unique hX hS (lim_mem hX hc) hg (lim_spec hc) hspec

/-- Helper: `(x1 + x2) - (g1 + g2) = (x1 - g1) + (x2 - g2)`. -/
private theorem sub_add_eq {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {x1 x2 g1 g2 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hx2 : x2 ∈ X.carrier) (hg1 : g1 ∈ X.carrier) (hg2 : g2 ∈ X.carrier) :
    ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.add X.toAddMagma x1 x2) (ALGSTR_0.add X.toAddMagma g1 g2) =
      ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x1 g1) (ALGSTR_0.sub X.toAddLoopStr x2 g2) := by
  have hx1e := mem_elem hx1; have hx2e := mem_elem hx2
  have hg1e := mem_elem hg1; have hg2e := mem_elem hg2
  have hng1 := ALGSTR_0.neg_isElement X.toAddLoopStr g1
  have hng2 := ALGSTR_0.neg_isElement X.toAddLoopStr g2
  have hnegadd := RLVECT_1.th31 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 hg1e hg2e
  change ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x1 x2)
      (ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.add X.toAddMagma g1 g2)) =
    ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x1 (ALGSTR_0.neg X.toAddLoopStr g1))
      (ALGSTR_0.add X.toAddMagma x2 (ALGSTR_0.neg X.toAddLoopStr g2))
  rw [hnegadd]
  change ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x1 x2)
      (ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr g1) (ALGSTR_0.neg X.toAddLoopStr g2)) = _
  rw [hX.2.2.1 x1 x2 _ hx1e hx2e (ALGSTR_0.add_isElement X.toAddMagma hng1 hng2),
      ← hX.2.2.1 x2 _ _ hx2e hng1 hng2,
      hX.2.1 x2 _ hx2e hng1,
      hX.2.2.1 _ x2 _ hng1 hx2e hng2,
      ← hX.2.2.1 x1 _ _ hx1e hng1 (ALGSTR_0.add_isElement X.toAddMagma hx2e hng2)]

/-- Helper: `(x1 - x2) - (g1 - g2) = (x1 - g1) - (x2 - g2)`. -/
private theorem sub_sub_eq {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {x1 x2 g1 g2 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hx2 : x2 ∈ X.carrier) (hg1 : g1 ∈ X.carrier) (hg2 : g2 ∈ X.carrier) :
    ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr x1 x2) (ALGSTR_0.sub X.toAddLoopStr g1 g2) =
      ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr x1 g1) (ALGSTR_0.sub X.toAddLoopStr x2 g2) := by
  have h1 := sub_add_eq hX hx1 (neg_mem hX hx2) hg1 (neg_mem hX hg2)
  have h2 : ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x2) (ALGSTR_0.neg X.toAddLoopStr g2) =
      ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr x2 g2) := by
    rw [RLVECT_1.th33 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 (mem_elem hx2) (mem_elem hg2)]
    change ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr x2)
        (ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr g2)) =
      ALGSTR_0.add X.toAddMagma g2 (ALGSTR_0.neg X.toAddLoopStr x2)
    rw [RLVECT_1.th17 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 (mem_elem hg2),
        hX.2.1 _ g2 (ALGSTR_0.neg_isElement X.toAddLoopStr x2) (mem_elem hg2)]
  exact h1.trans (congrArg (ALGSTR_0.add X.toAddMagma _) h2)

/-- Mizar `NORMSP_1:19`: `S1 is convergent ∧ S2 is convergent → S1 + S2 is convergent`. -/
theorem th19 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S1 S2 : TarskiSet.{u}}
    (hS1 : isSequenceOf S1 X.toOneSorted) (hS2 : isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    isConvergent X (seqAdd hX.1.1 S1 S2) := by
  rcases hc1 with ⟨g1, hg1, hb1⟩
  rcases hc2 with ⟨g2, hg2, hb2⟩
  refine ⟨ALGSTR_0.add X.toAddMagma g1 g2, add_mem hX.1 hg1 hg2, fun r hr hr0 => ?_⟩
  let r2 := r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
  have hr2_r : XREAL_0.isReal r2 := XREAL_0.div_isReal hr two_isReal
  have hr2_pos : (∅ : TarskiSet.{u}) <ᵉ r2 := half_pos hr hr0
  rcases hb1 r2 hr2_r hr2_pos with ⟨m1, hm1, h1⟩
  rcases hb2 r2 hr2_r hr2_pos with ⟨m2, hm2, h2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [seqAdd_apply hX.1.1 S1 S2 hn]
  have hs1n := seq_apply_mem hX.1.1 hS1 hn
  have hs2n := seq_apply_mem hX.1.1 hS2 hn
  rw [sub_add_eq hX.1 hs1n hs2n hg1 hg2]
  have htri := (hX.2.2.2 _ _ (∅ : TarskiSet.{u}) (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2) zero_isReal).2
  have hn1 := h1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hn2 := h2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hsum : (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S1 n) g1) +ᶜ
               NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S2 n) g2)) <ᵉ r := by
    have h := XREAL_1.th8 (norm_r (sub_mem hX.1 hs1n hg1)) hr2_r
      (norm_r (sub_mem hX.1 hs2n hg2)) hr2_r hn1 hn2.1
    rwa [half_add_half hr] at h
  exact lt_of_le_of_lt_r
    (norm_r (add_mem hX.1 (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2)))
    (XREAL_0.add_isReal (norm_r (sub_mem hX.1 hs1n hg1))
      (norm_r (sub_mem hX.1 hs2n hg2)))
    hr htri hsum

/-- Mizar `NORMSP_1:20`: `S1 is convergent ∧ S2 is convergent → S1 - S2 is convergent`. -/
theorem th20 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S1 S2 : TarskiSet.{u}}
    (hS1 : isSequenceOf S1 X.toOneSorted) (hS2 : isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    isConvergent X (seqSub hX.1.1 S1 S2) := by
  rcases hc1 with ⟨g1, hg1, hb1⟩
  rcases hc2 with ⟨g2, hg2, hb2⟩
  refine ⟨ALGSTR_0.sub X.toAddLoopStr g1 g2, sub_mem hX.1 hg1 hg2, fun r hr hr0 => ?_⟩
  let r2 := r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
  have hr2_r : XREAL_0.isReal r2 := XREAL_0.div_isReal hr two_isReal
  have hr2_pos : (∅ : TarskiSet.{u}) <ᵉ r2 := half_pos hr hr0
  rcases hb1 r2 hr2_r hr2_pos with ⟨m1, hm1, h1⟩
  rcases hb2 r2 hr2_r hr2_pos with ⟨m2, hm2, h2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [seqSub_apply hX.1.1 S1 S2 hn]
  have hs1n := seq_apply_mem hX.1.1 hS1 hn
  have hs2n := seq_apply_mem hX.1.1 hS2 hn
  rw [sub_sub_eq hX.1 hs1n hs2n hg1 hg2]
  have htri := th3 hX (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2)
  have hn1 := h1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hn2 := h2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hsum : (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S1 n) g1) +ᶜ
               NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S2 n) g2)) <ᵉ r := by
    have h := XREAL_1.th8 (norm_r (sub_mem hX.1 hs1n hg1)) hr2_r
      (norm_r (sub_mem hX.1 hs2n hg2)) hr2_r hn1 hn2.1
    rwa [half_add_half hr] at h
  exact lt_of_le_of_lt_r
    (norm_r (sub_mem hX.1 (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2)))
    (XREAL_0.add_isReal (norm_r (sub_mem hX.1 hs1n hg1))
      (norm_r (sub_mem hX.1 hs2n hg2)))
    hr htri hsum

/-- Mizar `NORMSP_1:21`: `S is convergent → S - x is convergent`. -/
theorem th21 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S x : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (hx : x ∈ X.carrier) (hc : isConvergent X S) :
    isConvergent X (seqSubPt hX.1.1 S x) := by
  rcases hc with ⟨g, hg, hb⟩
  refine ⟨ALGSTR_0.sub X.toAddLoopStr g x, sub_mem hX.1 hg hx, fun r hr hr0 => ?_⟩
  rcases hb r hr hr0 with ⟨m, hm, h1⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [seqSubPt_apply hX.1.1 S x hn]
  have hsn := seq_apply_mem hX.1.1 hS hn
  have hxx : ALGSTR_0.sub X.toAddLoopStr x x = STRUCT_0.zero X.toZeroStr := (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hx)).1
  rw [sub_sub_eq hX.1 hsn hx hg hx, hxx]
  have hsub0 : ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g)
      (STRUCT_0.zero X.toZeroStr) = ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g :=
    RLVECT_1.th13 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem (sub_mem hX.1 hsn hg))
  rw [hsub0]
  exact h1 n hn hmn

/-- Mizar `NORMSP_1:22`: `S is convergent → a * S is convergent`. -/
theorem th22 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S a : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (ha : XREAL_0.isReal a) (hc : isConvergent X S) :
    isConvergent X (seqSmul hX.1.1 a S) := by
  rcases hc with ⟨g, hg, hb⟩
  refine ⟨RLVECT_1.smul X.toRLSStruct a g, smul_mem hX.1 ha hg, fun r hr hr0 => ?_⟩
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · refine ⟨∅, ORDINAL1.empty_isNatural, fun n hn _ => ?_⟩
    rw [seqSmul_apply hX.1.1 a S hn, ha0]
    have hsn := seq_apply_mem hX.1.1 hS hn
    have h00 : ALGSTR_0.sub X.toAddLoopStr (STRUCT_0.zero X.toZeroStr) (STRUCT_0.zero X.toZeroStr) = STRUCT_0.zero X.toZeroStr :=
      (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem (zero_mem hX.1))).1
    rw [RLVECT_1.th10 hX.1 zero_isReal (mem_elem hsn) (Or.inl rfl),
        RLVECT_1.th10 hX.1 zero_isReal (mem_elem hg) (Or.inl rfl), h00, th1 hX]
    exact hr0
  · have habs_r : XREAL_0.isReal (COMPLEX1.cabs a) := cabs_isReal a
    have habs_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs a :=
      (COMPLEX1.th47 (XREAL_0.real_isComplex ha)).mp ha0
    let ra := r /ᶜ COMPLEX1.cabs a
    have hra_r : XREAL_0.isReal ra := XREAL_0.div_isReal hr habs_r
    have hra_pos : (∅ : TarskiSet.{u}) <ᵉ ra := XREAL_1.th139 hr habs_r hr0 habs_pos
    rcases hb ra hra_r hra_pos with ⟨m, hm, h1⟩
    refine ⟨m, hm, fun n hn hmn => ?_⟩
    rw [seqSmul_apply hX.1.1 a S hn]
    have hsn := seq_apply_mem hX.1.1 hS hn
    have hdist : ALGSTR_0.sub X.toAddLoopStr (RLVECT_1.smul X.toRLSStruct a (FUNCT_1.apply S n))
        (RLVECT_1.smul X.toRLSStruct a g) =
        RLVECT_1.smul X.toRLSStruct a (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) g) :=
      (RLVECT_1.th34 hX.1 ha (mem_elem hsn) (mem_elem hg)).symm
    rw [hdist, (hX.2.2.2 _ _ a (sub_mem hX.1 hsn hg) (sub_mem hX.1 hsn hg) ha).1]
    have hlt := XREAL_1.th68 (norm_r (sub_mem hX.1 hsn hg)) hra_r habs_r
      habs_pos (h1 n hn hmn)
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (norm_r (sub_mem hX.1 hsn hg)))
          (XREAL_0.real_isComplex habs_r),
        XCMPLX_1.th87 (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex habs_r) habs_pos.2.symm] at hlt
    exact hlt

/-- Mizar `NORMSP_1:23`: `S is convergent → ||.S.|| is convergent`. -/
theorem th23 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (hc : isConvergent X S) :
    COMSEQ_2.isConvergent (NORMSP_0.normFun X.toNStr S) := by
  rcases hc with ⟨g, hg, hb⟩
  have hRS : SEQ_1.isRealSequence (NORMSP_0.normFun X.toNStr S) := NORMSP_0.normFun_isRealSequence (X := X.toNStr) hX.1.1 hS
  refine (SEQ_2.def6 hRS).mpr ⟨NORMSP_0.norm X.toNStr g, norm_r hg, fun r hr hr0 => ?_⟩
  rcases hb r hr hr0 with ⟨m, hm, h1⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  have hsn := seq_apply_mem hX.1.1 hS hn
  rw [NORMSP_0.normFun_apply X.toNStr S ((hS.2.1 hX.1.1).symm ▸ hn)]
  exact lt_of_le_of_lt_r (cabs_isReal _) (norm_r (sub_mem hX.1 hsn hg)) hr
    (th9 hX hsn hg) (h1 n hn hmn)

/-- Mizar `NORMSP_1:24`: `S is convergent ∧ lim S = g → ||.S - g.|| is convergent ∧ lim ||.S - g.|| = 0`. -/
theorem th24 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S g : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (hc : isConvergent X S) (hlim : lim X S = g) :
    COMSEQ_2.isConvergent (NORMSP_0.normFun X.toNStr (seqSubPt hX.1.1 S g)) ∧
    SEQ_2.lim (NORMSP_0.normFun X.toNStr (seqSubPt hX.1.1 S g)) = (∅ : TarskiSet.{u}) := by
  have hg : g ∈ X.carrier := hlim ▸ lim_mem hX hc
  have hSg : isSequenceOf (seqSubPt hX.1.1 S g) X.toOneSorted := seqSubPt_isSequenceOf hX.1.1 hS
  have hRS : SEQ_1.isRealSequence (NORMSP_0.normFun X.toNStr (seqSubPt hX.1.1 S g)) := NORMSP_0.normFun_isRealSequence (X := X.toNStr) hX.1.1 hSg
  have hspec : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
        COMPLEX1.cabs (FUNCT_1.apply (NORMSP_0.normFun X.toNStr (seqSubPt hX.1.1 S g)) n -ᶜ ∅) <ᵉ r := by
    intro r hr hr0
    rcases lim_spec hc r hr hr0 with ⟨m, hm, h1⟩
    refine ⟨m, hm, fun n hn hmn => ?_⟩
    have hsn := seq_apply_mem hX.1.1 hS hn
    rw [NORMSP_0.normFun_apply X.toNStr (seqSubPt hX.1.1 S g) ((hSg.2.1 hX.1.1).symm ▸ hn),
        seqSubPt_apply hX.1.1 S g hn,
        sub_zero_r (norm_r (sub_mem hX.1 hsn hg)),
        COMPLEX1.th43 (norm_r (sub_mem hX.1 hsn hg)) (th4 hX (sub_mem hX.1 hsn hg)),
        ← hlim]
    exact h1 n hn hmn
  have hconv : COMSEQ_2.isConvergent (NORMSP_0.normFun X.toNStr (seqSubPt hX.1.1 S g)) :=
    (SEQ_2.def6 hRS).mpr ⟨∅, zero_isReal, hspec⟩
  exact ⟨hconv, ((SEQ_2.def7 hRS hconv zero_isReal).mpr hspec).symm⟩

/-- Mizar `NORMSP_1:25`: `lim (S1 + S2) = lim S1 + lim S2`. -/
theorem th25 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S1 S2 : TarskiSet.{u}}
    (hS1 : isSequenceOf S1 X.toOneSorted) (hS2 : isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    lim X (seqAdd hX.1.1 S1 S2) = ALGSTR_0.add X.toAddMagma (lim X S1) (lim X S2) := by
  have hg1 := lim_mem hX hc1
  have hg2 := lim_mem hX hc2
  apply lim_eq_of_spec hX (seqAdd_isSequenceOf hX.1.1 hS1 hS2) (th19 hX hS1 hS2 hc1 hc2)
    (add_mem hX.1 hg1 hg2)
  intro r hr hr0
  let r2 := r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
  have hr2_r : XREAL_0.isReal r2 := XREAL_0.div_isReal hr two_isReal
  have hr2_pos : (∅ : TarskiSet.{u}) <ᵉ r2 := half_pos hr hr0
  rcases lim_spec hc1 r2 hr2_r hr2_pos with ⟨m1, hm1, h1⟩
  rcases lim_spec hc2 r2 hr2_r hr2_pos with ⟨m2, hm2, h2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [seqAdd_apply hX.1.1 S1 S2 hn]
  have hs1n := seq_apply_mem hX.1.1 hS1 hn
  have hs2n := seq_apply_mem hX.1.1 hS2 hn
  rw [sub_add_eq hX.1 hs1n hs2n hg1 hg2]
  have htri := (hX.2.2.2 _ _ (∅ : TarskiSet.{u}) (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2) zero_isReal).2
  have hn1 := h1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hn2 := h2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hsum : (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S1 n) (lim X S1)) +ᶜ
               NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S2 n) (lim X S2))) <ᵉ r := by
    have h := XREAL_1.th8 (norm_r (sub_mem hX.1 hs1n hg1)) hr2_r
      (norm_r (sub_mem hX.1 hs2n hg2)) hr2_r hn1 hn2.1
    rwa [half_add_half hr] at h
  exact lt_of_le_of_lt_r
    (norm_r (add_mem hX.1 (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2)))
    (XREAL_0.add_isReal (norm_r (sub_mem hX.1 hs1n hg1))
      (norm_r (sub_mem hX.1 hs2n hg2)))
    hr htri hsum

/-- Mizar `NORMSP_1:26`: `lim (S1 - S2) = lim S1 - lim S2`. -/
theorem th26 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S1 S2 : TarskiSet.{u}}
    (hS1 : isSequenceOf S1 X.toOneSorted) (hS2 : isSequenceOf S2 X.toOneSorted)
    (hc1 : isConvergent X S1) (hc2 : isConvergent X S2) :
    lim X (seqSub hX.1.1 S1 S2) = ALGSTR_0.sub X.toAddLoopStr (lim X S1) (lim X S2) := by
  have hg1 := lim_mem hX hc1
  have hg2 := lim_mem hX hc2
  apply lim_eq_of_spec hX (seqSub_isSequenceOf hX.1.1 hS1 hS2) (th20 hX hS1 hS2 hc1 hc2)
    (sub_mem hX.1 hg1 hg2)
  intro r hr hr0
  let r2 := r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
  have hr2_r : XREAL_0.isReal r2 := XREAL_0.div_isReal hr two_isReal
  have hr2_pos : (∅ : TarskiSet.{u}) <ᵉ r2 := half_pos hr hr0
  rcases lim_spec hc1 r2 hr2_r hr2_pos with ⟨m1, hm1, h1⟩
  rcases lim_spec hc2 r2 hr2_r hr2_pos with ⟨m2, hm2, h2⟩
  rcases nat_max hm1 hm2 with ⟨m, hm, hm1m, hm2m⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [seqSub_apply hX.1.1 S1 S2 hn]
  have hs1n := seq_apply_mem hX.1.1 hS1 hn
  have hs2n := seq_apply_mem hX.1.1 hS2 hn
  rw [sub_sub_eq hX.1 hs1n hs2n hg1 hg2]
  have htri := th3 hX (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2)
  have hn1 := h1 n hn (le_trans_r (nat_isReal hm1) (nat_isReal hm) (nat_isReal hn) hm1m hmn)
  have hn2 := h2 n hn (le_trans_r (nat_isReal hm2) (nat_isReal hm) (nat_isReal hn) hm2m hmn)
  have hsum : (NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S1 n) (lim X S1)) +ᶜ
               NORMSP_0.norm X.toNStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S2 n) (lim X S2))) <ᵉ r := by
    have h := XREAL_1.th8 (norm_r (sub_mem hX.1 hs1n hg1)) hr2_r
      (norm_r (sub_mem hX.1 hs2n hg2)) hr2_r hn1 hn2.1
    rwa [half_add_half hr] at h
  exact lt_of_le_of_lt_r
    (norm_r (sub_mem hX.1 (sub_mem hX.1 hs1n hg1) (sub_mem hX.1 hs2n hg2)))
    (XREAL_0.add_isReal (norm_r (sub_mem hX.1 hs1n hg1))
      (norm_r (sub_mem hX.1 hs2n hg2)))
    hr htri hsum

/-- Mizar `NORMSP_1:27`: `lim (S - x) = lim S - x`. -/
theorem th27 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S x : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (hx : x ∈ X.carrier) (hc : isConvergent X S) :
    lim X (seqSubPt hX.1.1 S x) = ALGSTR_0.sub X.toAddLoopStr (lim X S) x := by
  have hg := lim_mem hX hc
  apply lim_eq_of_spec hX (seqSubPt_isSequenceOf hX.1.1 hS) (th21 hX hS hx hc)
    (sub_mem hX.1 hg hx)
  intro r hr hr0
  rcases lim_spec hc r hr hr0 with ⟨m, hm, h1⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [seqSubPt_apply hX.1.1 S x hn]
  have hsn := seq_apply_mem hX.1.1 hS hn
  have hxx : ALGSTR_0.sub X.toAddLoopStr x x = STRUCT_0.zero X.toZeroStr := (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem hx)).1
  rw [sub_sub_eq hX.1 hsn hx hg hx, hxx]
  have hsub0 : ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) (lim X S))
      (STRUCT_0.zero X.toZeroStr) = ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) (lim X S) :=
    RLVECT_1.th13 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem (sub_mem hX.1 hsn hg))
  rw [hsub0]
  exact h1 n hn hmn

/-- Mizar `NORMSP_1:28`: `lim (a * S) = a * lim S`. -/
theorem th28 {X : NORMSTR.{u}} (hX : isRealNormSpace X) {S a : TarskiSet.{u}}
    (hS : isSequenceOf S X.toOneSorted) (ha : XREAL_0.isReal a) (hc : isConvergent X S) :
    lim X (seqSmul hX.1.1 a S) = RLVECT_1.smul X.toRLSStruct a (lim X S) := by
  have hg := lim_mem hX hc
  apply lim_eq_of_spec hX (seqSmul_isSequenceOf hX.1.1 ha hS) (th22 hX hS ha hc)
    (smul_mem hX.1 ha hg)
  intro r hr hr0
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · refine ⟨∅, ORDINAL1.empty_isNatural, fun n hn _ => ?_⟩
    rw [seqSmul_apply hX.1.1 a S hn, ha0]
    have hsn := seq_apply_mem hX.1.1 hS hn
    have h00 : ALGSTR_0.sub X.toAddLoopStr (STRUCT_0.zero X.toZeroStr) (STRUCT_0.zero X.toZeroStr) = STRUCT_0.zero X.toZeroStr :=
      (RLVECT_1.th5 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (mem_elem (zero_mem hX.1))).1
    rw [RLVECT_1.th10 hX.1 zero_isReal (mem_elem hsn) (Or.inl rfl),
        RLVECT_1.th10 hX.1 zero_isReal (mem_elem hg) (Or.inl rfl), h00, th1 hX]
    exact hr0
  · have habs_r : XREAL_0.isReal (COMPLEX1.cabs a) := cabs_isReal a
    have habs_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs a :=
      (COMPLEX1.th47 (XREAL_0.real_isComplex ha)).mp ha0
    let ra := r /ᶜ COMPLEX1.cabs a
    have hra_r : XREAL_0.isReal ra := XREAL_0.div_isReal hr habs_r
    have hra_pos : (∅ : TarskiSet.{u}) <ᵉ ra := XREAL_1.th139 hr habs_r hr0 habs_pos
    rcases lim_spec hc ra hra_r hra_pos with ⟨m, hm, h1⟩
    refine ⟨m, hm, fun n hn hmn => ?_⟩
    rw [seqSmul_apply hX.1.1 a S hn]
    have hsn := seq_apply_mem hX.1.1 hS hn
    have hdist : ALGSTR_0.sub X.toAddLoopStr (RLVECT_1.smul X.toRLSStruct a (FUNCT_1.apply S n))
        (RLVECT_1.smul X.toRLSStruct a (lim X S)) =
        RLVECT_1.smul X.toRLSStruct a (ALGSTR_0.sub X.toAddLoopStr (FUNCT_1.apply S n) (lim X S)) :=
      (RLVECT_1.th34 hX.1 ha (mem_elem hsn) (mem_elem hg)).symm
    rw [hdist, (hX.2.2.2 _ _ a (sub_mem hX.1 hsn hg) (sub_mem hX.1 hsn hg) ha).1]
    have hlt := XREAL_1.th68 (norm_r (sub_mem hX.1 hsn hg)) hra_r habs_r
      habs_pos (h1 n hn hmn)
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (norm_r (sub_mem hX.1 hsn hg)))
          (XREAL_0.real_isComplex habs_r),
        XCMPLX_1.th87 (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex habs_r) habs_pos.2.symm] at hlt
    exact hlt

end NORMSP_1
