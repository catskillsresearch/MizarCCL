module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.COMPLEX1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.FINSEQ_5
public import MizarCCL.FINSEQ_6
public import MizarCCL.RFINSEQ
public import MizarCCL.SEQ_4
public import MizarCCL.VALUED_0
public import MizarCCL.MATRIX_1
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3
public import MizarCCL.GOBOARD1
public import MizarCCL.GOBOARD2
public import MizarCCL.SPPOL_2

/-!
# GOBOARD5: Properties of Go-boards — Part I

Mizar article `GOBOARD5` by Jarosław Kotowicz and Yatsuka Nakamura (1992).
Formalizes vertical and horizontal strips `v_strip(G, i)`, `h_strip(G, j)`,
Go-board cells `cell(G, i, j)`, `s.c.c.` and `standard` sequences,
`special_circular_sequence`, `right_cell(f, k)` and `left_cell(f, k)`,
strip/cell intersections, and `left_cell(f, k) ∩ right_cell(f, k) = LSeg(f, k)`.
-/

@[expose] public section

namespace GOBOARD5

local instance : Nonempty TarskiSet.{u} := ⟨(∅ : TarskiSet.{u})⟩

open TARSKI XBOOLE_0
open scoped Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  rw [CARD_1.th49, CARD_1.num0]; rfl
private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ zero_isNat)
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ one_isNat)
private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ EUCLID.two_isNatural)
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ hk)
private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx
private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => not_mem_empty (∅ : TarskiSet.{u})
    (by have : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
        rwa [← h] at this)⟩

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have h := NAT_1.th38 (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
  have h1 : ORDINAL1.succ (∅ : TarskiSet.{u}) = FUNCT_3.one := by rw [one_eq_num1]; rfl
  have h2 : CARD_1.num2 = ORDINAL1.succ (ORDINAL1.succ (∅ : TarskiSet.{u})) := rfl
  rw [h2, h, h1]

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) (realC ha)]; exact add_zero_c ha

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
  have hle : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
    rw [← one_add_one]
    have h := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp zero_lt_one.1
    rwa [zero_add_c one_isReal] at h
  refine ⟨hle, fun heq => ?_⟩
  have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one +ᶜ FUNCT_3.one := by
    rw [zero_add_c one_isReal, one_add_one]; exact heq
  exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC one_isReal) h01)

private theorem le_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i ≤ᵉ i +ᶜ FUNCT_3.one := by
  have h := (XREAL_1.th6 zero_isReal one_isReal (nat_isReal hi)).mp zero_lt_one.1
  rwa [zero_add_c (nat_isReal hi), XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hi))] at h

private theorem nat_zero_le {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (∅ : TarskiSet.{u}) ≤ᵉ i := NAT_1.th2 hi

private theorem one_le_of_pos_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hne : i ≠ (∅ : TarskiSet.{u})) : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := by
  rcases XXREAL_0.le_connected (realE one_isReal) (realE (nat_isReal hi)) with hle | hge
  · exact hle
  · by_cases heq : i = FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (realE one_isReal)
    · exfalso; exact hne (NAT_1.th14 hi ⟨hge, heq⟩)

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hlt : i <ᵉ j) :
    i +ᶜ FUNCT_3.one ≤ᵉ j := by
  have hdiffN : ORDINAL1.isNatural (j -ᶜ i) := NAT_1.th21 hi hj hlt.1
  have hne0 : j -ᶜ i ≠ (∅ : TarskiSet.{u}) := fun h0 => hlt.2 (by
    have h := XCMPLX_1.th27 (realC (nat_isReal hj)) (realC (nat_isReal hi))
    rw [h0, zero_add_c (nat_isReal hi)] at h; exact h.symm)
  have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j -ᶜ i := one_le_of_pos_nat hdiffN hne0
  have h := (XREAL_1.th6 one_isReal (nat_isReal hdiffN) (nat_isReal hi)).mp h1le
  rwa [XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hi)),
       ← XCMPLX_1.th27 (realC (nat_isReal hj)) (realC (nat_isReal hi))] at h

private theorem non_empty_yielding_pos {G : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len G ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ MATRIX_1.width G := by
  have ⟨h1, h2⟩ := (GOBOARD1.lm1 hG).mp hne
  exact ⟨one_le_of_pos_nat (FINSEQ_1.len_isNatural hG.1.1) (Ne.symm h1.2),
         one_le_of_pos_nat (MATRIX_1.width_isNatural G) (Ne.symm h2.2)⟩

/-! ## Section 1: Vertical and Horizontal Strips (`Def1`–`Def2`, `Th1`–`Th10`) -/

/-- `GOBOARD5:def 1` (`Def1`): vertical strip `v_strip(G, i)`. -/
noncomputable def v_strip (G i : TarskiSet.{u}) : TarskiSet.{u} :=
  if (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i <ᵉ FINSEQ_1.len G then
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) ≤ᵉ EUCLID.coord1 p ∧
      EUCLID.coord1 p ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))
  else if FINSEQ_1.len G ≤ᵉ i then
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) ≤ᵉ EUCLID.coord1 p)
  else
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord1 p ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))

/-- `GOBOARD5:def 2` (`Def2`): horizontal strip `h_strip(G, j)`. -/
noncomputable def h_strip (G j : TarskiSet.{u}) : TarskiSet.{u} :=
  if (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j <ᵉ MATRIX_1.width G then
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) ≤ᵉ EUCLID.coord2 p ∧
      EUCLID.coord2 p ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))
  else if MATRIX_1.width G ≤ᵉ j then
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) ≤ᵉ EUCLID.coord2 p)
  else
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord2 p ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))

theorem v_strip_subset (G i : TarskiSet.{u}) :
    v_strip G i ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  unfold v_strip
  split <;> intro x hx
  · exact ((AXIOMS.sep_iff _ _ _).mp hx).1
  · split at hx
    · exact ((AXIOMS.sep_iff _ _ _).mp hx).1
    · exact ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem h_strip_subset (G j : TarskiSet.{u}) :
    h_strip G j ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  unfold h_strip
  split <;> intro x hx
  · exact ((AXIOMS.sep_iff _ _ _).mp hx).1
  · split at hx
    · exact ((AXIOMS.sep_iff _ _ _).mp hx).1
    · exact ((AXIOMS.sep_iff _ _ _).mp hx).1

/-- `GOBOARD5:1` (`Th1`): in a `Y_equal-in-column` matrix, `G*(i, j)`2 = G*(1, j)`2`. -/
theorem th1 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hYeq : GOBOARD1.isYEqualInColumn G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G) :
    EUCLID.coord2 (MATRIX_1.entry G i j) = EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) := by
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj).mpr ⟨h1j, hjw⟩
  have h1l : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len G :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hG.1.1))) h1i hil
  have hi_dom : i ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hil⟩
  have h1_dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1l⟩
  have hC := MATRIX_1.Col_spec hG hj_seg
  have hY := GOBOARD1.Y_axis_spec hC.1
  have hconst := hYeq j hj_seg
  have hi_Y : i ∈ RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hC.2.1]; exact (FINSEQ_1.def3 hG.1.1) ▸ hi_dom
  have h1_Y : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hC.2.1]; exact (FINSEQ_1.def3 hG.1.1) ▸ h1_dom
  have heq := hconst i FUNCT_3.one hi_Y h1_Y
  rw [hY.2.2 i hi_Y, hY.2.2 FUNCT_3.one h1_Y] at heq
  change EUCLID.coord2 (FUNCT_1.apply (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) i) =
    EUCLID.coord2 (FUNCT_1.apply (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) FUNCT_3.one) at heq
  rwa [hC.2.2.1 i hi_dom, hC.2.2.1 FUNCT_3.one h1_dom] at heq

/-- `GOBOARD5:2` (`Th2`): in an `X_equal-in-line` matrix, `G*(i, j)`1 = G*(i, 1)`1`. -/
theorem th2 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hXeq : GOBOARD1.isXEqualInLine G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G) :
    EUCLID.coord1 (MATRIX_1.entry G i j) = EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) := by
  have hi_dom : i ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hil⟩
  have h1w : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ MATRIX_1.width G :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal (MATRIX_1.width_isNatural G))) h1j hjw
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj).mpr ⟨h1j, hjw⟩
  have h1_seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1w⟩
  have hL := MATRIX_1.Line_spec hG hi_dom
  have hX := GOBOARD1.X_axis_spec hL.1
  have hconst := hXeq i hi_dom
  have hj_X : j ∈ RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hL.2.1]; exact hj_seg
  have h1_X : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hL.2.1]; exact h1_seg
  have heq := hconst j FUNCT_3.one hj_X h1_X
  rw [hX.2.2 j hj_X, hX.2.2 FUNCT_3.one h1_X] at heq
  change EUCLID.coord1 (FUNCT_1.apply (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) j) =
    EUCLID.coord1 (FUNCT_1.apply (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) FUNCT_3.one) at heq
  rwa [hL.2.2.1 j hj_seg, hL.2.2.1 FUNCT_3.one h1_seg] at heq

/-- `GOBOARD5:3` (`Th3`): in an `X_increasing-in-column` matrix, `i1 < i2 → G*(i1, j)`1 < G*(i2, j)`1`. -/
theorem th3 {G i1 i2 j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hXinc : GOBOARD1.isXIncreasingInColumn G)
    (hi1 : ORDINAL1.isNatural i1) (hi2 : ORDINAL1.isNatural i2) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G)
    (h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i1) (hlt : i1 <ᵉ i2) (hi2l : i2 ≤ᵉ FINSEQ_1.len G) :
    EUCLID.coord1 (MATRIX_1.entry G i1 j) <ᵉ EUCLID.coord1 (MATRIX_1.entry G i2 j) := by
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj).mpr ⟨h1j, hjw⟩
  have hi1l : i1 ≤ᵉ FINSEQ_1.len G :=
    XXREAL_0.th2 (realE (nat_isReal hi1)) (realE (nat_isReal hi2)) (realE (nat_isReal (FINSEQ_1.len_isNatural hG.1.1))) hlt.1 hi2l
  have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1)) (realE (nat_isReal hi2)) h1i1 hlt.1
  have hi1_dom : i1 ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 hi1).mpr ⟨h1i1, hi1l⟩
  have hi2_dom : i2 ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 hi2).mpr ⟨h1i2, hi2l⟩
  have hC := MATRIX_1.Col_spec hG hj_seg
  have hX := GOBOARD1.X_axis_spec hC.1
  have hinc := hXinc j hj_seg
  have hi1_X : i1 ∈ RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hC.2.1]; exact (FINSEQ_1.def3 hG.1.1) ▸ hi1_dom
  have hi2_X : i2 ∈ RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hC.2.1]; exact (FINSEQ_1.def3 hG.1.1) ▸ hi2_dom
  have hlt' := hinc i1 i2 (realE (nat_isReal hi1)) (realE (nat_isReal hi2)) hi1_X hi2_X hlt
  rw [hX.2.2 i1 hi1_X, hX.2.2 i2 hi2_X] at hlt'
  change EUCLID.coord1 (FUNCT_1.apply (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) i1) <ᵉ
    EUCLID.coord1 (FUNCT_1.apply (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) i2) at hlt'
  rwa [hC.2.2.1 i1 hi1_dom, hC.2.2.1 i2 hi2_dom] at hlt'

/-- `GOBOARD5:4` (`Th4`): in a `Y_increasing-in-line` matrix, `j1 < j2 → G*(i, j1)`2 < G*(i, j2)`2`. -/
theorem th4 {G i j1 j2 : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hYinc : GOBOARD1.isYIncreasingInLine G)
    (hi : ORDINAL1.isNatural i) (hj1 : ORDINAL1.isNatural j1) (hj2 : ORDINAL1.isNatural j2)
    (h1j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j1) (hlt : j1 <ᵉ j2) (hj2w : j2 ≤ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G) :
    EUCLID.coord2 (MATRIX_1.entry G i j1) <ᵉ EUCLID.coord2 (MATRIX_1.entry G i j2) := by
  have hi_dom : i ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hil⟩
  have hj1w : j1 ≤ᵉ MATRIX_1.width G :=
    XXREAL_0.th2 (realE (nat_isReal hj1)) (realE (nat_isReal hj2)) (realE (nat_isReal (MATRIX_1.width_isNatural G))) hlt.1 hj2w
  have h1j2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j2 :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj1)) (realE (nat_isReal hj2)) h1j1 hlt.1
  have hj1_seg : j1 ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj1).mpr ⟨h1j1, hj1w⟩
  have hj2_seg : j2 ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj2).mpr ⟨h1j2, hj2w⟩
  have hL := MATRIX_1.Line_spec hG hi_dom
  have hY := GOBOARD1.Y_axis_spec hL.1
  have hinc := hYinc i hi_dom
  have hj1_Y : j1 ∈ RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hL.2.1]; exact hj1_seg
  have hj2_Y : j2 ∈ RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hL.2.1]; exact hj2_seg
  have hlt' := hinc j1 j2 (realE (nat_isReal hj1)) (realE (nat_isReal hj2)) hj1_Y hj2_Y hlt
  rw [hY.2.2 j1 hj1_Y, hY.2.2 j2 hj2_Y] at hlt'
  change EUCLID.coord2 (FUNCT_1.apply (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) j1) <ᵉ
    EUCLID.coord2 (FUNCT_1.apply (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) j2) at hlt'
  rwa [hL.2.2.1 j1 hj1_seg, hL.2.2.1 j2 hj2_seg] at hlt'

/-- `GOBOARD5:5` (`Th5`): interior `h_strip(G, j)` using any row `i`. -/
theorem th5 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hYeq : GOBOARD1.isYEqualInColumn G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G) :
    h_strip G j = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord2 (MATRIX_1.entry G i j) ≤ᵉ EUCLID.coord2 p ∧
      EUCLID.coord2 p ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one))) := by
  unfold h_strip
  rw [ite_eq_left ⟨h1j, hjw⟩]
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have h1j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal hj1N)) h1j (le_succ_nat hj)
  have hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  rw [th1 hG hYeq hi hj h1j hjw.1 h1i hil, th1 hG hYeq hi hj1N h1j1 hj1w h1i hil]

/-- `GOBOARD5:6` (`Th6`): top `h_strip(G, width G)` using any row `i`. -/
theorem th6 {G i : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hYeq : GOBOARD1.isYEqualInColumn G)
    (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G) :
    h_strip G (MATRIX_1.width G) = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord2 (MATRIX_1.entry G i (MATRIX_1.width G)) ≤ᵉ EUCLID.coord2 p) := by
  have hwN := MATRIX_1.width_isNatural G
  have h1w := (non_empty_yielding_pos hG hne).2
  unfold h_strip
  rw [ite_eq_right (fun h => h.2.2 rfl), ite_eq_left (XXREAL_0.le_refl (realE (nat_isReal hwN)))]
  rw [th1 hG hYeq hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil]

/-- `GOBOARD5:7` (`Th7`): bottom `h_strip(G, 0)` using any row `i`. -/
theorem th7 {G i : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hYeq : GOBOARD1.isYEqualInColumn G)
    (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G) :
    h_strip G (∅ : TarskiSet.{u}) = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord2 p ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G i FUNCT_3.one)) := by
  have h1w := (non_empty_yielding_pos hG hne).2
  unfold h_strip
  have hnot1 : ¬ ((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) ∧ (∅ : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :=
    fun ⟨h, _⟩ => zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h)
  have hnot2 : ¬ (MATRIX_1.width G ≤ᵉ (∅ : TarskiSet.{u})) := fun h =>
    zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1
      (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (MATRIX_1.width_isNatural G))) (realE zero_isReal) h1w h))
  rw [ite_eq_right hnot1, ite_eq_right hnot2, zero_add_c one_isReal]
  rw [th1 hG hYeq hi one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i hil]

/-- `GOBOARD5:8` (`Th8`): interior `v_strip(G, i)` using any column `j`. -/
theorem th8 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hXeq : GOBOARD1.isXEqualInLine G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G) :
    v_strip G i = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord1 (MATRIX_1.entry G i j) ≤ᵉ EUCLID.coord1 p ∧
      EUCLID.coord1 p ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j)) := by
  unfold v_strip
  rw [ite_eq_left ⟨h1i, hil⟩]
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1N)) h1i (le_succ_nat hi)
  have hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1) hil
  rw [th2 hG hXeq hi hj h1j hjw h1i hil.1, th2 hG hXeq hi1N hj h1j hjw h1i1 hi1l]

/-- `GOBOARD5:9` (`Th9`): right `v_strip(G, len G)` using any column `j`. -/
theorem th9 {G j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hXeq : GOBOARD1.isXEqualInLine G)
    (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G) :
    v_strip G (FINSEQ_1.len G) = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) j) ≤ᵉ EUCLID.coord1 p) := by
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have h1l := (non_empty_yielding_pos hG hne).1
  unfold v_strip
  rw [ite_eq_right (fun h => h.2.2 rfl), ite_eq_left (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  rw [th2 hG hXeq hlN hj h1j hjw h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]

/-- `GOBOARD5:10` (`Th10`): left `v_strip(G, 0)` using any column `j`. -/
theorem th10 {G j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hXeq : GOBOARD1.isXEqualInLine G)
    (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G) :
    v_strip G (∅ : TarskiSet.{u}) = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      EUCLID.coord1 p ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one j)) := by
  have h1l := (non_empty_yielding_pos hG hne).1
  unfold v_strip
  have hnot1 : ¬ ((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) ∧ (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :=
    fun ⟨h, _⟩ => zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h)
  have hnot2 : ¬ (FINSEQ_1.len G ≤ᵉ (∅ : TarskiSet.{u})) := fun h =>
    zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1
      (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hG.1.1))) (realE zero_isReal) h1l h))
  rw [ite_eq_right hnot1, ite_eq_right hnot2, zero_add_c one_isReal]
  rw [th2 hG hXeq one_isNat hj h1j hjw (XXREAL_0.le_refl (realE one_isReal)) h1l]

/-! ## Section 2: Cells, `s.c.c.`, `standard`, `special_circular_sequence`, `right_cell`, `left_cell` -/

/-- `GOBOARD5:def 3` (`Def3`): `cell(G, i, j) = v_strip(G, i) ∩ h_strip(G, j)`. -/
noncomputable def cell (G i j : TarskiSet.{u}) : TarskiSet.{u} :=
  v_strip G i ∩ h_strip G j

theorem cell_subset (G i j : TarskiSet.{u}) :
    cell G i j ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier :=
  fun x hx => v_strip_subset G i x ((XBOOLE_0.def4 _ _ _).mp hx).1

/-- `GOBOARD5:def 4` (`Def4`): `f is s.c.c.` (strongly circularly non-crossing). -/
def isSCC (f : TarskiSet.{u}) : Prop :=
  ∀ i j, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
    i +ᶜ FUNCT_3.one <ᵉ j →
    ((FUNCT_3.one <ᵉ i ∧ j <ᵉ FINSEQ_1.len f) ∨ j +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len f) →
    XBOOLE_0.misses
      (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)
      (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f j)

/-- `GOBOARD5:def 5` (`Def5`): `f is standard` iff `f is_sequence_on GoB f`. -/
def isStandard (f : TarskiSet.{u}) : Prop :=
  GOBOARD1.isSequenceOn f (GOBOARD2.GoB_seq f)

/-- `GOBOARD5:Lm1`: `dom (X_axis f) = dom f`. -/
theorem lm1 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    RELAT_1.dom (GOBOARD1.X_axis f) = RELAT_1.dom f := by
  have hX := GOBOARD1.X_axis_spec hf
  rw [← FINSEQ_1.def3 hX.1.1, ← FINSEQ_1.def3 hf.1, hX.2.1]

/-- `GOBOARD5:Lm2`: `dom (Y_axis f) = dom f`. -/
theorem lm2 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    RELAT_1.dom (GOBOARD1.Y_axis f) = RELAT_1.dom f := by
  have hY := GOBOARD1.Y_axis_spec hf
  rw [← FINSEQ_1.def3 hY.1.1, ← FINSEQ_1.def3 hf.1, hY.2.1]

/-- `GOBOARD5:11` (`Th11`): every `f/.n` with `n ∈ dom f` is an entry of `GoB f`. -/
theorem th11 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u}))
    (_hn : ORDINAL1.isNatural n) (hndom : n ∈ RELAT_1.dom f) :
    ∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
      TARSKI.pair i j ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) ∧
      PARTFUN1.apply_at f n = MATRIX_1.entry (GOBOARD2.GoB_seq f) i j := by
  have hG := GOBOARD2.GoB_seq_isGoBoard hf hne
  obtain ⟨i, j, hij, heq⟩ := GOBOARD2.th14 hf hne n hndom
  have ⟨hi_dom, hj_seg⟩ := ZFMISC_1.th87.mp hij
  rw [← FINSEQ_1.def3 hG.1.1.1] at hi_dom
  exact ⟨i, j, ((FINSEQ_1.def1 _ _).mp hi_dom).1, ((FINSEQ_1.def1 _ _).mp hj_seg).1, hij, heq⟩

/-- `GOBOARD5:12` (`Th12`): consecutive vertices of a standard sequence are lattice-adjacent in `GoB f`. -/
theorem th12 {f n m k i j : TarskiSet.{u}}
    (_hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (_hne : f ≠ (∅ : TarskiSet.{u}))
    (hstd : isStandard f)
    (_hn : ORDINAL1.isNatural n)
    (hndom : n ∈ RELAT_1.dom f) (hn1dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f)
    (hmk : TARSKI.pair m k ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hij : TARSKI.pair i j ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hfn : PARTFUN1.apply_at f n = MATRIX_1.entry (GOBOARD2.GoB_seq f) m k)
    (hfn1 : PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i j) :
    COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one :=
  hstd.2 n hndom hn1dom m k i j hmk hij hfn hfn1

/-- `GOBOARD5` mode `special_circular_sequence`:
    `special unfolded circular s.c.c. non empty FinSequence of TOP-REAL 2`. -/
def isSpecialCircularSequence (f : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f ∧
  f ≠ (∅ : TarskiSet.{u}) ∧
  TOPREAL1.isSpecial f ∧
  TOPREAL1.isUnfolded f ∧
  FINSEQ_6.isCircular f ∧
  isSCC f

private theorem abs_sub_add_abs_sub_eq_one {i1 j1 i2 j2 : TarskiSet.{u}}
    (hi1 : ORDINAL1.isNatural i1) (hj1 : ORDINAL1.isNatural j1)
    (hi2 : ORDINAL1.isNatural i2) (hj2 : ORDINAL1.isNatural j2)
    (h : COMPLEX1.cabs (i1 -ᶜ i2) +ᶜ COMPLEX1.cabs (j1 -ᶜ j2) = FUNCT_3.one) :
    (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2) ∨
    (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2) ∨
    (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2) ∨
    (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one) := by
  have hi1R := nat_isReal hi1; have hj1R := nat_isReal hj1
  have hi2R := nat_isReal hi2; have hj2R := nat_isReal hj2
  have haN : ORDINAL1.isNatural (COMPLEX1.cabs (i1 -ᶜ i2)) := by
    rcases XXREAL_0.le_connected (realE hi1R) (realE hi2R) with hle | hge
    · have hd := NAT_1.th21 hi1 hi2 hle
      have hneg : i1 -ᶜ i2 = XCMPLX_0.neg (i2 -ᶜ i1) := by
        rw [XCMPLX_1.th142 (realC hi2R) (realC hi1R)]
      rw [hneg, COMPLEX1.th52 (realC (XREAL_0.sub_isReal hi2R hi1R)),
          COMPLEX1.th43 (XREAL_0.sub_isReal hi2R hi1R) (nat_zero_le hd)]
      exact hd
    · have hd := NAT_1.th21 hi2 hi1 hge
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal hi1R hi2R) (nat_zero_le hd)]
      exact hd
  have hbN : ORDINAL1.isNatural (COMPLEX1.cabs (j1 -ᶜ j2)) := by
    rcases XXREAL_0.le_connected (realE hj1R) (realE hj2R) with hle | hge
    · have hd := NAT_1.th21 hj1 hj2 hle
      have hneg : j1 -ᶜ j2 = XCMPLX_0.neg (j2 -ᶜ j1) := by
        rw [XCMPLX_1.th142 (realC hj2R) (realC hj1R)]
      rw [hneg, COMPLEX1.th52 (realC (XREAL_0.sub_isReal hj2R hj1R)),
          COMPLEX1.th43 (XREAL_0.sub_isReal hj2R hj1R) (nat_zero_le hd)]
      exact hd
    · have hd := NAT_1.th21 hj2 hj1 hge
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal hj1R hj2R) (nat_zero_le hd)]
      exact hd
  have hzero_or_one : (COMPLEX1.cabs (i1 -ᶜ i2) = (∅ : TarskiSet.{u}) ∧ COMPLEX1.cabs (j1 -ᶜ j2) = FUNCT_3.one) ∨
      (COMPLEX1.cabs (i1 -ᶜ i2) = FUNCT_3.one ∧ COMPLEX1.cabs (j1 -ᶜ j2) = (∅ : TarskiSet.{u})) := by
    by_cases ha0 : COMPLEX1.cabs (i1 -ᶜ i2) = (∅ : TarskiSet.{u})
    · left; refine ⟨ha0, ?_⟩
      rw [ha0, zero_add_c (nat_isReal hbN)] at h; exact h
    · right
      have h1a := one_le_of_pos_nat haN ha0
      by_cases hb0 : COMPLEX1.cabs (j1 -ᶜ j2) = (∅ : TarskiSet.{u})
      · refine ⟨?_, hb0⟩
        rw [hb0, add_zero_c (nat_isReal haN)] at h; exact h
      · exfalso
        have h1b := one_le_of_pos_nat hbN hb0
        have h2le1 : CARD_1.num2 ≤ᵉ FUNCT_3.one := by
          have hadd := XREAL_1.th7 one_isReal (nat_isReal haN) one_isReal (nat_isReal hbN) h1a h1b
          rwa [one_add_one, h] at hadd
        exact one_lt_two.2 (XXREAL_0.th1 (realE one_isReal) (realE two_isReal) one_lt_two.1 h2le1)
  have heq_of_cabs0 : ∀ a b, XREAL_0.isReal a → XREAL_0.isReal b → COMPLEX1.cabs (a -ᶜ b) = (∅ : TarskiSet.{u}) → a = b := by
    intro a b ha hb hc0
    have h0 := COMPLEX1.th45 (realC (XREAL_0.sub_isReal ha hb)) hc0
    have h1 := XCMPLX_1.th27 (realC ha) (realC hb)
    rw [h0, zero_add_c hb] at h1; exact h1
  have hstep_of_cabs1 : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b →
      COMPLEX1.cabs (a -ᶜ b) = FUNCT_3.one → a +ᶜ FUNCT_3.one = b ∨ a = b +ᶜ FUNCT_3.one := by
    intro a b ha hb hc1
    have haR := nat_isReal ha; have hbR := nat_isReal hb
    rcases XXREAL_0.le_connected (realE haR) (realE hbR) with hle | hge
    · left
      have hd := NAT_1.th21 ha hb hle
      have hneg : a -ᶜ b = XCMPLX_0.neg (b -ᶜ a) := by rw [XCMPLX_1.th142 (realC hbR) (realC haR)]
      rw [hneg, COMPLEX1.th52 (realC (XREAL_0.sub_isReal hbR haR)),
          COMPLEX1.th43 (XREAL_0.sub_isReal hbR haR) (nat_zero_le hd)] at hc1
      have h1 := XCMPLX_1.th27 (realC hbR) (realC haR)
      rw [hc1, XCMPLX_0.add_comm (realC one_isReal) (realC haR)] at h1
      exact h1.symm
    · right
      have hd := NAT_1.th21 hb ha hge
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal haR hbR) (nat_zero_le hd)] at hc1
      have h1 := XCMPLX_1.th27 (realC haR) (realC hbR)
      rw [hc1, XCMPLX_0.add_comm (realC one_isReal) (realC hbR)] at h1
      exact h1
  rcases hzero_or_one with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
  · have hi := heq_of_cabs0 i1 i2 hi1R hi2R ha0
    rcases hstep_of_cabs1 j1 j2 hj1 hj2 hb1 with hj | hj
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hi, hj⟩))
  · have hj := heq_of_cabs0 j1 j2 hj1R hj2R hb0
    rcases hstep_of_cabs1 i1 i2 hi1 hi2 ha1 with hi | hi
    · exact Or.inr (Or.inl ⟨hi, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hi, hj⟩))

/-- `GOBOARD5:def 6` (`Def6`): `right_cell(f, k)`, the Go-board cell to the right of step `k`. -/
noncomputable def right_cell (f k : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.epsilon (fun P =>
    ∀ i1 j1 i2 j2, ORDINAL1.isNatural i1 → ORDINAL1.isNatural j1 →
      ORDINAL1.isNatural i2 → ORDINAL1.isNatural j2 →
      TARSKI.pair i1 j1 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      TARSKI.pair i2 j2 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i1 j1 →
      PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i2 j2 →
      (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i1 j1) ∨
      (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i1 (j1 -ᶜ FUNCT_3.one)) ∨
      (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i2 j2) ∨
      (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one ∧ P = cell (GOBOARD2.GoB_seq f) (i1 -ᶜ FUNCT_3.one) j2))

/-- `GOBOARD5:def 7` (`Def7`): `left_cell(f, k)`, the Go-board cell to the left of step `k`. -/
noncomputable def left_cell (f k : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.epsilon (fun P =>
    ∀ i1 j1 i2 j2, ORDINAL1.isNatural i1 → ORDINAL1.isNatural j1 →
      ORDINAL1.isNatural i2 → ORDINAL1.isNatural j2 →
      TARSKI.pair i1 j1 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      TARSKI.pair i2 j2 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i1 j1 →
      PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i2 j2 →
      (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2 ∧ P = cell (GOBOARD2.GoB_seq f) (i1 -ᶜ FUNCT_3.one) j1) ∨
      (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i1 j1) ∨
      (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i2 (j2 -ᶜ FUNCT_3.one)) ∨
      (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one ∧ P = cell (GOBOARD2.GoB_seq f) i1 j2))

theorem right_cell_spec {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k) (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k)
    (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    ∀ i1 j1 i2 j2, ORDINAL1.isNatural i1 → ORDINAL1.isNatural j1 →
      ORDINAL1.isNatural i2 → ORDINAL1.isNatural j2 →
      TARSKI.pair i1 j1 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      TARSKI.pair i2 j2 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i1 j1 →
      PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i2 j2 →
      (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2 ∧ right_cell f k = cell (GOBOARD2.GoB_seq f) i1 j1) ∨
      (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2 ∧ right_cell f k = cell (GOBOARD2.GoB_seq f) i1 (j1 -ᶜ FUNCT_3.one)) ∨
      (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2 ∧ right_cell f k = cell (GOBOARD2.GoB_seq f) i2 j2) ∨
      (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one ∧ right_cell f k = cell (GOBOARD2.GoB_seq f) (i1 -ᶜ FUNCT_3.one) j2) := by
  have hG := GOBOARD2.GoB_seq_isGoBoard hf hne
  have hk1N := NAT_1.add_isNatural hk one_isNat
  have hkl : k ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1N)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (le_succ_nat hk) hk1
  have h1k1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal hk1N)) h1k (le_succ_nat hk)
  have hkdom : k ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkl⟩
  have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk1N).mpr ⟨h1k1, hk1⟩
  obtain ⟨a1, b1, ha1, hb1, hab1, hf1⟩ := th11 hf hne hk hkdom
  obtain ⟨a2, b2, ha2, hb2, hab2, hf2⟩ := th11 hf hne hk1N hk1dom
  have habs := th12 hf hne hstd hk hkdom hk1dom hab1 hab2 hf1 hf2
  have hex : ∃ P, ∀ i1 j1 i2 j2, ORDINAL1.isNatural i1 → ORDINAL1.isNatural j1 →
      ORDINAL1.isNatural i2 → ORDINAL1.isNatural j2 →
      TARSKI.pair i1 j1 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      TARSKI.pair i2 j2 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i1 j1 →
      PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i2 j2 →
      (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i1 j1) ∨
      (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i1 (j1 -ᶜ FUNCT_3.one)) ∨
      (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i2 j2) ∨
      (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one ∧ P = cell (GOBOARD2.GoB_seq f) (i1 -ᶜ FUNCT_3.one) j2) := by
    rcases abs_sub_add_abs_sub_eq_one ha1 hb1 ha2 hb2 habs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨cell (GOBOARD2.GoB_seq f) a1 b1, fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inl ⟨h1, h2, rfl⟩
    · refine ⟨cell (GOBOARD2.GoB_seq f) a1 (b1 -ᶜ FUNCT_3.one), fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
    · refine ⟨cell (GOBOARD2.GoB_seq f) a2 b2, fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))
    · refine ⟨cell (GOBOARD2.GoB_seq f) (a1 -ᶜ FUNCT_3.one) b2, fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩))
  exact Classical.epsilon_spec hex

theorem left_cell_spec {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k) (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k)
    (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    ∀ i1 j1 i2 j2, ORDINAL1.isNatural i1 → ORDINAL1.isNatural j1 →
      ORDINAL1.isNatural i2 → ORDINAL1.isNatural j2 →
      TARSKI.pair i1 j1 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      TARSKI.pair i2 j2 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i1 j1 →
      PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i2 j2 →
      (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2 ∧ left_cell f k = cell (GOBOARD2.GoB_seq f) (i1 -ᶜ FUNCT_3.one) j1) ∨
      (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2 ∧ left_cell f k = cell (GOBOARD2.GoB_seq f) i1 j1) ∨
      (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2 ∧ left_cell f k = cell (GOBOARD2.GoB_seq f) i2 (j2 -ᶜ FUNCT_3.one)) ∨
      (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one ∧ left_cell f k = cell (GOBOARD2.GoB_seq f) i1 j2) := by
  have hG := GOBOARD2.GoB_seq_isGoBoard hf hne
  have hk1N := NAT_1.add_isNatural hk one_isNat
  have hkl : k ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1N)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (le_succ_nat hk) hk1
  have h1k1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal hk1N)) h1k (le_succ_nat hk)
  have hkdom : k ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkl⟩
  have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk1N).mpr ⟨h1k1, hk1⟩
  obtain ⟨a1, b1, ha1, hb1, hab1, hf1⟩ := th11 hf hne hk hkdom
  obtain ⟨a2, b2, ha2, hb2, hab2, hf2⟩ := th11 hf hne hk1N hk1dom
  have habs := th12 hf hne hstd hk hkdom hk1dom hab1 hab2 hf1 hf2
  have hex : ∃ P, ∀ i1 j1 i2 j2, ORDINAL1.isNatural i1 → ORDINAL1.isNatural j1 →
      ORDINAL1.isNatural i2 → ORDINAL1.isNatural j2 →
      TARSKI.pair i1 j1 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      TARSKI.pair i2 j2 ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f) →
      PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i1 j1 →
      PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i2 j2 →
      (i1 = i2 ∧ j1 +ᶜ FUNCT_3.one = j2 ∧ P = cell (GOBOARD2.GoB_seq f) (i1 -ᶜ FUNCT_3.one) j1) ∨
      (i1 +ᶜ FUNCT_3.one = i2 ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i1 j1) ∨
      (i1 = i2 +ᶜ FUNCT_3.one ∧ j1 = j2 ∧ P = cell (GOBOARD2.GoB_seq f) i2 (j2 -ᶜ FUNCT_3.one)) ∨
      (i1 = i2 ∧ j1 = j2 +ᶜ FUNCT_3.one ∧ P = cell (GOBOARD2.GoB_seq f) i1 j2) := by
    rcases abs_sub_add_abs_sub_eq_one ha1 hb1 ha2 hb2 habs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨cell (GOBOARD2.GoB_seq f) (a1 -ᶜ FUNCT_3.one) b1, fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inl ⟨h1, h2, rfl⟩
    · refine ⟨cell (GOBOARD2.GoB_seq f) a1 b1, fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
    · refine ⟨cell (GOBOARD2.GoB_seq f) a2 (b2 -ᶜ FUNCT_3.one), fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))
    · refine ⟨cell (GOBOARD2.GoB_seq f) a1 b2, fun i1 j1 i2 j2 _ _ _ _ hij1 hij2 he1 he2 => ?_⟩
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf1 he1 hab1 hij1
      obtain ⟨rfl, rfl⟩ := GOBOARD1.th5 hG hf2 he2 hab2 hij2
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl⟩))
  exact Classical.epsilon_spec hex

/-! ## Section 3: Strip and Cell Containment and Intersections (`Th13`–`Th31`) -/

private theorem lt_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i <ᵉ i +ᶜ FUNCT_3.one := by
  refine ⟨le_succ_nat hi, fun heq => ?_⟩
  have h1 : i +ᶜ (∅ : TarskiSet.{u}) = i +ᶜ FUNCT_3.one := by
    rw [add_zero_c (nat_isReal hi)]; exact heq
  exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC (nat_isReal hi))
    (by rw [XCMPLX_0.add_comm (realC zero_isReal) (realC (nat_isReal hi)),
            XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hi))]; exact h1))

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (realE ha) (realE hb) (realE hc) h1.1 h2, fun heq =>
    h1.2 (XXREAL_0.th1 (realE ha) (realE hb) h1.1 (by rwa [heq]))⟩

private theorem nat_lt_of_succ_le {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hle : i +ᶜ FUNCT_3.one ≤ᵉ j) : i <ᵉ j :=
  lt_of_lt_of_le (nat_isReal hi) (nat_isReal (NAT_1.add_isNatural hi one_isNat))
    (nat_isReal hj) (lt_succ_nat hi) hle

private theorem one_le_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one := by
  have h := (XREAL_1.th6 zero_isReal (nat_isReal hi) one_isReal).mp (nat_zero_le hi)
  rwa [zero_add_c one_isReal] at h

private theorem entry_mem_TR2 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G) :
    MATRIX_1.entry G i j ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  have hi_dom : i ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hil⟩
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj).mpr ⟨h1j, hjw⟩
  exact MATRIX_1.entry_mem hG (ZFMISC_1.th87.mpr ⟨hi_dom, hj_seg⟩)

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem sub_one_add_one {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (i +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = i :=
  (XCMPLX_1.th26 (realC (nat_isReal hi)) (realC one_isReal)).symm

private theorem lseg2_subset (p1 p2 : TarskiSet.{u}) :
    TOPREAL1.LSeg2 p1 p2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier :=
  RLTOPSP1.LSeg_sub _ p1 p2

private theorem lseg2_comm {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p1 p2 = TOPREAL1.LSeg2 p2 p1 := by
  have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hsub : ∀ u v, u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      TOPREAL1.LSeg2 u v ⊆ TOPREAL1.LSeg2 v u := by
    intro u v hu hv z hz
    obtain ⟨r, hr, h0, h1, rfl⟩ := (RLTOPSP1.LSeg_mem hRLS.1 hu hv).mp hz
    have h1r := XREAL_0.sub_isReal one_isReal hr
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hr one_isReal h1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hr one_isReal h0
    have h11r : FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ r) = r := XCMPLX_1.th18 (realC one_isReal) (realC hr)
    refine (RLTOPSP1.LSeg_mem hRLS.1 hv hu).mpr ⟨FUNCT_3.one -ᶜ r, h1r, h1r0, h1r1, ?_⟩
    rw [h11r]
    have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier :=
      fun he => he ⟨u, hu⟩
    have hm1 : STRUCT_0.isElement (RLVECT_1.smul (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct (FUNCT_3.one -ᶜ r) u) (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.toOneSorted :=
      Or.inr ⟨hneE, FUNCT_2.th5 (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct.Mult_isFunctionOf hRLS.1 (ZFMISC_1.th87.mpr ⟨h1r, hu⟩)⟩
    have hm2 : STRUCT_0.isElement (RLVECT_1.smul (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct r v) (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.toOneSorted :=
      Or.inr ⟨hneE, FUNCT_2.th5 (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct.Mult_isFunctionOf hRLS.1 (ZFMISC_1.th87.mpr ⟨hr, hv⟩)⟩
    exact hRLS.2.1 _ _ hm1 hm2
  exact XBOOLE_0.def10.mpr ⟨hsub p1 p2 hp1 hp2, hsub p2 p1 hp2 hp1⟩

private theorem eq_of_le_and_le {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (realE ha) (realE hb) h1 h2

/-- `GOBOARD5:13` (`Th13`): `LSeg(G*(i+1, j), G*(i+1, j+1)) ⊆ v_strip(G, i)`. -/
theorem th13 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hXeq : GOBOARD1.isXEqualInLine G) (hXinc : GOBOARD1.isXIncreasingInColumn G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j)
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) ⊆ v_strip G i := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1i1 := one_le_succ_nat hi
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have h1j1 := one_le_succ_nat hj
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hp1 := entry_mem_TR2 hG hi1N hj h1i1 hi1l h1j hjw.1
  have hp2 := entry_mem_TR2 hG hi1N hj1N h1i1 hi1l h1j1 hj1w
  have hc1_eq : EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) =
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
    rw [th2 hG hXeq hi1N hj h1j hjw.1 h1i1 hi1l, th2 hG hXeq hi1N hj1N h1j1 hj1w h1i1 hi1l]
  intro p hp
  have hpTR := lseg2_subset _ _ p hp
  have hle_c1 : EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) ≤ᵉ
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
    rw [hc1_eq]; exact XXREAL_0.le_refl (realE (coord1_isReal hp2))
  have ⟨hge, hle⟩ := TOPREAL1.th3 hp1 hp2 hle_c1 hp
  rw [← hc1_eq] at hle
  by_cases hi0 : i = (∅ : TarskiSet.{u})
  · subst hi0
    rw [th10 hG hne hXeq hj h1j hjw.1]
    rw [zero_add_c one_isReal] at hle
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hle⟩
  · have h1i := one_le_of_pos_nat hi hi0
    rw [th8 hG hXeq hi hj h1i hil h1j hjw.1]
    have hlt := th3 hG hXinc hi hi1N hj h1j hjw.1 h1i (lt_succ_nat hi) hi1l
    have hp1_eq := eq_of_le_and_le (coord1_isReal hp1) (coord1_isReal hpTR) hge hle
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, by rw [← hp1_eq]; exact hlt.1, hle⟩

/-- `GOBOARD5:14` (`Th14`): `LSeg(G*(i, j), G*(i, j+1)) ⊆ v_strip(G, i)`. -/
theorem th14 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hXeq : GOBOARD1.isXEqualInLine G) (hXinc : GOBOARD1.isXIncreasingInColumn G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i j)
      (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) ⊆ v_strip G i := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1j1 := one_le_succ_nat hj
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hp1 := entry_mem_TR2 hG hi hj h1i hil h1j hjw.1
  have hp2 := entry_mem_TR2 hG hi hj1N h1i hil h1j1 hj1w
  have hc1_eq : EUCLID.coord1 (MATRIX_1.entry G i j) =
      EUCLID.coord1 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) := by
    rw [th2 hG hXeq hi hj h1j hjw.1 h1i hil, th2 hG hXeq hi hj1N h1j1 hj1w h1i hil]
  intro p hp
  have hpTR := lseg2_subset _ _ p hp
  have hle_c1 : EUCLID.coord1 (MATRIX_1.entry G i j) ≤ᵉ
      EUCLID.coord1 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) := by
    rw [hc1_eq]; exact XXREAL_0.le_refl (realE (coord1_isReal hp2))
  have ⟨hge, hle⟩ := TOPREAL1.th3 hp1 hp2 hle_c1 hp
  rw [← hc1_eq] at hle
  by_cases hieq : i = FINSEQ_1.len G
  · subst hieq
    rw [th9 hG hne hXeq hj h1j hjw.1]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hge⟩
  · have hilt : i <ᵉ FINSEQ_1.len G := ⟨hil, hieq⟩
    have hi1N := NAT_1.add_isNatural hi one_isNat
    have hi1l := nat_succ_le_of_lt hi hlN hilt
    rw [th8 hG hXeq hi hj h1i hilt h1j hjw.1]
    have hlt := th3 hG hXinc hi hi1N hj h1j hjw.1 h1i (lt_succ_nat hi) hi1l
    have hp1_eq := eq_of_le_and_le (coord1_isReal hp1) (coord1_isReal hpTR) hge hle
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hge, by rw [← hp1_eq]; exact hlt.1⟩

/-- `GOBOARD5:15` (`Th15`): `LSeg(G*(i, j+1), G*(i+1, j+1)) ⊆ h_strip(G, j)`. -/
theorem th15 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hYeq : GOBOARD1.isYEqualInColumn G) (hYinc : GOBOARD1.isYIncreasingInLine G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hjw : j <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one))
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) ⊆ h_strip G j := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1i1 := one_le_succ_nat hi
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have h1j1 := one_le_succ_nat hj
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hp1 := entry_mem_TR2 hG hi hj1N h1i hil.1 h1j1 hj1w
  have hp2 := entry_mem_TR2 hG hi1N hj1N h1i1 hi1l h1j1 hj1w
  have hc2_eq : EUCLID.coord2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
    rw [th1 hG hYeq hi hj1N h1j1 hj1w h1i hil.1, th1 hG hYeq hi1N hj1N h1j1 hj1w h1i1 hi1l]
  intro p hp
  have hpTR := lseg2_subset _ _ p hp
  have hle_c2 : EUCLID.coord2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) ≤ᵉ
      EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
    rw [hc2_eq]; exact XXREAL_0.le_refl (realE (coord2_isReal hp2))
  have ⟨hge, hle⟩ := TOPREAL1.th4 hp1 hp2 hle_c2 hp
  rw [← hc2_eq] at hle
  by_cases hj0 : j = (∅ : TarskiSet.{u})
  · subst hj0
    rw [th7 hG hne hYeq hi h1i hil.1]
    rw [zero_add_c one_isReal] at hle
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hle⟩
  · have h1j := one_le_of_pos_nat hj hj0
    rw [th5 hG hYeq hi hj h1j hjw h1i hil.1]
    have hlt := th4 hG hYinc hi hj hj1N h1j (lt_succ_nat hj) hj1w h1i hil.1
    have hp2_eq := eq_of_le_and_le (coord2_isReal hp1) (coord2_isReal hpTR) hge hle
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, by rw [← hp2_eq]; exact hlt.1, hle⟩

/-- `GOBOARD5:16` (`Th16`): `LSeg(G*(i, j), G*(i+1, j)) ⊆ h_strip(G, j)`. -/
theorem th16 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hYeq : GOBOARD1.isYEqualInColumn G) (hYinc : GOBOARD1.isYIncreasingInLine G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i j)
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) ⊆ h_strip G j := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1i1 := one_le_succ_nat hi
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have hp1 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw
  have hp2 := entry_mem_TR2 hG hi1N hj h1i1 hi1l h1j hjw
  have hc2_eq : EUCLID.coord2 (MATRIX_1.entry G i j) =
      EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) := by
    rw [th1 hG hYeq hi hj h1j hjw h1i hil.1, th1 hG hYeq hi1N hj h1j hjw h1i1 hi1l]
  intro p hp
  have hpTR := lseg2_subset _ _ p hp
  have hle_c2 : EUCLID.coord2 (MATRIX_1.entry G i j) ≤ᵉ
      EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) := by
    rw [hc2_eq]; exact XXREAL_0.le_refl (realE (coord2_isReal hp2))
  have ⟨hge, hle⟩ := TOPREAL1.th4 hp1 hp2 hle_c2 hp
  rw [← hc2_eq] at hle
  by_cases hjeq : j = MATRIX_1.width G
  · subst hjeq
    rw [th6 hG hne hYeq hi h1i hil.1]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hge⟩
  · have hjlt : j <ᵉ MATRIX_1.width G := ⟨hjw, hjeq⟩
    have hj1N := NAT_1.add_isNatural hj one_isNat
    have hj1w := nat_succ_le_of_lt hj hwN hjlt
    rw [th5 hG hYeq hi hj h1j hjlt h1i hil.1]
    have hlt := th4 hG hYinc hi hj hj1N h1j (lt_succ_nat hj) hj1w h1i hil.1
    have hp2_eq := eq_of_le_and_le (coord2_isReal hp1) (coord2_isReal hpTR) hge hle
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hge, by rw [← hp2_eq]; exact hlt.1⟩

/-- `GOBOARD5:17` (`Th17`): `LSeg(G*(i, j), G*(i, j+1)) ⊆ h_strip(G, j)`. -/
theorem th17 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hYeq : GOBOARD1.isYEqualInColumn G) (hYinc : GOBOARD1.isYIncreasingInLine G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i j)
      (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) ⊆ h_strip G j := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hwN := MATRIX_1.width_isNatural G
  have hjw := nat_lt_of_succ_le hj hwN hj1w
  have hp1 := entry_mem_TR2 hG hi hj h1i hil h1j hjw.1
  have hp2 := entry_mem_TR2 hG hi hj1N h1i hil (one_le_succ_nat hj) hj1w
  have hlt := th4 hG hYinc hi hj hj1N h1j (lt_succ_nat hj) hj1w h1i hil
  intro p hp
  have hpTR := lseg2_subset _ _ p hp
  have ⟨hge, hle⟩ := TOPREAL1.th4 hp1 hp2 hlt.1 hp
  rw [th5 hG hYeq hi hj h1j hjw h1i hil]
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hge, hle⟩

/-- `GOBOARD5:18` (`Th18`): for a Go-board `G`, `LSeg(G*(i+1, j), G*(i+1, j+1)) ⊆ cell(G, i, j)`. -/
theorem th18 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j)
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) ⊆ cell G i j := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1 := th13 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.2 hi hj hil h1j hjw
  have h2 := th17 hG.1 hG.2.2.2.1 hG.2.2.2.2.1 hi1N hj (one_le_succ_nat hi)
    (nat_succ_le_of_lt hi hlN hil) h1j (nat_succ_le_of_lt hj hwN hjw)
  exact XBOOLE_1.th19 h1 h2

/-- `GOBOARD5:19` (`Th19`): for a Go-board `G`, `LSeg(G*(i, j), G*(i, j+1)) ⊆ cell(G, i, j)`. -/
theorem th19 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i j)
      (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) ⊆ cell G i j := by
  have hwN := MATRIX_1.width_isNatural G
  have h1 := th14 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.2 hi hj h1i hil h1j hjw
  have h2 := th17 hG.1 hG.2.2.2.1 hG.2.2.2.2.1 hi hj h1i hil h1j (nat_succ_le_of_lt hj hwN hjw)
  exact XBOOLE_1.th19 h1 h2

/-- `GOBOARD5:20` (`Th20`): `LSeg(G*(i, j), G*(i+1, j)) ⊆ v_strip(G, i)`. -/
theorem th20 {G i j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hXeq : GOBOARD1.isXEqualInLine G) (hXinc : GOBOARD1.isXIncreasingInColumn G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i j)
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) ⊆ v_strip G i := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have hil := nat_lt_of_succ_le hi hlN hi1l
  have hp1 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw
  have hp2 := entry_mem_TR2 hG hi1N hj (one_le_succ_nat hi) hi1l h1j hjw
  have hlt := th3 hG hXinc hi hi1N hj h1j hjw h1i (lt_succ_nat hi) hi1l
  intro p hp
  have hpTR := lseg2_subset _ _ p hp
  have ⟨hge, hle⟩ := TOPREAL1.th3 hp1 hp2 hlt.1 hp
  rw [th8 hG hXeq hi hj h1i hil h1j hjw]
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpTR, hge, hle⟩

/-- `GOBOARD5:21` (`Th21`): for a Go-board `G`, `LSeg(G*(i, j+1), G*(i+1, j+1)) ⊆ cell(G, i, j)`. -/
theorem th21 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hjw : j <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one))
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) ⊆ cell G i j := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1 := th20 hG.1 hG.2.2.1 hG.2.2.2.2.2 hi hj1N (one_le_succ_nat hj)
    (nat_succ_le_of_lt hj hwN hjw) h1i (nat_succ_le_of_lt hi hlN hil)
  have h2 := th15 hG.1 hG.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hi hj hjw h1i hil
  exact XBOOLE_1.th19 h1 h2

/-- `GOBOARD5:22` (`Th22`): for a Go-board `G`, `LSeg(G*(i, j), G*(i+1, j)) ⊆ cell(G, i, j)`. -/
theorem th22 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i j)
      (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) ⊆ cell G i j := by
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have h1 := th20 hG.1 hG.2.2.1 hG.2.2.2.2.2 hi hj h1j hjw h1i (nat_succ_le_of_lt hi hlN hil)
  have h2 := th16 hG.1 hG.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hi hj h1j hjw h1i hil
  exact XBOOLE_1.th19 h1 h2

/-- `GOBOARD5:23` (`Th23`): `v_strip(G, i) ∩ v_strip(G, i+1) = { q | q`1 = G*(i+1, 1)`1 }`. -/
theorem th23 {G i : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hXeq : GOBOARD1.isXEqualInLine G) (hXinc : GOBOARD1.isXIncreasingInColumn G)
    (hi : ORDINAL1.isNatural i) (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G) :
    v_strip G i ∩ v_strip G (i +ᶜ FUNCT_3.one) =
      AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun q =>
        EUCLID.coord1 q = EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1
  have ⟨_, h1w⟩ := non_empty_yielding_pos hG hne
  have hil := nat_lt_of_succ_le hi hlN hi1l
  have h1i1 := one_le_succ_nat hi
  have hent := entry_mem_TR2 hG hi1N one_isNat h1i1 hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  refine XBOOLE_0.def10.mpr ⟨?_, ?_⟩
  · intro x hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    have hxTR := v_strip_subset G i x hx1
    have hle_right : EUCLID.coord1 x ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
      by_cases hi0 : i = (∅ : TarskiSet.{u})
      · subst hi0; rw [th10 hG hne hXeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w] at hx1
        rw [zero_add_c one_isReal]; exact ((AXIOMS.sep_iff _ _ _).mp hx1).2
      · have h1i := one_le_of_pos_nat hi hi0
        rw [th8 hG hXeq hi one_isNat h1i hil (XXREAL_0.le_refl (realE one_isReal)) h1w] at hx1
        exact ((AXIOMS.sep_iff _ _ _).mp hx1).2.2
    have hge_left : EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) ≤ᵉ EUCLID.coord1 x := by
      by_cases heq : i +ᶜ FUNCT_3.one = FINSEQ_1.len G
      · rw [heq, th9 hG hne hXeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w] at hx2
        rw [heq]; exact ((AXIOMS.sep_iff _ _ _).mp hx2).2
      · have hlt : i +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len G := ⟨hi1l, heq⟩
        rw [th8 hG hXeq hi1N one_isNat h1i1 hlt (XXREAL_0.le_refl (realE one_isReal)) h1w] at hx2
        exact ((AXIOMS.sep_iff _ _ _).mp hx2).2.1
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, eq_of_le_and_le (coord1_isReal hxTR) (coord1_isReal hent) hle_right hge_left⟩
  · intro x hx
    have ⟨hxTR, hxeq⟩ := (AXIOMS.sep_iff _ _ _).mp hx
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨?_, ?_⟩
    · by_cases hi0 : i = (∅ : TarskiSet.{u})
      · subst hi0; rw [th10 hG hne hXeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w]
        rw [zero_add_c one_isReal] at hxeq hent
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord1_isReal hent))⟩
      · have h1i := one_le_of_pos_nat hi hi0
        rw [th8 hG hXeq hi one_isNat h1i hil (XXREAL_0.le_refl (realE one_isReal)) h1w]
        have hlt := th3 hG hXinc hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact hlt.1, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord1_isReal hent))⟩
    · by_cases heq : i +ᶜ FUNCT_3.one = FINSEQ_1.len G
      · rw [heq, th9 hG hne hXeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w]
        rw [heq] at hxeq
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord1_isReal (by rwa [← heq])))⟩
      · have hlt : i +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len G := ⟨hi1l, heq⟩
        have hi2N := NAT_1.add_isNatural hi1N one_isNat
        have hi2l := nat_succ_le_of_lt hi1N hlN hlt
        rw [th8 hG hXeq hi1N one_isNat h1i1 hlt (XXREAL_0.le_refl (realE one_isReal)) h1w]
        have hlt2 := th3 hG hXinc hi1N hi2N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i1 (lt_succ_nat hi1N) hi2l
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord1_isReal hent)), by rw [hxeq]; exact hlt2.1⟩

/-- `GOBOARD5:24` (`Th24`): `h_strip(G, j) ∩ h_strip(G, j+1) = { q | q`2 = G*(1, j+1)`2 }`. -/
theorem th24 {G j : TarskiSet.{u}}
    (hG : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G)
    (hne : ¬ RELAT_1.isEmptyYieldingSet G)
    (hYeq : GOBOARD1.isYEqualInColumn G) (hYinc : GOBOARD1.isYIncreasingInLine G)
    (hj : ORDINAL1.isNatural j) (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    h_strip G j ∩ h_strip G (j +ᶜ FUNCT_3.one) =
      AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun q =>
        EUCLID.coord2 q = EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hwN := MATRIX_1.width_isNatural G
  have ⟨h1l, _⟩ := non_empty_yielding_pos hG hne
  have hjw := nat_lt_of_succ_le hj hwN hj1w
  have h1j1 := one_le_succ_nat hj
  have hent := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l h1j1 hj1w
  refine XBOOLE_0.def10.mpr ⟨?_, ?_⟩
  · intro x hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    have hxTR := h_strip_subset G j x hx1
    have hle_top : EUCLID.coord2 x ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
      by_cases hj0 : j = (∅ : TarskiSet.{u})
      · subst hj0; rw [th7 hG hne hYeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l] at hx1
        rw [zero_add_c one_isReal]; exact ((AXIOMS.sep_iff _ _ _).mp hx1).2
      · have h1j := one_le_of_pos_nat hj hj0
        rw [th5 hG hYeq one_isNat hj h1j hjw (XXREAL_0.le_refl (realE one_isReal)) h1l] at hx1
        exact ((AXIOMS.sep_iff _ _ _).mp hx1).2.2
    have hge_bot : EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) ≤ᵉ EUCLID.coord2 x := by
      by_cases heq : j +ᶜ FUNCT_3.one = MATRIX_1.width G
      · rw [heq, th6 hG hne hYeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l] at hx2
        rw [heq]; exact ((AXIOMS.sep_iff _ _ _).mp hx2).2
      · have hlt : j +ᶜ FUNCT_3.one <ᵉ MATRIX_1.width G := ⟨hj1w, heq⟩
        rw [th5 hG hYeq one_isNat hj1N h1j1 hlt (XXREAL_0.le_refl (realE one_isReal)) h1l] at hx2
        exact ((AXIOMS.sep_iff _ _ _).mp hx2).2.1
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, eq_of_le_and_le (coord2_isReal hxTR) (coord2_isReal hent) hle_top hge_bot⟩
  · intro x hx
    have ⟨hxTR, hxeq⟩ := (AXIOMS.sep_iff _ _ _).mp hx
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨?_, ?_⟩
    · by_cases hj0 : j = (∅ : TarskiSet.{u})
      · subst hj0; rw [th7 hG hne hYeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l]
        rw [zero_add_c one_isReal] at hxeq hent
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord2_isReal hent))⟩
      · have h1j := one_le_of_pos_nat hj hj0
        rw [th5 hG hYeq one_isNat hj h1j hjw (XXREAL_0.le_refl (realE one_isReal)) h1l]
        have hlt := th4 hG hYinc one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact hlt.1, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord2_isReal hent))⟩
    · by_cases heq : j +ᶜ FUNCT_3.one = MATRIX_1.width G
      · rw [heq, th6 hG hne hYeq one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l]
        rw [heq] at hxeq
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord2_isReal (by rwa [← heq])))⟩
      · have hlt : j +ᶜ FUNCT_3.one <ᵉ MATRIX_1.width G := ⟨hj1w, heq⟩
        have hj2N := NAT_1.add_isNatural hj1N one_isNat
        have hj2w := nat_succ_le_of_lt hj1N hwN hlt
        rw [th5 hG hYeq one_isNat hj1N h1j1 hlt (XXREAL_0.le_refl (realE one_isReal)) h1l]
        have hlt2 := th4 hG hYinc one_isNat hj1N hj2N h1j1 (lt_succ_nat hj1N) hj2w (XXREAL_0.le_refl (realE one_isReal)) h1l
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, by rw [hxeq]; exact XXREAL_0.le_refl (realE (coord2_isReal hent)), by rw [hxeq]; exact hlt2.1⟩

/-- `GOBOARD5:25` (`Th25`): `cell(G, i, j) ∩ cell(G, i+1, j) = LSeg(G*(i+1, j), G*(i+1, j+1))`. -/
theorem th25 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    cell G i j ∩ cell G (i +ᶜ FUNCT_3.one) j =
      TOPREAL1.LSeg2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j)
        (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1i1 := one_le_succ_nat hi
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have h1j1 := one_le_succ_nat hj
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hp1 := entry_mem_TR2 hG.1 hi1N hj h1i1 hi1l h1j hjw.1
  have hp2 := entry_mem_TR2 hG.1 hi1N hj1N h1i1 hi1l h1j1 hj1w
  refine XBOOLE_0.def10.mpr ⟨?_, ?_⟩
  · intro x hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    have ⟨hv1, hh1⟩ := (XBOOLE_0.def4 _ _ _).mp hx1
    have ⟨hv2, _⟩ := (XBOOLE_0.def4 _ _ _).mp hx2
    have hvv : x ∈ v_strip G i ∩ v_strip G (i +ᶜ FUNCT_3.one) := (XBOOLE_0.def4 _ _ _).mpr ⟨hv1, hv2⟩
    rw [th23 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.2 hi hi1l] at hvv
    have ⟨hxTR, hxc1⟩ := (AXIOMS.sep_iff _ _ _).mp hvv
    rw [← th2 hG.1 hG.2.2.1 hi1N hj h1j hjw.1 h1i1 hi1l] at hxc1
    rw [th5 hG.1 hG.2.2.2.1 hi1N hj h1j hjw h1i1 hi1l] at hh1
    have ⟨_, hge2, hle2⟩ := (AXIOMS.sep_iff _ _ _).mp hh1
    have hlt2 := th4 hG.1 hG.2.2.2.2.1 hi1N hj hj1N h1j (lt_succ_nat hj) hj1w h1i1 hi1l
    have hsep := TOPREAL3.th9 (coord1_isReal hp1) (coord2_isReal hp1) (coord2_isReal hp2) hlt2.1
    have hc1_eq : EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) =
        EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
      rw [th2 hG.1 hG.2.2.1 hi1N hj h1j hjw.1 h1i1 hi1l, th2 hG.1 hG.2.2.1 hi1N hj1N h1j1 hj1w h1i1 hi1l]
    have hp1_pt := (EUCLID.th53 hp1).symm
    have hp2_pt : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j))
        (EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))) =
        MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) := by
      rw [hc1_eq]; exact (EUCLID.th53 hp2).symm
    rw [hp1_pt, hp2_pt] at hsep
    rw [← hsep]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, hxc1, hge2, hle2⟩
  · exact XBOOLE_1.th19 (th18 hG hi hj hil h1j hjw) (th19 hG hi1N hj h1i1 hi1l h1j hjw)

/-- `GOBOARD5:26` (`Th26`): `cell(G, i, j) ∩ cell(G, i, j+1) = LSeg(G*(i, j+1), G*(i+1, j+1))`. -/
theorem th26 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hjw : j <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    cell G i j ∩ cell G i (j +ᶜ FUNCT_3.one) =
      TOPREAL1.LSeg2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one))
        (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1i1 := one_le_succ_nat hi
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have h1j1 := one_le_succ_nat hj
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hp1 := entry_mem_TR2 hG.1 hi hj1N h1i hil.1 h1j1 hj1w
  have hp2 := entry_mem_TR2 hG.1 hi1N hj1N h1i1 hi1l h1j1 hj1w
  refine XBOOLE_0.def10.mpr ⟨?_, ?_⟩
  · intro x hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    have ⟨hv1, hh1⟩ := (XBOOLE_0.def4 _ _ _).mp hx1
    have ⟨_, hh2⟩ := (XBOOLE_0.def4 _ _ _).mp hx2
    have hhh : x ∈ h_strip G j ∩ h_strip G (j +ᶜ FUNCT_3.one) := (XBOOLE_0.def4 _ _ _).mpr ⟨hh1, hh2⟩
    rw [th24 hG.1 hG.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hj hj1w] at hhh
    have ⟨hxTR, hxc2⟩ := (AXIOMS.sep_iff _ _ _).mp hhh
    rw [← th1 hG.1 hG.2.2.2.1 hi hj1N h1j1 hj1w h1i hil.1] at hxc2
    rw [th8 hG.1 hG.2.2.1 hi hj1N h1i hil h1j1 hj1w] at hv1
    have ⟨_, hge1, hle1⟩ := (AXIOMS.sep_iff _ _ _).mp hv1
    have hlt1 := th3 hG.1 hG.2.2.2.2.2 hi hi1N hj1N h1j1 hj1w h1i (lt_succ_nat hi) hi1l
    have hsep := TOPREAL3.th10 (coord2_isReal hp1) (coord1_isReal hp1) (coord1_isReal hp2) hlt1.1
    have hc2_eq : EUCLID.coord2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) =
        EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) := by
      rw [th1 hG.1 hG.2.2.2.1 hi hj1N h1j1 hj1w h1i hil.1, th1 hG.1 hG.2.2.2.1 hi1N hj1N h1j1 hj1w h1i1 hi1l]
    have hp1_pt := (EUCLID.th53 hp1).symm
    have hp2_pt : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))
        (EUCLID.coord2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one))) =
        MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) := by
      rw [hc2_eq]; exact (EUCLID.th53 hp2).symm
    rw [hp1_pt, hp2_pt] at hsep
    rw [← hsep]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxTR, hxc2, hge1, hle1⟩
  · exact XBOOLE_1.th19 (th21 hG hi hj hjw h1i hil) (th22 hG hi hj1N h1i hil h1j1 hj1w)

/-- `GOBOARD5:27` (`Th27`): upward step `(i+1, j) → (i+1, j+1)`. -/
theorem th27 {f k i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k) (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)
    (hij1 : TARSKI.pair (i +ᶜ FUNCT_3.one) j ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hij2 : TARSKI.pair (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hfk : PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) j)
    (hfk1 : PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) :
    left_cell f k = cell (GOBOARD2.GoB_seq f) i j ∧
    right_cell f k = cell (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) j := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hl := left_cell_spec hf hne hstd hk h1k hk1 (i +ᶜ FUNCT_3.one) j (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)
    hi1N hj hi1N hj1N hij1 hij2 hfk hfk1
  have hr := right_cell_spec hf hne hstd hk h1k hk1 (i +ᶜ FUNCT_3.one) j (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)
    hi1N hj hi1N hj1N hij1 hij2 hfk hfk1
  have hne_i : i +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one ≠ i +ᶜ FUNCT_3.one := (lt_succ_nat hi1N).2.symm
  have hne_j : j ≠ j +ᶜ FUNCT_3.one := (lt_succ_nat hj).2
  have hne_j2 : j ≠ j +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one :=
    (lt_of_lt_of_le (nat_isReal hj) (nat_isReal hj1N) (nat_isReal (NAT_1.add_isNatural hj1N one_isNat)) (lt_succ_nat hj) (lt_succ_nat hj1N).1).2
  constructor
  · rcases hl with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
    · rwa [sub_one_add_one hi] at h
    · exact absurd h hne_i
    · exact absurd h.symm hne_i
    · exact absurd h hne_j2
  · rcases hr with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
    · exact h
    · exact absurd h hne_i
    · exact absurd h.symm hne_i
    · exact absurd h hne_j2

/-- `GOBOARD5:28` (`Th28`): rightward step `(i, j+1) → (i+1, j+1)`. -/
theorem th28 {f k i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k) (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)
    (hij1 : TARSKI.pair i (j +ᶜ FUNCT_3.one) ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hij2 : TARSKI.pair (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hfk : PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) i (j +ᶜ FUNCT_3.one))
    (hfk1 : PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) :
    left_cell f k = cell (GOBOARD2.GoB_seq f) i (j +ᶜ FUNCT_3.one) ∧
    right_cell f k = cell (GOBOARD2.GoB_seq f) i j := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hl := left_cell_spec hf hne hstd hk h1k hk1 i (j +ᶜ FUNCT_3.one) (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)
    hi hj1N hi1N hj1N hij1 hij2 hfk hfk1
  have hr := right_cell_spec hf hne hstd hk h1k hk1 i (j +ᶜ FUNCT_3.one) (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)
    hi hj1N hi1N hj1N hij1 hij2 hfk hfk1
  have hne_i : i ≠ i +ᶜ FUNCT_3.one := (lt_succ_nat hi).2
  have hne_i2 : i ≠ i +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one :=
    (lt_of_lt_of_le (nat_isReal hi) (nat_isReal hi1N) (nat_isReal (NAT_1.add_isNatural hi1N one_isNat)) (lt_succ_nat hi) (lt_succ_nat hi1N).1).2
  constructor
  · rcases hl with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact absurd h hne_i
    · exact h
    · exact absurd h hne_i2
    · exact absurd h hne_i
  · rcases hr with ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact absurd h hne_i
    · rwa [sub_one_add_one hj] at h
    · exact absurd h hne_i2
    · exact absurd h hne_i

/-- `GOBOARD5:29` (`Th29`): leftward step `(i+1, j+1) → (i, j+1)`. -/
theorem th29 {f k i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k) (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)
    (hij1 : TARSKI.pair i (j +ᶜ FUNCT_3.one) ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hij2 : TARSKI.pair (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hfk : PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))
    (hfk1 : PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) i (j +ᶜ FUNCT_3.one)) :
    left_cell f k = cell (GOBOARD2.GoB_seq f) i j ∧
    right_cell f k = cell (GOBOARD2.GoB_seq f) i (j +ᶜ FUNCT_3.one) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hl := left_cell_spec hf hne hstd hk h1k hk1 (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) i (j +ᶜ FUNCT_3.one)
    hi1N hj1N hi hj1N hij2 hij1 hfk hfk1
  have hr := right_cell_spec hf hne hstd hk h1k hk1 (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) i (j +ᶜ FUNCT_3.one)
    hi1N hj1N hi hj1N hij2 hij1 hfk hfk1
  have hne_i : i +ᶜ FUNCT_3.one ≠ i := (lt_succ_nat hi).2.symm
  have hne_i2 : i +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one ≠ i :=
    (lt_of_lt_of_le (nat_isReal hi) (nat_isReal hi1N) (nat_isReal (NAT_1.add_isNatural hi1N one_isNat)) (lt_succ_nat hi) (lt_succ_nat hi1N).1).2.symm
  constructor
  · rcases hl with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
    · exact absurd h hne_i
    · exact absurd h hne_i2
    · rwa [sub_one_add_one hj] at h
    · exact absurd h hne_i
  · rcases hr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩
    · exact absurd h hne_i
    · exact absurd h hne_i2
    · exact h
    · exact absurd h hne_i

/-- `GOBOARD5:30` (`Th30`): downward step `(i+1, j+1) → (i+1, j)`. -/
theorem th30 {f k i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k) (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)
    (hij1 : TARSKI.pair (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hij2 : TARSKI.pair (i +ᶜ FUNCT_3.one) j ∈ MATRIX_1.Indices (GOBOARD2.GoB_seq f))
    (hfk : PARTFUN1.apply_at f k = MATRIX_1.entry (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))
    (hfk1 : PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) = MATRIX_1.entry (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) j) :
    left_cell f k = cell (GOBOARD2.GoB_seq f) (i +ᶜ FUNCT_3.one) j ∧
    right_cell f k = cell (GOBOARD2.GoB_seq f) i j := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hl := left_cell_spec hf hne hstd hk h1k hk1 (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) (i +ᶜ FUNCT_3.one) j
    hi1N hj1N hi1N hj hij1 hij2 hfk hfk1
  have hr := right_cell_spec hf hne hstd hk h1k hk1 (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one) (i +ᶜ FUNCT_3.one) j
    hi1N hj1N hi1N hj hij1 hij2 hfk hfk1
  have hne_i : i +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one ≠ i +ᶜ FUNCT_3.one := (lt_succ_nat hi1N).2.symm
  have hne_j2 : j +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one ≠ j :=
    (lt_of_lt_of_le (nat_isReal hj) (nat_isReal hj1N) (nat_isReal (NAT_1.add_isNatural hj1N one_isNat)) (lt_succ_nat hj) (lt_succ_nat hj1N).1).2.symm
  constructor
  · rcases hl with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
    · exact absurd h hne_j2
    · exact absurd h hne_i
    · exact absurd h.symm hne_i
    · exact h
  · rcases hr with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩
    · exact absurd h hne_j2
    · exact absurd h hne_i
    · exact absurd h.symm hne_i
    · rwa [sub_one_add_one hi] at h

/-- `GOBOARD5:31` (`Th31`): `left_cell(f, k) ∩ right_cell(f, k) = LSeg(f, k)`. -/
theorem th31 {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hstd : isStandard f)
    (hk : ORDINAL1.isNatural k)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (hk1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    left_cell f k ∩ right_cell f k =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
  have hG := GOBOARD2.GoB_seq_isGoBoard hf hne
  have hlG := FINSEQ_1.len_isNatural hG.1.1.1
  have hwG := MATRIX_1.width_isNatural (GOBOARD2.GoB_seq f)
  have hlf := FINSEQ_1.len_isNatural hf.1
  have hk1N := NAT_1.add_isNatural hk one_isNat
  have hkl : k ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1N)) (realE (nat_isReal hlf)) (le_succ_nat hk) hk1
  have hk_dom : k ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkl⟩
  have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk1N).mpr ⟨one_le_succ_nat hk, hk1⟩
  obtain ⟨i1, j1, hi1, hj1, hij1, hfk⟩ := th11 hf hne hk hk_dom
  obtain ⟨i2, j2, hi2, hj2, hij2, hfk1⟩ := th11 hf hne hk1N hk1_dom
  have habs := th12 hf hne hstd hk hk_dom hk1_dom hij1 hij2 hfk hfk1
  have ⟨hi1_dom, hj1_seg⟩ := ZFMISC_1.th87.mp hij1
  rw [← FINSEQ_1.def3 hG.1.1.1] at hi1_dom
  have ⟨h1i1, hi1l⟩ := (FINSEQ_1.th1 hi1).mp hi1_dom
  have ⟨h1j1, hj1w⟩ := (FINSEQ_1.th1 hj1).mp hj1_seg
  have ⟨hi2_dom, hj2_seg⟩ := ZFMISC_1.th87.mp hij2
  rw [← FINSEQ_1.def3 hG.1.1.1] at hi2_dom
  have ⟨h1i2, hi2l⟩ := (FINSEQ_1.th1 hi2).mp hi2_dom
  have ⟨h1j2, hj2w⟩ := (FINSEQ_1.th1 hj2).mp hj2_seg
  have hiN : ORDINAL1.isNatural (i1 -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hi1 h1i1
  have hi_eq : (i1 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = i1 :=
    (XCMPLX_1.th27 (realC (nat_isReal hi1)) (realC one_isReal)).symm
  have hjN : ORDINAL1.isNatural (j1 -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hj1 h1j1
  have hj_eq : (j1 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = j1 :=
    (XCMPLX_1.th27 (realC (nat_isReal hj1)) (realC one_isReal)).symm
  have hil : i1 -ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len (GOBOARD2.GoB_seq f) :=
    nat_lt_of_succ_le hiN hlG (by rw [hi_eq]; exact hi1l)
  have hjw : j1 -ᶜ FUNCT_3.one <ᵉ MATRIX_1.width (GOBOARD2.GoB_seq f) :=
    nat_lt_of_succ_le hjN hwG (by rw [hj_eq]; exact hj1w)
  have hlseg : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f k) (PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one)) := by
    unfold TOPREAL1.LSegSeq; rw [ite_eq_left ⟨h1k, hk1⟩]
  rw [hlseg, hfk, hfk1]
  rcases abs_sub_add_abs_sub_eq_one hi1 hj1 hi2 hj2 habs with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    have hj1lt := nat_lt_of_succ_le hj1 hwG hj2w
    have ⟨hl, hr⟩ := th27 hf hne hstd hk hiN hj1 h1k hk1 (by rwa [hi_eq]) (by rwa [hi_eq]) (by rwa [hi_eq]) (by rwa [hi_eq])
    rw [hl, hr, th25 hG hiN hj1 hil h1j1 hj1lt, hi_eq]
  · subst h1; subst h2
    have hi1lt := nat_lt_of_succ_le hi1 hlG hi2l
    have ⟨hl, hr⟩ := th28 hf hne hstd hk hi1 hjN h1k hk1 (by rwa [hj_eq]) (by rwa [hj_eq]) (by rwa [hj_eq]) (by rwa [hj_eq])
    rw [hl, hr, XBOOLE_0.inter_comm, th26 hG hi1 hjN hjw h1i1 hi1lt, hj_eq]
  · subst h1; subst h2
    have hi2lt := nat_lt_of_succ_le hi2 hlG hi1l
    have ⟨hl, hr⟩ := th29 hf hne hstd hk hi2 hjN h1k hk1 (by rwa [hj_eq]) (by rwa [hj_eq]) (by rwa [hj_eq]) (by rwa [hj_eq])
    rw [hl, hr, th26 hG hi2 hjN hjw h1i2 hi2lt, hj_eq]
    exact lseg2_comm (MATRIX_1.entry_mem hG.1 hij2) (MATRIX_1.entry_mem hG.1 hij1)
  · subst h1; subst h2
    have hj2lt := nat_lt_of_succ_le hj2 hwG hj1w
    have ⟨hl, hr⟩ := th30 hf hne hstd hk hiN hj2 h1k hk1 (by rwa [hi_eq]) (by rwa [hi_eq]) (by rwa [hi_eq]) (by rwa [hi_eq])
    rw [hl, hr, XBOOLE_0.inter_comm, th25 hG hiN hj2 hil h1j2 hj2lt, hi_eq]
    exact lseg2_comm (MATRIX_1.entry_mem hG.1 hij2) (MATRIX_1.entry_mem hG.1 hij1)

/-! ## Section 4: Existence Cluster Registration (`GOBOARD5` registration after `Def5`) -/

private theorem num3_eq : (CARD_1.num3 : TarskiSet.{u}) = CARD_1.num2 +ᶜ FUNCT_3.one := by
  have h := NAT_1.th38 EUCLID.two_isNatural
  have h3 : (CARD_1.num3 : TarskiSet.{u}) = ORDINAL1.succ CARD_1.num2 := rfl
  rw [h3, h]

private theorem num4_eq : (CARD_1.num4 : TarskiSet.{u}) = CARD_1.num3 +ᶜ FUNCT_3.one := by
  have h3N : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) := ORDINAL1.succ_isNatural EUCLID.two_isNatural
  have h := NAT_1.th38 h3N
  have h4 : (CARD_1.num4 : TarskiSet.{u}) = ORDINAL1.succ CARD_1.num3 := rfl
  rw [h4, h]

private theorem num5_eq : (CARD_1.num5 : TarskiSet.{u}) = CARD_1.num4 +ᶜ FUNCT_3.one := by
  have h4N : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) :=
    ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural EUCLID.two_isNatural)
  have h := NAT_1.th38 h4N
  have h5 : (CARD_1.num5 : TarskiSet.{u}) = ORDINAL1.succ CARD_1.num4 := rfl
  rw [h5, h]

private theorem num3_isNat : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural EUCLID.two_isNatural
private theorem num4_isNat : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural num3_isNat
private theorem num5_isNat : ORDINAL1.isNatural (CARD_1.num5 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural num4_isNat

private theorem nat_cases_le2 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (h2 : k ≤ᵉ CARD_1.num2) :
    k = FUNCT_3.one ∨ k = CARD_1.num2 := by
  by_cases heq : k = FUNCT_3.one
  · exact Or.inl heq
  · right
    have hlt : (FUNCT_3.one : TarskiSet.{u}) <ᵉ k := ⟨h1, Ne.symm heq⟩
    have h2le : CARD_1.num2 ≤ᵉ k := by
      rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hk hlt
    exact eq_of_le_and_le (nat_isReal hk) two_isReal h2 h2le

private theorem nat_cases_le4 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (h4 : k ≤ᵉ CARD_1.num4) :
    k = FUNCT_3.one ∨ k = CARD_1.num2 ∨ k = CARD_1.num3 ∨ k = CARD_1.num4 := by
  by_cases h1e : k = FUNCT_3.one
  · exact Or.inl h1e
  · have h2le : CARD_1.num2 ≤ᵉ k := by
      rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hk ⟨h1, Ne.symm h1e⟩
    by_cases h2e : k = CARD_1.num2
    · exact Or.inr (Or.inl h2e)
    · have h3le : CARD_1.num3 ≤ᵉ k := by
        rw [num3_eq]; exact nat_succ_le_of_lt EUCLID.two_isNatural hk ⟨h2le, Ne.symm h2e⟩
      by_cases h3e : k = CARD_1.num3
      · exact Or.inr (Or.inr (Or.inl h3e))
      · right; right; right
        have h4le : CARD_1.num4 ≤ᵉ k := by
          rw [num4_eq]; exact nat_succ_le_of_lt num3_isNat hk ⟨h3le, Ne.symm h3e⟩
        exact eq_of_le_and_le (nat_isReal hk) (nat_isReal num4_isNat) h4 h4le

private theorem nat_cases_le5 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k) (h5 : k ≤ᵉ CARD_1.num5) :
    k = FUNCT_3.one ∨ k = CARD_1.num2 ∨ k = CARD_1.num3 ∨ k = CARD_1.num4 ∨ k = CARD_1.num5 := by
  by_cases h5e : k = CARD_1.num5
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5e)))
  · have hlt : k <ᵉ CARD_1.num5 := ⟨h5, h5e⟩
    have hk1 : k +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num4 +ᶜ FUNCT_3.one := by
      rw [← num5_eq]; exact nat_succ_le_of_lt hk num5_isNat hlt
    have hk4 : k ≤ᵉ CARD_1.num4 := (XREAL_1.th6 (nat_isReal hk) (nat_isReal num4_isNat) one_isReal).mpr hk1
    rcases nat_cases_le4 hk h1 hk4 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- `GOBOARD5` existence cluster registration: there exists a non-constant, special,
    unfolded, circular, `s.c.c.`, `standard` non-empty FinSequence of `TOP-REAL 2`. -/
theorem exists_special_circular_standard :
    ∃ f : TarskiSet.{u},
      FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f ∧
      f ≠ (∅ : TarskiSet.{u}) ∧
      ¬ FUNCT_1.isConstant f ∧
      TOPREAL1.isSpecial f ∧
      TOPREAL1.isUnfolded f ∧
      FINSEQ_6.isCircular f ∧
      isSCC f ∧
      isStandard f := by
  let p00 : TarskiSet.{u} := EUCLID.point2 ∅ ∅
  let p01 : TarskiSet.{u} := EUCLID.point2 ∅ FUNCT_3.one
  let p11 : TarskiSet.{u} := EUCLID.point2 FUNCT_3.one FUNCT_3.one
  let p10 : TarskiSet.{u} := EUCLID.point2 FUNCT_3.one ∅
  have hp00 : p00 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  have hp01 : p01 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hp11 : p11 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  have hp10 : p10 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  let f1 : TarskiSet.{u} := FINSEQ_1.tripleSeq p00 p01 p11
  let f2 : TarskiSet.{u} := FINSEQ_1.pairSeq p10 p00
  let f : TarskiSet.{u} := f1 ^ᶠ f2
  have hf1_fs := FINSEQ_1.tripleSeq_isFinSequence p00 p01 p11
  have hf2_fs := FINSEQ_1.pairSeq_isFinSequence p10 p00
  have hlen1 : FINSEQ_1.len f1 = CARD_1.num3 := ((FINSEQ_1.th45 hf1_fs).mp rfl).1
  have hlen2 : FINSEQ_1.len f2 = CARD_1.num2 := ((FINSEQ_1.th44 hf2_fs).mp rfl).1
  have hf1 : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f1 := by
    refine ⟨hf1_fs, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hf1_fs.1.2).mp hy
    rw [← FINSEQ_1.def3 hf1_fs, hlen1] at hk
    have ⟨hkN, h1k, hk3⟩ := (FINSEQ_1.def1 _ _).mp hk
    have h34 : (CARD_1.num3 : TarskiSet.{u}) ≤ᵉ CARD_1.num4 := by rw [num4_eq]; exact le_succ_nat num3_isNat
    rcases nat_cases_le4 hkN h1k (XXREAL_0.th2 (realE (nat_isReal hkN)) (realE (nat_isReal num3_isNat)) (realE (nat_isReal num4_isNat)) hk3 h34) with rfl | rfl | rfl | rfl
    · rw [((FINSEQ_1.th45 hf1_fs).mp rfl).2.1]; exact hp00
    · rw [((FINSEQ_1.th45 hf1_fs).mp rfl).2.2.1]; exact hp01
    · rw [((FINSEQ_1.th45 hf1_fs).mp rfl).2.2.2]; exact hp11
    · exact absurd (eq_of_le_and_le (nat_isReal num3_isNat) (nat_isReal num4_isNat) h34 hk3) (by rw [num4_eq]; exact (lt_succ_nat num3_isNat).2)
  have hf2 : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f2 := by
    refine ⟨hf2_fs, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hf2_fs.1.2).mp hy
    rw [← FINSEQ_1.def3 hf2_fs, hlen2] at hk
    have ⟨hkN, h1k, hk2⟩ := (FINSEQ_1.def1 _ _).mp hk
    rcases nat_cases_le2 hkN h1k hk2 with rfl | rfl
    · rw [((FINSEQ_1.th44 hf2_fs).mp rfl).2.1]; exact hp10
    · rw [((FINSEQ_1.th44 hf2_fs).mp rfl).2.2]; exact hp00
  have hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f :=
    FINSEQ_1.th75 hf1 hf2
  have h3add2 : (CARD_1.num3 : TarskiSet.{u}) +ᶜ CARD_1.num2 = CARD_1.num5 := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal num3_isNat)) (realC one_isReal) (realC one_isReal),
        ← num4_eq, ← num5_eq]
  have hlenf : FINSEQ_1.len f = CARD_1.num5 := by
    rw [FINSEQ_1.th22 hf1.1 hf2.1, hlen1, hlen2, h3add2]
  have h1le2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := one_lt_two.1
  have h2le3 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ CARD_1.num3 := by rw [num3_eq]; exact le_succ_nat EUCLID.two_isNatural
  have h3le4 : (CARD_1.num3 : TarskiSet.{u}) ≤ᵉ CARD_1.num4 := by rw [num4_eq]; exact le_succ_nat num3_isNat
  have h4le5 : (CARD_1.num4 : TarskiSet.{u}) ≤ᵉ CARD_1.num5 := by rw [num5_eq]; exact le_succ_nat num4_isNat
  have h1le3 := XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal num3_isNat)) h1le2 h2le3
  have h1le4 := XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal num3_isNat)) (realE (nat_isReal num4_isNat)) h1le3 h3le4
  have h1le5 := XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal num4_isNat)) (realE (nat_isReal num5_isNat)) h1le4 h4le5
  have h2le5 := XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal num3_isNat)) (realE (nat_isReal num5_isNat)) h2le3
    (XXREAL_0.th2 (realE (nat_isReal num3_isNat)) (realE (nat_isReal num4_isNat)) (realE (nat_isReal num5_isNat)) h3le4 h4le5)
  have h3le5 := XXREAL_0.th2 (realE (nat_isReal num3_isNat)) (realE (nat_isReal num4_isNat)) (realE (nat_isReal num5_isNat)) h3le4 h4le5
  have h1_d1 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f1 := by
    rw [← FINSEQ_1.def3 hf1.1, hlen1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1le3⟩
  have h2_d1 : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f1 := by
    rw [← FINSEQ_1.def3 hf1.1, hlen1]; exact (FINSEQ_1.th1 EUCLID.two_isNatural).mpr ⟨h1le2, h2le3⟩
  have h3_d1 : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom f1 := by
    rw [← FINSEQ_1.def3 hf1.1, hlen1]; exact (FINSEQ_1.th1 num3_isNat).mpr ⟨h1le3, XXREAL_0.le_refl (realE (nat_isReal num3_isNat))⟩
  have h1_d2 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f2 := by
    rw [← FINSEQ_1.def3 hf2.1, hlen2]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1le2⟩
  have h2_d2 : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f2 := by
    rw [← FINSEQ_1.def3 hf2.1, hlen2]; exact (FINSEQ_1.th1 EUCLID.two_isNatural).mpr ⟨h1le2, XXREAL_0.le_refl (realE two_isReal)⟩
  have hcat := FINSEQ_1.def7 hf1.1 hf2.1
  have hv1 : FUNCT_1.apply f FUNCT_3.one = p00 := by
    rw [hcat.2.1 FUNCT_3.one h1_d1]; exact ((FINSEQ_1.th45 hf1_fs).mp rfl).2.1
  have hv2 : FUNCT_1.apply f CARD_1.num2 = p01 := by
    rw [hcat.2.1 CARD_1.num2 h2_d1]; exact ((FINSEQ_1.th45 hf1_fs).mp rfl).2.2.1
  have hv3 : FUNCT_1.apply f CARD_1.num3 = p11 := by
    rw [hcat.2.1 CARD_1.num3 h3_d1]; exact ((FINSEQ_1.th45 hf1_fs).mp rfl).2.2.2
  have hv4 : FUNCT_1.apply f CARD_1.num4 = p10 := by
    have h4 : (CARD_1.num4 : TarskiSet.{u}) = FINSEQ_1.len f1 +ᶜ FUNCT_3.one := by rw [hlen1, num4_eq]
    rw [h4, hcat.2.2 FUNCT_3.one h1_d2]; exact ((FINSEQ_1.th44 hf2_fs).mp rfl).2.1
  have hv5 : FUNCT_1.apply f CARD_1.num5 = p00 := by
    have h5 : (CARD_1.num5 : TarskiSet.{u}) = FINSEQ_1.len f1 +ᶜ CARD_1.num2 := by rw [hlen1, h3add2]
    rw [h5, hcat.2.2 CARD_1.num2 h2_d2]; exact ((FINSEQ_1.th44 hf2_fs).mp rfl).2.2
  have h1_df : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlenf]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1le5⟩
  have h2_df : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlenf]; exact (FINSEQ_1.th1 EUCLID.two_isNatural).mpr ⟨h1le2, h2le5⟩
  have h3_df : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlenf]; exact (FINSEQ_1.th1 num3_isNat).mpr ⟨h1le3, h3le5⟩
  have h4_df : (CARD_1.num4 : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlenf]; exact (FINSEQ_1.th1 num4_isNat).mpr ⟨h1le4, h4le5⟩
  have h5_df : (CARD_1.num5 : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlenf]; exact (FINSEQ_1.th1 num5_isNat).mpr ⟨h1le5, XXREAL_0.le_refl (realE (nat_isReal num5_isNat))⟩
  have ha1 : PARTFUN1.apply_at f FUNCT_3.one = p00 := by rw [PARTFUN1.def6 hf.1.1 hf.2 h1_df]; exact hv1
  have ha2 : PARTFUN1.apply_at f CARD_1.num2 = p01 := by rw [PARTFUN1.def6 hf.1.1 hf.2 h2_df]; exact hv2
  have ha3 : PARTFUN1.apply_at f CARD_1.num3 = p11 := by rw [PARTFUN1.def6 hf.1.1 hf.2 h3_df]; exact hv3
  have ha4 : PARTFUN1.apply_at f CARD_1.num4 = p10 := by rw [PARTFUN1.def6 hf.1.1 hf.2 h4_df]; exact hv4
  have ha5 : PARTFUN1.apply_at f CARD_1.num5 = p00 := by rw [PARTFUN1.def6 hf.1.1 hf.2 h5_df]; exact hv5
  have hne : f ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0, RELAT_1.th38.1] at h1_df; exact not_mem_empty _ h1_df
  have hp00_ne_01 : p00 ≠ p01 := fun heq => by
    have h := congrArg EUCLID.coord2 heq
    rw [(EUCLID.th52 ∅ ∅).2, (EUCLID.th52 ∅ FUNCT_3.one).2] at h
    exact zero_lt_one.2 h
  have hp01_ne_11 : p01 ≠ p11 := fun heq => by
    have h := congrArg EUCLID.coord1 heq
    rw [(EUCLID.th52 ∅ FUNCT_3.one).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1] at h
    exact zero_lt_one.2 h
  have hp11_ne_10 : p11 ≠ p10 := fun heq => by
    have h := congrArg EUCLID.coord2 heq
    rw [(EUCLID.th52 FUNCT_3.one FUNCT_3.one).2, (EUCLID.th52 FUNCT_3.one ∅).2] at h
    exact zero_lt_one.2 h.symm
  have hp10_ne_00 : p10 ≠ p00 := fun heq => by
    have h := congrArg EUCLID.coord1 heq
    rw [(EUCLID.th52 FUNCT_3.one ∅).1, (EUCLID.th52 ∅ ∅).1] at h
    exact zero_lt_one.2 h.symm
  have hnonconst : ¬ FUNCT_1.isConstant f := fun hc =>
    hp00_ne_01 (by rw [← hv1, ← hv2]; exact hc FUNCT_3.one CARD_1.num2 h1_df h2_df)
  have hcirc : FINSEQ_6.isCircular f := by
    unfold FINSEQ_6.isCircular; rw [hlenf, ha1, ha5]
  have hspec : TOPREAL1.isSpecial f := by
    intro i hi h1i hi1
    rw [hlenf, num5_eq] at hi1
    have hi4 := (XREAL_1.th6 (nat_isReal hi) (nat_isReal num4_isNat) one_isReal).mpr hi1
    rcases nat_cases_le4 hi h1i hi4 with rfl | rfl | rfl | rfl
    · left; rw [one_add_one, ha1, ha2, (EUCLID.th52 ∅ ∅).1, (EUCLID.th52 ∅ FUNCT_3.one).1]
    · right; rw [← num3_eq, ha2, ha3, (EUCLID.th52 ∅ FUNCT_3.one).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2]
    · left; rw [← num4_eq, ha3, ha4, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1, (EUCLID.th52 FUNCT_3.one ∅).1]
    · right; rw [← num5_eq, ha4, ha5, (EUCLID.th52 FUNCT_3.one ∅).2, (EUCLID.th52 ∅ ∅).2]
  have hlseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one = TOPREAL1.LSeg2 p00 p01 := by
    unfold TOPREAL1.LSegSeq; rw [ite_eq_left ⟨XXREAL_0.le_refl (realE one_isReal), by rw [hlenf, one_add_one]; exact h2le5⟩, one_add_one, ha1, ha2]
  have hlseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f CARD_1.num2 = TOPREAL1.LSeg2 p01 p11 := by
    unfold TOPREAL1.LSegSeq; rw [ite_eq_left ⟨h1le2, by rw [hlenf, ← num3_eq]; exact h3le5⟩, ← num3_eq, ha2, ha3]
  have hlseg3 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f CARD_1.num3 = TOPREAL1.LSeg2 p11 p10 := by
    unfold TOPREAL1.LSegSeq; rw [ite_eq_left ⟨h1le3, by rw [hlenf, ← num4_eq]; exact h4le5⟩, ← num4_eq, ha3, ha4]
  have hlseg4 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f CARD_1.num4 = TOPREAL1.LSeg2 p10 p00 := by
    unfold TOPREAL1.LSegSeq; rw [ite_eq_left ⟨h1le4, by rw [hlenf, ← num5_eq]; exact XXREAL_0.le_refl (realE (nat_isReal num5_isNat))⟩, ← num5_eq, ha4, ha5]
  have hunf : TOPREAL1.isUnfolded f := by
    intro i hi h1i hi2
    rw [hlenf, ← h3add2] at hi2
    have hi3 := (XREAL_1.th6 (nat_isReal hi) (nat_isReal num3_isNat) two_isReal).mpr hi2
    have hi4 := XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal num3_isNat)) (realE (nat_isReal num4_isNat)) hi3 h3le4
    rcases nat_cases_le4 hi h1i hi4 with rfl | rfl | rfl | rfl
    · rw [one_add_one, hlseg1, hlseg2, ha2]; exact TOPREAL1.th15
    · rw [← num3_eq, hlseg2, hlseg3, ha3, lseg2_comm hp11 hp10]; exact TOPREAL1.th18
    · rw [← num4_eq, hlseg3, hlseg4, ha4, lseg2_comm hp11 hp10, lseg2_comm hp10 hp00, XBOOLE_0.inter_comm]
      exact TOPREAL1.th16
    · exfalso
      have h4le3 : CARD_1.num4 ≤ᵉ CARD_1.num3 := hi3
      exact (lt_succ_nat num3_isNat).2 (by rw [← num4_eq]; exact eq_of_le_and_le (nat_isReal num3_isNat) (nat_isReal num4_isNat) h3le4 h4le3)
  have hscc : isSCC f := by
    intro i j hi hj hi1j hcond
    have ⟨hs1, hs2, hs3, hs4⟩ := TOPREAL1.th13.{u}
    have hdisj13 : XBOOLE_0.misses (TOPREAL1.LSeg2 p00 p01) (TOPREAL1.LSeg2 p11 p10) := by
      unfold XBOOLE_0.misses
      rw [lseg2_comm hp11 hp10, hs1, hs4]
      apply TARSKI.extensionality; intro p
      refine ⟨fun hp => False.elim ?_, fun hp => False.elim (not_mem_empty p hp)⟩
      have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ _).mp hp
      have hc1 := ((AXIOMS.sep_iff _ _ _).mp hp1).2.1
      have hc2 := ((AXIOMS.sep_iff _ _ _).mp hp2).2.1
      exact zero_lt_one.2 (hc1.symm.trans hc2)
    have hdisj24 : XBOOLE_0.misses (TOPREAL1.LSeg2 p01 p11) (TOPREAL1.LSeg2 p10 p00) := by
      unfold XBOOLE_0.misses
      rw [lseg2_comm hp10 hp00, hs2, hs3]
      apply TARSKI.extensionality; intro p
      refine ⟨fun hp => False.elim ?_, fun hp => False.elim (not_mem_empty p hp)⟩
      have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ _).mp hp
      have hc1 := ((AXIOMS.sep_iff _ _ _).mp hp1).2.2.2
      have hc2 := ((AXIOMS.sep_iff _ _ _).mp hp2).2.2.2
      exact zero_lt_one.2 (hc2.symm.trans hc1)
    rcases hcond with ⟨h1lti, hjl⟩ | hj1l
    · rw [hlenf] at hjl
      have hj4 : j ≤ᵉ CARD_1.num4 := (XREAL_1.th6 (nat_isReal hj) (nat_isReal num4_isNat) one_isReal).mpr
        (by rw [← num5_eq]; exact nat_succ_le_of_lt hj num5_isNat hjl)
      have h2i : CARD_1.num2 ≤ᵉ i := by rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi h1lti
      have hi1_le_4 := XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal hj)) (realE (nat_isReal num4_isNat)) hi1j.1 hj4
      have hi3 : i ≤ᵉ CARD_1.num3 := (XREAL_1.th6 (nat_isReal hi) (nat_isReal num3_isNat) one_isReal).mpr
        (by rw [← num4_eq]; exact hi1_le_4)
      have hi4 := XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal num3_isNat)) (realE (nat_isReal num4_isNat)) hi3 h3le4
      have h1i := XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hi)) h1le2 h2i
      have h1j := XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal hj)) (one_le_succ_nat hi) hi1j.1
      rcases nat_cases_le4 hi h1i hi4 with rfl | rfl | rfl | rfl
      · exact absurd rfl h1lti.2
      · rw [← num3_eq] at hi1j
        have h4j : CARD_1.num4 ≤ᵉ j := by rw [num4_eq]; exact nat_succ_le_of_lt num3_isNat hj hi1j
        have hj_eq : j = CARD_1.num4 := eq_of_le_and_le (nat_isReal hj) (nat_isReal num4_isNat) hj4 h4j
        rw [hj_eq, hlseg2, hlseg4]; exact hdisj24
      · rw [← num4_eq] at hi1j
        exact absurd (eq_of_le_and_le (nat_isReal num4_isNat) (nat_isReal hj) hi1j.1 hj4) hi1j.2
      · exact absurd (eq_of_le_and_le (nat_isReal num3_isNat) (nat_isReal num4_isNat) h3le4 hi3) (by rw [num4_eq]; exact (lt_succ_nat num3_isNat).2)
    · rw [hlenf, num5_eq] at hj1l
      have hjlt4 : j <ᵉ CARD_1.num4 := by
        refine ⟨(XREAL_1.th6 (nat_isReal hj) (nat_isReal num4_isNat) one_isReal).mpr hj1l.1, fun h => hj1l.2 (by rw [h])⟩
      have hj3 : j ≤ᵉ CARD_1.num3 := (XREAL_1.th6 (nat_isReal hj) (nat_isReal num3_isNat) one_isReal).mpr
        (by rw [← num4_eq]; exact nat_succ_le_of_lt hj num4_isNat hjlt4)
      by_cases hi0 : i = (∅ : TarskiSet.{u})
      · subst hi0
        have hlseg0 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (∅ : TarskiSet.{u}) = ∅ := by
          unfold TOPREAL1.LSegSeq
          rw [ite_eq_right (fun h => zero_lt_one.2 (eq_of_le_and_le zero_isReal one_isReal zero_lt_one.1 h.1))]
        rw [hlseg0]; unfold XBOOLE_0.misses; apply TARSKI.extensionality; intro p; exact ⟨fun hp => False.elim (not_mem_empty p ((XBOOLE_0.def4 _ _ _).mp hp).1), fun hp => False.elim (not_mem_empty p hp)⟩
      · have h1i := one_le_of_pos_nat hi hi0
        have h1j := XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
          (realE (nat_isReal hj)) (one_le_succ_nat hi) hi1j.1
        have hi4 := XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal hj)) (realE (nat_isReal num4_isNat))
          (XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE (nat_isReal hj)) (le_succ_nat hi) hi1j.1)
          hjlt4.1
        rcases nat_cases_le4 hi h1i hi4 with rfl | rfl | rfl | rfl
        · rw [one_add_one] at hi1j
          have h3j : CARD_1.num3 ≤ᵉ j := by rw [num3_eq]; exact nat_succ_le_of_lt EUCLID.two_isNatural hj hi1j
          have hj_eq : j = CARD_1.num3 := eq_of_le_and_le (nat_isReal hj) (nat_isReal num3_isNat) hj3 h3j
          rw [hj_eq, hlseg1, hlseg3]; exact hdisj13
        · rw [← num3_eq] at hi1j
          exact absurd (eq_of_le_and_le (nat_isReal num3_isNat) (nat_isReal hj) hi1j.1 hj3) hi1j.2
        · rw [← num4_eq] at hi1j
          have h4le3 := XXREAL_0.th2 (realE (nat_isReal num4_isNat)) (realE (nat_isReal hj)) (realE (nat_isReal num3_isNat)) hi1j.1 hj3
          exact absurd (eq_of_le_and_le (nat_isReal num3_isNat) (nat_isReal num4_isNat) h3le4 h4le3) (by rw [num4_eq]; exact (lt_succ_nat num3_isNat).2)
        · have h5le3 := XXREAL_0.th2 (realE (nat_isReal num5_isNat)) (realE (nat_isReal hj)) (realE (nat_isReal num3_isNat)) (by rw [num5_eq]; exact hi1j.1) hj3
          have h4le3 := XXREAL_0.th2 (realE (nat_isReal num4_isNat)) (realE (nat_isReal num5_isNat)) (realE (nat_isReal num3_isNat)) h4le5 h5le3
          exact absurd (eq_of_le_and_le (nat_isReal num3_isNat) (nat_isReal num4_isNat) h3le4 h4le3) (by rw [num4_eq]; exact (lt_succ_nat num3_isNat).2)
  have hstd : isStandard f := by
    have hG := GOBOARD2.GoB_seq_isGoBoard hf hne
    have hX := GOBOARD1.X_axis_spec hf
    have hY := GOBOARD1.Y_axis_spec hf
    have hIX := SEQ_4.def21 hX.1
    have hIY := SEQ_4.def21 hY.1
    have hGoB := GOBOARD2.GoB_spec hIX.1 hIY.1 (by
      intro h0
      have hr : RELAT_1.rng (GOBOARD1.X_axis f) = ∅ := by rw [← hIX.2.1, h0, RELAT_1.th38.2]
      have h1X : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by
        rw [lm1 hf]; exact h1_df
      have hmem : FUNCT_1.apply (GOBOARD1.X_axis f) FUNCT_3.one ∈ RELAT_1.rng (GOBOARD1.X_axis f) :=
        (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨FUNCT_3.one, h1X, rfl⟩
      rw [hr] at hmem; exact not_mem_empty _ hmem)
    have hrngX : RELAT_1.rng (GOBOARD1.X_axis f) = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one := by
      refine XBOOLE_0.def10.mpr ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨k, hkX, rfl⟩ := (FUNCT_1.def3 hX.1.1.1.2).mp hy
        rw [hX.2.2 k hkX]
        rw [lm1 hf, ← FINSEQ_1.def3 hf.1, hlenf] at hkX
        have ⟨hkN, h1k, hk5⟩ := (FINSEQ_1.def1 _ _).mp hkX
        rcases nat_cases_le5 hkN h1k hk5 with rfl | rfl | rfl | rfl | rfl
        · rw [ha1, (EUCLID.th52 ∅ ∅).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        · rw [ha2, (EUCLID.th52 ∅ FUNCT_3.one).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        · rw [ha3, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        · rw [ha4, (EUCLID.th52 FUNCT_3.one ∅).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        · rw [ha5, (EUCLID.th52 ∅ ∅).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      · intro y hy
        rcases (TARSKI.def2 _ _ _).mp hy with rfl | rfl
        · have h1X : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [lm1 hf]; exact h1_df
          exact (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨FUNCT_3.one, h1X, by rw [hX.2.2 _ h1X, ha1, (EUCLID.th52 ∅ ∅).1]⟩
        · have h3X : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [lm1 hf]; exact h3_df
          exact (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨CARD_1.num3, h3X, by rw [hX.2.2 _ h3X, ha3, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1]⟩
    have hrngY : RELAT_1.rng (GOBOARD1.Y_axis f) = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one := by
      refine XBOOLE_0.def10.mpr ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨k, hkY, rfl⟩ := (FUNCT_1.def3 hY.1.1.1.2).mp hy
        rw [hY.2.2 k hkY]
        rw [lm2 hf, ← FINSEQ_1.def3 hf.1, hlenf] at hkY
        have ⟨hkN, h1k, hk5⟩ := (FINSEQ_1.def1 _ _).mp hkY
        rcases nat_cases_le5 hkN h1k hk5 with rfl | rfl | rfl | rfl | rfl
        · rw [ha1, (EUCLID.th52 ∅ ∅).2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        · rw [ha2, (EUCLID.th52 ∅ FUNCT_3.one).2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        · rw [ha3, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        · rw [ha4, (EUCLID.th52 FUNCT_3.one ∅).2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        · rw [ha5, (EUCLID.th52 ∅ ∅).2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      · intro y hy
        rcases (TARSKI.def2 _ _ _).mp hy with rfl | rfl
        · have h1Y : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [lm2 hf]; exact h1_df
          exact (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨FUNCT_3.one, h1Y, by rw [hY.2.2 _ h1Y, ha1, (EUCLID.th52 ∅ ∅).2]⟩
        · have h2Y : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [lm2 hf]; exact h2_df
          exact (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨CARD_1.num2, h2Y, by rw [hY.2.2 _ h2Y, ha2, (EUCLID.th52 ∅ FUNCT_3.one).2]⟩
    have hlenG : FINSEQ_1.len (GOBOARD2.GoB_seq f) = CARD_1.num2 := by
      rw [GOBOARD2.GoB_seq, hGoB.2.1, hIX.2.2.1, hrngX, CARD_2.th57 zero_lt_one.2]
    have hwidG : MATRIX_1.width (GOBOARD2.GoB_seq f) = CARD_1.num2 := by
      rw [GOBOARD2.GoB_seq, hGoB.2.2.1, hIY.2.2.1, hrngY, CARD_2.th57 zero_lt_one.2]
    refine ⟨GOBOARD2.th14 hf hne, fun n hn hn1 m k i j hmk hij hfn hfn1 => ?_⟩
    rw [← FINSEQ_1.def3 hf.1, hlenf] at hn hn1
    have ⟨hnN, h1n, _⟩ := (FINSEQ_1.def1 _ _).mp hn
    have ⟨_, _, hn1_5⟩ := (FINSEQ_1.def1 _ _).mp hn1
    have hneq_v : PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := by
      rw [num5_eq] at hn1_5
      have hn4 := (XREAL_1.th6 (nat_isReal hnN) (nat_isReal num4_isNat) one_isReal).mpr hn1_5
      rcases nat_cases_le4 hnN h1n hn4 with rfl | rfl | rfl | rfl
      · rw [one_add_one, ha1, ha2]; exact hp00_ne_01
      · rw [← num3_eq, ha2, ha3]; exact hp01_ne_11
      · rw [← num4_eq, ha3, ha4]; exact hp11_ne_10
      · rw [← num5_eq, ha4, ha5]; exact hp10_ne_00
    have ⟨hm_d, hk_s⟩ := ZFMISC_1.th87.mp hmk
    rw [← FINSEQ_1.def3 hG.1.1.1, hlenG] at hm_d; rw [hwidG] at hk_s
    have ⟨hmN, h1m, hm2⟩ := (FINSEQ_1.def1 _ _).mp hm_d
    have ⟨hkN, h1k, hk2⟩ := (FINSEQ_1.def1 _ _).mp hk_s
    have ⟨hi_d, hj_s⟩ := ZFMISC_1.th87.mp hij
    rw [← FINSEQ_1.def3 hG.1.1.1, hlenG] at hi_d; rw [hwidG] at hj_s
    have ⟨hiN, h1i, hi2⟩ := (FINSEQ_1.def1 _ _).mp hi_d
    have ⟨hjN, h1j, hj2⟩ := (FINSEQ_1.def1 _ _).mp hj_s
    have hcabs_eq1 : ∀ a b, (a = FUNCT_3.one ∨ a = CARD_1.num2) → (b = FUNCT_3.one ∨ b = CARD_1.num2) →
        a ≠ b → COMPLEX1.cabs (a -ᶜ b) = FUNCT_3.one := by
      intro a b ha hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · have hneg : FUNCT_3.one -ᶜ CARD_1.num2 = XCMPLX_0.neg FUNCT_3.one := by
          have h1 := XCMPLX_1.th142 (realC two_isReal) (realC one_isReal)
          rw [← one_add_one]
          rw [← one_add_one, (XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)).symm] at h1
          exact h1.symm
        rw [hneg, COMPLEX1.th52 (realC one_isReal), COMPLEX1.th43 one_isReal zero_lt_one.1]
      · rw [← one_add_one, (XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)).symm,
            COMPLEX1.th43 one_isReal zero_lt_one.1]
      · exact absurd rfl hab
    have hsp := hspec n hnN h1n (by rw [hlenf]; exact hn1_5)
    rw [hfn, hfn1] at hsp hneq_v
    rcases hsp with hc1 | hc2
    · have hmi : m = i := by
        rcases XXREAL_0.le_connected (realE (nat_isReal hmN)) (realE (nat_isReal hiN)) with hle | hge
        · by_cases h : m = i
          · exact h
          · exfalso
            have hlt := th3 hG.1 hG.2.2.2.2.2 hmN hiN hkN h1k (by rw [hwidG]; exact hk2) h1m ⟨hle, h⟩ (by rw [hlenG]; exact hi2)
            rw [th2 hG.1 hG.2.2.1 hiN hjN h1j (by rw [hwidG]; exact hj2) h1i (by rw [hlenG]; exact hi2),
                ← th2 hG.1 hG.2.2.1 hiN hkN h1k (by rw [hwidG]; exact hk2) h1i (by rw [hlenG]; exact hi2)] at hc1
            exact hlt.2 hc1
        · by_cases h : i = m
          · exact h.symm
          · exfalso
            have hlt := th3 hG.1 hG.2.2.2.2.2 hiN hmN hjN h1j (by rw [hwidG]; exact hj2) h1i ⟨hge, h⟩ (by rw [hlenG]; exact hm2)
            rw [th2 hG.1 hG.2.2.1 hmN hkN h1k (by rw [hwidG]; exact hk2) h1m (by rw [hlenG]; exact hm2),
                ← th2 hG.1 hG.2.2.1 hmN hjN h1j (by rw [hwidG]; exact hj2) h1m (by rw [hlenG]; exact hm2)] at hc1
            exact hlt.2 hc1.symm
      subst hmi
      have hkj : k ≠ j := fun h => hneq_v (by rw [h])
      rw [XCMPLX_1.th14 (realC (nat_isReal hmN)), COMPLEX1.th44,
          hcabs_eq1 k j (nat_cases_le2 hkN h1k hk2) (nat_cases_le2 hjN h1j hj2) hkj,
          zero_add_c one_isReal]
    · have hkj : k = j := by
        rcases XXREAL_0.le_connected (realE (nat_isReal hkN)) (realE (nat_isReal hjN)) with hle | hge
        · by_cases h : k = j
          · exact h
          · exfalso
            have hlt := th4 hG.1 hG.2.2.2.2.1 hmN hkN hjN h1k ⟨hle, h⟩ (by rw [hwidG]; exact hj2) h1m (by rw [hlenG]; exact hm2)
            rw [th1 hG.1 hG.2.2.2.1 hiN hjN h1j (by rw [hwidG]; exact hj2) h1i (by rw [hlenG]; exact hi2),
                ← th1 hG.1 hG.2.2.2.1 hmN hjN h1j (by rw [hwidG]; exact hj2) h1m (by rw [hlenG]; exact hm2)] at hc2
            exact hlt.2 hc2
        · by_cases h : j = k
          · exact h.symm
          · exfalso
            have hlt := th4 hG.1 hG.2.2.2.2.1 hiN hjN hkN h1j ⟨hge, h⟩ (by rw [hwidG]; exact hk2) h1i (by rw [hlenG]; exact hi2)
            rw [th1 hG.1 hG.2.2.2.1 hmN hkN h1k (by rw [hwidG]; exact hk2) h1m (by rw [hlenG]; exact hm2),
                ← th1 hG.1 hG.2.2.2.1 hiN hkN h1k (by rw [hwidG]; exact hk2) h1i (by rw [hlenG]; exact hi2)] at hc2
            exact hlt.2 hc2.symm
      subst hkj
      have hmi : m ≠ i := fun h => hneq_v (by rw [h])
      rw [XCMPLX_1.th14 (realC (nat_isReal hkN)), COMPLEX1.th44,
          hcabs_eq1 m i (nat_cases_le2 hmN h1m hm2) (nat_cases_le2 hiN h1i hi2) hmi,
          add_zero_c one_isReal]
  exact ⟨f, hf, hne, hnonconst, hspec, hunf, hcirc, hscc, hstd⟩

end GOBOARD5
end
