module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NAT_1
public import MizarCCL.VALUED_0
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.MATRIX_1
public import MizarCCL.MATRIX_2
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3

/-!
# GOBOARD1: Introduction to Go-boards — Part I

Mizar article `GOBOARD1` by Jarosław Kotowicz and Yatsuka Nakamura (1992).
Formalizes `X_axis`, `Y_axis`, `Go-board` matrices of `TOP-REAL 2`, column
deletion `DelCol(G, i)`, sequences on matrices (`is_sequence_on`), and
discrete intermediate-value / crossing theorems on Go-boards.
-/

@[expose] public section

namespace GOBOARD1

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
    apply TARSKI.extensionality; intro x
    simp only [FUNCT_3.one, CARD_1.num1, CARD_1.num0, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim (not_mem_empty x h0)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural EUCLID.zero_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := RFUNCT_3.zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := RFUNCT_3.one_isReal
private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp EUCLID.two_isNatural)
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp hk)
private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx
private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, fun h => by
    have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by simp only [FUNCT_3.one, TARSKI.def1]
    rw [← h] at h01; exact not_mem_empty ∅ h01⟩

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) (realC ha), XCMPLX_0.add_real ha zero_isReal]
  exact ARYTM_0.th11 ha zero_isReal rfl

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  simp only [FUNCT_3.one, CARD_1.num1, CARD_1.num0, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim (not_mem_empty x h0)) id⟩

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  rw [← NAT_1.th38 one_isNat, one_eq_num1]; rfl

private theorem one_le_two : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
  have h := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp XREAL_0.lm8
  rw [zero_add_c one_isReal, one_add_one] at h
  exact h

private theorem mem_dom_iff_bounds {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hk : ORDINAL1.isNatural k) :
    k ∈ RELAT_1.dom f ↔ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len f := by
  rw [← FINSEQ_1.def3 hf]; exact FINSEQ_1.th1 hk

private theorem mem_seg_isNat {n x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural x :=
  (ORDINAL1.def12 x).mpr (FINSEQ_1.seg_subset_NAT n x hx)

private theorem nat_le_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k ≤ᵉ k +ᶜ FUNCT_3.one := NAT_1.th11 hk one_isNat

private theorem nat_lt_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k <ᵉ k +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal (nat_isReal hk) zero_lt_one

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc hab.1 hbc, fun heq => hab.2 (XXREAL_0.th1 ha hb hab.1 (heq ▸ hbc))⟩

private theorem nat_lt_or_eq_of_le {a b : TarskiSet.{u}} (hle : a ≤ᵉ b) : a <ᵉ b ∨ a = b := by
  by_cases h : a = b
  · exact Or.inr h
  · exact Or.inl ⟨hle, h⟩

private theorem nat_add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hlt : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b := by
  by_cases hle : a +ᶜ FUNCT_3.one ≤ᵉ b
  · exact hle
  · have hlt2 : b <ᵉ a +ᶜ FUNCT_3.one := by
      rcases XXREAL_0.le_connected (realE (XREAL_0.add_isReal (nat_isReal ha) one_isReal)) (realE (nat_isReal hb)) with h | h
      · exact False.elim (hle h)
      · exact ⟨h, fun heq => hle (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hb)))⟩
    have hba : b ≤ᵉ a := (NAT_1.th13 hb ha).mp hlt2
    exact False.elim (hlt.2 (XXREAL_0.th1 (realE (nat_isReal ha)) (realE (nat_isReal hb)) hlt.1 hba))

private theorem nat_pos_of_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hne : k ≠ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ k := ⟨NAT_1.th2 hk, fun h => hne h.symm⟩

private theorem nat_one_le_of_pos {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hpos : (∅ : TarskiSet.{u}) <ᵉ k) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := by
  have h := nat_add_one_le_of_lt zero_isNat hk hpos
  rwa [zero_add_c one_isReal] at h

private theorem tr2_nonempty : (TOPREAL1.TOP_REAL_2.{u}.carrier : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hp : EUCLID.point2 (∅ : TarskiSet.{u}) ∅ ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  rw [h] at hp; exact not_mem_empty _ hp

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) : XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) : XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem apply_at_mem {D f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hk : k ∈ RELAT_1.dom f) :
    PARTFUN1.apply_at f k ∈ D :=
  hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨k, hk, rfl⟩)

/-! ## Section 1: `X_axis`, `Y_axis`, and `Th1` -/

/-- `GOBOARD1:def 1` (`X_axis(f)`): FinSequence of first coordinates of `f`. -/
noncomputable def X_axis (f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : FINSEQ_1.isFinSequence f then
    Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural h)
      (fun k => EUCLID.coord1 (PARTFUN1.apply_at f k)))
  else ∅

theorem X_axis_spec {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (X_axis f) ∧
    FINSEQ_1.len (X_axis f) = FINSEQ_1.len f ∧
    ∀ n, n ∈ RELAT_1.dom (X_axis f) →
      FUNCT_1.apply (X_axis f) n = EUCLID.coord1 (PARTFUN1.apply_at f n) := by
  classical
  unfold X_axis; rw [dite_eq_left hf.1]
  have hspec := Classical.choose_spec (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hf.1)
    (fun k => EUCLID.coord1 (PARTFUN1.apply_at f k)))
  refine ⟨⟨hspec.1, fun y hy => ?_⟩, hspec.2.1, hspec.2.2⟩
  rcases (FUNCT_1.def3 hspec.1.1.2).mp hy with ⟨k, hk, rfl⟩
  rw [hspec.2.2 k hk]
  have hkf : k ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, ← hspec.2.1, FINSEQ_1.def3 hspec.1]; exact hk
  exact (XREAL_0.def1 _).mp (coord1_isReal (apply_at_mem hf hkf))

/-- `GOBOARD1:def 2` (`Y_axis(f)`): FinSequence of second coordinates of `f`. -/
noncomputable def Y_axis (f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : FINSEQ_1.isFinSequence f then
    Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural h)
      (fun k => EUCLID.coord2 (PARTFUN1.apply_at f k)))
  else ∅

theorem Y_axis_spec {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (Y_axis f) ∧
    FINSEQ_1.len (Y_axis f) = FINSEQ_1.len f ∧
    ∀ n, n ∈ RELAT_1.dom (Y_axis f) →
      FUNCT_1.apply (Y_axis f) n = EUCLID.coord2 (PARTFUN1.apply_at f n) := by
  classical
  unfold Y_axis; rw [dite_eq_left hf.1]
  have hspec := Classical.choose_spec (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hf.1)
    (fun k => EUCLID.coord2 (PARTFUN1.apply_at f k)))
  refine ⟨⟨hspec.1, fun y hy => ?_⟩, hspec.2.1, hspec.2.2⟩
  rcases (FUNCT_1.def3 hspec.1.1.2).mp hy with ⟨k, hk, rfl⟩
  rw [hspec.2.2 k hk]
  have hkf : k ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, ← hspec.2.1, FINSEQ_1.def3 hspec.1]; exact hk
  exact (XREAL_0.def1 _).mp (coord2_isReal (apply_at_mem hf hkf))

/-- `GOBOARD1:1` (`Th1`): `i ∈ dom f ∧ 2 ≤ len f → f/.i ∈ L~f`. -/
theorem th1 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (hidom : i ∈ RELAT_1.dom f)
    (hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at f i ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  have hbounds := (mem_dom_iff_bounds hf.1 hi).mp hidom
  rcases nat_lt_or_eq_of_le hbounds.2 with hlt | rfl
  · have hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      nat_add_one_le_of_lt hi (FINSEQ_1.len_isNatural hf.1) hlt
    exact TOPREAL3.th19 EUCLID.two_isNatural hi _ (TOPREAL1.th21 EUCLID.two_isNatural hf hi hbounds.1 hi1).1
  · have hlen_nat := FINSEQ_1.len_isNatural hf.1
    have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlen_nat)) one_le_two hlen2
    have hl_nat : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ FUNCT_3.one) :=
      (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNat hlen_nat h1le)
    have hl_add : (FINSEQ_1.len f -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_1.len f :=
      (XCMPLX_1.th27 (realC (nat_isReal hlen_nat)) (realC one_isReal)).symm
    have h1_le_l : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one := by
      have h := (XREAL_1.th6 one_isReal (nat_isReal hl_nat) one_isReal).mpr
      rw [one_add_one, hl_add] at h; exact h hlen2
    have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf hl_nat h1_le_l
      (by rw [hl_add]; exact XXREAL_0.le_refl (realE (nat_isReal hlen_nat)))).2
    rw [hl_add] at hmem
    exact TOPREAL3.th19 EUCLID.two_isNatural hl_nat _ hmem

/-! ## Section 2: Matrix preliminaries (`Th2`, `Def3`–`Def7`, `Lm1`, `Th3`–`Th8`) -/

/-- `GOBOARD1:2` (`Th2`): `j ∈ dom M ∧ i ∈ Seg (width M) → Col(M, i).j = Line(M, j).i`. -/
theorem th2 {D M i j : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix D M)
    (hj : j ∈ RELAT_1.dom M)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width M)) :
    FUNCT_1.apply (MATRIX_1.Col D M i) j = FUNCT_1.apply (MATRIX_1.Line D M j) i := by
  have hC := MATRIX_1.Col_spec hM hi
  have hL := MATRIX_1.Line_spec hM hj
  rw [hC.2.2.1 j hj, hL.2.2.1 i hi]

/-- `GOBOARD1:def 3`: a matrix `M` is empty-yielding iff `len M = 0` or `width M = 0`. -/
theorem def3 {D M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M) :
    RELAT_1.isEmptyYieldingSet M ↔
      FINSEQ_1.len M = (∅ : TarskiSet.{u}) ∨ MATRIX_1.width M = (∅ : TarskiSet.{u}) := by
  constructor
  · intro hemp
    by_cases hlen0 : FINSEQ_1.len M = (∅ : TarskiSet.{u})
    · exact Or.inl hlen0
    · right
      have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len M :=
        nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hM.1.1) hlen0
      have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len M :=
        nat_one_le_of_pos (FINSEQ_1.len_isNatural hM.1.1) hpos
      have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom M :=
        (mem_dom_iff_bounds hM.1.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1le⟩
      let s := FUNCT_1.apply M FUNCT_3.one
      have hs_rng : s ∈ RELAT_1.rng M := (FUNCT_1.def3 hM.1.1.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
      have hs_empty : s = ∅ := (TARSKI.def1 ∅ s).mp (hemp s hs_rng)
      have hs_fs : FINSEQ_1.isFinSequence s := ((FINSEQ_1.def11 D s).mp (hM.1.2 s hs_rng)).1
      rw [MATRIX_1.width_eq_len_of_mem hM.2 hs_fs hs_rng hpos, hs_empty]
      exact FINSEQ_1.len_empty
  · rintro (hlen0 | hw0)
    · intro s hs
      rcases (FUNCT_1.def3 hM.1.1.1.2).mp hs with ⟨k, hk, _⟩
      rw [← FINSEQ_1.def3 hM.1.1, hlen0, FINSEQ_1.seg_zero] at hk
      exact False.elim (not_mem_empty k hk)
    · intro s hs
      have hs_fs : FINSEQ_1.isFinSequence s := ((FINSEQ_1.def11 D s).mp (hM.1.2 s hs)).1
      have hMne : M ≠ ∅ := by
        intro h0
        rcases (FUNCT_1.def3 hM.1.1.1.2).mp hs with ⟨k, hk, _⟩
        rw [h0, RELAT_1.th38.1] at hk; exact not_mem_empty k hk
      have hMpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len M :=
        lt_of_lt_of_le (realE zero_isReal) (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hM.1.1))) zero_lt_one ((FINSEQ_1.th20 hM.1.1).mp hMne)
      have hslen : FINSEQ_1.len s = (∅ : TarskiSet.{u}) := by
        rw [← MATRIX_1.width_eq_len_of_mem hM.2 hs_fs hs hMpos]; exact hw0
      have hs_eq : s = ∅ := Classical.byContradiction fun hne =>
        zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) XREAL_0.lm8 (hslen ▸ (FINSEQ_1.th20 hs_fs).mp hne))
      exact (TARSKI.def1 ∅ s).mpr hs_eq

/-- `GOBOARD1:Lm1`: a matrix `M` is non empty-yielding iff `0 < len M ∧ 0 < width M`. -/
theorem lm1 {D M : TarskiSet.{u}} (hM : MATRIX_1.isMatrix D M) :
    ¬ RELAT_1.isEmptyYieldingSet M ↔
      (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len M ∧ (∅ : TarskiSet.{u}) <ᵉ MATRIX_1.width M := by
  rw [def3 hM]
  constructor
  · intro h
    exact ⟨nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hM.1.1) (fun h0 => h (Or.inl h0)),
           nat_pos_of_ne_zero (MATRIX_1.width_isNatural M) (fun h0 => h (Or.inr h0))⟩
  · rintro ⟨h1, h2⟩ (h0 | h0)
    · exact h1.2 h0.symm
    · exact h2.2 h0.symm

/-- `GOBOARD1:def 4` (`X_equal-in-line`). -/
def isXEqualInLine (M : TarskiSet.{u}) : Prop :=
  ∀ n, n ∈ RELAT_1.dom M → FUNCT_1.isConstant (X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n))

/-- `GOBOARD1:def 5` (`Y_equal-in-column`). -/
def isYEqualInColumn (M : TarskiSet.{u}) : Prop :=
  ∀ n, n ∈ FINSEQ_1.Seg (MATRIX_1.width M) → FUNCT_1.isConstant (Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n))

/-- `GOBOARD1:def 6` (`Y_increasing-in-line`). -/
def isYIncreasingInLine (M : TarskiSet.{u}) : Prop :=
  ∀ n, n ∈ RELAT_1.dom M → VALUED_0.isIncreasing (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n))

/-- `GOBOARD1:def 7` (`X_increasing-in-column`). -/
def isXIncreasingInColumn (M : TarskiSet.{u}) : Prop :=
  ∀ n, n ∈ FINSEQ_1.Seg (MATRIX_1.width M) → VALUED_0.isIncreasing (X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n))

/-- `GOBOARD1:mode Go-board`: non empty-yielding matrix of `TOP-REAL 2` with constant x in lines,
    constant y in columns, increasing y in lines, and increasing x in columns. -/
def isGoBoard (G : TarskiSet.{u}) : Prop :=
  MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G ∧
  ¬ RELAT_1.isEmptyYieldingSet G ∧
  isXEqualInLine G ∧
  isYEqualInColumn G ∧
  isYIncreasingInLine G ∧
  isXIncreasingInColumn G

/-- `GOBOARD1` cluster registration: existence of a `Go-board` (1×1 matrix). -/
theorem goBoard_exists : ∃ G : TarskiSet.{u}, isGoBoard G := by
  let p := EUCLID.point2 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  let row := FINSEQ_1.singletonSeq p
  let G := FINSEQ_1.singletonSeq row
  have hrow_fs := FINSEQ_1.singletonSeq_isFinSequence p
  have hrow_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier row := by
    refine ⟨hrow_fs, fun y hy => ?_⟩
    rw [((FINSEQ_1.th38 hrow_fs).mp rfl).2] at hy
    rwa [(TARSKI.def1 p y).mp hy]
  have hG_fs := FINSEQ_1.singletonSeq_isFinSequence row
  have hG_of : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs TOPREAL1.TOP_REAL_2.{u}.carrier) G := by
    refine ⟨hG_fs, fun y hy => ?_⟩
    rw [((FINSEQ_1.th38 hG_fs).mp rfl).2] at hy
    rw [(TARSKI.def1 row y).mp hy]
    exact (FINSEQ_1.def11 TOPREAL1.TOP_REAL_2.{u}.carrier row).mpr hrow_of
  have hG_tab : MATRIX_1.isTabular G := by
    refine ⟨FUNCT_3.one, one_isNat, fun y hy => ?_⟩
    rw [((FINSEQ_1.th38 hG_fs).mp rfl).2] at hy
    rw [(TARSKI.def1 row y).mp hy]
    exact ⟨row, hrow_fs, rfl, FINSEQ_1.len_singletonSeq p⟩
  have hG_mat : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier G := ⟨hG_of, hG_tab⟩
  have hG_len : FINSEQ_1.len G = FUNCT_3.one := FINSEQ_1.len_singletonSeq row
  have hG_w : MATRIX_1.width G = FUNCT_3.one := by
    have hrow_rng : row ∈ RELAT_1.rng G := by
      rw [((FINSEQ_1.th38 hG_fs).mp rfl).2]; exact (TARSKI.def1 row row).mpr rfl
    rw [MATRIX_1.width_eq_len_of_mem hG_tab hrow_fs hrow_rng (hG_len.symm ▸ zero_lt_one)]
    exact FINSEQ_1.len_singletonSeq p
  have hG_ne : ¬ RELAT_1.isEmptyYieldingSet G :=
    (lm1 hG_mat).mpr ⟨hG_len.symm ▸ zero_lt_one, hG_w.symm ▸ zero_lt_one⟩
  have hseg1_sub : ∀ x y, x ∈ FINSEQ_1.Seg FUNCT_3.one → y ∈ FINSEQ_1.Seg FUNCT_3.one → x = y := by
    intro x y hx hy
    rw [FINSEQ_1.th2.1] at hx hy
    exact ((TARSKI.def1 FUNCT_3.one x).mp hx).trans ((TARSKI.def1 FUNCT_3.one y).mp hy).symm
  refine ⟨G, hG_mat, hG_ne, ?_, ?_, ?_, ?_⟩
  · intro n hn x y hx hy
    have hL := MATRIX_1.Line_spec hG_mat hn
    have hX := X_axis_spec hL.1
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hL.2.1, hG_w] at hx hy
    rw [hseg1_sub x y hx hy]
  · intro n hn x y hx hy
    have hC := MATRIX_1.Col_spec hG_mat hn
    have hY := Y_axis_spec hC.1
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hC.2.1, hG_len] at hx hy
    rw [hseg1_sub x y hx hy]
  · intro n hn e1 e2 _ _ he1 he2 hlt
    have hL := MATRIX_1.Line_spec hG_mat hn
    have hY := Y_axis_spec hL.1
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hL.2.1, hG_w] at he1 he2
    exact False.elim (hlt.2 (hseg1_sub e1 e2 he1 he2))
  · intro n hn e1 e2 _ _ he1 he2 hlt
    have hC := MATRIX_1.Col_spec hG_mat hn
    have hX := X_axis_spec hC.1
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hC.2.1, hG_len] at he1 he2
    exact False.elim (hlt.2 (hseg1_sub e1 e2 he1 he2))

/-! ### Coordinate helpers for Go-boards -/

private theorem X_axis_Line_apply {M n k : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M)
    (hn : n ∈ RELAT_1.dom M)
    (hk : k ∈ FINSEQ_1.Seg (MATRIX_1.width M)) :
    FUNCT_1.apply (X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n)) k =
      EUCLID.coord1 (MATRIX_1.entry M n k) := by
  have hL := MATRIX_1.Line_spec hM hn
  have hX := X_axis_spec hL.1
  have hkdom : k ∈ RELAT_1.dom (X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n)) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hL.2.1]; exact hk
  rw [hX.2.2 k hkdom]
  change EUCLID.coord1 (FUNCT_1.apply (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n) k) = _
  rw [hL.2.2.1 k hk]

private theorem Y_axis_Line_apply {M n k : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M)
    (hn : n ∈ RELAT_1.dom M)
    (hk : k ∈ FINSEQ_1.Seg (MATRIX_1.width M)) :
    FUNCT_1.apply (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n)) k =
      EUCLID.coord2 (MATRIX_1.entry M n k) := by
  have hL := MATRIX_1.Line_spec hM hn
  have hY := Y_axis_spec hL.1
  have hkdom : k ∈ RELAT_1.dom (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n)) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hL.2.1]; exact hk
  rw [hY.2.2 k hkdom]
  change EUCLID.coord2 (FUNCT_1.apply (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n) k) = _
  rw [hL.2.2.1 k hk]

private theorem X_axis_Col_apply {M n k : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M)
    (hn : n ∈ FINSEQ_1.Seg (MATRIX_1.width M))
    (hk : k ∈ RELAT_1.dom M) :
    FUNCT_1.apply (X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n)) k =
      EUCLID.coord1 (MATRIX_1.entry M k n) := by
  have hC := MATRIX_1.Col_spec hM hn
  have hX := X_axis_spec hC.1
  have hkdom : k ∈ RELAT_1.dom (X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n)) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hC.2.1, FINSEQ_1.def3 hM.1.1]; exact hk
  rw [hX.2.2 k hkdom]
  change EUCLID.coord1 (FUNCT_1.apply (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n) k) = _
  rw [hC.2.2.1 k hk]

private theorem Y_axis_Col_apply {M n k : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M)
    (hn : n ∈ FINSEQ_1.Seg (MATRIX_1.width M))
    (hk : k ∈ RELAT_1.dom M) :
    FUNCT_1.apply (Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n)) k =
      EUCLID.coord2 (MATRIX_1.entry M k n) := by
  have hC := MATRIX_1.Col_spec hM hn
  have hY := Y_axis_spec hC.1
  have hkdom : k ∈ RELAT_1.dom (Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n)) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hC.2.1, FINSEQ_1.def3 hM.1.1]; exact hk
  rw [hY.2.2 k hkdom]
  change EUCLID.coord2 (FUNCT_1.apply (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n) k) = _
  rw [hC.2.2.1 k hk]

/-- `GOBOARD1:3` (`Th3`): in an `X_increasing-in-column` `X_equal-in-line` matrix, distinct rows have disjoint ranges. -/
theorem th3 {M x n m : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M)
    (hXinc : isXIncreasingInColumn M)
    (hXeq : isXEqualInLine M)
    (hxn : x ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M n))
    (hxm : x ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M m))
    (hn : n ∈ RELAT_1.dom M)
    (hm : m ∈ RELAT_1.dom M) :
    n = m := by
  have hLn := MATRIX_1.Line_spec hM hn
  have hLm := MATRIX_1.Line_spec hM hm
  rcases (FUNCT_1.def3 hLn.1.1.1.2).mp hxn with ⟨k1, hk1_dom, hk1_eq⟩
  rcases (FUNCT_1.def3 hLm.1.1.1.2).mp hxm with ⟨k2, hk2_dom, hk2_eq⟩
  have hk1 : k1 ∈ FINSEQ_1.Seg (MATRIX_1.width M) := by
    rw [← hLn.2.1, FINSEQ_1.def3 hLn.1.1]; exact hk1_dom
  have hk2 : k2 ∈ FINSEQ_1.Seg (MATRIX_1.width M) := by
    rw [← hLm.2.1, FINSEQ_1.def3 hLm.1.1]; exact hk2_dom
  have hXn := X_axis_spec hLn.1
  have hXm := X_axis_spec hLm.1
  have hXc := X_axis_spec (MATRIX_1.Col_spec hM hk1).1
  have hdomXc : RELAT_1.dom (X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M k1)) = RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hXc.1.1, hXc.2.1, (MATRIX_1.Col_spec hM hk1).2.1, FINSEQ_1.def3 hM.1.1]
  -- coord1 (M*(n, k1)) = coord1 x = coord1 (M*(m, k2)) = coord1 (M*(m, k1))
  have heq_coord : FUNCT_1.apply (X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M k1)) n =
      FUNCT_1.apply (X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M k1)) m := by
    rw [X_axis_Col_apply hM hk1 hn, X_axis_Col_apply hM hk1 hm]
    have h1 : MATRIX_1.entry M n k1 = x := by rw [← hLn.2.2.1 k1 hk1]; exact hk1_eq.symm
    have h2 : MATRIX_1.entry M m k2 = x := by rw [← hLm.2.2.1 k2 hk2]; exact hk2_eq.symm
    have hconst := hXeq m hm k2 k1
      (by rw [← FINSEQ_1.def3 hXm.1.1, hXm.2.1, hLm.2.1]; exact hk2)
      (by rw [← FINSEQ_1.def3 hXm.1.1, hXm.2.1, hLm.2.1]; exact hk1)
    rw [X_axis_Line_apply hM hm hk2, X_axis_Line_apply hM hm hk1] at hconst
    rw [h1, ← h2, hconst]
  have hnn : ORDINAL1.isNatural n := mem_seg_isNat (FINSEQ_1.def3 hM.1.1 ▸ hn)
  have hmn : ORDINAL1.isNatural m := mem_seg_isNat (FINSEQ_1.def3 hM.1.1 ▸ hm)
  rcases XXREAL_0.le_connected (realE (nat_isReal hnn)) (realE (nat_isReal hmn)) with hle | hle
  · rcases nat_lt_or_eq_of_le hle with hlt | heq
    · have := hXinc k1 hk1 n m (realE (nat_isReal hnn)) (realE (nat_isReal hmn)) (hdomXc.symm ▸ hn) (hdomXc.symm ▸ hm) hlt
      exact False.elim (this.2 heq_coord)
    · exact heq
  · rcases nat_lt_or_eq_of_le hle with hlt | heq
    · have := hXinc k1 hk1 m n (realE (nat_isReal hmn)) (realE (nat_isReal hnn)) (hdomXc.symm ▸ hm) (hdomXc.symm ▸ hn) hlt
      exact False.elim (this.2 heq_coord.symm)
    · exact heq.symm

/-- `GOBOARD1:4` (`Th4`): in a `Y_increasing-in-line` `Y_equal-in-column` matrix, distinct columns have disjoint ranges. -/
theorem th4 {M x n m : TarskiSet.{u}}
    (hM : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M)
    (hYinc : isYIncreasingInLine M)
    (hYeq : isYEqualInColumn M)
    (hxn : x ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M n))
    (hxm : x ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier M m))
    (hn : n ∈ FINSEQ_1.Seg (MATRIX_1.width M))
    (hm : m ∈ FINSEQ_1.Seg (MATRIX_1.width M)) :
    n = m := by
  have hCn := MATRIX_1.Col_spec hM hn
  have hCm := MATRIX_1.Col_spec hM hm
  rcases (FUNCT_1.def3 hCn.1.1.1.2).mp hxn with ⟨k1, hk1_dom, hk1_eq⟩
  rcases (FUNCT_1.def3 hCm.1.1.1.2).mp hxm with ⟨k2, hk2_dom, hk2_eq⟩
  have hk1 : k1 ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hM.1.1, ← hCn.2.1, FINSEQ_1.def3 hCn.1.1]; exact hk1_dom
  have hk2 : k2 ∈ RELAT_1.dom M := by
    rw [← FINSEQ_1.def3 hM.1.1, ← hCm.2.1, FINSEQ_1.def3 hCm.1.1]; exact hk2_dom
  have hYm := Y_axis_spec hCm.1
  have hYl := Y_axis_spec (MATRIX_1.Line_spec hM hk1).1
  have hdomYl : RELAT_1.dom (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M k1)) = FINSEQ_1.Seg (MATRIX_1.width M) := by
    rw [← FINSEQ_1.def3 hYl.1.1, hYl.2.1, (MATRIX_1.Line_spec hM hk1).2.1]
  have heq_coord : FUNCT_1.apply (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M k1)) n =
      FUNCT_1.apply (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier M k1)) m := by
    rw [Y_axis_Line_apply hM hk1 hn, Y_axis_Line_apply hM hk1 hm]
    have h1 : MATRIX_1.entry M k1 n = x := by rw [← hCn.2.2.1 k1 hk1]; exact hk1_eq.symm
    have h2 : MATRIX_1.entry M k2 m = x := by rw [← hCm.2.2.1 k2 hk2]; exact hk2_eq.symm
    have hconst := hYeq m hm k2 k1
      (by rw [← FINSEQ_1.def3 hYm.1.1, hYm.2.1, hCm.2.1, FINSEQ_1.def3 hM.1.1]; exact hk2)
      (by rw [← FINSEQ_1.def3 hYm.1.1, hYm.2.1, hCm.2.1, FINSEQ_1.def3 hM.1.1]; exact hk1)
    rw [Y_axis_Col_apply hM hm hk2, Y_axis_Col_apply hM hm hk1] at hconst
    rw [h1, ← h2, hconst]
  have hnn : ORDINAL1.isNatural n := mem_seg_isNat hn
  have hmn : ORDINAL1.isNatural m := mem_seg_isNat hm
  rcases XXREAL_0.le_connected (realE (nat_isReal hnn)) (realE (nat_isReal hmn)) with hle | hle
  · rcases nat_lt_or_eq_of_le hle with hlt | heq
    · have := hYinc k1 hk1 n m (realE (nat_isReal hnn)) (realE (nat_isReal hmn)) (hdomYl.symm ▸ hn) (hdomYl.symm ▸ hm) hlt
      exact False.elim (this.2 heq_coord)
    · exact heq
  · rcases nat_lt_or_eq_of_le hle with hlt | heq
    · have := hYinc k1 hk1 m n (realE (nat_isReal hmn)) (realE (nat_isReal hnn)) (hdomYl.symm ▸ hm) (hdomYl.symm ▸ hn) hlt
      exact False.elim (this.2 heq_coord.symm)
    · exact heq.symm

/-- `GOBOARD1:5` (`Th5`): entries of a Go-board are uniquely indexed. -/
theorem th5 {G x m k i j : TarskiSet.{u}}
    (hG : isGoBoard G)
    (h1 : x = MATRIX_1.entry G m k)
    (h2 : x = MATRIX_1.entry G i j)
    (hmk : TARSKI.pair m k ∈ MATRIX_1.Indices G)
    (hij : TARSKI.pair i j ∈ MATRIX_1.Indices G) :
    m = i ∧ k = j := by
  have ⟨hm, hk⟩ := ZFMISC_1.th87.mp hmk
  have ⟨hi, hj⟩ := ZFMISC_1.th87.mp hij
  have hLm := MATRIX_1.Line_spec hG.1 hm
  have hLi := MATRIX_1.Line_spec hG.1 hi
  have hCk := MATRIX_1.Col_spec hG.1 hk
  have hCj := MATRIX_1.Col_spec hG.1 hj
  have hxmL : x ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G m) :=
    (FUNCT_1.def3 hLm.1.1.1.2).mpr ⟨k, by rw [← FINSEQ_1.def3 hLm.1.1, hLm.2.1]; exact hk, h1.trans (hLm.2.2.1 k hk).symm⟩
  have hxiL : x ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) :=
    (FUNCT_1.def3 hLi.1.1.1.2).mpr ⟨j, by rw [← FINSEQ_1.def3 hLi.1.1, hLi.2.1]; exact hj, h2.trans (hLi.2.2.1 j hj).symm⟩
  have hxkC : x ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) :=
    (FUNCT_1.def3 hCk.1.1.1.2).mpr ⟨m, by rw [← FINSEQ_1.def3 hCk.1.1, hCk.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hm, h1.trans (hCk.2.2.1 m hm).symm⟩
  have hxjC : x ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) :=
    (FUNCT_1.def3 hCj.1.1.1.2).mpr ⟨i, by rw [← FINSEQ_1.def3 hCj.1.1, hCj.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hi, h2.trans (hCj.2.2.1 i hi).symm⟩
  exact ⟨th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hxmL hxiL hm hi,
         th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hxkC hxjC hk hj⟩

/-- `GOBOARD1:6` (`Th6`): `m ∈ dom f ∧ f/.1 ∈ rng Col(G, 1) → (f|m)/.1 ∈ rng Col(G, 1)`. -/
theorem th6 {G f m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hm : ORDINAL1.isNatural m)
    (hmdom : m ∈ RELAT_1.dom f)
    (h1 : PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) :
    PARTFUN1.apply_at (FINSEQ_1.cut f m) FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) := by
  have hmb := (mem_dom_iff_bounds hf.1 hm).mp hmdom
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.cut f m) := by
    unfold FINSEQ_1.cut; rw [RELAT_1.th61]
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨?_, (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hmb.1⟩⟩
    exact (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hmb.1 hmb.2⟩
  rwa [FINSEQ_4.th70 hf hm h1dom]

/-- `GOBOARD1:7` (`Th7`): `m ∈ dom f ∧ f/.m ∈ rng Col(G, width G) → (f|m)/.len(f|m) ∈ rng Col(G, width G)`. -/
theorem th7 {G f m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hm : ORDINAL1.isNatural m)
    (hmdom : m ∈ RELAT_1.dom f)
    (hmC : PARTFUN1.apply_at f m ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G))) :
    PARTFUN1.apply_at (FINSEQ_1.cut f m) (FINSEQ_1.len (FINSEQ_1.cut f m)) ∈
      RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)) := by
  have hmb := (mem_dom_iff_bounds hf.1 hm).mp hmdom
  have hdom : RELAT_1.dom (FINSEQ_1.cut f m) = FINSEQ_1.Seg m := by
    unfold FINSEQ_1.cut; rw [RELAT_1.th61, ← FINSEQ_1.def3 hf.1, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 ((FINSEQ_1.th5 hm (FINSEQ_1.len_isNatural hf.1)).mp hmb.2)
  have hlen : FINSEQ_1.len (FINSEQ_1.cut f m) = m :=
    FINSEQ_1.len_eq_of_dom (FINSEQ_1.cut_isFinSequence hf.1 hm) hm hdom
  have hmdom' : m ∈ RELAT_1.dom (FINSEQ_1.cut f m) := by
    rw [hdom]; exact (FINSEQ_1.th1 hm).mpr ⟨hmb.1, XXREAL_0.le_refl (realE (nat_isReal hm))⟩
  rw [hlen, FINSEQ_4.th70 hf hm hmdom']
  exact hmC

/-- `GOBOARD1:8` (`Th8`): `rng f misses rng Col(G, i) ∧ f/.n = G*(m, k) ∧ n ∈ dom f ∧ m ∈ dom G → i ≠ k`. -/
theorem th8 {G f i n m k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hmiss : XBOOLE_0.misses (RELAT_1.rng f) (RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i)))
    (heq : PARTFUN1.apply_at f n = MATRIX_1.entry G m k)
    (hn : n ∈ RELAT_1.dom f)
    (hm : m ∈ RELAT_1.dom G)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G)) :
    i ≠ k := by
  rintro rfl
  have h1 : MATRIX_1.entry G m i ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, heq.symm⟩
  have hCi := MATRIX_1.Col_spec hG.1 hi
  have h2 : MATRIX_1.entry G m i ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i) :=
    (FUNCT_1.def3 hCi.1.1.1.2).mpr ⟨m, by rw [← FINSEQ_1.def3 hCi.1.1, hCi.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hm, (hCi.2.2.1 m hm).symm⟩
  exact not_mem_empty _ (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩)

/-! ## Section 3: Column deletion `DelCol(G, i)` on a Go-board (`Def8`, `Th9`–`Th21`) -/

/-- `GOBOARD1:def 8` (`DelCol(G, i)`): deleting column `i` from a Go-board `G`
    with `width G > 1` yields `MATRIX_2.DelCol (TOP-REAL 2).carrier G i`. -/
noncomputable abbrev DelCol (G i : TarskiSet.{u}) : TarskiSet.{u} :=
  MATRIX_2.DelCol TOPREAL1.TOP_REAL_2.{u}.carrier G i

/-- `GOBOARD1:9` (`Th9`): `i ∈ Seg (width G) ∧ width G > 1 ∧ k ∈ dom G →
    Line(DelCol(G, i), k) = Del(Line(G, k), i)`. -/
theorem th9 {G i k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (_hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (_hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (hk : k ∈ RELAT_1.dom G) :
    MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k =
      FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k) i := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hkD : k ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hk
  have hL_D := MATRIX_1.Line_spec hD.1 hkD
  have hL_G := MATRIX_1.Line_spec hG.1 hk
  have hDel_fs : FINSEQ_1.isFinSequence (FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k) i) :=
    (FINSEQ_3.th105 hL_G.1).1
  have hrow_eq : FUNCT_1.apply (DelCol G i) k = FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k) i :=
    hD.2.2 k hk
  have hw_pos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len (DelCol G i) := by
    rw [hD.2.1]; exact ((lm1 hG.1).mp hG.2.1).1
  have hrow_rng : FUNCT_1.apply (DelCol G i) k ∈ RELAT_1.rng (DelCol G i) :=
    (FUNCT_1.def3 hD.1.1.1.1.2).mpr ⟨k, hkD, rfl⟩
  have hw_D : MATRIX_1.width (DelCol G i) =
      FINSEQ_1.len (FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k) i) := by
    rw [← hrow_eq]
    exact MATRIX_1.width_eq_len_of_mem hD.1.2 (hrow_eq.symm ▸ hDel_fs) hrow_rng hw_pos
  have hdom_eq : RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k) =
      RELAT_1.dom (FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k) i) := by
    rw [← FINSEQ_1.def3 hL_D.1.1, ← FINSEQ_1.def3 hDel_fs, hL_D.2.1, hw_D]
  apply FUNCT_1.th2 hL_D.1.1.1 hDel_fs.1 hdom_eq
  intro j hj
  have hjS : j ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
    rw [← hL_D.2.1, FINSEQ_1.def3 hL_D.1.1]; exact hj
  rw [hL_D.2.2.1 j hjS]
  unfold MATRIX_1.entry
  rw [hrow_eq]

/-- `GOBOARD1:10` (`Th10`): `i ∈ Seg (width G) ∧ width G = m + 1 ∧ m > 0 → width (DelCol(G, i)) = m`. -/
theorem th10 {G i m : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hm : ORDINAL1.isNatural m)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (_hm0 : (∅ : TarskiSet.{u}) <ᵉ m) :
    MATRIX_1.width (DelCol G i) = m := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hlen_pos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len G := ((lm1 hG.1).mp hG.2.1).1
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom G :=
    (mem_dom_iff_bounds hG.1.1.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
      nat_one_le_of_pos (FINSEQ_1.len_isNatural hG.1.1.1) hlen_pos⟩
  have h1domD : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact h1dom
  have hL1 := MATRIX_1.Line_spec hG.1 h1dom
  have hrow_eq := hD.2.2 FUNCT_3.one h1dom
  have hDel_fs : FINSEQ_1.isFinSequence (FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) i) :=
    (FINSEQ_3.th105 hL1.1).1
  have hrow_rng : FUNCT_1.apply (DelCol G i) FUNCT_3.one ∈ RELAT_1.rng (DelCol G i) :=
    (FUNCT_1.def3 hD.1.1.1.1.2).mpr ⟨FUNCT_3.one, h1domD, rfl⟩
  rw [MATRIX_1.width_eq_len_of_mem hD.1.2 (hrow_eq.symm ▸ hDel_fs) hrow_rng (hD.2.1.symm ▸ hlen_pos), hrow_eq]
  have hi_dom : i ∈ RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) := by
    rw [← FINSEQ_1.def3 hL1.1.1, hL1.2.1]; exact hi
  exact FINSEQ_3.th109 hL1.1.1 hm (hL1.2.1.trans hwm) hi_dom

/-- `GOBOARD1:11` (`Th11`): `i ∈ Seg (width G) ∧ width G > 1 → width G = width (DelCol(G, i)) + 1`. -/
theorem th11 {G i : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    MATRIX_1.width G = MATRIX_1.width (DelCol G i) +ᶜ FUNCT_3.one := by
  have hwn := MATRIX_1.width_isNatural G
  have hm_nat : ORDINAL1.isNatural (MATRIX_1.width G -ᶜ FUNCT_3.one) :=
    (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNat hwn hw.1)
  have hwm : MATRIX_1.width G = (MATRIX_1.width G -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
    XCMPLX_1.th27 (realC (nat_isReal hwn)) (realC one_isReal)
  have hm0 : (∅ : TarskiSet.{u}) <ᵉ MATRIX_1.width G -ᶜ FUNCT_3.one := by
    have hne : MATRIX_1.width G -ᶜ FUNCT_3.one ≠ ∅ := by
      intro h0; rw [h0, zero_add_c one_isReal] at hwm; exact hw.2 hwm.symm
    exact nat_pos_of_ne_zero hm_nat hne
  rw [th10 hG hm_nat hi hwm hm0]
  exact hwm

/-- `GOBOARD1:12` (`Th12`): `DelCol(G, i)*(n, m) = Del(Line(G, n), i).m`. -/
theorem th12 {G i n m : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (hn : n ∈ RELAT_1.dom G)
    (hm : m ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i))) :
    MATRIX_1.entry (DelCol G i) n m =
      FUNCT_1.apply (FINSEQ_3.Del (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n) i) m := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hnD : n ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hn
  rw [← (MATRIX_1.Line_spec hD.1 hnD).2.2.1 m hm, th9 hG hi hw hn]

/-- `GOBOARD1:13` (`Th13`): for `1 ≤ k < i`, `Col(DelCol(G, i), k) = Col(G, k)`. -/
theorem th13 {G i m k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi_nat : ORDINAL1.isNatural i) (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k)
    (hki : k <ᵉ i) :
    MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k =
      MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k ∧
    k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) ∧
    k ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hwD : MATRIX_1.width (DelCol G i) = m := th10 hG hm hi hwm hm0
  have hib := (FINSEQ_1.th1 hi_nat).mp hi
  rw [hwm] at hib
  have hk_le_m : k ≤ᵉ m :=
    (NAT_1.th13 hk hm).mp (lt_of_lt_of_le (realE (nat_isReal hk)) (realE (nat_isReal hi_nat))
      (realE (XREAL_0.add_isReal (nat_isReal hm) one_isReal)) hki hib.2)
  have hkD : k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
    rw [hwD]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_m⟩
  have hkG : k ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
    rw [hwm]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k,
      XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hm)) (realE (XREAL_0.add_isReal (nat_isReal hm) one_isReal)) hk_le_m (nat_le_succ hm)⟩
  have hw1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G := by
    rw [hwm, XCMPLX_0.add_comm (realC (nat_isReal hm)) (realC one_isReal)]; exact XREAL_1.th29 (nat_isReal hm) one_isReal hm0
  have hCD := MATRIX_1.Col_spec hD.1 hkD
  have hCG := MATRIX_1.Col_spec hG.1 hkG
  refine ⟨?_, hkD, hkG⟩
  have hdom : RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k) =
      RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) := by
    rw [← FINSEQ_1.def3 hCD.1.1, ← FINSEQ_1.def3 hCG.1.1, hCD.2.1, hCG.2.1, hD.2.1]
  apply FUNCT_1.th2 hCD.1.1.1 hCG.1.1.1 hdom
  intro n hn
  have hnG : n ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1.1, ← hD.2.1, ← hCD.2.1, FINSEQ_1.def3 hCD.1.1]; exact hn
  have hnD : n ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hnG
  rw [hCD.2.2.1 n hnD, hCG.2.2.1 n hnG, th12 hG hi hw1 hnG hkD]
  have hLn := MATRIX_1.Line_spec hG.1 hnG
  rw [FINSEQ_3.th110 hLn.1.1 hk hi_nat hki, hLn.2.2.1 k hkG]

/-- `GOBOARD1:14` (`Th14`): for `i ≤ k ≤ m`, `Col(DelCol(G, i), k) = Col(G, k + 1)`. -/
theorem th14 {G i m k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi_nat : ORDINAL1.isNatural i) (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hik : i ≤ᵉ k)
    (hkm : k ≤ᵉ m) :
    MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k =
      MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (k +ᶜ FUNCT_3.one) ∧
    k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) ∧
    k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hwD : MATRIX_1.width (DelCol G i) = m := th10 hG hm hi hwm hm0
  have hib := (FINSEQ_1.th1 hi_nat).mp hi
  have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi_nat)) (realE (nat_isReal hk)) hib.1 hik
  have hkD : k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
    rw [hwD]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkm⟩
  have hk1G : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
    rw [hwm]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr
      ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk),
       (XREAL_1.th6 (nat_isReal hk) (nat_isReal hm) one_isReal).mp hkm⟩
  have hw1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G := by
    rw [hwm, XCMPLX_0.add_comm (realC (nat_isReal hm)) (realC one_isReal)]; exact XREAL_1.th29 (nat_isReal hm) one_isReal hm0
  have hCD := MATRIX_1.Col_spec hD.1 hkD
  have hCG := MATRIX_1.Col_spec hG.1 hk1G
  refine ⟨?_, hkD, hk1G⟩
  have hdom : RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k) =
      RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (k +ᶜ FUNCT_3.one)) := by
    rw [← FINSEQ_1.def3 hCD.1.1, ← FINSEQ_1.def3 hCG.1.1, hCD.2.1, hCG.2.1, hD.2.1]
  apply FUNCT_1.th2 hCD.1.1.1 hCG.1.1.1 hdom
  intro n hn
  have hnG : n ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1.1, ← hD.2.1, ← hCD.2.1, FINSEQ_1.def3 hCD.1.1]; exact hn
  have hnD : n ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hnG
  rw [hCD.2.2.1 n hnD, hCG.2.2.1 n hnG, th12 hG hi hw1 hnG hkD]
  have hLn := MATRIX_1.Line_spec hG.1 hnG
  have hidom : i ∈ RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n) := by
    rw [← FINSEQ_1.def3 hLn.1.1, hLn.2.1]; exact hi
  rw [FINSEQ_3.th111 hLn.1.1 hk hm hi_nat (hLn.2.1.trans hwm) hidom hik hkm, hLn.2.2.1 (k +ᶜ FUNCT_3.one) hk1G]

/-- `GOBOARD1:def 8` Go-board preservation: `DelCol(G, i)` is a `Go-board` when `i ∈ Seg (width G)` and `width G > 1`. -/
theorem DelCol_isGoBoard {G i : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    isGoBoard (DelCol G i) := by
  classical
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hwn := MATRIX_1.width_isNatural G
  have hi_nat := mem_seg_isNat hi
  have hm_nat : ORDINAL1.isNatural (MATRIX_1.width G -ᶜ FUNCT_3.one) :=
    (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNat hwn hw.1)
  have hwm : MATRIX_1.width G = (MATRIX_1.width G -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
    XCMPLX_1.th27 (realC (nat_isReal hwn)) (realC one_isReal)
  have hm0 : (∅ : TarskiSet.{u}) <ᵉ MATRIX_1.width G -ᶜ FUNCT_3.one := by
    have hne : MATRIX_1.width G -ᶜ FUNCT_3.one ≠ ∅ := by
      intro h0; rw [h0, zero_add_c one_isReal] at hwm; exact hw.2 hwm.symm
    exact nat_pos_of_ne_zero hm_nat hne
  have hwD : MATRIX_1.width (DelCol G i) = MATRIX_1.width G -ᶜ FUNCT_3.one :=
    th10 hG hm_nat hi hwm hm0
  have hneD : ¬ RELAT_1.isEmptyYieldingSet (DelCol G i) :=
    (lm1 hD.1).mpr ⟨hD.2.1.symm ▸ ((lm1 hG.1).mp hG.2.1).1, hwD.symm ▸ hm0⟩
  have hcol_eq : ∀ k, k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) →
      ∃ k', k' ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧
        MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) k =
          MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k' := by
    intro k hkD
    have hkn := mem_seg_isNat hkD
    have hkb := (FINSEQ_1.th1 hkn).mp hkD
    rw [hwD] at hkb
    rcases XXREAL_0.le_connected (realE (nat_isReal hkn)) (realE (nat_isReal hi_nat)) with hle | hge
    · rcases nat_lt_or_eq_of_le hle with hlt | rfl
      · have h13 := th13 hG hi_nat hm_nat hkn hi hwm hm0 hkb.1 hlt
        exact ⟨k, h13.2.2, h13.1⟩
      · have h14 := th14 hG hi_nat hm_nat hkn hi hwm hm0 (XXREAL_0.le_refl (realE (nat_isReal hkn))) hkb.2
        exact ⟨k +ᶜ FUNCT_3.one, h14.2.2, h14.1⟩
    · have h14 := th14 hG hi_nat hm_nat hkn hi hwm hm0 hge hkb.2
      exact ⟨k +ᶜ FUNCT_3.one, h14.2.2, h14.1⟩
  have hentry_map : ∀ n k, n ∈ RELAT_1.dom G → k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) →
      MATRIX_1.entry (DelCol G i) n k =
        if k <ᵉ i then MATRIX_1.entry G n k else MATRIX_1.entry G n (k +ᶜ FUNCT_3.one) := by
    intro n k hn hkD
    have hkn := mem_seg_isNat hkD
    have hkb := (FINSEQ_1.th1 hkn).mp hkD
    rw [hwD] at hkb
    have hnD : n ∈ RELAT_1.dom (DelCol G i) := by
      rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hn
    by_cases hlt : k <ᵉ i
    · rw [ite_eq_left hlt]
      have h13 := th13 hG hi_nat hm_nat hkn hi hwm hm0 hkb.1 hlt
      rw [← (MATRIX_1.Col_spec hD.1 hkD).2.2.1 n hnD, h13.1, (MATRIX_1.Col_spec hG.1 h13.2.2).2.2.1 n hn]
    · rw [ite_eq_right hlt]
      have hge : i ≤ᵉ k := by
        rcases XXREAL_0.le_connected (realE (nat_isReal hkn)) (realE (nat_isReal hi_nat)) with h1 | h2
        · rcases nat_lt_or_eq_of_le h1 with hlt' | rfl
          · exact False.elim (hlt hlt')
          · exact XXREAL_0.le_refl (realE (nat_isReal hkn))
        · exact h2
      have h14 := th14 hG hi_nat hm_nat hkn hi hwm hm0 hge hkb.2
      rw [← (MATRIX_1.Col_spec hD.1 hkD).2.2.1 n hnD, h14.1, (MATRIX_1.Col_spec hG.1 h14.2.2).2.2.1 n hn]
  refine ⟨hD.1, hneD, ?_, ?_, ?_, ?_⟩
  · -- X_equal-in-line
    intro n hnD k1 k2 hk1 hk2
    have hnG : n ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1, ← hD.2.1, FINSEQ_1.def3 hD.1.1.1]; exact hnD
    have hLD := MATRIX_1.Line_spec hD.1 hnD
    have hXD := X_axis_spec hLD.1
    have hk1S : k1 ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
      rw [← hLD.2.1, FINSEQ_1.def3 hLD.1.1, ← FINSEQ_1.def3 hLD.1.1, ← hXD.2.1, FINSEQ_1.def3 hXD.1.1]; exact hk1
    have hk2S : k2 ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
      rw [← hLD.2.1, FINSEQ_1.def3 hLD.1.1, ← FINSEQ_1.def3 hLD.1.1, ← hXD.2.1, FINSEQ_1.def3 hXD.1.1]; exact hk2
    rw [X_axis_Line_apply hD.1 hnD hk1S, X_axis_Line_apply hD.1 hnD hk2S]
    rcases hcol_eq k1 hk1S with ⟨k1', hk1'G, hC1⟩
    rcases hcol_eq k2 hk2S with ⟨k2', hk2'G, hC2⟩
    have he1 : MATRIX_1.entry (DelCol G i) n k1 = MATRIX_1.entry G n k1' := by
      rw [← (MATRIX_1.Col_spec hD.1 hk1S).2.2.1 n hnD, hC1, (MATRIX_1.Col_spec hG.1 hk1'G).2.2.1 n hnG]
    have he2 : MATRIX_1.entry (DelCol G i) n k2 = MATRIX_1.entry G n k2' := by
      rw [← (MATRIX_1.Col_spec hD.1 hk2S).2.2.1 n hnD, hC2, (MATRIX_1.Col_spec hG.1 hk2'G).2.2.1 n hnG]
    rw [he1, he2]
    have hLG := MATRIX_1.Line_spec hG.1 hnG
    have hXG := X_axis_spec hLG.1
    have hconst := hG.2.2.1 n hnG k1' k2'
      (by rw [← FINSEQ_1.def3 hXG.1.1, hXG.2.1, hLG.2.1]; exact hk1'G)
      (by rw [← FINSEQ_1.def3 hXG.1.1, hXG.2.1, hLG.2.1]; exact hk2'G)
    rwa [X_axis_Line_apply hG.1 hnG hk1'G, X_axis_Line_apply hG.1 hnG hk2'G] at hconst
  · -- Y_equal-in-column
    intro k hkD
    rcases hcol_eq k hkD with ⟨k', hk'G, hC⟩
    rw [hC]; exact hG.2.2.2.1 k' hk'G
  · -- Y_increasing-in-line
    intro n hnD e1 e2 _ _ he1 he2 hlt
    have hnG : n ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1, ← hD.2.1, FINSEQ_1.def3 hD.1.1.1]; exact hnD
    have hLD := MATRIX_1.Line_spec hD.1 hnD
    have hYD := Y_axis_spec hLD.1
    have he1S : e1 ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
      rw [← hLD.2.1, ← hYD.2.1, FINSEQ_1.def3 hYD.1.1]; exact he1
    have he2S : e2 ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := by
      rw [← hLD.2.1, ← hYD.2.1, FINSEQ_1.def3 hYD.1.1]; exact he2
    have he1n := mem_seg_isNat he1S; have he2n := mem_seg_isNat he2S
    have he1b := (FINSEQ_1.th1 he1n).mp he1S; have he2b := (FINSEQ_1.th1 he2n).mp he2S
    rw [hwD] at he1b he2b
    rw [Y_axis_Line_apply hD.1 hnD he1S, Y_axis_Line_apply hD.1 hnD he2S,
        hentry_map n e1 hnG he1S, hentry_map n e2 hnG he2S]
    have hLG := MATRIX_1.Line_spec hG.1 hnG
    have hYG := Y_axis_spec hLG.1
    have hdomYG : RELAT_1.dom (Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n)) =
        FINSEQ_1.Seg (MATRIX_1.width G) := by
      rw [← FINSEQ_1.def3 hYG.1.1, hYG.2.1, hLG.2.1]
    by_cases h1 : e1 <ᵉ i
    · rw [ite_eq_left h1]
      have he1G := (th13 hG hi_nat hm_nat he1n hi hwm hm0 he1b.1 h1).2.2
      by_cases h2 : e2 <ᵉ i
      · rw [ite_eq_left h2]
        have he2G := (th13 hG hi_nat hm_nat he2n hi hwm hm0 he2b.1 h2).2.2
        have hinc := hG.2.2.2.2.1 n hnG e1 e2 (realE (nat_isReal he1n)) (realE (nat_isReal he2n))
          (hdomYG.symm ▸ he1G) (hdomYG.symm ▸ he2G) hlt
        rwa [Y_axis_Line_apply hG.1 hnG he1G, Y_axis_Line_apply hG.1 hnG he2G] at hinc
      · rw [ite_eq_right h2]
        have h2ge : i ≤ᵉ e2 := by
          rcases XXREAL_0.le_connected (realE (nat_isReal he2n)) (realE (nat_isReal hi_nat)) with hle | hge
          · rcases nat_lt_or_eq_of_le hle with hlt' | rfl
            · exact False.elim (h2 hlt')
            · exact XXREAL_0.le_refl (realE (nat_isReal he2n))
          · exact hge
        have he2G := (th14 hG hi_nat hm_nat he2n hi hwm hm0 h2ge he2b.2).2.2
        have hlt' : e1 <ᵉ e2 +ᶜ FUNCT_3.one :=
          lt_of_lt_of_le (realE (nat_isReal he1n)) (realE (nat_isReal he2n))
            (realE (XREAL_0.add_isReal (nat_isReal he2n) one_isReal)) hlt (nat_le_succ he2n)
        have hinc := hG.2.2.2.2.1 n hnG e1 (e2 +ᶜ FUNCT_3.one) (realE (nat_isReal he1n))
          (realE (XREAL_0.add_isReal (nat_isReal he2n) one_isReal))
          (hdomYG.symm ▸ he1G) (hdomYG.symm ▸ he2G) hlt'
        rwa [Y_axis_Line_apply hG.1 hnG he1G, Y_axis_Line_apply hG.1 hnG he2G] at hinc
    · rw [ite_eq_right h1]
      have h1ge : i ≤ᵉ e1 := by
        rcases XXREAL_0.le_connected (realE (nat_isReal he1n)) (realE (nat_isReal hi_nat)) with hle | hge
        · rcases nat_lt_or_eq_of_le hle with hlt' | rfl
          · exact False.elim (h1 hlt')
          · exact XXREAL_0.le_refl (realE (nat_isReal he1n))
        · exact hge
      have h2ge : i ≤ᵉ e2 :=
        XXREAL_0.th2 (realE (nat_isReal hi_nat)) (realE (nat_isReal he1n)) (realE (nat_isReal he2n)) h1ge hlt.1
      have h2not : ¬ e2 <ᵉ i := fun h2lt =>
        h2lt.2 (XXREAL_0.th1 (realE (nat_isReal he2n)) (realE (nat_isReal hi_nat)) h2lt.1 h2ge)
      rw [ite_eq_right h2not]
      have he1G := (th14 hG hi_nat hm_nat he1n hi hwm hm0 h1ge he1b.2).2.2
      have he2G := (th14 hG hi_nat hm_nat he2n hi hwm hm0 h2ge he2b.2).2.2
      have hlt' : e1 +ᶜ FUNCT_3.one <ᵉ e2 +ᶜ FUNCT_3.one :=
        (XREAL_1.th8 (nat_isReal he1n) (nat_isReal he2n) one_isReal one_isReal hlt (XXREAL_0.le_refl (realE one_isReal)))
      have hinc := hG.2.2.2.2.1 n hnG (e1 +ᶜ FUNCT_3.one) (e2 +ᶜ FUNCT_3.one)
        (realE (XREAL_0.add_isReal (nat_isReal he1n) one_isReal))
        (realE (XREAL_0.add_isReal (nat_isReal he2n) one_isReal))
        (hdomYG.symm ▸ he1G) (hdomYG.symm ▸ he2G) hlt'
      rwa [Y_axis_Line_apply hG.1 hnG he1G, Y_axis_Line_apply hG.1 hnG he2G] at hinc
  · -- X_increasing-in-column
    intro k hkD
    rcases hcol_eq k hkD with ⟨k', hk'G, hC⟩
    rw [hC]; exact hG.2.2.2.2.2 k' hk'G

/-- `GOBOARD1:15` (`Th15`): for `1 ≤ k < i`, `DelCol(G, i)*(n, k) = G*(n, k)`. -/
theorem th15 {G i m n k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi_nat : ORDINAL1.isNatural i) (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hn : n ∈ RELAT_1.dom G)
    (h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k)
    (hki : k <ᵉ i) :
    MATRIX_1.entry (DelCol G i) n k = MATRIX_1.entry G n k ∧
    k ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have h13 := th13 hG hi_nat hm hk hi hwm hm0 h1k hki
  have hnD : n ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hn
  refine ⟨?_, h13.2.2⟩
  rw [← (MATRIX_1.Col_spec hD.1 h13.2.1).2.2.1 n hnD, h13.1, (MATRIX_1.Col_spec hG.1 h13.2.2).2.2.1 n hn]

/-- `GOBOARD1:16` (`Th16`): for `i ≤ k ≤ m`, `DelCol(G, i)*(n, k) = G*(n, k + 1)`. -/
theorem th16 {G i m n k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hi_nat : ORDINAL1.isNatural i) (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hn : n ∈ RELAT_1.dom G)
    (hik : i ≤ᵉ k)
    (hkm : k ≤ᵉ m) :
    MATRIX_1.entry (DelCol G i) n k = MATRIX_1.entry G n (k +ᶜ FUNCT_3.one) ∧
    k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have h14 := th14 hG hi_nat hm hk hi hwm hm0 hik hkm
  have hnD : n ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hn
  refine ⟨?_, h14.2.2⟩
  rw [← (MATRIX_1.Col_spec hD.1 h14.2.1).2.2.1 n hnD, h14.1, (MATRIX_1.Col_spec hG.1 h14.2.2).2.2.1 n hn]

/-- `GOBOARD1:17` (`Th17`): `Col(DelCol(G, 1), k) = Col(G, k + 1)`. -/
theorem th17 {G m k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hm : ORDINAL1.isNatural m)
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hk : k ∈ FINSEQ_1.Seg m) :
    MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G FUNCT_3.one) k =
      MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (k +ᶜ FUNCT_3.one) ∧
    k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G FUNCT_3.one)) ∧
    k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have h1G : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
      nat_one_le_of_pos (MATRIX_1.width_isNatural G) ((lm1 hG.1).mp hG.2.1).2⟩
  have hkn := mem_seg_isNat hk
  have hkb := (FINSEQ_1.th1 hkn).mp hk
  exact th14 hG one_isNat hm hkn h1G hwm hm0 hkb.1 hkb.2

/-- `GOBOARD1:18` (`Th18`): `DelCol(G, 1)*(n, k) = G*(n, k + 1)`. -/
theorem th18 {G m k n : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hm : ORDINAL1.isNatural m)
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hk : k ∈ FINSEQ_1.Seg m)
    (hn : n ∈ RELAT_1.dom G) :
    MATRIX_1.entry (DelCol G FUNCT_3.one) n k = MATRIX_1.entry G n (k +ᶜ FUNCT_3.one) ∧
    (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have h1G : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
      nat_one_le_of_pos (MATRIX_1.width_isNatural G) ((lm1 hG.1).mp hG.2.1).2⟩
  have hkn := mem_seg_isNat hk
  have hkb := (FINSEQ_1.th1 hkn).mp hk
  exact ⟨(th16 hG one_isNat hm hkn h1G hwm hm0 hn hkb.1 hkb.2).1, h1G⟩

/-- `GOBOARD1:19` (`Th19`): `Col(DelCol(G, width G), k) = Col(G, k)`. -/
theorem th19 {G m k : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hm : ORDINAL1.isNatural m)
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hk : k ∈ FINSEQ_1.Seg m) :
    MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) k =
      MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k ∧
    k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G (MATRIX_1.width G))) := by
  have hwG : MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 (MATRIX_1.width_isNatural G)).mpr
      ⟨nat_one_le_of_pos (MATRIX_1.width_isNatural G) ((lm1 hG.1).mp hG.2.1).2,
       XXREAL_0.le_refl (realE (nat_isReal (MATRIX_1.width_isNatural G)))⟩
  have hkn := mem_seg_isNat hk
  have hkb := (FINSEQ_1.th1 hkn).mp hk
  have hlt : k <ᵉ MATRIX_1.width G := by
    rw [hwm]; exact (NAT_1.th13 hkn hm).mpr hkb.2
  have h13 := th13 hG (MATRIX_1.width_isNatural G) hm hkn hwG hwm hm0 hkb.1 hlt
  exact ⟨h13.1, h13.2.1⟩

/-- `GOBOARD1:20` (`Th20`): `DelCol(G, width G)*(n, k) = G*(n, k)`. -/
theorem th20 {G m k n : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hm : ORDINAL1.isNatural m)
    (hwm : MATRIX_1.width G = m +ᶜ FUNCT_3.one)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m)
    (hk : k ∈ FINSEQ_1.Seg m)
    (hn : n ∈ RELAT_1.dom G) :
    k ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧
    MATRIX_1.entry (DelCol G (MATRIX_1.width G)) n k = MATRIX_1.entry G n k ∧
    MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
  have hwG : MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 (MATRIX_1.width_isNatural G)).mpr
      ⟨nat_one_le_of_pos (MATRIX_1.width_isNatural G) ((lm1 hG.1).mp hG.2.1).2,
       XXREAL_0.le_refl (realE (nat_isReal (MATRIX_1.width_isNatural G)))⟩
  have hkn := mem_seg_isNat hk
  have hkb := (FINSEQ_1.th1 hkn).mp hk
  have hlt : k <ᵉ MATRIX_1.width G := by
    rw [hwm]; exact (NAT_1.th13 hkn hm).mpr hkb.2
  have h15 := th15 hG (MATRIX_1.width_isNatural G) hm hkn hwG hwm hm0 hn hkb.1 hlt
  exact ⟨h15.2, h15.1, hwG⟩

/-- `GOBOARD1:21` (`Th21`): if `rng f` misses `Col(G, i)` and `f/.n ∈ rng Line(G, m)`,
    then `f/.n ∈ rng Line(DelCol(G, i), m)`. -/
theorem th21 {G f i n m : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hmiss : XBOOLE_0.misses (RELAT_1.rng f) (RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i)))
    (hfnL : PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G m))
    (hn : n ∈ RELAT_1.dom f)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hm : m ∈ RELAT_1.dom G)
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G i) m) := by
  have hD := MATRIX_2.DelCol_spec (i := i) hG.1
  have hLG := MATRIX_1.Line_spec hG.1 hm
  rcases (FUNCT_1.def3 hLG.1.1.1.2).mp hfnL with ⟨k, hkdom, hkeq⟩
  have hkG : k ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
    rw [← hLG.2.1, FINSEQ_1.def3 hLG.1.1]; exact hkdom
  have hfeq : PARTFUN1.apply_at f n = MATRIX_1.entry G m k := by
    rw [hkeq, hLG.2.2.1 k hkG]
  have hine : i ≠ k := th8 hG hf hmiss hfeq hn hm hi
  have hwn := MATRIX_1.width_isNatural G
  have hi_nat := mem_seg_isNat hi
  have hk_nat := mem_seg_isNat hkG
  have hkb := (FINSEQ_1.th1 hk_nat).mp hkG
  have hm_nat : ORDINAL1.isNatural (MATRIX_1.width G -ᶜ FUNCT_3.one) :=
    (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNat hwn hw.1)
  have hwm : MATRIX_1.width G = (MATRIX_1.width G -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
    XCMPLX_1.th27 (realC (nat_isReal hwn)) (realC one_isReal)
  have hm0 : (∅ : TarskiSet.{u}) <ᵉ MATRIX_1.width G -ᶜ FUNCT_3.one := by
    have hne : MATRIX_1.width G -ᶜ FUNCT_3.one ≠ ∅ := by
      intro h0; rw [h0, zero_add_c one_isReal] at hwm; exact hw.2 hwm.symm
    exact nat_pos_of_ne_zero hm_nat hne
  have hwD : MATRIX_1.width (DelCol G i) = MATRIX_1.width G -ᶜ FUNCT_3.one :=
    th10 hG hm_nat hi hwm hm0
  have hmD : m ∈ RELAT_1.dom (DelCol G i) := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hD.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hm
  have hLD := MATRIX_1.Line_spec hD.1 hmD
  rcases XXREAL_0.le_connected (realE (nat_isReal hk_nat)) (realE (nat_isReal hi_nat)) with hle | hge
  · have hlt : k <ᵉ i := ⟨hle, fun h => hine h.symm⟩
    have h13 := th13 hG hi_nat hm_nat hk_nat hi hwm hm0 hkb.1 hlt
    have h15 := th15 hG hi_nat hm_nat hk_nat hi hwm hm0 hm hkb.1 hlt
    refine (FUNCT_1.def3 hLD.1.1.1.2).mpr ⟨k, by rw [← FINSEQ_1.def3 hLD.1.1, hLD.2.1]; exact h13.2.1, ?_⟩
    rw [hLD.2.2.1 k h13.2.1, h15.1, hfeq]
  · have hlt : i <ᵉ k := ⟨hge, hine⟩
    have hk1_nat : ORDINAL1.isNatural (k -ᶜ FUNCT_3.one) :=
      (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNat hk_nat hkb.1)
    have hk1_add : (k -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = k :=
      (XCMPLX_1.th27 (realC (nat_isReal hk_nat)) (realC one_isReal)).symm
    have hi_le : i ≤ᵉ k -ᶜ FUNCT_3.one :=
      (NAT_1.th13 hi_nat hk1_nat).mp (hk1_add.symm ▸ hlt)
    have hk1_le : k -ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G -ᶜ FUNCT_3.one := by
      have h := (XREAL_1.th6 (nat_isReal hk1_nat) (nat_isReal hm_nat) one_isReal).mpr
      rw [hk1_add, ← hwm] at h; exact h hkb.2
    have h14 := th14 hG hi_nat hm_nat hk1_nat hi hwm hm0 hi_le hk1_le
    have h16 := th16 hG hi_nat hm_nat hk1_nat hi hwm hm0 hm hi_le hk1_le
    rw [hk1_add] at h16
    refine (FUNCT_1.def3 hLD.1.1.1.2).mpr ⟨k -ᶜ FUNCT_3.one, by rw [← FINSEQ_1.def3 hLD.1.1, hLD.2.1]; exact h14.2.1, ?_⟩
    rw [hLD.2.2.1 (k -ᶜ FUNCT_3.one) h14.2.1, h16.1, hfeq]


/-! ### `GOBOARD1:def 9` (`isSequenceOn`), `Lm2`, and `Th22`–`Th25` -/

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_comm (realC ha) (realC zero_isReal)]; exact zero_add_c ha

private theorem mem_Seg_isNat {n x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.Seg n) : ORDINAL1.isNatural x :=
  ((AXIOMS.sep_iff _ _ _).mp hx).1

private theorem le_of_add_le_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a +ᶜ c ≤ᵉ b +ᶜ c) : a ≤ᵉ b :=
  (XREAL_1.th6 ha hb hc).mpr h

private theorem le_of_add_le_add_left {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : c +ᶜ a ≤ᵉ c +ᶜ b) : a ≤ᵉ b := by
  rw [XCMPLX_0.add_comm (realC hc) (realC ha), XCMPLX_0.add_comm (realC hc) (realC hb)] at h
  exact (XREAL_1.th6 ha hb hc).mpr h

private theorem mem_dom_isNat {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hx : x ∈ RELAT_1.dom f) : ORDINAL1.isNatural x :=
  mem_Seg_isNat (FINSEQ_1.def3 hf ▸ hx)

private theorem cabs_nat_sub_eq_one_iff {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    COMPLEX1.cabs (a -ᶜ b) = FUNCT_3.one ↔ (a = b +ᶜ FUNCT_3.one ∨ b = a +ᶜ FUNCT_3.one) := by
  have haR := nat_isReal ha
  have hbR := nat_isReal hb
  have hsubR := XREAL_0.sub_isReal haR hbR
  constructor
  · intro habs
    rcases ABSVALUE.th1 hsubR with hpos | hneg
    · left
      have h1 : a -ᶜ b = FUNCT_3.one := hpos.symm.trans habs
      have h2 := congrArg (· +ᶜ b) h1
      rw [← XCMPLX_1.th27 (realC haR) (realC hbR), XCMPLX_0.add_comm (realC one_isReal) (realC hbR)] at h2
      exact h2
    · right
      have h1 : -ᶜ (a -ᶜ b) = FUNCT_3.one := hneg.symm.trans habs
      rw [XCMPLX_1.th142 (realC haR) (realC hbR)] at h1
      have h2 := congrArg (· +ᶜ a) h1
      rw [← XCMPLX_1.th27 (realC hbR) (realC haR), XCMPLX_0.add_comm (realC one_isReal) (realC haR)] at h2
      exact h2
  · rintro (rfl | rfl)
    · have h1 : (b +ᶜ FUNCT_3.one) -ᶜ b = FUNCT_3.one := by
        rw [XCMPLX_0.add_comm (realC hbR) (realC one_isReal), ← XCMPLX_1.th26 (realC one_isReal) (realC hbR)]
      rw [h1]; exact COMPLEX1.th43 one_isReal zero_lt_one.1
    · have h1 : a -ᶜ (a +ᶜ FUNCT_3.one) = -ᶜ FUNCT_3.one := by
        rw [← XCMPLX_1.th142 (realC (nat_isReal (NAT_1.add_isNatural ha one_isNat))) (realC haR),
            XCMPLX_0.add_comm (realC haR) (realC one_isReal), ← XCMPLX_1.th26 (realC one_isReal) (realC haR)]
      rw [h1, COMPLEX1.th52 (realC one_isReal)]; exact COMPLEX1.th43 one_isReal zero_lt_one.1

private theorem cabs_nat_sub_eq_zero_iff {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    COMPLEX1.cabs (a -ᶜ b) = (∅ : TarskiSet.{u}) ↔ a = b := by
  have haR := nat_isReal ha
  have hbR := nat_isReal hb
  rw [← ABSVALUE.th2 (XREAL_0.sub_isReal haR hbR)]
  exact ⟨fun h => XCMPLX_1.th15 (realC haR) (realC hbR) h,
    fun h => by subst h; exact XCMPLX_1.th14 (realC haR)⟩

private theorem cabs_nat_sub_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (COMPLEX1.cabs (a -ᶜ b)) := by
  have haR := nat_isReal ha
  have hbR := nat_isReal hb
  rcases XXREAL_0.le_connected (realE haR) (realE hbR) with hle | hle
  · obtain ⟨k, hk, hka⟩ := NAT_1.th10 ha hb hle
    have h1 : a -ᶜ b = -ᶜ k := by
      subst hka
      rw [← XCMPLX_1.th142 (realC (nat_isReal (NAT_1.add_isNatural ha hk))) (realC haR),
          XCMPLX_0.add_comm (realC haR) (realC (nat_isReal hk)),
          ← XCMPLX_1.th26 (realC (nat_isReal hk)) (realC haR)]
    rw [h1, COMPLEX1.th52 (realC (nat_isReal hk)), COMPLEX1.th43 (nat_isReal hk) (NAT_1.th2 hk)]
    exact hk
  · obtain ⟨k, hk, hkb⟩ := NAT_1.th10 hb ha hle
    have h1 : a -ᶜ b = k := by
      subst hkb
      rw [XCMPLX_0.add_comm (realC hbR) (realC (nat_isReal hk)),
          ← XCMPLX_1.th26 (realC (nat_isReal hk)) (realC hbR)]
    rw [h1, COMPLEX1.th43 (nat_isReal hk) (NAT_1.th2 hk)]
    exact hk

private theorem nat_add_eq_one_iff {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a +ᶜ b = FUNCT_3.one ↔ (a = (∅ : TarskiSet.{u}) ∧ b = FUNCT_3.one) ∨ (a = FUNCT_3.one ∧ b = (∅ : TarskiSet.{u})) := by
  classical
  constructor
  · intro h
    by_cases ha0 : a = (∅ : TarskiSet.{u})
    · left; refine ⟨ha0, ?_⟩; rw [ha0, zero_add_c (nat_isReal hb)] at h; exact h
    · right
      have h1a : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ a := nat_one_le_of_pos ha (nat_pos_of_ne_zero ha ha0)
      have h1b : b = (∅ : TarskiSet.{u}) := Classical.byContradiction fun hb0 => by
        have h1b' : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ b := nat_one_le_of_pos hb (nat_pos_of_ne_zero hb hb0)
        have h2 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ a +ᶜ b :=
          XREAL_1.th7 one_isReal (nat_isReal ha) one_isReal (nat_isReal hb) h1a h1b'
        rw [h] at h2
        have hlt : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one :=
          XREAL_1.th29 one_isReal one_isReal zero_lt_one
        exact hlt.2 (XXREAL_0.th1 (realE one_isReal) (realE (XREAL_0.add_isReal one_isReal one_isReal)) hlt.1 h2)
      refine ⟨?_, h1b⟩
      rw [h1b, add_zero_c (nat_isReal ha)] at h; exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact zero_add_c one_isReal
    · exact add_zero_c one_isReal

private theorem cabs_add_eq_one_cases {m k i j : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h : COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one) :
    (m = i ∧ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one) ∨
    (COMPLEX1.cabs (m -ᶜ i) = FUNCT_3.one ∧ k = j) := by
  rcases (nat_add_eq_one_iff (cabs_nat_sub_isNatural hm hi) (cabs_nat_sub_isNatural hk hj)).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨(cabs_nat_sub_eq_zero_iff hm hi).mp h1, h2⟩
  · right; exact ⟨h1, (cabs_nat_sub_eq_zero_iff hk hj).mp h2⟩

private theorem cabs_sub_comm {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    COMPLEX1.cabs (a -ᶜ b) = COMPLEX1.cabs (b -ᶜ a) := by
  rw [← XCMPLX_1.th142 (realC hb) (realC ha), COMPLEX1.th52 (XCMPLX_0.sub_isComplex (realC hb) (realC ha))]

/-- `GOBOARD1:def 9` (`Def9`): `f is_sequence_on M`. -/
def isSequenceOn (f M : TarskiSet.{u}) : Prop :=
  (∀ n, n ∈ RELAT_1.dom f → ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices M ∧
    PARTFUN1.apply_at f n = MATRIX_1.entry M i j) ∧
  (∀ n, n ∈ RELAT_1.dom f → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f →
    ∀ m k i j, TARSKI.pair m k ∈ MATRIX_1.Indices M → TARSKI.pair i j ∈ MATRIX_1.Indices M →
      PARTFUN1.apply_at f n = MATRIX_1.entry M m k →
      PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) = MATRIX_1.entry M i j →
      COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one)

/-- `GOBOARD1:Lm2`: `<*>D is_sequence_on M`. -/
theorem lm2 (M : TarskiSet.{u}) : isSequenceOn (∅ : TarskiSet.{u}) M := by
  have hdom : RELAT_1.dom (∅ : TarskiSet.{u}) = ∅ := RELAT_1.th38.1
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hdom] at hn; exact absurd hn (not_mem_empty n)
  · rw [hdom] at hn; exact absurd hn (not_mem_empty n)

/-- `GOBOARD1:22` (`Th22`): prefix restriction preserves `1 ≤ len(f|m)` and `is_sequence_on M`. -/
theorem th22 {f M m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hm : ORDINAL1.isNatural m) :
    (m ∈ RELAT_1.dom f → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f m)) ∧
    (isSequenceOn f M → isSequenceOn (FINSEQ_1.cut f m) M) := by
  constructor
  · intro hmf
    rw [← FINSEQ_1.def3 hf] at hmf
    have ⟨h1m, hmlen⟩ := (FINSEQ_1.th1 hm).mp hmf
    rw [FINSEQ_1.th59 hf hm hmlen]; exact h1m
  · intro hseq
    have hdom_sub : RELAT_1.dom (FINSEQ_1.cut f m) ⊆ RELAT_1.dom f := by
      unfold FINSEQ_1.cut; rw [RELAT_1.th61]; exact fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).1
    have happ : ∀ n, n ∈ RELAT_1.dom (FINSEQ_1.cut f m) →
        PARTFUN1.apply_at (FINSEQ_1.cut f m) n = PARTFUN1.apply_at f n := by
      intro n hn
      change FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg m)) n = FUNCT_1.apply f n
      have hnm : n ∈ FINSEQ_1.Seg m := by
        unfold FINSEQ_1.cut at hn; rw [RELAT_1.th61] at hn; exact ((XBOOLE_0.def4 _ _ _).mp hn).2
      exact FUNCT_1.th49 hf.1.2 hnm
    refine ⟨fun n hn => ?_, fun n hn hn1 k1 k2 i j hmk hij heq1 heq2 => ?_⟩
    · rw [happ n hn]; exact hseq.1 n (hdom_sub n hn)
    · rw [happ n hn] at heq1; rw [happ (n +ᶜ FUNCT_3.one) hn1] at heq2
      exact hseq.2 n (hdom_sub n hn) (hdom_sub _ hn1) k1 k2 i j hmk hij heq1 heq2

/-- `GOBOARD1:23` (`Th23`): concatenation preserves entrywise membership in `M`. -/
theorem th23 {f1 f2 M : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (h1 : ∀ n, n ∈ RELAT_1.dom f1 → ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices M ∧
      PARTFUN1.apply_at f1 n = MATRIX_1.entry M i j)
    (h2 : ∀ n, n ∈ RELAT_1.dom f2 → ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices M ∧
      PARTFUN1.apply_at f2 n = MATRIX_1.entry M i j) :
    ∀ n, n ∈ RELAT_1.dom (f1 ^ᶠ f2) → ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices M ∧
      PARTFUN1.apply_at (f1 ^ᶠ f2) n = MATRIX_1.entry M i j := by
  classical
  intro n hn
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  rw [← FINSEQ_1.def3 hcat, FINSEQ_1.th22 hf1 hf2] at hn
  have hnNat := mem_Seg_isNat hn
  have ⟨h1n, hn_le⟩ := (FINSEQ_1.th1 hnNat).mp hn
  have hl1Nat := FINSEQ_1.len_isNatural hf1
  have hl2Nat := FINSEQ_1.len_isNatural hf2
  rcases XXREAL_0.le_connected (realE (nat_isReal hnNat)) (realE (nat_isReal hl1Nat)) with hle | hge
  · have hnf1 : n ∈ RELAT_1.dom f1 := by rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hnNat).mpr ⟨h1n, hle⟩
    have happ : PARTFUN1.apply_at (f1 ^ᶠ f2) n = PARTFUN1.apply_at f1 n :=
      FINSEQ_1.th64 hf1 hf2 hnNat h1n hle
    rw [happ]; exact h1 n hnf1
  · by_cases heq : n = FINSEQ_1.len f1
    · subst heq
      have hnf1 : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
        rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hl1Nat).mpr ⟨h1n, XXREAL_0.le_refl (realE (nat_isReal hl1Nat))⟩
      have happ : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1) = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) :=
        FINSEQ_1.th64 hf1 hf2 hl1Nat h1n (XXREAL_0.le_refl (realE (nat_isReal hl1Nat)))
      rw [happ]; exact h1 _ hnf1
    · obtain ⟨k, hkNat, hnk⟩ := NAT_1.th10 hl1Nat hnNat hge
      have hk0 : k ≠ (∅ : TarskiSet.{u}) := by
        intro hk0; rw [hk0, add_zero_c (nat_isReal hl1Nat)] at hnk; exact heq hnk
      have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := nat_one_le_of_pos hkNat (nat_pos_of_ne_zero hkNat hk0)
      have hk_le : k ≤ᵉ FINSEQ_1.len f2 := by
        rw [hnk] at hn_le
        exact le_of_add_le_add_left (nat_isReal hkNat) (nat_isReal hl2Nat) (nat_isReal hl1Nat) hn_le
      have hkf2 : k ∈ RELAT_1.dom f2 := by rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 hkNat).mpr ⟨h1k, hk_le⟩
      have happ : PARTFUN1.apply_at (f1 ^ᶠ f2) n = PARTFUN1.apply_at f2 k := by
        rw [hnk]; exact FINSEQ_1.th65 hf1 hf2 hkNat h1k hk_le
      rw [happ]; exact h2 k hkf2

/-- `GOBOARD1:24` (`Th24`): concatenation preserves adjacency condition. -/
theorem th24 {f1 f2 M : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (h1 : ∀ n, n ∈ RELAT_1.dom f1 → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f1 →
      ∀ m k i j, TARSKI.pair m k ∈ MATRIX_1.Indices M → TARSKI.pair i j ∈ MATRIX_1.Indices M →
        PARTFUN1.apply_at f1 n = MATRIX_1.entry M m k →
        PARTFUN1.apply_at f1 (n +ᶜ FUNCT_3.one) = MATRIX_1.entry M i j →
        COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one)
    (h2 : ∀ n, n ∈ RELAT_1.dom f2 → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f2 →
      ∀ m k i j, TARSKI.pair m k ∈ MATRIX_1.Indices M → TARSKI.pair i j ∈ MATRIX_1.Indices M →
        PARTFUN1.apply_at f2 n = MATRIX_1.entry M m k →
        PARTFUN1.apply_at f2 (n +ᶜ FUNCT_3.one) = MATRIX_1.entry M i j →
        COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one)
    (hbridge : ∀ m k i j, TARSKI.pair m k ∈ MATRIX_1.Indices M → TARSKI.pair i j ∈ MATRIX_1.Indices M →
      PARTFUN1.apply_at f1 (FINSEQ_1.len f1) = MATRIX_1.entry M m k →
      PARTFUN1.apply_at f2 FUNCT_3.one = MATRIX_1.entry M i j →
      FINSEQ_1.len f1 ∈ RELAT_1.dom f1 → FUNCT_3.one ∈ RELAT_1.dom f2 →
      COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one) :
    ∀ n, n ∈ RELAT_1.dom (f1 ^ᶠ f2) → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (f1 ^ᶠ f2) →
      ∀ m k i j, TARSKI.pair m k ∈ MATRIX_1.Indices M → TARSKI.pair i j ∈ MATRIX_1.Indices M →
        PARTFUN1.apply_at (f1 ^ᶠ f2) n = MATRIX_1.entry M m k →
        PARTFUN1.apply_at (f1 ^ᶠ f2) (n +ᶜ FUNCT_3.one) = MATRIX_1.entry M i j →
        COMPLEX1.cabs (m -ᶜ i) +ᶜ COMPLEX1.cabs (k -ᶜ j) = FUNCT_3.one := by
  intro n hn hn1 m k i j hmk hij heq1 heq2
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  rw [← FINSEQ_1.def3 hcat, FINSEQ_1.th22 hf1 hf2] at hn hn1
  have hnNat := mem_Seg_isNat hn
  have hn1Nat := NAT_1.add_isNatural hnNat one_isNat
  have ⟨h1n, _⟩ := (FINSEQ_1.th1 hnNat).mp hn
  have ⟨h1n1, hn1_le⟩ := (FINSEQ_1.th1 hn1Nat).mp hn1
  have hl1Nat := FINSEQ_1.len_isNatural hf1
  have hl2Nat := FINSEQ_1.len_isNatural hf2
  rcases XXREAL_0.le_connected (realE (nat_isReal hn1Nat)) (realE (nat_isReal hl1Nat)) with hle | hge
  · have hn_le : n ≤ᵉ FINSEQ_1.len f1 := XXREAL_0.th2 (realE (nat_isReal hnNat)) (realE (nat_isReal hn1Nat)) (realE (nat_isReal hl1Nat)) (nat_le_succ hnNat) hle
    have hnf1 : n ∈ RELAT_1.dom f1 := by rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hnNat).mpr ⟨h1n, hn_le⟩
    have hn1f1 : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f1 := by rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hn1Nat).mpr ⟨h1n1, hle⟩
    have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) n = PARTFUN1.apply_at f1 n := FINSEQ_1.th64 hf1 hf2 hnNat h1n hn_le
    have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (n +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f1 (n +ᶜ FUNCT_3.one) := FINSEQ_1.th64 hf1 hf2 hn1Nat h1n1 hle
    exact h1 n hnf1 hn1f1 m k i j hmk hij (ha1 ▸ heq1) (ha2 ▸ heq2)
  · rcases XXREAL_0.le_connected (realE (nat_isReal hnNat)) (realE (nat_isReal hl1Nat)) with hle_n | hge_n
    · rcases nat_lt_or_eq_of_le hle_n with hlt_n | heq_n
      · have hle1 := nat_add_one_le_of_lt hnNat hl1Nat hlt_n
        have hnf1 : n ∈ RELAT_1.dom f1 := by rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hnNat).mpr ⟨h1n, hle_n⟩
        have hn1f1 : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f1 := by rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hn1Nat).mpr ⟨h1n1, hle1⟩
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) n = PARTFUN1.apply_at f1 n := FINSEQ_1.th64 hf1 hf2 hnNat h1n hle_n
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (n +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f1 (n +ᶜ FUNCT_3.one) := FINSEQ_1.th64 hf1 hf2 hn1Nat h1n1 hle1
        exact h1 n hnf1 hn1f1 m k i j hmk hij (ha1 ▸ heq1) (ha2 ▸ heq2)
      · subst heq_n
        have hnf1 : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
          rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hl1Nat).mpr ⟨h1n, XXREAL_0.le_refl (realE (nat_isReal hl1Nat))⟩
        have h1_le_l2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f2 :=
          le_of_add_le_add_left one_isReal (nat_isReal hl2Nat) (nat_isReal hl1Nat) hn1_le
        have h1f2 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f2 := by
          rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1_le_l2⟩
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1) = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) :=
          FINSEQ_1.th64 hf1 hf2 hl1Nat h1n (XXREAL_0.le_refl (realE (nat_isReal hl1Nat)))
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 FUNCT_3.one :=
          FINSEQ_1.th65 hf1 hf2 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1_le_l2
        exact hbridge m k i j hmk hij (ha1 ▸ heq1) (ha2 ▸ heq2) hnf1 h1f2
    · rcases nat_lt_or_eq_of_le hge_n with hlt | heq_n
      · obtain ⟨t, htNat, hnt⟩ := NAT_1.th10 hl1Nat hnNat hge_n
        have ht0 : t ≠ (∅ : TarskiSet.{u}) := by
          intro ht0; rw [ht0, add_zero_c (nat_isReal hl1Nat)] at hnt; exact hlt.2 hnt.symm
        have h1t : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ t := nat_one_le_of_pos htNat (nat_pos_of_ne_zero htNat ht0)
        have ht1Nat := NAT_1.add_isNatural htNat one_isNat
        have h1t1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ t +ᶜ FUNCT_3.one :=
          XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal htNat)) (realE (nat_isReal ht1Nat)) h1t (nat_le_succ htNat)
        have hn1_eq : n +ᶜ FUNCT_3.one = FINSEQ_1.len f1 +ᶜ (t +ᶜ FUNCT_3.one) := by
          rw [hnt, XCMPLX_1.th1 (realC (nat_isReal hl1Nat)) (realC (nat_isReal htNat)) (realC one_isReal)]
        have ht1_le : t +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f2 := by
          rw [hn1_eq] at hn1_le
          exact le_of_add_le_add_left (nat_isReal ht1Nat) (nat_isReal hl2Nat) (nat_isReal hl1Nat) hn1_le
        have ht_le : t ≤ᵉ FINSEQ_1.len f2 :=
          XXREAL_0.th2 (realE (nat_isReal htNat)) (realE (nat_isReal ht1Nat)) (realE (nat_isReal hl2Nat)) (nat_le_succ htNat) ht1_le
        have htf2 : t ∈ RELAT_1.dom f2 := by rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 htNat).mpr ⟨h1t, ht_le⟩
        have ht1f2 : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f2 := by rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 ht1Nat).mpr ⟨h1t1, ht1_le⟩
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) n = PARTFUN1.apply_at f2 t := by rw [hnt]; exact FINSEQ_1.th65 hf1 hf2 htNat h1t ht_le
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (n +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 (t +ᶜ FUNCT_3.one) := by rw [hn1_eq]; exact FINSEQ_1.th65 hf1 hf2 ht1Nat h1t1 ht1_le
        exact h2 t htf2 ht1f2 m k i j hmk hij (ha1 ▸ heq1) (ha2 ▸ heq2)
      · subst heq_n
        have hnf1 : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
          rw [← FINSEQ_1.def3 hf1]; exact (FINSEQ_1.th1 hl1Nat).mpr ⟨h1n, XXREAL_0.le_refl (realE (nat_isReal hl1Nat))⟩
        have h1_le_l2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f2 :=
          le_of_add_le_add_left one_isReal (nat_isReal hl2Nat) (nat_isReal hl1Nat) hn1_le
        have h1f2 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f2 := by
          rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1_le_l2⟩
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1) = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) :=
          FINSEQ_1.th64 hf1 hf2 hl1Nat h1n (XXREAL_0.le_refl (realE (nat_isReal hl1Nat)))
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 FUNCT_3.one :=
          FINSEQ_1.th65 hf1 hf2 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1_le_l2
        exact hbridge m k i j hmk hij (ha1 ▸ heq1) (ha2 ▸ heq2) hnf1 h1f2

private theorem mem_rng_Line_iff {G n p : TarskiSet.{u}}
    (hG : isGoBoard G) (hn : n ∈ RELAT_1.dom G) :
    p ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n) ↔
      ∃ j, j ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧ p = MATRIX_1.entry G n j := by
  have hL := MATRIX_1.Line_spec hG.1 hn
  have hdom : RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n) = FINSEQ_1.Seg (MATRIX_1.width G) := by
    rw [← FINSEQ_1.def3 hL.1.1, hL.2.1]
  constructor
  · intro hp
    obtain ⟨j, hj, hjp⟩ := (FUNCT_1.def3 hL.1.1.1.2).mp hp
    rw [hdom] at hj
    exact ⟨j, hj, hjp.trans (hL.2.2.1 j hj)⟩
  · rintro ⟨j, hj, rfl⟩
    exact (FUNCT_1.def3 hL.1.1.1.2).mpr ⟨j, hdom ▸ hj, (hL.2.2.1 j hj).symm⟩

private theorem mem_rng_Col_iff {G j p : TarskiSet.{u}}
    (hG : isGoBoard G) (hj : j ∈ FINSEQ_1.Seg (MATRIX_1.width G)) :
    p ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) ↔
      ∃ n, n ∈ RELAT_1.dom G ∧ p = MATRIX_1.entry G n j := by
  have hC := MATRIX_1.Col_spec hG.1 hj
  have hdom : RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) = RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hC.1.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]
  constructor
  · intro hp
    obtain ⟨n, hn, hnp⟩ := (FUNCT_1.def3 hC.1.1.1.2).mp hp
    rw [hdom] at hn
    exact ⟨n, hn, hnp.trans (hC.2.2.1 n hn)⟩
  · rintro ⟨n, hn, rfl⟩
    exact (FUNCT_1.def3 hC.1.1.1.2).mpr ⟨n, hdom ▸ hn, (hC.2.2.1 n hn).symm⟩

private theorem goBoard_entry_inj {G m k i j : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hmk : TARSKI.pair m k ∈ MATRIX_1.Indices G) (hij : TARSKI.pair i j ∈ MATRIX_1.Indices G)
    (heq : MATRIX_1.entry G m k = MATRIX_1.entry G i j) : m = i ∧ k = j := by
  obtain ⟨hm_dom, hk_seg⟩ := ZFMISC_1.th87.mp hmk
  obtain ⟨hi_dom, hj_seg⟩ := ZFMISC_1.th87.mp hij
  have hLm : MATRIX_1.entry G m k ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G m) :=
    (mem_rng_Line_iff hG hm_dom).mpr ⟨k, hk_seg, rfl⟩
  have hLi : MATRIX_1.entry G m k ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) :=
    (mem_rng_Line_iff hG hi_dom).mpr ⟨j, hj_seg, heq⟩
  have hCk : MATRIX_1.entry G m k ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) :=
    (mem_rng_Col_iff hG hk_seg).mpr ⟨m, hm_dom, rfl⟩
  have hCj : MATRIX_1.entry G m k ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) :=
    (mem_rng_Col_iff hG hj_seg).mpr ⟨i, hi_dom, heq⟩
  exact ⟨th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hLm hLi hm_dom hi_dom,
         th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hCk hCj hk_seg hj_seg⟩
private theorem DelCol_entry_lt {G i r k : TarskiSet.{u}}
    (hG : isGoBoard G) (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (hr : r ∈ RELAT_1.dom G) (hk : k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)))
    (hk_lt : k <ᵉ i) :
    MATRIX_1.entry (DelCol G i) r k = MATRIX_1.entry G r k := by
  have hL := MATRIX_1.Line_spec hG.1 hr
  have hkNat := mem_Seg_isNat hk
  have hiNat := mem_Seg_isNat hi
  have ⟨h1k, hkwD⟩ := (FINSEQ_1.th1 hkNat).mp hk
  have hw_eq := th11 hG hi hw
  have hkG : k ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
    refine (FINSEQ_1.th1 hkNat).mpr ⟨h1k, ?_⟩
    have h := nat_le_succ (MATRIX_1.width_isNatural (DelCol G i))
    rw [← hw_eq] at h
    exact XXREAL_0.th2 (realE (nat_isReal hkNat)) (realE (nat_isReal (MATRIX_1.width_isNatural (DelCol G i)))) (realE (nat_isReal (MATRIX_1.width_isNatural G))) hkwD h
  rw [th12 hG hi hw hr hk, FINSEQ_3.th110 hL.1.1 hkNat hiNat hk_lt, hL.2.2.1 k hkG]

private theorem DelCol_entry_ge {G i r k : TarskiSet.{u}}
    (hG : isGoBoard G) (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (hr : r ∈ RELAT_1.dom G) (hk : k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)))
    (hk_ge : i ≤ᵉ k) :
    MATRIX_1.entry (DelCol G i) r k = MATRIX_1.entry G r (k +ᶜ FUNCT_3.one) := by
  have hL := MATRIX_1.Line_spec hG.1 hr
  have hkNat := mem_Seg_isNat hk
  have hiNat := mem_Seg_isNat hi
  have hk1Nat := NAT_1.add_isNatural hkNat one_isNat
  have ⟨h1k, hkwD⟩ := (FINSEQ_1.th1 hkNat).mp hk
  have hw_eq := th11 hG hi hw
  have hk1_le : k +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G := by
    rw [hw_eq]
    exact XREAL_1.th7 (nat_isReal hkNat) (nat_isReal (MATRIX_1.width_isNatural (DelCol G i))) one_isReal one_isReal hkwD (XXREAL_0.le_refl (realE one_isReal))
  have hk1G : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 hk1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hkNat)) (realE (nat_isReal hk1Nat)) h1k (nat_le_succ hkNat), hk1_le⟩
  have hi_dom : i ∈ RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G r) := by
    rw [← FINSEQ_1.def3 hL.1.1, hL.2.1]; exact hi
  rw [th12 hG hi hw hr hk, FINSEQ_3.th111 hL.1.1 hkNat (MATRIX_1.width_isNatural (DelCol G i)) hiNat (hL.2.1.trans hw_eq) hi_dom hk_ge hkwD, hL.2.2.1 (k +ᶜ FUNCT_3.one) hk1G]

/-- `GOBOARD1:25` (`Th25`): if `f is_sequence_on G` misses `rng Col(G, i)`, then `f is_sequence_on DelCol(G, i)`. -/
theorem th25 {f G i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hmiss : XBOOLE_0.misses (RELAT_1.rng f) (RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i)))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    isSequenceOn f (DelCol G i) := by
  have hD := DelCol_isGoBoard hG hi hw
  have hlen_eq : FINSEQ_1.len (DelCol G i) = FINSEQ_1.len G := (MATRIX_2.DelCol_spec (i := i) hG.1).2.1
  have hw_eq : MATRIX_1.width G = MATRIX_1.width (DelCol G i) +ᶜ FUNCT_3.one := th11 hG hi hw
  have hdom_eq : RELAT_1.dom (DelCol G i) = RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hD.1.1.1, hlen_eq, FINSEQ_1.def3 hG.1.1.1]
  have hiNat := mem_Seg_isNat hi
  have hwDNat := MATRIX_1.width_isNatural (DelCol G i)
  have hwGNat := MATRIX_1.width_isNatural G
  have hmap : ∀ r k, TARSKI.pair r k ∈ MATRIX_1.Indices G → k ≠ i →
      ∃ k', TARSKI.pair r k' ∈ MATRIX_1.Indices (DelCol G i) ∧
        MATRIX_1.entry (DelCol G i) r k' = MATRIX_1.entry G r k := by
    intro r k hrk hki
    obtain ⟨hr, hk⟩ := ZFMISC_1.th87.mp hrk
    have hkNat := mem_Seg_isNat hk
    have ⟨h1k, hkwG⟩ := (FINSEQ_1.th1 hkNat).mp hk
    rcases XXREAL_0.le_connected (realE (nat_isReal hkNat)) (realE (nat_isReal hiNat)) with hle | hge
    · have hlt : k <ᵉ i := ⟨hle, hki⟩
      have hkwD : k ≤ᵉ MATRIX_1.width (DelCol G i) := by
        have hi_le : i ≤ᵉ MATRIX_1.width G := ((FINSEQ_1.th1 hiNat).mp hi).2
        have hk1_le : k +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G :=
          XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hkNat one_isNat))) (realE (nat_isReal hiNat)) (realE (nat_isReal hwGNat)) (nat_add_one_le_of_lt hkNat hiNat hlt) hi_le
        rw [hw_eq] at hk1_le
        exact le_of_add_le_add_right (nat_isReal hkNat) (nat_isReal hwDNat) one_isReal hk1_le
      have hkD : k ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := (FINSEQ_1.th1 hkNat).mpr ⟨h1k, hkwD⟩
      exact ⟨k, ZFMISC_1.th87.mpr ⟨hdom_eq.symm ▸ hr, hkD⟩, DelCol_entry_lt hG hi hw hr hkD hlt⟩
    · have hlt : i <ᵉ k := ⟨hge, fun h => hki h.symm⟩
      have h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := ((FINSEQ_1.th1 hiNat).mp hi).1
      have h1_lt_k : (FUNCT_3.one : TarskiSet.{u}) <ᵉ k :=
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hkNat)) h1i hge, fun h => hlt.2 ((XXREAL_0.th1 (realE one_isReal) (realE (nat_isReal hiNat)) h1i (h ▸ hge)).symm.trans h)⟩
      obtain ⟨k', hk'Nat, hk'eq⟩ := NAT_1.th10 one_isNat hkNat h1_lt_k.1
      have hk'eq' : k = k' +ᶜ FUNCT_3.one := by rw [hk'eq, XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hk'Nat))]
      have hk'0 : k' ≠ (∅ : TarskiSet.{u}) := by
        intro hk'0; rw [hk'0, add_zero_c one_isReal] at hk'eq; exact h1_lt_k.2 hk'eq.symm
      have h1k' : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k' := nat_one_le_of_pos hk'Nat (nat_pos_of_ne_zero hk'Nat hk'0)
      have hk'wD : k' ≤ᵉ MATRIX_1.width (DelCol G i) := by
        rw [hk'eq', hw_eq] at hkwG
        exact le_of_add_le_add_right (nat_isReal hk'Nat) (nat_isReal hwDNat) one_isReal hkwG
      have hk'D : k' ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) := (FINSEQ_1.th1 hk'Nat).mpr ⟨h1k', hk'wD⟩
      have hi_le_k' : i ≤ᵉ k' := by
        have h := nat_add_one_le_of_lt hiNat hkNat hlt
        rw [hk'eq'] at h
        exact le_of_add_le_add_right (nat_isReal hiNat) (nat_isReal hk'Nat) one_isReal h
      refine ⟨k', ZFMISC_1.th87.mpr ⟨hdom_eq.symm ▸ hr, hk'D⟩, ?_⟩
      rw [DelCol_entry_ge hG hi hw hr hk'D hi_le_k', ← hk'eq']
  constructor
  · intro n hn
    obtain ⟨r, k, hrk, hfn⟩ := hseq.1 n hn
    have hki : k ≠ i := by
      intro hki; subst hki
      have hmem_rng : PARTFUN1.apply_at f n ∈ RELAT_1.rng f :=
        (FUNCT_1.def3 hf.1.2).mpr ⟨n, hn, rfl⟩
      have hmem_col : PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) :=
        (mem_rng_Col_iff hG hi).mpr ⟨r, (ZFMISC_1.th87.mp hrk).1, hfn⟩
      have hmem_int : PARTFUN1.apply_at f n ∈ RELAT_1.rng f ∩ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hmem_rng, hmem_col⟩
      rw [hmiss] at hmem_int; exact not_mem_empty _ hmem_int
    obtain ⟨k', hrk', hentry⟩ := hmap r k hrk hki
    exact ⟨r, k', hrk', hfn.trans hentry.symm⟩
  · intro n hn hn1 m k r j hmk hrj heq1 heq2
    obtain ⟨hmD, hkD⟩ := ZFMISC_1.th87.mp hmk
    obtain ⟨hrD, hjD⟩ := ZFMISC_1.th87.mp hrj
    have hmG : m ∈ RELAT_1.dom G := hdom_eq ▸ hmD
    have hrG : r ∈ RELAT_1.dom G := hdom_eq ▸ hrD
    have hmNat := mem_dom_isNat hG.1.1.1 hmG
    have hrNat := mem_dom_isNat hG.1.1.1 hrG
    have hkNat := mem_Seg_isNat hkD
    have hjNat := mem_Seg_isNat hjD
    have hlift : ∀ x, x ∈ FINSEQ_1.Seg (MATRIX_1.width (DelCol G i)) →
        ∃ xG, xG ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧
          ((x <ᵉ i ∧ xG = x) ∨ (i ≤ᵉ x ∧ xG = x +ᶜ FUNCT_3.one)) ∧
          ∀ a, a ∈ RELAT_1.dom G → MATRIX_1.entry (DelCol G i) a x = MATRIX_1.entry G a xG := by
      intro x hx
      have hxNat := mem_Seg_isNat hx
      have ⟨h1x, hxw⟩ := (FINSEQ_1.th1 hxNat).mp hx
      rcases XXREAL_0.le_connected (realE (nat_isReal hxNat)) (realE (nat_isReal hiNat)) with hle | hge
      · rcases nat_lt_or_eq_of_le hle with hlt | hxi
        · have hxwG : x ≤ᵉ MATRIX_1.width G := by
            have h := nat_le_succ hwDNat
            rw [← hw_eq] at h
            exact XXREAL_0.th2 (realE (nat_isReal hxNat)) (realE (nat_isReal hwDNat)) (realE (nat_isReal hwGNat)) hxw h
          exact ⟨x, (FINSEQ_1.th1 hxNat).mpr ⟨h1x, hxwG⟩, Or.inl ⟨hlt, rfl⟩, fun a ha => DelCol_entry_lt hG hi hw ha hx hlt⟩
        · subst hxi
          have hx1Nat := NAT_1.add_isNatural hxNat one_isNat
          have hx1_le : x +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G := by
            rw [hw_eq]; exact XREAL_1.th7 (nat_isReal hxNat) (nat_isReal hwDNat) one_isReal one_isReal hxw (XXREAL_0.le_refl (realE one_isReal))
          have hx1G : x +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
            (FINSEQ_1.th1 hx1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hxNat)) (realE (nat_isReal hx1Nat)) h1x (nat_le_succ hxNat), hx1_le⟩
          exact ⟨x +ᶜ FUNCT_3.one, hx1G, Or.inr ⟨XXREAL_0.le_refl (realE (nat_isReal hxNat)), rfl⟩, fun a ha => DelCol_entry_ge hG hi hw ha hx (XXREAL_0.le_refl (realE (nat_isReal hxNat)))⟩
      · have hx1Nat := NAT_1.add_isNatural hxNat one_isNat
        have hx1_le : x +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G := by
          rw [hw_eq]; exact XREAL_1.th7 (nat_isReal hxNat) (nat_isReal hwDNat) one_isReal one_isReal hxw (XXREAL_0.le_refl (realE one_isReal))
        have hx1G : x +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
          (FINSEQ_1.th1 hx1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hxNat)) (realE (nat_isReal hx1Nat)) h1x (nat_le_succ hxNat), hx1_le⟩
        exact ⟨x +ᶜ FUNCT_3.one, hx1G, Or.inr ⟨hge, rfl⟩, fun a ha => DelCol_entry_ge hG hi hw ha hx hge⟩
    obtain ⟨kG, hkG, hk_case, hk_ent⟩ := hlift k hkD
    obtain ⟨jG, hjG, hj_case, hj_ent⟩ := hlift j hjD
    have habsG : COMPLEX1.cabs (m -ᶜ r) +ᶜ COMPLEX1.cabs (kG -ᶜ jG) = FUNCT_3.one :=
      hseq.2 n hn hn1 m kG r jG (ZFMISC_1.th87.mpr ⟨hmG, hkG⟩) (ZFMISC_1.th87.mpr ⟨hrG, hjG⟩)
        (heq1.trans (hk_ent m hmG)) (heq2.trans (hj_ent r hrG))
    have hkGNat := mem_Seg_isNat hkG
    have hjGNat := mem_Seg_isNat hjG
    have hdiff_eq : kG -ᶜ jG = k -ᶜ j := by
      rcases hk_case with ⟨hk_lt, hkEq⟩ | ⟨hk_ge, hkEq⟩ <;> rcases hj_case with ⟨hj_lt, hjEq⟩ | ⟨hj_ge, hjEq⟩
      · rw [hkEq, hjEq]
      · exfalso
        have h1 : k +ᶜ FUNCT_3.one ≤ᵉ i := nat_add_one_le_of_lt hkNat hiNat hk_lt
        have h2 : k +ᶜ FUNCT_3.one ≤ᵉ j := XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hkNat one_isNat))) (realE (nat_isReal hiNat)) (realE (nat_isReal hjNat)) h1 hj_ge
        have hlt_kjG : k <ᵉ jG := by
          rw [hjEq]
          exact lt_of_lt_of_le (realE (nat_isReal hkNat)) (realE (nat_isReal hiNat)) (realE (nat_isReal (NAT_1.add_isNatural hjNat one_isNat))) hk_lt
            (XXREAL_0.th2 (realE (nat_isReal hiNat)) (realE (nat_isReal hjNat)) (realE (nat_isReal (NAT_1.add_isNatural hjNat one_isNat))) hj_ge (nat_le_succ hjNat))
        rcases cabs_add_eq_one_cases hmNat hkGNat hrNat hjGNat habsG with ⟨_, hkj1⟩ | ⟨_, hkj0⟩
        · rcases (cabs_nat_sub_eq_one_iff hkGNat hjGNat).mp hkj1 with h | h
          · rw [hkEq] at h
            have hlt2 := lt_of_lt_of_le (realE (nat_isReal hkNat)) (realE (nat_isReal hjGNat)) (realE (nat_isReal (NAT_1.add_isNatural hjGNat one_isNat))) hlt_kjG (nat_le_succ hjGNat)
            exact hlt2.2 h
          · rw [hkEq, hjEq] at h
            have h4 : j <ᵉ j +ᶜ FUNCT_3.one := nat_lt_succ hjNat
            rw [h] at h4
            exact h4.2 (XXREAL_0.th1 (realE (nat_isReal hjNat)) (realE (nat_isReal (NAT_1.add_isNatural hkNat one_isNat))) h4.1 h2)
        · rw [hkEq] at hkj0; exact hlt_kjG.2 hkj0
      · exfalso
        have h1 : j +ᶜ FUNCT_3.one ≤ᵉ i := nat_add_one_le_of_lt hjNat hiNat hj_lt
        have h2 : j +ᶜ FUNCT_3.one ≤ᵉ k := XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hjNat one_isNat))) (realE (nat_isReal hiNat)) (realE (nat_isReal hkNat)) h1 hk_ge
        have hlt_jkG : j <ᵉ kG := by
          rw [hkEq]
          exact lt_of_lt_of_le (realE (nat_isReal hjNat)) (realE (nat_isReal hiNat)) (realE (nat_isReal (NAT_1.add_isNatural hkNat one_isNat))) hj_lt
            (XXREAL_0.th2 (realE (nat_isReal hiNat)) (realE (nat_isReal hkNat)) (realE (nat_isReal (NAT_1.add_isNatural hkNat one_isNat))) hk_ge (nat_le_succ hkNat))
        rcases cabs_add_eq_one_cases hmNat hkGNat hrNat hjGNat habsG with ⟨_, hkj1⟩ | ⟨_, hkj0⟩
        · rcases (cabs_nat_sub_eq_one_iff hkGNat hjGNat).mp hkj1 with h | h
          · rw [hkEq, hjEq] at h
            have h4 : k <ᵉ k +ᶜ FUNCT_3.one := nat_lt_succ hkNat
            rw [h] at h4
            exact h4.2 (XXREAL_0.th1 (realE (nat_isReal hkNat)) (realE (nat_isReal (NAT_1.add_isNatural hjNat one_isNat))) h4.1 h2)
          · rw [hjEq] at h
            have hlt2 := lt_of_lt_of_le (realE (nat_isReal hjNat)) (realE (nat_isReal hkGNat)) (realE (nat_isReal (NAT_1.add_isNatural hkGNat one_isNat))) hlt_jkG (nat_le_succ hkGNat)
            exact hlt2.2 h
        · rw [hjEq] at hkj0; exact hlt_jkG.2 hkj0.symm
      · rw [hkEq, hjEq]
        rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (realC (nat_isReal hkNat)) (realC one_isReal)) (realC (nat_isReal hjNat)) (realC one_isReal),
            XCMPLX_1.th21 (XCMPLX_0.add_isComplex (realC (nat_isReal hkNat)) (realC one_isReal)) (realC (nat_isReal hjNat)) (realC one_isReal),
            ← XCMPLX_1.th26 (realC (nat_isReal hkNat)) (realC one_isReal)]
    rw [← hdiff_eq]; exact habsG


/-! ### `GOBOARD1:26`–`37` (`Th26`–`Th37`) -/

/-- Helper: if `2 ≤ len f` and `k ∈ dom f`, then `f/.k ∈ L~f`. -/
private theorem mem_L_tilde_of_mem_dom {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (h2 : CARD_1.num2 ≤ᵉ FINSEQ_1.len f)
    (hk : k ∈ RELAT_1.dom f) :
    PARTFUN1.apply_at f k ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  have hkNat := mem_dom_isNat hf.1 hk
  have hlenNat := FINSEQ_1.len_isNatural hf.1
  have ⟨h1k, hk_le⟩ := (FINSEQ_1.th1 hkNat).mp (FINSEQ_1.def3 hf.1 ▸ hk)
  rcases nat_lt_or_eq_of_le hk_le with hlt | heq
  · have hk1_le := nat_add_one_le_of_lt hkNat hlenNat hlt
    exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr
      ⟨k, hkNat, h1k, hk1_le, (TOPREAL1.th21 EUCLID.two_isNatural hf hkNat h1k hk1_le).1⟩
  · subst heq
    have h1_lt_len : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len f :=
      lt_of_lt_of_le (realE one_isReal) (realE (nat_isReal EUCLID.two_isNatural)) (realE (nat_isReal hlenNat))
        (by rw [← one_add_one]; exact nat_lt_succ one_isNat) h2
    obtain ⟨m, hmNat, hmeq⟩ := NAT_1.th10 one_isNat hlenNat h1_lt_len.1
    have hm_succ : m +ᶜ FUNCT_3.one = FINSEQ_1.len f := by
      rw [XCMPLX_0.add_comm (realC (nat_isReal hmNat)) (realC one_isReal)]; exact hmeq.symm
    have hm0 : m ≠ (∅ : TarskiSet.{u}) := by
      intro hm0; rw [hm0, add_zero_c one_isReal] at hmeq; exact h1_lt_len.2 hmeq.symm
    have h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := nat_one_le_of_pos hmNat (nat_pos_of_ne_zero hmNat hm0)
    have hm1_le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by rw [hm_succ]; exact XXREAL_0.le_refl (realE (nat_isReal hlenNat))
    have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf hmNat h1m hm1_le).2
    rw [hm_succ] at hmem
    exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨m, hmNat, h1m, hm1_le, hmem⟩

/-- Helper: discrete intermediate value theorem on a sequence of naturals with step ≤ 1. -/
private theorem discrete_ivt {a b x : TarskiSet.{u}} {R : TarskiSet.{u} → TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hx : ORDINAL1.isNatural x)
    (hab : a ≤ᵉ b)
    (hRnat : ∀ t, ORDINAL1.isNatural t → a ≤ᵉ t → t ≤ᵉ b → ORDINAL1.isNatural (R t))
    (hstep : ∀ t, ORDINAL1.isNatural t → a ≤ᵉ t → t +ᶜ FUNCT_3.one ≤ᵉ b →
      R (t +ᶜ FUNCT_3.one) = R t ∨ COMPLEX1.cabs (R t -ᶜ R (t +ᶜ FUNCT_3.one)) = FUNCT_3.one)
    (hRa : R a ≤ᵉ x) (hRb : x ≤ᵉ R b) :
    ∃ t, ORDINAL1.isNatural t ∧ a ≤ᵉ t ∧ t ≤ᵉ b ∧ R t = x := by
  have hex : ∃ t, ORDINAL1.isNatural t ∧ (a ≤ᵉ t ∧ t ≤ᵉ b ∧ x ≤ᵉ R t) :=
    ⟨b, hb, hab, XXREAL_0.le_refl (realE (nat_isReal hb)), hRb⟩
  obtain ⟨t0, ht0Nat, ⟨ha_t0, ht0_b, hx_Rt0⟩, hmin⟩ := NAT_1.sch_Min (fun t => a ≤ᵉ t ∧ t ≤ᵉ b ∧ x ≤ᵉ R t) hex
  rcases nat_lt_or_eq_of_le ha_t0 with hlt | heq
  · obtain ⟨d, hdNat, hdeq⟩ := NAT_1.th10 ha ht0Nat ha_t0
    have hd0 : d ≠ (∅ : TarskiSet.{u}) := by
      intro hd0; rw [hd0, add_zero_c (nat_isReal ha)] at hdeq; exact hlt.2 hdeq.symm
    have h1d : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ d := nat_one_le_of_pos hdNat (nat_pos_of_ne_zero hdNat hd0)
    obtain ⟨d', hd'Nat, hd'eq⟩ := NAT_1.th10 one_isNat hdNat h1d
    let t' := a +ᶜ d'
    have ht'Nat : ORDINAL1.isNatural t' := NAT_1.add_isNatural ha hd'Nat
    have ht'_succ : t' +ᶜ FUNCT_3.one = t0 := by
      change (a +ᶜ d') +ᶜ FUNCT_3.one = t0
      rw [← XCMPLX_1.th1 (realC (nat_isReal ha)) (realC (nat_isReal hd'Nat)) (realC one_isReal),
          XCMPLX_0.add_comm (realC (nat_isReal hd'Nat)) (realC one_isReal), ← hd'eq, ← hdeq]
    have ha_t' : a ≤ᵉ t' := by
      have h := XREAL_1.th7 (nat_isReal ha) (nat_isReal ha) zero_isReal (nat_isReal hd'Nat)
        (XXREAL_0.le_refl (realE (nat_isReal ha))) (NAT_1.th2 hd'Nat)
      rw [add_zero_c (nat_isReal ha)] at h; exact h
    have ht'_lt : t' <ᵉ t0 := ht'_succ ▸ nat_lt_succ ht'Nat
    have ht'_b : t' ≤ᵉ b :=
      XXREAL_0.th2 (realE (nat_isReal ht'Nat)) (realE (nat_isReal ht0Nat)) (realE (nat_isReal hb)) ht'_lt.1 ht0_b
    have hRt'_lt_x : R t' <ᵉ x := by
      rcases XXREAL_0.le_connected (realE (nat_isReal (hRnat t' ht'Nat ha_t' ht'_b))) (realE (nat_isReal hx)) with hle | hge
      · rcases nat_lt_or_eq_of_le hle with hlt' | heq'
        · exact hlt'
        · exfalso
          have hle_t0 := hmin t' ht'Nat ⟨ha_t', ht'_b, by rw [heq']; exact XXREAL_0.le_refl (realE (nat_isReal hx))⟩
          exact ht'_lt.2 (XXREAL_0.th1 (realE (nat_isReal ht'Nat)) (realE (nat_isReal ht0Nat)) ht'_lt.1 hle_t0)
      · exfalso
        have hle_t0 := hmin t' ht'Nat ⟨ha_t', ht'_b, hge⟩
        exact ht'_lt.2 (XXREAL_0.th1 (realE (nat_isReal ht'Nat)) (realE (nat_isReal ht0Nat)) ht'_lt.1 hle_t0)
    have hstep' := hstep t' ht'Nat ha_t' (ht'_succ.symm ▸ ht0_b)
    rw [ht'_succ] at hstep'
    rcases hstep' with heqR | habsR
    · exfalso
      rw [heqR] at hx_Rt0
      exact hRt'_lt_x.2 (XXREAL_0.th1 (realE (nat_isReal (hRnat t' ht'Nat ha_t' ht'_b))) (realE (nat_isReal hx)) hRt'_lt_x.1 hx_Rt0)
    · have hRt'Nat := hRnat t' ht'Nat ha_t' ht'_b
      have hRt0Nat := hRnat t0 ht0Nat ha_t0 ht0_b
      rcases (cabs_nat_sub_eq_one_iff hRt'Nat hRt0Nat).mp habsR with hdec | hinc
      · exfalso
        have hlt_dec : R t0 <ᵉ R t' := hdec ▸ nat_lt_succ hRt0Nat
        have hlt_x : R t0 <ᵉ x := lt_of_lt_of_le (realE (nat_isReal hRt0Nat)) (realE (nat_isReal hRt'Nat)) (realE (nat_isReal hx)) hlt_dec hRt'_lt_x.1
        exact hlt_x.2 (XXREAL_0.th1 (realE (nat_isReal hRt0Nat)) (realE (nat_isReal hx)) hlt_x.1 hx_Rt0)
      · have h1 : R t' +ᶜ FUNCT_3.one ≤ᵉ x := nat_add_one_le_of_lt hRt'Nat hx hRt'_lt_x
        rw [← hinc] at h1
        exact ⟨t0, ht0Nat, ha_t0, ht0_b, XXREAL_0.th1 (realE (nat_isReal hRt0Nat)) (realE (nat_isReal hx)) h1 hx_Rt0⟩
  · subst heq
    exact ⟨a, ha, XXREAL_0.le_refl (realE (nat_isReal ha)), hab, XXREAL_0.th1 (realE (nat_isReal (hRnat a ha (XXREAL_0.le_refl (realE (nat_isReal ha))) hab))) (realE (nat_isReal hx)) hRa hx_Rt0⟩

/-- `GOBOARD1:26` (`Th26`): every point of a sequence on `G` lies in some row `Line(G, n)`. -/
theorem th26 {f G i : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (hi : i ∈ RELAT_1.dom f) :
    ∃ n, n ∈ RELAT_1.dom G ∧ PARTFUN1.apply_at f i ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n) := by
  obtain ⟨n, j, hnj, hfi⟩ := hseq.1 i hi
  obtain ⟨hn, hj⟩ := ZFMISC_1.th87.mp hnj
  exact ⟨n, hn, (mem_rng_Line_iff hG hn).mpr ⟨j, hj, hfi⟩⟩

/-- `GOBOARD1:27` (`Th27`): consecutive points of a sequence on `G` stay in the same row or move by `±1` row. -/
theorem th27 {f G i n : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (hi : i ∈ RELAT_1.dom f) (hi1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f)
    (hn : n ∈ RELAT_1.dom G)
    (hfn : PARTFUN1.apply_at f i ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n)) :
    PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n) ∨
    (∀ k, PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k) →
      k ∈ RELAT_1.dom G → COMPLEX1.cabs (n -ᶜ k) = FUNCT_3.one) := by
  classical
  by_cases hsame : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G n)
  · exact Or.inl hsame
  · right; intro k hfk hk
    obtain ⟨j1, hj1, hfi⟩ := (mem_rng_Line_iff hG hn).mp hfn
    obtain ⟨j2, hj2, hfi1⟩ := (mem_rng_Line_iff hG hk).mp hfk
    have habs := hseq.2 i hi hi1 n j1 k j2 (ZFMISC_1.th87.mpr ⟨hn, hj1⟩) (ZFMISC_1.th87.mpr ⟨hk, hj2⟩) hfi hfi1
    rcases cabs_add_eq_one_cases (mem_dom_isNat hG.1.1.1 hn) (mem_Seg_isNat hj1) (mem_dom_isNat hG.1.1.1 hk) (mem_Seg_isNat hj2) habs with ⟨hneq, _⟩ | ⟨habs1, _⟩
    · subst hneq; exact absurd hfk hsame
    · exact habs1

/-- `GOBOARD1:28` (`Th28`): after the last visit to row `i`, the very next step enters row `i + 1`. -/
theorem th28 {f G i m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hG : isGoBoard G)
    (h1len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f)
    (hend : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (FINSEQ_1.len G)))
    (hseq : isSequenceOn f G)
    (hi : i ∈ RELAT_1.dom G) (hi1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom G)
    (hm : m ∈ RELAT_1.dom f)
    (hfm : PARTFUN1.apply_at f m ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i))
    (hmax : ∀ k, k ∈ RELAT_1.dom f → PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) → k ≤ᵉ m) :
    m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f ∧
    PARTFUN1.apply_at f (m +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (i +ᶜ FUNCT_3.one)) := by
  classical
  have hmNat := mem_dom_isNat hf hm
  have hiNat := mem_dom_isNat hG.1.1.1 hi
  have hlenfNat := FINSEQ_1.len_isNatural hf
  have hlenGNat := FINSEQ_1.len_isNatural hG.1.1.1
  have ⟨h1m, hm_le⟩ := (FINSEQ_1.th1 hmNat).mp (FINSEQ_1.def3 hf ▸ hm)
  have ⟨_, hi1_le⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hiNat one_isNat)).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hi1)
  have hi_lt_lenG : i <ᵉ FINSEQ_1.len G :=
    lt_of_lt_of_le (realE (nat_isReal hiNat)) (realE (nat_isReal (NAT_1.add_isNatural hiNat one_isNat))) (realE (nat_isReal hlenGNat)) (nat_lt_succ hiNat) hi1_le
  have hlenG_dom : FINSEQ_1.len G ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1.1]
    exact (FINSEQ_1.th1 hlenGNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hlenGNat)) ((FINSEQ_1.th1 hiNat).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hi)).1 hi_lt_lenG.1, XXREAL_0.le_refl (realE (nat_isReal hlenGNat))⟩
  have hm_ne_len : m ≠ FINSEQ_1.len f := by
    intro heq; subst heq
    have hi_eq : i = FINSEQ_1.len G := th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hfm hend hi hlenG_dom
    exact hi_lt_lenG.2 hi_eq
  have hm1_le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hmNat hlenfNat ⟨hm_le, hm_ne_len⟩
  have hm1Nat := NAT_1.add_isNatural hmNat one_isNat
  have hm1_dom : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]
    exact (FINSEQ_1.th1 hm1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal hm1Nat)) h1m (nat_le_succ hmNat), hm1_le⟩
  refine ⟨hm1_dom, ?_⟩
  obtain ⟨k, hk_dom, hfk⟩ := th26 hG hseq hm1_dom
  have hkNat := mem_dom_isNat hG.1.1.1 hk_dom
  have hnot_i : ¬ (PARTFUN1.apply_at f (m +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
    intro hmem
    have hle := hmax (m +ᶜ FUNCT_3.one) hm1_dom hmem
    exact (nat_lt_succ hmNat).2 (XXREAL_0.th1 (realE (nat_isReal hmNat)) (realE (nat_isReal hm1Nat)) (nat_le_succ hmNat) hle)
  have habs : COMPLEX1.cabs (i -ᶜ k) = FUNCT_3.one :=
    (th27 hG hseq hm hm1_dom hi hfm).resolve_left hnot_i k hfk hk_dom
  rcases (cabs_nat_sub_eq_one_iff hiNat hkNat).mp habs with hdec | hinc
  · -- k + 1 = i < len G; use discrete_ivt on [m + 1, len f] to find a visit to row i after m!
    exfalso
    let R : TarskiSet.{u} → TarskiSet.{u} := fun t =>
      if h : t ∈ RELAT_1.dom f then Classical.choose (th26 hG hseq h) else (∅ : TarskiSet.{u})
    have hR_spec : ∀ t, (ht : t ∈ RELAT_1.dom f) →
        R t ∈ RELAT_1.dom G ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (R t)) := by
      intro t ht; simp only [R, dite_eq_left ht]; exact Classical.choose_spec (th26 hG hseq ht)
    have hR_eq : ∀ t r, (ht : t ∈ RELAT_1.dom f) → r ∈ RELAT_1.dom G →
        PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G r) → R t = r := by
      intro t r ht hr hfr
      have hs := hR_spec t ht
      exact th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hs.2 hfr hs.1 hr
    have ht_dom : ∀ t, ORDINAL1.isNatural t → m +ᶜ FUNCT_3.one ≤ᵉ t → t ≤ᵉ FINSEQ_1.len f → t ∈ RELAT_1.dom f := by
      intro t ht hmt htl
      rw [← FINSEQ_1.def3 hf]
      exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm1Nat)) (realE (nat_isReal ht)) ((FINSEQ_1.th1 hm1Nat).mp (FINSEQ_1.def3 hf ▸ hm1_dom)).1 hmt, htl⟩
    have hlen_dom : FINSEQ_1.len f ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hlenfNat).mpr ⟨h1len, XXREAL_0.le_refl (realE (nat_isReal hlenfNat))⟩
    have hRa : R (m +ᶜ FUNCT_3.one) ≤ᵉ i := by
      rw [hR_eq (m +ᶜ FUNCT_3.one) k hm1_dom hk_dom hfk, hdec]; exact nat_le_succ hkNat
    have hRb : i ≤ᵉ R (FINSEQ_1.len f) := by
      rw [hR_eq (FINSEQ_1.len f) (FINSEQ_1.len G) hlen_dom hlenG_dom hend]; exact hi_lt_lenG.1
    obtain ⟨t, htNat, hm1_t, ht_len, hRt⟩ := discrete_ivt hm1Nat hlenfNat hiNat hm1_le
      (fun t ht h1 h2 => mem_dom_isNat hG.1.1.1 (hR_spec t (ht_dom t ht h1 h2)).1)
      (fun t ht h1 h2 => by
        have htD := ht_dom t ht h1 (XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2)
        have ht1D := ht_dom (t +ᶜ FUNCT_3.one) (NAT_1.add_isNatural ht one_isNat) (XXREAL_0.th2 (realE (nat_isReal hm1Nat)) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) h1 (nat_le_succ ht)) h2
        have hst := hR_spec t htD; have hst1 := hR_spec (t +ᶜ FUNCT_3.one) ht1D
        rcases th27 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
        · exact Or.inl (th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hst1.2 hsame hst1.1 hst.1)
        · exact Or.inr (hdiff (R (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
      hRa hRb
    have htD := ht_dom t htNat hm1_t ht_len
    have hft : PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) := by
      rw [← hRt]; exact (hR_spec t htD).2
    have htm := hmax t htD hft
    have hlt := lt_of_lt_of_le (realE (nat_isReal hmNat)) (realE (nat_isReal hm1Nat)) (realE (nat_isReal htNat)) (nat_lt_succ hmNat) hm1_t
    exact hlt.2 (XXREAL_0.th1 (realE (nat_isReal hmNat)) (realE (nat_isReal htNat)) hlt.1 htm)
  · rw [← hinc]; exact hfk

/-- `GOBOARD1:29` (`Th29`): crossing all rows from row `1` to row `len G`. -/
theorem th29 {f G : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hG : isGoBoard G)
    (h1len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f)
    (hstart : PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one))
    (hend : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (FINSEQ_1.len G)))
    (hseq : isSequenceOn f G) :
    (∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      ∃ k, k ∈ RELAT_1.dom f ∧ PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) ∧
    (∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      CARD_1.num2 ≤ᵉ FINSEQ_1.len f →
      XBOOLE_0.meets (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f)
        (RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i))) ∧
    (∀ i j k m, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
      (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j → j ≤ᵉ FINSEQ_1.len G →
      k ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f →
      PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) →
      (∀ n, n ∈ RELAT_1.dom f → PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) → n ≤ᵉ k) →
      k <ᵉ m → PARTFUN1.apply_at f m ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G j) →
      i <ᵉ j) := by
  classical
  have hlenfNat := FINSEQ_1.len_isNatural hf.1
  have hlenGNat := FINSEQ_1.len_isNatural hG.1.1.1
  let R : TarskiSet.{u} → TarskiSet.{u} := fun t =>
    if h : t ∈ RELAT_1.dom f then Classical.choose (th26 hG hseq h) else (∅ : TarskiSet.{u})
  have hR_spec : ∀ t, (ht : t ∈ RELAT_1.dom f) →
      R t ∈ RELAT_1.dom G ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (R t)) := by
    intro t ht; simp only [R, dite_eq_left ht]; exact Classical.choose_spec (th26 hG hseq ht)
  have hR_eq : ∀ t r, (ht : t ∈ RELAT_1.dom f) → r ∈ RELAT_1.dom G →
      PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G r) → R t = r := by
    intro t r ht hr hfr
    have hs := hR_spec t ht
    exact th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hs.2 hfr hs.1 hr
  have h1domf : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1len⟩
  have hlendomf : FINSEQ_1.len f ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hlenfNat).mpr ⟨h1len, XXREAL_0.le_refl (realE (nat_isReal hlenfNat))⟩
  have hpart1 : ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      ∃ k, k ∈ RELAT_1.dom f ∧ PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) := by
    intro i hi h1i hiG
    have h1lenG : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len G :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hlenGNat)) h1i hiG
    have h1domG : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1lenG⟩
    have hlendomG : FINSEQ_1.len G ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1]; exact (FINSEQ_1.th1 hlenGNat).mpr ⟨h1lenG, XXREAL_0.le_refl (realE (nat_isReal hlenGNat))⟩
    have hRa : R FUNCT_3.one ≤ᵉ i := by rw [hR_eq FUNCT_3.one FUNCT_3.one h1domf h1domG hstart]; exact h1i
    have hRb : i ≤ᵉ R (FINSEQ_1.len f) := by rw [hR_eq (FINSEQ_1.len f) (FINSEQ_1.len G) hlendomf hlendomG hend]; exact hiG
    obtain ⟨t, htNat, h1t, htl, hRt⟩ := discrete_ivt one_isNat hlenfNat hi h1len
      (fun t ht h1 h2 => mem_dom_isNat hG.1.1.1 (hR_spec t (by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨h1, h2⟩)).1)
      (fun t ht h1 h2 => by
        have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2⟩
        have ht1D : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural ht one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) h1 (nat_le_succ ht), h2⟩
        have hst := hR_spec t htD; have hst1 := hR_spec (t +ᶜ FUNCT_3.one) ht1D
        rcases th27 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
        · exact Or.inl (th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hst1.2 hsame hst1.1 hst.1)
        · exact Or.inr (hdiff (R (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
      hRa hRb
    have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 htNat).mpr ⟨h1t, htl⟩
    exact ⟨t, htD, hRt ▸ (hR_spec t htD).2⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro i hi h1i hiG h2len
    obtain ⟨k, hk, hfk⟩ := hpart1 i hi h1i hiG
    intro hmiss
    have hmem : PARTFUN1.apply_at f k ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∩ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨mem_L_tilde_of_mem_dom hf h2len hk, hfk⟩
    rw [hmiss] at hmem; exact not_mem_empty _ hmem
  · intro i j k m hi hj h1i hiG h1j hjG hk hm hfk hmax hkm hfm
    have hi_dom : i ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hiG⟩
    have hj_dom : j ∈ RELAT_1.dom G := by rw [← FINSEQ_1.def3 hG.1.1.1]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, hjG⟩
    have hlenG_dom : FINSEQ_1.len G ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1]
      exact (FINSEQ_1.th1 hlenGNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hlenGNat)) h1i hiG, XXREAL_0.le_refl (realE (nat_isReal hlenGNat))⟩
    rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE (nat_isReal hj)) with hle | hge
    · rcases nat_lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso; subst heq; exact hkm.2 (XXREAL_0.th1 (realE (nat_isReal (mem_dom_isNat hf.1 hk))) (realE (nat_isReal (mem_dom_isNat hf.1 hm))) hkm.1 (hmax m hm hfm))
    · exfalso
      -- j ≤ i ≤ len G; use discrete_ivt on [m, len f] to find a visit to row i at t ≥ m > k!
      have hmNat := mem_dom_isNat hf.1 hm
      have ⟨h1m, hm_le⟩ := (FINSEQ_1.th1 hmNat).mp (FINSEQ_1.def3 hf.1 ▸ hm)
      have hRa : R m ≤ᵉ i := by rw [hR_eq m j hm hj_dom hfm]; exact hge
      have hRb : i ≤ᵉ R (FINSEQ_1.len f) := by rw [hR_eq (FINSEQ_1.len f) (FINSEQ_1.len G) hlendomf hlenG_dom hend]; exact hiG
      obtain ⟨t, htNat, hm_t, ht_len, hRt⟩ := discrete_ivt hmNat hlenfNat hi hm_le
        (fun t ht h1 h2 => mem_dom_isNat hG.1.1.1 (hR_spec t (by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal ht)) h1m h1, h2⟩)).1)
        (fun t ht h1 h2 => by
          have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal ht)) h1m h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2⟩
          have ht1D : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural ht one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal ht)) h1m h1) (nat_le_succ ht), h2⟩
          have hst := hR_spec t htD; have hst1 := hR_spec (t +ᶜ FUNCT_3.one) ht1D
          rcases th27 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
          · exact Or.inl (th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hst1.2 hsame hst1.1 hst.1)
          · exact Or.inr (hdiff (R (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
        hRa hRb
      have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 htNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal htNat)) h1m hm_t, ht_len⟩
      have htk := hmax t htD (hRt ▸ (hR_spec t htD).2)
      have hkt := lt_of_lt_of_le (realE (nat_isReal (mem_dom_isNat hf.1 hk))) (realE (nat_isReal hmNat)) (realE (nat_isReal htNat)) hkm hm_t
      exact hkt.2 (XXREAL_0.th1 (realE (nat_isReal (mem_dom_isNat hf.1 hk))) (realE (nat_isReal htNat)) hkt.1 htk)

/-- `GOBOARD1:30` (`Th30`): every point of a sequence on `G` lies in some column `Col(G, n)`. -/
theorem th30 {f G i : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (hi : i ∈ RELAT_1.dom f) :
    ∃ n, n ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧ PARTFUN1.apply_at f i ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G n) := by
  obtain ⟨r, n, hrn, hfi⟩ := hseq.1 i hi
  obtain ⟨hr, hn⟩ := ZFMISC_1.th87.mp hrn
  exact ⟨n, hn, (mem_rng_Col_iff hG hn).mpr ⟨r, hr, hfi⟩⟩

/-- `GOBOARD1:31` (`Th31`): consecutive points of a sequence on `G` stay in the same column or move by `±1` column. -/
theorem th31 {f G i n : TarskiSet.{u}}
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (hi : i ∈ RELAT_1.dom f) (hi1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f)
    (hn : n ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hfn : PARTFUN1.apply_at f i ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G n)) :
    PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G n) ∨
    (∀ k, PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) →
      k ∈ FINSEQ_1.Seg (MATRIX_1.width G) → COMPLEX1.cabs (n -ᶜ k) = FUNCT_3.one) := by
  classical
  by_cases hsame : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G n)
  · exact Or.inl hsame
  · right; intro k hfk hk
    obtain ⟨r1, hr1, hfi⟩ := (mem_rng_Col_iff hG hn).mp hfn
    obtain ⟨r2, hr2, hfi1⟩ := (mem_rng_Col_iff hG hk).mp hfk
    have habs := hseq.2 i hi hi1 r1 n r2 k (ZFMISC_1.th87.mpr ⟨hr1, hn⟩) (ZFMISC_1.th87.mpr ⟨hr2, hk⟩) hfi hfi1
    rcases cabs_add_eq_one_cases (mem_dom_isNat hG.1.1.1 hr1) (mem_Seg_isNat hn) (mem_dom_isNat hG.1.1.1 hr2) (mem_Seg_isNat hk) habs with ⟨_, habs1⟩ | ⟨_, hneq⟩
    · exact habs1
    · subst hneq; exact absurd hfk hsame

/-- `GOBOARD1:32` (`Th32`): after the last visit to column `i`, the very next step enters column `i + 1`. -/
theorem th32 {f G i m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hG : isGoBoard G)
    (h1len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f)
    (hend : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)))
    (hseq : isSequenceOn f G)
    (hi : i ∈ FINSEQ_1.Seg (MATRIX_1.width G)) (hi1 : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hm : m ∈ RELAT_1.dom f)
    (hfm : PARTFUN1.apply_at f m ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i))
    (hmax : ∀ k, k ∈ RELAT_1.dom f → PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i) → k ≤ᵉ m) :
    m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f ∧
    PARTFUN1.apply_at f (m +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (i +ᶜ FUNCT_3.one)) := by
  classical
  have hmNat := mem_dom_isNat hf hm
  have hiNat := mem_Seg_isNat hi
  have hlenfNat := FINSEQ_1.len_isNatural hf
  have hwGNat := MATRIX_1.width_isNatural G
  have ⟨h1m, hm_le⟩ := (FINSEQ_1.th1 hmNat).mp (FINSEQ_1.def3 hf ▸ hm)
  have ⟨_, hi1_le⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hiNat one_isNat)).mp hi1
  have hi_lt_wG : i <ᵉ MATRIX_1.width G :=
    lt_of_lt_of_le (realE (nat_isReal hiNat)) (realE (nat_isReal (NAT_1.add_isNatural hiNat one_isNat))) (realE (nat_isReal hwGNat)) (nat_lt_succ hiNat) hi1_le
  have hwG_seg : MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 hwGNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hwGNat)) ((FINSEQ_1.th1 hiNat).mp hi).1 hi_lt_wG.1, XXREAL_0.le_refl (realE (nat_isReal hwGNat))⟩
  have hm_ne_len : m ≠ FINSEQ_1.len f := by
    intro heq; subst heq
    exact hi_lt_wG.2 (th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hfm hend hi hwG_seg)
  have hm1_le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hmNat hlenfNat ⟨hm_le, hm_ne_len⟩
  have hm1Nat := NAT_1.add_isNatural hmNat one_isNat
  have hm1_dom : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]
    exact (FINSEQ_1.th1 hm1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal hm1Nat)) h1m (nat_le_succ hmNat), hm1_le⟩
  refine ⟨hm1_dom, ?_⟩
  obtain ⟨k, hk_seg, hfk⟩ := th30 hG hseq hm1_dom
  have hkNat := mem_Seg_isNat hk_seg
  have hnot_i : ¬ (PARTFUN1.apply_at f (m +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
    intro hmem
    exact (nat_lt_succ hmNat).2 (XXREAL_0.th1 (realE (nat_isReal hmNat)) (realE (nat_isReal hm1Nat)) (nat_le_succ hmNat) (hmax _ hm1_dom hmem))
  have habs : COMPLEX1.cabs (i -ᶜ k) = FUNCT_3.one :=
    (th31 hG hseq hm hm1_dom hi hfm).resolve_left hnot_i k hfk hk_seg
  rcases (cabs_nat_sub_eq_one_iff hiNat hkNat).mp habs with hdec | hinc
  · exfalso
    let C : TarskiSet.{u} → TarskiSet.{u} := fun t =>
      if h : t ∈ RELAT_1.dom f then Classical.choose (th30 hG hseq h) else (∅ : TarskiSet.{u})
    have hC_spec : ∀ t, (ht : t ∈ RELAT_1.dom f) →
        C t ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (C t)) := by
      intro t ht; simp only [C, dite_eq_left ht]; exact Classical.choose_spec (th30 hG hseq ht)
    have hC_eq : ∀ t c, (ht : t ∈ RELAT_1.dom f) → c ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
        PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G c) → C t = c := by
      intro t c ht hc hfc
      have hs := hC_spec t ht
      exact th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hs.2 hfc hs.1 hc
    have ht_dom : ∀ t, ORDINAL1.isNatural t → m +ᶜ FUNCT_3.one ≤ᵉ t → t ≤ᵉ FINSEQ_1.len f → t ∈ RELAT_1.dom f := by
      intro t ht hmt htl
      rw [← FINSEQ_1.def3 hf]
      exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm1Nat)) (realE (nat_isReal ht)) ((FINSEQ_1.th1 hm1Nat).mp (FINSEQ_1.def3 hf ▸ hm1_dom)).1 hmt, htl⟩
    have hlen_dom : FINSEQ_1.len f ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hlenfNat).mpr ⟨h1len, XXREAL_0.le_refl (realE (nat_isReal hlenfNat))⟩
    have hCa : C (m +ᶜ FUNCT_3.one) ≤ᵉ i := by rw [hC_eq _ k hm1_dom hk_seg hfk, hdec]; exact nat_le_succ hkNat
    have hCb : i ≤ᵉ C (FINSEQ_1.len f) := by rw [hC_eq _ (MATRIX_1.width G) hlen_dom hwG_seg hend]; exact hi_lt_wG.1
    obtain ⟨t, htNat, hm1_t, ht_len, hCt⟩ := discrete_ivt hm1Nat hlenfNat hiNat hm1_le
      (fun t ht h1 h2 => mem_Seg_isNat (hC_spec t (ht_dom t ht h1 h2)).1)
      (fun t ht h1 h2 => by
        have htD := ht_dom t ht h1 (XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2)
        have ht1D := ht_dom (t +ᶜ FUNCT_3.one) (NAT_1.add_isNatural ht one_isNat) (XXREAL_0.th2 (realE (nat_isReal hm1Nat)) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) h1 (nat_le_succ ht)) h2
        have hst := hC_spec t htD; have hst1 := hC_spec (t +ᶜ FUNCT_3.one) ht1D
        rcases th31 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
        · exact Or.inl (th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hst1.2 hsame hst1.1 hst.1)
        · exact Or.inr (hdiff (C (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
      hCa hCb
    have htD := ht_dom t htNat hm1_t ht_len
    have htm := hmax t htD (hCt ▸ (hC_spec t htD).2)
    have hlt := lt_of_lt_of_le (realE (nat_isReal hmNat)) (realE (nat_isReal hm1Nat)) (realE (nat_isReal htNat)) (nat_lt_succ hmNat) hm1_t
    exact hlt.2 (XXREAL_0.th1 (realE (nat_isReal hmNat)) (realE (nat_isReal htNat)) hlt.1 htm)
  · rw [← hinc]; exact hfk

/-- `GOBOARD1:33` (`Th33`): crossing all columns from column `1` to column `width G`. -/
theorem th33 {f G : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hG : isGoBoard G)
    (h1len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f)
    (hstart : PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one))
    (hend : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)))
    (hseq : isSequenceOn f G) :
    (∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ MATRIX_1.width G →
      ∃ k, k ∈ RELAT_1.dom f ∧ PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i)) ∧
    (∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ MATRIX_1.width G →
      CARD_1.num2 ≤ᵉ FINSEQ_1.len f →
      XBOOLE_0.meets (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f)
        (RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i))) ∧
    (∀ i j k m, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
      (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ MATRIX_1.width G →
      (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j → j ≤ᵉ MATRIX_1.width G →
      k ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f →
      PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i) →
      (∀ n, n ∈ RELAT_1.dom f → PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i) → n ≤ᵉ k) →
      k <ᵉ m → PARTFUN1.apply_at f m ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j) →
      i <ᵉ j) := by
  classical
  have hlenfNat := FINSEQ_1.len_isNatural hf.1
  have hwGNat := MATRIX_1.width_isNatural G
  let C : TarskiSet.{u} → TarskiSet.{u} := fun t =>
    if h : t ∈ RELAT_1.dom f then Classical.choose (th30 hG hseq h) else (∅ : TarskiSet.{u})
  have hC_spec : ∀ t, (ht : t ∈ RELAT_1.dom f) →
      C t ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (C t)) := by
    intro t ht; simp only [C, dite_eq_left ht]; exact Classical.choose_spec (th30 hG hseq ht)
  have hC_eq : ∀ t c, (ht : t ∈ RELAT_1.dom f) → c ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
      PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G c) → C t = c := by
    intro t c ht hc hfc
    have hs := hC_spec t ht
    exact th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hs.2 hfc hs.1 hc
  have h1domf : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1len⟩
  have hlendomf : FINSEQ_1.len f ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hlenfNat).mpr ⟨h1len, XXREAL_0.le_refl (realE (nat_isReal hlenfNat))⟩
  have hpart1 : ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i ≤ᵉ MATRIX_1.width G →
      ∃ k, k ∈ RELAT_1.dom f ∧ PARTFUN1.apply_at f k ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i) := by
    intro i hi h1i hiw
    have h1wG : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ MATRIX_1.width G :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hwGNat)) h1i hiw
    have h1seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
      (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1wG⟩
    have hwseg : MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
      (FINSEQ_1.th1 hwGNat).mpr ⟨h1wG, XXREAL_0.le_refl (realE (nat_isReal hwGNat))⟩
    have hCa : C FUNCT_3.one ≤ᵉ i := by rw [hC_eq FUNCT_3.one FUNCT_3.one h1domf h1seg hstart]; exact h1i
    have hCb : i ≤ᵉ C (FINSEQ_1.len f) := by rw [hC_eq (FINSEQ_1.len f) (MATRIX_1.width G) hlendomf hwseg hend]; exact hiw
    obtain ⟨t, htNat, h1t, htl, hCt⟩ := discrete_ivt one_isNat hlenfNat hi h1len
      (fun t ht h1 h2 => mem_Seg_isNat (hC_spec t (by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨h1, h2⟩)).1)
      (fun t ht h1 h2 => by
        have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2⟩
        have ht1D : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural ht one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) h1 (nat_le_succ ht), h2⟩
        have hst := hC_spec t htD; have hst1 := hC_spec (t +ᶜ FUNCT_3.one) ht1D
        rcases th31 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
        · exact Or.inl (th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hst1.2 hsame hst1.1 hst.1)
        · exact Or.inr (hdiff (C (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
      hCa hCb
    have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 htNat).mpr ⟨h1t, htl⟩
    exact ⟨t, htD, hCt ▸ (hC_spec t htD).2⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro i hi h1i hiw h2len
    obtain ⟨k, hk, hfk⟩ := hpart1 i hi h1i hiw
    intro hmiss
    have hmem : PARTFUN1.apply_at f k ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∩ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G i) :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨mem_L_tilde_of_mem_dom hf h2len hk, hfk⟩
    rw [hmiss] at hmem; exact not_mem_empty _ hmem
  · intro i j k m hi hj h1i hiw h1j hjw hk hm hfk hmax hkm hfm
    have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj).mpr ⟨h1j, hjw⟩
    have hwseg : MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
      (FINSEQ_1.th1 hwGNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hwGNat)) h1i hiw, XXREAL_0.le_refl (realE (nat_isReal hwGNat))⟩
    rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE (nat_isReal hj)) with hle | hge
    · rcases nat_lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso; subst heq; exact hkm.2 (XXREAL_0.th1 (realE (nat_isReal (mem_dom_isNat hf.1 hk))) (realE (nat_isReal (mem_dom_isNat hf.1 hm))) hkm.1 (hmax m hm hfm))
    · exfalso
      have hmNat := mem_dom_isNat hf.1 hm
      have ⟨h1m, hm_le⟩ := (FINSEQ_1.th1 hmNat).mp (FINSEQ_1.def3 hf.1 ▸ hm)
      have hCa : C m ≤ᵉ i := by rw [hC_eq m j hm hj_seg hfm]; exact hge
      have hCb : i ≤ᵉ C (FINSEQ_1.len f) := by rw [hC_eq (FINSEQ_1.len f) (MATRIX_1.width G) hlendomf hwseg hend]; exact hiw
      obtain ⟨t, htNat, hm_t, ht_len, hCt⟩ := discrete_ivt hmNat hlenfNat hi hm_le
        (fun t ht h1 h2 => mem_Seg_isNat (hC_spec t (by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal ht)) h1m h1, h2⟩)).1)
        (fun t ht h1 h2 => by
          have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal ht)) h1m h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2⟩
          have ht1D : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural ht one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal ht)) h1m h1) (nat_le_succ ht), h2⟩
          have hst := hC_spec t htD; have hst1 := hC_spec (t +ᶜ FUNCT_3.one) ht1D
          rcases th31 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
          · exact Or.inl (th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hst1.2 hsame hst1.1 hst.1)
          · exact Or.inr (hdiff (C (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
        hCa hCb
      have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 htNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hmNat)) (realE (nat_isReal htNat)) h1m hm_t, ht_len⟩
      have htk := hmax t htD (hCt ▸ (hC_spec t htD).2)
      have hkt := lt_of_lt_of_le (realE (nat_isReal (mem_dom_isNat hf.1 hk))) (realE (nat_isReal hmNat)) (realE (nat_isReal htNat)) hkm hm_t
      exact hkt.2 (XXREAL_0.th1 (realE (nat_isReal (mem_dom_isNat hf.1 hk))) (realE (nat_isReal htNat)) hkt.1 htk)

/-- `GOBOARD1:34` (`Th34`): before the first visit to column `k`, every point lies in a column `m ≤ k`. -/
theorem th34 {f G k n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hG : isGoBoard G)
    (hn : ORDINAL1.isNatural n)
    (hk : k ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hstart : PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one))
    (hseq : isSequenceOn f G)
    (hmin : ∀ i, i ∈ RELAT_1.dom f → PARTFUN1.apply_at f i ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k) → n ≤ᵉ i) :
    ∀ i, i ∈ RELAT_1.dom f → i ≤ᵉ n →
      ∀ m, m ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
        PARTFUN1.apply_at f i ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G m) → m ≤ᵉ k := by
  classical
  intro i hi hin m hm hfm
  have hkNat := mem_Seg_isNat hk
  have hmNat := mem_Seg_isNat hm
  have hiNat := mem_dom_isNat hf hi
  have ⟨h1i, hi_len⟩ := (FINSEQ_1.th1 hiNat).mp (FINSEQ_1.def3 hf ▸ hi)
  have ⟨h1k, hk_w⟩ := (FINSEQ_1.th1 hkNat).mp hk
  have h1seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hkNat)) (realE (nat_isReal (MATRIX_1.width_isNatural G))) h1k hk_w⟩
  have h1domf : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) h1i hi_len⟩
  rcases XXREAL_0.le_connected (realE (nat_isReal hmNat)) (realE (nat_isReal hkNat)) with hle | hge
  · exact hle
  · rcases nat_lt_or_eq_of_le hge with hlt | heq
    · exfalso
      -- 1 ≤ k < m: discrete_ivt on [1, i] finds t ≤ i with C t = k, and since C i = m ≠ k, t < i ≤ n!
      let C : TarskiSet.{u} → TarskiSet.{u} := fun t =>
        if h : t ∈ RELAT_1.dom f then Classical.choose (th30 hG hseq h) else (∅ : TarskiSet.{u})
      have hC_spec : ∀ t, (ht : t ∈ RELAT_1.dom f) →
          C t ∈ FINSEQ_1.Seg (MATRIX_1.width G) ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (C t)) := by
        intro t ht; simp only [C, dite_eq_left ht]; exact Classical.choose_spec (th30 hG hseq ht)
      have hC_eq : ∀ t c, (ht : t ∈ RELAT_1.dom f) → c ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
          PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G c) → C t = c := by
        intro t c ht hc hfc; have hs := hC_spec t ht; exact th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hs.2 hfc hs.1 hc
      have hCa : C FUNCT_3.one ≤ᵉ k := by rw [hC_eq FUNCT_3.one FUNCT_3.one h1domf h1seg hstart]; exact h1k
      have hCb : k ≤ᵉ C i := by rw [hC_eq i m hi hm hfm]; exact hlt.1
      obtain ⟨t, htNat, h1t, hti, hCt⟩ := discrete_ivt one_isNat hiNat hkNat h1i
        (fun t ht h1 h2 => mem_Seg_isNat (hC_spec t (by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 ht).mpr ⟨h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal hiNat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) h2 hi_len⟩)).1)
        (fun t ht h1 h2 => by
          have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 ht).mpr ⟨h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal hiNat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) (XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hiNat)) (nat_le_succ ht) h2) hi_len⟩
          have ht1D : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural ht one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) h1 (nat_le_succ ht), XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hiNat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) h2 hi_len⟩
          have hst := hC_spec t htD; have hst1 := hC_spec (t +ᶜ FUNCT_3.one) ht1D
          rcases th31 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
          · exact Or.inl (th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hst1.2 hsame hst1.1 hst.1)
          · exact Or.inr (hdiff (C (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
        hCa hCb
      have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 htNat).mpr ⟨h1t, XXREAL_0.th2 (realE (nat_isReal htNat)) (realE (nat_isReal hiNat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) hti hi_len⟩
      have hnt := hmin t htD (hCt ▸ (hC_spec t htD).2)
      have ht_ne_i : t ≠ i := by
        intro heq; subst heq; rw [hC_eq t m hi hm hfm] at hCt; exact hlt.2 hCt.symm
      have ht_lt_i : t <ᵉ i := ⟨hti, ht_ne_i⟩
      have ht_lt_n : t <ᵉ n := lt_of_lt_of_le (realE (nat_isReal htNat)) (realE (nat_isReal hiNat)) (realE (nat_isReal hn)) ht_lt_i hin
      exact ht_lt_n.2 (XXREAL_0.th1 (realE (nat_isReal htNat)) (realE (nat_isReal hn)) ht_lt_n.1 hnt)
    · rw [← heq]; exact XXREAL_0.le_refl (realE (nat_isReal hkNat))

/-- `GOBOARD1:35` (`Th35`): trimming a crossing sequence on `G` to a crossing sequence on `DelCol(G, width G)`. -/
theorem th35 {f G : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (hstart : PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one))
    (hend : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)))
    (hw : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f) :
    ∃ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g ∧
      PARTFUN1.apply_at g FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) FUNCT_3.one) ∧
      PARTFUN1.apply_at g (FINSEQ_1.len g) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) (MATRIX_1.width (DelCol G (MATRIX_1.width G)))) ∧
      (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g ∧
      isSequenceOn g (DelCol G (MATRIX_1.width G)) ∧
      RELAT_1.rng g ⊆ RELAT_1.rng f := by
  classical
  have hwGNat := MATRIX_1.width_isNatural G
  have hlenfNat := FINSEQ_1.len_isNatural hf.1
  have hw_seg : MATRIX_1.width G ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 hwGNat).mpr ⟨hw.1, XXREAL_0.le_refl (realE (nat_isReal hwGNat))⟩
  have h1_seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hw.1⟩
  have hlen_dom : FINSEQ_1.len f ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hlenfNat).mpr ⟨h1len, XXREAL_0.le_refl (realE (nat_isReal hlenfNat))⟩
  -- Least n ∈ dom f visiting Col(G, width G)
  obtain ⟨n, hnNat, ⟨hn_dom, hfn⟩, hn_min⟩ := NAT_1.sch_Min
    (fun t => t ∈ RELAT_1.dom f ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)))
    ⟨FINSEQ_1.len f, hlenfNat, hlen_dom, hend⟩
  have ⟨h1n, hn_le⟩ := (FINSEQ_1.th1 hnNat).mp (FINSEQ_1.def3 hf.1 ▸ hn_dom)
  have hn_ne1 : n ≠ FUNCT_3.one := by
    intro h; subst h
    exact hw.2 (th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hstart hfn h1_seg hw_seg)
  have h1_lt_n : (FUNCT_3.one : TarskiSet.{u}) <ᵉ n := ⟨h1n, fun h => hn_ne1 h.symm⟩
  obtain ⟨m, hmNat, hmeq⟩ := NAT_1.th10 one_isNat hnNat h1n
  have hm_succ : m +ᶜ FUNCT_3.one = n := by
    rw [XCMPLX_0.add_comm (realC (nat_isReal hmNat)) (realC one_isReal)]; exact hmeq.symm
  have hm0 : m ≠ (∅ : TarskiSet.{u}) := by
    intro h; rw [h, add_zero_c one_isReal] at hmeq; exact hn_ne1 hmeq
  have h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := nat_one_le_of_pos hmNat (nat_pos_of_ne_zero hmNat hm0)
  have hm_le : m ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hmNat)) (realE (nat_isReal hnNat)) (realE (nat_isReal hlenfNat)) (hm_succ ▸ nat_le_succ hmNat) hn_le
  have hm_dom : m ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hmNat).mpr ⟨h1m, hm_le⟩
  let g := FINSEQ_1.cut f m
  have hg_fs : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g := FINSEQ_1.th18 hf hmNat
  have hglen : FINSEQ_1.len g = m := FINSEQ_1.th59 hf.1 hmNat hm_le
  have hg_dom : RELAT_1.dom g = FINSEQ_1.Seg m := by rw [← FINSEQ_1.def3 hg_fs.1, hglen]
  have hg_app : ∀ k, k ∈ FINSEQ_1.Seg m → PARTFUN1.apply_at g k = PARTFUN1.apply_at f k := fun k hk =>
    FUNCT_1.th49 hf.1.1.2 hk
  have hg_seqG : isSequenceOn g G := (th22 hf.1 hmNat).2 hseq
  have hg_rng_sub : RELAT_1.rng g ⊆ RELAT_1.rng f := RELAT_1.th70 (X := FINSEQ_1.Seg m) (R := f)
  -- g misses Col(G, width G) by minimality of n
  have hg_miss : XBOOLE_0.misses (RELAT_1.rng g) (RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G))) := by
    apply TARSKI.extensionality; intro y
    refine ⟨fun hy => ?_, fun hy => absurd hy (not_mem_empty y)⟩
    obtain ⟨hyg, hyc⟩ := (XBOOLE_0.def4 _ _ _).mp hy
    obtain ⟨k, hk_dom, hky⟩ := (FUNCT_1.def3 hg_fs.1.1.2).mp hyg
    rw [hg_dom] at hk_dom
    have hkNat := mem_Seg_isNat hk_dom
    have ⟨h1k, hkm⟩ := (FINSEQ_1.th1 hkNat).mp hk_dom
    have hk_domf : k ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf.1]
      exact (FINSEQ_1.th1 hkNat).mpr ⟨h1k, XXREAL_0.th2 (realE (nat_isReal hkNat)) (realE (nat_isReal hmNat)) (realE (nat_isReal hlenfNat)) hkm hm_le⟩
    have hfk_eq : PARTFUN1.apply_at f k = y := (hg_app k hk_dom).symm.trans hky.symm
    have hn_le_k := hn_min k hkNat ⟨hk_domf, hfk_eq.symm ▸ hyc⟩
    have hk_lt_n : k <ᵉ n := by
      rw [← hm_succ]
      exact XXREAL_0.th2 (realE (nat_isReal hkNat)) (realE (nat_isReal hmNat)) (realE (nat_isReal (NAT_1.add_isNatural hmNat one_isNat))) hkm (nat_le_succ hmNat) |> fun hle => ⟨hle, fun heq => (nat_lt_succ hmNat).2 (XXREAL_0.th1 (realE (nat_isReal hmNat)) (realE (nat_isReal (NAT_1.add_isNatural hmNat one_isNat))) (nat_le_succ hmNat) (heq ▸ hkm))⟩
    exact absurd (XXREAL_0.th1 (realE (nat_isReal hkNat)) (realE (nat_isReal hnNat)) hk_lt_n.1 hn_le_k) hk_lt_n.2
  have hg_seqD : isSequenceOn g (DelCol G (MATRIX_1.width G)) := th25 hg_fs.1 hG hg_seqG hw_seg hg_miss hw
  have hD := DelCol_isGoBoard hG hw_seg hw
  have hwD_eq : MATRIX_1.width G = MATRIX_1.width (DelCol G (MATRIX_1.width G)) +ᶜ FUNCT_3.one := th11 hG hw_seg hw
  have hwDNat := MATRIX_1.width_isNatural (DelCol G (MATRIX_1.width G))
  have hwD_pos : (∅ : TarskiSet.{u}) <ᵉ MATRIX_1.width (DelCol G (MATRIX_1.width G)) := by
    apply nat_pos_of_ne_zero hwDNat
    intro h0; rw [h0, zero_add_c one_isReal] at hwD_eq; exact hw.2 hwD_eq.symm
  have h1_le_wD : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ MATRIX_1.width (DelCol G (MATRIX_1.width G)) := nat_one_le_of_pos hwDNat hwD_pos
  -- Col(DelCol(G, width G), 1) = Col(G, 1) by th13
  have hCol1 : MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) FUNCT_3.one =
      MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one :=
    (th13 hG hwGNat hwDNat one_isNat hw_seg hwD_eq hwD_pos (XXREAL_0.le_refl (realE one_isReal)) hw).1
  -- g/.1 ∈ rng Col(DelCol(G, width G), 1)
  have hg1 : PARTFUN1.apply_at g FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) FUNCT_3.one) := by
    rw [hCol1, hg_app FUNCT_3.one ((FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1m⟩)]
    exact hstart
  -- g/.len g = f/.m lies in Col(G, width G - 1) = Col(DelCol(G, width G), width(DelCol(G, width G)))
  have hgm : PARTFUN1.apply_at g (FINSEQ_1.len g) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) (MATRIX_1.width (DelCol G (MATRIX_1.width G)))) := by
    rw [hglen, hg_app m ((FINSEQ_1.th1 hmNat).mpr ⟨h1m, XXREAL_0.le_refl (realE (nat_isReal hmNat))⟩)]
    obtain ⟨j, hj_seg, hfm⟩ := th30 hG hseq hm_dom
    have hjNat := mem_Seg_isNat hj_seg
    have ⟨h1j, hj_le⟩ := (FINSEQ_1.th1 hjNat).mp hj_seg
    have hnot_w : ¬ (PARTFUN1.apply_at f m ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G))) := by
      intro hmem
      have hn_le_m := hn_min m hmNat ⟨hm_dom, hmem⟩
      rw [← hm_succ] at hn_le_m
      exact (nat_lt_succ hmNat).2 (XXREAL_0.th1 (realE (nat_isReal hmNat)) (realE (nat_isReal (NAT_1.add_isNatural hmNat one_isNat))) (nat_le_succ hmNat) hn_le_m)
    have hnot_j : ¬ (PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) := by
      intro hmem
      have hjw : j = MATRIX_1.width G := th4 hG.1 hG.2.2.2.2.1 hG.2.2.2.1 hmem hfn hj_seg hw_seg
      rw [hjw] at hfm; exact hnot_w hfm
    have habs : COMPLEX1.cabs (j -ᶜ MATRIX_1.width G) = FUNCT_3.one :=
      (th31 hG hseq hm_dom (hm_succ.symm ▸ hn_dom) hj_seg hfm).resolve_left (hm_succ.symm ▸ hnot_j) (MATRIX_1.width G) (hm_succ.symm ▸ hfn) hw_seg
    have hj_eq : j = MATRIX_1.width (DelCol G (MATRIX_1.width G)) := by
      rcases (cabs_nat_sub_eq_one_iff hjNat hwGNat).mp habs with hgt | hlt
      · exfalso; rw [hgt] at hj_le
        exact (nat_lt_succ hwGNat).2 (XXREAL_0.th1 (realE (nat_isReal hwGNat)) (realE (nat_isReal (NAT_1.add_isNatural hwGNat one_isNat))) (nat_le_succ hwGNat) hj_le)
      · rw [hwD_eq] at hlt
        have hcancel := congrArg (· -ᶜ FUNCT_3.one) hlt
        rw [← XCMPLX_1.th26 (realC (nat_isReal hwDNat)) (realC one_isReal), ← XCMPLX_1.th26 (realC (nat_isReal hjNat)) (realC one_isReal)] at hcancel
        exact hcancel.symm
    have hCol_last : MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (DelCol G (MATRIX_1.width G)) (MATRIX_1.width (DelCol G (MATRIX_1.width G))) =
        MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width (DelCol G (MATRIX_1.width G))) :=
      (th13 hG hwGNat hwDNat hwDNat hw_seg hwD_eq hwD_pos h1_le_wD (by have hlt := nat_lt_succ hwDNat; rw [← hwD_eq] at hlt; exact hlt)).1
    rw [hCol_last, ← hj_eq]; exact hfm
  exact ⟨g, hg_fs, hg1, hgm, hglen.symm ▸ h1m, hg_seqD, hg_rng_sub⟩

/-- `GOBOARD1:36` (`Th36`): extracting a crossing subsequence from any sequence hitting columns `1` and `width G`. -/
theorem th36 {f G : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hG : isGoBoard G)
    (hseq : isSequenceOn f G)
    (h1 : RELAT_1.rng f ∩ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) ≠ ∅)
    (hw : RELAT_1.rng f ∩ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)) ≠ ∅) :
    ∃ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g ∧
      RELAT_1.rng g ⊆ RELAT_1.rng f ∧
      PARTFUN1.apply_at g FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) ∧
      PARTFUN1.apply_at g (FINSEQ_1.len g) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)) ∧
      (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g ∧
      isSequenceOn g G := by
  classical
  obtain ⟨y1, hy1⟩ := XBOOLE_0.th7 h1
  obtain ⟨y2, hy2⟩ := XBOOLE_0.th7 hw
  obtain ⟨hy1f, hy1c⟩ := (XBOOLE_0.def4 _ _ _).mp hy1
  obtain ⟨hy2f, hy2c⟩ := (XBOOLE_0.def4 _ _ _).mp hy2
  obtain ⟨i1, hi1, hi1_eq⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy1f
  obtain ⟨i2, hi2, hi2_eq⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy2f
  have hi1Nat := mem_dom_isNat hf.1 hi1
  have hi2Nat := mem_dom_isNat hf.1 hi2
  have hlenfNat := FINSEQ_1.len_isNatural hf.1
  have ⟨h1_i1, hi1_le⟩ := (FINSEQ_1.th1 hi1Nat).mp (FINSEQ_1.def3 hf.1 ▸ hi1)
  have ⟨h1_i2, hi2_le⟩ := (FINSEQ_1.th1 hi2Nat).mp (FINSEQ_1.def3 hf.1 ▸ hi2)
  rcases XXREAL_0.le_connected (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat)) with hle | hge
  · -- Forward slice: g.k = f.(i1 + k - 1) for 1 ≤ k ≤ d + 1 where i1 + d = i2
    obtain ⟨d, hdNat, hdeq⟩ := NAT_1.th10 hi1Nat hi2Nat hle
    have hLNat := NAT_1.add_isNatural hdNat one_isNat
    obtain ⟨g, hg_fs, hglen, hg_app⟩ := FINSEQ_1.sch_SeqLambda hLNat (fun k => PARTFUN1.apply_at f ((i1 +ᶜ k) -ᶜ FUNCT_3.one))
    have hidx : ∀ k, k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) → (i1 +ᶜ k) -ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      intro k hk
      have hkNat := mem_Seg_isNat hk
      have ⟨h1k, hkd1⟩ := (FINSEQ_1.th1 hkNat).mp hk
      obtain ⟨k', hk'Nat, hk'eq⟩ := NAT_1.th10 one_isNat hkNat h1k
      have hkeq : (i1 +ᶜ k) -ᶜ FUNCT_3.one = i1 +ᶜ k' := by
        rw [hk'eq, XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hk'Nat)),
            XCMPLX_1.th1 (realC (nat_isReal hi1Nat)) (realC (nat_isReal hk'Nat)) (realC one_isReal),
            ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex (realC (nat_isReal hi1Nat)) (realC (nat_isReal hk'Nat))) (realC one_isReal)]
      rw [hkeq, ← FINSEQ_1.def3 hf.1]
      have hk'd : k' ≤ᵉ d := by
        rw [hk'eq, XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hk'Nat))] at hkd1
        exact le_of_add_le_add_right (nat_isReal hk'Nat) (nat_isReal hdNat) one_isReal hkd1
      have hle_i2 : i1 +ᶜ k' ≤ᵉ i2 := by
        rw [hdeq]; exact XREAL_1.th7 (nat_isReal hi1Nat) (nat_isReal hi1Nat) (nat_isReal hk'Nat) (nat_isReal hdNat) (XXREAL_0.le_refl (realE (nat_isReal hi1Nat))) hk'd
      have h1_ik' : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i1 +ᶜ k' := by
        have h := XREAL_1.th7 one_isReal (nat_isReal hi1Nat) zero_isReal (nat_isReal hk'Nat) h1_i1 (NAT_1.th2 hk'Nat)
        rw [add_zero_c one_isReal] at h; exact h
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi1Nat hk'Nat)).mpr ⟨h1_ik', XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hi1Nat hk'Nat))) (realE (nat_isReal hi2Nat)) (realE (nat_isReal hlenfNat)) hle_i2 hi2_le⟩
    have hg_rng_sub : RELAT_1.rng g ⊆ RELAT_1.rng f := by
      intro y hy
      obtain ⟨k, hk, hky⟩ := (FUNCT_1.def3 hg_fs.1.2).mp hy
      have hkS : k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk
      rw [hky, hg_app k hk]
      exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨_, hidx k hkS, rfl⟩
    have h1_le_L : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ d +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th7 zero_isReal (nat_isReal hdNat) one_isReal one_isReal (NAT_1.th2 hdNat) (XXREAL_0.le_refl (realE one_isReal))
      rw [zero_add_c one_isReal] at h; exact h
    have hg_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g :=
      ⟨hg_fs, fun y hy => hf.2 y (hg_rng_sub y hy)⟩
    have hg1 : PARTFUN1.apply_at g FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) := by
      have h1D : FUNCT_3.one ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg_fs, hglen]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1_le_L⟩
      change FUNCT_1.apply g FUNCT_3.one ∈ _
      rw [hg_app FUNCT_3.one h1D, ← XCMPLX_1.th26 (realC (nat_isReal hi1Nat)) (realC one_isReal)]
      change FUNCT_1.apply f i1 ∈ _; exact hi1_eq ▸ hy1c
    have hgend : PARTFUN1.apply_at g (FINSEQ_1.len g) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)) := by
      have hLD : d +ᶜ FUNCT_3.one ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg_fs, hglen]; exact (FINSEQ_1.th1 hLNat).mpr ⟨h1_le_L, XXREAL_0.le_refl (realE (nat_isReal hLNat))⟩
      change FUNCT_1.apply g (FINSEQ_1.len g) ∈ _
      rw [hglen, hg_app _ hLD, XCMPLX_1.th1 (realC (nat_isReal hi1Nat)) (realC (nat_isReal hdNat)) (realC one_isReal),
          ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex (realC (nat_isReal hi1Nat)) (realC (nat_isReal hdNat))) (realC one_isReal), ← hdeq]
      change FUNCT_1.apply f i2 ∈ _; exact hi2_eq ▸ hy2c
    have hg_seq : isSequenceOn g G := by
      refine ⟨fun k hk => ?_, fun k hk hk1 m1 k1 r1 j1 hmk hrj heq1 heq2 => ?_⟩
      · have hkS : k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk
        change ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices G ∧ FUNCT_1.apply g k = MATRIX_1.entry G i j
        rw [hg_app k hk]; exact hseq.1 _ (hidx k hkS)
      · have hkS : k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk
        have hk1S : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk1
        have hkNat := mem_Seg_isNat hkS
        have hsucc : ((i1 +ᶜ k) -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = (i1 +ᶜ (k +ᶜ FUNCT_3.one)) -ᶜ FUNCT_3.one := by
          rw [← XCMPLX_1.th27 (XCMPLX_0.add_isComplex (realC (nat_isReal hi1Nat)) (realC (nat_isReal hkNat))) (realC one_isReal),
              XCMPLX_1.th1 (realC (nat_isReal hi1Nat)) (realC (nat_isReal hkNat)) (realC one_isReal),
              ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex (realC (nat_isReal hi1Nat)) (realC (nat_isReal hkNat))) (realC one_isReal)]
        change FUNCT_1.apply g k = _ at heq1
        change FUNCT_1.apply g (k +ᶜ FUNCT_3.one) = _ at heq2
        rw [hg_app k hk] at heq1
        rw [hg_app (k +ᶜ FUNCT_3.one) hk1, ← hsucc] at heq2
        exact hseq.2 _ (hidx k hkS) (hsucc.symm ▸ hidx (k +ᶜ FUNCT_3.one) hk1S) m1 k1 r1 j1 hmk hrj heq1 heq2
    exact ⟨g, hg_of, hg_rng_sub, hg1, hgend, hglen.symm ▸ h1_le_L, hg_seq⟩
  · -- Backward slice: g.k = f.(i1 + 1 - k) for 1 ≤ k ≤ d + 1 where i2 + d = i1
    obtain ⟨d, hdNat, hdeq⟩ := NAT_1.th10 hi2Nat hi1Nat hge
    have hLNat := NAT_1.add_isNatural hdNat one_isNat
    obtain ⟨g, hg_fs, hglen, hg_app⟩ := FINSEQ_1.sch_SeqLambda hLNat (fun k => PARTFUN1.apply_at f ((i1 +ᶜ FUNCT_3.one) -ᶜ k))
    have hidx : ∀ k, k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) → (i1 +ᶜ FUNCT_3.one) -ᶜ k ∈ RELAT_1.dom f := by
      intro k hk
      have hkNat := mem_Seg_isNat hk
      have ⟨h1k, hkd1⟩ := (FINSEQ_1.th1 hkNat).mp hk
      obtain ⟨r, hrNat, hreq⟩ := NAT_1.th10 hkNat hLNat hkd1
      have hkeq : (i1 +ᶜ FUNCT_3.one) -ᶜ k = i2 +ᶜ r := by
        have h1 : (i2 +ᶜ r) +ᶜ k = i1 +ᶜ FUNCT_3.one := by
          rw [← XCMPLX_1.th1 (realC (nat_isReal hi2Nat)) (realC (nat_isReal hrNat)) (realC (nat_isReal hkNat)),
              XCMPLX_0.add_comm (realC (nat_isReal hrNat)) (realC (nat_isReal hkNat)), ← hreq,
              XCMPLX_1.th1 (realC (nat_isReal hi2Nat)) (realC (nat_isReal hdNat)) (realC one_isReal), ← hdeq]
        rw [← h1, ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex (realC (nat_isReal hi2Nat)) (realC (nat_isReal hrNat))) (realC (nat_isReal hkNat))]
      rw [hkeq, ← FINSEQ_1.def3 hf.1]
      have hr_le_d : r ≤ᵉ d := by
        have h1 : FUNCT_3.one +ᶜ r ≤ᵉ k +ᶜ r := XREAL_1.th7 one_isReal (nat_isReal hkNat) (nat_isReal hrNat) (nat_isReal hrNat) h1k (XXREAL_0.le_refl (realE (nat_isReal hrNat)))
        rw [← hreq, XCMPLX_0.add_comm (realC (nat_isReal hdNat)) (realC one_isReal)] at h1
        exact le_of_add_le_add_left (nat_isReal hrNat) (nat_isReal hdNat) one_isReal h1
      have hle_i1 : i2 +ᶜ r ≤ᵉ i1 := by
        rw [hdeq]; exact XREAL_1.th7 (nat_isReal hi2Nat) (nat_isReal hi2Nat) (nat_isReal hrNat) (nat_isReal hdNat) (XXREAL_0.le_refl (realE (nat_isReal hi2Nat))) hr_le_d
      have h1_ir : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i2 +ᶜ r := by
        have h := XREAL_1.th7 one_isReal (nat_isReal hi2Nat) zero_isReal (nat_isReal hrNat) h1_i2 (NAT_1.th2 hrNat)
        rw [add_zero_c one_isReal] at h; exact h
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi2Nat hrNat)).mpr ⟨h1_ir, XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hi2Nat hrNat))) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hlenfNat)) hle_i1 hi1_le⟩
    have hg_rng_sub : RELAT_1.rng g ⊆ RELAT_1.rng f := by
      intro y hy
      obtain ⟨k, hk, hky⟩ := (FUNCT_1.def3 hg_fs.1.2).mp hy
      have hkS : k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk
      rw [hky, hg_app k hk]
      exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨_, hidx k hkS, rfl⟩
    have h1_le_L : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ d +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th7 zero_isReal (nat_isReal hdNat) one_isReal one_isReal (NAT_1.th2 hdNat) (XXREAL_0.le_refl (realE one_isReal))
      rw [zero_add_c one_isReal] at h; exact h
    have hg_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g :=
      ⟨hg_fs, fun y hy => hf.2 y (hg_rng_sub y hy)⟩
    have hg1 : PARTFUN1.apply_at g FUNCT_3.one ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one) := by
      have h1D : FUNCT_3.one ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg_fs, hglen]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1_le_L⟩
      change FUNCT_1.apply g FUNCT_3.one ∈ _
      rw [hg_app FUNCT_3.one h1D, ← XCMPLX_1.th26 (realC (nat_isReal hi1Nat)) (realC one_isReal)]
      change FUNCT_1.apply f i1 ∈ _; exact hi1_eq ▸ hy1c
    have hgend : PARTFUN1.apply_at g (FINSEQ_1.len g) ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G (MATRIX_1.width G)) := by
      have hLD : d +ᶜ FUNCT_3.one ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg_fs, hglen]; exact (FINSEQ_1.th1 hLNat).mpr ⟨h1_le_L, XXREAL_0.le_refl (realE (nat_isReal hLNat))⟩
      change FUNCT_1.apply g (FINSEQ_1.len g) ∈ _
      have heq_end : (i1 +ᶜ FUNCT_3.one) -ᶜ (d +ᶜ FUNCT_3.one) = i2 := by
        rw [hdeq, ← XCMPLX_1.th1 (realC (nat_isReal hi2Nat)) (realC (nat_isReal hdNat)) (realC one_isReal),
            ← XCMPLX_1.th26 (realC (nat_isReal hi2Nat)) (XCMPLX_0.add_isComplex (realC (nat_isReal hdNat)) (realC one_isReal))]
      rw [hglen, hg_app _ hLD, heq_end]
      change FUNCT_1.apply f i2 ∈ _; exact hi2_eq ▸ hy2c
    have hg_seq : isSequenceOn g G := by
      refine ⟨fun k hk => ?_, fun k hk hk1 m1 k1 r1 j1 hmk hrj heq1 heq2 => ?_⟩
      · have hkS : k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk
        change ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices G ∧ FUNCT_1.apply g k = MATRIX_1.entry G i j
        rw [hg_app k hk]; exact hseq.1 _ (hidx k hkS)
      · have hkS : k ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk
        have hk1S : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (d +ᶜ FUNCT_3.one) := by rw [← hglen, FINSEQ_1.def3 hg_fs]; exact hk1
        have hkNat := mem_Seg_isNat hkS
        have hsucc : ((i1 +ᶜ FUNCT_3.one) -ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one = (i1 +ᶜ FUNCT_3.one) -ᶜ k := by
          rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (realC (nat_isReal hi1Nat)) (realC one_isReal)) (realC (nat_isReal hkNat)) (realC one_isReal),
              ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (realC (nat_isReal hi1Nat)) (realC one_isReal)) (realC (nat_isReal hkNat))) (realC one_isReal)]
        change FUNCT_1.apply g k = _ at heq1
        change FUNCT_1.apply g (k +ᶜ FUNCT_3.one) = _ at heq2
        rw [hg_app k hk, ← hsucc] at heq1
        rw [hg_app (k +ᶜ FUNCT_3.one) hk1] at heq2
        have habs := hseq.2 _ (hidx (k +ᶜ FUNCT_3.one) hk1S) (hsucc.symm ▸ hidx k hkS) r1 j1 m1 k1 hrj hmk heq2 heq1
        have hm1R := nat_isReal (mem_dom_isNat hG.1.1.1 (ZFMISC_1.th87.mp hmk).1)
        have hk1R := nat_isReal (mem_Seg_isNat (ZFMISC_1.th87.mp hmk).2)
        have hr1R := nat_isReal (mem_dom_isNat hG.1.1.1 (ZFMISC_1.th87.mp hrj).1)
        have hj1R := nat_isReal (mem_Seg_isNat (ZFMISC_1.th87.mp hrj).2)
        rw [cabs_sub_comm hm1R hr1R, cabs_sub_comm hk1R hj1R]; exact habs
    exact ⟨g, hg_of, hg_rng_sub, hg1, hgend, hglen.symm ▸ h1_le_L, hg_seq⟩

/-- `GOBOARD1:37` (`Th37`): from row `k` at step `n` to row `len G` at `len f`, every intermediate row `i` is visited at or after `n` (strictly after `n` when `k < i`). -/
theorem th37 {f G k n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hG : isGoBoard G)
    (hk : k ∈ RELAT_1.dom G)
    (hseq : isSequenceOn f G)
    (hend : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (FINSEQ_1.len G)))
    (hn : n ∈ RELAT_1.dom f)
    (hfn : PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G k)) :
    (∀ i, ORDINAL1.isNatural i → k ≤ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      ∃ j, j ∈ RELAT_1.dom f ∧ n ≤ᵉ j ∧ PARTFUN1.apply_at f j ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) ∧
    (∀ i, ORDINAL1.isNatural i → k <ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      ∃ j, j ∈ RELAT_1.dom f ∧ n <ᵉ j ∧ PARTFUN1.apply_at f j ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) := by
  classical
  have hnNat := mem_dom_isNat hf hn
  have hkNat := mem_dom_isNat hG.1.1.1 hk
  have hlenfNat := FINSEQ_1.len_isNatural hf
  have hlenGNat := FINSEQ_1.len_isNatural hG.1.1.1
  have ⟨h1n, hn_le⟩ := (FINSEQ_1.th1 hnNat).mp (FINSEQ_1.def3 hf ▸ hn)
  have hlendomf : FINSEQ_1.len f ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hlenfNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hnNat)) (realE (nat_isReal hlenfNat)) h1n hn_le, XXREAL_0.le_refl (realE (nat_isReal hlenfNat))⟩
  have hlendomG : FINSEQ_1.len G ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1.1]
    have ⟨h1k, hkG⟩ := (FINSEQ_1.th1 hkNat).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hk)
    exact (FINSEQ_1.th1 hlenGNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hkNat)) (realE (nat_isReal hlenGNat)) h1k hkG, XXREAL_0.le_refl (realE (nat_isReal hlenGNat))⟩
  let R : TarskiSet.{u} → TarskiSet.{u} := fun t =>
    if h : t ∈ RELAT_1.dom f then Classical.choose (th26 hG hseq h) else (∅ : TarskiSet.{u})
  have hR_spec : ∀ t, (ht : t ∈ RELAT_1.dom f) →
      R t ∈ RELAT_1.dom G ∧ PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G (R t)) := by
    intro t ht; simp only [R, dite_eq_left ht]; exact Classical.choose_spec (th26 hG hseq ht)
  have hR_eq : ∀ t r, (ht : t ∈ RELAT_1.dom f) → r ∈ RELAT_1.dom G →
      PARTFUN1.apply_at f t ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G r) → R t = r := by
    intro t r ht hr hfr; have hs := hR_spec t ht; exact th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hs.2 hfr hs.1 hr
  have hpart1 : ∀ i, ORDINAL1.isNatural i → k ≤ᵉ i → i ≤ᵉ FINSEQ_1.len G →
      ∃ j, j ∈ RELAT_1.dom f ∧ n ≤ᵉ j ∧ PARTFUN1.apply_at f j ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i) := by
    intro i hi hki hiG
    have hRa : R n ≤ᵉ i := by rw [hR_eq n k hn hk hfn]; exact hki
    have hRb : i ≤ᵉ R (FINSEQ_1.len f) := by rw [hR_eq (FINSEQ_1.len f) (FINSEQ_1.len G) hlendomf hlendomG hend]; exact hiG
    obtain ⟨j, hjNat, hnj, hjl, hRj⟩ := discrete_ivt hnNat hlenfNat hi hn_le
      (fun t ht h1 h2 => mem_dom_isNat hG.1.1.1 (hR_spec t (by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hnNat)) (realE (nat_isReal ht)) h1n h1, h2⟩)).1)
      (fun t ht h1 h2 => by
        have htD : t ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 ht).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hnNat)) (realE (nat_isReal ht)) h1n h1, XXREAL_0.th2 (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (realE (nat_isReal hlenfNat)) (nat_le_succ ht) h2⟩
        have ht1D : t +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural ht one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal ht)) (realE (nat_isReal (NAT_1.add_isNatural ht one_isNat))) (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hnNat)) (realE (nat_isReal ht)) h1n h1) (nat_le_succ ht), h2⟩
        have hst := hR_spec t htD; have hst1 := hR_spec (t +ᶜ FUNCT_3.one) ht1D
        rcases th27 hG hseq htD ht1D hst.1 hst.2 with hsame | hdiff
        · exact Or.inl (th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hst1.2 hsame hst1.1 hst.1)
        · exact Or.inr (hdiff (R (t +ᶜ FUNCT_3.one)) hst1.2 hst1.1))
      hRa hRb
    have hjD : j ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hjNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hnNat)) (realE (nat_isReal hjNat)) h1n hnj, hjl⟩
    exact ⟨j, hjD, hnj, hRj ▸ (hR_spec j hjD).2⟩
  refine ⟨hpart1, fun i hi hki hiG => ?_⟩
  obtain ⟨j, hjD, hnj, hfj⟩ := hpart1 i hi hki.1 hiG
  have hne : n ≠ j := by
    intro heq; subst heq
    have hi_dom : i ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1]
      have h1k := ((FINSEQ_1.th1 hkNat).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hk)).1
      exact (FINSEQ_1.th1 hi).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hkNat)) (realE (nat_isReal hi)) h1k hki.1, hiG⟩
    exact hki.2 (th3 hG.1 hG.2.2.2.2.2 hG.2.2.1 hfn hfj hk hi_dom)
  exact ⟨j, hjD, ⟨hnj, hne⟩, hfj⟩

end GOBOARD1
end