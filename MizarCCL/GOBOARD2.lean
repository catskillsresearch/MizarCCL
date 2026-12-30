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
public import MizarCCL.NAT_1
public import MizarCCL.VALUED_0
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.SEQ_4
public import MizarCCL.MATRIX_1
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3
public import MizarCCL.GOBOARD1

/-!
# GOBOARD2: Introduction to Go-boards — Part II

Mizar article `GOBOARD2` by Jarosław Kotowicz and Yatsuka Nakamura (1992).
Formalizes properties of polygonal chains (`LSeg`, `L~`, `s.n.c.`, `special`),
refinement of special sequences onto Go-boards (`th12`), the Go-board constructors
`GoB(v1, v2)` (`Def1`) and `GoB(f)` (`Def2`), and their cluster registrations
and extremal row/column properties (`th13`–`th18`).
-/

@[expose] public section

namespace GOBOARD2

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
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


private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_comm (realC ha) (realC zero_isReal)]; exact zero_add_c ha

private theorem mem_Seg_isNat {n x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.Seg n) : ORDINAL1.isNatural x :=
  ((AXIOMS.sep_iff _ _ _).mp hx).1
private theorem mem_dom_isNat {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hx : x ∈ RELAT_1.dom f) : ORDINAL1.isNatural x :=
  mem_Seg_isNat (FINSEQ_1.def3 hf ▸ hx)

private theorem nat_one_le_of_ne_zero {k : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hne : k ≠ (∅ : TarskiSet.{u})) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k :=
  nat_one_le_of_pos hk (nat_pos_of_ne_zero hk hne)

private theorem le_of_add_le_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a +ᶜ c ≤ᵉ b +ᶜ c) : a ≤ᵉ b :=
  (XREAL_1.th6 ha hb hc).mpr h

private theorem le_of_add_le_add_left {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : c +ᶜ a ≤ᵉ c +ᶜ b) : a ≤ᵉ b := by
  rw [XCMPLX_0.add_comm (realC hc) (realC ha), XCMPLX_0.add_comm (realC hc) (realC hb)] at h
  exact (XREAL_1.th6 ha hb hc).mpr h

private theorem nonEmpty_len_pos {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hne : f ≠ (∅ : TarskiSet.{u})) : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := by
  have hlenNat := FINSEQ_1.len_isNatural hf
  apply nat_one_le_of_ne_zero hlenNat
  intro h0
  have hdom : RELAT_1.dom f = (∅ : TarskiSet.{u}) := by
    rw [← FINSEQ_1.def3 hf, h0]; exact FINSEQ_1.seg_zero
  exact hne (Classical.byContradiction fun hne' => by
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 hne'
    obtain ⟨x, y, rfl⟩ := hf.1.1 z hz
    exact not_mem_empty x (hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩))
/-! ### `GOBOARD2:1`–`11` (`Th1`–`Th11`) and `X_axis`/`Y_axis` registrations -/

/-- `GOBOARD2:1` (`Th1`): sufficient condition for `f is s.n.c.`. -/
theorem th1 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (h : ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
      n +ᶜ FUNCT_3.one <ᵉ m → n ∈ RELAT_1.dom f → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f →
      m ∈ RELAT_1.dom f → m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f →
      XBOOLE_0.misses (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n)
        (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m)) :
    TOPREAL1.isSNC f := by
  classical
  intro n m hn hm hlt
  by_cases hnb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · by_cases hmb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m ∧ m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
    · have hn1Nat := NAT_1.add_isNatural hn one_isNat
      have hm1Nat := NAT_1.add_isNatural hm one_isNat
      have hlenNat := FINSEQ_1.len_isNatural hf
      have hn_dom : n ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf]
        exact (FINSEQ_1.th1 hn).mpr ⟨hnb.1, XXREAL_0.th2 (realE (nat_isReal hn)) (realE (nat_isReal hn1Nat)) (realE (nat_isReal hlenNat)) (nat_le_succ hn) hnb.2⟩
      have hn1_dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf]
        exact (FINSEQ_1.th1 hn1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hn)) (realE (nat_isReal hn1Nat)) hnb.1 (nat_le_succ hn), hnb.2⟩
      have hm_dom : m ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf]
        exact (FINSEQ_1.th1 hm).mpr ⟨hmb.1, XXREAL_0.th2 (realE (nat_isReal hm)) (realE (nat_isReal hm1Nat)) (realE (nat_isReal hlenNat)) (nat_le_succ hm) hmb.2⟩
      have hm1_dom : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf]
        exact (FINSEQ_1.th1 hm1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm)) (realE (nat_isReal hm1Nat)) hmb.1 (nat_le_succ hm), hmb.2⟩
      exact h n m hn hm hlt hn_dom hn1_dom hm_dom hm1_dom
    · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hmb]
      exact XBOOLE_1.th65
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb]
    exact XBOOLE_0.misses_symm XBOOLE_1.th65

/-- `GOBOARD2:2` (`Th2`): for unfolded s.n.c. one-to-one `f`, `f/.len f ∈ LSeg(f, i)` forces `i + 1 = len f`. -/
theorem th2 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hunf : TOPREAL1.isUnfolded f) (hsnc : TOPREAL1.isSNC f) (hinj : FUNCT_1.isOneToOne f)
    (hmem : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)
    (hi : i ∈ RELAT_1.dom f) (hi1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f) :
    i +ᶜ FUNCT_3.one = FINSEQ_1.len f := by
  have hiNat := mem_dom_isNat hf.1 hi
  have hi1Nat := NAT_1.add_isNatural hiNat one_isNat
  have hlenNat := FINSEQ_1.len_isNatural hf.1
  have ⟨h1i, _⟩ := (FINSEQ_1.th1 hiNat).mp (FINSEQ_1.def3 hf.1 ▸ hi)
  have ⟨_, hi1_le⟩ := (FINSEQ_1.th1 hi1Nat).mp (FINSEQ_1.def3 hf.1 ▸ hi1)
  rcases nat_lt_or_eq_of_le hi1_le with hlt | heq
  · exfalso
    have hi2_le : (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hi1Nat hlenNat hlt
    have hi2_eq : (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = i +ᶜ CARD_1.num2 := by
      rw [← XCMPLX_1.th1 (realC (nat_isReal hiNat)) (realC one_isReal) (realC one_isReal), one_add_one]

    -- Simpler: len f = m + 1 with m ≥ i + 1
    obtain ⟨m, hmNat, hmeq⟩ := NAT_1.th10 one_isNat hlenNat (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hlenNat)) (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hi1Nat)) h1i (nat_le_succ hiNat)) hi1_le)
    have hm_succ : m +ᶜ FUNCT_3.one = FINSEQ_1.len f := by
      rw [XCMPLX_0.add_comm (realC (nat_isReal hmNat)) (realC one_isReal)]; exact hmeq.symm
    have hi1_le_m : i +ᶜ FUNCT_3.one ≤ᵉ m :=
      le_of_add_le_add_right (nat_isReal hi1Nat) (nat_isReal hmNat) one_isReal (hm_succ.symm ▸ hi2_le)
    have h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hmNat))
        (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hi1Nat)) h1i (nat_le_succ hiNat)) hi1_le_m
    have hmem_m : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m := by
      have h := (TOPREAL1.th21 EUCLID.two_isNatural hf hmNat h1m (by rw [hm_succ]; exact XXREAL_0.le_refl (realE (nat_isReal hlenNat)))).2
      rwa [hm_succ] at h
    rcases nat_lt_or_eq_of_le hi1_le_m with hlt_m | heq_m
    · have hmiss := hsnc i m hiNat hmNat hlt_m
      have hint : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∩ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hmem, hmem_m⟩
      rw [hmiss] at hint; exact not_mem_empty _ hint
    · rw [← heq_m] at hmem_m
      have hunf_i := hunf i hiNat h1i (hi2_eq ▸ hi2_le)
      have hint : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∩ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one) :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hmem, hmem_m⟩
      rw [hunf_i] at hint
      have hfeq : PARTFUN1.apply_at f (FINSEQ_1.len f) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) := (TARSKI.def1 _ _).mp hint
      have hlen_dom : FINSEQ_1.len f ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf.1]
        exact (FINSEQ_1.th1 hlenNat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hlenNat)) (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hi1Nat)) h1i (nat_le_succ hiNat)) hi1_le, XXREAL_0.le_refl (realE (nat_isReal hlenNat))⟩
      have hidx_eq : FINSEQ_1.len f = i +ᶜ FUNCT_3.one := hinj (FINSEQ_1.len f) (i +ᶜ FUNCT_3.one) hlen_dom hi1 hfeq
      exact hlt.2 hidx_eq.symm
  · exact heq

/-- `GOBOARD2:3` (`Th3`): `k ≠ 0 ∧ len f = k + 1 → L~f = L~(f|k) ∪ LSeg(f, k)`. -/
theorem th3 {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hk : ORDINAL1.isNatural k) (hk0 : k ≠ (∅ : TarskiSet.{u}))
    (hlen : FINSEQ_1.len f = k +ᶜ FUNCT_3.one) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f k) ∪
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
  have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := nat_one_le_of_ne_zero hk hk0
  have hk1Nat := NAT_1.add_isNatural hk one_isNat
  have hk_dom : k ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlen]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, nat_le_succ hk⟩
  have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1, hlen]
    exact (FINSEQ_1.th1 hk1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal hk1Nat)) h1k (nat_le_succ hk), XXREAL_0.le_refl (realE (nat_isReal hk1Nat))⟩
  have hcut_eq : FINSEQ_1.cut f (k +ᶜ FUNCT_3.one) = f := by
    unfold FINSEQ_1.cut; rw [← hlen, FINSEQ_1.def3 hf.1]; exact RELAT_1.th68 hf.1.1.1 (fun _ hx => hx)
  have h38 := TOPREAL3.th38 hf hk hk_dom hk1_dom
  rw [hcut_eq] at h38
  rw [h38, TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k (by rw [hlen]; exact XXREAL_0.le_refl (realE (nat_isReal hk1Nat)))]

/-- `GOBOARD2:4` (`Th4`): `1 < k ∧ len f = k + 1 ∧ f is unfolded s.n.c. → L~(f|k) ∩ LSeg(f, k) = {f/.k}`. -/
theorem th4 {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hk : ORDINAL1.isNatural k) (h1k : (FUNCT_3.one : TarskiSet.{u}) <ᵉ k)
    (hlen : FINSEQ_1.len f = k +ᶜ FUNCT_3.one)
    (hunf : TOPREAL1.isUnfolded f) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f k) ∩
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k =
    TARSKI.singleton (PARTFUN1.apply_at f k) := by
  have hcut_fs : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.cut f k) := FINSEQ_1.th18 hf hk
  have hk_le : k ≤ᵉ FINSEQ_1.len f := hlen.symm ▸ nat_le_succ hk
  have hcut_len : FINSEQ_1.len (FINSEQ_1.cut f k) = k := FINSEQ_1.th59 hf.1 hk hk_le
  obtain ⟨m, hmNat, hmeq⟩ := NAT_1.th10 one_isNat hk h1k.1
  have hm_succ : m +ᶜ FUNCT_3.one = k := by
    rw [XCMPLX_0.add_comm (realC (nat_isReal hmNat)) (realC one_isReal)]; exact hmeq.symm
  have hm0 : m ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0, add_zero_c one_isReal] at hmeq; exact h1k.2 hmeq.symm
  have h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := nat_one_le_of_ne_zero hmNat hm0
  have hseg_eq : ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i → i +ᶜ FUNCT_3.one ≤ᵉ k →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f k) i =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i := by
    intro i hi h1i hi1k
    have hi1_len : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE (nat_isReal hk)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hi1k hk_le
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i (hcut_len.symm ▸ hi1k),
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_len]
    have hiS : i ∈ FINSEQ_1.Seg k :=
      (FINSEQ_1.th1 hi).mpr ⟨h1i, XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE (nat_isReal hk)) (nat_le_succ hi) hi1k⟩
    have hi1S : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg k :=
      (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) h1i (nat_le_succ hi), hi1k⟩
    have ha1 : PARTFUN1.apply_at (FINSEQ_1.cut f k) i = PARTFUN1.apply_at f i := FUNCT_1.th49 hf.1.1.2 hiS
    have ha2 : PARTFUN1.apply_at (FINSEQ_1.cut f k) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) := FUNCT_1.th49 hf.1.1.2 hi1S
    rw [ha1, ha2]
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    obtain ⟨hxL, hxS⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨i, hiNat, h1i, hi1_cut, hx_i⟩ := (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hxL
    rw [hcut_len] at hi1_cut
    rw [hseg_eq i hiNat h1i hi1_cut] at hx_i
    rcases nat_lt_or_eq_of_le hi1_cut with hlt | heq
    · exfalso
      have hmiss := hsnc i k hiNat hk hlt
      have hint : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∩ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hx_i, hxS⟩
      rw [hmiss] at hint; exact not_mem_empty x hint
    · have hi2_le : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
        rw [hlen, ← heq, ← XCMPLX_1.th1 (realC (nat_isReal hiNat)) (realC one_isReal) (realC one_isReal), one_add_one]
        exact XXREAL_0.le_refl (realE (nat_isReal (NAT_1.add_isNatural hiNat EUCLID.two_isNatural)))
      have hunf_i := hunf i hiNat h1i hi2_le
      rw [heq] at hunf_i
      have hint : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∩ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hx_i, hxS⟩
      rwa [hunf_i] at hint
  · intro hx
    have hxeq : x = PARTFUN1.apply_at f k := (TARSKI.def1 _ _).mp hx
    subst hxeq
    apply (XBOOLE_0.def4 _ _ _).mpr
    constructor
    · have hm1_cut : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f k) := by rw [hcut_len, hm_succ]; exact XXREAL_0.le_refl (realE (nat_isReal hk))
      have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hcut_fs hmNat h1m hm1_cut).2
      have hkS : k ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hk).mpr ⟨h1k.1, XXREAL_0.le_refl (realE (nat_isReal hk))⟩
      have ha : PARTFUN1.apply_at (FINSEQ_1.cut f k) k = PARTFUN1.apply_at f k := FUNCT_1.th49 hf.1.1.2 hkS
      rw [hm_succ, ha] at hmem
      exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨m, hmNat, h1m, hm1_cut, hmem⟩
    · exact (TOPREAL1.th21 EUCLID.two_isNatural hf hk h1k.1 (by rw [hlen]; exact XXREAL_0.le_refl (realE (nat_isReal (NAT_1.add_isNatural hk one_isNat))))).1

/-- `GOBOARD2:5` (`Th5`): `len f1 < n ∧ n + 1 ≤ len(f1 ^ f2) ∧ m + len f1 = n → LSeg(f1 ^ f2, n) = LSeg(f2, m)`. -/
theorem th5 {f1 f2 n m : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (_hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hlt : FINSEQ_1.len f1 <ᵉ n)
    (hle : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f1 ^ᶠ f2))
    (heq : m +ᶜ FINSEQ_1.len f1 = n) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f1 ^ᶠ f2) n =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f2 m := by
  have hl1Nat := FINSEQ_1.len_isNatural hf1
  have hl2Nat := FINSEQ_1.len_isNatural hf2
  have hm0 : m ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0, zero_add_c (nat_isReal hl1Nat)] at heq; exact hlt.2 heq
  have h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := nat_one_le_of_ne_zero hm hm0
  have h1n : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n := by
    rw [← heq]
    have h := XREAL_1.th7 one_isReal (nat_isReal hm) zero_isReal (nat_isReal hl1Nat) h1m (NAT_1.th2 hl1Nat)
    rwa [add_zero_c one_isReal] at h
  have hcat_len : FINSEQ_1.len (f1 ^ᶠ f2) = FINSEQ_1.len f1 +ᶜ FINSEQ_1.len f2 := FINSEQ_1.th22 hf1 hf2
  have hm1Nat := NAT_1.add_isNatural hm one_isNat
  have hn_eq : n = FINSEQ_1.len f1 +ᶜ m := by
    rw [← heq, XCMPLX_0.add_comm (realC (nat_isReal hm)) (realC (nat_isReal hl1Nat))]
  have hn1_eq : n +ᶜ FUNCT_3.one = FINSEQ_1.len f1 +ᶜ (m +ᶜ FUNCT_3.one) := by
    rw [hn_eq, ← XCMPLX_1.th1 (realC (nat_isReal hl1Nat)) (realC (nat_isReal hm)) (realC one_isReal)]
  have hm1_le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f2 := by
    rw [hcat_len, hn1_eq] at hle
    exact le_of_add_le_add_left (nat_isReal hm1Nat) (nat_isReal hl2Nat) (nat_isReal hl1Nat) hle
  have hm_le : m ≤ᵉ FINSEQ_1.len f2 :=
    XXREAL_0.th2 (realE (nat_isReal hm)) (realE (nat_isReal hm1Nat)) (realE (nat_isReal hl2Nat)) (nat_le_succ hm) hm1_le
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hle,
      TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1m hm1_le]
  have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) n = PARTFUN1.apply_at f2 m := by
    rw [hn_eq]; exact FINSEQ_1.th65 hf1 hf2 hm h1m hm_le
  have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (n +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 (m +ᶜ FUNCT_3.one) := by
    rw [hn1_eq]; exact FINSEQ_1.th65 hf1 hf2 hm1Nat (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm)) (realE (nat_isReal hm1Nat)) h1m (nat_le_succ hm)) hm1_le
  rw [ha1, ha2]

/-- `GOBOARD2:6` (`Th6`): `L~f ⊆ L~(f ^ g)`. -/
theorem th6 {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) := by
  intro x hx
  obtain ⟨i, hiNat, h1i, hi1_le, hxi⟩ := (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hx
  have hi1Nat := NAT_1.add_isNatural hiNat one_isNat
  have hlfNat := FINSEQ_1.len_isNatural hf
  have hlgNat := FINSEQ_1.len_isNatural hg
  have hi_le : i ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hiNat)) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hlfNat)) (nat_le_succ hiNat) hi1_le
  have hlen_le : FINSEQ_1.len f ≤ᵉ FINSEQ_1.len (f ^ᶠ g) := by
    rw [FINSEQ_1.th22 hf hg]
    have h := XREAL_1.th7 (nat_isReal hlfNat) (nat_isReal hlfNat) zero_isReal (nat_isReal hlgNat)
      (XXREAL_0.le_refl (realE (nat_isReal hlfNat))) (NAT_1.th2 hlgNat)
    rwa [add_zero_c (nat_isReal hlfNat)] at h
  have hi1_cat : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f ^ᶠ g) :=
    XXREAL_0.th2 (realE (nat_isReal hi1Nat)) (realE (nat_isReal hlfNat)) (realE (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.concat_isFinSequence hf hg)))) hi1_le hlen_le
  have hseg : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) i =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_cat,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_le]
    have ha1 : PARTFUN1.apply_at (f ^ᶠ g) i = PARTFUN1.apply_at f i := FINSEQ_1.th64 hf hg hiNat h1i hi_le
    have ha2 : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) :=
      FINSEQ_1.th64 hf hg hi1Nat (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat)) (realE (nat_isReal hi1Nat)) h1i (nat_le_succ hiNat)) hi1_le
    rw [ha1, ha2]
  exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨i, hiNat, h1i, hi1_cat, hseg.symm ▸ hxi⟩

/-- `GOBOARD2:7` (`Th7`): `f is s.n.c. → f|i is s.n.c.`. -/
theorem th7 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_1.cut f i) := by
  classical
  have hcut_fs := FINSEQ_1.th15 hf hi
  have hcut_len_le_i : FINSEQ_1.len (FINSEQ_1.cut f i) ≤ᵉ i := by
    rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) with hle | hge
    · rw [FINSEQ_1.th59 hf hi hle]; exact XXREAL_0.le_refl (realE (nat_isReal hi))
    · have hcut_eq : FINSEQ_1.cut f i = f := by
        unfold FINSEQ_1.cut; apply RELAT_1.th68 hf.1.1
        rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hf) hi).mp hge
      rw [hcut_eq]; exact hge
  have hcut_len_le_f : FINSEQ_1.len (FINSEQ_1.cut f i) ≤ᵉ FINSEQ_1.len f := by
    rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) with hle | hge
    · rw [FINSEQ_1.th59 hf hi hle]; exact hle
    · have hcut_eq : FINSEQ_1.cut f i = f := by
        unfold FINSEQ_1.cut; apply RELAT_1.th68 hf.1.1
        rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hf) hi).mp hge
      rw [hcut_eq]; exact XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf)))
  intro n m hn hm hlt
  by_cases hnb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f i)
  · by_cases hmb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m ∧ m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f i)
    · have hseg_eq : ∀ k, ORDINAL1.isNatural k → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k →
          k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f i) →
          TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) k =
          TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
        intro k hk h1k hk1
        have hk1Nat := NAT_1.add_isNatural hk one_isNat
        have hk1_f : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
          XXREAL_0.th2 (realE (nat_isReal hk1Nat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hcut_fs))) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) hk1 hcut_len_le_f
        have hk1_i : k +ᶜ FUNCT_3.one ≤ᵉ i :=
          XXREAL_0.th2 (realE (nat_isReal hk1Nat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hcut_fs))) (realE (nat_isReal hi)) hk1 hcut_len_le_i
        have hkS : k ∈ FINSEQ_1.Seg i :=
          (FINSEQ_1.th1 hk).mpr ⟨h1k, XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1Nat)) (realE (nat_isReal hi)) (nat_le_succ hk) hk1_i⟩
        have hk1S : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg i :=
          (FINSEQ_1.th1 hk1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal hk1Nat)) h1k (nat_le_succ hk), hk1_i⟩
        rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k hk1,
            TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k hk1_f]
        have ha1 : PARTFUN1.apply_at (FINSEQ_1.cut f i) k = PARTFUN1.apply_at f k := FUNCT_1.th49 hf.1.2 hkS
        have ha2 : PARTFUN1.apply_at (FINSEQ_1.cut f i) (k +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one) := FUNCT_1.th49 hf.1.2 hk1S
        rw [ha1, ha2]
      rw [hseg_eq n hn hnb.1 hnb.2, hseg_eq m hm hmb.1 hmb.2]
      exact hsnc n m hn hm hlt
    · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hmb]; exact XBOOLE_1.th65
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb]; exact XBOOLE_0.misses_symm XBOOLE_1.th65

/-- `GOBOARD2:8` (`Th8`): concatenation of special sequences sharing a coordinate at the junction is special. -/
theorem th8 {f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hsp1 : TOPREAL1.isSpecial f1) (hsp2 : TOPREAL1.isSpecial f2)
    (hjunc : EUCLID.coord1 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) = EUCLID.coord1 (PARTFUN1.apply_at f2 FUNCT_3.one) ∨
      EUCLID.coord2 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) = EUCLID.coord2 (PARTFUN1.apply_at f2 FUNCT_3.one)) :
    TOPREAL1.isSpecial (f1 ^ᶠ f2) := by
  intro i hi h1i hi1_le
  rw [FINSEQ_1.th22 hf1 hf2] at hi1_le
  have hi1Nat := NAT_1.add_isNatural hi one_isNat
  have hl1Nat := FINSEQ_1.len_isNatural hf1
  have hl2Nat := FINSEQ_1.len_isNatural hf2
  rcases XXREAL_0.le_connected (realE (nat_isReal hi1Nat)) (realE (nat_isReal hl1Nat)) with hle | hge
  · have hi_le : i ≤ᵉ FINSEQ_1.len f1 := XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hl1Nat)) (nat_le_succ hi) hle
    have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) i = PARTFUN1.apply_at f1 i := FINSEQ_1.th64 hf1 hf2 hi h1i hi_le
    have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f1 (i +ᶜ FUNCT_3.one) :=
      FINSEQ_1.th64 hf1 hf2 hi1Nat (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (nat_le_succ hi)) hle
    rw [ha1, ha2]; exact hsp1 i hi h1i hle
  · rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE (nat_isReal hl1Nat)) with hle_i | hge_i
    · rcases nat_lt_or_eq_of_le hle_i with hlt_i | heq_i
      · have hle1 := nat_add_one_le_of_lt hi hl1Nat hlt_i
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) i = PARTFUN1.apply_at f1 i := FINSEQ_1.th64 hf1 hf2 hi h1i hle_i
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f1 (i +ᶜ FUNCT_3.one) :=
          FINSEQ_1.th64 hf1 hf2 hi1Nat (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) h1i (nat_le_succ hi)) hle1
        rw [ha1, ha2]; exact hsp1 i hi h1i hle1
      · subst heq_i
        have h1_l2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f2 :=
          le_of_add_le_add_left one_isReal (nat_isReal hl2Nat) (nat_isReal hl1Nat) hi1_le
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1) = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) :=
          FINSEQ_1.th64 hf1 hf2 hl1Nat h1i (XXREAL_0.le_refl (realE (nat_isReal hl1Nat)))
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 FUNCT_3.one :=
          FINSEQ_1.th65 hf1 hf2 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1_l2
        rw [ha1, ha2]; exact hjunc
    · rcases nat_lt_or_eq_of_le hge_i with hlt_i | heq_i
      · obtain ⟨t, htNat, hit⟩ := NAT_1.th10 hl1Nat hi hge_i
        have ht0 : t ≠ (∅ : TarskiSet.{u}) := by intro h0; rw [h0, add_zero_c (nat_isReal hl1Nat)] at hit; exact hlt_i.2 hit.symm
        have h1t : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ t := nat_one_le_of_ne_zero htNat ht0
        have ht1Nat := NAT_1.add_isNatural htNat one_isNat
        have hi1_eq : i +ᶜ FUNCT_3.one = FINSEQ_1.len f1 +ᶜ (t +ᶜ FUNCT_3.one) := by
          rw [hit, ← XCMPLX_1.th1 (realC (nat_isReal hl1Nat)) (realC (nat_isReal htNat)) (realC one_isReal)]
        have ht1_le : t +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f2 := by
          rw [hi1_eq] at hi1_le; exact le_of_add_le_add_left (nat_isReal ht1Nat) (nat_isReal hl2Nat) (nat_isReal hl1Nat) hi1_le
        have ht_le : t ≤ᵉ FINSEQ_1.len f2 :=
          XXREAL_0.th2 (realE (nat_isReal htNat)) (realE (nat_isReal ht1Nat)) (realE (nat_isReal hl2Nat)) (nat_le_succ htNat) ht1_le
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) i = PARTFUN1.apply_at f2 t := by rw [hit]; exact FINSEQ_1.th65 hf1 hf2 htNat h1t ht_le
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 (t +ᶜ FUNCT_3.one) := by
          rw [hi1_eq]; exact FINSEQ_1.th65 hf1 hf2 ht1Nat (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal htNat)) (realE (nat_isReal ht1Nat)) h1t (nat_le_succ htNat)) ht1_le
        rw [ha1, ha2]; exact hsp2 t htNat h1t ht1_le
      · subst heq_i
        have h1_l2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f2 :=
          le_of_add_le_add_left one_isReal (nat_isReal hl2Nat) (nat_isReal hl1Nat) hi1_le
        have ha1 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1) = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) :=
          FINSEQ_1.th64 hf1 hf2 hl1Nat h1i (XXREAL_0.le_refl (realE (nat_isReal hl1Nat)))
        have ha2 : PARTFUN1.apply_at (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f2 FUNCT_3.one :=
          FINSEQ_1.th65 hf1 hf2 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1_l2
        rw [ha1, ha2]; exact hjunc

/-- `GOBOARD2:9` (`Th9`): `f ≠ ∅ → X_axis(f) ≠ ∅`. -/
theorem th9 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) :
    GOBOARD1.X_axis f ≠ (∅ : TarskiSet.{u}) := by
  have hX := GOBOARD1.X_axis_spec hf
  have h1len := nonEmpty_len_pos hf.1 hne
  intro h0
  have hlen0 : FINSEQ_1.len (GOBOARD1.X_axis f) = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
  rw [hX.2.1] at hlen0
  rw [hlen0] at h1len
  exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h1len)

/-- `GOBOARD2:10` (`Th10`): `f ≠ ∅ → Y_axis(f) ≠ ∅`. -/
theorem th10 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) :
    GOBOARD1.Y_axis f ≠ (∅ : TarskiSet.{u}) := by
  have hY := GOBOARD1.Y_axis_spec hf
  have h1len := nonEmpty_len_pos hf.1 hne
  intro h0
  have hlen0 : FINSEQ_1.len (GOBOARD1.Y_axis f) = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
  rw [hY.2.1] at hlen0
  rw [hlen0] at h1len
  exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h1len)

/-- Cluster registrations (`GOBOARD2` after `Th10`): `X_axis f` and `Y_axis f` are nonempty for nonempty `f`. -/
theorem X_axis_nonempty {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) : GOBOARD1.X_axis f ≠ (∅ : TarskiSet.{u}) := th9 hf hne

theorem Y_axis_nonempty {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) : GOBOARD1.Y_axis f ≠ (∅ : TarskiSet.{u}) := th10 hf hne

/-- `GOBOARD2:11` (`Th11`): for special `f`, consecutive vertices on a Go-board `G` share a row or column index. -/
theorem th11 {f G : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hG : GOBOARD1.isGoBoard G)
    (hsp : TOPREAL1.isSpecial f) :
    ∀ n, n ∈ RELAT_1.dom f → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f →
      ∀ i j m k, TARSKI.pair i j ∈ MATRIX_1.Indices G → TARSKI.pair m k ∈ MATRIX_1.Indices G →
        PARTFUN1.apply_at f n = MATRIX_1.entry G i j →
        PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) = MATRIX_1.entry G m k →
        i = m ∨ k = j := by
  intro n hn hn1 i j m k hij hmk heq1 heq2
  have hnNat := mem_dom_isNat hf hn
  have ⟨h1n, _⟩ := (FINSEQ_1.th1 hnNat).mp (FINSEQ_1.def3 hf ▸ hn)
  have ⟨_, hn1_le⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hnNat one_isNat)).mp (FINSEQ_1.def3 hf ▸ hn1)
  obtain ⟨hi, hj⟩ := ZFMISC_1.th87.mp hij
  obtain ⟨hm, hk⟩ := ZFMISC_1.th87.mp hmk
  have hsp_n := hsp n hnNat h1n hn1_le
  rw [heq1, heq2] at hsp_n
  rcases hsp_n with hc1 | hc2
  · left
    have hiNat := mem_dom_isNat hG.1.1.1 hi
    have hmNat := mem_dom_isNat hG.1.1.1 hm
    -- Entries of G have equal coord1 iff they lie in the same row!
    have hL_i := MATRIX_1.Line_spec hG.1 hi
    have hL_m := MATRIX_1.Line_spec hG.1 hm
    have hC_j := MATRIX_1.Col_spec hG.1 hj
    have hXi := GOBOARD1.X_axis_spec hL_i.1
    have hXm := GOBOARD1.X_axis_spec hL_m.1
    -- X_axis(Line(G, i)) is constant, so coord1(G*(i, j)) = coord1(G*(i, 1)), and X_axis(Col(G, 1)) is strictly increasing!
    have h1w : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ MATRIX_1.width G :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (mem_Seg_isNat hj))) (realE (nat_isReal (MATRIX_1.width_isNatural G))) ((FINSEQ_1.th1 (mem_Seg_isNat hj)).mp hj).1 ((FINSEQ_1.th1 (mem_Seg_isNat hj)).mp hj).2
    have h1seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width G) :=
      (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1w⟩
    have hC1 := MATRIX_1.Col_spec hG.1 h1seg
    have hXC1 := GOBOARD1.X_axis_spec hC1.1
    have hdom_XC1 : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) = RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hXC1.1.1, hXC1.2.1, hC1.2.1, FINSEQ_1.def3 hG.1.1.1]
    have hc1_i : EUCLID.coord1 (MATRIX_1.entry G i j) = FUNCT_1.apply (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) i := by
      have hdom_Xi : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) = FINSEQ_1.Seg (MATRIX_1.width G) := by
        rw [← FINSEQ_1.def3 hXi.1.1, hXi.2.1, hL_i.2.1]
      have h1 : FUNCT_1.apply (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) j =
          FUNCT_1.apply (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) FUNCT_3.one :=
        (hG.2.2.1 i hi) j FUNCT_3.one (hdom_Xi.symm ▸ hj) (hdom_Xi.symm ▸ h1seg)
      rw [hXi.2.2 j (hdom_Xi.symm ▸ hj), hXi.2.2 FUNCT_3.one (hdom_Xi.symm ▸ h1seg)] at h1
      change EUCLID.coord1 (FUNCT_1.apply _ j) = EUCLID.coord1 (FUNCT_1.apply _ FUNCT_3.one) at h1
      rw [hL_i.2.2.1 j hj, hL_i.2.2.1 FUNCT_3.one h1seg] at h1
      rw [h1, hXC1.2.2 i (hdom_XC1.symm ▸ hi)]; change _ = EUCLID.coord1 (FUNCT_1.apply _ i); rw [hC1.2.2.1 i hi]
    have hc1_m : EUCLID.coord1 (MATRIX_1.entry G m k) = FUNCT_1.apply (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) m := by
      have hdom_Xm : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G m)) = FINSEQ_1.Seg (MATRIX_1.width G) := by
        rw [← FINSEQ_1.def3 hXm.1.1, hXm.2.1, hL_m.2.1]
      have h1 : FUNCT_1.apply (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G m)) k =
          FUNCT_1.apply (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G m)) FUNCT_3.one :=
        (hG.2.2.1 m hm) k FUNCT_3.one (hdom_Xm.symm ▸ hk) (hdom_Xm.symm ▸ h1seg)
      rw [hXm.2.2 k (hdom_Xm.symm ▸ hk), hXm.2.2 FUNCT_3.one (hdom_Xm.symm ▸ h1seg)] at h1
      change EUCLID.coord1 (FUNCT_1.apply _ k) = EUCLID.coord1 (FUNCT_1.apply _ FUNCT_3.one) at h1
      rw [hL_m.2.2.1 k hk, hL_m.2.2.1 FUNCT_3.one h1seg] at h1
      rw [h1, hXC1.2.2 m (hdom_XC1.symm ▸ hm)]; change _ = EUCLID.coord1 (FUNCT_1.apply _ m); rw [hC1.2.2.1 m hm]
    rw [hc1_i, hc1_m] at hc1
    have hinc := hG.2.2.2.2.2 FUNCT_3.one h1seg
    rcases XXREAL_0.le_connected (realE (nat_isReal hiNat)) (realE (nat_isReal hmNat)) with hle | hge
    · rcases nat_lt_or_eq_of_le hle with hlt | heq
      · exfalso; exact (hinc i m (realE (nat_isReal hiNat)) (realE (nat_isReal hmNat)) (hdom_XC1.symm ▸ hi) (hdom_XC1.symm ▸ hm) hlt).2 hc1
      · exact heq
    · rcases nat_lt_or_eq_of_le hge with hlt | heq
      · exfalso; exact (hinc m i (realE (nat_isReal hmNat)) (realE (nat_isReal hiNat)) (hdom_XC1.symm ▸ hm) (hdom_XC1.symm ▸ hi) hlt).2 hc1.symm
      · exact heq.symm
  · right
    have hjNat := mem_Seg_isNat hj
    have hkNat := mem_Seg_isNat hk
    have h1len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len G :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (mem_dom_isNat hG.1.1.1 hi))) (realE (nat_isReal (FINSEQ_1.len_isNatural hG.1.1.1))) ((FINSEQ_1.th1 (mem_dom_isNat hG.1.1.1 hi)).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hi)).1 ((FINSEQ_1.th1 (mem_dom_isNat hG.1.1.1 hi)).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hi)).2
    have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hG.1.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1len⟩
    have hL1 := MATRIX_1.Line_spec hG.1 h1dom
    have hYL1 := GOBOARD1.Y_axis_spec hL1.1
    have hdom_YL1 : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) = FINSEQ_1.Seg (MATRIX_1.width G) := by
      rw [← FINSEQ_1.def3 hYL1.1.1, hYL1.2.1, hL1.2.1]
    have hCj := MATRIX_1.Col_spec hG.1 hj
    have hCk := MATRIX_1.Col_spec hG.1 hk
    have hYCj := GOBOARD1.Y_axis_spec hCj.1
    have hYCk := GOBOARD1.Y_axis_spec hCk.1
    have hc2_j : EUCLID.coord2 (MATRIX_1.entry G i j) = FUNCT_1.apply (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) j := by
      have hdom_YCj : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) = RELAT_1.dom G := by
        rw [← FINSEQ_1.def3 hYCj.1.1, hYCj.2.1, hCj.2.1, FINSEQ_1.def3 hG.1.1.1]
      have h1 : FUNCT_1.apply (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) i =
          FUNCT_1.apply (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) FUNCT_3.one :=
        (hG.2.2.2.1 j hj) i FUNCT_3.one (hdom_YCj.symm ▸ hi) (hdom_YCj.symm ▸ h1dom)
      rw [hYCj.2.2 i (hdom_YCj.symm ▸ hi), hYCj.2.2 FUNCT_3.one (hdom_YCj.symm ▸ h1dom)] at h1
      change EUCLID.coord2 (FUNCT_1.apply _ i) = EUCLID.coord2 (FUNCT_1.apply _ FUNCT_3.one) at h1
      rw [hCj.2.2.1 i hi, hCj.2.2.1 FUNCT_3.one h1dom] at h1
      rw [h1, hYL1.2.2 j (hdom_YL1.symm ▸ hj)]; change _ = EUCLID.coord2 (FUNCT_1.apply _ j); rw [hL1.2.2.1 j hj]
    have hc2_k : EUCLID.coord2 (MATRIX_1.entry G m k) = FUNCT_1.apply (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G FUNCT_3.one)) k := by
      have hdom_YCk : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k)) = RELAT_1.dom G := by
        rw [← FINSEQ_1.def3 hYCk.1.1, hYCk.2.1, hCk.2.1, FINSEQ_1.def3 hG.1.1.1]
      have h1 : FUNCT_1.apply (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k)) m =
          FUNCT_1.apply (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G k)) FUNCT_3.one :=
        (hG.2.2.2.1 k hk) m FUNCT_3.one (hdom_YCk.symm ▸ hm) (hdom_YCk.symm ▸ h1dom)
      rw [hYCk.2.2 m (hdom_YCk.symm ▸ hm), hYCk.2.2 FUNCT_3.one (hdom_YCk.symm ▸ h1dom)] at h1
      change EUCLID.coord2 (FUNCT_1.apply _ m) = EUCLID.coord2 (FUNCT_1.apply _ FUNCT_3.one) at h1
      rw [hCk.2.2.1 m hm, hCk.2.2.1 FUNCT_3.one h1dom] at h1
      rw [h1, hYL1.2.2 k (hdom_YL1.symm ▸ hk)]; change _ = EUCLID.coord2 (FUNCT_1.apply _ k); rw [hL1.2.2.1 k hk]
    rw [hc2_j, hc2_k] at hc2
    have hinc := hG.2.2.2.2.1 FUNCT_3.one h1dom
    rcases XXREAL_0.le_connected (realE (nat_isReal hjNat)) (realE (nat_isReal hkNat)) with hle | hge
    · rcases nat_lt_or_eq_of_le hle with hlt | heq
      · exfalso; exact (hinc j k (realE (nat_isReal hjNat)) (realE (nat_isReal hkNat)) (hdom_YL1.symm ▸ hj) (hdom_YL1.symm ▸ hk) hlt).2 hc2
      · exact heq.symm
    · rcases nat_lt_or_eq_of_le hge with hlt | heq
      · exfalso; exact (hinc k j (realE (nat_isReal hkNat)) (realE (nat_isReal hjNat)) (hdom_YL1.symm ▸ hk) (hdom_YL1.symm ▸ hj) hlt).2 hc2.symm
      · exact heq



private theorem goBoard_entry_mem {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hij : TARSKI.pair i j ∈ MATRIX_1.Indices G) :
    MATRIX_1.entry G i j ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
  MATRIX_1.entry_mem hG.1 hij

private theorem goBoard_row_props {G i j1 j2 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hi : i ∈ RELAT_1.dom G)
    (hj1 : j1 ∈ FINSEQ_1.Seg (MATRIX_1.width G)) (hj2 : j2 ∈ FINSEQ_1.Seg (MATRIX_1.width G)) :
    EUCLID.coord1 (MATRIX_1.entry G i j1) = EUCLID.coord1 (MATRIX_1.entry G i j2) ∧
    (j1 <ᵉ j2 → EUCLID.coord2 (MATRIX_1.entry G i j1) <ᵉ EUCLID.coord2 (MATRIX_1.entry G i j2)) := by
  have hL := MATRIX_1.Line_spec hG.1 hi
  have hX := GOBOARD1.X_axis_spec hL.1
  have hY := GOBOARD1.Y_axis_spec hL.1
  have hdomX : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) = FINSEQ_1.Seg (MATRIX_1.width G) := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hL.2.1]
  have hdomY : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier G i)) = FINSEQ_1.Seg (MATRIX_1.width G) := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hL.2.1]
  constructor
  · have h1 := (hG.2.2.1 i hi) j1 j2 (hdomX.symm ▸ hj1) (hdomX.symm ▸ hj2)
    rw [hX.2.2 j1 (hdomX.symm ▸ hj1), hX.2.2 j2 (hdomX.symm ▸ hj2)] at h1
    change EUCLID.coord1 (FUNCT_1.apply _ j1) = EUCLID.coord1 (FUNCT_1.apply _ j2) at h1
    rwa [hL.2.2.1 j1 hj1, hL.2.2.1 j2 hj2] at h1
  · intro hlt
    have hj1Nat := mem_Seg_isNat hj1
    have hj2Nat := mem_Seg_isNat hj2
    have h1 := (hG.2.2.2.2.1 i hi) j1 j2 (realE (nat_isReal hj1Nat)) (realE (nat_isReal hj2Nat))
      (hdomY.symm ▸ hj1) (hdomY.symm ▸ hj2) hlt
    rw [hY.2.2 j1 (hdomY.symm ▸ hj1), hY.2.2 j2 (hdomY.symm ▸ hj2)] at h1
    change EUCLID.coord2 (FUNCT_1.apply _ j1) <ᵉ EUCLID.coord2 (FUNCT_1.apply _ j2) at h1
    rwa [hL.2.2.1 j1 hj1, hL.2.2.1 j2 hj2] at h1

private theorem goBoard_col_props {G j i1 i2 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hj : j ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hi1 : i1 ∈ RELAT_1.dom G) (hi2 : i2 ∈ RELAT_1.dom G) :
    EUCLID.coord2 (MATRIX_1.entry G i1 j) = EUCLID.coord2 (MATRIX_1.entry G i2 j) ∧
    (i1 <ᵉ i2 → EUCLID.coord1 (MATRIX_1.entry G i1 j) <ᵉ EUCLID.coord1 (MATRIX_1.entry G i2 j)) := by
  have hC := MATRIX_1.Col_spec hG.1 hj
  have hX := GOBOARD1.X_axis_spec hC.1
  have hY := GOBOARD1.Y_axis_spec hC.1
  have hdomX : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) = RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]
  have hdomY : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier G j)) = RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]
  constructor
  · have h1 := (hG.2.2.2.1 j hj) i1 i2 (hdomY.symm ▸ hi1) (hdomY.symm ▸ hi2)
    rw [hY.2.2 i1 (hdomY.symm ▸ hi1), hY.2.2 i2 (hdomY.symm ▸ hi2)] at h1
    change EUCLID.coord2 (FUNCT_1.apply _ i1) = EUCLID.coord2 (FUNCT_1.apply _ i2) at h1
    rwa [hC.2.2.1 i1 hi1, hC.2.2.1 i2 hi2] at h1
  · intro hlt
    have hi1Nat := mem_dom_isNat hG.1.1.1 hi1
    have hi2Nat := mem_dom_isNat hG.1.1.1 hi2
    have h1 := (hG.2.2.2.2.2 j hj) i1 i2 (realE (nat_isReal hi1Nat)) (realE (nat_isReal hi2Nat))
      (hdomX.symm ▸ hi1) (hdomX.symm ▸ hi2) hlt
    rw [hX.2.2 i1 (hdomX.symm ▸ hi1), hX.2.2 i2 (hdomX.symm ▸ hi2)] at h1
    change EUCLID.coord1 (FUNCT_1.apply _ i1) <ᵉ EUCLID.coord1 (FUNCT_1.apply _ i2) at h1
    rwa [hC.2.2.1 i1 hi1, hC.2.2.1 i2 hi2] at h1

private theorem LSeg2_symm_local {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p q = TOPREAL1.LSeg2 q p := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hsmul : ∀ r u, XREAL_0.isReal r → u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
    intro r u hr hu
    obtain ⟨x, y, hx, hy, rfl⟩ := EUCLID.th51 hu
    rw [EUCLID.th58 hr hx hy]
    exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.mul_isReal hr hx) (XREAL_0.mul_isReal hr hy)
  have hsub : ∀ u v, u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      TOPREAL1.LSeg2 u v ⊆ TOPREAL1.LSeg2 v u := by
    intro u v hu hv x hx
    obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) hu hv).mp hx
    have h1rR := XREAL_0.sub_isReal one_isReal hrR
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hrR one_isReal hr1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hrR one_isReal hr0
    refine (RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) hv hu).mpr ⟨FUNCT_3.one -ᶜ r, h1rR, h1r0, h1r1, ?_⟩
    rw [XCMPLX_1.th18 (realC one_isReal) (realC hrR)]
    exact hV.2.1 _ _ ((SUBSET_1.def1 _ _).mpr (Or.inr ⟨fun h => h ⟨_, hu⟩, hsmul _ _ h1rR hu⟩)) ((SUBSET_1.def1 _ _).mpr (Or.inr ⟨fun h => h ⟨_, hu⟩, hsmul _ _ hrR hv⟩))
  exact TARSKI.extensionality (fun x => ⟨fun h => hsub p q hp hq x h, fun h => hsub q p hq hp x h⟩)

private theorem LSeg2_split_row {G i a b c : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hi : i ∈ RELAT_1.dom G)
    (ha : a ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hb : b ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hc : c ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hord : (a ≤ᵉ b ∧ b ≤ᵉ c) ∨ (c ≤ᵉ b ∧ b ≤ᵉ a)) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G i a) (MATRIX_1.entry G i c) =
      TOPREAL1.LSeg2 (MATRIX_1.entry G i a) (MATRIX_1.entry G i b) ∪
      TOPREAL1.LSeg2 (MATRIX_1.entry G i b) (MATRIX_1.entry G i c) := by
  have hpa := goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, ha⟩)
  have hpb := goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hb⟩)
  have hpc := goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hc⟩)
  have hmono : ∀ u v, u ∈ FINSEQ_1.Seg (MATRIX_1.width G) → v ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
      u ≤ᵉ v → EUCLID.coord2 (MATRIX_1.entry G i u) ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G i v) := by
    intro u v hu hv huv
    rcases nat_lt_or_eq_of_le huv with hlt | rfl
    · exact ((goBoard_row_props hG hi hu hv).2 hlt).1
    · exact XXREAL_0.le_refl (realE (coord2_isReal (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hu⟩))))
  have hpin : MATRIX_1.entry G i b ∈ TOPREAL1.LSeg2 (MATRIX_1.entry G i a) (MATRIX_1.entry G i c) := by
    rcases hord with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
    · have hya := coord2_isReal hpa; have hyc := coord2_isReal hpc; have hxa := coord1_isReal hpa
      have hac : EUCLID.coord2 (MATRIX_1.entry G i a) ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G i c) :=
        XXREAL_0.th2 (realE hya) (realE (coord2_isReal hpb)) (realE hyc) (hmono a b ha hb hab) (hmono b c hb hc hbc)
      have h9 := TOPREAL3.th9 hxa hya hyc hac
      have heq1 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G i a)) (EUCLID.coord2 (MATRIX_1.entry G i a)) = MATRIX_1.entry G i a := (EUCLID.th53 hpa).symm
      have heq2 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G i a)) (EUCLID.coord2 (MATRIX_1.entry G i c)) = MATRIX_1.entry G i c := by
        rw [(goBoard_row_props hG hi ha hc).1]; exact (EUCLID.th53 hpc).symm
      rw [heq1, heq2] at h9
      rw [← h9]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpb, (goBoard_row_props hG hi ha hb).1.symm, hmono a b ha hb hab, hmono b c hb hc hbc⟩
    · rw [LSeg2_symm_local hpa hpc]
      have hya := coord2_isReal hpa; have hyc := coord2_isReal hpc; have hxc := coord1_isReal hpc
      have hca : EUCLID.coord2 (MATRIX_1.entry G i c) ≤ᵉ EUCLID.coord2 (MATRIX_1.entry G i a) :=
        XXREAL_0.th2 (realE hyc) (realE (coord2_isReal hpb)) (realE hya) (hmono c b hc hb hcb) (hmono b a hb ha hba)
      have h9 := TOPREAL3.th9 hxc hyc hya hca
      have heq1 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G i c)) (EUCLID.coord2 (MATRIX_1.entry G i c)) = MATRIX_1.entry G i c := (EUCLID.th53 hpc).symm
      have heq2 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G i c)) (EUCLID.coord2 (MATRIX_1.entry G i a)) = MATRIX_1.entry G i a := by
        rw [(goBoard_row_props hG hi hc ha).1]; exact (EUCLID.th53 hpa).symm
      rw [heq1, heq2] at h9
      rw [← h9]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpb, (goBoard_row_props hG hi hc hb).1.symm, hmono c b hc hb hcb, hmono b a hb ha hba⟩
  exact TOPREAL1.th5 EUCLID.two_isNatural hpb hpa hpc hpin

private theorem LSeg2_split_col {G j a b c : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hj : j ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (ha : a ∈ RELAT_1.dom G) (hb : b ∈ RELAT_1.dom G) (hc : c ∈ RELAT_1.dom G)
    (hord : (a ≤ᵉ b ∧ b ≤ᵉ c) ∨ (c ≤ᵉ b ∧ b ≤ᵉ a)) :
    TOPREAL1.LSeg2 (MATRIX_1.entry G a j) (MATRIX_1.entry G c j) =
      TOPREAL1.LSeg2 (MATRIX_1.entry G a j) (MATRIX_1.entry G b j) ∪
      TOPREAL1.LSeg2 (MATRIX_1.entry G b j) (MATRIX_1.entry G c j) := by
  have hpa := goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨ha, hj⟩)
  have hpb := goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hb, hj⟩)
  have hpc := goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hc, hj⟩)
  have hmono : ∀ u v, u ∈ RELAT_1.dom G → v ∈ RELAT_1.dom G →
      u ≤ᵉ v → EUCLID.coord1 (MATRIX_1.entry G u j) ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G v j) := by
    intro u v hu hv huv
    rcases nat_lt_or_eq_of_le huv with hlt | rfl
    · exact ((goBoard_col_props hG hj hu hv).2 hlt).1
    · exact XXREAL_0.le_refl (realE (coord1_isReal (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hu, hj⟩))))
  have hpin : MATRIX_1.entry G b j ∈ TOPREAL1.LSeg2 (MATRIX_1.entry G a j) (MATRIX_1.entry G c j) := by
    rcases hord with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
    · have hxa := coord1_isReal hpa; have hxc := coord1_isReal hpc; have hya := coord2_isReal hpa
      have hac : EUCLID.coord1 (MATRIX_1.entry G a j) ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G c j) :=
        XXREAL_0.th2 (realE hxa) (realE (coord1_isReal hpb)) (realE hxc) (hmono a b ha hb hab) (hmono b c hb hc hbc)
      have h10 := TOPREAL3.th10 hya hxa hxc hac
      have heq1 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G a j)) (EUCLID.coord2 (MATRIX_1.entry G a j)) = MATRIX_1.entry G a j := (EUCLID.th53 hpa).symm
      have heq2 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G c j)) (EUCLID.coord2 (MATRIX_1.entry G a j)) = MATRIX_1.entry G c j := by
        rw [(goBoard_col_props hG hj ha hc).1]; exact (EUCLID.th53 hpc).symm
      rw [heq1, heq2] at h10
      rw [← h10]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpb, (goBoard_col_props hG hj ha hb).1.symm, hmono a b ha hb hab, hmono b c hb hc hbc⟩
    · rw [LSeg2_symm_local hpa hpc]
      have hxa := coord1_isReal hpa; have hxc := coord1_isReal hpc; have hyc := coord2_isReal hpc
      have hca : EUCLID.coord1 (MATRIX_1.entry G c j) ≤ᵉ EUCLID.coord1 (MATRIX_1.entry G a j) :=
        XXREAL_0.th2 (realE hxc) (realE (coord1_isReal hpb)) (realE hxa) (hmono c b hc hb hcb) (hmono b a hb ha hba)
      have h10 := TOPREAL3.th10 hyc hxc hxa hca
      have heq1 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G c j)) (EUCLID.coord2 (MATRIX_1.entry G c j)) = MATRIX_1.entry G c j := (EUCLID.th53 hpc).symm
      have heq2 : EUCLID.point2 (EUCLID.coord1 (MATRIX_1.entry G a j)) (EUCLID.coord2 (MATRIX_1.entry G c j)) = MATRIX_1.entry G a j := by
        rw [(goBoard_col_props hG hj hc ha).1]; exact (EUCLID.th53 hpa).symm
      rw [heq1, heq2] at h10
      rw [← h10]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpb, (goBoard_col_props hG hj hc hb).1.symm, hmono c b hc hb hcb, hmono b a hb ha hba⟩
  exact TOPREAL1.th5 EUCLID.two_isNatural hpb hpa hpc hpin

private theorem append_point_props {g p : TarskiSet.{u}}
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g)
    (h1g : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    let g' := g ^ᶠ FINSEQ_1.singletonSeq p
    FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
    FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ FUNCT_3.one ∧
    PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
    PARTFUN1.apply_at g' (FINSEQ_1.len g') = p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
      TOPREAL1.LSeg2 (PARTFUN1.apply_at g (FINSEQ_1.len g)) p := by
  have hs_fs := FINSEQ_1.singletonSeq_isFinSequence p
  have hs_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.singletonSeq p) := by
    refine ⟨hs_fs, fun y hy => ?_⟩
    obtain ⟨k, hk, hky⟩ := (FUNCT_1.def3 hs_fs.1.2).mp hy
    rw [(FINSEQ_1.def8 p).1, FINSEQ_1.th2.1] at hk
    have hk1 : k = FUNCT_3.one := (TARSKI.def1 _ _).mp hk
    rw [hky, hk1, (FINSEQ_1.def8 p).2]; exact hp
  have hs_len : FINSEQ_1.len (FINSEQ_1.singletonSeq p) = FUNCT_3.one := by
    have := (FINSEQ_1.def8 p).1
    rw [← FINSEQ_1.def3 hs_fs] at this
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hs_fs) one_isNat this
  have hlgNat := FINSEQ_1.len_isNatural hg.1
  have hg'_fs := FINSEQ_1.concat_isFinSequence hg.1 hs_fs
  have hcat := FINSEQ_1.def7 hg.1 hs_fs
  have hg'_len : FINSEQ_1.len (g ^ᶠ FINSEQ_1.singletonSeq p) = FINSEQ_1.len g +ᶜ FUNCT_3.one := by
    have hdom := hcat.1
    rw [← FINSEQ_1.def3 hg'_fs, hs_len] at hdom
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg'_fs) (NAT_1.add_isNatural hlgNat one_isNat) hdom
  have hg'_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (g ^ᶠ FINSEQ_1.singletonSeq p) := by
    refine ⟨hg'_fs, fun y hy => ?_⟩
    obtain ⟨k, hk, hky⟩ := (FUNCT_1.def3 hg'_fs.1.2).mp hy
    have hkNat := mem_dom_isNat hg'_fs hk
    rw [← FINSEQ_1.def3 hg'_fs, hg'_len] at hk
    have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkNat).mp hk
    by_cases hkg : k ≤ᵉ FINSEQ_1.len g
    · have hkdom : k ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg.1]; exact (FINSEQ_1.th1 hkNat).mpr ⟨h1k, hkg⟩
      rw [hky, hcat.2.1 k hkdom]; exact hg.2 _ ((FUNCT_1.def3 hg.1.1.2).mpr ⟨k, hkdom, rfl⟩)
    · have hlt : FINSEQ_1.len g <ᵉ k := by
        rcases XXREAL_0.le_connected (realE (nat_isReal hkNat)) (realE (nat_isReal hlgNat)) with h | h
        · exact False.elim (hkg h)
        · exact ⟨h, fun heq => hkg (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hlgNat)))⟩
      have hge := nat_add_one_le_of_lt hlgNat hkNat hlt
      have hkeq : k = FINSEQ_1.len g +ᶜ FUNCT_3.one :=
        XXREAL_0.th1 (realE (nat_isReal hkNat)) (realE (nat_isReal (NAT_1.add_isNatural hlgNat one_isNat))) hkle hge
      have h1s : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.singletonSeq p) := by
        rw [(FINSEQ_1.def8 p).1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.le_refl (realE one_isReal)⟩
      rw [hky, hkeq, hcat.2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 p).2]; exact hp
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom g := by
    rw [← FINSEQ_1.def3 hg.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1g⟩
  have hlgdom : FINSEQ_1.len g ∈ RELAT_1.dom g := by
    rw [← FINSEQ_1.def3 hg.1]; exact (FINSEQ_1.th1 hlgNat).mpr ⟨h1g, XXREAL_0.le_refl (realE (nat_isReal hlgNat))⟩
  have h1s : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.singletonSeq p) := by
    rw [(FINSEQ_1.def8 p).1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.le_refl (realE one_isReal)⟩
  have hlg_dom' : FINSEQ_1.len g ∈ RELAT_1.dom (g ^ᶠ FINSEQ_1.singletonSeq p) := by
    rw [← FINSEQ_1.def3 hg'_fs, hg'_len]
    exact (FINSEQ_1.th1 hlgNat).mpr ⟨h1g, nat_le_succ hlgNat⟩
  have hlg1_dom' : FINSEQ_1.len g +ᶜ FUNCT_3.one ∈ RELAT_1.dom (g ^ᶠ FINSEQ_1.singletonSeq p) := by
    rw [← FINSEQ_1.def3 hg'_fs, hg'_len]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hlgNat one_isNat)).mpr
      ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hlgNat)) (realE (nat_isReal (NAT_1.add_isNatural hlgNat one_isNat))) h1g (nat_le_succ hlgNat),
       XXREAL_0.le_refl (realE (nat_isReal (NAT_1.add_isNatural hlgNat one_isNat)))⟩
  have hcut1 : FINSEQ_1.cut (g ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len g +ᶜ FUNCT_3.one) = g ^ᶠ FINSEQ_1.singletonSeq p := by
    rw [← hg'_len]
    exact FINSEQ_1.th58 hg'_fs (FINSEQ_1.len_isNatural hg'_fs) (XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hg'_fs))))
  have hcut0 : FINSEQ_1.cut (g ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len g) = g := by
    have hcf := FINSEQ_1.cut_isFinSequence hg'_fs hlgNat
    have hclen := FINSEQ_1.th59 hg'_fs hlgNat (nat_le_succ hlgNat |> fun h => hg'_len.symm ▸ h)
    have hcdom : RELAT_1.dom (FINSEQ_1.cut (g ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len g)) = RELAT_1.dom g := by
      rw [← FINSEQ_1.def3 hcf, hclen, FINSEQ_1.def3 hg.1]
    apply FUNCT_1.th2 hcf.1 hg.1.1 hcdom
    intro k hk
    have hk_g : k ∈ RELAT_1.dom g := hcdom ▸ hk
    have hk_seg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len g) := FINSEQ_1.def3 hg.1 ▸ hk_g
    rw [FINSEQ_1.cut, FUNCT_1.th49 hg'_fs.1.2 hk_seg, hcat.2.1 k hk_g]
  refine ⟨hg'_of, hg'_len, hcat.2.1 FUNCT_3.one h1dom, ?_, ?_⟩
  · change FUNCT_1.apply (g ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len (g ^ᶠ FINSEQ_1.singletonSeq p)) = p
    rw [hg'_len, hcat.2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 p).2]
  · have h38 := TOPREAL3.th38 hg'_of hlgNat hlg_dom' hlg1_dom'
    rw [hcut1, hcut0] at h38
    change TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (g ^ᶠ FINSEQ_1.singletonSeq p) =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
      TOPREAL1.LSeg2 (FUNCT_1.apply (g ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len g))
        (FUNCT_1.apply (g ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len g +ᶜ FUNCT_3.one)) at h38
    rw [hcat.2.1 (FINSEQ_1.len g) hlgdom, hcat.2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 p).2] at h38
    exact h38

private theorem abs_sub_self_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    COMPLEX1.abs (a -ᶜ a) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_1.th14 (realC ha)]; exact COMPLEX1.th44

private theorem abs_sub_succ_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    COMPLEX1.abs (a -ᶜ (a +ᶜ FUNCT_3.one)) = FUNCT_3.one ∧
    COMPLEX1.abs ((a +ᶜ FUNCT_3.one) -ᶜ a) = FUNCT_3.one := by
  have h1 : (a +ᶜ FUNCT_3.one) -ᶜ a = FUNCT_3.one := by
    rw [XCMPLX_0.add_comm (realC ha) (realC one_isReal)]
    exact (XCMPLX_1.th26 (realC one_isReal) (realC ha)).symm
  have h2 : a -ᶜ (a +ᶜ FUNCT_3.one) = XCMPLX_0.neg FUNCT_3.one := by
    rw [← XCMPLX_1.th142 (realC (XREAL_0.add_isReal ha one_isReal)) (realC ha), h1]
  constructor
  · rw [h2]; exact (COMPLEX1.th52 (realC one_isReal)).trans (COMPLEX1.th43 one_isReal zero_lt_one.1)
  · rw [h1]; exact COMPLEX1.th43 one_isReal zero_lt_one.1

private theorem append_point_isSequenceOn {G g i1 i2 j1 j2 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g)
    (hseq : GOBOARD1.isSequenceOn g G)
    (h1g : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g)
    (hi : TARSKI.pair i1 i2 ∈ MATRIX_1.Indices G)
    (hj : TARSKI.pair j1 j2 ∈ MATRIX_1.Indices G)
    (hlast : PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i1 i2)
    (hdist : COMPLEX1.abs (i1 -ᶜ j1) +ᶜ COMPLEX1.abs (i2 -ᶜ j2) = FUNCT_3.one) :
    GOBOARD1.isSequenceOn (g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G j1 j2)) G := by
  have hp := goBoard_entry_mem hG hj
  have hprops := append_point_props hg h1g hp
  have hs_fs := FINSEQ_1.singletonSeq_isFinSequence (MATRIX_1.entry G j1 j2)
  have hcat := FINSEQ_1.def7 hg.1 hs_fs
  have hlgNat := FINSEQ_1.len_isNatural hg.1
  have hg'_fs := hprops.1.1
  have h1s : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (MATRIX_1.entry G j1 j2)) := by
    rw [(FINSEQ_1.def8 _).1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.le_refl (realE one_isReal)⟩
  constructor
  · intro n hn
    have hnNat := mem_dom_isNat hg'_fs hn
    rw [← FINSEQ_1.def3 hg'_fs, hprops.2.1] at hn
    have ⟨h1n, hnle⟩ := (FINSEQ_1.th1 hnNat).mp hn
    by_cases hng : n ≤ᵉ FINSEQ_1.len g
    · have hndom : n ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg.1]; exact (FINSEQ_1.th1 hnNat).mpr ⟨h1n, hng⟩
      obtain ⟨a, b, hab, heq⟩ := hseq.1 n hndom
      refine ⟨a, b, hab, ?_⟩
      change FUNCT_1.apply (g ^ᶠ _) n = _
      rw [hcat.2.1 n hndom]; exact heq
    · have hlt : FINSEQ_1.len g <ᵉ n := by
        rcases XXREAL_0.le_connected (realE (nat_isReal hnNat)) (realE (nat_isReal hlgNat)) with h | h
        · exact False.elim (hng h)
        · exact ⟨h, fun heq => hng (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hlgNat)))⟩
      have hneq : n = FINSEQ_1.len g +ᶜ FUNCT_3.one :=
        XXREAL_0.th1 (realE (nat_isReal hnNat)) (realE (nat_isReal (NAT_1.add_isNatural hlgNat one_isNat))) hnle (nat_add_one_le_of_lt hlgNat hnNat hlt)
      refine ⟨j1, j2, hj, ?_⟩
      change FUNCT_1.apply (g ^ᶠ _) n = _
      rw [hneq, hcat.2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 _).2]
  · intro n hn hn1 a1 a2 b1 b2 ha hb heq1 heq2
    have hnNat := mem_dom_isNat hg'_fs hn
    have hn1Nat := NAT_1.add_isNatural hnNat one_isNat
    rw [← FINSEQ_1.def3 hg'_fs, hprops.2.1] at hn hn1
    have ⟨h1n, _⟩ := (FINSEQ_1.th1 hnNat).mp hn
    have ⟨h1n1, hn1le⟩ := (FINSEQ_1.th1 hn1Nat).mp hn1
    by_cases hn1g : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g
    · have hndom : n ∈ RELAT_1.dom g := by
        rw [← FINSEQ_1.def3 hg.1]
        exact (FINSEQ_1.th1 hnNat).mpr ⟨h1n, XXREAL_0.th2 (realE (nat_isReal hnNat)) (realE (nat_isReal hn1Nat)) (realE (nat_isReal hlgNat)) (nat_le_succ hnNat) hn1g⟩
      have hn1dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom g := by
        rw [← FINSEQ_1.def3 hg.1]; exact (FINSEQ_1.th1 hn1Nat).mpr ⟨h1n1, hn1g⟩
      change FUNCT_1.apply (g ^ᶠ _) n = _ at heq1
      change FUNCT_1.apply (g ^ᶠ _) (n +ᶜ FUNCT_3.one) = _ at heq2
      rw [hcat.2.1 n hndom] at heq1
      rw [hcat.2.1 (n +ᶜ FUNCT_3.one) hn1dom] at heq2
      exact hseq.2 n hndom hn1dom a1 a2 b1 b2 ha hb heq1 heq2
    · have hlt : FINSEQ_1.len g <ᵉ n +ᶜ FUNCT_3.one := by
        rcases XXREAL_0.le_connected (realE (nat_isReal hn1Nat)) (realE (nat_isReal hlgNat)) with h | h
        · exact False.elim (hn1g h)
        · exact ⟨h, fun heq => hn1g (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hlgNat)))⟩
      have hn1eq : n +ᶜ FUNCT_3.one = FINSEQ_1.len g +ᶜ FUNCT_3.one :=
        XXREAL_0.th1 (realE (nat_isReal hn1Nat)) (realE (nat_isReal (NAT_1.add_isNatural hlgNat one_isNat))) hn1le (nat_add_one_le_of_lt hlgNat hn1Nat hlt)
      have hneq : n = FINSEQ_1.len g :=
        XCMPLX_1.th2 (realC (nat_isReal hnNat)) (realC (nat_isReal hlgNat)) (realC one_isReal) hn1eq
      have hlgdom : FINSEQ_1.len g ∈ RELAT_1.dom g := by
        rw [← FINSEQ_1.def3 hg.1]; exact (FINSEQ_1.th1 hlgNat).mpr ⟨h1g, XXREAL_0.le_refl (realE (nat_isReal hlgNat))⟩
      change FUNCT_1.apply (g ^ᶠ _) n = _ at heq1
      change FUNCT_1.apply (g ^ᶠ _) (n +ᶜ FUNCT_3.one) = _ at heq2
      rw [hneq, hcat.2.1 (FINSEQ_1.len g) hlgdom] at heq1
      rw [hn1eq, hcat.2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 _).2] at heq2
      have hlast' : FUNCT_1.apply g (FINSEQ_1.len g) = MATRIX_1.entry G i1 i2 := hlast
      have ⟨ha1, ha2⟩ := GOBOARD1.th5 hG rfl (hlast'.symm.trans heq1) hi ha
      have ⟨hb1, hb2⟩ := GOBOARD1.th5 hG rfl heq2 hj hb
      rw [← ha1, ← ha2, ← hb1, ← hb2]; exact hdist

private theorem le_add_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) : a ≤ᵉ a +ᶜ b := by
  rw [XCMPLX_0.add_comm (realC (nat_isReal ha)) (realC (nat_isReal hb))]
  exact XREAL_1.th31 (nat_isReal hb) (nat_isReal ha) (NAT_1.th2 hb)

private theorem extend_row_up {G i j0 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hi : i ∈ RELAT_1.dom G)
    (hj0 : j0 ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    {d : TarskiSet.{u}} (hd : ORDINAL1.isNatural d) :
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i j0 →
      j0 +ᶜ (d +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i (j0 +ᶜ (d +ᶜ FUNCT_3.one)) ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G i j0) (MATRIX_1.entry G i (j0 +ᶜ (d +ᶜ FUNCT_3.one))) := by
  have hiNat := mem_dom_isNat hG.1.1.1 hi
  have hj0Nat := mem_Seg_isNat hj0
  have hP := NAT_1.sch_Ind (P := fun d =>
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i j0 →
      j0 +ᶜ (d +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i (j0 +ᶜ (d +ᶜ FUNCT_3.one)) ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G i j0) (MATRIX_1.entry G i (j0 +ᶜ (d +ᶜ FUNCT_3.one))))
  apply hP ?_ ?_ d hd
  · intro g hg hseq h1g hlast hj1
    rw [zero_add_c one_isReal] at hj1 ⊢
    have hdist : COMPLEX1.abs (i -ᶜ i) +ᶜ COMPLEX1.abs (j0 -ᶜ (j0 +ᶜ FUNCT_3.one)) = FUNCT_3.one := by
      rw [abs_sub_self_c (nat_isReal hiNat), (abs_sub_succ_c (nat_isReal hj0Nat)).1, zero_add_c one_isReal]
    have hpr := append_point_props hg h1g (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hj1⟩))
    have hsq := append_point_isSequenceOn hG hg hseq h1g (ZFMISC_1.th87.mpr ⟨hi, hj0⟩) (ZFMISC_1.th87.mpr ⟨hi, hj1⟩) hlast hdist
    refine ⟨g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G i (j0 +ᶜ FUNCT_3.one)), hpr.1, hsq, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, ?_⟩
    rw [hpr.2.2.2.2, hlast]
  · intro k hk ih g hg hseq h1g hlast hjk2
    have hk1Nat := NAT_1.add_isNatural hk one_isNat
    have hmidNat := NAT_1.add_isNatural hj0Nat hk1Nat
    have hmid_eq : j0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = (j0 +ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th1 (realC (nat_isReal hj0Nat)) (realC (nat_isReal hk1Nat)) (realC one_isReal)]
    have hmid_le : j0 +ᶜ (k +ᶜ FUNCT_3.one) ≤ᵉ j0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
      rw [hmid_eq]; exact nat_le_succ hmidNat
    have h1_le_j0 := ((FINSEQ_1.th1 hj0Nat).mp hj0).1
    have hj0_le_mid : j0 ≤ᵉ j0 +ᶜ (k +ᶜ FUNCT_3.one) :=
      le_add_nat hj0Nat hk1Nat
    have hmid_seg : j0 +ᶜ (k +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
      have ⟨_, hle_w⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hj0Nat (NAT_1.add_isNatural hk1Nat one_isNat))).mp hjk2
      exact (FINSEQ_1.th1 hmidNat).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj0Nat)) (realE (nat_isReal hmidNat)) h1_le_j0 hj0_le_mid,
         XXREAL_0.th2 (realE (nat_isReal hmidNat)) (realE (nat_isReal (NAT_1.add_isNatural hmidNat one_isNat)))
           (realE (nat_isReal (MATRIX_1.width_isNatural G))) (hmid_eq ▸ hmid_le) (hmid_eq ▸ hle_w)⟩
    obtain ⟨g1, hg1, hseq1, hlen1, hf1, hlast1, hL1⟩ := ih g hg hseq h1g hlast hmid_seg
    have h1g1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g1 := by
      rw [hlen1]
      exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hg.1)))
        (realE (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hg.1) hk1Nat))) h1g
        (le_add_nat (FINSEQ_1.len_isNatural hg.1) hk1Nat)
    have hdist : COMPLEX1.abs (i -ᶜ i) +ᶜ COMPLEX1.abs ((j0 +ᶜ (k +ᶜ FUNCT_3.one)) -ᶜ (j0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one))) = FUNCT_3.one := by
      rw [hmid_eq, abs_sub_self_c (nat_isReal hiNat), (abs_sub_succ_c (nat_isReal hmidNat)).1, zero_add_c one_isReal]
    have hpr := append_point_props hg1 h1g1 (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hjk2⟩))
    have hsq := append_point_isSequenceOn hG hg1 hseq1 h1g1 (ZFMISC_1.th87.mpr ⟨hi, hmid_seg⟩) (ZFMISC_1.th87.mpr ⟨hi, hjk2⟩) hlast1 hdist
    refine ⟨g1 ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G i (j0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one))), hpr.1, hsq, ?_, ?_, hpr.2.2.2.1, ?_⟩
    · rw [hpr.2.1, hlen1, ← XCMPLX_1.th1 (realC (nat_isReal (FINSEQ_1.len_isNatural hg.1))) (realC (nat_isReal hk1Nat)) (realC one_isReal)]
    · rw [hpr.2.2.1, hf1]
    · rw [hpr.2.2.2.2, hL1, hlast1, XBOOLE_1.th4, ← LSeg2_split_row hG hi hj0 hmid_seg hjk2 (Or.inl ⟨hj0_le_mid, hmid_le⟩)]

private theorem extend_row_down {G i j1 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hi : i ∈ RELAT_1.dom G)
    (hj1 : j1 ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    {d : TarskiSet.{u}} (hd : ORDINAL1.isNatural d) :
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i (j1 +ᶜ (d +ᶜ FUNCT_3.one)) →
      j1 +ᶜ (d +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i j1 ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G i (j1 +ᶜ (d +ᶜ FUNCT_3.one))) (MATRIX_1.entry G i j1) := by
  have hiNat := mem_dom_isNat hG.1.1.1 hi
  have hj1Nat := mem_Seg_isNat hj1
  have hP := NAT_1.sch_Ind (P := fun d =>
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i (j1 +ᶜ (d +ᶜ FUNCT_3.one)) →
      j1 +ᶜ (d +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (MATRIX_1.width G) →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i j1 ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G i (j1 +ᶜ (d +ᶜ FUNCT_3.one))) (MATRIX_1.entry G i j1))
  apply hP ?_ ?_ d hd
  · intro g hg hseq h1g hlast hj2
    rw [zero_add_c one_isReal] at hlast hj2 ⊢
    have hdist : COMPLEX1.abs (i -ᶜ i) +ᶜ COMPLEX1.abs ((j1 +ᶜ FUNCT_3.one) -ᶜ j1) = FUNCT_3.one := by
      rw [abs_sub_self_c (nat_isReal hiNat), (abs_sub_succ_c (nat_isReal hj1Nat)).2, zero_add_c one_isReal]
    have hpr := append_point_props hg h1g (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hj1⟩))
    have hsq := append_point_isSequenceOn hG hg hseq h1g (ZFMISC_1.th87.mpr ⟨hi, hj2⟩) (ZFMISC_1.th87.mpr ⟨hi, hj1⟩) hlast hdist
    refine ⟨g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G i j1), hpr.1, hsq, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, ?_⟩
    rw [hpr.2.2.2.2, hlast]
  · intro k hk ih g hg hseq h1g hlast hjk2
    have hk1Nat := NAT_1.add_isNatural hk one_isNat
    have hmidNat := NAT_1.add_isNatural hj1Nat hk1Nat
    have hmid_eq : j1 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = (j1 +ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th1 (realC (nat_isReal hj1Nat)) (realC (nat_isReal hk1Nat)) (realC one_isReal)]
    have hmid_le : j1 +ᶜ (k +ᶜ FUNCT_3.one) ≤ᵉ j1 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
      rw [hmid_eq]; exact nat_le_succ hmidNat
    have h1_le_j1 := ((FINSEQ_1.th1 hj1Nat).mp hj1).1
    have hj1_le_mid : j1 ≤ᵉ j1 +ᶜ (k +ᶜ FUNCT_3.one) :=
      le_add_nat hj1Nat hk1Nat
    have hmid_seg : j1 +ᶜ (k +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (MATRIX_1.width G) := by
      have ⟨_, hle_w⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hj1Nat (NAT_1.add_isNatural hk1Nat one_isNat))).mp hjk2
      exact (FINSEQ_1.th1 hmidNat).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj1Nat)) (realE (nat_isReal hmidNat)) h1_le_j1 hj1_le_mid,
         XXREAL_0.th2 (realE (nat_isReal hmidNat)) (realE (nat_isReal (NAT_1.add_isNatural hmidNat one_isNat)))
           (realE (nat_isReal (MATRIX_1.width_isNatural G))) (hmid_eq ▸ hmid_le) (hmid_eq ▸ hle_w)⟩
    -- Step 1: take one step down from j1 + (k+1) + 1 to j1 + (k+1)
    have hdist : COMPLEX1.abs (i -ᶜ i) +ᶜ COMPLEX1.abs ((j1 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) -ᶜ (j1 +ᶜ (k +ᶜ FUNCT_3.one))) = FUNCT_3.one := by
      rw [hmid_eq, abs_sub_self_c (nat_isReal hiNat), (abs_sub_succ_c (nat_isReal hmidNat)).2, zero_add_c one_isReal]
    have hpr := append_point_props hg h1g (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi, hmid_seg⟩))
    have hsq := append_point_isSequenceOn hG hg hseq h1g (ZFMISC_1.th87.mpr ⟨hi, hjk2⟩) (ZFMISC_1.th87.mpr ⟨hi, hmid_seg⟩) hlast hdist
    let g1 := g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G i (j1 +ᶜ (k +ᶜ FUNCT_3.one)))
    have h1g1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g1 := by
      rw [hpr.2.1]; exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hg.1)))
        (realE (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hg.1) one_isNat))) h1g (nat_le_succ (FINSEQ_1.len_isNatural hg.1))
    -- Step 2: apply IH from j1 + (k+1) down to j1
    obtain ⟨g', hg', hseq', hlen', hf', hlast', hL'⟩ := ih g1 hpr.1 hsq h1g1 hpr.2.2.2.1 hmid_seg
    refine ⟨g', hg', hseq', ?_, ?_, hlast', ?_⟩
    · rw [hlen', hpr.2.1]
      rw [← XCMPLX_1.th1 (realC (nat_isReal (FINSEQ_1.len_isNatural hg.1))) (realC one_isReal) (realC (nat_isReal hk1Nat)),
          XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hk1Nat))]
    · rw [hf', hpr.2.2.1]
    · rw [hL', hpr.2.2.2.2, hlast, XBOOLE_1.th4, ← LSeg2_split_row hG hi hjk2 hmid_seg hj1 (Or.inr ⟨hj1_le_mid, hmid_le⟩)]

private theorem extend_col_up {G j i0 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hj : j ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hi0 : i0 ∈ RELAT_1.dom G)
    {d : TarskiSet.{u}} (hd : ORDINAL1.isNatural d) :
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i0 j →
      i0 +ᶜ (d +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G (i0 +ᶜ (d +ᶜ FUNCT_3.one)) j ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G i0 j) (MATRIX_1.entry G (i0 +ᶜ (d +ᶜ FUNCT_3.one)) j) := by
  have hjNat := mem_Seg_isNat hj
  have hi0Nat := mem_dom_isNat hG.1.1.1 hi0
  have hP := NAT_1.sch_Ind (P := fun d =>
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G i0 j →
      i0 +ᶜ (d +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G (i0 +ᶜ (d +ᶜ FUNCT_3.one)) j ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G i0 j) (MATRIX_1.entry G (i0 +ᶜ (d +ᶜ FUNCT_3.one)) j))
  apply hP ?_ ?_ d hd
  · intro g hg hseq h1g hlast hi1
    rw [zero_add_c one_isReal] at hi1 ⊢
    have hdist : COMPLEX1.abs (i0 -ᶜ (i0 +ᶜ FUNCT_3.one)) +ᶜ COMPLEX1.abs (j -ᶜ j) = FUNCT_3.one := by
      rw [abs_sub_self_c (nat_isReal hjNat), (abs_sub_succ_c (nat_isReal hi0Nat)).1, add_zero_c one_isReal]
    have hpr := append_point_props hg h1g (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi1, hj⟩))
    have hsq := append_point_isSequenceOn hG hg hseq h1g (ZFMISC_1.th87.mpr ⟨hi0, hj⟩) (ZFMISC_1.th87.mpr ⟨hi1, hj⟩) hlast hdist
    refine ⟨g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G (i0 +ᶜ FUNCT_3.one) j), hpr.1, hsq, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, ?_⟩
    rw [hpr.2.2.2.2, hlast]
  · intro k hk ih g hg hseq h1g hlast hik2
    have hk1Nat := NAT_1.add_isNatural hk one_isNat
    have hmidNat := NAT_1.add_isNatural hi0Nat hk1Nat
    have hmid_eq : i0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = (i0 +ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th1 (realC (nat_isReal hi0Nat)) (realC (nat_isReal hk1Nat)) (realC one_isReal)]
    have hmid_le : i0 +ᶜ (k +ᶜ FUNCT_3.one) ≤ᵉ i0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
      rw [hmid_eq]; exact nat_le_succ hmidNat
    have h1_le_i0 := ((FINSEQ_1.th1 hi0Nat).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hi0)).1
    have hi0_le_mid : i0 ≤ᵉ i0 +ᶜ (k +ᶜ FUNCT_3.one) :=
      le_add_nat hi0Nat hk1Nat
    have hmid_dom : i0 +ᶜ (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := by
      have ⟨_, hle_l⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hi0Nat (NAT_1.add_isNatural hk1Nat one_isNat))).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hik2)
      rw [← FINSEQ_1.def3 hG.1.1.1]
      exact (FINSEQ_1.th1 hmidNat).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi0Nat)) (realE (nat_isReal hmidNat)) h1_le_i0 hi0_le_mid,
         XXREAL_0.th2 (realE (nat_isReal hmidNat)) (realE (nat_isReal (NAT_1.add_isNatural hmidNat one_isNat)))
           (realE (nat_isReal (FINSEQ_1.len_isNatural hG.1.1.1))) (hmid_eq ▸ hmid_le) (hmid_eq ▸ hle_l)⟩
    obtain ⟨g1, hg1, hseq1, hlen1, hf1, hlast1, hL1⟩ := ih g hg hseq h1g hlast hmid_dom
    have h1g1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g1 := by
      rw [hlen1]
      exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hg.1)))
        (realE (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hg.1) hk1Nat))) h1g
        (le_add_nat (FINSEQ_1.len_isNatural hg.1) hk1Nat)
    have hdist : COMPLEX1.abs ((i0 +ᶜ (k +ᶜ FUNCT_3.one)) -ᶜ (i0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one))) +ᶜ COMPLEX1.abs (j -ᶜ j) = FUNCT_3.one := by
      rw [hmid_eq, abs_sub_self_c (nat_isReal hjNat), (abs_sub_succ_c (nat_isReal hmidNat)).1, add_zero_c one_isReal]
    have hpr := append_point_props hg1 h1g1 (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hik2, hj⟩))
    have hsq := append_point_isSequenceOn hG hg1 hseq1 h1g1 (ZFMISC_1.th87.mpr ⟨hmid_dom, hj⟩) (ZFMISC_1.th87.mpr ⟨hik2, hj⟩) hlast1 hdist
    refine ⟨g1 ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G (i0 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) j), hpr.1, hsq, ?_, ?_, hpr.2.2.2.1, ?_⟩
    · rw [hpr.2.1, hlen1, ← XCMPLX_1.th1 (realC (nat_isReal (FINSEQ_1.len_isNatural hg.1))) (realC (nat_isReal hk1Nat)) (realC one_isReal)]
    · rw [hpr.2.2.1, hf1]
    · rw [hpr.2.2.2.2, hL1, hlast1, XBOOLE_1.th4, ← LSeg2_split_col hG hj hi0 hmid_dom hik2 (Or.inl ⟨hi0_le_mid, hmid_le⟩)]

private theorem extend_col_down {G j i1 : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G) (hj : j ∈ FINSEQ_1.Seg (MATRIX_1.width G))
    (hi1 : i1 ∈ RELAT_1.dom G)
    {d : TarskiSet.{u}} (hd : ORDINAL1.isNatural d) :
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G (i1 +ᶜ (d +ᶜ FUNCT_3.one)) j →
      i1 +ᶜ (d +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i1 j ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G (i1 +ᶜ (d +ᶜ FUNCT_3.one)) j) (MATRIX_1.entry G i1 j) := by
  have hjNat := mem_Seg_isNat hj
  have hi1Nat := mem_dom_isNat hG.1.1.1 hi1
  have hP := NAT_1.sch_Ind (P := fun d =>
    ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
      GOBOARD1.isSequenceOn g G → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g →
      PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G (i1 +ᶜ (d +ᶜ FUNCT_3.one)) j →
      i1 +ᶜ (d +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G →
      ∃ g', FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g' ∧
        GOBOARD1.isSequenceOn g' G ∧
        FINSEQ_1.len g' = FINSEQ_1.len g +ᶜ (d +ᶜ FUNCT_3.one) ∧
        PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at g FUNCT_3.one ∧
        PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i1 j ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∪
          TOPREAL1.LSeg2 (MATRIX_1.entry G (i1 +ᶜ (d +ᶜ FUNCT_3.one)) j) (MATRIX_1.entry G i1 j))
  apply hP ?_ ?_ d hd
  · intro g hg hseq h1g hlast hi2
    rw [zero_add_c one_isReal] at hlast hi2 ⊢
    have hdist : COMPLEX1.abs ((i1 +ᶜ FUNCT_3.one) -ᶜ i1) +ᶜ COMPLEX1.abs (j -ᶜ j) = FUNCT_3.one := by
      rw [abs_sub_self_c (nat_isReal hjNat), (abs_sub_succ_c (nat_isReal hi1Nat)).2, add_zero_c one_isReal]
    have hpr := append_point_props hg h1g (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hi1, hj⟩))
    have hsq := append_point_isSequenceOn hG hg hseq h1g (ZFMISC_1.th87.mpr ⟨hi2, hj⟩) (ZFMISC_1.th87.mpr ⟨hi1, hj⟩) hlast hdist
    refine ⟨g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G i1 j), hpr.1, hsq, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, ?_⟩
    rw [hpr.2.2.2.2, hlast]
  · intro k hk ih g hg hseq h1g hlast hik2
    have hk1Nat := NAT_1.add_isNatural hk one_isNat
    have hmidNat := NAT_1.add_isNatural hi1Nat hk1Nat
    have hmid_eq : i1 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = (i1 +ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th1 (realC (nat_isReal hi1Nat)) (realC (nat_isReal hk1Nat)) (realC one_isReal)]
    have hmid_le : i1 +ᶜ (k +ᶜ FUNCT_3.one) ≤ᵉ i1 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
      rw [hmid_eq]; exact nat_le_succ hmidNat
    have h1_le_i1 := ((FINSEQ_1.th1 hi1Nat).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hi1)).1
    have hi1_le_mid : i1 ≤ᵉ i1 +ᶜ (k +ᶜ FUNCT_3.one) :=
      le_add_nat hi1Nat hk1Nat
    have hmid_dom : i1 +ᶜ (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom G := by
      have ⟨_, hle_l⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hi1Nat (NAT_1.add_isNatural hk1Nat one_isNat))).mp (FINSEQ_1.def3 hG.1.1.1 ▸ hik2)
      rw [← FINSEQ_1.def3 hG.1.1.1]
      exact (FINSEQ_1.th1 hmidNat).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi1Nat)) (realE (nat_isReal hmidNat)) h1_le_i1 hi1_le_mid,
         XXREAL_0.th2 (realE (nat_isReal hmidNat)) (realE (nat_isReal (NAT_1.add_isNatural hmidNat one_isNat)))
           (realE (nat_isReal (FINSEQ_1.len_isNatural hG.1.1.1))) (hmid_eq ▸ hmid_le) (hmid_eq ▸ hle_l)⟩
    have hdist : COMPLEX1.abs ((i1 +ᶜ ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) -ᶜ (i1 +ᶜ (k +ᶜ FUNCT_3.one))) +ᶜ COMPLEX1.abs (j -ᶜ j) = FUNCT_3.one := by
      rw [hmid_eq, abs_sub_self_c (nat_isReal hjNat), (abs_sub_succ_c (nat_isReal hmidNat)).2, add_zero_c one_isReal]
    have hpr := append_point_props hg h1g (goBoard_entry_mem hG (ZFMISC_1.th87.mpr ⟨hmid_dom, hj⟩))
    have hsq := append_point_isSequenceOn hG hg hseq h1g (ZFMISC_1.th87.mpr ⟨hik2, hj⟩) (ZFMISC_1.th87.mpr ⟨hmid_dom, hj⟩) hlast hdist
    let g1 := g ^ᶠ FINSEQ_1.singletonSeq (MATRIX_1.entry G (i1 +ᶜ (k +ᶜ FUNCT_3.one)) j)
    have h1g1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g1 := by
      rw [hpr.2.1]; exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hg.1)))
        (realE (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hg.1) one_isNat))) h1g (nat_le_succ (FINSEQ_1.len_isNatural hg.1))
    obtain ⟨g', hg', hseq', hlen', hf', hlast', hL'⟩ := ih g1 hpr.1 hsq h1g1 hpr.2.2.2.1 hmid_dom
    refine ⟨g', hg', hseq', ?_, ?_, hlast', ?_⟩
    · rw [hlen', hpr.2.1]
      rw [← XCMPLX_1.th1 (realC (nat_isReal (FINSEQ_1.len_isNatural hg.1))) (realC one_isReal) (realC (nat_isReal hk1Nat)),
          XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hk1Nat))]
    · rw [hf', hpr.2.2.1]
    · rw [hL', hpr.2.2.2.2, hlast, XBOOLE_1.th4, ← LSeg2_split_col hG hj hik2 hmid_dom hi1 (Or.inr ⟨hi1_le_mid, hmid_le⟩)]

private theorem nat_lt_decomp {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hlt : a <ᵉ b) :
    ∃ d, ORDINAL1.isNatural d ∧ b = a +ᶜ (d +ᶜ FUNCT_3.one) := by
  have hle : a +ᶜ FUNCT_3.one ≤ᵉ b := nat_add_one_le_of_lt ha hb hlt
  obtain ⟨d, hd, hbd⟩ := NAT_1.th10 (NAT_1.add_isNatural ha one_isNat) hb hle
  refine ⟨d, hd, ?_⟩
  rw [hbd, ← XCMPLX_1.th1 (realC (nat_isReal ha)) (realC one_isReal) (realC (nat_isReal hd)),
      XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hd))]

/-- `GOBOARD2:12` (`Th12`): every special sequence of distinct adjacent Go-board vertices
    can be refined to a sequence on the Go-board with the same polygonal trace `L~`,
    same endpoints, and length at least `len f`. -/
theorem th12 {f G : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hG : GOBOARD1.isGoBoard G)
    (hon : ∀ n, n ∈ RELAT_1.dom f →
      ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices G ∧ PARTFUN1.apply_at f n = MATRIX_1.entry G i j)
    (hsp : TOPREAL1.isSpecial f)
    (hneq : ∀ n, n ∈ RELAT_1.dom f → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f →
      PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) :
    ∃ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g ∧
      GOBOARD1.isSequenceOn g G ∧
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∧
      PARTFUN1.apply_at g FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
      PARTFUN1.apply_at g (FINSEQ_1.len g) = PARTFUN1.apply_at f (FINSEQ_1.len f) ∧
      FINSEQ_1.len f ≤ᵉ FINSEQ_1.len g := by
  have hP := NAT_1.sch_Ind (P := fun k =>
    ∀ f, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f →
      FINSEQ_1.len f = k →
      (∀ n, n ∈ RELAT_1.dom f →
        ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices G ∧ PARTFUN1.apply_at f n = MATRIX_1.entry G i j) →
      TOPREAL1.isSpecial f →
      (∀ n, n ∈ RELAT_1.dom f → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f →
        PARTFUN1.apply_at f n ≠ PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) →
      ∃ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g ∧
        GOBOARD1.isSequenceOn g G ∧
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g ∧
        PARTFUN1.apply_at g FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
        PARTFUN1.apply_at g (FINSEQ_1.len g) = PARTFUN1.apply_at f (FINSEQ_1.len f) ∧
        FINSEQ_1.len f ≤ᵉ FINSEQ_1.len g)
  apply hP ?_ ?_ (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hf.1) f hf rfl hon hsp hneq
  · intro f hf hlen hon _ _
    refine ⟨f, hf, ⟨hon, ?_⟩, rfl, rfl, rfl, XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))⟩
    intro n hn _ _ _ _ _ _ _ _ _
    rw [← FINSEQ_1.def3 hf.1, hlen, FINSEQ_1.seg_zero] at hn
    exact False.elim (not_mem_empty n hn)
  · intro k hk ih f hf hlen hon hsp hneq
    by_cases hk0 : k = (∅ : TarskiSet.{u})
    · subst hk0
      rw [zero_add_c one_isReal] at hlen
      refine ⟨f, hf, ⟨hon, ?_⟩, rfl, rfl, rfl, XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))⟩
      intro n hn hn1 _ _ _ _ _ _ _ _
      rw [← FINSEQ_1.def3 hf.1, hlen, FINSEQ_1.th2.1] at hn hn1
      have h1 : n = FUNCT_3.one := (TARSKI.def1 _ _).mp hn
      have h2 : n +ᶜ FUNCT_3.one = FUNCT_3.one := (TARSKI.def1 _ _).mp hn1
      rw [h1] at h2
      exact False.elim ((nat_lt_succ one_isNat).2 h2.symm)
    · have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := nat_one_le_of_ne_zero hk hk0
      have hk1Nat := NAT_1.add_isNatural hk one_isNat
      have hk_le : k ≤ᵉ FINSEQ_1.len f := by rw [hlen]; exact nat_le_succ hk
      have hk_dom : k ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le⟩
      have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf.1, hlen]
        exact (FINSEQ_1.th1 hk1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal hk1Nat)) h1k (nat_le_succ hk), XXREAL_0.le_refl (realE (nat_isReal hk1Nat))⟩
      have h1_dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
        rw [← FINSEQ_1.def3 hf.1]
        exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) h1k hk_le⟩
      let f' := FINSEQ_1.cut f k
      have hf'_fs := FINSEQ_1.cut_isFinSequence hf.1 hk
      have hf'_len : FINSEQ_1.len f' = k := FINSEQ_1.th59 hf.1 hk hk_le
      have hf'_dom : RELAT_1.dom f' = FINSEQ_1.Seg k := by rw [← FINSEQ_1.def3 hf'_fs, hf'_len]
      have hf'_app : ∀ m, m ∈ RELAT_1.dom f' → FUNCT_1.apply f' m = FUNCT_1.apply f m := fun m hm =>
        FUNCT_1.th49 hf.1.1.2 (hf'_dom ▸ hm)
      have hf'_sub : RELAT_1.dom f' ⊆ RELAT_1.dom f := by
        intro m hm
        have hmNat := mem_dom_isNat hf'_fs hm
        have ⟨h1m, hmk⟩ := (FINSEQ_1.th1 hmNat).mp (hf'_dom ▸ hm)
        rw [← FINSEQ_1.def3 hf.1]
        exact (FINSEQ_1.th1 hmNat).mpr ⟨h1m, XXREAL_0.th2 (realE (nat_isReal hmNat)) (realE (nat_isReal hk)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hmk hk_le⟩
      have hf'_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f' := by
        refine ⟨hf'_fs, fun y hy => ?_⟩
        obtain ⟨m, hm, hmy⟩ := (FUNCT_1.def3 hf'_fs.1.2).mp hy
        rw [hmy, hf'_app m hm]; exact hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨m, hf'_sub m hm, rfl⟩)
      have hon' : ∀ n, n ∈ RELAT_1.dom f' → ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices G ∧ PARTFUN1.apply_at f' n = MATRIX_1.entry G i j := by
        intro n hn; change ∃ i j, _ ∧ FUNCT_1.apply f' n = _; rw [hf'_app n hn]; exact hon n (hf'_sub n hn)
      have hsp' : TOPREAL1.isSpecial f' := by
        intro n hn h1n hn1_le
        rw [hf'_len] at hn1_le
        have hndom' : n ∈ RELAT_1.dom f' := hf'_dom.symm ▸ (FINSEQ_1.th1 hn).mpr ⟨h1n, XXREAL_0.th2 (realE (nat_isReal hn)) (realE (nat_isReal (NAT_1.add_isNatural hn one_isNat))) (realE (nat_isReal hk)) (nat_le_succ hn) hn1_le⟩
        have hn1dom' : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f' := hf'_dom.symm ▸ (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hn)) (realE (nat_isReal (NAT_1.add_isNatural hn one_isNat))) h1n (nat_le_succ hn), hn1_le⟩
        change EUCLID.coord1 (FUNCT_1.apply f' n) = EUCLID.coord1 (FUNCT_1.apply f' (n +ᶜ FUNCT_3.one)) ∨
          EUCLID.coord2 (FUNCT_1.apply f' n) = EUCLID.coord2 (FUNCT_1.apply f' (n +ᶜ FUNCT_3.one))
        rw [hf'_app n hndom', hf'_app (n +ᶜ FUNCT_3.one) hn1dom']
        exact hsp n hn h1n (XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hn one_isNat))) (realE (nat_isReal hk)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hn1_le hk_le)
      have hneq' : ∀ n, n ∈ RELAT_1.dom f' → n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f' → PARTFUN1.apply_at f' n ≠ PARTFUN1.apply_at f' (n +ᶜ FUNCT_3.one) := by
        intro n hn hn1
        change FUNCT_1.apply f' n ≠ FUNCT_1.apply f' (n +ᶜ FUNCT_3.one)
        rw [hf'_app n hn, hf'_app (n +ᶜ FUNCT_3.one) hn1]
        exact hneq n (hf'_sub n hn) (hf'_sub (n +ᶜ FUNCT_3.one) hn1)
      obtain ⟨g', hg', hseq', hL', hf1', hlast', hlen'⟩ := ih f' hf'_of hf'_len hon' hsp' hneq'
      rw [hf'_len] at hlast' hlen'
      have h1g' : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g' :=
        XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal (FINSEQ_1.len_isNatural hg'.1))) h1k hlen'
      have h1dom' : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f' :=
        hf'_dom.symm ▸ (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1k⟩
      have hkdom' : k ∈ RELAT_1.dom f' :=
        hf'_dom.symm ▸ (FINSEQ_1.th1 hk).mpr ⟨h1k, XXREAL_0.le_refl (realE (nat_isReal hk))⟩
      have hf1_eq : PARTFUN1.apply_at g' FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one := by
        rw [hf1']; exact hf'_app FUNCT_3.one h1dom'
      have hlast_eq : PARTFUN1.apply_at g' (FINSEQ_1.len g') = PARTFUN1.apply_at f k := by
        rw [hlast']; exact hf'_app k hkdom'
      obtain ⟨i1, i2, hi12, hfk⟩ := hon k hk_dom
      obtain ⟨j1, j2, hj12, hfk1⟩ := hon (k +ᶜ FUNCT_3.one) hk1_dom
      have hlast_G : PARTFUN1.apply_at g' (FINSEQ_1.len g') = MATRIX_1.entry G i1 i2 := hlast_eq.trans hfk
      have h38 := TOPREAL3.th38 hf hk hk_dom hk1_dom
      have hcut_f : FINSEQ_1.cut f (k +ᶜ FUNCT_3.one) = f := by rw [← hlen]; exact FINSEQ_1.th58 hf.1 (FINSEQ_1.len_isNatural hf.1) (XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))))
      rw [hcut_f] at h38
      have hrc := th11 hf.1 hG hsp k hk_dom hk1_dom i1 i2 j1 j2 hi12 hj12 hfk hfk1
      obtain ⟨hi1, hi2⟩ := ZFMISC_1.th87.mp hi12
      obtain ⟨hj1, hj2⟩ := ZFMISC_1.th87.mp hj12
      have hfinish : ∀ d, ORDINAL1.isNatural d →
          ∀ g, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g →
            GOBOARD1.isSequenceOn g G →
            FINSEQ_1.len g = FINSEQ_1.len g' +ᶜ (d +ᶜ FUNCT_3.one) →
            PARTFUN1.apply_at g FUNCT_3.one = PARTFUN1.apply_at g' FUNCT_3.one →
            PARTFUN1.apply_at g (FINSEQ_1.len g) = MATRIX_1.entry G j1 j2 →
            TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g =
              TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g' ∪
              TOPREAL1.LSeg2 (MATRIX_1.entry G i1 i2) (MATRIX_1.entry G j1 j2) →
            ∃ g0, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g0 ∧
              GOBOARD1.isSequenceOn g0 G ∧
              TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
                TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g0 ∧
              PARTFUN1.apply_at g0 FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
              PARTFUN1.apply_at g0 (FINSEQ_1.len g0) = PARTFUN1.apply_at f (FINSEQ_1.len f) ∧
              FINSEQ_1.len f ≤ᵉ FINSEQ_1.len g0 := by
        intro d hd g hg hseq hgl hgf1 hglast hgL
        refine ⟨g, hg, hseq, ?_, hgf1.trans hf1_eq, ?_, ?_⟩
        · rw [hgL, ← hL', ← hfk, ← hfk1, ← h38]
        · rw [hglast, ← hfk1, hlen]
        · rw [hlen, hgl]
          have h1_le_d1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ d +ᶜ FUNCT_3.one :=
            XREAL_1.th31 (nat_isReal hd) one_isReal (NAT_1.th2 hd)
          exact XREAL_1.th7 (nat_isReal hk) (nat_isReal (FINSEQ_1.len_isNatural hg'.1)) one_isReal (nat_isReal (NAT_1.add_isNatural hd one_isNat)) hlen' h1_le_d1
      rcases hrc with rfl | rfl
      · -- Same row i1 = j1, so i2 ≠ j2
        have hne2 : i2 ≠ j2 := fun h => hneq k hk_dom hk1_dom (hfk.trans (h ▸ hfk1.symm))
        have hi2Nat := mem_Seg_isNat hi2; have hj2Nat := mem_Seg_isNat hj2
        rcases XXREAL_0.le_connected (realE (nat_isReal hi2Nat)) (realE (nat_isReal hj2Nat)) with hle | hge
        · obtain ⟨d, hd, hdj⟩ := nat_lt_decomp hi2Nat hj2Nat ⟨hle, hne2⟩
          obtain ⟨g, hg, hseq, hgl, hgf1, hglast, hgL⟩ := extend_row_up hG hi1 hi2 hd g' hg' hseq' h1g' hlast_G (hdj ▸ hj2)
          exact hfinish d hd g hg hseq hgl hgf1 (hdj ▸ hglast) (hdj ▸ hgL)
        · obtain ⟨d, hd, hdi⟩ := nat_lt_decomp hj2Nat hi2Nat ⟨hge, hne2.symm⟩
          obtain ⟨g, hg, hseq, hgl, hgf1, hglast, hgL⟩ := extend_row_down hG hi1 hj2 hd g' hg' hseq' h1g' (hdi ▸ hlast_G) (hdi ▸ hi2)
          exact hfinish d hd g hg hseq hgl hgf1 hglast (hdi ▸ hgL)
      · -- Same column j2 = i2, so i1 ≠ j1
        have hne1 : i1 ≠ j1 := fun h => hneq k hk_dom hk1_dom (hfk.trans (h ▸ hfk1.symm))
        have hi1Nat := mem_dom_isNat hG.1.1.1 hi1; have hj1Nat := mem_dom_isNat hG.1.1.1 hj1
        rcases XXREAL_0.le_connected (realE (nat_isReal hi1Nat)) (realE (nat_isReal hj1Nat)) with hle | hge
        · obtain ⟨d, hd, hdj⟩ := nat_lt_decomp hi1Nat hj1Nat ⟨hle, hne1⟩
          obtain ⟨g, hg, hseq, hgl, hgf1, hglast, hgL⟩ := extend_col_up hG hj2 hi1 hd g' hg' hseq' h1g' hlast_G (hdj ▸ hj1)
          exact hfinish d hd g hg hseq hgl hgf1 (hdj ▸ hglast) (hdj ▸ hgL)
        · obtain ⟨d, hd, hdi⟩ := nat_lt_decomp hj1Nat hi1Nat ⟨hge, hne1.symm⟩
          obtain ⟨g, hg, hseq, hgl, hgf1, hglast, hgL⟩ := extend_col_down hG hj2 hj1 hd g' hg' hseq' h1g' (hdi ▸ hlast_G) (hdi ▸ hi1)
          exact hfinish d hd g hg hseq hgl hgf1 hglast (hdi ▸ hgL)

/-! ### `GOBOARD2:def 1` (`GoB(v1, v2)`), `GOBOARD2:def 2` (`GoB(f)`), registrations, and `Th13`–`Th18` -/

theorem GoB_exists {v1 v2 : TarskiSet.{u}}
    (hv1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1)
    (hv2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2)
    (hne1 : v1 ≠ (∅ : TarskiSet.{u})) :
    ∃ M, MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M ∧
      FINSEQ_1.len M = FINSEQ_1.len v1 ∧
      MATRIX_1.width M = FINSEQ_1.len v2 ∧
      ∀ n m, TARSKI.pair n m ∈ MATRIX_1.Indices M →
        MATRIX_1.entry M n m = EUCLID.point2 (FUNCT_1.apply v1 n) (FUNCT_1.apply v2 m) := by
  have hl1Nat := FINSEQ_1.len_isNatural hv1.1
  have hl2Nat := FINSEQ_1.len_isNatural hv2.1
  -- Build each row n as a tuple of length len v2
  have hrow_ex : ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len v1) →
      ∃ row, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier row ∧
        FINSEQ_1.len row = FINSEQ_1.len v2 ∧
        ∀ m, m ∈ FINSEQ_1.Seg (FINSEQ_1.len v2) →
          FUNCT_1.apply row m = EUCLID.point2 (FUNCT_1.apply v1 n) (FUNCT_1.apply v2 m) := by
    intro n hn
    obtain ⟨row, hfs, hlen, happ⟩ := FINSEQ_1.sch_SeqLambda hl2Nat (fun m => EUCLID.point2 (FUNCT_1.apply v1 n) (FUNCT_1.apply v2 m))
    have hn_dom : n ∈ RELAT_1.dom v1 := FINSEQ_1.def3 hv1.1 ▸ hn
    have hv1n : XREAL_0.isReal (FUNCT_1.apply v1 n) :=
      (XREAL_0.def1 _).mpr (hv1.2 _ ((FUNCT_1.def3 hv1.1.1.2).mpr ⟨n, hn_dom, rfl⟩))
    refine ⟨row, ⟨hfs, fun y hy => ?_⟩, hlen, fun m hm => happ m (by rw [← FINSEQ_1.def3 hfs, hlen]; exact hm)⟩
    obtain ⟨m, hm_dom, hmy⟩ := (FUNCT_1.def3 hfs.1.2).mp hy
    have hm_dom2 : m ∈ RELAT_1.dom v2 := by rw [← FINSEQ_1.def3 hv2.1, ← hlen, FINSEQ_1.def3 hfs]; exact hm_dom
    have hv2m : XREAL_0.isReal (FUNCT_1.apply v2 m) :=
      (XREAL_0.def1 _).mpr (hv2.2 _ ((FUNCT_1.def3 hv2.1.1.2).mpr ⟨m, hm_dom2, rfl⟩))
    rw [hmy, happ m hm_dom]
    exact EUCLID.point2_mem_TOP_REAL_2 hv1n hv2m
  classical
  let rowFn : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if h : n ∈ FINSEQ_1.Seg (FINSEQ_1.len v1) then Classical.choose (hrow_ex n h) else (∅ : TarskiSet.{u})
  obtain ⟨M, hM_fs, hM_len, hM_app⟩ := FINSEQ_1.sch_SeqLambda hl1Nat rowFn
  have hM_dom : RELAT_1.dom M = FINSEQ_1.Seg (FINSEQ_1.len v1) := by rw [← FINSEQ_1.def3 hM_fs, hM_len]
  have hM_row : ∀ n, (hn : n ∈ FINSEQ_1.Seg (FINSEQ_1.len v1)) →
      FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FUNCT_1.apply M n) ∧
      FINSEQ_1.len (FUNCT_1.apply M n) = FINSEQ_1.len v2 ∧
      ∀ m, m ∈ FINSEQ_1.Seg (FINSEQ_1.len v2) →
        FUNCT_1.apply (FUNCT_1.apply M n) m = EUCLID.point2 (FUNCT_1.apply v1 n) (FUNCT_1.apply v2 m) := by
    intro n hn
    rw [hM_app n (hM_dom.symm ▸ hn)]
    simp only [rowFn, dite_eq_left hn]
    exact Classical.choose_spec (hrow_ex n hn)
  have hM_of : FINSEQ_1.isFinSequenceOf (FINSEQ_1.finSeqs TOPREAL1.TOP_REAL_2.{u}.carrier) M := by
    refine ⟨hM_fs, fun y hy => ?_⟩
    obtain ⟨n, hn, hny⟩ := (FUNCT_1.def3 hM_fs.1.2).mp hy
    rw [hM_dom] at hn
    rw [hny]; exact (FINSEQ_1.def11 _ _).mpr (hM_row n hn).1
  have hM_tab : MATRIX_1.isTabular M := by
    refine ⟨FINSEQ_1.len v2, hl2Nat, fun s hs => ?_⟩
    obtain ⟨n, hn, hns⟩ := (FUNCT_1.def3 hM_fs.1.2).mp hs
    rw [hM_dom] at hn
    exact ⟨s, hns ▸ (hM_row n hn).1.1, rfl, hns ▸ (hM_row n hn).2.1⟩
  have hM_mat : MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier M := ⟨hM_of, hM_tab⟩
  have h1_le_l1 := nonEmpty_len_pos hv1.1 hne1
  have hM_pos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len M := by
    rw [hM_len]; exact lt_of_lt_of_le (realE zero_isReal) (realE one_isReal) (realE (nat_isReal hl1Nat)) zero_lt_one h1_le_l1
  have h1seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (FINSEQ_1.len v1) :=
    (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1_le_l1⟩
  have hM_w : MATRIX_1.width M = FINSEQ_1.len v2 := by
    have hs_rng : FUNCT_1.apply M FUNCT_3.one ∈ RELAT_1.rng M :=
      (FUNCT_1.def3 hM_fs.1.2).mpr ⟨FUNCT_3.one, hM_dom.symm ▸ h1seg, rfl⟩
    rw [MATRIX_1.width_eq_len_of_mem hM_tab (hM_row FUNCT_3.one h1seg).1.1 hs_rng hM_pos]
    exact (hM_row FUNCT_3.one h1seg).2.1
  refine ⟨M, hM_mat, hM_len, hM_w, fun n m hnm => ?_⟩
  obtain ⟨hn_dom, hm_seg⟩ := ZFMISC_1.th87.mp hnm
  rw [hM_dom] at hn_dom; rw [hM_w] at hm_seg
  exact (hM_row n hn_dom).2.2 m hm_seg

/-- `GOBOARD2:def 1` (`Def1`): `GoB(v1, v2)`, the Go-board matrix generated by two real finite sequences `v1, v2` (`v1 ≠ ∅`). -/
noncomputable def GoB (v1 v2 : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 ∧ FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2 ∧ v1 ≠ (∅ : TarskiSet.{u}))
  if h : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1 ∧ FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2 ∧ v1 ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (GoB_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem GoB_spec {v1 v2 : TarskiSet.{u}}
    (hv1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1)
    (hv2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2)
    (hne1 : v1 ≠ (∅ : TarskiSet.{u})) :
    MATRIX_1.isMatrix TOPREAL1.TOP_REAL_2.{u}.carrier (GoB v1 v2) ∧
    FINSEQ_1.len (GoB v1 v2) = FINSEQ_1.len v1 ∧
    MATRIX_1.width (GoB v1 v2) = FINSEQ_1.len v2 ∧
    ∀ n m, TARSKI.pair n m ∈ MATRIX_1.Indices (GoB v1 v2) →
      MATRIX_1.entry (GoB v1 v2) n m = EUCLID.point2 (FUNCT_1.apply v1 n) (FUNCT_1.apply v2 m) := by
  unfold GoB; rw [dite_eq_left ⟨hv1, hv2, hne1⟩]
  exact Classical.choose_spec (GoB_exists hv1 hv2 hne1)

/-- Cluster registration (`GOBOARD2` after `Def1`): for nonempty `v1, v2`, `GoB(v1, v2)` is non-empty-yielding, `X_equal-in-line`, and `Y_equal-in-column`. -/
theorem GoB_reg1 {v1 v2 : TarskiSet.{u}}
    (hv1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1) (hv2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2)
    (hne1 : v1 ≠ (∅ : TarskiSet.{u})) (hne2 : v2 ≠ (∅ : TarskiSet.{u})) :
    ¬ RELAT_1.isEmptyYieldingSet (GoB v1 v2) ∧
    GOBOARD1.isXEqualInLine (GoB v1 v2) ∧
    GOBOARD1.isYEqualInColumn (GoB v1 v2) := by
  have hG := GoB_spec hv1 hv2 hne1
  have hdom_G : RELAT_1.dom (GoB v1 v2) = FINSEQ_1.Seg (FINSEQ_1.len v1) := by
    rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1]
  have h1l1 := nonEmpty_len_pos hv1.1 hne1
  have h1l2 := nonEmpty_len_pos hv2.1 hne2
  refine ⟨?_, ?_, ?_⟩
  · intro hemp
    have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GoB v1 v2) :=
      hdom_G.symm ▸ (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1l1⟩
    have h1rng : FUNCT_1.apply (GoB v1 v2) FUNCT_3.one ∈ RELAT_1.rng (GoB v1 v2) :=
      (FUNCT_1.def3 hG.1.1.1.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
    have hemp_rng : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (GoB v1 v2) :=
      (RELAT_1.th149.mp hemp _ h1rng) ▸ h1rng
    have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len (GoB v1 v2) := by
      rw [hG.2.1]; exact lt_of_lt_of_le (realE zero_isReal) (realE one_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hv1.1))) zero_lt_one h1l1
    have hw_eq := MATRIX_1.width_eq_len_of_mem hG.1.2 FINSEQ_1.empty_isFinSequence hemp_rng hpos
    rw [FINSEQ_1.len_empty, hG.2.2.1] at hw_eq
    rw [hw_eq] at h1l2
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h1l2)
  · intro n hn x y hx hy
    have hL := MATRIX_1.Line_spec hG.1 hn
    have hX := GOBOARD1.X_axis_spec hL.1
    have hdom_X : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (GoB v1 v2) n)) = FINSEQ_1.Seg (MATRIX_1.width (GoB v1 v2)) := by
      rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hL.2.1]
    rw [hX.2.2 x hx, hX.2.2 y hy]
    change EUCLID.coord1 (FUNCT_1.apply _ x) = EUCLID.coord1 (FUNCT_1.apply _ y)
    rw [hL.2.2.1 x (hdom_X ▸ hx), hL.2.2.1 y (hdom_X ▸ hy),
        hG.2.2.2 n x (ZFMISC_1.th87.mpr ⟨hn, hdom_X ▸ hx⟩),
        hG.2.2.2 n y (ZFMISC_1.th87.mpr ⟨hn, hdom_X ▸ hy⟩),
        (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1]
  · intro m hm x y hx hy
    have hC := MATRIX_1.Col_spec hG.1 hm
    have hY := GOBOARD1.Y_axis_spec hC.1
    have hdom_Y : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (GoB v1 v2) m)) = RELAT_1.dom (GoB v1 v2) := by
      rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]
    rw [hY.2.2 x hx, hY.2.2 y hy]
    change EUCLID.coord2 (FUNCT_1.apply _ x) = EUCLID.coord2 (FUNCT_1.apply _ y)
    rw [hC.2.2.1 x (hdom_Y ▸ hx), hC.2.2.1 y (hdom_Y ▸ hy),
        hG.2.2.2 x m (ZFMISC_1.th87.mpr ⟨hdom_Y ▸ hx, hm⟩),
        hG.2.2.2 y m (ZFMISC_1.th87.mpr ⟨hdom_Y ▸ hy, hm⟩),
        (EUCLID.th52 _ _).2, (EUCLID.th52 _ _).2]

/-- Cluster registration (`GOBOARD2` after `GoB_reg1`): for nonempty increasing `v1, v2`, `GoB(v1, v2)` is `Y_increasing-in-line` and `X_increasing-in-column` (hence a `Go-board`). -/
theorem GoB_reg2 {v1 v2 : TarskiSet.{u}}
    (hv1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v1) (hv2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v2)
    (hne1 : v1 ≠ (∅ : TarskiSet.{u})) (_hne2 : v2 ≠ (∅ : TarskiSet.{u}))
    (hinc1 : VALUED_0.isIncreasing v1) (hinc2 : VALUED_0.isIncreasing v2) :
    GOBOARD1.isYIncreasingInLine (GoB v1 v2) ∧
    GOBOARD1.isXIncreasingInColumn (GoB v1 v2) := by
  have hG := GoB_spec hv1 hv2 hne1
  have hdom_G : RELAT_1.dom (GoB v1 v2) = RELAT_1.dom v1 := by
    rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1, FINSEQ_1.def3 hv1.1]
  constructor
  · intro n hn x y hxE hyE hx hy hlt
    have hL := MATRIX_1.Line_spec hG.1 hn
    have hY := GOBOARD1.Y_axis_spec hL.1
    have hdom_Y : RELAT_1.dom (GOBOARD1.Y_axis (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (GoB v1 v2) n)) = FINSEQ_1.Seg (MATRIX_1.width (GoB v1 v2)) := by
      rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, hL.2.1]
    rw [hY.2.2 x hx, hY.2.2 y hy]
    change EUCLID.coord2 (FUNCT_1.apply _ x) <ᵉ EUCLID.coord2 (FUNCT_1.apply _ y)
    rw [hL.2.2.1 x (hdom_Y ▸ hx), hL.2.2.1 y (hdom_Y ▸ hy),
        hG.2.2.2 n x (ZFMISC_1.th87.mpr ⟨hn, hdom_Y ▸ hx⟩),
        hG.2.2.2 n y (ZFMISC_1.th87.mpr ⟨hn, hdom_Y ▸ hy⟩),
        (EUCLID.th52 _ _).2, (EUCLID.th52 _ _).2]
    have hx2 : x ∈ RELAT_1.dom v2 := by rw [← FINSEQ_1.def3 hv2.1, ← hG.2.2.1]; exact hdom_Y ▸ hx
    have hy2 : y ∈ RELAT_1.dom v2 := by rw [← FINSEQ_1.def3 hv2.1, ← hG.2.2.1]; exact hdom_Y ▸ hy
    exact hinc2 x y hxE hyE hx2 hy2 hlt
  · intro m hm x y hxE hyE hx hy hlt
    have hC := MATRIX_1.Col_spec hG.1 hm
    have hX := GOBOARD1.X_axis_spec hC.1
    have hdom_X : RELAT_1.dom (GOBOARD1.X_axis (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (GoB v1 v2) m)) = RELAT_1.dom (GoB v1 v2) := by
      rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]
    rw [hX.2.2 x hx, hX.2.2 y hy]
    change EUCLID.coord1 (FUNCT_1.apply _ x) <ᵉ EUCLID.coord1 (FUNCT_1.apply _ y)
    rw [hC.2.2.1 x (hdom_X ▸ hx), hC.2.2.1 y (hdom_X ▸ hy),
        hG.2.2.2 x m (ZFMISC_1.th87.mpr ⟨hdom_X ▸ hx, hm⟩),
        hG.2.2.2 y m (ZFMISC_1.th87.mpr ⟨hdom_X ▸ hy, hm⟩),
        (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1]
    exact hinc1 x y hxE hyE (hdom_G ▸ hdom_X ▸ hx) (hdom_G ▸ hdom_X ▸ hy) hlt

/-- `GOBOARD2:def 2` (`Def2`): `GoB(f) = GoB(Incr(X_axis(f)), Incr(Y_axis(f)))`. -/
noncomputable abbrev GoB_seq (f : TarskiSet.{u}) : TarskiSet.{u} :=
  GoB (SEQ_4.Incr (GOBOARD1.X_axis f)) (SEQ_4.Incr (GOBOARD1.Y_axis f))

/-- Cluster registration (`GOBOARD2` after `Def2`): for nonempty `f`, `GoB(f)` is a `Go-board`. -/
theorem GoB_seq_isGoBoard {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) :
    GOBOARD1.isGoBoard (GoB_seq f) := by
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hneX := SEQ_4.incr_nonempty hX.1 (th9 hf hne)
  have hneY := SEQ_4.incr_nonempty hY.1 (th10 hf hne)
  have hG := GoB_spec hIX.1 hIY.1 hneX
  have hr1 := GoB_reg1 hIX.1 hIY.1 hneX hneY
  have hr2 := GoB_reg2 hIX.1 hIY.1 hneX hneY hIX.2.2.2 hIY.2.2.2
  exact ⟨hG.1, hr1.1, hr1.2.1, hr1.2.2, hr2.1, hr2.2⟩

/-- `GOBOARD2:13` (`Th13`): `len GoB(f) = card rng X_axis(f) ∧ width GoB(f) = card rng Y_axis(f)`. -/
theorem th13 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) :
    FINSEQ_1.len (GoB_seq f) = CARD_1.card (RELAT_1.rng (GOBOARD1.X_axis f)) ∧
    MATRIX_1.width (GoB_seq f) = CARD_1.card (RELAT_1.rng (GOBOARD1.Y_axis f)) := by
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hG := GoB_spec hIX.1 hIY.1 (SEQ_4.incr_nonempty hX.1 (th9 hf hne))
  exact ⟨hG.2.1.trans hIX.2.2.1, hG.2.2.1.trans hIY.2.2.1⟩

/-- `GOBOARD2:14` (`Th14`): every vertex `f/.n` is an entry of `GoB(f)`. -/
theorem th14 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u})) :
    ∀ n, n ∈ RELAT_1.dom f → ∃ i j, TARSKI.pair i j ∈ MATRIX_1.Indices (GoB_seq f) ∧
      PARTFUN1.apply_at f n = MATRIX_1.entry (GoB_seq f) i j := by
  intro n hn
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hG := GoB_spec hIX.1 hIY.1 (SEQ_4.incr_nonempty hX.1 (th9 hf hne))
  have hnX : n ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have hnY : n ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have hx_rng : FUNCT_1.apply (GOBOARD1.X_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.X_axis f)) :=
    hIX.2.1.symm ▸ (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩
  have hy_rng : FUNCT_1.apply (GOBOARD1.Y_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.Y_axis f)) :=
    hIY.2.1.symm ▸ (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩
  obtain ⟨i, hi_dom, hi_eq⟩ := (FUNCT_1.def3 hIX.1.1.1.2).mp hx_rng
  obtain ⟨j, hj_dom, hj_eq⟩ := (FUNCT_1.def3 hIY.1.1.1.2).mp hy_rng
  have hi_G : i ∈ RELAT_1.dom (GoB_seq f) := by rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1, FINSEQ_1.def3 hIX.1.1]; exact hi_dom
  have hj_G : j ∈ FINSEQ_1.Seg (MATRIX_1.width (GoB_seq f)) := by rw [hG.2.2.1, FINSEQ_1.def3 hIY.1.1]; exact hj_dom
  have hij : TARSKI.pair i j ∈ MATRIX_1.Indices (GoB_seq f) := ZFMISC_1.th87.mpr ⟨hi_G, hj_G⟩
  refine ⟨i, j, hij, ?_⟩
  rw [hG.2.2.2 i j hij, ← hi_eq, ← hj_eq, hX.2.2 n hnX, hY.2.2 n hnY]
  have hfn_mem : PARTFUN1.apply_at f n ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, rfl⟩)
  exact EUCLID.th53 hfn_mem

/-- `GOBOARD2:15` (`Th15`): a vertex minimizing `X_axis(f)` lies in `rng Line(GoB(f), 1)`. -/
theorem th15 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u}))
    (hn : n ∈ RELAT_1.dom f)
    (hmin : ∀ m, m ∈ RELAT_1.dom f → FUNCT_1.apply (GOBOARD1.X_axis f) n ≤ᵉ FUNCT_1.apply (GOBOARD1.X_axis f) m) :
    PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) FUNCT_3.one) := by
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hneX := SEQ_4.incr_nonempty hX.1 (th9 hf hne)
  have hG := GoB_spec hIX.1 hIY.1 hneX
  have hnX : n ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have hnY : n ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have h1lX := nonEmpty_len_pos hIX.1.1 hneX
  have h1domIX : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (SEQ_4.Incr (GOBOARD1.X_axis f)) := by
    rw [← FINSEQ_1.def3 hIX.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1lX⟩
  have h1domG : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (GoB_seq f) := by
    rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1, FINSEQ_1.def3 hIX.1.1]; exact h1domIX
  -- Incr(X_axis f).1 = X_axis(f).n
  have hx1_in : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) FUNCT_3.one ∈ RELAT_1.rng (GOBOARD1.X_axis f) :=
    hIX.2.1 ▸ (FUNCT_1.def3 hIX.1.1.1.2).mpr ⟨FUNCT_3.one, h1domIX, rfl⟩
  obtain ⟨m, hmX, hm_eq⟩ := (FUNCT_1.def3 hX.1.1.1.2).mp hx1_in
  have hm : m ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1, ← hX.2.1, FINSEQ_1.def3 hX.1.1]; exact hmX
  have hle1 : FUNCT_1.apply (GOBOARD1.X_axis f) n ≤ᵉ FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) FUNCT_3.one :=
    hm_eq ▸ hmin m hm
  have hxn_in : FUNCT_1.apply (GOBOARD1.X_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.X_axis f)) :=
    hIX.2.1.symm ▸ (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩
  obtain ⟨i, hi_dom, hi_eq⟩ := (FUNCT_1.def3 hIX.1.1.1.2).mp hxn_in
  have hiNat := mem_dom_isNat hIX.1.1 hi_dom
  have h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := ((FINSEQ_1.th1 hiNat).mp (FINSEQ_1.def3 hIX.1.1 ▸ hi_dom)).1
  have hle2 : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) FUNCT_3.one ≤ᵉ FUNCT_1.apply (GOBOARD1.X_axis f) n := by
    rw [hi_eq]
    rcases nat_lt_or_eq_of_le h1i with hlt | heq
    · exact (hIX.2.2.2 FUNCT_3.one i (realE one_isReal) (realE (nat_isReal hiNat)) h1domIX hi_dom hlt).1
    · rw [heq]; exact XXREAL_0.le_refl (realE ((XREAL_0.def1 _).mpr (hIX.1.2 _ ((FUNCT_1.def3 hIX.1.1.1.2).mpr ⟨i, hi_dom, rfl⟩))))
  have heq1 : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) FUNCT_3.one = FUNCT_1.apply (GOBOARD1.X_axis f) n :=
    XXREAL_0.th1 (realE ((XREAL_0.def1 _).mpr (hIX.1.2 _ ((FUNCT_1.def3 hIX.1.1.1.2).mpr ⟨FUNCT_3.one, h1domIX, rfl⟩))))
      (realE ((XREAL_0.def1 _).mpr (hX.1.2 _ ((FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩)))) hle2 hle1
  have hy_in : FUNCT_1.apply (GOBOARD1.Y_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.Y_axis f)) :=
    hIY.2.1.symm ▸ (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩
  obtain ⟨j, hj_dom, hj_eq⟩ := (FUNCT_1.def3 hIY.1.1.1.2).mp hy_in
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width (GoB_seq f)) := by rw [hG.2.2.1, FINSEQ_1.def3 hIY.1.1]; exact hj_dom
  have hL := MATRIX_1.Line_spec hG.1 h1domG
  have hj_L : j ∈ RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) FUNCT_3.one) := by
    rw [← FINSEQ_1.def3 hL.1.1, hL.2.1]; exact hj_seg
  refine (FUNCT_1.def3 hL.1.1.1.2).mpr ⟨j, hj_L, ?_⟩
  rw [hL.2.2.1 j hj_seg, hG.2.2.2 FUNCT_3.one j (ZFMISC_1.th87.mpr ⟨h1domG, hj_seg⟩), heq1, ← hj_eq, hX.2.2 n hnX, hY.2.2 n hnY]
  exact EUCLID.th53 (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, rfl⟩))

/-- `GOBOARD2:16` (`Th16`): a vertex maximizing `X_axis(f)` lies in `rng Line(GoB(f), len GoB(f))`. -/
theorem th16 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u}))
    (hn : n ∈ RELAT_1.dom f)
    (hmax : ∀ m, m ∈ RELAT_1.dom f → FUNCT_1.apply (GOBOARD1.X_axis f) m ≤ᵉ FUNCT_1.apply (GOBOARD1.X_axis f) n) :
    PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) (FINSEQ_1.len (GoB_seq f))) := by
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hneX := SEQ_4.incr_nonempty hX.1 (th9 hf hne)
  have hG := GoB_spec hIX.1 hIY.1 hneX
  have hnX : n ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have hnY : n ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have h1lX := nonEmpty_len_pos hIX.1.1 hneX
  have hlXNat := FINSEQ_1.len_isNatural hIX.1.1
  have hldomIX : FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.X_axis f)) ∈ RELAT_1.dom (SEQ_4.Incr (GOBOARD1.X_axis f)) := by
    rw [← FINSEQ_1.def3 hIX.1.1]; exact (FINSEQ_1.th1 hlXNat).mpr ⟨h1lX, XXREAL_0.le_refl (realE (nat_isReal hlXNat))⟩
  have hldomG : FINSEQ_1.len (GoB_seq f) ∈ RELAT_1.dom (GoB_seq f) := by
    rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1, FINSEQ_1.def3 hIX.1.1]; exact hldomIX
  have hxl_in : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) (FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.X_axis f))) ∈ RELAT_1.rng (GOBOARD1.X_axis f) :=
    hIX.2.1 ▸ (FUNCT_1.def3 hIX.1.1.1.2).mpr ⟨_, hldomIX, rfl⟩
  obtain ⟨m, hmX, hm_eq⟩ := (FUNCT_1.def3 hX.1.1.1.2).mp hxl_in
  have hm : m ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1, ← hX.2.1, FINSEQ_1.def3 hX.1.1]; exact hmX
  have hle1 : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) (FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.X_axis f))) ≤ᵉ FUNCT_1.apply (GOBOARD1.X_axis f) n :=
    hm_eq ▸ hmax m hm
  have hxn_in : FUNCT_1.apply (GOBOARD1.X_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.X_axis f)) :=
    hIX.2.1.symm ▸ (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩
  obtain ⟨i, hi_dom, hi_eq⟩ := (FUNCT_1.def3 hIX.1.1.1.2).mp hxn_in
  have hiNat := mem_dom_isNat hIX.1.1 hi_dom
  have hi_le : i ≤ᵉ FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.X_axis f)) := ((FINSEQ_1.th1 hiNat).mp (FINSEQ_1.def3 hIX.1.1 ▸ hi_dom)).2
  have hle2 : FUNCT_1.apply (GOBOARD1.X_axis f) n ≤ᵉ FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) (FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.X_axis f))) := by
    rw [hi_eq]
    rcases nat_lt_or_eq_of_le hi_le with hlt | heq
    · exact (hIX.2.2.2 i _ (realE (nat_isReal hiNat)) (realE (nat_isReal hlXNat)) hi_dom hldomIX hlt).1
    · rw [heq]; exact XXREAL_0.le_refl (realE ((XREAL_0.def1 _).mpr (hIX.1.2 _ ((FUNCT_1.def3 hIX.1.1.1.2).mpr ⟨_, hldomIX, rfl⟩))))
  have heql : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.X_axis f)) (FINSEQ_1.len (GoB_seq f)) = FUNCT_1.apply (GOBOARD1.X_axis f) n := by
    rw [hG.2.1]
    exact XXREAL_0.th1 (realE ((XREAL_0.def1 _).mpr (hIX.1.2 _ ((FUNCT_1.def3 hIX.1.1.1.2).mpr ⟨_, hldomIX, rfl⟩))))
      (realE ((XREAL_0.def1 _).mpr (hX.1.2 _ ((FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩)))) hle1 hle2
  have hy_in : FUNCT_1.apply (GOBOARD1.Y_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.Y_axis f)) :=
    hIY.2.1.symm ▸ (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩
  obtain ⟨j, hj_dom, hj_eq⟩ := (FUNCT_1.def3 hIY.1.1.1.2).mp hy_in
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width (GoB_seq f)) := by rw [hG.2.2.1, FINSEQ_1.def3 hIY.1.1]; exact hj_dom
  have hL := MATRIX_1.Line_spec hG.1 hldomG
  have hj_L : j ∈ RELAT_1.dom (MATRIX_1.Line TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) (FINSEQ_1.len (GoB_seq f))) := by
    rw [← FINSEQ_1.def3 hL.1.1, hL.2.1]; exact hj_seg
  refine (FUNCT_1.def3 hL.1.1.1.2).mpr ⟨j, hj_L, ?_⟩
  rw [hL.2.2.1 j hj_seg, hG.2.2.2 _ j (ZFMISC_1.th87.mpr ⟨hldomG, hj_seg⟩), heql, ← hj_eq, hX.2.2 n hnX, hY.2.2 n hnY]
  exact EUCLID.th53 (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, rfl⟩))

/-- `GOBOARD2:17` (`Th17`): a vertex minimizing `Y_axis(f)` lies in `rng Col(GoB(f), 1)`. -/
theorem th17 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u}))
    (hn : n ∈ RELAT_1.dom f)
    (hmin : ∀ m, m ∈ RELAT_1.dom f → FUNCT_1.apply (GOBOARD1.Y_axis f) n ≤ᵉ FUNCT_1.apply (GOBOARD1.Y_axis f) m) :
    PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) FUNCT_3.one) := by
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hneX := SEQ_4.incr_nonempty hX.1 (th9 hf hne)
  have hneY := SEQ_4.incr_nonempty hY.1 (th10 hf hne)
  have hG := GoB_spec hIX.1 hIY.1 hneX
  have hnX : n ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have hnY : n ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have h1lY := nonEmpty_len_pos hIY.1.1 hneY
  have h1domIY : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (SEQ_4.Incr (GOBOARD1.Y_axis f)) := by
    rw [← FINSEQ_1.def3 hIY.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1lY⟩
  have h1segG : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (MATRIX_1.width (GoB_seq f)) := by
    rw [hG.2.2.1, FINSEQ_1.def3 hIY.1.1]; exact h1domIY
  have hy1_in : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) FUNCT_3.one ∈ RELAT_1.rng (GOBOARD1.Y_axis f) :=
    hIY.2.1 ▸ (FUNCT_1.def3 hIY.1.1.1.2).mpr ⟨FUNCT_3.one, h1domIY, rfl⟩
  obtain ⟨m, hmY, hm_eq⟩ := (FUNCT_1.def3 hY.1.1.1.2).mp hy1_in
  have hm : m ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1, ← hY.2.1, FINSEQ_1.def3 hY.1.1]; exact hmY
  have hle1 : FUNCT_1.apply (GOBOARD1.Y_axis f) n ≤ᵉ FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) FUNCT_3.one :=
    hm_eq ▸ hmin m hm
  have hyn_in : FUNCT_1.apply (GOBOARD1.Y_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.Y_axis f)) :=
    hIY.2.1.symm ▸ (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩
  obtain ⟨j, hj_dom, hj_eq⟩ := (FUNCT_1.def3 hIY.1.1.1.2).mp hyn_in
  have hjNat := mem_dom_isNat hIY.1.1 hj_dom
  have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j := ((FINSEQ_1.th1 hjNat).mp (FINSEQ_1.def3 hIY.1.1 ▸ hj_dom)).1
  have hle2 : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) FUNCT_3.one ≤ᵉ FUNCT_1.apply (GOBOARD1.Y_axis f) n := by
    rw [hj_eq]
    rcases nat_lt_or_eq_of_le h1j with hlt | heq
    · exact (hIY.2.2.2 FUNCT_3.one j (realE one_isReal) (realE (nat_isReal hjNat)) h1domIY hj_dom hlt).1
    · rw [heq]; exact XXREAL_0.le_refl (realE ((XREAL_0.def1 _).mpr (hIY.1.2 _ ((FUNCT_1.def3 hIY.1.1.1.2).mpr ⟨j, hj_dom, rfl⟩))))
  have heq1 : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) FUNCT_3.one = FUNCT_1.apply (GOBOARD1.Y_axis f) n :=
    XXREAL_0.th1 (realE ((XREAL_0.def1 _).mpr (hIY.1.2 _ ((FUNCT_1.def3 hIY.1.1.1.2).mpr ⟨FUNCT_3.one, h1domIY, rfl⟩))))
      (realE ((XREAL_0.def1 _).mpr (hY.1.2 _ ((FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩)))) hle2 hle1
  have hx_in : FUNCT_1.apply (GOBOARD1.X_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.X_axis f)) :=
    hIX.2.1.symm ▸ (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩
  obtain ⟨i, hi_dom, hi_eq⟩ := (FUNCT_1.def3 hIX.1.1.1.2).mp hx_in
  have hi_G : i ∈ RELAT_1.dom (GoB_seq f) := by rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1, FINSEQ_1.def3 hIX.1.1]; exact hi_dom
  have hC := MATRIX_1.Col_spec hG.1 h1segG
  have hi_C : i ∈ RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) FUNCT_3.one) := by
    rw [← FINSEQ_1.def3 hC.1.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hi_G
  refine (FUNCT_1.def3 hC.1.1.1.2).mpr ⟨i, hi_C, ?_⟩
  rw [hC.2.2.1 i hi_G, hG.2.2.2 i FUNCT_3.one (ZFMISC_1.th87.mpr ⟨hi_G, h1segG⟩), ← hi_eq, heq1, hX.2.2 n hnX, hY.2.2 n hnY]
  exact EUCLID.th53 (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, rfl⟩))

/-- `GOBOARD2:18` (`Th18`): a vertex maximizing `Y_axis(f)` lies in `rng Col(GoB(f), width GoB(f))`. -/
theorem th18 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : f ≠ (∅ : TarskiSet.{u}))
    (hn : n ∈ RELAT_1.dom f)
    (hmax : ∀ m, m ∈ RELAT_1.dom f → FUNCT_1.apply (GOBOARD1.Y_axis f) m ≤ᵉ FUNCT_1.apply (GOBOARD1.Y_axis f) n) :
    PARTFUN1.apply_at f n ∈ RELAT_1.rng (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) (MATRIX_1.width (GoB_seq f))) := by
  have hX := GOBOARD1.X_axis_spec hf
  have hY := GOBOARD1.Y_axis_spec hf
  have hIX := SEQ_4.def21 hX.1
  have hIY := SEQ_4.def21 hY.1
  have hneX := SEQ_4.incr_nonempty hX.1 (th9 hf hne)
  have hneY := SEQ_4.incr_nonempty hY.1 (th10 hf hne)
  have hG := GoB_spec hIX.1 hIY.1 hneX
  have hnX : n ∈ RELAT_1.dom (GOBOARD1.X_axis f) := by rw [← FINSEQ_1.def3 hX.1.1, hX.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have hnY : n ∈ RELAT_1.dom (GOBOARD1.Y_axis f) := by rw [← FINSEQ_1.def3 hY.1.1, hY.2.1, FINSEQ_1.def3 hf.1]; exact hn
  have h1lY := nonEmpty_len_pos hIY.1.1 hneY
  have hlYNat := FINSEQ_1.len_isNatural hIY.1.1
  have hldomIY : FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.Y_axis f)) ∈ RELAT_1.dom (SEQ_4.Incr (GOBOARD1.Y_axis f)) := by
    rw [← FINSEQ_1.def3 hIY.1.1]; exact (FINSEQ_1.th1 hlYNat).mpr ⟨h1lY, XXREAL_0.le_refl (realE (nat_isReal hlYNat))⟩
  have hwsegG : MATRIX_1.width (GoB_seq f) ∈ FINSEQ_1.Seg (MATRIX_1.width (GoB_seq f)) := by
    rw [hG.2.2.1, FINSEQ_1.def3 hIY.1.1]; exact hldomIY
  have hyl_in : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) (FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.Y_axis f))) ∈ RELAT_1.rng (GOBOARD1.Y_axis f) :=
    hIY.2.1 ▸ (FUNCT_1.def3 hIY.1.1.1.2).mpr ⟨_, hldomIY, rfl⟩
  obtain ⟨m, hmY, hm_eq⟩ := (FUNCT_1.def3 hY.1.1.1.2).mp hyl_in
  have hm : m ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1, ← hY.2.1, FINSEQ_1.def3 hY.1.1]; exact hmY
  have hle1 : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) (FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.Y_axis f))) ≤ᵉ FUNCT_1.apply (GOBOARD1.Y_axis f) n :=
    hm_eq ▸ hmax m hm
  have hyn_in : FUNCT_1.apply (GOBOARD1.Y_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.Y_axis f)) :=
    hIY.2.1.symm ▸ (FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩
  obtain ⟨j, hj_dom, hj_eq⟩ := (FUNCT_1.def3 hIY.1.1.1.2).mp hyn_in
  have hjNat := mem_dom_isNat hIY.1.1 hj_dom
  have hj_le : j ≤ᵉ FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.Y_axis f)) := ((FINSEQ_1.th1 hjNat).mp (FINSEQ_1.def3 hIY.1.1 ▸ hj_dom)).2
  have hle2 : FUNCT_1.apply (GOBOARD1.Y_axis f) n ≤ᵉ FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) (FINSEQ_1.len (SEQ_4.Incr (GOBOARD1.Y_axis f))) := by
    rw [hj_eq]
    rcases nat_lt_or_eq_of_le hj_le with hlt | heq
    · exact (hIY.2.2.2 j _ (realE (nat_isReal hjNat)) (realE (nat_isReal hlYNat)) hj_dom hldomIY hlt).1
    · rw [heq]; exact XXREAL_0.le_refl (realE ((XREAL_0.def1 _).mpr (hIY.1.2 _ ((FUNCT_1.def3 hIY.1.1.1.2).mpr ⟨_, hldomIY, rfl⟩))))
  have heql : FUNCT_1.apply (SEQ_4.Incr (GOBOARD1.Y_axis f)) (MATRIX_1.width (GoB_seq f)) = FUNCT_1.apply (GOBOARD1.Y_axis f) n := by
    rw [hG.2.2.1]
    exact XXREAL_0.th1 (realE ((XREAL_0.def1 _).mpr (hIY.1.2 _ ((FUNCT_1.def3 hIY.1.1.1.2).mpr ⟨_, hldomIY, rfl⟩))))
      (realE ((XREAL_0.def1 _).mpr (hY.1.2 _ ((FUNCT_1.def3 hY.1.1.1.2).mpr ⟨n, hnY, rfl⟩)))) hle1 hle2
  have hx_in : FUNCT_1.apply (GOBOARD1.X_axis f) n ∈ RELAT_1.rng (SEQ_4.Incr (GOBOARD1.X_axis f)) :=
    hIX.2.1.symm ▸ (FUNCT_1.def3 hX.1.1.1.2).mpr ⟨n, hnX, rfl⟩
  obtain ⟨i, hi_dom, hi_eq⟩ := (FUNCT_1.def3 hIX.1.1.1.2).mp hx_in
  have hi_G : i ∈ RELAT_1.dom (GoB_seq f) := by rw [← FINSEQ_1.def3 hG.1.1.1, hG.2.1, FINSEQ_1.def3 hIX.1.1]; exact hi_dom
  have hC := MATRIX_1.Col_spec hG.1 hwsegG
  have hi_C : i ∈ RELAT_1.dom (MATRIX_1.Col TOPREAL1.TOP_REAL_2.{u}.carrier (GoB_seq f) (MATRIX_1.width (GoB_seq f))) := by
    rw [← FINSEQ_1.def3 hC.1.1, hC.2.1, FINSEQ_1.def3 hG.1.1.1]; exact hi_G
  refine (FUNCT_1.def3 hC.1.1.1.2).mpr ⟨i, hi_C, ?_⟩
  rw [hC.2.2.1 i hi_G, hG.2.2.2 i _ (ZFMISC_1.th87.mpr ⟨hi_G, hwsegG⟩), ← hi_eq, heql, hX.2.2 n hnX, hY.2.2 n hnY]
  exact EUCLID.th53 (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, rfl⟩))

end GOBOARD2
end