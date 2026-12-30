module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.SQUARE_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.INT_2
public import MizarCCL.NAT_D
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.RVSUM_1

/-!
# NEWTON — Factorial and Newton Coefficients

Lean 4 translation of vendor/mml/newton.miz (index 96 of 368).

Translates all 89 numbered theorems (th1–th89, 0 canceled), all 8 definitions
(pow / def1, fact / def2, choose / def3, inPower / def4, newtonCoeff / def5,
SetPrimes / def6, SetPrimenumber / def7, primenumber / def8), the isPrime mode,
all 5 redefinitions, and the Euclidean-algorithm scheme sch_Euklides9.
-/

@[expose] public section

namespace NEWTON

open TarskiSet
open scoped XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Basic numeric & sequence helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

noncomputable def sep (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)

theorem mem_sep (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation A P) x

private theorem int_isReal {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : XREAL_0.isReal i :=
  NUMBERS.th15 _ hi

private theorem int_isComplex {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : XCMPLX_0.isComplex i :=
  XCMPLX_0.real_isComplex (int_isReal hi)

private theorem nat_isInteger {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : INT_1.isInteger n :=
  NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn)

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  int_isReal (nat_isInteger hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  int_isComplex (nat_isInteger hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem zero_isInteger : INT_1.isInteger (∅ : TarskiSet.{u}) :=
  nat_isInteger zero_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  nat_isReal zero_isNatural

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  nat_isComplex zero_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem one_isInteger : INT_1.isInteger (FUNCT_3.one : TarskiSet.{u}) :=
  nat_isInteger one_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  nat_isReal one_isNatural

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  nat_isComplex one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem two_isInteger : INT_1.isInteger (XCMPLX_1.two : TarskiSet.{u}) :=
  nat_isInteger two_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  nat_isReal two_isNatural

private theorem two_isComplex : XCMPLX_0.isComplex (XCMPLX_1.two : TarskiSet.{u}) :=
  nat_isComplex two_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem add_zero_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    z +ᶜ ∅ = z := by
  obtain ⟨r, s, hr, hs, hEq⟩ := ARYTM_0.th9 hz
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  rw [hEq, XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0R h0R, ARYTM_0.th11 hr h0R rfl, ARYTM_0.th11 hs h0R rfl]

private theorem zero_add_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    ∅ +ᶜ z = z := by
  rw [XCMPLX_0.add_comm zero_isComplex hz, add_zero_c hz]

private theorem mul_one_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    z *ᶜ FUNCT_3.one = z := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
  have h1R : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp one_isReal
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  have h1C : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1C, XCMPLX_0.mul_mkComplex hr hs h1R h0R,
      ARYTM_0.th19 hr h1R rfl, ARYTM_0.th12 hs h0R rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr h0R rfl, ARYTM_0.th12 hr h0R rfl,
      ARYTM_0.th19 hs h1R rfl, ARYTM_0.add_comm h0R hs, ARYTM_0.th11 hs h0R rfl]

private theorem one_mul_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    FUNCT_3.one *ᶜ z = z := by
  rw [XCMPLX_0.mul_comm one_isComplex hz, mul_one_c hz]

private theorem mul_zero_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    z *ᶜ ∅ = ∅ := by
  have h := XCMPLX_1.th8 hz zero_isComplex zero_isComplex
  rw [add_zero_c zero_isComplex] at h
  have hz0 := XCMPLX_0.mul_isComplex hz zero_isComplex
  have h3 : (∅ : TarskiSet.{u}) +ᶜ (z *ᶜ ∅) = (z *ᶜ ∅) +ᶜ (z *ᶜ ∅) := by
    rw [XCMPLX_0.add_comm zero_isComplex hz0, add_zero_c hz0]; exact h
  exact (XCMPLX_1.th2 zero_isComplex hz0 hz0 h3).symm

private theorem sub_zero_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    z -ᶜ ∅ = z := by
  have h := XCMPLX_1.th26 hz zero_isComplex
  rw [add_zero_c hz] at h
  exact h.symm

private theorem zero_mul_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    ∅ *ᶜ z = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex hz, mul_zero_c hz]

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  exact NAT_1.th38 one_isNatural

private theorem two_eq_num2 : (XCMPLX_1.two : TarskiSet.{u}) = CARD_1.num2 := by
  have h1 : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
    apply eq_of_mem; intro x
    show x ∈ ORDINAL1.succ (∅ : TarskiSet.{u}) ↔ x ∈ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id, Or.inr⟩
  show ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ CARD_1.num1
  rw [h1]

private theorem nat_lt_succ {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a <ᵉ a +ᶜ FUNCT_3.one :=
  NAT_1.th16 one_isNatural ha (fun h => zero_lt_one.2 h.symm)

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (XCMPLX_1.two : TarskiSet.{u}) := by
  rw [two_eq_one_add_one]
  exact NAT_1.th16 one_isNatural one_isNatural (fun h => zero_lt_one.2 h.symm)

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two : TarskiSet.{u}) :=
  ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal zero_isReal) (XXREAL_0.real_isExtReal one_isReal)
    (XXREAL_0.real_isExtReal two_isReal) zero_lt_one.1 one_lt_two.1,
   fun h => one_lt_two.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal one_isReal)
    (XXREAL_0.real_isExtReal two_isReal) one_lt_two.1 (h ▸ zero_lt_one.1))⟩

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (XXREAL_0.real_isExtReal ha)

private theorem le_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1 h2

private theorem lt_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2.1, fun heq =>
    h1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1.1 (heq ▸ h2.1))⟩

private theorem le_lt_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun heq =>
    h2.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h2.1 (heq ▸ h1))⟩

private theorem lt_le_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun heq =>
    h1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1.1 (heq ▸ h2))⟩



private theorem nat_sub_isNatural {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) (hkn : k ≤ᵉ n) :
    ORDINAL1.isNatural (n -ᶜ k) := by
  obtain ⟨m, hm, heq⟩ := NAT_1.th10 hk hn hkn
  have hsub : n -ᶜ k = m := by
    rw [heq, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hm),
        ← XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex hk)]
  rw [hsub]; exact hm

private theorem nat_lt_iff_add_one_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a <ᵉ b ↔ a +ᶜ FUNCT_3.one ≤ᵉ b := by
  constructor
  · intro hab
    have hb0 : b ≠ ∅ := fun h => by
      subst h
      exact hab.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal ha)) (XXREAL_0.real_isExtReal zero_isReal) hab.1 (NAT_1.th2 ha))
    obtain ⟨m, hm, hbm⟩ := (NAT_1.th6 hb).resolve_left hb0
    have ham : a ≤ᵉ m := (NAT_1.th13 ha hm).mp (hbm ▸ hab)
    have hle := (XREAL_1.th6 (nat_isReal ha) (nat_isReal hm) one_isReal).mp ham
    rwa [← hbm] at hle
  · intro h
    exact lt_le_trans_r (nat_isReal ha) (nat_isReal (NAT_1.add_isNatural ha one_isNatural))
      (nat_isReal hb) (nat_lt_succ ha) h

private theorem nat_ge_one_of_ne_zero {n : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n := by
  have h0 : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hn, fun h => hne h.symm⟩
  have h1 := (nat_lt_iff_add_one_le zero_isNatural hn).mp h0
  rwa [zero_add_c one_isComplex] at h1

private theorem nat_pos_of_ne_zero {n : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) : (∅ : TarskiSet.{u}) <ᵉ n :=
  ⟨NAT_1.th2 hn, fun h => hne h.symm⟩

private theorem isFinSeqOf_REAL_of_NAT {F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.NAT F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL F :=
  ⟨hF.1, fun x hx => (XREAL_0.def1 _).mp (XREAL_0.natural_isReal ((ORDINAL1.def12 x).mp (hF.2 x hx)))⟩

private theorem isFinSeqOf_COMPLEX_of_REAL {F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F :=
  ⟨hF.1, fun x hx => XREAL_0.real_isComplex ((XREAL_0.def1 _).mpr (hF.2 x hx))⟩

private theorem idseq_isFinSeqOf_REAL {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_2.idseq n) :=
  isFinSeqOf_REAL_of_NAT (FINSEQ_2.idseq_isFinSequenceOf_NAT hn)

private theorem constSeq_isFinSeqOf {n D d : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq n d) :=
  ((FINSEQ_2.mem_tuplesOn_iff n D _).mp (FINSEQ_2.th112 hn hd)).1

private theorem singleton_len (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem singleton_apply (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem concat_isFinSeqOf {D F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat F G) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hF.1 hG.1, fun y hy => ?_⟩
  rw [FINSEQ_1.th31 hF.1 hG.1] at hy
  rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
  · exact hF.2 y h1
  · exact hG.2 y h2

/-! ## Segments and scalar-product lengths (Th1–Th3) -/

/-- NEWTON:1 (Th1) — n >= 1 -> Seg n = {1} U {k in NAT | 1 < k & k < n} U {n}. -/
theorem th1 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n) :
    FINSEQ_1.Seg n =
      ((TARSKI.singleton (FUNCT_3.one : TarskiSet.{u}) ∪
        sep NUMBERS.NAT (fun k => (FUNCT_3.one : TarskiSet.{u}) <ᵉ k ∧ k <ᵉ n)) ∪
       TARSKI.singleton n) := by
  refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have ⟨hxN, h1x, hxn⟩ := (FINSEQ_1.def1 n x).mp hx
    by_cases he1 : x = FUNCT_3.one
    · rw [he1]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))))
    · by_cases hen : x = n
      · rw [hen]
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
      · refine (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ?_)))
        exact (mem_sep _ _ _).mpr ⟨(ORDINAL1.def12 x).mpr hxN, ⟨h1x, fun h => he1 h.symm⟩, ⟨hxn, hen⟩⟩
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with hL | hR
    · rcases (XBOOLE_0.def3 _ _ _).mp hL with h1' | hm
      · rw [(TARSKI.def1 _ _).mp h1']
        exact (FINSEQ_1.def1 n _).mpr ⟨one_isNatural, le_refl_r one_isReal, h1⟩
      · have ⟨hxN, h1x, hxn⟩ := (mem_sep _ _ _).mp hm
        exact (FINSEQ_1.def1 n x).mpr ⟨(ORDINAL1.def12 x).mp hxN, h1x.1, hxn.1⟩
    · rw [(TARSKI.def1 _ _).mp hR]
      exact (FINSEQ_1.def1 n n).mpr ⟨hn, h1, le_refl_r (nat_isReal hn)⟩

/-- NEWTON:2 (Th2) — len (a * F) = len F. -/
theorem th2 {a F : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    FINSEQ_1.len (VALUED_1.smul a F) = FINSEQ_1.len F := by
  have hsf := RVSUM_1.smul_isFinSeqOf_REAL ha hF
  exact FINSEQ_1.len_eq_of_dom hsf.1 (FINSEQ_1.len_isNatural hF.1)
    (by rw [VALUED_1.def5_dom, ← FINSEQ_1.def3 hF.1])

/-- NEWTON:3 — dom G = dom (a * G). -/
theorem th3 {a G : TarskiSet.{u}} (_ha : XREAL_0.isReal a)
    (_hG : FINSEQ_1.isFinSequenceOf NUMBERS.REAL G) :
    RELAT_1.dom G = RELAT_1.dom (VALUED_1.smul a G) :=
  (VALUED_1.def5_dom a G).symm

/-! ## Powers x |^ n (Def1, Th4–Th11) -/

/-- NEWTON:def 1 — x |^ n = Product (n |-> x). -/
noncomputable def pow (x n : TarskiSet.{u}) : TarskiSet.{u} :=
  RVSUM_1.Product (FINSEQ_2.constSeq n x)

/-- NEWTON:def 1 characterization. -/
theorem def1 (x n : TarskiSet.{u}) :
    pow x n = RVSUM_1.Product (FINSEQ_2.constSeq n x) := rfl

/-- x |^ n is complex for complex x and natural n. -/
theorem pow_isComplex {x n : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x)
    (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex (pow x n) :=
  RVSUM_1.Product_isComplex (constSeq_isFinSeqOf hn hx)

/-- NEWTON redefinition: x |^ n is real for real x and natural n. -/
theorem pow_isReal {x n : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hn : ORDINAL1.isNatural n) : XREAL_0.isReal (pow x n) := by
  have h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_2.constSeq n x) :=
    constSeq_isFinSeqOf hn ((XREAL_0.def1 _).mp hx)
  exact RVSUM_1.Product_isReal h1

/-- NEWTON:4 — z |^ 0 = 1. -/
theorem th4 (z : TarskiSet.{u}) : pow z (∅ : TarskiSet.{u}) = FUNCT_3.one := by
  unfold pow
  rw [FINSEQ_2.th58 z]
  exact RVSUM_1.th94

/-- NEWTON:5 (Th5) — z |^ 1 = z. -/
theorem th5 {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    pow z (FUNCT_3.one : TarskiSet.{u}) = z := by
  unfold pow
  rw [FINSEQ_2.th59 z]
  exact RVSUM_1.th95 hz

/-- NEWTON:6 (Th6) — z |^ (s + 1) = (z |^ s) * z. -/
theorem th6 {z s : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z)
    (hs : ORDINAL1.isNatural s) :
    pow z (s +ᶜ FUNCT_3.one) = pow z s *ᶜ z := by
  unfold pow
  rw [FINSEQ_2.th60 hs z]
  exact RVSUM_1.th96 (constSeq_isFinSeqOf hs hz) hz

/-- Cluster: x |^ n is natural for natural x, n. -/
theorem pow_isNatural {x n : TarskiSet.{u}} (hx : ORDINAL1.isNatural x)
    (hn : ORDINAL1.isNatural n) : ORDINAL1.isNatural (pow x n) := by
  have hxC := nat_isComplex hx
  refine NAT_1.sch_NatInd (fun k => ORDINAL1.isNatural (pow x k)) ?_ ?_ n hn
  · rw [th4]; exact one_isNatural
  · intro k hk ih
    rw [th6 hxC hk]
    exact NAT_1.mul_isNatural ih hx

/-- NEWTON:7 — (x * y) |^ s = (x |^ s) * (y |^ s). -/
theorem th7 {x y s : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x)
    (hy : XCMPLX_0.isComplex y) (hs : ORDINAL1.isNatural s) :
    pow (x *ᶜ y) s = pow x s *ᶜ pow y s := by
  unfold pow
  exact RVSUM_1.th113 hs hx hy

/-- NEWTON:8 (Th8) — x |^ (s + t) = (x |^ s) * (x |^ t). -/
theorem th8 {x s t : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x)
    (hs : ORDINAL1.isNatural s) (ht : ORDINAL1.isNatural t) :
    pow x (s +ᶜ t) = pow x s *ᶜ pow x t := by
  unfold pow
  rw [FINSEQ_2.th123 hs ht x]
  exact RVSUM_1.th97 (constSeq_isFinSeqOf hs hx) (constSeq_isFinSeqOf ht hx)

/-- NEWTON:9 — (x |^ s) |^ t = x |^ (s * t). -/
theorem th9 {x s t : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x)
    (hs : ORDINAL1.isNatural s) (ht : ORDINAL1.isNatural t) :
    pow (pow x s) t = pow x (s *ᶜ t) := by
  refine NAT_1.sch_NatInd (fun k => pow (pow x s) k = pow x (s *ᶜ k)) ?_ ?_ t ht
  · rw [th4, mul_zero_c (nat_isComplex hs), th4]
  · intro k hk ih
    rw [th6 (pow_isComplex hx hs) hk, ih,
        XCMPLX_1.th8 (nat_isComplex hs) (nat_isComplex hk) one_isComplex,
        mul_one_c (nat_isComplex hs),
        th8 hx (NAT_1.mul_isNatural hs hk) hs]

/-- NEWTON:10 (Th10) — 1 |^ s = 1. -/
theorem th10 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    pow (FUNCT_3.one : TarskiSet.{u}) s = FUNCT_3.one := by
  refine NAT_1.sch_NatInd (fun k => pow (FUNCT_3.one : TarskiSet.{u}) k = FUNCT_3.one) ?_ ?_ s hs
  · exact th4 _
  · intro k hk ih
    rw [th6 one_isComplex hk, ih, mul_one_c one_isComplex]

/-- NEWTON:11 (Th11) — s >= 1 -> 0 |^ s = 0. -/
theorem th11 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ s) :
    pow (∅ : TarskiSet.{u}) s = ∅ := by
  have hm := nat_sub_isNatural hs one_isNatural h1
  have hseq : s = (s -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
    XCMPLX_1.th27 (nat_isComplex hs) one_isComplex
  rw [hseq, th6 zero_isComplex hm, mul_zero_c (pow_isComplex zero_isComplex hm)]

/-! ## Factorial n! (Def2, Th12–Th18) -/

/-- NEWTON:def 2 — n! = Product (idseq n). -/
noncomputable def fact (n : TarskiSet.{u}) : TarskiSet.{u} :=
  RVSUM_1.Product (FINSEQ_2.idseq n)

/-- NEWTON:def 2 characterization. -/
theorem def2 (n : TarskiSet.{u}) : fact n = RVSUM_1.Product (FINSEQ_2.idseq n) := rfl

/-- n! is real for natural n. -/
theorem fact_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal (fact n) :=
  RVSUM_1.Product_isReal (idseq_isFinSeqOf_REAL hn)

/-- NEWTON:12 (Th12) — 0! = 1. -/
theorem th12 : fact (∅ : TarskiSet.{u}) = FUNCT_3.one := by
  unfold fact
  have h0 : FINSEQ_2.idseq (∅ : TarskiSet.{u}) = ∅ := by
    have hdom : RELAT_1.dom (FINSEQ_2.idseq (∅ : TarskiSet.{u})) = ∅ := by
      rw [← FINSEQ_1.def3 (FINSEQ_2.idseq_isFinSequence zero_isNatural), FINSEQ_2.idseq_len zero_isNatural]
      refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
      have ⟨hxN, h1x, hx0⟩ := (FINSEQ_1.def1 ∅ x).mp hx
      have h10 := le_trans_r one_isReal (nat_isReal hxN) zero_isReal h1x hx0
      exact (zero_lt_one.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal zero_isReal) (XXREAL_0.real_isExtReal one_isReal) zero_lt_one.1 h10)).elim
    refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
    obtain ⟨a, b, rfl⟩ := (FINSEQ_2.idseq_isFinSequence zero_isNatural).1.1 z hz
    have ha : a ∈ RELAT_1.dom (FINSEQ_2.idseq (∅ : TarskiSet.{u})) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    rw [hdom] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim
  rw [h0]
  exact RVSUM_1.th94

/-- NEWTON:13 — 1! = 1. -/
theorem th13 : fact (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one := by
  unfold fact
  rw [FINSEQ_2.th50]
  exact RVSUM_1.th95 one_isComplex

/-- NEWTON:14 — 2! = 2. -/
theorem th14 : fact (XCMPLX_1.two : TarskiSet.{u}) = XCMPLX_1.two := by
  unfold fact
  have h2 : (XCMPLX_1.two : TarskiSet.{u}) = CARD_1.num2 := two_eq_num2
  rw [h2, FINSEQ_2.th52, ← h2, RVSUM_1.th99 one_isComplex two_isComplex, one_mul_c two_isComplex]

/-- NEWTON:15 (Th15) — (s + 1)! = s! * (s + 1). -/
theorem th15 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    fact (s +ᶜ FUNCT_3.one) = fact s *ᶜ (s +ᶜ FUNCT_3.one) := by
  unfold fact
  rw [FINSEQ_2.th51 hs]
  exact RVSUM_1.th96 (isFinSeqOf_COMPLEX_of_REAL (idseq_isFinSeqOf_REAL hs))
    (nat_isComplex (NAT_1.add_isNatural hs one_isNatural))

/-- NEWTON:16 (Th16) — s! in NAT. -/
theorem th16 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    fact s ∈ NUMBERS.NAT := by
  refine (ORDINAL1.def12 _).mpr ?_
  refine NAT_1.sch_NatInd (fun k => ORDINAL1.isNatural (fact k)) ?_ ?_ s hs
  · rw [th12]; exact one_isNatural
  · intro k hk ih
    rw [th15 hk]
    exact NAT_1.mul_isNatural ih (NAT_1.add_isNatural hk one_isNatural)

/-- s! is natural for natural s. -/
theorem fact_isNatural {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    ORDINAL1.isNatural (fact s) :=
  (ORDINAL1.def12 _).mp (th16 hs)

/-- NEWTON:17 (Th17) — s! > 0. -/
theorem th17 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    (∅ : TarskiSet.{u}) <ᵉ fact s := by
  refine NAT_1.sch_NatInd (fun k => (∅ : TarskiSet.{u}) <ᵉ fact k) ?_ ?_ s hs
  · rw [th12]; exact zero_lt_one
  · intro k hk ih
    rw [th15 hk]
    have hk1 : (∅ : TarskiSet.{u}) <ᵉ k +ᶜ FUNCT_3.one :=
      le_lt_trans_r zero_isReal (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural))
        (NAT_1.th2 hk) (nat_lt_succ hk)
    exact XREAL_1.th129 (fact_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) ih hk1

/-- NEWTON:18 — (s!) * (t!) <> 0. -/
theorem th18 {s t : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (ht : ORDINAL1.isNatural t) : fact s *ᶜ fact t ≠ ∅ := by
  have hp := XREAL_1.th129 (fact_isReal hs) (fact_isReal ht) (th17 hs) (th17 ht)
  exact fun h => hp.2 h.symm

/-! ## Binomial coefficients n choose k (Def3, Th19–Th26) -/

/-- NEWTON:def 3 — Binomial coefficient n choose k:
n! / (k! * (n - k)!) if k <= n, else 0. -/
noncomputable def choose (n k : TarskiSet.{u}) : TarskiSet.{u} :=
  if k ≤ᵉ n then fact n /ᶜ (fact k *ᶜ fact (n -ᶜ k)) else ∅

/-- NEWTON:def 3 characterization when k <= n. -/
theorem def3_le {n k l : TarskiSet.{u}} (hkn : k ≤ᵉ n) (hl : l = n -ᶜ k) :
    choose n k = fact n /ᶜ (fact k *ᶜ fact l) := by
  unfold choose
  rw [ite_eq_left hkn, hl]

/-- NEWTON:def 3 characterization when n < k. -/
theorem def3_gt {n k : TarskiSet.{u}} (hn : XREAL_0.isReal n) (hk : XREAL_0.isReal k)
    (hnk : n <ᵉ k) : choose n k = ∅ := by
  unfold choose
  have hnot : ¬ (k ≤ᵉ n) := fun h => hnk.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal hn) (XXREAL_0.real_isExtReal hk) hnk.1 h)
  rw [ite_eq_right hnot]

/-- NEWTON redefinition: n choose k is real. -/
theorem choose_isReal {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hk : ORDINAL1.isNatural k) : XREAL_0.isReal (choose n k) := by
  unfold choose
  by_cases hkn : k ≤ᵉ n
  · rw [ite_eq_left hkn]
    exact XREAL_0.div_isReal (fact_isReal hn)
      (XREAL_0.mul_isReal (fact_isReal hk) (fact_isReal (nat_sub_isNatural hn hk hkn)))
  · rw [ite_eq_right hkn]; exact zero_isReal

/-- NEWTON:19 (Th19) — s choose 0 = 1. -/
theorem th19 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    choose s (∅ : TarskiSet.{u}) = FUNCT_3.one := by
  have h0s : (∅ : TarskiSet.{u}) ≤ᵉ s := NAT_1.th2 hs
  rw [def3_le h0s (sub_zero_c (nat_isComplex hs)).symm, th12,
      one_mul_c (XREAL_0.real_isComplex (fact_isReal hs)),
      XCMPLX_1.th60 (XREAL_0.real_isComplex (fact_isReal hs)) (fun h => (th17 hs).2 h.symm)]

/-- NEWTON:20 (Th20) — t <= s & r = s - t -> s choose t = s choose r. -/
theorem th20 {s t r : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (ht : ORDINAL1.isNatural t) (hts : t ≤ᵉ s) (hr : r = s -ᶜ t) :
    choose s t = choose s r := by
  have hrN : ORDINAL1.isNatural r := hr ▸ nat_sub_isNatural hs ht hts
  have hrs : r ≤ᵉ s := by
    rw [hr]
    have h1 := XREAL_1.th7 (XREAL_0.sub_isReal (nat_isReal hs) (nat_isReal ht))
      (XREAL_0.sub_isReal (nat_isReal hs) (nat_isReal ht)) zero_isReal (nat_isReal ht)
      (le_refl_r (XREAL_0.sub_isReal (nat_isReal hs) (nat_isReal ht))) (NAT_1.th2 ht)
    rw [add_zero_c (XCMPLX_0.sub_isComplex (nat_isComplex hs) (nat_isComplex ht)),
        ← XCMPLX_1.th27 (nat_isComplex hs) (nat_isComplex ht)] at h1
    exact h1
  have hsr : t = s -ᶜ r := by
    rw [hr, XCMPLX_1.th18 (nat_isComplex hs) (nat_isComplex ht)]
  rw [def3_le hts hr, def3_le hrs hsr,
      XCMPLX_0.mul_comm (XREAL_0.real_isComplex (fact_isReal ht)) (XREAL_0.real_isComplex (fact_isReal hrN))]

/-- NEWTON:21 (Th21) — s choose s = 1. -/
theorem th21 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    choose s s = FUNCT_3.one := by
  rw [th20 hs hs (le_refl_r (nat_isReal hs)) (XCMPLX_1.th14 (nat_isComplex hs)).symm]
  exact th19 hs

/-- NEWTON:22 (Th22) — Pascal's identity:
(t + 1) choose (s + 1) = (t choose (s + 1)) + (t choose s). -/
theorem th22 {s t : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (ht : ORDINAL1.isNatural t) :
    choose (t +ᶜ FUNCT_3.one) (s +ᶜ FUNCT_3.one) =
      choose t (s +ᶜ FUNCT_3.one) +ᶜ choose t s := by
  have hs1 : ORDINAL1.isNatural (s +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hs one_isNatural
  have ht1 : ORDINAL1.isNatural (t +ᶜ FUNCT_3.one) := NAT_1.add_isNatural ht one_isNatural
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hs)) (XXREAL_0.real_isExtReal (nat_isReal ht)) with hst | hts
  · by_cases heq : s = t
    · subst heq
      have hgt : s <ᵉ s +ᶜ FUNCT_3.one := nat_lt_succ hs
      rw [th21 hs1, def3_gt (nat_isReal hs) (nat_isReal hs1) hgt, th21 hs, zero_add_c one_isComplex]
    · have hslt : s <ᵉ t := ⟨hst, heq⟩
      have hs1t : s +ᶜ FUNCT_3.one ≤ᵉ t := (nat_lt_iff_add_one_le hs ht).mp hslt
      have hs1t1 : s +ᶜ FUNCT_3.one ≤ᵉ t +ᶜ FUNCT_3.one :=
        (XREAL_1.th6 (nat_isReal hs) (nat_isReal ht) one_isReal).mp hst
      let l := t -ᶜ (s +ᶜ FUNCT_3.one)
      have hlN : ORDINAL1.isNatural l := nat_sub_isNatural ht hs1 hs1t
      have hl1 : l +ᶜ FUNCT_3.one = t -ᶜ s := by
        show (t -ᶜ (s +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one = t -ᶜ s
        rw [XCMPLX_1.th36 (nat_isComplex ht) (nat_isComplex hs) one_isComplex,
            ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex (nat_isComplex ht) (nat_isComplex hs)) one_isComplex]
      have hl2 : l +ᶜ FUNCT_3.one = (t +ᶜ FUNCT_3.one) -ᶜ (s +ᶜ FUNCT_3.one) := by
        rw [hl1, XCMPLX_0.add_comm (nat_isComplex hs) one_isComplex,
            XCMPLX_1.th36 (nat_isComplex ht1) one_isComplex (nat_isComplex hs),
            ← XCMPLX_1.th26 (nat_isComplex ht) one_isComplex]
      have hftC := XREAL_0.real_isComplex (fact_isReal ht)
      have hfsC := XREAL_0.real_isComplex (fact_isReal hs)
      have hflC := XREAL_0.real_isComplex (fact_isReal hlN)
      have hfs1C := XREAL_0.real_isComplex (fact_isReal hs1)
      have hfl1C := XREAL_0.real_isComplex (fact_isReal (NAT_1.add_isNatural hlN one_isNatural))
      have hs1C := nat_isComplex hs1
      have hl1C := nat_isComplex (NAT_1.add_isNatural hlN one_isNatural)
      rw [def3_le hs1t1 hl2, def3_le hs1t rfl, def3_le hst hl1]
      have hsum_sl : (l +ᶜ FUNCT_3.one) +ᶜ (s +ᶜ FUNCT_3.one) = t +ᶜ FUNCT_3.one := by
        rw [hl1, XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (nat_isComplex ht) (nat_isComplex hs)) (nat_isComplex hs) one_isComplex,
            ← XCMPLX_1.th27 (nat_isComplex ht) (nat_isComplex hs)]
      have hA : fact t /ᶜ (fact (s +ᶜ FUNCT_3.one) *ᶜ fact l) =
          (fact t *ᶜ (l +ᶜ FUNCT_3.one)) /ᶜ (fact (s +ᶜ FUNCT_3.one) *ᶜ fact (l +ᶜ FUNCT_3.one)) := by
        have hne_lp : l +ᶜ FUNCT_3.one ≠ ∅ :=
          fun h => (le_lt_trans_r zero_isReal (nat_isReal hlN) (nat_isReal (NAT_1.add_isNatural hlN one_isNatural))
            (NAT_1.th2 hlN) (nat_lt_succ hlN)).2 h.symm
        rw [th15 hlN, XCMPLX_1.th4 hfs1C hflC hl1C,
            ← XCMPLX_1.th91 hftC (XCMPLX_0.mul_isComplex hfs1C hflC) hl1C hne_lp]
      have hB : fact t /ᶜ (fact s *ᶜ fact (l +ᶜ FUNCT_3.one)) =
          (fact t *ᶜ (s +ᶜ FUNCT_3.one)) /ᶜ (fact (s +ᶜ FUNCT_3.one) *ᶜ fact (l +ᶜ FUNCT_3.one)) := by
        have hne_sp : s +ᶜ FUNCT_3.one ≠ ∅ :=
          fun h => (le_lt_trans_r zero_isReal (nat_isReal hs) (nat_isReal hs1)
            (NAT_1.th2 hs) (nat_lt_succ hs)).2 h.symm
        rw [th15 hs,
            XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex hfsC hs1C) hfl1C,
            XCMPLX_1.th4 hfl1C hfsC hs1C,
            XCMPLX_0.mul_comm hfl1C hfsC,
            ← XCMPLX_1.th91 hftC (XCMPLX_0.mul_isComplex hfsC hfl1C) hs1C hne_sp]
      rw [hA, hB, XCMPLX_1.th62 (XCMPLX_0.mul_isComplex hftC hl1C) (XCMPLX_0.mul_isComplex hftC hs1C)
            (XCMPLX_0.mul_isComplex hfs1C hfl1C),
          ← XCMPLX_1.th8 hftC hl1C hs1C, hsum_sl, ← th15 ht]
  · by_cases heq : t = s
    · subst heq
      have hgt : t <ᵉ t +ᶜ FUNCT_3.one := nat_lt_succ ht
      rw [th21 ht1, def3_gt (nat_isReal ht) (nat_isReal ht1) hgt, th21 ht, zero_add_c one_isComplex]
    · have htlt : t <ᵉ s := ⟨hts, heq⟩
      have ht1s1 : t +ᶜ FUNCT_3.one <ᵉ s +ᶜ FUNCT_3.one :=
        XREAL_1.th8 (nat_isReal ht) (nat_isReal hs) one_isReal one_isReal htlt (le_refl_r one_isReal)
      have hts1 : t <ᵉ s +ᶜ FUNCT_3.one :=
        lt_trans_r (nat_isReal ht) (nat_isReal hs) (nat_isReal hs1) htlt (nat_lt_succ hs)
      rw [def3_gt (nat_isReal ht1) (nat_isReal hs1) ht1s1,
          def3_gt (nat_isReal ht) (nat_isReal hs1) hts1,
          def3_gt (nat_isReal ht) (nat_isReal hs) htlt,
          add_zero_c zero_isComplex]

/-- NEWTON:23 (Th23) — s >= 1 -> s choose 1 = s. -/
theorem th23 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ s) :
    choose s (FUNCT_3.one : TarskiSet.{u}) = s := by
  have hm := nat_sub_isNatural hs one_isNatural h1
  have hseq : (s -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = s := (XCMPLX_1.th27 (nat_isComplex hs) one_isComplex).symm
  rw [def3_le h1 rfl, th13, one_mul_c (XREAL_0.real_isComplex (fact_isReal hm))]
  have hfac : fact s = fact (s -ᶜ FUNCT_3.one) *ᶜ s := by
    have h := th15 hm
    rwa [hseq] at h
  rw [hfac, XCMPLX_0.mul_comm (XREAL_0.real_isComplex (fact_isReal hm)) (nat_isComplex hs),
      ← XCMPLX_1.th89 (nat_isComplex hs) (XREAL_0.real_isComplex (fact_isReal hm))
        (fun h => (th17 hm).2 h.symm)]

/-- NEWTON:24 — s >= 1 & t = s - 1 -> s choose t = s. -/
theorem th24 {s t : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ s) (ht : t = s -ᶜ FUNCT_3.one) :
    choose s t = s := by
  rw [← th20 hs one_isNatural h1 ht]
  exact th23 hs h1

/-- NEWTON:25 (Th25) — s choose r in NAT. -/
theorem th25 {s r : TarskiSet.{u}} (hs : ORDINAL1.isNatural s)
    (hr : ORDINAL1.isNatural r) : choose s r ∈ NUMBERS.NAT := by
  refine (ORDINAL1.def12 _).mpr ?_
  refine NAT_1.sch_NatInd (fun k => ∀ r, ORDINAL1.isNatural r → ORDINAL1.isNatural (choose k r)) ?_ ?_ s hs r hr
  · intro r hr
    by_cases hr0 : r = ∅
    · rw [hr0, th19 zero_isNatural]; exact one_isNatural
    · rw [def3_gt zero_isReal (nat_isReal hr) (nat_pos_of_ne_zero hr hr0)]
      exact zero_isNatural
  · intro k hk ih r hr
    by_cases hr0 : r = ∅
    · rw [hr0, th19 (NAT_1.add_isNatural hk one_isNatural)]; exact one_isNatural
    · have hm := nat_sub_isNatural hr one_isNatural (nat_ge_one_of_ne_zero hr hr0)
      have hreq : r = (r -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
        XCMPLX_1.th27 (nat_isComplex hr) one_isComplex
      rw [hreq, th22 hm hk]
      exact NAT_1.add_isNatural (ih _ (NAT_1.add_isNatural hm one_isNatural)) (ih _ hm)

/-- NEWTON redefinition: n choose k is natural. -/
theorem choose_isNatural {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hk : ORDINAL1.isNatural k) : ORDINAL1.isNatural (choose n k) :=
  (ORDINAL1.def12 _).mp (th25 hn hk)

/-- NEWTON:26 — Hockey-stick identity. -/
theorem th26 {n m F : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hm : ORDINAL1.isNatural m) (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F)
    (hm0 : m ≠ ∅) (hlen : FINSEQ_1.len F = m)
    (hval : ∀ i l : TarskiSet.{u}, ORDINAL1.isNatural i → ORDINAL1.isNatural l →
      i ∈ RELAT_1.dom F → l = (n +ᶜ i) -ᶜ FUNCT_3.one →
      FUNCT_1.apply F i = choose l n) :
    RVSUM_1.Sum F = choose (n +ᶜ m) (n +ᶜ FUNCT_3.one) := by
  refine NAT_1.sch_NatInd (fun k =>
    k ≠ ∅ → ∀ F, FINSEQ_1.isFinSequenceOf NUMBERS.REAL F → FINSEQ_1.len F = k →
    (∀ i l, ORDINAL1.isNatural i → ORDINAL1.isNatural l →
      i ∈ RELAT_1.dom F → l = (n +ᶜ i) -ᶜ FUNCT_3.one →
      FUNCT_1.apply F i = choose l n) →
    RVSUM_1.Sum F = choose (n +ᶜ k) (n +ᶜ FUNCT_3.one)) ?_ ?_ m hm hm0 F hF hlen hval
  · intro h0; exact (h0 rfl).elim
  · intro k hk ih _ F hF hlen hval
    by_cases hk0 : k = ∅
    · subst hk0
      rw [zero_add_c one_isComplex] at hlen ⊢
      have hdom : RELAT_1.dom F = FINSEQ_1.Seg FUNCT_3.one := by
        rw [← FINSEQ_1.def3 hF.1, hlen]
      have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom F := by
        rw [hdom]; exact (FINSEQ_1.def1 _ _).mpr ⟨one_isNatural, le_refl_r one_isReal, le_refl_r one_isReal⟩
      have hF1 : FUNCT_1.apply F FUNCT_3.one = choose n n :=
        hval FUNCT_3.one n one_isNatural hn h1dom (XCMPLX_1.th26 (nat_isComplex hn) one_isComplex)
      have hFeq : F = FINSEQ_1.singletonSeq (FUNCT_1.apply F FUNCT_3.one) := by
        refine FINSEQ_1.th14 hF.1 (FINSEQ_1.singletonSeq_isFinSequence _) ?_ ?_
        · rw [hlen, singleton_len _]
        · intro j hjN h1j hjlen
          have hj1 : j = FUNCT_3.one :=
            (XXREAL_0.th1 (XXREAL_0.real_isExtReal one_isReal)
              (XXREAL_0.real_isExtReal (nat_isReal hjN)) h1j (hlen ▸ hjlen)).symm
          rw [hj1, singleton_apply _]
      rw [hFeq, hF1, th21 hn, RVSUM_1.th73 one_isReal, th21 (NAT_1.add_isNatural hn one_isNatural)]
    · have hlen_ne : FINSEQ_1.len F ≠ ∅ := by
        rw [hlen]
        exact fun h => (le_lt_trans_r zero_isReal (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural))
          (NAT_1.th2 hk) (nat_lt_succ hk)).2 h.symm
      obtain ⟨G, x, hG, hxR, hFG⟩ := FINSEQ_2.th19 hF hlen_ne
      have hx : XREAL_0.isReal x := (XREAL_0.def1 _).mpr hxR
      have hlenG : FINSEQ_1.len G = k := by
        have h1 := FINSEQ_2.th16 hG.1 x
        rw [← hFG, hlen] at h1
        exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural hG.1)) (nat_isComplex hk) one_isComplex h1.symm
      have hGval : ∀ i l, ORDINAL1.isNatural i → ORDINAL1.isNatural l →
          i ∈ RELAT_1.dom G → l = (n +ᶜ i) -ᶜ FUNCT_3.one → FUNCT_1.apply G i = choose l n := by
        intro i l hi hl hiG hli
        have hiF : i ∈ RELAT_1.dom F := by
          rw [hFG, ← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hG.1 (FINSEQ_1.singletonSeq_isFinSequence x)),
              FINSEQ_1.th22 hG.1 (FINSEQ_1.singletonSeq_isFinSequence x), singleton_len _]
          have ⟨hiN, h1i, hik⟩ := (FINSEQ_1.def1 _ i).mp (FINSEQ_1.def3 hG.1 ▸ hiG)
          exact (FINSEQ_1.def1 _ i).mpr ⟨hiN, h1i, le_trans_r (nat_isReal hiN)
            (nat_isReal (FINSEQ_1.len_isNatural hG.1))
            (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hG.1) one_isNatural))
            hik (nat_lt_succ (FINSEQ_1.len_isNatural hG.1)).1⟩
        have happ : FUNCT_1.apply F i = FUNCT_1.apply G i := by
          rw [hFG]
          exact (FINSEQ_1.def7 hG.1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 i hiG
        rw [← happ]
        exact hval i l hi hl hiF hli
      have hsumG := ih hk0 G hG hlenG hGval
      have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom F := by
        rw [← FINSEQ_1.def3 hF.1, hlen]
        exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
          by rw [XCMPLX_0.add_comm (nat_isComplex hk) one_isComplex]; exact NAT_1.th11 one_isNatural hk,
          le_refl_r (nat_isReal (NAT_1.add_isNatural hk one_isNatural))⟩
      have hFx : FUNCT_1.apply F (k +ᶜ FUNCT_3.one) = x := by
        rw [hFG, ← hlenG]
        exact FINSEQ_1.th42 hG.1 x
      have hxval : x = choose (n +ᶜ k) n := by
        rw [← hFx]
        refine hval (k +ᶜ FUNCT_3.one) (n +ᶜ k) (NAT_1.add_isNatural hk one_isNatural)
          (NAT_1.add_isNatural hn hk) hk1dom ?_
        rw [XCMPLX_1.th1 (nat_isComplex hn) (nat_isComplex hk) one_isComplex,
            ← XCMPLX_1.th26 (nat_isComplex (NAT_1.add_isNatural hn hk)) one_isComplex]
      rw [hFG, RVSUM_1.th74 hG hx, hsumG, hxval,
          XCMPLX_1.th1 (nat_isComplex hn) (nat_isComplex hk) one_isComplex,
          th22 hn (NAT_1.add_isNatural hn hk)]

/-! ## Binomial expansion (a, b) In_Power n and Newton_Coeff n (Def4–Def5, Th27–Th32) -/

/-- NEWTON:def 4 — The binomial-expansion sequence (a, b) In_Power n of length n + 1. -/
noncomputable def inPower (a b n : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one)) (fun i =>
    (choose n (i -ᶜ FUNCT_3.one) *ᶜ pow a (n -ᶜ (i -ᶜ FUNCT_3.one))) *ᶜ pow b (i -ᶜ FUNCT_3.one))

/-- (a, b) In_Power n is a real finite sequence of length n + 1. -/
theorem inPower_isFinSeqOf_REAL {a b n : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (inPower a b n) := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  refine ⟨⟨VALUED_1.mkFun_isFunction _ _, n +ᶜ FUNCT_3.one, hn1, VALUED_1.mkFun_dom _ _⟩, fun y hy => ?_⟩
  unfold inPower at hy
  have hfun := VALUED_1.mkFun_isFunction (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one)) (fun i =>
    (choose n (i -ᶜ FUNCT_3.one) *ᶜ pow a (n -ᶜ (i -ᶜ FUNCT_3.one))) *ᶜ pow b (i -ᶜ FUNCT_3.one))
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
  rw [VALUED_1.mkFun_dom] at hi
  rw [VALUED_1.mkFun_apply hi]
  have ⟨hiN, h1i, hin1⟩ := (FINSEQ_1.def1 _ i).mp hi
  have hmN := nat_sub_isNatural hiN one_isNatural h1i
  have hmn : i -ᶜ FUNCT_3.one ≤ᵉ n := by
    have h := (XREAL_1.th9 (nat_isReal hiN) (nat_isReal hn1) one_isReal).mp hin1
    rwa [← XCMPLX_1.th26 (nat_isComplex hn) one_isComplex] at h
  have hlN := nat_sub_isNatural hn hmN hmn
  exact (XREAL_0.def1 _).mp (XREAL_0.mul_isReal
    (XREAL_0.mul_isReal (choose_isReal hn hmN) (pow_isReal ha hlN)) (pow_isReal hb hmN))

/-- NEWTON:def 4 — length and entry characterization of inPower a b n. -/
theorem def4 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.len (inPower a b n) = n +ᶜ FUNCT_3.one ∧
    ∀ i l m : TarskiSet.{u}, ORDINAL1.isNatural i → ORDINAL1.isNatural l → ORDINAL1.isNatural m →
      i ∈ RELAT_1.dom (inPower a b n) → m = i -ᶜ FUNCT_3.one → l = n -ᶜ m →
      FUNCT_1.apply (inPower a b n) i = (choose n m *ᶜ pow a l) *ᶜ pow b m := by
  have hF := inPower_isFinSeqOf_REAL ha hb hn
  have hdom : RELAT_1.dom (inPower a b n) = FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) := VALUED_1.mkFun_dom _ _
  refine ⟨FINSEQ_1.len_eq_of_dom hF.1 (NAT_1.add_isNatural hn one_isNatural) hdom, fun i l m _ _ _ hi hm hl => ?_⟩
  rw [hdom] at hi
  rw [inPower, VALUED_1.mkFun_apply hi, ← hm, ← hl]

/-- Uniqueness for NEWTON:def 4. -/
theorem inPower_uniq {a b n F : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hn : ORDINAL1.isNatural n)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F)
    (hlen : FINSEQ_1.len F = n +ᶜ FUNCT_3.one)
    (hval : ∀ i l m : TarskiSet.{u}, ORDINAL1.isNatural i → ORDINAL1.isNatural l → ORDINAL1.isNatural m →
      i ∈ RELAT_1.dom F → m = i -ᶜ FUNCT_3.one → l = n -ᶜ m →
      FUNCT_1.apply F i = (choose n m *ᶜ pow a l) *ᶜ pow b m) :
    F = inPower a b n := by
  have hIP := inPower_isFinSeqOf_REAL ha hb hn
  have ⟨hlenIP, hvalIP⟩ := def4 ha hb hn
  refine FINSEQ_1.th14 hF.1 hIP.1 (hlen.trans hlenIP.symm) fun i hiN h1i hilen => ?_
  have hin1 : i ≤ᵉ n +ᶜ FUNCT_3.one := hlen ▸ hilen
  have hiSeg : i ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) := (FINSEQ_1.def1 _ i).mpr ⟨hiN, h1i, hin1⟩
  have hmN := nat_sub_isNatural hiN one_isNatural h1i
  have hmn : i -ᶜ FUNCT_3.one ≤ᵉ n := by
    have h := (XREAL_1.th9 (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) one_isReal).mp hin1
    rwa [← XCMPLX_1.th26 (nat_isComplex hn) one_isComplex] at h
  have hlN := nat_sub_isNatural hn hmN hmn
  have hi : i ∈ RELAT_1.dom F := by rw [← FINSEQ_1.def3 hF.1, hlen]; exact hiSeg
  have hiIP : i ∈ RELAT_1.dom (inPower a b n) := by rw [← FINSEQ_1.def3 hIP.1, hlenIP]; exact hiSeg
  rw [hval i _ _ hiN hlN hmN hi rfl rfl, hvalIP i _ _ hiN hlN hmN hiIP rfl rfl]

/-- NEWTON:27 (Th27) — (a, b) In_Power 0 = <*1*>. -/
theorem th27 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    inPower a b (∅ : TarskiSet.{u}) = FINSEQ_1.singletonSeq (FUNCT_3.one : TarskiSet.{u}) := by
  have hIP := inPower_isFinSeqOf_REAL ha hb zero_isNatural
  have ⟨hlen, hval⟩ := def4 ha hb zero_isNatural
  rw [zero_add_c one_isComplex] at hlen
  refine FINSEQ_1.th14 hIP.1 (FINSEQ_1.singletonSeq_isFinSequence _) (by rw [hlen, singleton_len _]) fun i hiN h1i hilen => ?_
  have hi1 : i ≤ᵉ FUNCT_3.one := hlen ▸ hilen
  have hieq : i = FUNCT_3.one :=
    (XXREAL_0.th1 (XXREAL_0.real_isExtReal one_isReal) (XXREAL_0.real_isExtReal (nat_isReal hiN)) h1i hi1).symm
  rw [hieq, singleton_apply _]
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (inPower a b ∅) := by
    rw [← FINSEQ_1.def3 hIP.1, hlen]
    exact (FINSEQ_1.def1 _ _).mpr ⟨one_isNatural, le_refl_r one_isReal, le_refl_r one_isReal⟩
  rw [hval FUNCT_3.one ∅ ∅ one_isNatural zero_isNatural zero_isNatural h1dom
        (XCMPLX_1.th14 one_isComplex).symm (XCMPLX_1.th14 zero_isComplex).symm,
      th19 zero_isNatural, th4 a, th4 b, mul_one_c one_isComplex, mul_one_c one_isComplex]

/-- NEWTON:28 (Th28) — ((a, b) In_Power s).1 = a |^ s. -/
theorem th28 {a b s : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hs : ORDINAL1.isNatural s) :
    FUNCT_1.apply (inPower a b s) FUNCT_3.one = pow a s := by
  have hIP := inPower_isFinSeqOf_REAL ha hb hs
  have ⟨hlen, hval⟩ := def4 ha hb hs
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (inPower a b s) := by
    rw [← FINSEQ_1.def3 hIP.1, hlen]
    exact (FINSEQ_1.def1 _ _).mpr ⟨one_isNatural, le_refl_r one_isReal,
      by rw [XCMPLX_0.add_comm (nat_isComplex hs) one_isComplex]; exact NAT_1.th11 one_isNatural hs⟩
  rw [hval FUNCT_3.one s ∅ one_isNatural hs zero_isNatural h1dom
        (XCMPLX_1.th14 one_isComplex).symm (sub_zero_c (nat_isComplex hs)).symm,
      th19 hs, th4 b, one_mul_c (pow_isComplex (XREAL_0.real_isComplex ha) hs),
      mul_one_c (pow_isComplex (XREAL_0.real_isComplex ha) hs)]

/-- NEWTON:29 (Th29) — ((a, b) In_Power s).(s + 1) = b |^ s. -/
theorem th29 {a b s : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hs : ORDINAL1.isNatural s) :
    FUNCT_1.apply (inPower a b s) (s +ᶜ FUNCT_3.one) = pow b s := by
  have hIP := inPower_isFinSeqOf_REAL ha hb hs
  have ⟨hlen, hval⟩ := def4 ha hb hs
  have hs1 := NAT_1.add_isNatural hs one_isNatural
  have hs1dom : s +ᶜ FUNCT_3.one ∈ RELAT_1.dom (inPower a b s) := by
    rw [← FINSEQ_1.def3 hIP.1, hlen]
    exact (FINSEQ_1.def1 _ _).mpr ⟨hs1,
      by rw [XCMPLX_0.add_comm (nat_isComplex hs) one_isComplex]; exact NAT_1.th11 one_isNatural hs,
      le_refl_r (nat_isReal hs1)⟩
  rw [hval (s +ᶜ FUNCT_3.one) ∅ s hs1 zero_isNatural hs hs1dom
        (XCMPLX_1.th26 (nat_isComplex hs) one_isComplex) (XCMPLX_1.th14 (nat_isComplex hs)).symm,
      th21 hs, th4 a, mul_one_c one_isComplex, one_mul_c (pow_isComplex (XREAL_0.real_isComplex hb) hs)]

/-- NEWTON:30 (Th30) — Binomial theorem: (a + b) |^ s = Sum ((a, b) In_Power s). -/
theorem th30 {a b s : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hs : ORDINAL1.isNatural s) :
    pow (a +ᶜ b) s = RVSUM_1.Sum (inPower a b s) := by
  have haC := XREAL_0.real_isComplex ha
  have hbC := XREAL_0.real_isComplex hb
  have habR := XREAL_0.add_isReal ha hb
  have habC := XREAL_0.real_isComplex habR
  refine NAT_1.sch_NatInd (fun k => pow (a +ᶜ b) k = RVSUM_1.Sum (inPower a b k)) ?_ ?_ s hs
  · rw [th4, th27 ha hb, RVSUM_1.th73 one_isReal]
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    have hk2 := NAT_1.add_isNatural hk1 one_isNatural
    have hG := inPower_isFinSeqOf_REAL ha hb hk
    have hF := inPower_isFinSeqOf_REAL ha hb hk1
    have ⟨hlenG, hvalG⟩ := def4 ha hb hk
    have ⟨hlenF, hvalF⟩ := def4 ha hb hk1
    have haG := RVSUM_1.smul_isFinSeqOf_REAL ha hG
    have hbG := RVSUM_1.smul_isFinSeqOf_REAL hb hG
    have h0seq : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) :=
      ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => by
        rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
        rw [(TARSKI.def1 _ _).mp hy]
        exact (XREAL_0.def1 _).mp zero_isReal⟩
    let F1 := FINSEQ_1.concat (VALUED_1.smul a (inPower a b k)) (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}))
    let F2 := FINSEQ_1.concat (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) (VALUED_1.smul b (inPower a b k))
    have hF1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1 := concat_isFinSeqOf haG h0seq
    have hF2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2 := concat_isFinSeqOf h0seq hbG
    have hlenF1 : FINSEQ_1.len F1 = (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 haG.1 h0seq.1, th2 ha hG, hlenG, singleton_len _]
    have hlenF2 : FINSEQ_1.len F2 = (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 h0seq.1 hbG.1, singleton_len _, th2 hb hG, hlenG,
          XCMPLX_0.add_comm one_isComplex (nat_isComplex hk1)]
    have hF_eq : inPower a b (k +ᶜ FUNCT_3.one) = VALUED_1.fadd F1 F2 := by
      have hadd := RVSUM_1.fadd_isFinSeqOf_REAL hF1 hF2
      have hdom_add : RELAT_1.dom (VALUED_1.fadd F1 F2) = FINSEQ_1.Seg ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
        rw [VALUED_1.def1_dom, ← FINSEQ_1.def3 hF1.1, ← FINSEQ_1.def3 hF2.1, hlenF1, hlenF2]
        exact eq_of_mem fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).1, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hx⟩⟩
      have hlen_add : FINSEQ_1.len (VALUED_1.fadd F1 F2) = (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
        FINSEQ_1.len_eq_of_dom hadd.1 hk2 hdom_add
      refine FINSEQ_1.th14 hF.1 hadd.1 (hlenF.trans hlen_add.symm) fun i hiN h1i hilen => ?_
      have hik2 : i ≤ᵉ (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := hlenF ▸ hilen
      have hiSeg : i ∈ FINSEQ_1.Seg ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := (FINSEQ_1.def1 _ i).mpr ⟨hiN, h1i, hik2⟩
      have hi : i ∈ RELAT_1.dom (inPower a b (k +ᶜ FUNCT_3.one)) := by rw [← FINSEQ_1.def3 hF.1, hlenF]; exact hiSeg
      have hiadd : i ∈ RELAT_1.dom (VALUED_1.fadd F1 F2) := hdom_add.symm ▸ hiSeg
      rw [VALUED_1.def1_apply hiadd]
      by_cases hi1 : i = FUNCT_3.one
      · subst hi1
        rw [th28 ha hb hk1]
        have h1G : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (VALUED_1.smul a (inPower a b k)) := by
          rw [← FINSEQ_1.def3 haG.1, th2 ha hG, hlenG]
          exact (FINSEQ_1.def1 _ _).mpr ⟨one_isNatural, le_refl_r one_isReal,
            by rw [XCMPLX_0.add_comm (nat_isComplex hk) one_isComplex]; exact NAT_1.th11 one_isNatural hk⟩
        have hF1_1 : FUNCT_1.apply F1 FUNCT_3.one = a *ᶜ pow a k := by
          rw [(FINSEQ_1.def7 haG.1 h0seq.1).2.1 _ h1G, RVSUM_1.th44 ha (inPower a b k), th28 ha hb hk]
        have hF2_1 : FUNCT_1.apply F2 FUNCT_3.one = ∅ := by
          have h10 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) := by
            rw [← FINSEQ_1.def3 h0seq.1, singleton_len _]
            exact (FINSEQ_1.def1 _ _).mpr ⟨one_isNatural, le_refl_r one_isReal, le_refl_r one_isReal⟩
          rw [(FINSEQ_1.def7 h0seq.1 hbG.1).2.1 _ h10, singleton_apply _]
        rw [hF1_1, hF2_1, add_zero_c (XCMPLX_0.mul_isComplex haC (pow_isComplex haC hk)),
            th6 haC hk, XCMPLX_0.mul_comm (pow_isComplex haC hk) haC]
      · by_cases hik2eq : i = (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one
        · subst hik2eq
          rw [th29 ha hb hk1]
          have hF1_end : FUNCT_1.apply F1 ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = ∅ := by
            have h := FINSEQ_1.th42 haG.1 (∅ : TarskiSet.{u})
            rwa [th2 ha hG, hlenG] at h
          have hF2_end : FUNCT_1.apply F2 ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = b *ᶜ pow b k := by
            have hk1G : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom (VALUED_1.smul b (inPower a b k)) := by
              rw [← FINSEQ_1.def3 hbG.1, th2 hb hG, hlenG]
              exact (FINSEQ_1.def1 _ _).mpr ⟨hk1,
                by rw [XCMPLX_0.add_comm (nat_isComplex hk) one_isComplex]; exact NAT_1.th11 one_isNatural hk,
                le_refl_r (nat_isReal hk1)⟩
            have h := (FINSEQ_1.def7 h0seq.1 hbG.1).2.2 (k +ᶜ FUNCT_3.one) hk1G
            rw [singleton_len _, XCMPLX_0.add_comm one_isComplex (nat_isComplex hk1)] at h
            rw [h, RVSUM_1.th44 hb (inPower a b k), th29 ha hb hk]
          rw [hF1_end, hF2_end, zero_add_c (XCMPLX_0.mul_isComplex hbC (pow_isComplex hbC hk)),
              th6 hbC hk, XCMPLX_0.mul_comm (pow_isComplex hbC hk) hbC]
        · have h1lti : (FUNCT_3.one : TarskiSet.{u}) <ᵉ i := ⟨h1i, fun h => hi1 h.symm⟩
          have hiltk2 : i <ᵉ (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := ⟨hik2, hik2eq⟩
          have hik1 : i ≤ᵉ k +ᶜ FUNCT_3.one := by
            have h := (nat_lt_iff_add_one_le hiN hk2).mp hiltk2
            exact (XREAL_1.th6 (nat_isReal hiN) (nat_isReal hk1) one_isReal).mpr h
          have hmN := nat_sub_isNatural hiN one_isNatural h1i
          let m := i -ᶜ FUNCT_3.one
          have hm1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := by
            have h := (nat_lt_iff_add_one_le one_isNatural hiN).mp h1lti
            have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural one_isNatural one_isNatural)) (nat_isReal hiN) one_isReal).mp h
            rwa [← XCMPLX_1.th26 one_isComplex one_isComplex] at h2
          let m' := m -ᶜ FUNCT_3.one
          have hm'N : ORDINAL1.isNatural m' := nat_sub_isNatural hmN one_isNatural hm1
          have hmk : m ≤ᵉ k := by
            have h := (XREAL_1.th9 (nat_isReal hiN) (nat_isReal hk1) one_isReal).mp hik1
            rwa [← XCMPLX_1.th26 (nat_isComplex hk) one_isComplex] at h
          have hlN := nat_sub_isNatural hk hmN hmk
          let l := k -ᶜ m
          have hm_eq : m' +ᶜ FUNCT_3.one = m := (XCMPLX_1.th27 (nat_isComplex hmN) one_isComplex).symm
          have hi_eq : m +ᶜ FUNCT_3.one = i := (XCMPLX_1.th27 (nat_isComplex hiN) one_isComplex).symm
          have hl1_eq' : l +ᶜ FUNCT_3.one = k -ᶜ m' := by
            show (k -ᶜ m) +ᶜ FUNCT_3.one = k -ᶜ m'
            rw [← hm_eq, XCMPLX_1.th36 (nat_isComplex hk) (nat_isComplex hm'N) one_isComplex,
                ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex (nat_isComplex hk) (nat_isComplex hm'N)) one_isComplex]
          have hiG : i ∈ RELAT_1.dom (inPower a b k) := by
            rw [← FINSEQ_1.def3 hG.1, hlenG]
            exact (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hik1⟩
          have hiaG : i ∈ RELAT_1.dom (VALUED_1.smul a (inPower a b k)) := by
            rwa [VALUED_1.def5_dom]
          have hmG : m ∈ RELAT_1.dom (inPower a b k) := by
            rw [← FINSEQ_1.def3 hG.1, hlenG]
            exact (FINSEQ_1.def1 _ _).mpr ⟨hmN, hm1,
              le_trans_r (nat_isReal hmN) (nat_isReal hk) (nat_isReal hk1) hmk (nat_lt_succ hk).1⟩
          have hmbG : m ∈ RELAT_1.dom (VALUED_1.smul b (inPower a b k)) := by
            rwa [VALUED_1.def5_dom]
          have hF1i : FUNCT_1.apply F1 i = (choose k m *ᶜ pow a (l +ᶜ FUNCT_3.one)) *ᶜ pow b m := by
            rw [(FINSEQ_1.def7 haG.1 h0seq.1).2.1 i hiaG, RVSUM_1.th44 ha (inPower a b k),
                hvalG i l m hiN hlN hmN hiG rfl rfl, th6 haC hlN]
            have hcC := nat_isComplex (choose_isNatural hk hmN)
            have haL := pow_isComplex haC hlN
            have hbM := pow_isComplex hbC hmN
            rw [XCMPLX_1.th4 haC (XCMPLX_0.mul_isComplex hcC haL) hbM,
                XCMPLX_1.th4 haC hcC haL,
                XCMPLX_0.mul_comm haC hcC,
                ← XCMPLX_1.th4 hcC haC haL,
                XCMPLX_0.mul_comm haC haL]
          have hF2i : FUNCT_1.apply F2 i = (choose k m' *ᶜ pow a (l +ᶜ FUNCT_3.one)) *ᶜ pow b m := by
            have h := (FINSEQ_1.def7 h0seq.1 hbG.1).2.2 m hmbG
            rw [singleton_len _, XCMPLX_0.add_comm one_isComplex (nat_isComplex hmN), hi_eq] at h
            rw [h, RVSUM_1.th44 hb (inPower a b k),
                hvalG m (l +ᶜ FUNCT_3.one) m' hmN (NAT_1.add_isNatural hlN one_isNatural) hm'N hmG rfl hl1_eq',
                ← hm_eq, th6 hbC hm'N]
            have hcC := nat_isComplex (choose_isNatural hk hm'N)
            have haL1 := pow_isComplex haC (NAT_1.add_isNatural hlN one_isNatural)
            have hbM' := pow_isComplex hbC hm'N
            rw [XCMPLX_0.mul_comm hbC (XCMPLX_0.mul_isComplex (XCMPLX_0.mul_isComplex hcC haL1) hbM'),
                XCMPLX_1.th4 (XCMPLX_0.mul_isComplex hcC haL1) hbM' hbC]
          have hFi : FUNCT_1.apply (inPower a b (k +ᶜ FUNCT_3.one)) i =
              (choose (k +ᶜ FUNCT_3.one) m *ᶜ pow a (l +ᶜ FUNCT_3.one)) *ᶜ pow b m := by
            have hlm : l +ᶜ FUNCT_3.one = (k +ᶜ FUNCT_3.one) -ᶜ m := by
              show (k -ᶜ m) +ᶜ FUNCT_3.one = (k +ᶜ FUNCT_3.one) -ᶜ m
              have hmC := nat_isComplex hmN
              have hnmC := XCMPLX_0.neg_isComplex hmC
              rw [XCMPLX_0.def8, XCMPLX_0.def8,
                  ← XCMPLX_1.th1 (nat_isComplex hk) hnmC one_isComplex,
                  XCMPLX_0.add_comm hnmC one_isComplex,
                  XCMPLX_1.th1 (nat_isComplex hk) one_isComplex hnmC]
            exact hvalF i (l +ᶜ FUNCT_3.one) m hiN (NAT_1.add_isNatural hlN one_isNatural) hmN hi rfl hlm
          rw [hFi, hF1i, hF2i, ← hm_eq, th22 hm'N hk]
          have hc1 := nat_isComplex (choose_isNatural hk (NAT_1.add_isNatural hm'N one_isNatural))
          have hc2 := nat_isComplex (choose_isNatural hk hm'N)
          have haL1 := pow_isComplex haC (NAT_1.add_isNatural hlN one_isNatural)
          have hbM := pow_isComplex hbC (NAT_1.add_isNatural hm'N one_isNatural)
          rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hc1 hc2) haL1,
              XCMPLX_1.th8 haL1 hc1 hc2,
              XCMPLX_0.mul_comm haL1 hc1, XCMPLX_0.mul_comm haL1 hc2,
              XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hc1 haL1) (XCMPLX_0.mul_isComplex hc2 haL1)) hbM,
              XCMPLX_1.th8 hbM (XCMPLX_0.mul_isComplex hc1 haL1) (XCMPLX_0.mul_isComplex hc2 haL1),
              XCMPLX_0.mul_comm hbM (XCMPLX_0.mul_isComplex hc1 haL1),
              XCMPLX_0.mul_comm hbM (XCMPLX_0.mul_isComplex hc2 haL1)]
    rw [hF_eq, RVSUM_1.th89 hk2 ⟨hF1, hlenF1⟩ ⟨hF2, hlenF2⟩,
        RVSUM_1.th74 haG zero_isReal, add_zero_c (XREAL_0.real_isComplex (RVSUM_1.Sum_isReal haG)),
        RVSUM_1.th76 hbG zero_isReal, zero_add_c (XREAL_0.real_isComplex (RVSUM_1.Sum_isReal hbG)),
        RVSUM_1.th87 ha hG, RVSUM_1.th87 hb hG, ← ih,
        th6 habC hk,
        XCMPLX_1.th8 (pow_isComplex habC hk) haC hbC,
        XCMPLX_0.mul_comm (pow_isComplex habC hk) haC,
        XCMPLX_0.mul_comm (pow_isComplex habC hk) hbC]

/-- NEWTON:def 5 — Newton_Coeff n is the finite sequence of length n + 1
whose i-th entry is n choose (i - 1). -/
noncomputable def newtonCoeff (n : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one)) (fun i => choose n (i -ᶜ FUNCT_3.one))

/-- Newton_Coeff n is a real finite sequence of length n + 1. -/
theorem newtonCoeff_isFinSeqOf_REAL {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (newtonCoeff n) := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  refine ⟨⟨VALUED_1.mkFun_isFunction _ _, n +ᶜ FUNCT_3.one, hn1, VALUED_1.mkFun_dom _ _⟩, fun y hy => ?_⟩
  unfold newtonCoeff at hy
  have hfun := VALUED_1.mkFun_isFunction (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one)) (fun i => choose n (i -ᶜ FUNCT_3.one))
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
  rw [VALUED_1.mkFun_dom] at hi
  rw [VALUED_1.mkFun_apply hi]
  have ⟨hiN, h1i, _⟩ := (FINSEQ_1.def1 _ i).mp hi
  exact (XREAL_0.def1 _).mp (choose_isReal hn (nat_sub_isNatural hiN one_isNatural h1i))

/-- NEWTON:def 5 characterization. -/
theorem def5 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.len (newtonCoeff n) = n +ᶜ FUNCT_3.one ∧
    ∀ i k : TarskiSet.{u}, ORDINAL1.isNatural i → ORDINAL1.isNatural k →
      i ∈ RELAT_1.dom (newtonCoeff n) → k = i -ᶜ FUNCT_3.one →
      FUNCT_1.apply (newtonCoeff n) i = choose n k := by
  have hF := newtonCoeff_isFinSeqOf_REAL hn
  have hdom : RELAT_1.dom (newtonCoeff n) = FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) := VALUED_1.mkFun_dom _ _
  refine ⟨FINSEQ_1.len_eq_of_dom hF.1 (NAT_1.add_isNatural hn one_isNatural) hdom, fun i k _ _ hi hk => ?_⟩
  rw [hdom] at hi
  rw [newtonCoeff, VALUED_1.mkFun_apply hi, ← hk]

/-- NEWTON:31 (Th31) — Newton_Coeff s = (1, 1) In_Power s. -/
theorem th31 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    newtonCoeff s = inPower FUNCT_3.one FUNCT_3.one s := by
  have hNC := newtonCoeff_isFinSeqOf_REAL hs
  have ⟨hlenNC, hvalNC⟩ := def5 hs
  refine inPower_uniq one_isReal one_isReal hs hNC hlenNC fun i l m hiN hlN hmN hi hm _ => ?_
  rw [hvalNC i m hiN hmN hi hm, th10 hlN, th10 hmN,
      mul_one_c (nat_isComplex (choose_isNatural hs hmN)),
      mul_one_c (nat_isComplex (choose_isNatural hs hmN))]

/-- NEWTON:32 — 2 |^ s = Sum (Newton_Coeff s). -/
theorem th32 {s : TarskiSet.{u}} (hs : ORDINAL1.isNatural s) :
    pow (XCMPLX_1.two : TarskiSet.{u}) s = RVSUM_1.Sum (newtonCoeff s) := by
  rw [th31 hs, ← th30 one_isReal one_isReal hs, two_eq_one_add_one]

/-! ## Factorial divisibility and inequalities (Th33–Th42) -/

/-- NEWTON:33 (Th33) — l >= 1 -> k * l >= k. -/
theorem th33 {k l : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hl : ORDINAL1.isNatural l) (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ l) :
    k ≤ᵉ k *ᶜ l := by
  have h := XREAL_1.th64 one_isReal (nat_isReal hl) (nat_isReal hk) h1 (NAT_1.th2 hk)
  rw [one_mul_c (nat_isComplex hk), XCMPLX_0.mul_comm (nat_isComplex hl) (nat_isComplex hk)] at h
  exact h

/-- NEWTON:34 (Th34) — l >= 1 & n >= k * l -> n >= k. -/
theorem th34 {k l n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hl : ORDINAL1.isNatural l) (hn : ORDINAL1.isNatural n)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ l) (hkl : k *ᶜ l ≤ᵉ n) :
    k ≤ᵉ n :=
  le_trans_r (nat_isReal hk) (nat_isReal (NAT_1.mul_isNatural hk hl)) (nat_isReal hn) (th33 hk hl h1) hkl

/-- NEWTON:35 (Th35) — l <> 0 -> l divides l!. -/
theorem th35 {l : TarskiSet.{u}} (hl : ORDINAL1.isNatural l) (hl0 : l ≠ ∅) :
    INT_1.divides l (fact l) := by
  have h1 := nat_ge_one_of_ne_zero hl hl0
  have hm := nat_sub_isNatural hl one_isNatural h1
  have hleq : (l -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = l := (XCMPLX_1.th27 (nat_isComplex hl) one_isComplex).symm
  have hfac : fact l = fact (l -ᶜ FUNCT_3.one) *ᶜ l := by
    have h := th15 hm
    rwa [hleq] at h
  refine (NAT_D.def3 hl (fact_isNatural hl)).mpr ⟨fact (l -ᶜ FUNCT_3.one), fact_isNatural hm, ?_⟩
  rw [hfac, XCMPLX_0.mul_comm (XREAL_0.real_isComplex (fact_isReal hm)) (nat_isComplex hl)]

/-- NEWTON:36 — n <> 0 -> (n + 1) / n > 1. -/
theorem th36 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    (FUNCT_3.one : TarskiSet.{u}) <ᵉ (n +ᶜ FUNCT_3.one) /ᶜ n := by
  have hpos := nat_pos_of_ne_zero hn hn0
  have hlt : n <ᵉ n +ᶜ FUNCT_3.one := nat_lt_succ hn
  have h := XREAL_1.th187 (nat_isReal hn) (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) hpos hlt
  exact h

/-- NEWTON:37 (Th37) — k / (k + 1) < 1. -/
theorem th37 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k /ᶜ (k +ᶜ FUNCT_3.one) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  have hk1 := NAT_1.add_isNatural hk one_isNatural
  exact XREAL_1.th189 (nat_isReal hk) (nat_isReal hk1) (NAT_1.th2 hk) (nat_lt_succ hk)

/-- NEWTON:38 (Th38) — l! >= l. -/
theorem th38 {l : TarskiSet.{u}} (hl : ORDINAL1.isNatural l) :
    l ≤ᵉ fact l := by
  by_cases hl0 : l = ∅
  · subst hl0; rw [th12]; exact zero_lt_one.1
  · have hdiv := th35 hl hl0
    exact INT_2.th27 (nat_isInteger hl) (nat_isInteger (fact_isNatural hl)) (th17 hl) hdiv

/-- NEWTON:39 (Th39) — m <> 1 & m divides n -> not (m divides (n + 1)). -/
theorem th39 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hm1 : m ≠ FUNCT_3.one) (hdiv : INT_1.divides m n) :
    ¬ INT_1.divides m (n +ᶜ FUNCT_3.one) := by
  intro hdiv1
  have hd := INT_2.divides_sub (nat_isInteger hm) (nat_isInteger (NAT_1.add_isNatural hn one_isNatural))
    (nat_isInteger hn) hdiv1 hdiv
  rw [XCMPLX_0.add_comm (nat_isComplex hn) one_isComplex,
      ← XCMPLX_1.th26 one_isComplex (nat_isComplex hn)] at hd
  have hle := INT_2.th27 (nat_isInteger hm) one_isInteger zero_lt_one hd
  have hm0 : m ≠ ∅ := by
    intro h0
    subst h0
    obtain ⟨t, ht, heq⟩ := (NAT_D.def3 zero_isNatural one_isNatural).mp hd
    rw [zero_mul_c (nat_isComplex ht)] at heq
    exact zero_lt_one.2 heq.symm
  have hge := nat_ge_one_of_ne_zero hm hm0
  exact hm1 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hm)) (XXREAL_0.real_isExtReal one_isReal) hle hge)

/-- NEWTON:40 (Th40) — j <> 0 -> j divides (j + k)!. -/
theorem th40 {j k : TarskiSet.{u}} (hj : ORDINAL1.isNatural j)
    (hk : ORDINAL1.isNatural k) (hj0 : j ≠ ∅) :
    INT_1.divides j (fact (j +ᶜ k)) := by
  refine NAT_1.sch_NatInd (fun m => INT_1.divides j (fact (j +ᶜ m))) ?_ ?_ k hk
  · rw [add_zero_c (nat_isComplex hj)]; exact th35 hj hj0
  · intro m hm ih
    rw [XCMPLX_1.th1 (nat_isComplex hj) (nat_isComplex hm) one_isComplex,
        th15 (NAT_1.add_isNatural hj hm)]
    exact INT_2.th2 (nat_isInteger hj) (nat_isInteger (fact_isNatural (NAT_1.add_isNatural hj hm)))
      (nat_isInteger (NAT_1.add_isNatural (NAT_1.add_isNatural hj hm) one_isNatural)) ih

/-- NEWTON:41 (Th41) — j <= l & j <> 0 -> j divides l!. -/
theorem th41 {j l : TarskiSet.{u}} (hj : ORDINAL1.isNatural j)
    (hl : ORDINAL1.isNatural l) (hjl : j ≤ᵉ l) (hj0 : j ≠ ∅) :
    INT_1.divides j (fact l) := by
  have hk := nat_sub_isNatural hl hj hjl
  have hleq : j +ᶜ (l -ᶜ j) = l := by
    rw [XCMPLX_0.add_comm (nat_isComplex hj) (XCMPLX_0.sub_isComplex (nat_isComplex hl) (nat_isComplex hj)),
        ← XCMPLX_1.th27 (nat_isComplex hl) (nat_isComplex hj)]
  rw [← hleq]
  exact th40 hj hk hj0

/-- NEWTON:42 — j <> 1 & j <> 0 & j divides (l! + 1) -> j > l. -/
theorem th42 {j l : TarskiSet.{u}} (hj : ORDINAL1.isNatural j)
    (hl : ORDINAL1.isNatural l) (hj1 : j ≠ FUNCT_3.one) (hj0 : j ≠ ∅)
    (hdiv : INT_1.divides j (fact l +ᶜ FUNCT_3.one)) :
    l <ᵉ j := by
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hj)) (XXREAL_0.real_isExtReal (nat_isReal hl)) with hjl | hlj
  · exact (th39 hj (fact_isNatural hl) hj1 (th41 hj hl hjl hj0) hdiv).elim
  · refine ⟨hlj, fun heq => ?_⟩
    subst heq
    exact th39 hj (fact_isNatural hj) hj1 (th35 hj hj0) hdiv

/-! ## Lattice properties of lcm and gcd on NAT (Th43–Th62) -/

private theorem nat_divides_antisym {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hab : INT_1.divides a b) (hba : INT_1.divides b a) : a = b :=
  NAT_D.th5 ha hb hab hba

/-- NEWTON:43 — m lcm (n lcm k) = (m lcm n) lcm k. -/
theorem th43 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    INT_2.lcm m (INT_2.lcm n k) = INT_2.lcm (INT_2.lcm m n) k := by
  have hL := INT_2.lcm_isNatural m (INT_2.lcm n k)
  have hR := INT_2.lcm_isNatural (INT_2.lcm m n) k
  have hmn := INT_2.lcm_isNatural m n
  have hnk := INT_2.lcm_isNatural n k
  have d1 := INT_2.def1 (nat_isInteger hm) (nat_isInteger hnk)
  have d2 := INT_2.def1 (nat_isInteger hn) (nat_isInteger hk)
  have d3 := INT_2.def1 (nat_isInteger hmn) (nat_isInteger hk)
  have d4 := INT_2.def1 (nat_isInteger hm) (nat_isInteger hn)
  refine nat_divides_antisym hL hR ?_ ?_
  · exact d1.2.2 _ (nat_isInteger hR)
      (INT_2.th9 (nat_isInteger hm) (nat_isInteger hmn) (nat_isInteger hR) d4.1 d3.1)
      (d2.2.2 _ (nat_isInteger hR)
        (INT_2.th9 (nat_isInteger hn) (nat_isInteger hmn) (nat_isInteger hR) d4.2.1 d3.1) d3.2.1)
  · exact d3.2.2 _ (nat_isInteger hL)
      (d4.2.2 _ (nat_isInteger hL) d1.1
        (INT_2.th9 (nat_isInteger hn) (nat_isInteger hnk) (nat_isInteger hL) d2.1 d1.2.1))
      (INT_2.th9 (nat_isInteger hk) (nat_isInteger hnk) (nat_isInteger hL) d2.2.1 d1.2.1)

/-- NEWTON:44 (Th44) — m divides n iff m lcm n = n. -/
theorem th44 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) :
    INT_1.divides m n ↔ INT_2.lcm m n = n := by
  have d := INT_2.def1 (nat_isInteger hm) (nat_isInteger hn)
  constructor
  · intro hmn
    exact nat_divides_antisym (INT_2.lcm_isNatural m n) hn
      (d.2.2 n (nat_isInteger hn) hmn ((NAT_D.def3 hn hn).mpr ⟨FUNCT_3.one, one_isNatural, (mul_one_c (nat_isComplex hn)).symm⟩)) d.2.1
  · intro heq; rw [← heq]; exact d.1

/-- NEWTON:45 — n divides m & k divides m iff n lcm k divides m. -/
theorem th45 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    (INT_1.divides n m ∧ INT_1.divides k m) ↔ INT_1.divides (INT_2.lcm n k) m := by
  have d := INT_2.def1 (nat_isInteger hn) (nat_isInteger hk)
  have hnk := INT_2.lcm_isNatural n k
  constructor
  · rintro ⟨h1, h2⟩; exact d.2.2 m (nat_isInteger hm) h1 h2
  · intro h
    exact ⟨INT_2.th9 (nat_isInteger hn) (nat_isInteger hnk) (nat_isInteger hm) d.1 h,
           INT_2.th9 (nat_isInteger hk) (nat_isInteger hnk) (nat_isInteger hm) d.2.1 h⟩

/-- NEWTON:46 — m lcm 1 = m. -/
theorem th46 {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) :
    INT_2.lcm m FUNCT_3.one = m := by
  rw [INT_2.lcm_comm (nat_isInteger hm) one_isInteger]
  exact (th44 one_isNatural hm).mp ((fun h => (INT_2.th12 h).2.1) (nat_isInteger hm))

/-- NEWTON:47 (Th47) — m lcm n divides m * n. -/
theorem th47 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) :
    INT_1.divides (INT_2.lcm m n) (m *ᶜ n) := by
  refine (th45 (NAT_1.mul_isNatural hm hn) hm hn).mp ⟨?_, ?_⟩
  · exact (NAT_D.def3 hm (NAT_1.mul_isNatural hm hn)).mpr ⟨n, hn, rfl⟩
  · exact (NAT_D.def3 hn (NAT_1.mul_isNatural hm hn)).mpr ⟨m, hm, XCMPLX_0.mul_comm (nat_isComplex hm) (nat_isComplex hn)⟩

/-- NEWTON:48 — m gcd (n gcd k) = (m gcd n) gcd k. -/
theorem th48 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    INT_2.gcd m (INT_2.gcd n k) = INT_2.gcd (INT_2.gcd m n) k := by
  have hL := INT_2.gcd_isNatural m (INT_2.gcd n k)
  have hR := INT_2.gcd_isNatural (INT_2.gcd m n) k
  have hmn := INT_2.gcd_isNatural m n
  have hnk := INT_2.gcd_isNatural n k
  have d1 := INT_2.def2 (nat_isInteger hm) (nat_isInteger hnk)
  have d2 := INT_2.def2 (nat_isInteger hn) (nat_isInteger hk)
  have d3 := INT_2.def2 (nat_isInteger hmn) (nat_isInteger hk)
  have d4 := INT_2.def2 (nat_isInteger hm) (nat_isInteger hn)
  refine nat_divides_antisym hL hR ?_ ?_
  · exact d3.2.2 _ (nat_isInteger hL)
      (d4.2.2 _ (nat_isInteger hL) d1.1
        (INT_2.th9 (nat_isInteger hL) (nat_isInteger hnk) (nat_isInteger hn) d1.2.1 d2.1))
      (INT_2.th9 (nat_isInteger hL) (nat_isInteger hnk) (nat_isInteger hk) d1.2.1 d2.2.1)
  · exact d1.2.2 _ (nat_isInteger hR)
      (INT_2.th9 (nat_isInteger hR) (nat_isInteger hmn) (nat_isInteger hm) d3.1 d4.1)
      (d2.2.2 _ (nat_isInteger hR)
        (INT_2.th9 (nat_isInteger hR) (nat_isInteger hmn) (nat_isInteger hn) d3.1 d4.2.1) d3.2.1)

/-- NEWTON:49 (Th49) — n divides m -> n gcd m = n. -/
theorem th49 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hnm : INT_1.divides n m) :
    INT_2.gcd n m = n := by
  have d := INT_2.def2 (nat_isInteger hn) (nat_isInteger hm)
  exact nat_divides_antisym (INT_2.gcd_isNatural n m) hn d.1
    (d.2.2 n (nat_isInteger hn) ((NAT_D.def3 hn hn).mpr ⟨FUNCT_3.one, one_isNatural, (mul_one_c (nat_isComplex hn)).symm⟩) hnm)

/-- NEWTON:50 — m divides n & m divides k iff m divides n gcd k. -/
theorem th50 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    (INT_1.divides m n ∧ INT_1.divides m k) ↔ INT_1.divides m (INT_2.gcd n k) := by
  have d := INT_2.def2 (nat_isInteger hn) (nat_isInteger hk)
  have hnk := INT_2.gcd_isNatural n k
  constructor
  · rintro ⟨h1, h2⟩; exact d.2.2 m (nat_isInteger hm) h1 h2
  · intro h
    exact ⟨INT_2.th9 (nat_isInteger hm) (nat_isInteger hnk) (nat_isInteger hn) h d.1,
           INT_2.th9 (nat_isInteger hm) (nat_isInteger hnk) (nat_isInteger hk) h d.2.1⟩

/-- NEWTON:51 — m gcd 1 = 1. -/
theorem th51 {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) :
    INT_2.gcd m FUNCT_3.one = FUNCT_3.one := by
  rw [INT_2.gcd_comm (nat_isInteger hm) one_isInteger]
  exact th49 hm one_isNatural ((fun h => (INT_2.th12 h).2.1) (nat_isInteger hm))

/-- NEWTON:52 — m gcd 0 = m. -/
theorem th52 {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) :
    INT_2.gcd m (∅ : TarskiSet.{u}) = m :=
  th49 zero_isNatural hm ((fun h => (INT_2.th12 h).1) (nat_isInteger hm))

/-- NEWTON:53 (Th53) — (m gcd n) lcm n = n. -/
theorem th53 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) :
    INT_2.lcm (INT_2.gcd m n) n = n :=
  (th44 (INT_2.gcd_isNatural m n) hn).mp (INT_2.def2 (nat_isInteger hm) (nat_isInteger hn)).2.1

/-- NEWTON:54 (Th54) — m gcd (m lcm n) = m. -/
theorem th54 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) :
    INT_2.gcd m (INT_2.lcm m n) = m :=
  th49 (INT_2.lcm_isNatural m n) hm (INT_2.def1 (nat_isInteger hm) (nat_isInteger hn)).1

/-- NEWTON:55 — m gcd (m lcm n) = (n gcd m) lcm m. -/
theorem th55 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) :
    INT_2.gcd m (INT_2.lcm m n) = INT_2.lcm (INT_2.gcd n m) m := by
  rw [th54 hm hn, th53 hn hm]

/-- NEWTON:56 — m divides n -> m gcd k divides n gcd k. -/
theorem th56 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k)
    (hmn : INT_1.divides m n) :
    INT_1.divides (INT_2.gcd m k) (INT_2.gcd n k) := by
  have d := INT_2.def2 (nat_isInteger hm) (nat_isInteger hk)
  have hmk := INT_2.gcd_isNatural m k
  exact (th50 hmk hn hk).mp ⟨INT_2.th9 (nat_isInteger hmk) (nat_isInteger hm) (nat_isInteger hn) d.1 hmn, d.2.1⟩

/-- NEWTON:57 — m divides n -> k gcd m divides k gcd n. -/
theorem th57 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k)
    (hmn : INT_1.divides m n) :
    INT_1.divides (INT_2.gcd k m) (INT_2.gcd k n) := by
  rw [INT_2.gcd_comm (nat_isInteger hk) (nat_isInteger hm), INT_2.gcd_comm (nat_isInteger hk) (nat_isInteger hn)]
  exact th56 hm hn hk hmn

/-- NEWTON:58 (Th58) — n > 0 -> n gcd m > 0. -/
theorem th58 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    (∅ : TarskiSet.{u}) <ᵉ INT_2.gcd n m := by
  refine nat_pos_of_ne_zero (INT_2.gcd_isNatural n m) fun h => ?_
  have ⟨h0, _⟩ := (INT_2.th5 (nat_isInteger hn) (nat_isInteger hm)).mpr h
  exact hn0.2 h0.symm

/-- NEWTON:59 — m > 0 & n > 0 -> m lcm n > 0. -/
theorem th59 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hm0 : (∅ : TarskiSet.{u}) <ᵉ m) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    (∅ : TarskiSet.{u}) <ᵉ INT_2.lcm m n := by
  refine nat_pos_of_ne_zero (INT_2.lcm_isNatural m n) fun h => ?_
  rcases (INT_2.th4 (nat_isInteger hm) (nat_isInteger hn)).mpr h with h0 | h0
  · exact hm0.2 h0.symm
  · exact hn0.2 h0.symm

/-- NEWTON:60 — (n gcd m) lcm (n gcd k) divides n gcd (m lcm k). -/
theorem th60 {m n k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    INT_1.divides (INT_2.lcm (INT_2.gcd n m) (INT_2.gcd n k)) (INT_2.gcd n (INT_2.lcm m k)) := by
  have dmk := INT_2.def1 (nat_isInteger hm) (nat_isInteger hk)
  refine (th45 (INT_2.gcd_isNatural n (INT_2.lcm m k)) (INT_2.gcd_isNatural n m) (INT_2.gcd_isNatural n k)).mp ⟨?_, ?_⟩
  · exact th57 hm (INT_2.lcm_isNatural m k) hn dmk.1
  · exact th57 hk (INT_2.lcm_isNatural m k) hn dmk.2.1

/-- NEWTON:61 — m divides l -> m lcm (n gcd l) divides (m lcm n) gcd l. -/
theorem th61 {m n l : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hl : ORDINAL1.isNatural l)
    (hml : INT_1.divides m l) :
    INT_1.divides (INT_2.lcm m (INT_2.gcd n l)) (INT_2.gcd (INT_2.lcm m n) l) := by
  have dmn := INT_2.def1 (nat_isInteger hm) (nat_isInteger hn)
  have dnl := INT_2.def2 (nat_isInteger hn) (nat_isInteger hl)
  have hmn := INT_2.lcm_isNatural m n
  have hnl := INT_2.gcd_isNatural n l
  refine (th45 (INT_2.gcd_isNatural (INT_2.lcm m n) l) hm hnl).mp ⟨?_, ?_⟩
  · exact (th50 hm hmn hl).mp ⟨dmn.1, hml⟩
  · exact (th50 hnl hmn hl).mp ⟨INT_2.th9 (nat_isInteger hnl) (nat_isInteger hn) (nat_isInteger hmn) dnl.1 dmn.2.1, dnl.2.1⟩

/-- NEWTON:62 — n gcd m divides n lcm m. -/
theorem th62 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) :
    INT_1.divides (INT_2.gcd n m) (INT_2.lcm n m) :=
  INT_2.th9 (nat_isInteger (INT_2.gcd_isNatural n m)) (nat_isInteger hn) (nat_isInteger (INT_2.lcm_isNatural n m))
    (INT_2.def2 (nat_isInteger hn) (nat_isInteger hm)).1 (INT_2.def1 (nat_isInteger hn) (nat_isInteger hm)).1

/-! ## Division, remainder, and Bézout identity (Th63–Th67) -/

/-- NEWTON:63 — 0 < m -> n mod m = n - m * (n div m). -/
theorem th63 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (_hn : ORDINAL1.isNatural n) (hm0 : (∅ : TarskiSet.{u}) <ᵉ m) :
    INT_1.intMod n m = n -ᶜ (m *ᶜ INT_1.intDiv n m) := by
  have hne : m ≠ ∅ := fun h => hm0.2 h.symm
  rw [INT_1.def10_ne hne,
      XCMPLX_0.mul_comm (int_isComplex (INT_1.intDiv_isInteger n m)) (nat_isComplex hm)]

/-- NEWTON:64 — i2 >= 0 -> i1 mod i2 >= 0. -/
theorem th64 {i1 i2 : TarskiSet.{u}} (hi1 : INT_1.isInteger i1)
    (hi2 : INT_1.isInteger i2) (hge : (∅ : TarskiSet.{u}) ≤ᵉ i2) :
    (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod i1 i2 :=
  INT_1.th57 hi1 hi2 hge

/-- NEWTON:65 — i2 > 0 -> i1 mod i2 < i2. -/
theorem th65 {i1 i2 : TarskiSet.{u}} (hi1 : INT_1.isInteger i1)
    (hi2 : INT_1.isInteger i2) (hpos : (∅ : TarskiSet.{u}) <ᵉ i2) :
    INT_1.intMod i1 i2 <ᵉ i2 :=
  INT_1.th58 hi1 hi2 hpos

/-- NEWTON:66 — i2 <> 0 -> i1 = (i1 div i2) * i2 + (i1 mod i2). -/
theorem th66 {i1 i2 : TarskiSet.{u}} (hi1 : INT_1.isInteger i1)
    (hi2 : INT_1.isInteger i2) (hne : i2 ≠ ∅) :
    i1 = (INT_1.intDiv i1 i2 *ᶜ i2) +ᶜ INT_1.intMod i1 i2 :=
  INT_1.th59 hi1 hi2 hne

/-- NEWTON:67 — Bézout's identity: m > 0 or n > 0 -> ex i i1, i * m + i1 * n = m gcd n. -/
theorem th67 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (_h : (∅ : TarskiSet.{u}) <ᵉ m ∨ (∅ : TarskiSet.{u}) <ᵉ n) :
    ∃ i i1 : TarskiSet.{u}, INT_1.isInteger i ∧ INT_1.isInteger i1 ∧
      (i *ᶜ m) +ᶜ (i1 *ᶜ n) = INT_2.gcd m n := by
  obtain ⟨x, y, hx, hy, hbez⟩ := INT_2.gcd_bezout (nat_isInteger hm) (nat_isInteger hn)
  exact ⟨x, y, hx, hy, hbez.symm⟩

/-! ## Prime numbers, SetPrimes, SetPrimenumber, primenumber (Def6–Def8, Th68–Th80) -/

/-- NEWTON:def 6 — SetPrimes = {n in NAT | n is prime}. -/
noncomputable def SetPrimes : TarskiSet.{u} :=
  sep NUMBERS.NAT (fun n => INT_2.isPrime n)

/-- SetPrimes is a subset of NAT. -/
theorem SetPrimes_subset_NAT : (SetPrimes : TarskiSet.{u}) ⊆ NUMBERS.NAT :=
  fun _ hx => ((mem_sep _ _ _).mp hx).1

/-- NEWTON:def 6 characterization. -/
theorem def6 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ (SetPrimes : TarskiSet.{u}) ↔ INT_2.isPrime n := by
  constructor
  · intro h; exact ((mem_sep _ _ _).mp h).2
  · intro h; exact (mem_sep _ _ _).mpr ⟨(ORDINAL1.def12 n).mpr hn, h⟩

/-- NEWTON mode Prime — a prime natural number. -/
def isPrimeNat (p : TarskiSet.{u}) : Prop :=
  ORDINAL1.isNatural p ∧ INT_2.isPrime p

/-- NEWTON:def 7 — SetPrimenumber p = {q in NAT | q < p & q is prime}. -/
noncomputable def SetPrimenumber (p : TarskiSet.{u}) : TarskiSet.{u} :=
  sep NUMBERS.NAT (fun q => q <ᵉ p ∧ INT_2.isPrime q)

/-- SetPrimenumber p is a subset of NAT. -/
theorem SetPrimenumber_subset_NAT (p : TarskiSet.{u}) :
    SetPrimenumber p ⊆ NUMBERS.NAT :=
  fun _ hx => ((mem_sep _ _ _).mp hx).1

/-- NEWTON:def 7 characterization. -/
theorem def7 {p q : TarskiSet.{u}} (hq : ORDINAL1.isNatural q) :
    q ∈ SetPrimenumber p ↔ q <ᵉ p ∧ INT_2.isPrime q := by
  constructor
  · intro h; exact ((mem_sep _ _ _).mp h).2
  · intro h; exact (mem_sep _ _ _).mpr ⟨(ORDINAL1.def12 q).mpr hq, h⟩

/-- NEWTON:68 (Th68) — SetPrimenumber p c= SetPrimes. -/
theorem th68 (p : TarskiSet.{u}) : SetPrimenumber p ⊆ SetPrimes := by
  intro q hq
  have ⟨hqN, _, hqp⟩ := (mem_sep _ _ _).mp hq
  exact (mem_sep _ _ _).mpr ⟨hqN, hqp⟩

/-- NEWTON:69 — p <= q -> SetPrimenumber p c= SetPrimenumber q. -/
theorem th69 {p q : TarskiSet.{u}} (hp : ORDINAL1.isNatural p)
    (hq : ORDINAL1.isNatural q) (hpq : p ≤ᵉ q) :
    SetPrimenumber p ⊆ SetPrimenumber q := by
  intro k hk
  have ⟨hkN, hkp, hkpr⟩ := (mem_sep _ _ _).mp hk
  have hkNat := (ORDINAL1.def12 k).mp hkN
  exact (mem_sep _ _ _).mpr ⟨hkN, lt_le_trans_r (nat_isReal hkNat) (nat_isReal hp) (nat_isReal hq) hkp hpq, hkpr⟩

/-- NEWTON:70 (Th70) — SetPrimenumber p c= Seg p. -/
theorem th70 {p : TarskiSet.{u}} (_hp : ORDINAL1.isNatural p) :
    SetPrimenumber p ⊆ FINSEQ_1.Seg p := by
  intro k hk
  have ⟨hkN, hkp, hkpr⟩ := (mem_sep _ _ _).mp hk
  have hkNat := (ORDINAL1.def12 k).mp hkN
  exact (FINSEQ_1.def1 p k).mpr ⟨hkNat, hkpr.1.1, hkp.1⟩

/-- NEWTON:71 (Th71) — SetPrimenumber p is finite. -/
theorem th71 {p : TarskiSet.{u}} (hp : ORDINAL1.isNatural p) :
    FINSET_1.isFinite (SetPrimenumber p) :=
  FINSET_1.subset_isFinite (th70 hp) (FINSEQ_1.seg_isFinite hp)

/-- NEWTON:72 (Th72) — Euclid's theorem: for every natural l, there is a prime p > l. -/
theorem th72 {l : TarskiSet.{u}} (hl : ORDINAL1.isNatural l) :
    ∃ p : TarskiSet.{u}, ORDINAL1.isNatural p ∧ INT_2.isPrime p ∧ l <ᵉ p := by
  let m := fact l +ᶜ FUNCT_3.one
  have hmN : ORDINAL1.isNatural m := NAT_1.add_isNatural (fact_isNatural hl) one_isNatural
  have hf1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ fact l :=
    nat_ge_one_of_ne_zero (fact_isNatural hl) (fun h => (th17 hl).2 h.symm)
  have hm2 : (XCMPLX_1.two : TarskiSet.{u}) ≤ᵉ m := by
    rw [two_eq_one_add_one]
    exact (XREAL_1.th6 one_isReal (fact_isReal hl) one_isReal).mp hf1
  obtain ⟨p, hpN_mem, hp_prime, hp_div⟩ := INT_2.th31 hmN hm2
  have hpN := (ORDINAL1.def12 p).mp hpN_mem
  have hp1 : p ≠ FUNCT_3.one := fun h => hp_prime.1.2 h.symm
  have hp0 : p ≠ ∅ := fun h => by
    have h01 := lt_trans_r zero_isReal one_isReal (nat_isReal hpN) zero_lt_one hp_prime.1
    exact h01.2 h.symm
  exact ⟨p, hpN, hp_prime, th42 hpN hl hp1 hp0 hp_div⟩

/-- NEWTON:73 — SetPrimenumber m c= Seg m. -/
theorem th73 {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) :
    SetPrimenumber m ⊆ FINSEQ_1.Seg m :=
  th70 hm

/-- NEWTON:74 — k >= m -> not (k in SetPrimenumber m). -/
theorem th74 {k m : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hm : ORDINAL1.isNatural m) (hkm : m ≤ᵉ k) :
    k ∉ SetPrimenumber m := by
  intro h
  have ⟨hlt, _⟩ := (def7 hk).mp h
  exact hlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hk)) (XXREAL_0.real_isExtReal (nat_isReal hm)) hlt.1 hkm)

/-- NEWTON:75 — SetPrimenumber n U {n} is finite. -/
theorem th75 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (SetPrimenumber n ∪ TARSKI.singleton n) :=
  FINSET_1.union_isFinite (th71 hn) (FINSET_1.singleton_isFinite n)

/-- NEWTON:76 (Th76) — for Prime f and Nat g with f < g, SetPrimenumber f U {f} c= SetPrimenumber g. -/
theorem th76 {f g : TarskiSet.{u}} (hf : isPrimeNat f) (hg : ORDINAL1.isNatural g)
    (hfg : f <ᵉ g) :
    SetPrimenumber f ∪ TARSKI.singleton f ⊆ SetPrimenumber g := by
  intro x hx
  rcases (XBOOLE_0.def3 _ _ _).mp hx with hL | hR
  · exact th69 hf.1 hg hfg.1 x hL
  · rw [(TARSKI.def1 _ _).mp hR]
    exact (def7 hf.1).mpr ⟨hfg, hf.2⟩

/-- NEWTON:77 — k >= m -> not (k in SetPrimenumber m). -/
theorem th77 {k m : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hm : ORDINAL1.isNatural m) (hkm : m ≤ᵉ k) :
    k ∉ SetPrimenumber m :=
  th74 hk hm hkm

/-- Existence & uniqueness of the n-th prime (used for NEWTON:def 8). -/
private theorem card_isNatural_of_finite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hX
  have h1 := (CARD_1.th5 X n).mp heq
  rw [h1, CARD_1.card_of_cardinal (CARD_1.th37 hn)]
  exact hn

private theorem card_le_of_subset {A B : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A) (hB : FINSET_1.isFinite B) (hAB : A ⊆ B) :
    CARD_1.card A ≤ᵉ CARD_1.card B := by
  have hsub : CARD_1.card A ⊆ CARD_1.card B := CARD_1.th11 hAB
  have haN := card_isNatural_of_finite hA
  have hbN := card_isNatural_of_finite hB
  exact (NAT_1.th39 haN hbN).mpr hsub

theorem primenumber_exists (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n) :
    ∃ p : TarskiSet.{u}, isPrimeNat p ∧ n = CARD_1.card (SetPrimenumber p) := by
  refine NAT_1.sch_NatInd (fun k => ∃ p, isPrimeNat p ∧ k = CARD_1.card (SetPrimenumber p)) ?_ ?_ n hn
  · refine ⟨XCMPLX_1.two, ⟨two_isNatural, INT_2.th28⟩, ?_⟩
    have hemp : SetPrimenumber (XCMPLX_1.two : TarskiSet.{u}) = ∅ := by
      refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
      have ⟨hxN, hx2, hxpr⟩ := (mem_sep _ _ _).mp hx
      have hxNat := (ORDINAL1.def12 x).mp hxN
      have h2x : (XCMPLX_1.two : TarskiSet.{u}) ≤ᵉ x := by
        rw [two_eq_one_add_one]; exact (nat_lt_iff_add_one_le one_isNatural hxNat).mp hxpr.1
      exact (hx2.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hxNat)) (XXREAL_0.real_isExtReal two_isReal) hx2.1 h2x)).elim
    rw [hemp, CARD_1.th27]
  · intro k hk ⟨m, hm, hkcard⟩
    have hex : ∃ p, ORDINAL1.isNatural p ∧ INT_2.isPrime p ∧ m <ᵉ p := th72 hm.1
    obtain ⟨p, hpN, ⟨hp_pr, hmp⟩, hmin⟩ :=
      NAT_1.sch_Min (fun q => INT_2.isPrime q ∧ m <ᵉ q) hex
    have hset : SetPrimenumber p = SetPrimenumber m ∪ TARSKI.singleton m := by
      refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => th76 hm hpN hmp x hx⟩
      have ⟨hxN, hxp, hxpr⟩ := (mem_sep _ _ _).mp hx
      have hxNat := (ORDINAL1.def12 x).mp hxN
      rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hxNat)) (XXREAL_0.real_isExtReal (nat_isReal hm.1)) with hxm | hmx
      · by_cases heq : x = m
        · rw [heq]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((def7 hxNat).mpr ⟨⟨hxm, heq⟩, hxpr⟩))
      · by_cases heq : m = x
        · rw [← heq]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
        · have hle := hmin x hxNat ⟨hxpr, ⟨hmx, heq⟩⟩
          exact (hxp.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hxNat)) (XXREAL_0.real_isExtReal (nat_isReal hpN)) hxp.1 hle)).elim
    refine ⟨p, ⟨hpN, hp_pr⟩, ?_⟩
    rw [hset, CARD_2.th41 (th71 hm.1) (th74 hm.1 hm.1 (le_refl_r (nat_isReal hm.1))), ← hkcard]

private theorem primenumber_uniq {n p q : TarskiSet.{u}}
    (hp : isPrimeNat p) (hq : isPrimeNat q)
    (h1 : n = CARD_1.card (SetPrimenumber p))
    (h2 : n = CARD_1.card (SetPrimenumber q)) : p = q := by
  have heq : CARD_1.card (SetPrimenumber p) = CARD_1.card (SetPrimenumber q) := h1.symm.trans h2
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hp.1)) (XXREAL_0.real_isExtReal (nat_isReal hq.1)) with hpq | hqp
  · by_cases h : p = q
    · exact h
    · have hlt : p <ᵉ q := ⟨hpq, h⟩
      have hsub := th76 hp hq.1 hlt
      have hle := card_le_of_subset (th75 hp.1) (th71 hq.1) hsub
      rw [CARD_2.th41 (th71 hp.1) (th74 hp.1 hp.1 (le_refl_r (nat_isReal hp.1))), heq] at hle
      have hcardN := card_isNatural_of_finite (th71 hq.1)
      exact ((nat_lt_succ hcardN).2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hcardN))
        (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hcardN one_isNatural))) (nat_lt_succ hcardN).1 hle)).elim
  · by_cases h : q = p
    · exact h.symm
    · have hlt : q <ᵉ p := ⟨hqp, h⟩
      have hsub := th76 hq hp.1 hlt
      have hle := card_le_of_subset (th75 hq.1) (th71 hp.1) hsub
      rw [CARD_2.th41 (th71 hq.1) (th74 hq.1 hq.1 (le_refl_r (nat_isReal hq.1))), ← heq] at hle
      have hcardN := card_isNatural_of_finite (th71 hp.1)
      exact ((nat_lt_succ hcardN).2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hcardN))
        (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hcardN one_isNatural))) (nat_lt_succ hcardN).1 hle)).elim

/-- NEWTON:def 8 — primenumber n is the unique prime p such that n = card (SetPrimenumber p). -/
noncomputable def primenumber (n : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural n then Classical.choose (primenumber_exists n h) else XCMPLX_1.two

/-- NEWTON:def 8 characterization. -/
theorem def8 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isPrimeNat (primenumber n) ∧ n = CARD_1.card (SetPrimenumber (primenumber n)) := by
  unfold primenumber
  rw [dite_eq_left hn]
  exact Classical.choose_spec (primenumber_exists n hn)

/-- NEWTON:78 — SetPrimenumber n = {k in NAT | k < n & k is prime}. -/
theorem th78 (n : TarskiSet.{u}) :
    SetPrimenumber n = sep NUMBERS.NAT (fun k => k <ᵉ n ∧ INT_2.isPrime k) := rfl

/-- NEWTON:79 (Th79) — SetPrimes is infinite. -/
theorem th79 : ¬ FINSET_1.isFinite (SetPrimes : TarskiSet.{u}) := by
  intro hfin
  have hcardN := card_isNatural_of_finite hfin
  let n := CARD_1.card (SetPrimes : TarskiSet.{u})
  have ⟨hp, hncard⟩ := def8 hcardN
  have hsub : SetPrimenumber (primenumber n) ∪ TARSKI.singleton (primenumber n) ⊆ SetPrimes := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hL | hR
    · exact th68 _ x hL
    · rw [(TARSKI.def1 _ _).mp hR]
      exact (def6 hp.1).mpr hp.2
  have hle := card_le_of_subset (th75 hp.1) hfin hsub
  rw [CARD_2.th41 (th71 hp.1) (th74 hp.1 hp.1 (le_refl_r (nat_isReal hp.1))), ← hncard] at hle
  exact (nat_lt_succ hcardN).2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hcardN))
    (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hcardN one_isNatural))) (nat_lt_succ hcardN).1 hle)

/-- NEWTON:80 — Euclid's lemma: i is prime -> i divides m * n -> i divides m or i divides n. -/
theorem th80 {i m n : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hpr : INT_2.isPrime i) (hdiv : INT_1.divides i (m *ᶜ n)) :
    INT_1.divides i m ∨ INT_1.divides i n := by
  by_cases hdm : INT_1.divides i m
  · exact Or.inl hdm
  · refine Or.inr ?_
    have hg := INT_2.gcd_isNatural m i
    have d := INT_2.def2 (nat_isInteger hm) (nat_isInteger hi)
    have hgi : INT_2.gcd m i = FUNCT_3.one := by
      rcases hpr.2 (INT_2.gcd m i) hg d.2.1 with h1 | hi'
      · exact h1
      · rw [hi'] at d
        exact (hdm d.1).elim
    exact INT_2.th25 (nat_isInteger hm) (nat_isInteger hn) (nat_isInteger hi) hdiv hgi

/-! ## Squares, powers, Euclidean scheme, and 2-adic uniqueness (Th81–Th89, sch_Euklides9) -/

/-- NEWTON:81 — x |^ 2 = x * x & x^2 = x |^ 2. -/
theorem th81 {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) :
    pow x (XCMPLX_1.two : TarskiSet.{u}) = x *ᶜ x ∧
    SQUARE_1.sq x = pow x (XCMPLX_1.two : TarskiSet.{u}) := by
  have h : pow x (XCMPLX_1.two : TarskiSet.{u}) = x *ᶜ x := by
    rw [two_eq_one_add_one]
    rw [th6 hx one_isNatural, th5 hx]
  exact ⟨h, h.symm⟩

/-- NEWTON:82 — integer div/mod agree with natural div/mod on NAT. -/
theorem th82 (m n : TarskiSet.{u}) :
    INT_1.intDiv m n = INT_1.intDiv m n ∧ INT_1.intMod m n = INT_1.intMod m n :=
  ⟨rfl, rfl⟩

/-- NEWTON:83 — x > 0 -> x |^ k > 0. -/
theorem th83 {x k : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hk : ORDINAL1.isNatural k) (hx0 : (∅ : TarskiSet.{u}) <ᵉ x) :
    (∅ : TarskiSet.{u}) <ᵉ pow x k := by
  refine NAT_1.sch_NatInd (fun m => (∅ : TarskiSet.{u}) <ᵉ pow x m) ?_ ?_ k hk
  · rw [th4]; exact zero_lt_one
  · intro m hm ih
    rw [th6 (XREAL_0.real_isComplex hx) hm]
    exact XREAL_1.th129 (pow_isReal hx hm) hx ih hx0

/-- NEWTON:84 — n > 0 -> 0 |^ n = 0. -/
theorem th84 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    pow (∅ : TarskiSet.{u}) n = ∅ :=
  th11 hn (nat_ge_one_of_ne_zero hn (fun h => hn0.2 h.symm))

/-- NEWTON redefinition: m |^ n in NAT for m, n in NAT. -/
theorem pow_mem_NAT {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) : pow m n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mpr (pow_isNatural hm hn)

/-- NEWTON:85 (Th85) — 2 |^ n >= n + 1. -/
theorem th85 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one ≤ᵉ pow (XCMPLX_1.two : TarskiSet.{u}) n := by
  refine NAT_1.sch_NatInd (fun k => k +ᶜ FUNCT_3.one ≤ᵉ pow (XCMPLX_1.two : TarskiSet.{u}) k) ?_ ?_ n hn
  · rw [zero_add_c one_isComplex, th4]; exact le_refl_r one_isReal
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    rw [th6 two_isComplex hk]
    have h2pow : pow (XCMPLX_1.two : TarskiSet.{u}) k *ᶜ XCMPLX_1.two =
        pow (XCMPLX_1.two : TarskiSet.{u}) k +ᶜ pow (XCMPLX_1.two : TarskiSet.{u}) k := by
      rw [XCMPLX_0.mul_comm (pow_isComplex two_isComplex hk) two_isComplex,
          XCMPLX_1.th11 (pow_isComplex two_isComplex hk)]
    rw [h2pow]
    have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ pow (XCMPLX_1.two : TarskiSet.{u}) k :=
      le_trans_r one_isReal (nat_isReal hk1) (pow_isReal two_isReal hk)
        (by rw [XCMPLX_0.add_comm (nat_isComplex hk) one_isComplex]; exact NAT_1.th11 one_isNatural hk) ih
    exact XREAL_1.th7 (nat_isReal hk1) (pow_isReal two_isReal hk) one_isReal (pow_isReal two_isReal hk) ih h1le

/-- NEWTON:86 — 2 |^ n > n. -/
theorem th86 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ pow (XCMPLX_1.two : TarskiSet.{u}) n :=
  lt_le_trans_r (nat_isReal hn) (nat_isReal (NAT_1.add_isNatural hn one_isNatural))
    (pow_isReal two_isReal hn) (nat_lt_succ hn) (th85 hn)

/-- NEWTON:sch Euklides9 — Euclidean algorithm termination scheme. -/
theorem sch_Euklides9 {F G : TarskiSet.{u} → TarskiSet.{u}} {a b : TarskiSet.{u}}
    (_ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hF : ∀ k, ORDINAL1.isNatural k → ORDINAL1.isNatural (F k))
    (hG : ∀ k, ORDINAL1.isNatural k → ORDINAL1.isNatural (G k))
    (_hb0 : (∅ : TarskiSet.{u}) <ᵉ b)
    (_hba : b <ᵉ a)
    (hF0 : F ∅ = a)
    (hG0 : G ∅ = b)
    (hstep : ∀ k, ORDINAL1.isNatural k → (∅ : TarskiSet.{u}) <ᵉ G k →
      F (k +ᶜ FUNCT_3.one) = G k ∧ G (k +ᶜ FUNCT_3.one) = INT_1.intMod (F k) (G k)) :
    ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ F k = INT_2.gcd a b ∧ G k = ∅ := by
  -- First, invariant: while ∀ j < k, G j > 0, gcd (F k) (G k) = gcd a b.
  -- Second, ∃ k, G k = 0 because G is strictly decreasing while positive.
  have hex0 : ∃ k, ORDINAL1.isNatural k ∧ G k = ∅ := by
    refine Classical.byContradiction fun hnone => ?_
    have hpos : ∀ k, ORDINAL1.isNatural k → (∅ : TarskiSet.{u}) <ᵉ G k := by
      intro k hk
      refine nat_pos_of_ne_zero (hG k hk) fun hz => hnone ⟨k, hk, hz⟩
    -- Take the minimum value of G k over all natural k
    obtain ⟨m, hmN, ⟨k0, hk0, hGk0⟩, hmin⟩ :=
      NAT_1.sch_Min (fun v => ∃ k, ORDINAL1.isNatural k ∧ G k = v)
        ⟨b, hb, ∅, zero_isNatural, hG0⟩
    have hlt : G (k0 +ᶜ FUNCT_3.one) <ᵉ m := by
      have ⟨_, hGnext⟩ := hstep k0 hk0 (hpos k0 hk0)
      rw [hGnext, ← hGk0]
      exact NAT_D.th1 (hG k0 hk0) (hF k0 hk0) (hpos k0 hk0)
    have hle := hmin (G (k0 +ᶜ FUNCT_3.one)) (hG _ (NAT_1.add_isNatural hk0 one_isNatural))
      ⟨k0 +ᶜ FUNCT_3.one, NAT_1.add_isNatural hk0 one_isNatural, rfl⟩
    exact hlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal (hG _ (NAT_1.add_isNatural hk0 one_isNatural))))
      (XXREAL_0.real_isExtReal (nat_isReal hmN)) hlt.1 hle)
  -- Take the least k with G k = 0
  obtain ⟨k, hkN, hGk0, hkmin⟩ := NAT_1.sch_Min (fun j => G j = ∅) hex0
  -- By induction on j ≤ k, gcd (F j) (G j) = gcd a b
  have hinv : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ k → INT_2.gcd (F j) (G j) = INT_2.gcd a b := by
    refine NAT_1.sch_NatInd (fun j => j ≤ᵉ k → INT_2.gcd (F j) (G j) = INT_2.gcd a b) ?_ ?_
    · intro _; rw [hF0, hG0]
    · intro j hj ih hj1k
      have hjk : j <ᵉ k := lt_le_trans_r (nat_isReal hj) (nat_isReal (NAT_1.add_isNatural hj one_isNatural))
        (nat_isReal hkN) (nat_lt_succ hj) hj1k
      have hGjpos : (∅ : TarskiSet.{u}) <ᵉ G j := by
        refine nat_pos_of_ne_zero (hG j hj) fun hz => ?_
        have hle := hkmin j hj hz
        exact hjk.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hj)) (XXREAL_0.real_isExtReal (nat_isReal hkN)) hjk.1 hle)
      have ⟨hFn, hGn⟩ := hstep j hj hGjpos
      rw [hFn, hGn, ← NAT_D.th28 (hF j hj) (hG j hj) hGjpos]
      exact ih hjk.1
  have hgcd := hinv k hkN (le_refl_r (nat_isReal hkN))
  rw [hGk0, th52 (hF k hkN)] at hgcd
  exact ⟨k, hkN, hgcd, hGk0⟩

/-- NEWTON:87 (Th87) — r <> 0 or n = 0 iff r |^ n <> 0. -/
theorem th87 {r n : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hn : ORDINAL1.isNatural n) :
    (r ≠ ∅ ∨ n = ∅) ↔ pow r n ≠ ∅ := by
  constructor
  · rintro (hr0 | hn0)
    · refine NAT_1.sch_NatInd (fun k => pow r k ≠ ∅) ?_ ?_ n hn
      · rw [th4]; exact fun h => zero_lt_one.2 h.symm
      · intro k hk ih
        rw [th6 (XREAL_0.real_isComplex hr) hk]
        exact fun h => (XCMPLX_1.th6 (pow_isComplex (XREAL_0.real_isComplex hr) hk)
          (XREAL_0.real_isComplex hr) h).elim ih hr0
    · rw [hn0, th4]; exact fun h => zero_lt_one.2 h.symm
  · intro hpow
    by_cases hn0 : n = ∅
    · exact Or.inr hn0
    · refine Or.inl fun hr0 => hpow ?_
      rw [hr0]
      exact th11 hn (nat_ge_one_of_ne_zero hn hn0)

/-- Helper: 2 does not divide 2 * m + 1. -/
private theorem not_two_divides_odd {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) :
    ¬ INT_1.divides (XCMPLX_1.two : TarskiSet.{u}) ((XCMPLX_1.two *ᶜ m) +ᶜ FUNCT_3.one) := by
  have h2div : INT_1.divides (XCMPLX_1.two : TarskiSet.{u}) (XCMPLX_1.two *ᶜ m) :=
    (NAT_D.def3 two_isNatural (NAT_1.mul_isNatural two_isNatural hm)).mpr ⟨m, hm, rfl⟩
  exact th39 two_isNatural (NAT_1.mul_isNatural two_isNatural hm) (fun h => one_lt_two.2 h.symm) h2div

/-- Helper: n1 <= n2 in (2|^n1)*(2*m1+1) = (2|^n2)*(2*m2+1) forces n1 = n2. -/
private theorem mul_left_cancel_c {c a b : TarskiSet.{u}}
    (hc : XCMPLX_0.isComplex c) (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc0 : c ≠ ∅) (heq : c *ᶜ a = c *ᶜ b) : a = b := by
  have h1 : a *ᶜ c = b *ᶜ c := by
    rw [XCMPLX_0.mul_comm ha hc, XCMPLX_0.mul_comm hb hc]; exact heq
  exact XCMPLX_1.th5 ha hb hc hc0 h1

private theorem th88_aux {n1 n2 m1 m2 : TarskiSet.{u}}
    (hn1 : ORDINAL1.isNatural n1) (hn2 : ORDINAL1.isNatural n2)
    (hm1 : ORDINAL1.isNatural m1) (hm2 : ORDINAL1.isNatural m2)
    (hle : n1 ≤ᵉ n2)
    (heq : pow (XCMPLX_1.two : TarskiSet.{u}) n1 *ᶜ ((XCMPLX_1.two *ᶜ m1) +ᶜ FUNCT_3.one) =
           pow (XCMPLX_1.two : TarskiSet.{u}) n2 *ᶜ ((XCMPLX_1.two *ᶜ m2) +ᶜ FUNCT_3.one)) :
    n1 = n2 := by
  refine Classical.byContradiction fun hne => ?_
  have hlt : n1 <ᵉ n2 := ⟨hle, hne⟩
  have hdN := nat_sub_isNatural hn2 hn1 hle
  have hdpos : (∅ : TarskiSet.{u}) <ᵉ n2 -ᶜ n1 := XREAL_1.th50 (nat_isReal hn1) (nat_isReal hn2) hlt
  have hd1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n2 -ᶜ n1 := nat_ge_one_of_ne_zero hdN (fun h => hdpos.2 h.symm)
  have hd'N := nat_sub_isNatural hdN one_isNatural hd1
  have hn2eq : n2 = n1 +ᶜ ((n2 -ᶜ n1 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
    rw [← XCMPLX_1.th27 (nat_isComplex hdN) one_isComplex,
        XCMPLX_0.add_comm (nat_isComplex hn1) (nat_isComplex hdN),
        ← XCMPLX_1.th27 (nat_isComplex hn2) (nat_isComplex hn1)]
  rw [hn2eq, th8 two_isComplex hn1 (NAT_1.add_isNatural hd'N one_isNatural),
      ← XCMPLX_1.th4 (pow_isComplex two_isComplex hn1)
        (pow_isComplex two_isComplex (NAT_1.add_isNatural hd'N one_isNatural))
        (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm2) one_isNatural))] at heq
  have hpne : pow (XCMPLX_1.two : TarskiSet.{u}) n1 ≠ ∅ :=
    (th87 two_isReal hn1).mp (Or.inl fun h => zero_lt_two.2 h.symm)
  have hcancel : (XCMPLX_1.two *ᶜ m1) +ᶜ FUNCT_3.one =
      pow (XCMPLX_1.two : TarskiSet.{u}) ((n2 -ᶜ n1 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) *ᶜ
      ((XCMPLX_1.two *ᶜ m2) +ᶜ FUNCT_3.one) :=
    mul_left_cancel_c (pow_isComplex two_isComplex hn1)
      (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm1) one_isNatural))
      (XCMPLX_0.mul_isComplex (pow_isComplex two_isComplex (NAT_1.add_isNatural hd'N one_isNatural))
        (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm2) one_isNatural)))
      hpne heq
  rw [th6 two_isComplex hd'N] at hcancel
  have hdiv2 : INT_1.divides (XCMPLX_1.two : TarskiSet.{u}) ((XCMPLX_1.two *ᶜ m1) +ᶜ FUNCT_3.one) := by
    refine (NAT_D.def3 two_isNatural (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm1) one_isNatural)).mpr
      ⟨pow (XCMPLX_1.two : TarskiSet.{u}) (n2 -ᶜ n1 -ᶜ FUNCT_3.one) *ᶜ ((XCMPLX_1.two *ᶜ m2) +ᶜ FUNCT_3.one),
       NAT_1.mul_isNatural (pow_isNatural two_isNatural hd'N)
         (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm2) one_isNatural), ?_⟩
    rw [hcancel,
        XCMPLX_0.mul_comm (pow_isComplex two_isComplex hd'N) two_isComplex,
        XCMPLX_1.th4 two_isComplex (pow_isComplex two_isComplex hd'N)
          (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm2) one_isNatural))]
  exact not_two_divides_odd hm1 hdiv2

/-- NEWTON:88 — (2 |^ n1) * (2 * m1 + 1) = (2 |^ n2) * (2 * m2 + 1) -> n1 = n2 & m1 = m2. -/
theorem th88 {n1 n2 m1 m2 : TarskiSet.{u}}
    (hn1 : ORDINAL1.isNatural n1) (hn2 : ORDINAL1.isNatural n2)
    (hm1 : ORDINAL1.isNatural m1) (hm2 : ORDINAL1.isNatural m2)
    (heq : pow (XCMPLX_1.two : TarskiSet.{u}) n1 *ᶜ ((XCMPLX_1.two *ᶜ m1) +ᶜ FUNCT_3.one) =
           pow (XCMPLX_1.two : TarskiSet.{u}) n2 *ᶜ ((XCMPLX_1.two *ᶜ m2) +ᶜ FUNCT_3.one)) :
    n1 = n2 ∧ m1 = m2 := by
  have hn : n1 = n2 := by
    rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hn1)) (XXREAL_0.real_isExtReal (nat_isReal hn2)) with h12 | h21
    · exact th88_aux hn1 hn2 hm1 hm2 h12 heq
    · exact (th88_aux hn2 hn1 hm2 hm1 h21 heq.symm).symm
  refine ⟨hn, ?_⟩
  subst hn
  have hpne : pow (XCMPLX_1.two : TarskiSet.{u}) n1 ≠ ∅ :=
    (th87 two_isReal hn1).mp (Or.inl fun h => zero_lt_two.2 h.symm)
  have h1 := mul_left_cancel_c (pow_isComplex two_isComplex hn1)
    (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm1) one_isNatural))
    (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hm2) one_isNatural))
    hpne heq
  have h2 := XCMPLX_1.th2 (nat_isComplex (NAT_1.mul_isNatural two_isNatural hm1))
    (nat_isComplex (NAT_1.mul_isNatural two_isNatural hm2)) one_isComplex h1
  exact mul_left_cancel_c two_isComplex (nat_isComplex hm1) (nat_isComplex hm2)
    (fun h => zero_lt_two.2 h.symm) h2

/-- NEWTON:89 — k <= n -> m |^ k divides m |^ n. -/
theorem th89 {k n m : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (hkn : k ≤ᵉ n) :
    INT_1.divides (pow m k) (pow m n) := by
  have hd := nat_sub_isNatural hn hk hkn
  have hneq : k +ᶜ (n -ᶜ k) = n := by
    rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hd),
        ← XCMPLX_1.th27 (nat_isComplex hn) (nat_isComplex hk)]
  refine (NAT_D.def3 (pow_isNatural hm hk) (pow_isNatural hm hn)).mpr
    ⟨pow m (n -ᶜ k), pow_isNatural hm hd, ?_⟩
  rw [← th8 (nat_isComplex hm) hk hd, hneq]

end NEWTON

end
