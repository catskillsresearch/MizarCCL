module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.SQUARE_1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.SETWISEO
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQOP
public import MizarCCL.FINSOP_1
public import MizarCCL.SETWOP_2
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.RFUNCT_1

@[expose] public section

/-!
# RVSUM_1: The Sum and Product of Finite Sequences of Real Numbers

Translation of Mizar article RVSUM_1 (Czesław Byliński, 1990) into Lean 4
under the pure TarskiSet foundation.

Contains:
- Definitions: sqrreal (def2), rmultreal (x multreal, def3), Sum (def10),
  Product (def13), dot (|(x1, x2)|, def16), areOrthogonal (def17),
  plus redefinitions of diffreal, F1+F2, -F, F1-F2, r*F, sqr F, mlt(F1, F2),
  and their FinSequence of REAL / i-tuples_on REAL / REAL typings.
- All 145 numbered theorems (th1–th145, 0 canceled).
-/

namespace RVSUM_1

open TarskiSet
open scoped XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local prefix:75 "invᶜ " => XCMPLX_0.inv
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

/-! ## Private Arithmetic & Sequence Helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem isFunctionOf_dom {f X Y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y)
    (hY : Y ≠ ∅) : RELAT_1.dom f = X :=
  ((FUNCT_2.def1 f X Y).mp hf.2).1 hY

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have heq : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro x
    show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
    rw [TARSKI.def1, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id⟩
  rw [heq]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNatural

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem neg_one_isComplex : XCMPLX_0.isComplex (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XCMPLX_0.neg_isComplex one_isComplex

noncomputable def two : TarskiSet.{u} := FUNCT_3.one +ᶜ FUNCT_3.one

private theorem two_isReal : XREAL_0.isReal (two : TarskiSet.{u}) :=
  XREAL_0.add_isReal one_isReal one_isReal

private theorem two_isComplex : XCMPLX_0.isComplex (two : TarskiSet.{u}) :=
  XREAL_0.real_isComplex two_isReal

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem COMPLEX_nonempty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX := zero_isComplex
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem id_isUnOp_REAL : BINOP_1.isUnOp (RELAT_1.id (NUMBERS.REAL : TarskiSet.{u})) NUMBERS.REAL := by
  refine ⟨⟨FUNCT_1.id_isFunction _, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation _ z hz)
    have h1 := (RELAT_1.def10 _ _ _).mp hz
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, h1.1, h1.2 ▸ h1.1, rfl⟩
  · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => RELAT_1.id_dom _, fun h => (REAL_nonempty h).elim⟩

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem seg_zero_empty : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := by
  refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
  have ⟨hxN, h1x, hx0⟩ := (FINSEQ_1.def1 ∅ x).mp hx
  have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) :=
    XXREAL_0.th2 (XXREAL_0.real_isExtReal one_isReal) (XXREAL_0.real_isExtReal (XREAL_0.natural_isReal hxN))
      (XXREAL_0.real_isExtReal zero_isReal) h1x hx0
  exact (zero_lt_one.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal zero_isReal) (XXREAL_0.real_isExtReal one_isReal) zero_lt_one.1 h10)).elim

private theorem len_zero_eq_empty {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = ∅) : p = ∅ := by
  have hdom : RELAT_1.dom p = ∅ := by rw [← FINSEQ_1.def3 hp, hlen, seg_zero_empty]
  refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  obtain ⟨a, b, rfl⟩ := hp.1.1 z hz
  have ha : a ∈ RELAT_1.dom p := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  rw [hdom] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim

private theorem nat_add_one_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k +ᶜ FUNCT_3.one ≠ ∅ := by
  intro heq
  have h4 := XREAL_1.th7 zero_isReal (XREAL_0.natural_isReal hk) one_isReal one_isReal (NAT_1.th2 hk)
    (XXREAL_0.le_refl (XXREAL_0.real_isExtReal one_isReal))
  rw [XCMPLX_0.add_comm zero_isComplex one_isComplex] at h4
  have h01 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
    obtain ⟨r, s, hr, hs, hEq⟩ := ARYTM_0.th9 one_isComplex
    have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
    rw [hEq, XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0R h0R, ARYTM_0.th11 hr h0R rfl, ARYTM_0.th11 hs h0R rfl]
  rw [h01, heq] at h4
  exact zero_lt_one.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal zero_isReal) (XXREAL_0.real_isExtReal one_isReal) zero_lt_one.1 h4)

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0R h0R,
      ARYTM_0.th11 hr h0R rfl, ARYTM_0.th11 hs h0R rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha, add_zero_c ha]

private theorem neg_zero_c : -ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (XCMPLX_0.neg_uniq zero_isComplex zero_isComplex (add_zero_c zero_isComplex)).symm

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1R : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp one_isReal
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  have h1C : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1C, XCMPLX_0.mul_mkComplex hr hs h1R h0R,
      ARYTM_0.th19 hr h1R rfl, ARYTM_0.th12 hs h0R rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr h0R rfl, ARYTM_0.th12 hr h0R rfl,
      ARYTM_0.th19 hs h1R rfl, ARYTM_0.add_comm h0R hs, ARYTM_0.th11 hs h0R rfl]

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha, mul_one_c ha]

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h1 : a *ᶜ (∅ : TarskiSet.{u}) = a *ᶜ (∅ : TarskiSet.{u}) +ᶜ a *ᶜ (∅ : TarskiSet.{u}) := by
    calc a *ᶜ (∅ : TarskiSet.{u}) = a *ᶜ ((∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u})) := by
          rw [add_zero_c zero_isComplex]
      _ = a *ᶜ (∅ : TarskiSet.{u}) +ᶜ a *ᶜ (∅ : TarskiSet.{u}) := XCMPLX_1.th8 ha zero_isComplex zero_isComplex
  exact XCMPLX_1.th3 (XCMPLX_0.mul_isComplex ha zero_isComplex) (XCMPLX_0.mul_isComplex ha zero_isComplex) h1

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex ha, mul_zero_c ha]

private theorem neg_one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (-ᶜ FUNCT_3.one) *ᶜ a = -ᶜ a := by
  rw [XCMPLX_1.th174 one_isComplex ha, one_mul_c ha]

private theorem two_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    two *ᶜ a = a +ᶜ a := by
  rw [XCMPLX_0.mul_comm two_isComplex ha, two, XCMPLX_1.th8 ha one_isComplex one_isComplex, mul_one_c ha]

private theorem isRealValued_isComplexValued {F : TarskiSet.{u}}
    (hF : VALUED_0.isRealValued F) : VALUED_0.isComplexValued F :=
  XBOOLE_1.th1 hF XCMPLX_0.lm4

private theorem isFinSeqOf_REAL_isComplexValued {F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) : VALUED_0.isComplexValued F :=
  isRealValued_isComplexValued hF.2

private theorem apply_isReal_of_realValued {F s : TarskiSet.{u}}
    (hfn : FUNCT_1.isFunction F) (hr : VALUED_0.isRealValued F) :
    XREAL_0.isReal (FUNCT_1.apply F s) := by
  by_cases hs : s ∈ RELAT_1.dom F
  · exact (XREAL_0.def1 _).mpr (hr _ (FUNCT_1.th3 hfn.2 hs))
  · rw [FUNCT_1.def2.2 hs]; exact zero_isReal

private theorem apply_isComplex_of_complexValued {F s : TarskiSet.{u}}
    (hfn : FUNCT_1.isFunction F) (hc : VALUED_0.isComplexValued F) :
    XCMPLX_0.isComplex (FUNCT_1.apply F s) := by
  by_cases hs : s ∈ RELAT_1.dom F
  · exact hc _ (FUNCT_1.th3 hfn.2 hs)
  · rw [FUNCT_1.def2.2 hs]; exact zero_isComplex

private theorem tuple_dom {i D R : TarskiSet.{u}}
    (hR : FINSEQ_2.isTupleOf i D R) : RELAT_1.dom R = FINSEQ_1.Seg i := by
  rw [← FINSEQ_1.def3 hR.1.1, hR.2]

private theorem len_eq_of_dom_seg {F i : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequence F) (hi : ORDINAL1.isNatural i)
    (hd : RELAT_1.dom F = FINSEQ_1.Seg i) : FINSEQ_1.len F = i :=
  FINSEQ_1.th6 (FINSEQ_1.len_isNatural hF) hi ((FINSEQ_1.def3 hF).trans hd)

private theorem singleton_dom (x : TarskiSet.{u}) :
    RELAT_1.dom (FINSEQ_1.singletonSeq x) = FINSEQ_1.Seg FUNCT_3.one :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem singleton_apply_one (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem mem_seg_one_iff (c : TarskiSet.{u}) :
    c ∈ FINSEQ_1.Seg (FUNCT_3.one : TarskiSet.{u}) ↔ c = FUNCT_3.one := by
  rw [FINSEQ_1.th2.1, TARSKI.def1]

private theorem constSeq_dom (i a : TarskiSet.{u}) :
    RELAT_1.dom (FINSEQ_2.constSeq i a) = FINSEQ_1.Seg i :=
  (FUNCOP_1.th13 (FINSEQ_1.Seg i) a).1

private theorem constSeq_isTupleOf_REAL {i r : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hr : XREAL_0.isReal r) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (FINSEQ_2.constSeq i r) := by
  refine ⟨⟨FINSEQ_2.constSeq_isFinSequence hi r, fun y hy => ?_⟩, FINSEQ_2.constSeq_len hi r⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FINSEQ_2.constSeq_isFinSequence hi r).1.2).mp hy
  rw [FINSEQ_2.th57 (constSeq_dom i r ▸ hx)]
  exact (XREAL_0.def1 _).mp hr

private theorem constSeq_isTupleOf_COMPLEX {i z : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hz : XCMPLX_0.isComplex z) :
    FINSEQ_2.isTupleOf i NUMBERS.COMPLEX (FINSEQ_2.constSeq i z) := by
  refine ⟨⟨FINSEQ_2.constSeq_isFinSequence hi z, fun y hy => ?_⟩, FINSEQ_2.constSeq_len hi z⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FINSEQ_2.constSeq_isFinSequence hi z).1.2).mp hy
  rw [FINSEQ_2.th57 (constSeq_dom i z ▸ hx)]
  exact hz

private theorem single_isFinSeqOf_REAL {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.singletonSeq r) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence r, fun y hy => ?_⟩
  rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence r)).mp rfl).2, TARSKI.def1] at hy
  exact hy ▸ (XREAL_0.def1 _).mp hr

private theorem single_isFinSeqOf_COMPLEX {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX (FINSEQ_1.singletonSeq z) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence z, fun y hy => ?_⟩
  rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence z)).mp rfl).2, TARSKI.def1] at hy
  exact hy ▸ hz

private theorem fadd_comm {F1 F2 : TarskiSet.{u}}
    (h1 : FUNCT_1.isFunction F1) (h2 : FUNCT_1.isFunction F2)
    (hc1 : VALUED_0.isComplexValued F1) (hc2 : VALUED_0.isComplexValued F2) :
    VALUED_1.fadd F1 F2 = VALUED_1.fadd F2 F1 := by
  have hdom : RELAT_1.dom (VALUED_1.fadd F1 F2) = RELAT_1.dom (VALUED_1.fadd F2 F1) := by
    rw [VALUED_1.def1_dom, VALUED_1.def1_dom]
    exact eq_of_mem fun x => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  rw [VALUED_1.def1_apply hc, VALUED_1.def1_apply (hdom ▸ hc)]
  exact XCMPLX_0.add_comm (apply_isComplex_of_complexValued h1 hc1) (apply_isComplex_of_complexValued h2 hc2)

private theorem fmul_comm {F1 F2 : TarskiSet.{u}}
    (h1 : FUNCT_1.isFunction F1) (h2 : FUNCT_1.isFunction F2)
    (hc1 : VALUED_0.isComplexValued F1) (hc2 : VALUED_0.isComplexValued F2) :
    VALUED_1.fmul F1 F2 = VALUED_1.fmul F2 F1 := by
  have hdom : RELAT_1.dom (VALUED_1.fmul F1 F2) = RELAT_1.dom (VALUED_1.fmul F2 F1) := by
    rw [VALUED_1.def4_dom, VALUED_1.def4_dom]
    exact eq_of_mem fun x => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  rw [VALUED_1.def4_apply hc, VALUED_1.def4_apply (hdom ▸ hc)]
  exact XCMPLX_0.mul_comm (apply_isComplex_of_complexValued h1 hc1) (apply_isComplex_of_complexValued h2 hc2)

/-! ## Basic Operations on REAL and Theorems 1–10 -/

/-- RVSUM_1:1 — 0 is_a_unity_wrt addreal. -/
theorem th1 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) BINOP_2.addreal NUMBERS.REAL := by
  rw [← BINOP_2.th2]
  exact BINOP_1.def8 BINOP_2.addreal_having_a_unity

/-- Redefinition RVSUM_1:def 1 — diffreal = addreal * (id REAL, compreal). -/
theorem diffreal_eq :
    (BINOP_2.diffreal : TarskiSet.{u}) =
      FINSEQOP.binComp BINOP_2.addreal (RELAT_1.id NUMBERS.REAL) BINOP_2.compreal := by
  have hL := BINOP_2.diffreal_isBinOp
  have hR := FINSEQOP.th80 REAL_nonempty BINOP_2.addreal_isBinOp id_isUnOp_REAL BINOP_2.compreal_isUnOp
  have hdom : RELAT_1.dom (BINOP_2.diffreal : TarskiSet.{u}) =
      RELAT_1.dom (FINSEQOP.binComp BINOP_2.addreal (RELAT_1.id NUMBERS.REAL) BINOP_2.compreal) := by
    rw [isFunctionOf_dom hL REAL_nonempty, isFunctionOf_dom hR REAL_nonempty]
  refine FUNCT_1.th2 hL.1.1 hR.1.1 hdom fun p hp => ?_
  rw [isFunctionOf_dom hL REAL_nonempty] at hp
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  have hra := (XREAL_0.def1 _).mpr ha
  have hrb := (XREAL_0.def1 _).mpr hb
  change BINOP_1.apply2 BINOP_2.diffreal a b =
    BINOP_1.apply2 (FINSEQOP.binComp BINOP_2.addreal (RELAT_1.id NUMBERS.REAL) BINOP_2.compreal) a b
  rw [BINOP_2.def10 hra hrb,
      (FINSEQOP.th82 REAL_nonempty BINOP_2.addreal_isBinOp BINOP_2.compreal_isUnOp ha hb).1,
      BINOP_2.def7 hrb, BINOP_2.def9 hra (XREAL_0.neg_isReal hrb)]
  rfl

/-- RVSUM_1:def 2 — The squaring unary operation sqrreal : REAL → REAL. -/
noncomputable def sqrreal : TarskiSet.{u} :=
  VALUED_1.mkFun NUMBERS.REAL (fun r => SQUARE_1.sq r)

theorem sqrreal_isUnOp : BINOP_1.isUnOp (sqrreal : TarskiSet.{u}) NUMBERS.REAL := by
  refine ⟨⟨VALUED_1.mkFun_isFunction _ _, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨a, b, rfl⟩ := (VALUED_1.mkFun_isFunction _ _).1 z hz
    have had : a ∈ RELAT_1.dom (sqrreal : TarskiSet.{u}) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    have ha : a ∈ NUMBERS.REAL := VALUED_1.mkFun_dom NUMBERS.REAL (fun r => SQUARE_1.sq r) ▸ had
    have hb : b = SQUARE_1.sq a := by
      have h1 : TARSKI.pair a (FUNCT_1.apply sqrreal a) ∈ sqrreal := (FUNCT_1.def2 (f := sqrreal) (x := a)).1 had
      have heq := (VALUED_1.mkFun_isFunction _ _).2 a b (FUNCT_1.apply sqrreal a) hz h1
      rw [heq]; exact VALUED_1.mkFun_apply ha
    rw [hb]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, SQUARE_1.sq a, ha,
      (XREAL_0.def1 _).mp (SQUARE_1.sq_isReal ((XREAL_0.def1 _).mpr ha)), rfl⟩
  · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => VALUED_1.mkFun_dom _ _, fun h => (REAL_nonempty h).elim⟩

theorem def2 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    FUNCT_1.apply sqrreal r = SQUARE_1.sq r :=
  VALUED_1.mkFun_apply ((XREAL_0.def1 _).mp hr)

theorem sqrreal_uniq {g : TarskiSet.{u}} (hg : BINOP_1.isUnOp g NUMBERS.REAL)
    (hspec : ∀ r, XREAL_0.isReal r → FUNCT_1.apply g r = SQUARE_1.sq r) :
    g = sqrreal := by
  have hd1 : RELAT_1.dom g = NUMBERS.REAL := isFunctionOf_dom hg REAL_nonempty
  have hd2 : RELAT_1.dom (sqrreal : TarskiSet.{u}) = NUMBERS.REAL := VALUED_1.mkFun_dom _ _
  refine FUNCT_1.th2 hg.1.1 sqrreal_isUnOp.1.1 (hd1.trans hd2.symm) fun r hr => ?_
  have hrR : XREAL_0.isReal r := (XREAL_0.def1 _).mpr (hd1 ▸ hr)
  rw [hspec r hrR, def2 hrR]

/-- RVSUM_1:2 — 1 is_a_unity_wrt multreal. -/
theorem th2 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) BINOP_2.multreal NUMBERS.REAL := by
  rw [← BINOP_2.th7]
  exact BINOP_1.def8 BINOP_2.multreal_having_a_unity

/-- RVSUM_1:3 (Th3) — multreal is_distributive_wrt addreal. -/
private theorem real_of_isElem {a : TarskiSet.{u}} (ha : SUBSET_1.isElement a NUMBERS.REAL) : XREAL_0.isReal a :=
  (XREAL_0.def1 _).mpr (SUBSET_1.isElement_mem (fun he => he ⟨∅, (XREAL_0.def1 _).mp zero_isReal⟩) ha)

theorem th3 : BINOP_1.is_distributive_wrt (BINOP_2.multreal : TarskiSet.{u}) BINOP_2.addreal NUMBERS.REAL := by
  refine ⟨fun a b c ha hb hc => ?_, fun a b c ha hb hc => ?_⟩
  · have hra := real_of_isElem ha; have hrb := real_of_isElem hb; have hrc := real_of_isElem hc
    rw [BINOP_2.def9 hrb hrc, BINOP_2.def11 hra (XREAL_0.add_isReal hrb hrc),
        BINOP_2.def11 hra hrb, BINOP_2.def11 hra hrc,
        BINOP_2.def9 (XREAL_0.mul_isReal hra hrb) (XREAL_0.mul_isReal hra hrc)]
    exact XCMPLX_1.th8 (XREAL_0.real_isComplex hra) (XREAL_0.real_isComplex hrb) (XREAL_0.real_isComplex hrc)
  · have hra := real_of_isElem ha; have hrb := real_of_isElem hb; have hrc := real_of_isElem hc
    rw [BINOP_2.def9 hra hrb, BINOP_2.def11 (XREAL_0.add_isReal hra hrb) hrc,
        BINOP_2.def11 hra hrc, BINOP_2.def11 hrb hrc,
        BINOP_2.def9 (XREAL_0.mul_isReal hra hrc) (XREAL_0.mul_isReal hrb hrc),
        XCMPLX_0.mul_comm (XREAL_0.real_isComplex (XREAL_0.add_isReal hra hrb)) (XREAL_0.real_isComplex hrc),
        XCMPLX_1.th8 (XREAL_0.real_isComplex hrc) (XREAL_0.real_isComplex hra) (XREAL_0.real_isComplex hrb),
        XCMPLX_0.mul_comm (XREAL_0.real_isComplex hrc) (XREAL_0.real_isComplex hra),
        XCMPLX_0.mul_comm (XREAL_0.real_isComplex hrc) (XREAL_0.real_isComplex hrb)]

/-- RVSUM_1:4 — sqrreal is_distributive_wrt multreal. -/
theorem th4 : BINOP_1.is_unOp_distributive_wrt (sqrreal : TarskiSet.{u}) BINOP_2.multreal NUMBERS.REAL :=
  fun a b ha hb => by
    have hra := real_of_isElem ha; have hrb := real_of_isElem hb
    rw [BINOP_2.def11 hra hrb, def2 (XREAL_0.mul_isReal hra hrb), def2 hra, def2 hrb,
        BINOP_2.def11 (SQUARE_1.sq_isReal hra) (SQUARE_1.sq_isReal hrb)]
    exact SQUARE_1.th9 (XREAL_0.real_isComplex hra) (XREAL_0.real_isComplex hrb)

/-- RVSUM_1:def 3 — Left scalar multiplication x multreal : REAL → REAL. -/
noncomputable def rmultreal (x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.appliedLeft BINOP_2.multreal x (RELAT_1.id NUMBERS.REAL)

theorem rmultreal_isUnOp {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    BINOP_1.isUnOp (rmultreal x) NUMBERS.REAL :=
  FUNCOP_1.appliedLeft_isFunctionOf REAL_nonempty BINOP_2.multreal_isBinOp id_isUnOp_REAL
    (SUBSET_1.isElement_of ((XREAL_0.def1 _).mp hx))

/-- RVSUM_1:5 — (r multreal).r1 = r * r1. -/
theorem th5 {r r1 : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr1 : XREAL_0.isReal r1) :
    FUNCT_1.apply (rmultreal r) r1 = r *ᶜ r1 := by
  have hrR : r ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp hr
  have hr1R : r1 ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp hr1
  rw [rmultreal,
      FUNCOP_1.th53 REAL_nonempty REAL_nonempty BINOP_2.multreal_isBinOp id_isUnOp_REAL
        (SUBSET_1.isElement_of hrR) hr1R,
      FUNCT_1.th18 hr1R, BINOP_2.def11 hr hr1]

/-- RVSUM_1:6 — r multreal is_distributive_wrt addreal. -/
theorem th6 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    BINOP_1.is_unOp_distributive_wrt (rmultreal r) BINOP_2.addreal NUMBERS.REAL :=
  fun a b ha hb => by
    have hra := real_of_isElem ha; have hrb := real_of_isElem hb
    rw [BINOP_2.def9 hra hrb, th5 hr (XREAL_0.add_isReal hra hrb), th5 hr hra, th5 hr hrb,
        BINOP_2.def9 (XREAL_0.mul_isReal hr hra) (XREAL_0.mul_isReal hr hrb)]
    exact XCMPLX_1.th8 (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hra) (XREAL_0.real_isComplex hrb)

/-- RVSUM_1:7 (Th7) — compreal is_an_inverseOp_wrt addreal. -/
private theorem addreal_unity_eq : SETWISEO.unity (BINOP_2.addreal : TarskiSet.{u}) NUMBERS.REAL = ∅ := by
  have h1 := (SETWISEO.th14 REAL_nonempty BINOP_2.addreal_isBinOp).mp BINOP_2.addreal_having_a_unity
  exact BINOP_1.th10 (SETWISEO.unity_isElement BINOP_2.addreal_having_a_unity)
    (SUBSET_1.isElement_of ((XREAL_0.def1 _).mp zero_isReal)) h1 th1

private theorem multreal_unity_eq : SETWISEO.unity (BINOP_2.multreal : TarskiSet.{u}) NUMBERS.REAL = FUNCT_3.one := by
  have h1 := (SETWISEO.th14 REAL_nonempty BINOP_2.multreal_isBinOp).mp BINOP_2.multreal_having_a_unity
  exact BINOP_1.th10 (SETWISEO.unity_isElement BINOP_2.multreal_having_a_unity)
    (SUBSET_1.isElement_of ((XREAL_0.def1 _).mp one_isReal)) h1 th2

private theorem addcomplex_unity_eq : SETWISEO.unity (BINOP_2.addcomplex : TarskiSet.{u}) NUMBERS.COMPLEX = ∅ := by
  have h1 := (SETWISEO.th14 COMPLEX_nonempty BINOP_2.addcomplex_isBinOp).mp BINOP_2.addcomplex_having_a_unity
  have h0 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) BINOP_2.addcomplex NUMBERS.COMPLEX := by
    rw [← BINOP_2.th1]; exact BINOP_1.def8 BINOP_2.addcomplex_having_a_unity
  exact BINOP_1.th10 (SETWISEO.unity_isElement BINOP_2.addcomplex_having_a_unity)
    (SUBSET_1.isElement_of zero_isComplex) h1 h0

private theorem multcomplex_unity_eq : SETWISEO.unity (BINOP_2.multcomplex : TarskiSet.{u}) NUMBERS.COMPLEX = FUNCT_3.one := by
  have h1 := (SETWISEO.th14 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp).mp BINOP_2.multcomplex_having_a_unity
  have h0 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) BINOP_2.multcomplex NUMBERS.COMPLEX := by
    rw [← BINOP_2.th6]; exact BINOP_1.def8 BINOP_2.multcomplex_having_a_unity
  exact BINOP_1.th10 (SETWISEO.unity_isElement BINOP_2.multcomplex_having_a_unity)
    (SUBSET_1.isElement_of one_isComplex) h1 h0

theorem th7 : FINSEQOP.isInverseOpWrt NUMBERS.REAL (BINOP_2.compreal : TarskiSet.{u}) BINOP_2.addreal := by
  intro a ha
  have hra := (XREAL_0.def1 _).mpr ha
  refine ⟨?_, ?_⟩
  · rw [BINOP_2.def7 hra, BINOP_2.def9 hra (XREAL_0.neg_isReal hra), addreal_unity_eq]
    exact XCMPLX_0.def6 (XREAL_0.real_isComplex hra)
  · rw [BINOP_2.def7 hra, BINOP_2.def9 (XREAL_0.neg_isReal hra) hra, addreal_unity_eq,
        XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.neg_isReal hra)) (XREAL_0.real_isComplex hra)]
    exact XCMPLX_0.def6 (XREAL_0.real_isComplex hra)

/-- RVSUM_1:8 (Th8) — addreal is having_an_inverseOp. -/
theorem th8 : FINSEQOP.isHavingAnInverseOp NUMBERS.REAL (BINOP_2.addreal : TarskiSet.{u}) :=
  ⟨BINOP_2.compreal, BINOP_2.compreal_isUnOp, th7⟩

/-- RVSUM_1:9 (Th9) — the_inverseOp_wrt addreal = compreal. -/
theorem th9 : FINSEQOP.theInverseOpWrt NUMBERS.REAL (BINOP_2.addreal : TarskiSet.{u}) = BINOP_2.compreal :=
  ((FINSEQOP.def3 REAL_nonempty BINOP_2.addreal_isBinOp BINOP_2.addreal_having_a_unity
    BINOP_2.addreal_isAssociative th8 BINOP_2.compreal_isUnOp).mpr th7).symm

/-- RVSUM_1:10 — compreal is_distributive_wrt addreal. -/
theorem th10 : BINOP_1.is_unOp_distributive_wrt (BINOP_2.compreal : TarskiSet.{u}) BINOP_2.addreal NUMBERS.REAL := by
  rw [← th9]
  exact FINSEQOP.th63 REAL_nonempty BINOP_2.addreal_isBinOp BINOP_2.addreal_having_a_unity
    BINOP_2.addreal_isAssociative BINOP_2.addreal_isCommutative th8

/-! ## Addition of Real Finite Sequences: Redefinitions & Theorems 11–17 -/

theorem fadd_eq_funcop {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1) (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fadd F1 F2 = FUNCOP_1.applied BINOP_2.addreal F1 F2 := by
  have hsub : ZFMISC_1.product (RELAT_1.rng F1) (RELAT_1.rng F2) ⊆ RELAT_1.dom BINOP_2.addreal := by
    rw [isFunctionOf_dom BINOP_2.addreal_isBinOp REAL_nonempty]
    exact ZFMISC_1.th96 h1.2 h2.2
  have hdom : RELAT_1.dom (VALUED_1.fadd F1 F2) = RELAT_1.dom (FUNCOP_1.applied BINOP_2.addreal F1 F2) := by
    rw [VALUED_1.def1_dom, FUNCOP_1.th69 BINOP_2.addreal_isBinOp.1.1 h1.1.1 h2.1.1 hsub]
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction F1 F2)
    (FUNCOP_1.applied_isFunction BINOP_2.addreal_isBinOp.1.1 h1.1.1 h2.1.1) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (FUNCOP_1.applied BINOP_2.addreal F1 F2) := hdom ▸ hc
  have ⟨h1c, h2c⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom F1 F2 ▸ hc)
  rw [VALUED_1.def1_apply hc, FUNCOP_1.th22 BINOP_2.addreal_isBinOp.1.1 h1.1.1 h2.1.1 hc',
      BINOP_2.def9 ((XREAL_0.def1 _).mpr (h1.2 _ (FUNCT_1.th3 h1.1.1.2 h1c)))
                   ((XREAL_0.def1 _).mpr (h2.2 _ (FUNCT_1.th3 h2.1.1.2 h2c)))]

theorem fadd_isFinSeqOf_REAL {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1) (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fadd F1 F2) :=
  ⟨VALUED_1.fadd_isFinSequence h1.1 h2.1, VALUED_1.fadd_isRealValued h1.1.1 h1.2 h2.1.1 h2.2⟩

theorem fadd_isTupleOf_REAL {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (VALUED_1.fadd R1 R2) := by
  have hfs := fadd_isFinSeqOf_REAL h1.1 h2.1
  refine ⟨hfs, len_eq_of_dom_seg hfs.1 hi ?_⟩
  rw [VALUED_1.def1_dom, tuple_dom h1, tuple_dom h2]
  exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- RVSUM_1:11 — (R1 + R2).s = R1.s + R2.s. -/
theorem th11 {i R1 R2 s : TarskiSet.{u}}
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    FUNCT_1.apply (VALUED_1.fadd R1 R2) s = FUNCT_1.apply R1 s +ᶜ FUNCT_1.apply R2 s := by
  have hd1 := tuple_dom h1; have hd2 := tuple_dom h2
  have hd : RELAT_1.dom (VALUED_1.fadd R1 R2) = FINSEQ_1.Seg i := by
    rw [VALUED_1.def1_dom, hd1, hd2]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  by_cases hs : s ∈ FINSEQ_1.Seg i
  · exact VALUED_1.def1_apply (hd.symm ▸ hs)
  · rw [FUNCT_1.def2.2 (hd.symm ▸ hs),
        FUNCT_1.def2.2 (hd1.symm ▸ hs),
        FUNCT_1.def2.2 (hd2.symm ▸ hs),
        add_zero_c zero_isComplex]

/-- RVSUM_1:12 — <*>REAL + F = <*>REAL. -/
theorem th12 (F : TarskiSet.{u}) :
    VALUED_1.fadd (∅ : TarskiSet.{u}) F = ∅ := by
  refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  obtain ⟨a, b, rfl⟩ := (VALUED_1.fadd_isFunction (∅ : TarskiSet.{u}) F).1 z hz
  have ha : a ∈ RELAT_1.dom (VALUED_1.fadd (∅ : TarskiSet.{u}) F) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  rw [VALUED_1.def1_dom, RELAT_1.th38.1] at ha
  exact ((XBOOLE_0.empty_iff _).mp ((XBOOLE_0.def4 _ _ _).mp ha).1).elim

/-- RVSUM_1:13 — <*r1*> + <*r2*> = <*r1 + r2*>. -/
theorem th13 (r1 r2 : TarskiSet.{u}) :
    VALUED_1.fadd (FINSEQ_1.singletonSeq r1) (FINSEQ_1.singletonSeq r2) =
      FINSEQ_1.singletonSeq (r1 +ᶜ r2) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd (FINSEQ_1.singletonSeq r1) (FINSEQ_1.singletonSeq r2)) =
      RELAT_1.dom (FINSEQ_1.singletonSeq (r1 +ᶜ r2)) := by
    rw [VALUED_1.def1_dom, singleton_dom, singleton_dom, singleton_dom]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (FINSEQ_1.singletonSeq_isFinSequence _).1 hdom fun c hc => ?_
  have hc1 : c = FUNCT_3.one := (mem_seg_one_iff c).mp (singleton_dom _ ▸ (hdom ▸ hc))
  subst hc1
  rw [VALUED_1.def1_apply hc, singleton_apply_one, singleton_apply_one, singleton_apply_one]

/-- RVSUM_1:14 — (i |-> r1) + (i |-> r2) = i |-> (r1 + r2). -/
theorem th14 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (r1 r2 : TarskiSet.{u}) :
    VALUED_1.fadd (FINSEQ_2.constSeq i r1) (FINSEQ_2.constSeq i r2) =
      FINSEQ_2.constSeq i (r1 +ᶜ r2) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd (FINSEQ_2.constSeq i r1) (FINSEQ_2.constSeq i r2)) =
      RELAT_1.dom (FINSEQ_2.constSeq i (r1 +ᶜ r2)) := by
    rw [VALUED_1.def1_dom, constSeq_dom, constSeq_dom, constSeq_dom]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := constSeq_dom i _ ▸ (hdom ▸ hc)
  rw [VALUED_1.def1_apply hc, FINSEQ_2.th57 hcs, FINSEQ_2.th57 hcs, FINSEQ_2.th57 hcs]

/-- RVSUM_1:15 — F1 + (F2 + F3) = (F1 + F2) + F3. -/
theorem th15 {F1 F2 F3 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2)
    (h3 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F3) :
    VALUED_1.fadd F1 (VALUED_1.fadd F2 F3) = VALUED_1.fadd (VALUED_1.fadd F1 F2) F3 :=
  (RFUNCT_1.th8 h1.1.1 h2.1.1 h3.1.1 (isFinSeqOf_REAL_isComplexValued h1)
    (isFinSeqOf_REAL_isComplexValued h2) (isFinSeqOf_REAL_isComplexValued h3)).symm

/-- RVSUM_1:16 — R + (i |-> 0) = R. -/
theorem th16 {i R : TarskiSet.{u}} (_hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.fadd R (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) = R := by
  have hdom : RELAT_1.dom (VALUED_1.fadd R (FINSEQ_2.constSeq i (∅ : TarskiSet.{u}))) = RELAT_1.dom R := by
    rw [VALUED_1.def1_dom, tuple_dom hR, constSeq_dom]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) hR.1.1.1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := tuple_dom hR ▸ (hdom ▸ hc)
  rw [VALUED_1.def1_apply hc, FINSEQ_2.th57 hcs,
      add_zero_c (apply_isComplex_of_complexValued hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1))]

/-- RVSUM_1:17 — (-F).s = -(F.s). -/
theorem th17 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) (s : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.fneg F) s = -ᶜ (FUNCT_1.apply F s) :=
  (VALUED_1.th8 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).2 s

/-! ## Negation of Real Finite Sequences: Redefinitions & Theorems 18–26 -/

theorem fneg_eq_comp {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.fneg F = RELAT_1.comp F BINOP_2.compreal := by
  have hdom : RELAT_1.dom (VALUED_1.fneg F) = RELAT_1.dom (RELAT_1.comp F BINOP_2.compreal) := by
    have hdC : RELAT_1.dom (BINOP_2.compreal : TarskiSet.{u}) = NUMBERS.REAL :=
      isFunctionOf_dom BINOP_2.compreal_isUnOp REAL_nonempty
    rw [(VALUED_1.th8 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1,
        RELAT_1.th27 (hdC.symm ▸ hF.2)]
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction F)
    (FUNCT_1.comp_isFunction hF.1.1 BINOP_2.compreal_isUnOp.1.1) hdom fun c hc => ?_
  have hcF : c ∈ RELAT_1.dom F := (VALUED_1.th8 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1 ▸ hc
  rw [(VALUED_1.th8 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).2 c,
      FUNCT_1.th13 hF.1.1.2 BINOP_2.compreal_isUnOp.1.1.2 hcF,
      BINOP_2.def7 ((XREAL_0.def1 _).mpr (hF.2 _ (FUNCT_1.th3 hF.1.1.2 hcF)))]

theorem fneg_isFinSeqOf_REAL {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fneg F) :=
  ⟨VALUED_1.fneg_isFinSequence hF.1, VALUED_1.fneg_isRealValued hF.1.1 hF.2⟩

theorem fneg_isTupleOf_REAL {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (VALUED_1.fneg R) := by
  have hfs := fneg_isFinSeqOf_REAL hR.1
  refine ⟨hfs, len_eq_of_dom_seg hfs.1 hi ?_⟩
  rw [(VALUED_1.th8 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).1, tuple_dom hR]

/-- RVSUM_1:18 — (-F).s = -(F.s). -/
theorem th18 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) (s : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.fneg F) s = -ᶜ (FUNCT_1.apply F s) :=
  th17 hF s

/-- RVSUM_1:19 — -(<*>REAL) = <*>REAL. -/
theorem th19 : VALUED_1.fneg (∅ : TarskiSet.{u}) = ∅ := by
  refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  obtain ⟨a, b, rfl⟩ := (VALUED_1.fneg_isFunction (∅ : TarskiSet.{u})).1 z hz
  have ha : a ∈ RELAT_1.dom (VALUED_1.fneg (∅ : TarskiSet.{u})) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  rw [VALUED_1.fneg, VALUED_1.def5_dom, RELAT_1.th38.1] at ha
  exact ((XBOOLE_0.empty_iff _).mp ha).elim

/-- RVSUM_1:20 — -<*r*> = <*-r*>. -/
theorem th20 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    VALUED_1.fneg (FINSEQ_1.singletonSeq r) = FINSEQ_1.singletonSeq (-ᶜ r) := by
  have hfs := single_isFinSeqOf_REAL hr
  have hdom : RELAT_1.dom (VALUED_1.fneg (FINSEQ_1.singletonSeq r)) =
      RELAT_1.dom (FINSEQ_1.singletonSeq (-ᶜ r)) := by
    rw [(VALUED_1.th8 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).1, singleton_dom, singleton_dom]
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) (FINSEQ_1.singletonSeq_isFinSequence _).1 hdom fun c hc => ?_
  have hc1 : c = FUNCT_3.one := (mem_seg_one_iff c).mp (singleton_dom _ ▸ (hdom ▸ hc))
  subst hc1
  rw [(VALUED_1.th8 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).2 FUNCT_3.one,
      singleton_apply_one, singleton_apply_one]

/-- RVSUM_1:21 (Th21) — -(i |-> r) = i |-> (-r). -/
theorem th21 {i r : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hr : XREAL_0.isReal r) :
    VALUED_1.fneg (FINSEQ_2.constSeq i r) = FINSEQ_2.constSeq i (-ᶜ r) := by
  have hfs := (constSeq_isTupleOf_REAL hi hr).1
  have hdom : RELAT_1.dom (VALUED_1.fneg (FINSEQ_2.constSeq i r)) =
      RELAT_1.dom (FINSEQ_2.constSeq i (-ᶜ r)) := by
    rw [(VALUED_1.th8 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).1, constSeq_dom, constSeq_dom]
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := constSeq_dom i _ ▸ (hdom ▸ hc)
  rw [(VALUED_1.th8 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).2 c,
      FINSEQ_2.th57 hcs, FINSEQ_2.th57 hcs]

/-- RVSUM_1:22 — R + (-R) = i |-> 0. -/
theorem th22 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.fadd R (VALUED_1.fneg R) = FINSEQ_2.constSeq i (∅ : TarskiSet.{u}) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd R (VALUED_1.fneg R)) =
      RELAT_1.dom (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) := by
    rw [VALUED_1.def1_dom, (VALUED_1.th8 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).1,
        tuple_dom hR, constSeq_dom]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := constSeq_dom i _ ▸ (hdom ▸ hc)
  rw [VALUED_1.def1_apply hc, (VALUED_1.th8 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).2 c,
      FINSEQ_2.th57 hcs,
      XCMPLX_0.def6 (apply_isComplex_of_complexValued hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1))]

/-- RVSUM_1:23 — R1 + R2 = i |-> 0 → R1 = -R2. -/
theorem th23 {i R1 R2 : TarskiSet.{u}} (_hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2)
    (h : VALUED_1.fadd R1 R2 = FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) :
    R1 = VALUED_1.fneg R2 := by
  have hdom : RELAT_1.dom R1 = RELAT_1.dom (VALUED_1.fneg R2) := by
    rw [tuple_dom h1, (VALUED_1.th8 h2.1.1.1 (isFinSeqOf_REAL_isComplexValued h2.1)).1, tuple_dom h2]
  refine FUNCT_1.th2 h1.1.1.1 (VALUED_1.fneg_isFunction R2) hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := tuple_dom h1 ▸ hc
  have heq : FUNCT_1.apply (VALUED_1.fadd R1 R2) c = ∅ := by
    rw [h, FINSEQ_2.th57 hcs]
  rw [th11 h1 h2] at heq
  rw [(VALUED_1.th8 h2.1.1.1 (isFinSeqOf_REAL_isComplexValued h2.1)).2 c]
  have c1 := apply_isComplex_of_complexValued h1.1.1.1 (isFinSeqOf_REAL_isComplexValued h1.1) (s := c)
  have c2 := apply_isComplex_of_complexValued h2.1.1.1 (isFinSeqOf_REAL_isComplexValued h2.1) (s := c)
  exact XCMPLX_0.neg_uniq c2 c1 (by rwa [XCMPLX_0.add_comm c2 c1])

/-- RVSUM_1:24 — -R1 = -R2 → R1 = R2 (for complex-valued functions). -/
theorem th24 {R1 R2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction R1) (hf2 : FUNCT_1.isFunction R2)
    (hc1 : VALUED_0.isComplexValued R1) (hc2 : VALUED_0.isComplexValued R2)
    (h : VALUED_1.fneg R1 = VALUED_1.fneg R2) : R1 = R2 := by
  have h1 := congrArg VALUED_1.fneg h
  have hinv : ∀ f, FUNCT_1.isFunction f → VALUED_0.isComplexValued f →
      VALUED_1.fneg (VALUED_1.fneg f) = f := fun f hf hc => by
    have hd : RELAT_1.dom (VALUED_1.fneg (VALUED_1.fneg f)) = RELAT_1.dom f := by
      rw [(VALUED_1.th8 (VALUED_1.fneg_isFunction f) (VALUED_1.fneg_isComplexValued hf hc)).1,
          (VALUED_1.th8 hf hc).1]
    refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) hf hd fun c _ => ?_
    rw [(VALUED_1.th8 (VALUED_1.fneg_isFunction f) (VALUED_1.fneg_isComplexValued hf hc)).2 c,
        (VALUED_1.th8 hf hc).2 c,
        XCMPLX_0.neg_involutive (apply_isComplex_of_complexValued hf hc)]
  rw [hinv R1 hf1 hc1, hinv R2 hf2 hc2] at h1
  exact h1

/-- RVSUM_1:25 — R1 + R = R2 + R → R1 = R2. -/
theorem th25 {i R1 R2 R : TarskiSet.{u}}
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R)
    (h : VALUED_1.fadd R1 R = VALUED_1.fadd R2 R) : R1 = R2 := by
  have hdom : RELAT_1.dom R1 = RELAT_1.dom R2 := by rw [tuple_dom h1, tuple_dom h2]
  refine FUNCT_1.th2 h1.1.1.1 h2.1.1.1 hdom fun c _ => ?_
  have heq : FUNCT_1.apply (VALUED_1.fadd R1 R) c = FUNCT_1.apply (VALUED_1.fadd R2 R) c :=
    congrArg (fun f => FUNCT_1.apply f c) h
  rw [th11 h1 hR, th11 h2 hR] at heq
  exact XCMPLX_1.th2
    (apply_isComplex_of_complexValued h1.1.1.1 (isFinSeqOf_REAL_isComplexValued h1.1))
    (apply_isComplex_of_complexValued h2.1.1.1 (isFinSeqOf_REAL_isComplexValued h2.1))
    (apply_isComplex_of_complexValued hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)) heq

/-- RVSUM_1:26 (Th26) — -(F1 + F2) = (-F1) + (-F2). -/
theorem th26 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fneg (VALUED_1.fadd F1 F2) = VALUED_1.fadd (VALUED_1.fneg F1) (VALUED_1.fneg F2) :=
  RFUNCT_1.th16 h1.1.1 h2.1.1 (isFinSeqOf_REAL_isComplexValued h1) (isFinSeqOf_REAL_isComplexValued h2) neg_one_isComplex

/-! ## Subtraction of Real Finite Sequences: Redefinitions & Theorems 27–43 -/

theorem fsub_eq_funcop {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1) (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fsub F1 F2 = FUNCOP_1.applied BINOP_2.diffreal F1 F2 := by
  have hsub : ZFMISC_1.product (RELAT_1.rng F1) (RELAT_1.rng F2) ⊆ RELAT_1.dom BINOP_2.diffreal := by
    rw [isFunctionOf_dom BINOP_2.diffreal_isBinOp REAL_nonempty]
    exact ZFMISC_1.th96 h1.2 h2.2
  have hdom : RELAT_1.dom (VALUED_1.fsub F1 F2) = RELAT_1.dom (FUNCOP_1.applied BINOP_2.diffreal F1 F2) := by
    rw [VALUED_1.th12, FUNCOP_1.th69 BINOP_2.diffreal_isBinOp.1.1 h1.1.1 h2.1.1 hsub]
  refine FUNCT_1.th2 (VALUED_1.fsub_isFunction F1 F2)
    (FUNCOP_1.applied_isFunction BINOP_2.diffreal_isBinOp.1.1 h1.1.1 h2.1.1) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (FUNCOP_1.applied BINOP_2.diffreal F1 F2) := hdom ▸ hc
  have ⟨h1c, h2c⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 F1 F2 ▸ hc)
  rw [VALUED_1.th13 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2) hc,
      FUNCOP_1.th22 BINOP_2.diffreal_isBinOp.1.1 h1.1.1 h2.1.1 hc',
      BINOP_2.def10 ((XREAL_0.def1 _).mpr (h1.2 _ (FUNCT_1.th3 h1.1.1.2 h1c)))
                    ((XREAL_0.def1 _).mpr (h2.2 _ (FUNCT_1.th3 h2.1.1.2 h2c)))]

theorem fsub_isFinSeqOf_REAL {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1) (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fsub F1 F2) :=
  fadd_isFinSeqOf_REAL h1 (fneg_isFinSeqOf_REAL h2)

theorem fsub_isTupleOf_REAL {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (VALUED_1.fsub R1 R2) :=
  fadd_isTupleOf_REAL hi h1 (fneg_isTupleOf_REAL hi h2)

/-- RVSUM_1:27 — (R1 - R2).s = R1.s - R2.s. -/
theorem th27 {i R1 R2 s : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    FUNCT_1.apply (VALUED_1.fsub R1 R2) s = FUNCT_1.apply R1 s -ᶜ FUNCT_1.apply R2 s := by
  rw [VALUED_1.fsub, th11 h1 (fneg_isTupleOf_REAL hi h2), th17 h2.1 s]; rfl

/-- RVSUM_1:28 — <*>REAL - F = <*>REAL ∧ F - <*>REAL = <*>REAL. -/
theorem th28 (F : TarskiSet.{u}) :
    VALUED_1.fsub (∅ : TarskiSet.{u}) F = ∅ ∧ VALUED_1.fsub F (∅ : TarskiSet.{u}) = ∅ := by
  refine ⟨th12 _, ?_⟩
  refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  obtain ⟨a, b, rfl⟩ := (VALUED_1.fsub_isFunction F (∅ : TarskiSet.{u})).1 z hz
  have ha : a ∈ RELAT_1.dom (VALUED_1.fsub F (∅ : TarskiSet.{u})) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  rw [VALUED_1.th12, RELAT_1.th38.1] at ha
  exact ((XBOOLE_0.empty_iff _).mp ((XBOOLE_0.def4 _ _ _).mp ha).2).elim

/-- RVSUM_1:29 — <*r1*> - <*r2*> = <*r1 - r2*>. -/
theorem th29 {r1 r2 : TarskiSet.{u}} (hr2 : XREAL_0.isReal r2) :
    VALUED_1.fsub (FINSEQ_1.singletonSeq r1) (FINSEQ_1.singletonSeq r2) =
      FINSEQ_1.singletonSeq (r1 -ᶜ r2) := by
  rw [VALUED_1.fsub, th20 hr2, th13]; rfl

/-- RVSUM_1:30 — (i |-> r1) - (i |-> r2) = i |-> (r1 - r2). -/
theorem th30 {i r2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (r1 : TarskiSet.{u}) (hr2 : XREAL_0.isReal r2) :
    VALUED_1.fsub (FINSEQ_2.constSeq i r1) (FINSEQ_2.constSeq i r2) =
      FINSEQ_2.constSeq i (r1 -ᶜ r2) := by
  rw [VALUED_1.fsub, th21 hi hr2, th14 hi]; rfl

/-- RVSUM_1:31 — F1 - F2 = F1 + (-F2). -/
theorem th31 (F1 F2 : TarskiSet.{u}) :
    VALUED_1.fsub F1 F2 = VALUED_1.fadd F1 (VALUED_1.fneg F2) := rfl

/-- RVSUM_1:32 — R - (i |-> 0) = R. -/
theorem th32 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.fsub R (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) = R := by
  rw [VALUED_1.fsub, th21 hi zero_isReal, neg_zero_c, th16 hi hR]

/-- RVSUM_1:33 — (i |-> 0) - R = -R. -/
theorem th33 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.fsub (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) R = VALUED_1.fneg R := by
  have hneg := fneg_isTupleOf_REAL hi hR
  have hdom : RELAT_1.dom (VALUED_1.fsub (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) R) =
      RELAT_1.dom (VALUED_1.fneg R) := by
    rw [VALUED_1.th12, constSeq_dom, tuple_dom hR, tuple_dom hneg]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fsub_isFunction _ _) (VALUED_1.fneg_isFunction R) hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := tuple_dom hneg ▸ (hdom ▸ hc)
  rw [VALUED_1.th13 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1) hc,
      FINSEQ_2.th57 hcs, th17 hR.1 c, XCMPLX_0.def8,
      zero_add_c (XCMPLX_0.neg_isComplex (apply_isComplex_of_complexValued hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)))]

/-- RVSUM_1:34 — F1 - (-F2) = F1 + F2. -/
theorem th34 {F1 F2 : TarskiSet.{u}} (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fsub F1 (VALUED_1.fneg F2) = VALUED_1.fadd F1 F2 := by
  have hinv : VALUED_1.fneg (VALUED_1.fneg F2) = F2 := by
    have hd : RELAT_1.dom (VALUED_1.fneg (VALUED_1.fneg F2)) = RELAT_1.dom F2 := by
      rw [(VALUED_1.th8 (VALUED_1.fneg_isFunction F2) (VALUED_1.fneg_isComplexValued h2.1.1 (isFinSeqOf_REAL_isComplexValued h2))).1,
          (VALUED_1.th8 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2)).1]
    refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) h2.1.1 hd fun c _ => ?_
    rw [(VALUED_1.th8 (VALUED_1.fneg_isFunction F2) (VALUED_1.fneg_isComplexValued h2.1.1 (isFinSeqOf_REAL_isComplexValued h2))).2 c,
        (VALUED_1.th8 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2)).2 c,
        XCMPLX_0.neg_involutive (apply_isComplex_of_complexValued h2.1.1 (isFinSeqOf_REAL_isComplexValued h2))]
  rw [VALUED_1.fsub, hinv]

/-- RVSUM_1:35 — -(F1 - F2) = F2 - F1. -/
theorem th35 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fneg (VALUED_1.fsub F1 F2) = VALUED_1.fsub F2 F1 :=
  (RFUNCT_1.th19 h2.1.1 h1.1.1 (isFinSeqOf_REAL_isComplexValued h2) (isFinSeqOf_REAL_isComplexValued h1)).symm

/-- RVSUM_1:36 — -(F1 - F2) = (-F1) + F2. -/
theorem th36 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fneg (VALUED_1.fsub F1 F2) = VALUED_1.fadd (VALUED_1.fneg F1) F2 := by
  rw [th35 h1 h2, VALUED_1.fsub]
  exact fadd_comm h2.1.1 (VALUED_1.fneg_isFunction F1)
    (isFinSeqOf_REAL_isComplexValued h2)
    (VALUED_1.fneg_isComplexValued h1.1.1 (isFinSeqOf_REAL_isComplexValued h1))

/-- RVSUM_1:37 — R - R = i |-> 0. -/
theorem th37 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.fsub R R = FINSEQ_2.constSeq i (∅ : TarskiSet.{u}) :=
  th22 hi hR

/-- RVSUM_1:38 — R1 - R2 = i |-> 0 → R1 = R2. -/
theorem th38 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2)
    (h : VALUED_1.fsub R1 R2 = FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) : R1 = R2 := by
  have hneg := th23 hi h1 (fneg_isTupleOf_REAL hi h2) h
  have hinv : VALUED_1.fneg (VALUED_1.fneg R2) = R2 := by
    have h2' := h2.1
    have hd : RELAT_1.dom (VALUED_1.fneg (VALUED_1.fneg R2)) = RELAT_1.dom R2 := by
      rw [(VALUED_1.th8 (VALUED_1.fneg_isFunction R2) (VALUED_1.fneg_isComplexValued h2'.1.1 (isFinSeqOf_REAL_isComplexValued h2'))).1,
          (VALUED_1.th8 h2'.1.1 (isFinSeqOf_REAL_isComplexValued h2')).1]
    refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) h2'.1.1 hd fun c _ => ?_
    rw [(VALUED_1.th8 (VALUED_1.fneg_isFunction R2) (VALUED_1.fneg_isComplexValued h2'.1.1 (isFinSeqOf_REAL_isComplexValued h2'))).2 c,
        (VALUED_1.th8 h2'.1.1 (isFinSeqOf_REAL_isComplexValued h2')).2 c,
        XCMPLX_0.neg_involutive (apply_isComplex_of_complexValued h2'.1.1 (isFinSeqOf_REAL_isComplexValued h2'))]
  rw [hinv] at hneg; exact hneg

/-- RVSUM_1:39 — (F1 - F2) - F3 = F1 - (F2 + F3). -/
theorem th39 {F1 F2 F3 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2)
    (h3 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F3) :
    VALUED_1.fsub (VALUED_1.fsub F1 F2) F3 = VALUED_1.fsub F1 (VALUED_1.fadd F2 F3) :=
  (RFUNCT_1.th20 h1.1.1 h2.1.1 h3.1.1 (isFinSeqOf_REAL_isComplexValued h1)
    (isFinSeqOf_REAL_isComplexValued h2) (isFinSeqOf_REAL_isComplexValued h3)).symm

/-- RVSUM_1:40 — F1 + (F2 - F3) = (F1 + F2) - F3. -/
theorem th40 {F1 F2 F3 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2)
    (h3 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F3) :
    VALUED_1.fadd F1 (VALUED_1.fsub F2 F3) = VALUED_1.fsub (VALUED_1.fadd F1 F2) F3 :=
  RFUNCT_1.th23 h1.1.1 h2.1.1 h3.1.1 (isFinSeqOf_REAL_isComplexValued h1)
    (isFinSeqOf_REAL_isComplexValued h2) (isFinSeqOf_REAL_isComplexValued h3)

/-- RVSUM_1:41 — F1 - (F2 - F3) = (F1 - F2) + F3. -/
theorem th41 {F1 F2 F3 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2)
    (h3 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F3) :
    VALUED_1.fsub F1 (VALUED_1.fsub F2 F3) = VALUED_1.fadd (VALUED_1.fsub F1 F2) F3 :=
  RFUNCT_1.th22 h1.1.1 h2.1.1 h3.1.1 (isFinSeqOf_REAL_isComplexValued h1)
    (isFinSeqOf_REAL_isComplexValued h2) (isFinSeqOf_REAL_isComplexValued h3)

/-- RVSUM_1:42 — R1 = (R1 + R) - R. -/
theorem th42 {i R1 R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    R1 = VALUED_1.fsub (VALUED_1.fadd R1 R) R := by
  rw [← th40 h1.1 hR.1 hR.1, th37 hi hR, th16 hi h1]

/-- RVSUM_1:43 — R1 = (R1 - R) + R. -/
theorem th43 {i R1 R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    R1 = VALUED_1.fadd (VALUED_1.fsub R1 R) R := by
  rw [← th41 h1.1 hR.1 hR.1, th37 hi hR, th32 hi h1]

/-! ## Scalar Multiplication of Real Finite Sequences: Redefinitions & Theorems 44–54 -/

/-- RVSUM_1:44 — (r * F).s = r * (F.s). -/
theorem th44 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (F s : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.smul r F) s = r *ᶜ FUNCT_1.apply F s :=
  VALUED_1.th6 (XREAL_0.real_isComplex hr) s

theorem smul_eq_comp {r F : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.smul r F = RELAT_1.comp F (rmultreal r) := by
  have hrm := rmultreal_isUnOp hr
  have hdom : RELAT_1.dom (VALUED_1.smul r F) = RELAT_1.dom (RELAT_1.comp F (rmultreal r)) := by
    have hdR : RELAT_1.dom (rmultreal r) = NUMBERS.REAL := isFunctionOf_dom hrm REAL_nonempty
    rw [VALUED_1.def5_dom, RELAT_1.th27 (hdR.symm ▸ hF.2)]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction r F)
    (FUNCT_1.comp_isFunction hF.1.1 hrm.1.1) hdom fun c hc => ?_
  have hcF : c ∈ RELAT_1.dom F := VALUED_1.def5_dom r F ▸ hc
  rw [VALUED_1.def5_apply hc, FUNCT_1.th13 hF.1.1.2 hrm.1.1.2 hcF,
      th5 hr ((XREAL_0.def1 _).mpr (hF.2 _ (FUNCT_1.th3 hF.1.1.2 hcF)))]

theorem smul_isFinSeqOf_REAL {r F : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.smul r F) :=
  ⟨VALUED_1.smul_isFinSequence hF.1, VALUED_1.smul_isRealValued hr hF.1.1 hF.2⟩

theorem smul_isTupleOf_REAL {i r R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hr : XREAL_0.isReal r) (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (VALUED_1.smul r R) := by
  have hfs := smul_isFinSeqOf_REAL hr hR.1
  refine ⟨hfs, len_eq_of_dom_seg hfs.1 hi ?_⟩
  rw [VALUED_1.def5_dom, tuple_dom hR]

/-- RVSUM_1:45 — (r * F).s = r * (F.s). -/
theorem th45 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (F s : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.smul r F) s = r *ᶜ FUNCT_1.apply F s :=
  th44 hr F s

/-- RVSUM_1:46 — r * (<*>REAL) = <*>REAL. -/
theorem th46 (r : TarskiSet.{u}) :
    VALUED_1.smul r (∅ : TarskiSet.{u}) = ∅ := by
  refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  obtain ⟨a, b, rfl⟩ := (VALUED_1.smul_isFunction r (∅ : TarskiSet.{u})).1 z hz
  have ha : a ∈ RELAT_1.dom (VALUED_1.smul r (∅ : TarskiSet.{u})) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  rw [VALUED_1.def5_dom, RELAT_1.th38.1] at ha
  exact ((XBOOLE_0.empty_iff _).mp ha).elim

/-- RVSUM_1:47 — r * <*r1*> = <*r * r1*>. -/
theorem th47 (r r1 : TarskiSet.{u}) :
    VALUED_1.smul r (FINSEQ_1.singletonSeq r1) = FINSEQ_1.singletonSeq (r *ᶜ r1) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r (FINSEQ_1.singletonSeq r1)) =
      RELAT_1.dom (FINSEQ_1.singletonSeq (r *ᶜ r1)) := by
    rw [VALUED_1.def5_dom, singleton_dom, singleton_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (FINSEQ_1.singletonSeq_isFinSequence _).1 hdom fun c hc => ?_
  have hc1 : c = FUNCT_3.one := (mem_seg_one_iff c).mp (singleton_dom _ ▸ (hdom ▸ hc))
  subst hc1
  rw [VALUED_1.def5_apply hc, singleton_apply_one, singleton_apply_one]

/-- RVSUM_1:48 (Th48) — r1 * (i |-> r2) = i |-> (r1 * r2). -/
theorem th48 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (r1 r2 : TarskiSet.{u}) :
    VALUED_1.smul r1 (FINSEQ_2.constSeq i r2) = FINSEQ_2.constSeq i (r1 *ᶜ r2) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r1 (FINSEQ_2.constSeq i r2)) =
      RELAT_1.dom (FINSEQ_2.constSeq i (r1 *ᶜ r2)) := by
    rw [VALUED_1.def5_dom, constSeq_dom, constSeq_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := constSeq_dom i _ ▸ (hdom ▸ hc)
  rw [VALUED_1.def5_apply hc, FINSEQ_2.th57 hcs, FINSEQ_2.th57 hcs]

/-- RVSUM_1:49 — (r1 * r2) * F = r1 * (r2 * F). -/
theorem th49 {r1 r2 F : TarskiSet.{u}} (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.smul (r1 *ᶜ r2) F = VALUED_1.smul r1 (VALUED_1.smul r2 F) :=
  RFUNCT_1.th17 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)
    (XREAL_0.real_isComplex hr1) (XREAL_0.real_isComplex hr2)

/-- RVSUM_1:50 — (r1 + r2) * F = r1 * F + r2 * F. -/
theorem th50 {r1 r2 F : TarskiSet.{u}} (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.smul (r1 +ᶜ r2) F = VALUED_1.fadd (VALUED_1.smul r1 F) (VALUED_1.smul r2 F) := by
  have hdom : RELAT_1.dom (VALUED_1.smul (r1 +ᶜ r2) F) =
      RELAT_1.dom (VALUED_1.fadd (VALUED_1.smul r1 F) (VALUED_1.smul r2 F)) := by
    rw [VALUED_1.def5_dom, VALUED_1.def1_dom, VALUED_1.def5_dom, VALUED_1.def5_dom]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  have hcF : c ∈ RELAT_1.dom F := VALUED_1.def5_dom _ F ▸ hc
  have hfc := apply_isComplex_of_complexValued hF.1.1 (isFinSeqOf_REAL_isComplexValued hF) (s := c)
  rw [VALUED_1.def5_apply hc, VALUED_1.def1_apply (hdom ▸ hc),
      VALUED_1.def5_apply ((VALUED_1.def5_dom _ F).symm ▸ hcF),
      VALUED_1.def5_apply ((VALUED_1.def5_dom _ F).symm ▸ hcF),
      XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (XREAL_0.real_isComplex hr1) (XREAL_0.real_isComplex hr2)) hfc,
      XCMPLX_1.th8 hfc (XREAL_0.real_isComplex hr1) (XREAL_0.real_isComplex hr2),
      XCMPLX_0.mul_comm hfc (XREAL_0.real_isComplex hr1),
      XCMPLX_0.mul_comm hfc (XREAL_0.real_isComplex hr2)]

/-- RVSUM_1:51 — r * (F1 + F2) = r * F1 + r * F2. -/
theorem th51 {r F1 F2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.smul r (VALUED_1.fadd F1 F2) = VALUED_1.fadd (VALUED_1.smul r F1) (VALUED_1.smul r F2) :=
  RFUNCT_1.th16 h1.1.1 h2.1.1 (isFinSeqOf_REAL_isComplexValued h1)
    (isFinSeqOf_REAL_isComplexValued h2) (XREAL_0.real_isComplex hr)

/-- RVSUM_1:52 — 1 * F = F. -/
theorem th52 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.smul FUNCT_3.one F = F := by
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) hF.1.1 (VALUED_1.def5_dom _ _) fun c hc => ?_
  rw [VALUED_1.def5_apply hc, one_mul_c (apply_isComplex_of_complexValued hF.1.1 (isFinSeqOf_REAL_isComplexValued hF))]

/-- RVSUM_1:53 — 0 * R = i |-> 0. -/
theorem th53 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.smul (∅ : TarskiSet.{u}) R = FINSEQ_2.constSeq i (∅ : TarskiSet.{u}) := by
  have hdom : RELAT_1.dom (VALUED_1.smul (∅ : TarskiSet.{u}) R) =
      RELAT_1.dom (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) := by
    rw [VALUED_1.def5_dom, tuple_dom hR, constSeq_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := constSeq_dom i _ ▸ (hdom ▸ hc)
  rw [VALUED_1.def5_apply hc, FINSEQ_2.th57 hcs,
      zero_mul_c (apply_isComplex_of_complexValued hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1))]

/-- RVSUM_1:54 — (-1) * F = -F. -/
theorem th54 (F : TarskiSet.{u}) :
    VALUED_1.smul (-ᶜ FUNCT_3.one) F = VALUED_1.fneg F := rfl

/-! ## Squaring & Pointwise Product: Redefinitions & Theorems 55–70 -/

theorem fsq_eq_comp {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.fsq F = RELAT_1.comp F sqrreal := by
  have hdom : RELAT_1.dom (VALUED_1.fsq F) = RELAT_1.dom (RELAT_1.comp F sqrreal) := by
    have hdS : RELAT_1.dom (sqrreal : TarskiSet.{u}) = NUMBERS.REAL := VALUED_1.mkFun_dom _ _
    rw [(VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1, RELAT_1.th27 (hdS.symm ▸ hF.2)]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction F F)
    (FUNCT_1.comp_isFunction hF.1.1 sqrreal_isUnOp.1.1) hdom fun c hc => ?_
  have hcF : c ∈ RELAT_1.dom F := (VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1 ▸ hc
  rw [(VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).2 c,
      FUNCT_1.th13 hF.1.1.2 sqrreal_isUnOp.1.1.2 hcF,
      def2 ((XREAL_0.def1 _).mpr (hF.2 _ (FUNCT_1.th3 hF.1.1.2 hcF)))]

theorem fsq_isFinSeqOf_REAL {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fsq F) :=
  ⟨VALUED_1.fmul_isFinSequence hF.1 hF.1, VALUED_1.fmul_isRealValued hF.1.1 hF.2 hF.1.1 hF.2⟩

theorem fsq_isTupleOf_REAL {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (VALUED_1.fsq R) := by
  have hfs := fsq_isFinSeqOf_REAL hR.1
  refine ⟨hfs, len_eq_of_dom_seg hfs.1 hi ?_⟩
  rw [(VALUED_1.th11 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).1, tuple_dom hR]

/-- RVSUM_1:55 — sqr <*r*> = <*r^2*>. -/
theorem th55 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    VALUED_1.fsq (FINSEQ_1.singletonSeq r) = FINSEQ_1.singletonSeq (SQUARE_1.sq r) := by
  have hfs := single_isFinSeqOf_REAL hr
  have hdom : RELAT_1.dom (VALUED_1.fsq (FINSEQ_1.singletonSeq r)) =
      RELAT_1.dom (FINSEQ_1.singletonSeq (SQUARE_1.sq r)) := by
    rw [(VALUED_1.th11 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).1, singleton_dom, singleton_dom]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (FINSEQ_1.singletonSeq_isFinSequence _).1 hdom fun c hc => ?_
  have hc1 : c = FUNCT_3.one := (mem_seg_one_iff c).mp (singleton_dom _ ▸ (hdom ▸ hc))
  subst hc1
  rw [(VALUED_1.th11 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).2 FUNCT_3.one,
      singleton_apply_one, singleton_apply_one]

/-- RVSUM_1:56 — sqr (i |-> r) = i |-> r^2. -/
theorem th56 {i r : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hr : XREAL_0.isReal r) :
    VALUED_1.fsq (FINSEQ_2.constSeq i r) = FINSEQ_2.constSeq i (SQUARE_1.sq r) := by
  have hfs := (constSeq_isTupleOf_REAL hi hr).1
  have hdom : RELAT_1.dom (VALUED_1.fsq (FINSEQ_2.constSeq i r)) =
      RELAT_1.dom (FINSEQ_2.constSeq i (SQUARE_1.sq r)) := by
    rw [(VALUED_1.th11 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).1, constSeq_dom, constSeq_dom]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := constSeq_dom i _ ▸ (hdom ▸ hc)
  rw [(VALUED_1.th11 hfs.1.1 (isFinSeqOf_REAL_isComplexValued hfs)).2 c,
      FINSEQ_2.th57 hcs, FINSEQ_2.th57 hcs]

/-- RVSUM_1:57 (Th57) — sqr (-F) = sqr F. -/
theorem th57 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.fsq (VALUED_1.fneg F) = VALUED_1.fsq F := by
  have hn := fneg_isFinSeqOf_REAL hF
  have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.fneg F)) = RELAT_1.dom (VALUED_1.fsq F) := by
    rw [(VALUED_1.th11 hn.1.1 (isFinSeqOf_REAL_isComplexValued hn)).1,
        (VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1,
        (VALUED_1.th8 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hdom fun c _ => ?_
  rw [(VALUED_1.th11 hn.1.1 (isFinSeqOf_REAL_isComplexValued hn)).2 c,
      (VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).2 c,
      th17 hF c]
  exact (SQUARE_1.th3 (apply_isComplex_of_complexValued hF.1.1 (isFinSeqOf_REAL_isComplexValued hF))).symm

/-- RVSUM_1:58 (Th58) — sqr (r * F) = r^2 * sqr F. -/
theorem th58 {r F : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    VALUED_1.fsq (VALUED_1.smul r F) = VALUED_1.smul (SQUARE_1.sq r) (VALUED_1.fsq F) := by
  have hs := smul_isFinSeqOf_REAL hr hF
  have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.smul r F)) =
      RELAT_1.dom (VALUED_1.smul (SQUARE_1.sq r) (VALUED_1.fsq F)) := by
    rw [(VALUED_1.th11 hs.1.1 (isFinSeqOf_REAL_isComplexValued hs)).1,
        VALUED_1.def5_dom, VALUED_1.def5_dom,
        (VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).1]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.smul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.smul (SQUARE_1.sq r) (VALUED_1.fsq F)) := hdom ▸ hc
  rw [(VALUED_1.th11 hs.1.1 (isFinSeqOf_REAL_isComplexValued hs)).2 c,
      VALUED_1.def5_apply hc',
      (VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).2 c,
      th44 hr F c]
  exact SQUARE_1.th9 (XREAL_0.real_isComplex hr)
    (apply_isComplex_of_complexValued hF.1.1 (isFinSeqOf_REAL_isComplexValued hF))

theorem fmul_eq_funcop {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1) (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fmul F1 F2 = FUNCOP_1.applied BINOP_2.multreal F1 F2 := by
  have hsub : ZFMISC_1.product (RELAT_1.rng F1) (RELAT_1.rng F2) ⊆ RELAT_1.dom BINOP_2.multreal := by
    rw [isFunctionOf_dom BINOP_2.multreal_isBinOp REAL_nonempty]
    exact ZFMISC_1.th96 h1.2 h2.2
  have hdom : RELAT_1.dom (VALUED_1.fmul F1 F2) = RELAT_1.dom (FUNCOP_1.applied BINOP_2.multreal F1 F2) := by
    rw [VALUED_1.def4_dom, FUNCOP_1.th69 BINOP_2.multreal_isBinOp.1.1 h1.1.1 h2.1.1 hsub]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction F1 F2)
    (FUNCOP_1.applied_isFunction BINOP_2.multreal_isBinOp.1.1 h1.1.1 h2.1.1) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (FUNCOP_1.applied BINOP_2.multreal F1 F2) := hdom ▸ hc
  have ⟨h1c, h2c⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom F1 F2 ▸ hc)
  rw [VALUED_1.def4_apply hc, FUNCOP_1.th22 BINOP_2.multreal_isBinOp.1.1 h1.1.1 h2.1.1 hc',
      BINOP_2.def11 ((XREAL_0.def1 _).mpr (h1.2 _ (FUNCT_1.th3 h1.1.1.2 h1c)))
                    ((XREAL_0.def1 _).mpr (h2.2 _ (FUNCT_1.th3 h2.1.1.2 h2c)))]

theorem fmul_isFinSeqOf_REAL {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1) (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fmul F1 F2) :=
  ⟨VALUED_1.fmul_isFinSequence h1.1 h2.1, VALUED_1.fmul_isRealValued h1.1.1 h1.2 h2.1.1 h2.2⟩

theorem fmul_isTupleOf_REAL {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1) (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    FINSEQ_2.isTupleOf i NUMBERS.REAL (VALUED_1.fmul R1 R2) := by
  have hfs := fmul_isFinSeqOf_REAL h1.1 h2.1
  refine ⟨hfs, len_eq_of_dom_seg hfs.1 hi ?_⟩
  rw [VALUED_1.def4_dom, tuple_dom h1, tuple_dom h2]
  exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- RVSUM_1:59 — mlt(F1, F2).s = F1.s * F2.s. -/
theorem th59 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) (s : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.fmul F1 F2) s = FUNCT_1.apply F1 s *ᶜ FUNCT_1.apply F2 s :=
  VALUED_1.th5 h1.1.1 (isFinSeqOf_REAL_isComplexValued h1) h2.1.1 (isFinSeqOf_REAL_isComplexValued h2) s

/-- RVSUM_1:60 — mlt(F1, F2).s = F1.s * F2.s. -/
theorem th60 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) (s : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.fmul F1 F2) s = FUNCT_1.apply F1 s *ᶜ FUNCT_1.apply F2 s :=
  th59 h1 h2 s

/-- RVSUM_1:61 — mlt(<*>REAL, F) = <*>REAL. -/
theorem th61 (F : TarskiSet.{u}) :
    VALUED_1.fmul (∅ : TarskiSet.{u}) F = ∅ := by
  refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  obtain ⟨a, b, rfl⟩ := (VALUED_1.fmul_isFunction (∅ : TarskiSet.{u}) F).1 z hz
  have ha : a ∈ RELAT_1.dom (VALUED_1.fmul (∅ : TarskiSet.{u}) F) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
  rw [VALUED_1.def4_dom, RELAT_1.th38.1] at ha
  exact ((XBOOLE_0.empty_iff _).mp ((XBOOLE_0.def4 _ _ _).mp ha).1).elim

/-- RVSUM_1:62 — mlt(<*r1*>, <*r2*>) = <*r1 * r2*>. -/
theorem th62 (r1 r2 : TarskiSet.{u}) :
    VALUED_1.fmul (FINSEQ_1.singletonSeq r1) (FINSEQ_1.singletonSeq r2) =
      FINSEQ_1.singletonSeq (r1 *ᶜ r2) := by
  have hdom : RELAT_1.dom (VALUED_1.fmul (FINSEQ_1.singletonSeq r1) (FINSEQ_1.singletonSeq r2)) =
      RELAT_1.dom (FINSEQ_1.singletonSeq (r1 *ᶜ r2)) := by
    rw [VALUED_1.def4_dom, singleton_dom, singleton_dom, singleton_dom]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (FINSEQ_1.singletonSeq_isFinSequence _).1 hdom fun c hc => ?_
  have hc1 : c = FUNCT_3.one := (mem_seg_one_iff c).mp (singleton_dom _ ▸ (hdom ▸ hc))
  subst hc1
  rw [VALUED_1.def4_apply hc, singleton_apply_one, singleton_apply_one, singleton_apply_one]

/-- RVSUM_1:63 (Th63) — mlt(i |-> r, R) = r * R. -/
theorem th63 {i r R : TarskiSet.{u}}
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.fmul (FINSEQ_2.constSeq i r) R = VALUED_1.smul r R := by
  have hdom : RELAT_1.dom (VALUED_1.fmul (FINSEQ_2.constSeq i r) R) =
      RELAT_1.dom (VALUED_1.smul r R) := by
    rw [VALUED_1.def4_dom, constSeq_dom, tuple_dom hR, VALUED_1.def5_dom, tuple_dom hR]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.smul_isFunction _ _) hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := tuple_dom hR ▸ (VALUED_1.def5_dom r R ▸ (hdom ▸ hc))
  rw [VALUED_1.def4_apply hc, VALUED_1.def5_apply (hdom ▸ hc), FINSEQ_2.th57 hcs]

/-- RVSUM_1:64 — mlt(i |-> r1, i |-> r2) = i |-> (r1 * r2). -/
theorem th64 {i r2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (r1 : TarskiSet.{u}) (hr2 : XREAL_0.isReal r2) :
    VALUED_1.fmul (FINSEQ_2.constSeq i r1) (FINSEQ_2.constSeq i r2) =
      FINSEQ_2.constSeq i (r1 *ᶜ r2) := by
  rw [th63 (constSeq_isTupleOf_REAL hi hr2), th48 hi]

/-- RVSUM_1:65 — r * mlt(F1, F2) = mlt(r * F1, F2). -/
theorem th65 {r F1 F2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.smul r (VALUED_1.fmul F1 F2) = VALUED_1.fmul (VALUED_1.smul r F1) F2 :=
  RFUNCT_1.th12 h1.1.1 h2.1.1 (isFinSeqOf_REAL_isComplexValued h1)
    (isFinSeqOf_REAL_isComplexValued h2) (XREAL_0.real_isComplex hr)

/-- RVSUM_1:66 — r * R = mlt(i |-> r, R). -/
theorem th66 {i r R : TarskiSet.{u}} (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    VALUED_1.smul r R = VALUED_1.fmul (FINSEQ_2.constSeq i r) R :=
  (th63 hR).symm

/-- RVSUM_1:67 — sqr F = mlt(F, F). -/
theorem th67 (F : TarskiSet.{u}) : VALUED_1.fsq F = VALUED_1.fmul F F := rfl

/-- RVSUM_1:68 (Th68) — sqr(F1 + F2) = sqr F1 + 2 * mlt(F1, F2) + sqr F2. -/
theorem th68 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fsq (VALUED_1.fadd F1 F2) =
      VALUED_1.fadd (VALUED_1.fadd (VALUED_1.fsq F1) (VALUED_1.smul two (VALUED_1.fmul F1 F2)))
        (VALUED_1.fsq F2) := by
  have ha := fadd_isFinSeqOf_REAL h1 h2
  have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.fadd F1 F2)) =
      RELAT_1.dom (VALUED_1.fadd (VALUED_1.fadd (VALUED_1.fsq F1)
        (VALUED_1.smul two (VALUED_1.fmul F1 F2))) (VALUED_1.fsq F2)) := by
    rw [(VALUED_1.th11 ha.1.1 (isFinSeqOf_REAL_isComplexValued ha)).1,
        VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def5_dom, VALUED_1.def4_dom,
        (VALUED_1.th11 h1.1.1 (isFinSeqOf_REAL_isComplexValued h1)).1,
        (VALUED_1.th11 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2)).1]
    exact eq_of_mem fun x => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  have hc' := hdom ▸ hc
  have ⟨hL, hR⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc')
  have ⟨_, hM⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hL)
  have ha' : c ∈ RELAT_1.dom (VALUED_1.fadd F1 F2) :=
    (VALUED_1.th11 ha.1.1 (isFinSeqOf_REAL_isComplexValued ha)).1 ▸ hc
  rw [(VALUED_1.th11 ha.1.1 (isFinSeqOf_REAL_isComplexValued ha)).2 c,
      VALUED_1.def1_apply hc', VALUED_1.def1_apply hL, VALUED_1.def5_apply hM,
      VALUED_1.def1_apply ha',
      (VALUED_1.th11 h1.1.1 (isFinSeqOf_REAL_isComplexValued h1)).2 c,
      (VALUED_1.th11 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2)).2 c,
      th59 h1 h2 c]
  have c1 := apply_isComplex_of_complexValued h1.1.1 (isFinSeqOf_REAL_isComplexValued h1) (s := c)
  have c2 := apply_isComplex_of_complexValued h2.1.1 (isFinSeqOf_REAL_isComplexValued h2) (s := c)
  rw [SQUARE_1.sq, SQUARE_1.sq, SQUARE_1.sq,
      XCMPLX_1.th8 (XCMPLX_0.add_isComplex c1 c2) c1 c2,
      XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex c1 c2) c1,
      XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex c1 c2) c2,
      XCMPLX_1.th8 c1 c1 c2, XCMPLX_1.th8 c2 c1 c2,
      XCMPLX_0.mul_comm c2 c1, two_mul_c (XCMPLX_0.mul_isComplex c1 c2),
      XCMPLX_1.th1 (XCMPLX_0.mul_isComplex c1 c1) (XCMPLX_0.mul_isComplex c1 c2) (XCMPLX_0.mul_isComplex c1 c2),
      ← XCMPLX_1.th1 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex c1 c1) (XCMPLX_0.mul_isComplex c1 c2))
        (XCMPLX_0.mul_isComplex c1 c2) (XCMPLX_0.mul_isComplex c2 c2)]

/-- RVSUM_1:69 (Th69) — sqr(F1 - F2) = sqr F1 - 2 * mlt(F1, F2) + sqr F2. -/
theorem th69 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fsq (VALUED_1.fsub F1 F2) =
      VALUED_1.fadd (VALUED_1.fsub (VALUED_1.fsq F1) (VALUED_1.smul two (VALUED_1.fmul F1 F2)))
        (VALUED_1.fsq F2) := by
  have hn := fneg_isFinSeqOf_REAL h2
  rw [VALUED_1.fsub, th68 h1 hn, th57 h2]
  have heq : VALUED_1.smul two (VALUED_1.fmul F1 (VALUED_1.fneg F2)) =
      VALUED_1.fneg (VALUED_1.smul two (VALUED_1.fmul F1 F2)) := by
    rw [VALUED_1.fneg,
        ← RFUNCT_1.th13 h1.1.1 h2.1.1 (isFinSeqOf_REAL_isComplexValued h1)
            (isFinSeqOf_REAL_isComplexValued h2) neg_one_isComplex,
        ← th49 two_isReal neg_one_isReal (fmul_isFinSeqOf_REAL h1 h2),
        XCMPLX_0.mul_comm two_isComplex neg_one_isComplex,
        th49 neg_one_isReal two_isReal (fmul_isFinSeqOf_REAL h1 h2)]; rfl
  rw [heq]; rfl

/-- RVSUM_1:70 — sqr mlt(F1, F2) = mlt(sqr F1, sqr F2). -/
theorem th70 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    VALUED_1.fsq (VALUED_1.fmul F1 F2) = VALUED_1.fmul (VALUED_1.fsq F1) (VALUED_1.fsq F2) := by
  have hm := fmul_isFinSeqOf_REAL h1 h2
  have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.fmul F1 F2)) =
      RELAT_1.dom (VALUED_1.fmul (VALUED_1.fsq F1) (VALUED_1.fsq F2)) := by
    rw [(VALUED_1.th11 hm.1.1 (isFinSeqOf_REAL_isComplexValued hm)).1,
        VALUED_1.def4_dom, VALUED_1.def4_dom,
        (VALUED_1.th11 h1.1.1 (isFinSeqOf_REAL_isComplexValued h1)).1,
        (VALUED_1.th11 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2)).1]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fmul (VALUED_1.fsq F1) (VALUED_1.fsq F2)) := hdom ▸ hc
  rw [(VALUED_1.th11 hm.1.1 (isFinSeqOf_REAL_isComplexValued hm)).2 c,
      VALUED_1.def4_apply hc', th59 h1 h2 c,
      (VALUED_1.th11 h1.1.1 (isFinSeqOf_REAL_isComplexValued h1)).2 c,
      (VALUED_1.th11 h2.1.1 (isFinSeqOf_REAL_isComplexValued h2)).2 c]
  exact SQUARE_1.th9
    (apply_isComplex_of_complexValued h1.1.1 (isFinSeqOf_REAL_isComplexValued h1))
    (apply_isComplex_of_complexValued h2.1.1 (isFinSeqOf_REAL_isComplexValued h2))

/-! ## Sum of Finite Sequences of Complex / Real Numbers (Def 10, Theorems 71–92) -/

/-- RVSUM_1:def 10 — Sum F = addcomplex $$ F. -/
noncomputable def Sum (F : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp NUMBERS.COMPLEX BINOP_2.addcomplex F

theorem Sum_isComplex {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F) :
    XCMPLX_0.isComplex (Sum F) :=
  FINSOP_1.foldOp_mem COMPLEX_nonempty BINOP_2.addcomplex_isBinOp hF (Or.inl BINOP_2.addcomplex_having_a_unity)

private theorem finSeqOf_REAL_isCOMPLEX {F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F :=
  ⟨hF.1, XBOOLE_1.th1 hF.2 XCMPLX_0.lm4⟩

private theorem concat_isFinSeqOf {D F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat F G) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hF.1 hG.1, fun y hy => ?_⟩
  rw [FINSEQ_1.th31 hF.1 hG.1] at hy
  rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
  · exact hF.2 y h1
  · exact hG.2 y h2

private theorem finSeqOf_ind {D : TarskiSet.{u}} (P : TarskiSet.{u} → Prop)
    (h0 : P ∅)
    (hstep : ∀ F d, FINSEQ_1.isFinSequenceOf D F → d ∈ D → P F →
      P (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d))) :
    ∀ F, FINSEQ_1.isFinSequenceOf D F → P F := by
  suffices ∀ n, ORDINAL1.isNatural n → ∀ F, FINSEQ_1.isFinSequenceOf D F → FINSEQ_1.len F = n → P F by
    intro F hF; exact this (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F hF rfl
  refine NAT_1.sch_NatInd (fun n => ∀ F, FINSEQ_1.isFinSequenceOf D F → FINSEQ_1.len F = n → P F) ?_ ?_
  · intro F hF hlen
    have heq : F = ∅ := len_zero_eq_empty hF.1 hlen
    exact heq ▸ h0
  · intro k hk ih F hF hlen
    have hlen_ne : FINSEQ_1.len F ≠ ∅ := hlen.symm ▸ nat_add_one_ne_zero hk
    obtain ⟨G, d, hGD, hdD, hEq⟩ := FINSEQ_2.th19 hF hlen_ne
    have hlenG : FINSEQ_1.len G = k := by
      have h1 : FINSEQ_1.len F = FINSEQ_1.len G +ᶜ FUNCT_3.one := by rw [hEq, FINSEQ_2.th16 hGD.1 d]
      rw [hlen] at h1
      exact (XCMPLX_1.th2 (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk))
        (XREAL_0.real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hGD.1))) one_isComplex h1).symm
    rw [hEq]
    exact hstep G d hGD hdD (ih G hGD hlenG)

/-- RVSUM_1:71 (Th71) — For F : FinSequence of REAL, Sum F = addreal $$ F. -/
theorem th71 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    Sum F = FINSOP_1.foldOp NUMBERS.REAL BINOP_2.addreal F := by
  refine finSeqOf_ind (D := NUMBERS.REAL)
    (P := fun p => Sum p = FINSOP_1.foldOp NUMBERS.REAL BINOP_2.addreal p) ?_ ?_ F hF
  · unfold Sum
    rw [FINSOP_1.th10 COMPLEX_nonempty BINOP_2.addcomplex_isBinOp BINOP_2.addcomplex_having_a_unity,
        FINSOP_1.th10 REAL_nonempty BINOP_2.addreal_isBinOp BINOP_2.addreal_having_a_unity,
        addcomplex_unity_eq, addreal_unity_eq]
  · intro G d hG hd ih
    have hdR : XREAL_0.isReal d := (XREAL_0.def1 _).mpr hd
    have hdC : XCMPLX_0.isComplex d := XREAL_0.real_isComplex hdR
    have hGC := finSeqOf_REAL_isCOMPLEX hG
    have hSumR : XREAL_0.isReal (FINSOP_1.foldOp NUMBERS.REAL BINOP_2.addreal G) :=
      (XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.addreal_isBinOp hG (Or.inl BINOP_2.addreal_having_a_unity))
    unfold Sum at ih ⊢
    rw [FINSOP_1.th4 COMPLEX_nonempty BINOP_2.addcomplex_isBinOp hGC hdC (Or.inl BINOP_2.addcomplex_having_a_unity),
        FINSOP_1.th4 REAL_nonempty BINOP_2.addreal_isBinOp hG hd (Or.inl BINOP_2.addreal_having_a_unity),
        ih, BINOP_2.def3 (XREAL_0.real_isComplex hSumR) hdC, BINOP_2.def9 hSumR hdR]

theorem Sum_isReal {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    XREAL_0.isReal (Sum F) := by
  rw [th71 hF]
  exact (XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.addreal_isBinOp hF (Or.inl BINOP_2.addreal_having_a_unity))

/-- RVSUM_1:72 (Th72) — Sum (<*>REAL) = 0. -/
theorem th72 : Sum (∅ : TarskiSet.{u}) = ∅ := by
  unfold Sum
  rw [FINSOP_1.th10 COMPLEX_nonempty BINOP_2.addcomplex_isBinOp BINOP_2.addcomplex_having_a_unity, addcomplex_unity_eq]

/-- RVSUM_1:73 — Sum <*r*> = r. -/
theorem th73 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    Sum (FINSEQ_1.singletonSeq r) = r := by
  rw [th71 (single_isFinSeqOf_REAL hr),
      FINSOP_1.th11 REAL_nonempty BINOP_2.addreal_isBinOp ((XREAL_0.def1 _).mp hr)]

/-- RVSUM_1:74 (Th74) — Sum (F ^ <*r*>) = Sum F + r. -/
theorem th74 {F r : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F)
    (hr : XREAL_0.isReal r) :
    Sum (FINSEQ_1.concat F (FINSEQ_1.singletonSeq r)) = Sum F +ᶜ r := by
  have hS := Sum_isReal hF
  rw [th71 (concat_isFinSeqOf hF (single_isFinSeqOf_REAL hr)), th71 hF,
      FINSOP_1.th4 REAL_nonempty BINOP_2.addreal_isBinOp hF ((XREAL_0.def1 _).mp hr) (Or.inl BINOP_2.addreal_having_a_unity),
      BINOP_2.def9 (th71 hF ▸ hS) hr]

/-- RVSUM_1:75 (Th75) — Sum (F1 ^ F2) = Sum F1 + Sum F2. -/
theorem th75 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F2) :
    Sum (FINSEQ_1.concat F1 F2) = Sum F1 +ᶜ Sum F2 := by
  have hS1 := Sum_isReal h1; have hS2 := Sum_isReal h2
  rw [th71 (concat_isFinSeqOf h1 h2), th71 h1, th71 h2,
      FINSOP_1.th5 REAL_nonempty BINOP_2.addreal_isBinOp h1 h2 BINOP_2.addreal_isAssociative (Or.inl BINOP_2.addreal_having_a_unity),
      BINOP_2.def9 (th71 h1 ▸ hS1) (th71 h2 ▸ hS2)]

/-- RVSUM_1:76 — Sum (<*r*> ^ F) = r + Sum F. -/
theorem th76 {F r : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F)
    (hr : XREAL_0.isReal r) :
    Sum (FINSEQ_1.concat (FINSEQ_1.singletonSeq r) F) = r +ᶜ Sum F := by
  rw [th75 (single_isFinSeqOf_REAL hr) hF, th73 hr]

/-- RVSUM_1:77 (Th77) — Sum <*r1, r2*> = r1 + r2. -/
theorem th77 {r1 r2 : TarskiSet.{u}} (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    Sum (FINSEQ_1.pairSeq r1 r2) = r1 +ᶜ r2 := by
  rw [FINSEQ_1.pairSeq, th74 (single_isFinSeqOf_REAL hr1) hr2, th73 hr1]

/-- RVSUM_1:78 (Th78) — Sum <*r1, r2, r3*> = r1 + r2 + r3. -/
theorem th78 {r1 r2 r3 : TarskiSet.{u}} (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr3 : XREAL_0.isReal r3) :
    Sum (FINSEQ_1.tripleSeq r1 r2 r3) = (r1 +ᶜ r2) +ᶜ r3 := by
  have hp : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.pairSeq r1 r2) :=
    concat_isFinSeqOf (single_isFinSeqOf_REAL hr1) (single_isFinSeqOf_REAL hr2)
  change Sum (FINSEQ_1.concat (FINSEQ_1.pairSeq r1 r2) (FINSEQ_1.singletonSeq r3)) = (r1 +ᶜ r2) +ᶜ r3
  rw [th74 hp hr3, th77 hr1 hr2]

/-- RVSUM_1:79 — For R ∈ 0-tuples_on REAL, Sum R = 0. -/
theorem th79 {R : TarskiSet.{u}} (hR : FINSEQ_2.isTupleOf (∅ : TarskiSet.{u}) NUMBERS.REAL R) :
    Sum R = ∅ := by
  have heq : R = ∅ := len_zero_eq_empty hR.1.1 hR.2
  rw [heq]; exact th72

/-- RVSUM_1:80 (Th80) — Sum (i |-> r) = i * r. -/
theorem th80 {i r : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hr : XREAL_0.isReal r) :
    Sum (FINSEQ_2.constSeq i r) = i *ᶜ r := by
  refine NAT_1.sch_NatInd (fun k => Sum (FINSEQ_2.constSeq k r) = k *ᶜ r) ?_ ?_ i hi
  · rw [FINSEQ_2.th58, th72, zero_mul_c (XREAL_0.real_isComplex hr)]
  · intro k hk ih
    rw [FINSEQ_2.th123 hk one_isNatural r,
        FINSEQ_2.th59 r,
        th74 (constSeq_isTupleOf_REAL hk hr).1 hr, ih,
        XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)) one_isComplex)
          (XREAL_0.real_isComplex hr),
        XCMPLX_1.th8 (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)) one_isComplex,
        XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)),
        mul_one_c (XREAL_0.real_isComplex hr)]

/-- RVSUM_1:81 (Th81) — Sum (i |-> 0) = 0. -/
theorem th81 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    Sum (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) = ∅ := by
  rw [th80 hi zero_isReal, mul_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal hi))]

private theorem tuple_split_last {k D R : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hR : FINSEQ_2.isTupleOf (k +ᶜ FUNCT_3.one) D R) :
    ∃ G d, FINSEQ_2.isTupleOf k D G ∧ d ∈ D ∧ R = FINSEQ_1.concat G (FINSEQ_1.singletonSeq d) := by
  have hlen_ne : FINSEQ_1.len R ≠ ∅ := hR.2.symm ▸ nat_add_one_ne_zero hk
  obtain ⟨G, d, hGD, hdD, hEq⟩ := FINSEQ_2.th19 hR.1 hlen_ne
  have hlenG : FINSEQ_1.len G = k := by
    have h1 : FINSEQ_1.len R = FINSEQ_1.len G +ᶜ FUNCT_3.one := by rw [hEq, FINSEQ_2.th16 hGD.1 d]
    rw [hR.2] at h1
    exact (XCMPLX_1.th2 (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk))
      (XREAL_0.real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hGD.1))) one_isComplex h1).symm
  exact ⟨G, d, ⟨hGD, hlenG⟩, hdD, hEq⟩

private theorem mem_seg_add_one {k j : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    j ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) ↔ j ∈ FINSEQ_1.Seg k ∨ j = k +ᶜ FUNCT_3.one := by
  rw [← FINSEQ_1.th9 hk, XBOOLE_0.def3, TARSKI.def1]

private theorem concat_single_apply_left {k G d j : TarskiSet.{u}}
    (hG : FINSEQ_1.isFinSequence G) (hlen : FINSEQ_1.len G = k) (hj : j ∈ FINSEQ_1.Seg k) :
    FUNCT_1.apply (FINSEQ_1.concat G (FINSEQ_1.singletonSeq d)) j = FUNCT_1.apply G j :=
  (FINSEQ_1.def7 hG (FINSEQ_1.singletonSeq_isFinSequence d)).2.1 j (by rw [← FINSEQ_1.def3 hG, hlen]; exact hj)

private theorem concat_single_apply_last {k G d : TarskiSet.{u}}
    (hG : FINSEQ_1.isFinSequence G) (hlen : FINSEQ_1.len G = k) :
    FUNCT_1.apply (FINSEQ_1.concat G (FINSEQ_1.singletonSeq d)) (k +ᶜ FUNCT_3.one) = d := by
  rw [← hlen]; exact FINSEQ_1.th42 hG d

/-- RVSUM_1:82 (Th82) — Pointwise R1.j ≤ R2.j on Seg i implies Sum R1 ≤ Sum R2. -/
theorem th82 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2)
    (hle : ∀ j, j ∈ FINSEQ_1.Seg i → FUNCT_1.apply R1 j ≤ᵉ FUNCT_1.apply R2 j) :
    Sum R1 ≤ᵉ Sum R2 := by
  refine NAT_1.sch_NatInd (fun k => ∀ A B,
      FINSEQ_2.isTupleOf k NUMBERS.REAL A → FINSEQ_2.isTupleOf k NUMBERS.REAL B →
      (∀ j, j ∈ FINSEQ_1.Seg k → FUNCT_1.apply A j ≤ᵉ FUNCT_1.apply B j) → Sum A ≤ᵉ Sum B)
    ?_ ?_ i hi R1 R2 h1 h2 hle
  · intro A B hA hB _
    rw [th79 hA, th79 hB]
    exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal zero_isReal)
  · intro k hk ih A B hA hB hAB
    obtain ⟨GA, a, hGA, ha, rfl⟩ := tuple_split_last hk hA
    obtain ⟨GB, b, hGB, hb, rfl⟩ := tuple_split_last hk hB
    have haR : XREAL_0.isReal a := (XREAL_0.def1 _).mpr ha
    have hbR : XREAL_0.isReal b := (XREAL_0.def1 _).mpr hb
    rw [th74 hGA.1 haR, th74 hGB.1 hbR]
    have hG : Sum GA ≤ᵉ Sum GB := ih GA GB hGA hGB fun j hj => by
      have h := hAB j ((mem_seg_add_one hk).mpr (Or.inl hj))
      rwa [concat_single_apply_left hGA.1.1 hGA.2 hj,
           concat_single_apply_left hGB.1.1 hGB.2 hj] at h
    have hab : a ≤ᵉ b := by
      have h := hAB ((k +ᶜ FUNCT_3.one)) ((mem_seg_add_one hk).mpr (Or.inr rfl))
      rwa [concat_single_apply_last hGA.1.1 hGA.2,
           concat_single_apply_last hGB.1.1 hGB.2] at h
    exact XREAL_1.th7 (Sum_isReal hGA.1) (Sum_isReal hGB.1) haR hbR hG hab

private theorem real_lt_add_le {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h1 : a <ᵉ b) (h2 : c ≤ᵉ d) : a +ᶜ c <ᵉ b +ᶜ d := by
  refine ⟨XREAL_1.th7 ha hb hc hd h1.1 h2, fun heq => ?_⟩
  have hle : b +ᶜ c ≤ᵉ a +ᶜ c := by
    have hbc : b +ᶜ c ≤ᵉ b +ᶜ d := by
      rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hb) (XREAL_0.real_isComplex hc),
          XCMPLX_0.add_comm (XREAL_0.real_isComplex hb) (XREAL_0.real_isComplex hd)]
      exact (XREAL_1.th6 hc hd hb).mp h2
    exact heq ▸ hbc
  have hba : b ≤ᵉ a := (XREAL_1.th6 hb ha hc).mpr hle
  exact h1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1.1 hba)

private theorem real_le_add_lt {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h1 : a ≤ᵉ b) (h2 : c <ᵉ d) : a +ᶜ c <ᵉ b +ᶜ d := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hc),
      XCMPLX_0.add_comm (XREAL_0.real_isComplex hb) (XREAL_0.real_isComplex hd)]
  exact real_lt_add_le hc hd ha hb h2 h1

/-- RVSUM_1:83 (Th83) — Pointwise R1.j ≤ R2.j with one strict inequality implies Sum R1 < Sum R2. -/
theorem th83 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2)
    (hle : ∀ j, j ∈ FINSEQ_1.Seg i → FUNCT_1.apply R1 j ≤ᵉ FUNCT_1.apply R2 j)
    (hlt : ∃ j, j ∈ FINSEQ_1.Seg i ∧ FUNCT_1.apply R1 j <ᵉ FUNCT_1.apply R2 j) :
    Sum R1 <ᵉ Sum R2 := by
  refine NAT_1.sch_NatInd (fun k => ∀ A B,
      FINSEQ_2.isTupleOf k NUMBERS.REAL A → FINSEQ_2.isTupleOf k NUMBERS.REAL B →
      (∀ j, j ∈ FINSEQ_1.Seg k → FUNCT_1.apply A j ≤ᵉ FUNCT_1.apply B j) →
      (∃ j, j ∈ FINSEQ_1.Seg k ∧ FUNCT_1.apply A j <ᵉ FUNCT_1.apply B j) → Sum A <ᵉ Sum B)
    ?_ ?_ i hi R1 R2 h1 h2 hle hlt
  · intro _ _ _ _ _ ⟨j, hj, _⟩
    rw [seg_zero_empty] at hj; exact ((XBOOLE_0.empty_iff _).mp hj).elim
  · intro k hk ih A B hA hB hAB ⟨j0, hj0, hlt0⟩
    obtain ⟨GA, a, hGA, ha, rfl⟩ := tuple_split_last hk hA
    obtain ⟨GB, b, hGB, hb, rfl⟩ := tuple_split_last hk hB
    have haR : XREAL_0.isReal a := (XREAL_0.def1 _).mpr ha
    have hbR : XREAL_0.isReal b := (XREAL_0.def1 _).mpr hb
    have hGle : ∀ j, j ∈ FINSEQ_1.Seg k → FUNCT_1.apply GA j ≤ᵉ FUNCT_1.apply GB j := fun j hj => by
      have h := hAB j ((mem_seg_add_one hk).mpr (Or.inl hj))
      rwa [concat_single_apply_left hGA.1.1 hGA.2 hj,
           concat_single_apply_left hGB.1.1 hGB.2 hj] at h
    have hab : a ≤ᵉ b := by
      have h := hAB ((k +ᶜ FUNCT_3.one)) ((mem_seg_add_one hk).mpr (Or.inr rfl))
      rwa [concat_single_apply_last hGA.1.1 hGA.2,
           concat_single_apply_last hGB.1.1 hGB.2] at h
    rw [th74 hGA.1 haR, th74 hGB.1 hbR]
    rcases (mem_seg_add_one hk).mp hj0 with hjk | rfl
    · rw [concat_single_apply_left hGA.1.1 hGA.2 hjk,
          concat_single_apply_left hGB.1.1 hGB.2 hjk] at hlt0
      exact real_lt_add_le (Sum_isReal hGA.1) (Sum_isReal hGB.1) haR hbR (ih GA GB hGA hGB hGle ⟨j0, hjk, hlt0⟩) hab
    · rw [concat_single_apply_last hGA.1.1 hGA.2,
          concat_single_apply_last hGB.1.1 hGB.2] at hlt0
      exact real_le_add_lt (Sum_isReal hGA.1) (Sum_isReal hGB.1) haR hbR (th82 hk hGA hGB hGle) hlt0

/-- RVSUM_1:84 (Th84) — Nonnegative entries imply 0 ≤ Sum F. -/
theorem th84 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F)
    (hnn : ∀ i, i ∈ RELAT_1.dom F → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F i) :
    (∅ : TarskiSet.{u}) ≤ᵉ Sum F := by
  have hn := FINSEQ_1.len_isNatural hF.1
  have hT : FINSEQ_2.isTupleOf (FINSEQ_1.len F) NUMBERS.REAL F := ⟨hF, rfl⟩
  have h0 := constSeq_isTupleOf_REAL hn zero_isReal
  rw [← th81 hn]
  exact th82 hn h0 hT fun j hj => by
    rw [FINSEQ_2.th57 hj]
    exact hnn j (FINSEQ_1.def3 hF.1 ▸ hj)

/-- RVSUM_1:85 (Th85) — Nonnegative entries with one strictly positive imply 0 < Sum F. -/
theorem th85 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F)
    (hnn : ∀ i, i ∈ RELAT_1.dom F → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F i)
    (hpos : ∃ i, i ∈ RELAT_1.dom F ∧ (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply F i) :
    (∅ : TarskiSet.{u}) <ᵉ Sum F := by
  have hn := FINSEQ_1.len_isNatural hF.1
  have hT : FINSEQ_2.isTupleOf (FINSEQ_1.len F) NUMBERS.REAL F := ⟨hF, rfl⟩
  have h0 := constSeq_isTupleOf_REAL hn zero_isReal
  rw [← th81 hn]
  obtain ⟨j0, hj0, hlt0⟩ := hpos
  exact th83 hn h0 hT
    (fun j hj => by rw [FINSEQ_2.th57 hj]; exact hnn j (FINSEQ_1.def3 hF.1 ▸ hj))
    ⟨j0, (FINSEQ_1.def3 hF.1).symm ▸ hj0, by rw [FINSEQ_2.th57 ((FINSEQ_1.def3 hF.1).symm ▸ hj0)]; exact hlt0⟩

/-- RVSUM_1:86 (Th86) — 0 ≤ Sum (sqr F). -/
theorem th86 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    (∅ : TarskiSet.{u}) ≤ᵉ Sum (VALUED_1.fsq F) := by
  refine th84 (fsq_isFinSeqOf_REAL hF) fun i hi => ?_
  rw [(VALUED_1.th11 hF.1.1 (isFinSeqOf_REAL_isComplexValued hF)).2 i]
  have hr := apply_isReal_of_realValued hF.1.1 hF.2 (s := i)
  by_cases h0 : FUNCT_1.apply F i = ∅
  · rw [h0, SQUARE_1.sq, mul_zero_c zero_isComplex]
    exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal zero_isReal)
  · exact (SQUARE_1.th12 hr (Ne.symm h0)).1

/-- RVSUM_1:87 (Th87) — Sum (r * F) = r * Sum F. -/
theorem th87 {r F : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    Sum (VALUED_1.smul r F) = r *ᶜ Sum F := by
  have hsF := smul_isFinSeqOf_REAL hr hF
  rw [th71 hsF, smul_eq_comp hr hF, th71 hF,
      ← th5 hr ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.addreal_isBinOp hF (Or.inl BINOP_2.addreal_having_a_unity)))]
  exact (SETWOP_2.th29 REAL_nonempty BINOP_2.addreal_isBinOp (rmultreal_isUnOp hr) hF
    BINOP_2.addreal_having_a_unity (by rw [addreal_unity_eq, th5 hr zero_isReal, mul_zero_c (XREAL_0.real_isComplex hr)]) (th6 hr)).symm

/-- RVSUM_1:88 (Th88) — Sum (-F) = -(Sum F). -/
theorem th88 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    Sum (VALUED_1.fneg F) = -ᶜ Sum F := by
  rw [VALUED_1.fneg, th87 neg_one_isReal hF, neg_one_mul_c (XREAL_0.real_isComplex (Sum_isReal hF))]

/-- RVSUM_1:89 (Th89) — Sum (R1 + R2) = Sum R1 + Sum R2. -/
theorem th89 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    Sum (VALUED_1.fadd R1 R2) = Sum R1 +ᶜ Sum R2 := by
  have h12 := fadd_isTupleOf_REAL hi h1 h2
  rw [th71 h12.1, th71 h1.1, th71 h2.1, fadd_eq_funcop h1.1 h2.1,
      ← BINOP_2.def9 ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.addreal_isBinOp h1.1 (Or.inl BINOP_2.addreal_having_a_unity)))
                     ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.addreal_isBinOp h2.1 (Or.inl BINOP_2.addreal_having_a_unity)))]
  exact (SETWOP_2.th35 REAL_nonempty BINOP_2.addreal_isBinOp h1 h2
    BINOP_2.addreal_isCommutative BINOP_2.addreal_isAssociative BINOP_2.addreal_having_a_unity).symm

/-- RVSUM_1:90 (Th90) — Sum (R1 - R2) = Sum R1 - Sum R2. -/
theorem th90 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    Sum (VALUED_1.fsub R1 R2) = Sum R1 -ᶜ Sum R2 := by
  rw [VALUED_1.fsub, th89 hi h1 (fneg_isTupleOf_REAL hi h2), th88 h2.1]; rfl

/-- RVSUM_1:91 — Sum (sqr R) = 0 → R = i |-> 0. -/
theorem th91 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R)
    (h0 : Sum (VALUED_1.fsq R) = ∅) :
    R = FINSEQ_2.constSeq i (∅ : TarskiSet.{u}) := by
  have hdom : RELAT_1.dom R = RELAT_1.dom (FINSEQ_2.constSeq i (∅ : TarskiSet.{u})) := by
    rw [tuple_dom hR, constSeq_dom]
  refine FUNCT_1.th2 hR.1.1.1 (FINSEQ_2.constSeq_isFinSequence hi _).1 hdom fun c hc => ?_
  have hcs : c ∈ FINSEQ_1.Seg i := tuple_dom hR ▸ hc
  rw [FINSEQ_2.th57 hcs]
  refine Classical.byContradiction fun hne => ?_
  have hpos : (∅ : TarskiSet.{u}) <ᵉ Sum (VALUED_1.fsq R) := by
    refine th85 (fsq_isFinSeqOf_REAL hR.1) (fun j _ => ?_) ⟨c, ?_, ?_⟩
    · rw [(VALUED_1.th11 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).2 j]
      have hr := apply_isReal_of_realValued hR.1.1.1 hR.1.2 (s := j)
      by_cases hj0 : FUNCT_1.apply R j = ∅
      · rw [hj0, SQUARE_1.sq, mul_zero_c zero_isComplex]
        exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal zero_isReal)
      · exact (SQUARE_1.th12 hr (Ne.symm hj0)).1
    · rw [(VALUED_1.th11 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).1]; exact hc
    · rw [(VALUED_1.th11 hR.1.1.1 (isFinSeqOf_REAL_isComplexValued hR.1)).2 c]
      exact SQUARE_1.th12 (apply_isReal_of_realValued hR.1.1.1 hR.1.2) (Ne.symm hne)
  rw [h0] at hpos
  exact hpos.2 rfl

/-- RVSUM_1:92 — Cauchy-Schwarz inequality: (Sum mlt(R1, R2))^2 ≤ (Sum sqr R1) * (Sum sqr R2). -/
theorem th92 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    SQUARE_1.sq (Sum (VALUED_1.fmul R1 R2)) ≤ᵉ
      Sum (VALUED_1.fsq R1) *ᶜ Sum (VALUED_1.fsq R2) := by
  let a := Sum (VALUED_1.fmul R1 R2)
  let b := Sum (VALUED_1.fsq R1)
  let d := Sum (VALUED_1.fsq R2)
  change SQUARE_1.sq a ≤ᵉ b *ᶜ d
  have ha : XREAL_0.isReal a := Sum_isReal (fmul_isFinSeqOf_REAL h1.1 h2.1)
  have hb : XREAL_0.isReal b := Sum_isReal (fsq_isFinSeqOf_REAL h1.1)
  have hd : XREAL_0.isReal d := Sum_isReal (fsq_isFinSeqOf_REAL h2.1)
  have haC := XREAL_0.real_isComplex ha
  have hbC := XREAL_0.real_isComplex hb
  have hdC := XREAL_0.real_isComplex hd
  have hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b := th86 h1.1
  by_cases hbz : b = ∅
  · have hR1 : R1 = FINSEQ_2.constSeq i (∅ : TarskiSet.{u}) := th91 hi h1 hbz
    have hmlt : VALUED_1.fmul R1 R2 = FINSEQ_2.constSeq i (∅ : TarskiSet.{u}) := by
      rw [hR1, th63 h2, th53 hi h2]
    have haz : a = ∅ := by show Sum (VALUED_1.fmul R1 R2) = ∅; rw [hmlt]; exact th81 hi
    rw [haz, hbz, SQUARE_1.sq, mul_zero_c zero_isComplex, zero_mul_c hdC]
    exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal zero_isReal)
  · -- Consider 0 ≤ Sum sqr (a * R1 - b * R2) = a^2 * b - 2 * a * b * a + b^2 * d = b * (b * d - a^2)
    have hT1 := smul_isTupleOf_REAL hi ha h1
    have hT2 := smul_isTupleOf_REAL hi hb h2
    have hnn : (∅ : TarskiSet.{u}) ≤ᵉ Sum (VALUED_1.fsq (VALUED_1.fsub (VALUED_1.smul a R1) (VALUED_1.smul b R2))) :=
      th86 (fsub_isFinSeqOf_REAL hT1.1 hT2.1)
    have hexpand : Sum (VALUED_1.fsq (VALUED_1.fsub (VALUED_1.smul a R1) (VALUED_1.smul b R2))) =
        b *ᶜ (b *ᶜ d -ᶜ SQUARE_1.sq a) := by
      rw [th69 hT1.1 hT2.1,
          th89 hi (fsub_isTupleOf_REAL hi (fsq_isTupleOf_REAL hi hT1)
            (smul_isTupleOf_REAL hi two_isReal (fmul_isTupleOf_REAL hi hT1 hT2)))
            (fsq_isTupleOf_REAL hi hT2),
          th90 hi (fsq_isTupleOf_REAL hi hT1)
            (smul_isTupleOf_REAL hi two_isReal (fmul_isTupleOf_REAL hi hT1 hT2)),
          th58 ha h1.1, th58 hb h2.1,
          th87 (SQUARE_1.sq_isReal ha) (fsq_isFinSeqOf_REAL h1.1),
          th87 (SQUARE_1.sq_isReal hb) (fsq_isFinSeqOf_REAL h2.1),
          th87 two_isReal (fmul_isFinSeqOf_REAL hT1.1 hT2.1),
          ← th65 ha h1.1 hT2.1,
          ← RFUNCT_1.th13 h1.1.1.1 h2.1.1.1 (isFinSeqOf_REAL_isComplexValued h1.1)
              (isFinSeqOf_REAL_isComplexValued h2.1) hbC,
          th87 ha (smul_isFinSeqOf_REAL hb (fmul_isFinSeqOf_REAL h1.1 h2.1)),
          th87 hb (fmul_isFinSeqOf_REAL h1.1 h2.1)]
      -- Now pure complex ring identity: a^2 * b - 2 * (a * (b * a)) + b^2 * d = b * (b * d - a^2)
      have ha2 : SQUARE_1.sq a = a *ᶜ a := rfl
      have hb2 : SQUARE_1.sq b = b *ᶜ b := rfl
      change SQUARE_1.sq a *ᶜ b -ᶜ two *ᶜ (a *ᶜ (b *ᶜ a)) +ᶜ SQUARE_1.sq b *ᶜ d = b *ᶜ (b *ᶜ d -ᶜ SQUARE_1.sq a)
      have hba : a *ᶜ (b *ᶜ a) = SQUARE_1.sq a *ᶜ b := by
        rw [ha2, XCMPLX_0.mul_comm hbC haC, XCMPLX_1.th4 haC haC hbC]
      have hsqaC : XCMPLX_0.isComplex (SQUARE_1.sq a) := XCMPLX_0.mul_isComplex haC haC
      have habC := XCMPLX_0.mul_isComplex hsqaC hbC
      have hbdC := XCMPLX_0.mul_isComplex hbC hdC
      rw [hba, two_mul_c habC, XCMPLX_1.th36 habC habC habC, XCMPLX_1.th14 habC,
          XCMPLX_0.def8, zero_add_c (XCMPLX_0.neg_isComplex habC),
          hb2,
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex habC) (XCMPLX_0.mul_isComplex (XCMPLX_0.mul_isComplex hbC hbC) hdC),
          ← XCMPLX_1.th4 hbC hbC hdC,
          XCMPLX_0.mul_comm hsqaC hbC,
          ← XCMPLX_0.def8,
          ← XCMPLX_1.th40 hbC hbdC hsqaC]
    rw [hexpand] at hnn
    have hsqaC : XCMPLX_0.isComplex (SQUARE_1.sq a) := XCMPLX_0.mul_isComplex haC haC
    have hbd_sub : (∅ : TarskiSet.{u}) ≤ᵉ b *ᶜ d -ᶜ SQUARE_1.sq a := by
      have hbp : (∅ : TarskiSet.{u}) <ᵉ b := ⟨hb0, fun h => hbz h.symm⟩
      have hinvp : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv b := (XREAL_1.th122 hb).mp hbp
      have h1' := XREAL_1.th64 zero_isReal
        (XREAL_0.mul_isReal hb (XREAL_0.sub_isReal (XREAL_0.mul_isReal hb hd) (SQUARE_1.sq_isReal ha)))
        (XREAL_0.inv_isReal hb) hnn hinvp.1
      rw [zero_mul_c (XCMPLX_0.inv_isComplex hbC),
          XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex hbC (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hbC hdC) hsqaC))
            (XCMPLX_0.inv_isComplex hbC),
          XCMPLX_1.th4 (XCMPLX_0.inv_isComplex hbC) hbC (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hbC hdC) hsqaC),
          XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hbC) hbC,
          (XCMPLX_0.def7 hbC).1 hbz,
          one_mul_c (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hbC hdC) hsqaC)] at h1'
      exact h1'
    have h2' := (XREAL_1.th6 zero_isReal (XREAL_0.sub_isReal (XREAL_0.mul_isReal hb hd) (SQUARE_1.sq_isReal ha))
      (SQUARE_1.sq_isReal ha)).mp hbd_sub
    rw [zero_add_c hsqaC,
        ← XCMPLX_1.th27 (XCMPLX_0.mul_isComplex hbC hdC) hsqaC] at h2'
    exact h2'

/-! ## Product of Finite Sequences of Complex / Real Numbers (Def 13, Theorems 93–113) -/

/-- RVSUM_1:def 13 — Product F = multcomplex $$ F. -/
noncomputable def Product (F : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp NUMBERS.COMPLEX BINOP_2.multcomplex F

theorem Product_isComplex {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F) :
    XCMPLX_0.isComplex (Product F) :=
  FINSOP_1.foldOp_mem COMPLEX_nonempty BINOP_2.multcomplex_isBinOp hF (Or.inl BINOP_2.multcomplex_having_a_unity)

/-- RVSUM_1:93 (Th93) — For F : FinSequence of REAL, Product F = multreal $$ F. -/
theorem th93 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    Product F = FINSOP_1.foldOp NUMBERS.REAL BINOP_2.multreal F := by
  refine finSeqOf_ind (D := NUMBERS.REAL)
    (P := fun p => Product p = FINSOP_1.foldOp NUMBERS.REAL BINOP_2.multreal p) ?_ ?_ F hF
  · unfold Product
    rw [FINSOP_1.th10 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp BINOP_2.multcomplex_having_a_unity,
        FINSOP_1.th10 REAL_nonempty BINOP_2.multreal_isBinOp BINOP_2.multreal_having_a_unity,
        multcomplex_unity_eq, multreal_unity_eq]
  · intro G d hG hd ih
    have hdR : XREAL_0.isReal d := (XREAL_0.def1 _).mpr hd
    have hdC : XCMPLX_0.isComplex d := XREAL_0.real_isComplex hdR
    have hGC := finSeqOf_REAL_isCOMPLEX hG
    have hProdR : XREAL_0.isReal (FINSOP_1.foldOp NUMBERS.REAL BINOP_2.multreal G) :=
      (XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.multreal_isBinOp hG (Or.inl BINOP_2.multreal_having_a_unity))
    unfold Product at ih ⊢
    rw [FINSOP_1.th4 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp hGC hdC (Or.inl BINOP_2.multcomplex_having_a_unity),
        FINSOP_1.th4 REAL_nonempty BINOP_2.multreal_isBinOp hG hd (Or.inl BINOP_2.multreal_having_a_unity),
        ih, BINOP_2.def5 (XREAL_0.real_isComplex hProdR) hdC, BINOP_2.def11 hProdR hdR]

theorem Product_isReal {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.REAL F) :
    XREAL_0.isReal (Product F) := by
  rw [th93 hF]
  exact (XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.multreal_isBinOp hF (Or.inl BINOP_2.multreal_having_a_unity))

/-- RVSUM_1:94 (Th94) — Product (<*>REAL) = 1. -/
theorem th94 : Product (∅ : TarskiSet.{u}) = FUNCT_3.one := by
  unfold Product
  rw [FINSOP_1.th10 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp BINOP_2.multcomplex_having_a_unity, multcomplex_unity_eq]

/-- RVSUM_1:95 (Th95) — Product <*r*> = r (for complex r). -/
theorem th95 {r : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) :
    Product (FINSEQ_1.singletonSeq r) = r := by
  unfold Product
  exact FINSOP_1.th11 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp hr

/-- RVSUM_1:96 (Th96) — Product (F ^ <*r*>) = Product F * r. -/
theorem th96 {F r : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F)
    (hr : XCMPLX_0.isComplex r) :
    Product (FINSEQ_1.concat F (FINSEQ_1.singletonSeq r)) = Product F *ᶜ r := by
  have hP := Product_isComplex hF
  unfold Product at hP ⊢
  rw [FINSOP_1.th4 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp hF hr (Or.inl BINOP_2.multcomplex_having_a_unity),
      BINOP_2.def5 hP hr]

/-- RVSUM_1:97 (Th97) — Product (F1 ^ F2) = Product F1 * Product F2. -/
theorem th97 {F1 F2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F2) :
    Product (FINSEQ_1.concat F1 F2) = Product F1 *ᶜ Product F2 := by
  have hP1 := Product_isComplex h1; have hP2 := Product_isComplex h2
  unfold Product at hP1 hP2 ⊢
  rw [FINSOP_1.th5 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp h1 h2 BINOP_2.multcomplex_isAssociative (Or.inl BINOP_2.multcomplex_having_a_unity),
      BINOP_2.def5 hP1 hP2]

/-- RVSUM_1:98 — Product (<*r*> ^ F) = r * Product F. -/
theorem th98 {F r : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F)
    (hr : XCMPLX_0.isComplex r) :
    Product (FINSEQ_1.concat (FINSEQ_1.singletonSeq r) F) = r *ᶜ Product F := by
  rw [th97 (single_isFinSeqOf_COMPLEX hr) hF, th95 hr]

/-- RVSUM_1:99 (Th99) — Product <*r1, r2*> = r1 * r2. -/
theorem th99 {r1 r2 : TarskiSet.{u}} (hr1 : XCMPLX_0.isComplex r1) (hr2 : XCMPLX_0.isComplex r2) :
    Product (FINSEQ_1.pairSeq r1 r2) = r1 *ᶜ r2 := by
  rw [FINSEQ_1.pairSeq, th96 (single_isFinSeqOf_COMPLEX hr1) hr2, th95 hr1]

/-- RVSUM_1:100 — Product <*r1, r2, r3*> = r1 * r2 * r3. -/
theorem th100 {r1 r2 r3 : TarskiSet.{u}} (hr1 : XCMPLX_0.isComplex r1)
    (hr2 : XCMPLX_0.isComplex r2) (hr3 : XCMPLX_0.isComplex r3) :
    Product (FINSEQ_1.tripleSeq r1 r2 r3) = (r1 *ᶜ r2) *ᶜ r3 := by
  have hp : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX (FINSEQ_1.pairSeq r1 r2) :=
    concat_isFinSeqOf (single_isFinSeqOf_COMPLEX hr1) (single_isFinSeqOf_COMPLEX hr2)
  change Product (FINSEQ_1.concat (FINSEQ_1.pairSeq r1 r2) (FINSEQ_1.singletonSeq r3)) = (r1 *ᶜ r2) *ᶜ r3
  rw [th96 hp hr3, th99 hr1 hr2]

/-- RVSUM_1:101 — For R ∈ 0-tuples_on REAL, Product R = 1. -/
theorem th101 {R : TarskiSet.{u}} (hR : FINSEQ_2.isTupleOf (∅ : TarskiSet.{u}) NUMBERS.REAL R) :
    Product R = FUNCT_3.one := by
  have heq : R = ∅ := len_zero_eq_empty hR.1.1 hR.2
  rw [heq]; exact th94

/-- RVSUM_1:102 — Product (i |-> 1) = 1. -/
theorem th102 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    Product (FINSEQ_2.constSeq i FUNCT_3.one) = FUNCT_3.one := by
  rw [th93 (constSeq_isTupleOf_REAL hi one_isReal).1, ← multreal_unity_eq]
  exact SETWOP_2.th25 REAL_nonempty BINOP_2.multreal_isBinOp hi BINOP_2.multreal_having_a_unity

/-- RVSUM_1:103 — (∃ k ∈ dom F, F.k = 0) ↔ Product F = 0. -/
theorem th103 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf NUMBERS.COMPLEX F) :
    (∃ k, k ∈ RELAT_1.dom F ∧ FUNCT_1.apply F k = ∅) ↔ Product F = ∅ := by
  refine finSeqOf_ind (D := NUMBERS.COMPLEX)
    (P := fun p => (∃ k, k ∈ RELAT_1.dom p ∧ FUNCT_1.apply p k = ∅) ↔ Product p = ∅) ?_ ?_ F hF
  · constructor
    · rintro ⟨k, hk, _⟩; rw [RELAT_1.th38.1] at hk; exact ((XBOOLE_0.empty_iff _).mp hk).elim
    · intro h1; rw [th94] at h1
      have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
      rw [h1] at hm; exact ((XBOOLE_0.empty_iff _).mp hm).elim
  · intro G d hG hd ih
    have hP := Product_isComplex hG
    have hk := FINSEQ_1.len_isNatural hG.1
    have hlen : FINSEQ_1.len (FINSEQ_1.concat G (FINSEQ_1.singletonSeq d)) = (FINSEQ_1.len G +ᶜ FUNCT_3.one) := by
      exact FINSEQ_2.th16 hG.1 d
    rw [th96 hG hd]
    constructor
    · rintro ⟨j, hj, hj0⟩
      have hjs : j ∈ FINSEQ_1.Seg ((FINSEQ_1.len G +ᶜ FUNCT_3.one)) := by
        rw [← hlen, FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hG.1 (FINSEQ_1.singletonSeq_isFinSequence d))]
        exact hj
      rcases (mem_seg_add_one hk).mp hjs with hjk | rfl
      · rw [concat_single_apply_left hG.1 rfl hjk] at hj0
        rw [ih.mp ⟨j, FINSEQ_1.def3 hG.1 ▸ hjk, hj0⟩, zero_mul_c hd]
      · rw [concat_single_apply_last hG.1 rfl] at hj0
        rw [hj0, mul_zero_c hP]
    · intro h0
      by_cases hd0 : d = ∅
      · refine ⟨(FINSEQ_1.len G +ᶜ FUNCT_3.one), ?_, ?_⟩
        · rw [← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hG.1 (FINSEQ_1.singletonSeq_isFinSequence d)), hlen]
          exact (mem_seg_add_one hk).mpr (Or.inr rfl)
        · rw [concat_single_apply_last hG.1 rfl, hd0]
      · have hP0 : Product G = ∅ := Classical.byContradiction fun hne =>
          XCMPLX_0.mul_nonzero hP hd hne hd0 h0
        obtain ⟨j, hj, hj0⟩ := ih.mpr hP0
        have hjk : j ∈ FINSEQ_1.Seg (FINSEQ_1.len G) := (FINSEQ_1.def3 hG.1).symm ▸ hj
        refine ⟨j, ?_, ?_⟩
        · rw [← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hG.1 (FINSEQ_1.singletonSeq_isFinSequence d)), hlen]
          exact (mem_seg_add_one hk).mpr (Or.inl hjk)
        · rw [concat_single_apply_left hG.1 rfl hjk, hj0]

/-- RVSUM_1:104 — Product ((i + j) |-> r) = Product (i |-> r) * Product (j |-> r). -/
theorem th104 {i j r : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hr : XREAL_0.isReal r) :
    Product (FINSEQ_2.constSeq (i +ᶜ j) r) = Product (FINSEQ_2.constSeq i r) *ᶜ Product (FINSEQ_2.constSeq j r) := by
  rw [FINSEQ_2.th123 hi hj r,
      th97 (constSeq_isTupleOf_COMPLEX hi (XREAL_0.real_isComplex hr)).1
           (constSeq_isTupleOf_COMPLEX hj (XREAL_0.real_isComplex hr)).1]

/-- RVSUM_1:105 — Product ((i * j) |-> r) = Product (j |-> Product (i |-> r)). -/
theorem th105 {i j r : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hr : XREAL_0.isReal r) :
    Product (FINSEQ_2.constSeq (i *ᶜ j) r) = Product (FINSEQ_2.constSeq j (Product (FINSEQ_2.constSeq i r))) := by
  have hP := Product_isReal (constSeq_isTupleOf_REAL hi hr).1
  rw [th93 (constSeq_isTupleOf_REAL (NAT_1.mul_isNatural hi hj) hr).1,
      th93 (constSeq_isTupleOf_REAL hj hP).1,
      th93 (constSeq_isTupleOf_REAL hi hr).1]
  exact SETWOP_2.th27 REAL_nonempty BINOP_2.multreal_isBinOp hi hj ((XREAL_0.def1 _).mp hr)
    BINOP_2.multreal_isCommutative BINOP_2.multreal_isAssociative (Or.inr BINOP_2.multreal_having_a_unity)

/-- RVSUM_1:106 — Product (i |-> (r1 * r2)) = Product (i |-> r1) * Product (i |-> r2). -/
theorem th106 {i r1 r2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    Product (FINSEQ_2.constSeq i (r1 *ᶜ r2)) =
      Product (FINSEQ_2.constSeq i r1) *ᶜ Product (FINSEQ_2.constSeq i r2) := by
  have h1 := constSeq_isTupleOf_REAL hi hr1
  have h2 := constSeq_isTupleOf_REAL hi hr2
  rw [th93 (constSeq_isTupleOf_REAL hi (XREAL_0.mul_isReal hr1 hr2)).1,
      th93 h1.1, th93 h2.1,
      ← BINOP_2.def11 hr1 hr2,
      ← BINOP_2.def11 ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.multreal_isBinOp h1.1 (Or.inl BINOP_2.multreal_having_a_unity)))
                      ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.multreal_isBinOp h2.1 (Or.inl BINOP_2.multreal_having_a_unity)))]
  exact SETWOP_2.th36 REAL_nonempty BINOP_2.multreal_isBinOp hi ((XREAL_0.def1 _).mp hr1) ((XREAL_0.def1 _).mp hr2)
    BINOP_2.multreal_isCommutative BINOP_2.multreal_isAssociative BINOP_2.multreal_having_a_unity

/-- RVSUM_1:107 (Th107) — Product mlt(R1, R2) = Product R1 * Product R2. -/
theorem th107 {i R1 R2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL R1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL R2) :
    Product (VALUED_1.fmul R1 R2) = Product R1 *ᶜ Product R2 := by
  have h12 := fmul_isTupleOf_REAL hi h1 h2
  rw [th93 h12.1, th93 h1.1, th93 h2.1, fmul_eq_funcop h1.1 h2.1,
      ← BINOP_2.def11 ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.multreal_isBinOp h1.1 (Or.inl BINOP_2.multreal_having_a_unity)))
                      ((XREAL_0.def1 _).mpr (FINSOP_1.foldOp_mem REAL_nonempty BINOP_2.multreal_isBinOp h2.1 (Or.inl BINOP_2.multreal_having_a_unity)))]
  exact (SETWOP_2.th35 REAL_nonempty BINOP_2.multreal_isBinOp h1 h2
    BINOP_2.multreal_isCommutative BINOP_2.multreal_isAssociative BINOP_2.multreal_having_a_unity).symm

/-- RVSUM_1:108 — Product (r * R) = Product (i |-> r) * Product R. -/
theorem th108 {i r R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hr : XREAL_0.isReal r) (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    Product (VALUED_1.smul r R) = Product (FINSEQ_2.constSeq i r) *ᶜ Product R := by
  rw [th66 hR, th107 hi (constSeq_isTupleOf_REAL hi hr) hR]

/-- RVSUM_1:109 — Product (sqr R) = (Product R)^2. -/
theorem th109 {i R : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hR : FINSEQ_2.isTupleOf i NUMBERS.REAL R) :
    Product (VALUED_1.fsq R) = SQUARE_1.sq (Product R) :=
  th107 hi hR hR

/-- RVSUM_1:110 — For F : FinSequence of COMPLEX, Product F = multcomplex $$ F. -/
theorem th110 (F : TarskiSet.{u}) :
    Product F = FINSOP_1.foldOp NUMBERS.COMPLEX BINOP_2.multcomplex F := rfl

/-- RVSUM_1:111 — Product ((i + j) |-> z) = Product (i |-> z) * Product (j |-> z) (complex z). -/
theorem th111 {i j z : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hz : XCMPLX_0.isComplex z) :
    Product (FINSEQ_2.constSeq (i +ᶜ j) z) = Product (FINSEQ_2.constSeq i z) *ᶜ Product (FINSEQ_2.constSeq j z) := by
  rw [FINSEQ_2.th123 hi hj z,
      th97 (constSeq_isTupleOf_COMPLEX hi hz).1 (constSeq_isTupleOf_COMPLEX hj hz).1]

/-- RVSUM_1:112 — Product ((i * j) |-> z) = Product (j |-> Product (i |-> z)) (complex z). -/
theorem th112 {i j z : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hz : XCMPLX_0.isComplex z) :
    Product (FINSEQ_2.constSeq (i *ᶜ j) z) = Product (FINSEQ_2.constSeq j (Product (FINSEQ_2.constSeq i z))) :=
  SETWOP_2.th27 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp hi hj hz
    BINOP_2.multcomplex_isCommutative BINOP_2.multcomplex_isAssociative (Or.inr BINOP_2.multcomplex_having_a_unity)

/-- RVSUM_1:113 — Product (i |-> (z1 * z2)) = Product (i |-> z1) * Product (i |-> z2) (complex z1, z2). -/
theorem th113 {i z1 z2 : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hz1 : XCMPLX_0.isComplex z1) (hz2 : XCMPLX_0.isComplex z2) :
    Product (FINSEQ_2.constSeq i (z1 *ᶜ z2)) =
      Product (FINSEQ_2.constSeq i z1) *ᶜ Product (FINSEQ_2.constSeq i z2) := by
  have h1 := constSeq_isTupleOf_COMPLEX hi hz1
  have h2 := constSeq_isTupleOf_COMPLEX hi hz2
  unfold Product
  rw [← BINOP_2.def5 hz1 hz2,
      ← BINOP_2.def5 (FINSOP_1.foldOp_mem COMPLEX_nonempty BINOP_2.multcomplex_isBinOp h1.1 (Or.inl BINOP_2.multcomplex_having_a_unity))
                     (FINSOP_1.foldOp_mem COMPLEX_nonempty BINOP_2.multcomplex_isBinOp h2.1 (Or.inl BINOP_2.multcomplex_having_a_unity))]
  exact SETWOP_2.th36 COMPLEX_nonempty BINOP_2.multcomplex_isBinOp hi hz1 hz2
    BINOP_2.multcomplex_isCommutative BINOP_2.multcomplex_isAssociative BINOP_2.multcomplex_having_a_unity

/-! ## Length Preservation & Inner Product |(x1, x2)| (Def 16–17, Theorems 114–145) -/

/-- RVSUM_1:114 (Th114) — len (-x) = len x. -/
theorem th114 {x : TarskiSet.{u}} (hx : FINSEQ_1.isFinSequence x) :
    FINSEQ_1.len (VALUED_1.fneg x) = FINSEQ_1.len x := by
  refine len_eq_of_dom_seg (VALUED_1.fneg_isFinSequence hx) (FINSEQ_1.len_isNatural hx) ?_
  rw [VALUED_1.fneg, VALUED_1.def5_dom, FINSEQ_1.def3 hx]

/-- RVSUM_1:115 (Th115) — len x1 = len x2 → len (x1 + x2) = len x1. -/
theorem th115 {x1 x2 : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequence x1)
    (h2 : FINSEQ_1.isFinSequence x2) (hlen : FINSEQ_1.len x1 = FINSEQ_1.len x2) :
    FINSEQ_1.len (VALUED_1.fadd x1 x2) = FINSEQ_1.len x1 := by
  refine len_eq_of_dom_seg (VALUED_1.fadd_isFinSequence h1 h2) (FINSEQ_1.len_isNatural h1) ?_
  rw [VALUED_1.def1_dom, ← FINSEQ_1.def3 h1, ← FINSEQ_1.def3 h2, hlen]
  exact eq_of_mem fun z => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- RVSUM_1:116 (Th116) — len x1 = len x2 → len (x1 - x2) = len x1. -/
theorem th116 {x1 x2 : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequence x1)
    (h2 : FINSEQ_1.isFinSequence x2) (hlen : FINSEQ_1.len x1 = FINSEQ_1.len x2) :
    FINSEQ_1.len (VALUED_1.fsub x1 x2) = FINSEQ_1.len x1 :=
  th115 h1 (VALUED_1.fneg_isFinSequence h2) (hlen.trans (th114 h2).symm)

/-- RVSUM_1:117 (Th117) — len (a * x) = len x. -/
theorem th117 (a : TarskiSet.{u}) {x : TarskiSet.{u}} (hx : FINSEQ_1.isFinSequence x) :
    FINSEQ_1.len (VALUED_1.smul a x) = FINSEQ_1.len x := by
  refine len_eq_of_dom_seg (VALUED_1.smul_isFinSequence hx) (FINSEQ_1.len_isNatural hx) ?_
  rw [VALUED_1.def5_dom, FINSEQ_1.def3 hx]

/-- RVSUM_1:118 (Th118) — mlt(x + y, z) = mlt(x, z) + mlt(y, z). -/
theorem th118 {x y z : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequence x) (hy : FINSEQ_1.isFinSequence y) (hz : FINSEQ_1.isFinSequence z)
    (hrx : VALUED_0.isRealValued x) (hry : VALUED_0.isRealValued y) (hrz : VALUED_0.isRealValued z) :
    VALUED_1.fmul (VALUED_1.fadd x y) z = VALUED_1.fadd (VALUED_1.fmul x z) (VALUED_1.fmul y z) :=
  RFUNCT_1.th10 hx.1 hy.1 hz.1 (isRealValued_isComplexValued hrx)
    (isRealValued_isComplexValued hry) (isRealValued_isComplexValued hrz)

/-- RVSUM_1:def 16 — Standard inner product |(x1, x2)| = Sum mlt(x1, x2). -/
noncomputable def dot (x1 x2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Sum (VALUED_1.fmul x1 x2)

theorem dot_comm {x1 x2 : TarskiSet.{u}}
    (h1 : FUNCT_1.isFunction x1) (h2 : FUNCT_1.isFunction x2)
    (hr1 : VALUED_0.isRealValued x1) (hr2 : VALUED_0.isRealValued x2) :
    dot x1 x2 = dot x2 x1 := by
  unfold dot
  rw [fmul_comm h1 h2 (isRealValued_isComplexValued hr1) (isRealValued_isComplexValued hr2)]

theorem dot_isReal {x1 x2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequence x1) (h2 : FINSEQ_1.isFinSequence x2)
    (hr1 : VALUED_0.isRealValued x1) (hr2 : VALUED_0.isRealValued x2) :
    XREAL_0.isReal (dot x1 x2) :=
  Sum_isReal (fmul_isFinSeqOf_REAL ⟨h1, hr1⟩ ⟨h2, hr2⟩)

/-- RVSUM_1:119 (Th119) — |(x, x)| ≥ 0. -/
theorem th119 {x : TarskiSet.{u}} (hx : FINSEQ_1.isFinSequence x) (hrx : VALUED_0.isRealValued x) :
    (∅ : TarskiSet.{u}) ≤ᵉ dot x x :=
  th86 ⟨hx, hrx⟩

/-- RVSUM_1:120 (Th120) — |(x + y, z)| = |(x, z)| + |(y, z)|. -/
theorem th120 {x y z : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequence x) (hy : FINSEQ_1.isFinSequence y) (hz : FINSEQ_1.isFinSequence z)
    (hrx : VALUED_0.isRealValued x) (hry : VALUED_0.isRealValued y) (hrz : VALUED_0.isRealValued z)
    (hxy : FINSEQ_1.len x = FINSEQ_1.len y) (hyz : FINSEQ_1.len y = FINSEQ_1.len z) :
    dot (VALUED_1.fadd x y) z = dot x z +ᶜ dot y z := by
  have hi := FINSEQ_1.len_isNatural hz
  have hTx : FINSEQ_2.isTupleOf (FINSEQ_1.len z) NUMBERS.REAL x := ⟨⟨hx, hrx⟩, hxy.trans hyz⟩
  have hTy : FINSEQ_2.isTupleOf (FINSEQ_1.len z) NUMBERS.REAL y := ⟨⟨hy, hry⟩, hyz⟩
  have hTz : FINSEQ_2.isTupleOf (FINSEQ_1.len z) NUMBERS.REAL z := ⟨⟨hz, hrz⟩, rfl⟩
  unfold dot
  rw [th118 hx hy hz hrx hry hrz,
      th89 hi (fmul_isTupleOf_REAL hi hTx hTz) (fmul_isTupleOf_REAL hi hTy hTz)]

/-- RVSUM_1:121 (Th121) — |(a * x, y)| = a * |(x, y)|. -/
theorem th121 {a x y : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hx : FINSEQ_1.isFinSequence x) (hy : FINSEQ_1.isFinSequence y)
    (hrx : VALUED_0.isRealValued x) (hry : VALUED_0.isRealValued y) :
    dot (VALUED_1.smul a x) y = a *ᶜ dot x y := by
  unfold dot
  rw [← th65 ha ⟨hx, hrx⟩ ⟨hy, hry⟩, th87 ha (fmul_isFinSeqOf_REAL ⟨hx, hrx⟩ ⟨hy, hry⟩)]

/-- RVSUM_1:122 (Th122) — |(-x1, x2)| = -|(x1, x2)|. -/
theorem th122 {x1 x2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequence x1) (h2 : FINSEQ_1.isFinSequence x2)
    (hr1 : VALUED_0.isRealValued x1) (hr2 : VALUED_0.isRealValued x2) :
    dot (VALUED_1.fneg x1) x2 = -ᶜ dot x1 x2 := by
  rw [VALUED_1.fneg, th121 neg_one_isReal h1 h2 hr1 hr2,
      neg_one_mul_c (XREAL_0.real_isComplex (dot_isReal h1 h2 hr1 hr2))]

/-- RVSUM_1:123 — |(-x1, -x2)| = |(x1, x2)|. -/
theorem th123 {x1 x2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequence x1) (h2 : FINSEQ_1.isFinSequence x2)
    (hr1 : VALUED_0.isRealValued x1) (hr2 : VALUED_0.isRealValued x2) :
    dot (VALUED_1.fneg x1) (VALUED_1.fneg x2) = dot x1 x2 := by
  rw [th122 h1 (VALUED_1.fneg_isFinSequence h2) hr1 (VALUED_1.fneg_isRealValued h2.1 hr2),
      dot_comm h1.1 (VALUED_1.fneg_isFunction x2) hr1 (VALUED_1.fneg_isRealValued h2.1 hr2),
      th122 h2 h1 hr2 hr1, dot_comm h2.1 h1.1 hr2 hr1,
      XCMPLX_0.neg_involutive (XREAL_0.real_isComplex (dot_isReal h1 h2 hr1 hr2))]

/-- RVSUM_1:124 (Th124) — |(x1 - x2, x3)| = |(x1, x3)| - |(x2, x3)|. -/
theorem th124 {x1 x2 x3 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequence x1) (h2 : FINSEQ_1.isFinSequence x2) (h3 : FINSEQ_1.isFinSequence x3)
    (hr1 : VALUED_0.isRealValued x1) (hr2 : VALUED_0.isRealValued x2) (hr3 : VALUED_0.isRealValued x3)
    (h12 : FINSEQ_1.len x1 = FINSEQ_1.len x2) (h23 : FINSEQ_1.len x2 = FINSEQ_1.len x3) :
    dot (VALUED_1.fsub x1 x2) x3 = dot x1 x3 -ᶜ dot x2 x3 := by
  rw [VALUED_1.fsub,
      th120 h1 (VALUED_1.fneg_isFinSequence h2) h3 hr1 (VALUED_1.fneg_isRealValued h2.1 hr2) hr3
        (h12.trans (th114 h2).symm) ((th114 h2).trans h23),
      th122 h2 h3 hr2 hr3]; rfl

/-- RVSUM_1:125 — |(x * x1 + y * x2, x3)| = x * |(x1, x3)| + y * |(x2, x3)|. -/
theorem th125 {x y x1 x2 x3 : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (h1 : FINSEQ_1.isFinSequence x1) (h2 : FINSEQ_1.isFinSequence x2) (h3 : FINSEQ_1.isFinSequence x3)
    (hr1 : VALUED_0.isRealValued x1) (hr2 : VALUED_0.isRealValued x2) (hr3 : VALUED_0.isRealValued x3)
    (h12 : FINSEQ_1.len x1 = FINSEQ_1.len x2) (h23 : FINSEQ_1.len x2 = FINSEQ_1.len x3) :
    dot (VALUED_1.fadd (VALUED_1.smul x x1) (VALUED_1.smul y x2)) x3 =
      x *ᶜ dot x1 x3 +ᶜ y *ᶜ dot x2 x3 := by
  rw [th120 (VALUED_1.smul_isFinSequence h1) (VALUED_1.smul_isFinSequence h2) h3
        (VALUED_1.smul_isRealValued hx h1.1 hr1) (VALUED_1.smul_isRealValued hy h2.1 hr2) hr3
        ((th117 x h1).trans (h12.trans (th117 y h2).symm)) ((th117 y h2).trans h23),
      th121 hx h1 h3 hr1 hr3, th121 hy h2 h3 hr2 hr3]

/-- RVSUM_1:126 (Th126) — |(x1 + x2, y1 + y2)| = |(x1, y1)| + |(x1, y2)| + |(x2, y1)| + |(x2, y2)|. -/
theorem th126 {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : FINSEQ_1.isFinSequence x1) (hx2 : FINSEQ_1.isFinSequence x2)
    (hy1 : FINSEQ_1.isFinSequence y1) (hy2 : FINSEQ_1.isFinSequence y2)
    (hrx1 : VALUED_0.isRealValued x1) (hrx2 : VALUED_0.isRealValued x2)
    (hry1 : VALUED_0.isRealValued y1) (hry2 : VALUED_0.isRealValued y2)
    (hl1 : FINSEQ_1.len x1 = FINSEQ_1.len x2) (hl2 : FINSEQ_1.len x2 = FINSEQ_1.len y1)
    (hl3 : FINSEQ_1.len y1 = FINSEQ_1.len y2) :
    dot (VALUED_1.fadd x1 x2) (VALUED_1.fadd y1 y2) =
      ((dot x1 y1 +ᶜ dot x1 y2) +ᶜ dot x2 y1) +ᶜ dot x2 y2 := by
  have hy12 := VALUED_1.fadd_isFinSequence hy1 hy2
  have hry12 := VALUED_1.fadd_isRealValued hy1.1 hry1 hy2.1 hry2
  have hlen12 : FINSEQ_1.len (VALUED_1.fadd y1 y2) = FINSEQ_1.len y1 := th115 hy1 hy2 hl3
  rw [th120 hx1 hx2 hy12 hrx1 hrx2 hry12 hl1 (hl2.trans hlen12.symm),
      dot_comm hx1.1 hy12.1 hrx1 hry12, dot_comm hx2.1 hy12.1 hrx2 hry12,
      th120 hy1 hy2 hx1 hry1 hry2 hrx1 hl3 (hl3.symm.trans (hl1.trans hl2).symm),
      th120 hy1 hy2 hx2 hry1 hry2 hrx2 hl3 (hl3.symm.trans hl2.symm),
      dot_comm hy1.1 hx1.1 hry1 hrx1, dot_comm hy2.1 hx1.1 hry2 hrx1,
      dot_comm hy1.1 hx2.1 hry1 hrx2, dot_comm hy2.1 hx2.1 hry2 hrx2,
      XCMPLX_1.th1 (XREAL_0.real_isComplex (XREAL_0.add_isReal (dot_isReal hx1 hy1 hrx1 hry1) (dot_isReal hx1 hy2 hrx1 hry2)))
        (XREAL_0.real_isComplex (dot_isReal hx2 hy1 hrx2 hry1))
        (XREAL_0.real_isComplex (dot_isReal hx2 hy2 hrx2 hry2))]

/-- RVSUM_1:127 (Th127) — |(x1 - x2, y1 - y2)| = |(x1, y1)| - |(x1, y2)| - |(x2, y1)| + |(x2, y2)|. -/
theorem th127 {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : FINSEQ_1.isFinSequence x1) (hx2 : FINSEQ_1.isFinSequence x2)
    (hy1 : FINSEQ_1.isFinSequence y1) (hy2 : FINSEQ_1.isFinSequence y2)
    (hrx1 : VALUED_0.isRealValued x1) (hrx2 : VALUED_0.isRealValued x2)
    (hry1 : VALUED_0.isRealValued y1) (hry2 : VALUED_0.isRealValued y2)
    (hl1 : FINSEQ_1.len x1 = FINSEQ_1.len x2) (hl2 : FINSEQ_1.len x2 = FINSEQ_1.len y1)
    (hl3 : FINSEQ_1.len y1 = FINSEQ_1.len y2) :
    dot (VALUED_1.fsub x1 x2) (VALUED_1.fsub y1 y2) =
      ((dot x1 y1 -ᶜ dot x1 y2) -ᶜ dot x2 y1) +ᶜ dot x2 y2 := by
  have hy12 : FINSEQ_1.isFinSequence (VALUED_1.fsub y1 y2) := VALUED_1.fadd_isFinSequence hy1 (VALUED_1.fneg_isFinSequence hy2)
  have hry12 : VALUED_0.isRealValued (VALUED_1.fsub y1 y2) := VALUED_1.fadd_isRealValued hy1.1 hry1 (VALUED_1.fneg_isFunction y2) (VALUED_1.fneg_isRealValued hy2.1 hry2)
  have hlen12 : FINSEQ_1.len (VALUED_1.fsub y1 y2) = FINSEQ_1.len y1 := th116 hy1 hy2 hl3
  rw [th124 hx1 hx2 hy12 hrx1 hrx2 hry12 hl1 (hl2.trans hlen12.symm),
      dot_comm hx1.1 hy12.1 hrx1 hry12, dot_comm hx2.1 hy12.1 hrx2 hry12,
      th124 hy1 hy2 hx1 hry1 hry2 hrx1 hl3 (hl3.symm.trans (hl1.trans hl2).symm),
      th124 hy1 hy2 hx2 hry1 hry2 hrx2 hl3 (hl3.symm.trans hl2.symm),
      dot_comm hy1.1 hx1.1 hry1 hrx1, dot_comm hy2.1 hx1.1 hry2 hrx1,
      dot_comm hy1.1 hx2.1 hry1 hrx2, dot_comm hy2.1 hx2.1 hry2 hrx2,
      XCMPLX_1.th37 (XREAL_0.real_isComplex (XREAL_0.sub_isReal (dot_isReal hx1 hy1 hrx1 hry1) (dot_isReal hx1 hy2 hrx1 hry2)))
        (XREAL_0.real_isComplex (dot_isReal hx2 hy1 hrx2 hry1))
        (XREAL_0.real_isComplex (dot_isReal hx2 hy2 hrx2 hry2))]

/-- RVSUM_1:128 — |(x + y, x + y)| = |(x, x)| + 2 * |(x, y)| + |(y, y)|. -/
theorem th128 {x y : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequence x) (hy : FINSEQ_1.isFinSequence y)
    (hrx : VALUED_0.isRealValued x) (hry : VALUED_0.isRealValued y)
    (hlen : FINSEQ_1.len x = FINSEQ_1.len y) :
    dot (VALUED_1.fadd x y) (VALUED_1.fadd x y) =
      (dot x x +ᶜ two *ᶜ dot x y) +ᶜ dot y y := by
  rw [th126 hx hy hx hy hrx hry hrx hry hlen hlen.symm hlen,
      dot_comm hy.1 hx.1 hry hrx,
      two_mul_c (XREAL_0.real_isComplex (dot_isReal hx hy hrx hry)),
      XCMPLX_1.th1 (XREAL_0.real_isComplex (dot_isReal hx hx hrx hrx))
        (XREAL_0.real_isComplex (dot_isReal hx hy hrx hry))
        (XREAL_0.real_isComplex (dot_isReal hx hy hrx hry))]

/-- RVSUM_1:129 — |(x - y, x - y)| = |(x, x)| - 2 * |(x, y)| + |(y, y)|. -/
theorem th129 {x y : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequence x) (hy : FINSEQ_1.isFinSequence y)
    (hrx : VALUED_0.isRealValued x) (hry : VALUED_0.isRealValued y)
    (hlen : FINSEQ_1.len x = FINSEQ_1.len y) :
    dot (VALUED_1.fsub x y) (VALUED_1.fsub x y) =
      (dot x x -ᶜ two *ᶜ dot x y) +ᶜ dot y y := by
  rw [th127 hx hy hx hy hrx hry hrx hry hlen hlen.symm hlen,
      dot_comm hy.1 hx.1 hry hrx,
      two_mul_c (XREAL_0.real_isComplex (dot_isReal hx hy hrx hry)),
      XCMPLX_1.th36 (XREAL_0.real_isComplex (dot_isReal hx hx hrx hrx))
        (XREAL_0.real_isComplex (dot_isReal hx hy hrx hry))
        (XREAL_0.real_isComplex (dot_isReal hx hy hrx hry))]

/-- RVSUM_1:130 (Th130) — |(p1 + p2, p3)| = |(p1, p3)| + |(p2, p3)| (for i-tuples). -/
theorem th130 {i p1 p2 p3 : TarskiSet.{u}}
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2)
    (h3 : FINSEQ_2.isTupleOf i NUMBERS.REAL p3) :
    dot (VALUED_1.fadd p1 p2) p3 = dot p1 p3 +ᶜ dot p2 p3 :=
  th120 h1.1.1 h2.1.1 h3.1.1 h1.1.2 h2.1.2 h3.1.2 (h1.2.trans h2.2.symm) (h2.2.trans h3.2.symm)

/-- RVSUM_1:131 (Th131) — |(x * p1, p2)| = x * |(p1, p2)| (for i-tuples). -/
theorem th131 {i x p1 p2 : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2) :
    dot (VALUED_1.smul x p1) p2 = x *ᶜ dot p1 p2 :=
  th121 hx h1.1.1 h2.1.1 h1.1.2 h2.1.2

/-- RVSUM_1:132 (Th132) — |(-p1, p2)| = -|(p1, p2)| (for i-tuples). -/
theorem th132 {i p1 p2 : TarskiSet.{u}}
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2) :
    dot (VALUED_1.fneg p1) p2 = -ᶜ dot p1 p2 :=
  th122 h1.1.1 h2.1.1 h1.1.2 h2.1.2

/-- RVSUM_1:133 — |(-p1, -p2)| = |(p1, p2)| (for i-tuples). -/
theorem th133 {i p1 p2 : TarskiSet.{u}}
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2) :
    dot (VALUED_1.fneg p1) (VALUED_1.fneg p2) = dot p1 p2 :=
  th123 h1.1.1 h2.1.1 h1.1.2 h2.1.2

/-- RVSUM_1:134 (Th134) — |(p1 - p2, p3)| = |(p1, p3)| - |(p2, p3)| (for i-tuples). -/
theorem th134 {i p1 p2 p3 : TarskiSet.{u}}
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2)
    (h3 : FINSEQ_2.isTupleOf i NUMBERS.REAL p3) :
    dot (VALUED_1.fsub p1 p2) p3 = dot p1 p3 -ᶜ dot p2 p3 :=
  th124 h1.1.1 h2.1.1 h3.1.1 h1.1.2 h2.1.2 h3.1.2 (h1.2.trans h2.2.symm) (h2.2.trans h3.2.symm)

/-- RVSUM_1:135 — |(x * p1 + y * p2, p3)| = x * |(p1, p3)| + y * |(p2, p3)| (for i-tuples). -/
theorem th135 {i x y p1 p2 p3 : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (h1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1)
    (h2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2)
    (h3 : FINSEQ_2.isTupleOf i NUMBERS.REAL p3) :
    dot (VALUED_1.fadd (VALUED_1.smul x p1) (VALUED_1.smul y p2)) p3 =
      x *ᶜ dot p1 p3 +ᶜ y *ᶜ dot p2 p3 :=
  th125 hx hy h1.1.1 h2.1.1 h3.1.1 h1.1.2 h2.1.2 h3.1.2 (h1.2.trans h2.2.symm) (h2.2.trans h3.2.symm)

/-- RVSUM_1:136 (Th136) — |(p1 + p2, q1 + q2)| = |(p1, q1)| + |(p1, q2)| + |(p2, q1)| + |(p2, q2)|. -/
theorem th136 {i p1 p2 q1 q2 : TarskiSet.{u}}
    (hp1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1) (hp2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2)
    (hq1 : FINSEQ_2.isTupleOf i NUMBERS.REAL q1) (hq2 : FINSEQ_2.isTupleOf i NUMBERS.REAL q2) :
    dot (VALUED_1.fadd p1 p2) (VALUED_1.fadd q1 q2) =
      ((dot p1 q1 +ᶜ dot p1 q2) +ᶜ dot p2 q1) +ᶜ dot p2 q2 :=
  th126 hp1.1.1 hp2.1.1 hq1.1.1 hq2.1.1 hp1.1.2 hp2.1.2 hq1.1.2 hq2.1.2
    (hp1.2.trans hp2.2.symm) (hp2.2.trans hq1.2.symm) (hq1.2.trans hq2.2.symm)

/-- RVSUM_1:137 (Th137) — |(p1 - p2, q1 - q2)| = |(p1, q1)| - |(p1, q2)| - |(p2, q1)| + |(p2, q2)|. -/
theorem th137 {i p1 p2 q1 q2 : TarskiSet.{u}}
    (hp1 : FINSEQ_2.isTupleOf i NUMBERS.REAL p1) (hp2 : FINSEQ_2.isTupleOf i NUMBERS.REAL p2)
    (hq1 : FINSEQ_2.isTupleOf i NUMBERS.REAL q1) (hq2 : FINSEQ_2.isTupleOf i NUMBERS.REAL q2) :
    dot (VALUED_1.fsub p1 p2) (VALUED_1.fsub q1 q2) =
      ((dot p1 q1 -ᶜ dot p1 q2) -ᶜ dot p2 q1) +ᶜ dot p2 q2 :=
  th127 hp1.1.1 hp2.1.1 hq1.1.1 hq2.1.1 hp1.1.2 hp2.1.2 hq1.1.2 hq2.1.2
    (hp1.2.trans hp2.2.symm) (hp2.2.trans hq1.2.symm) (hq1.2.trans hq2.2.symm)

/-- RVSUM_1:138 — |(p + q, p + q)| = |(p, p)| + 2 * |(p, q)| + |(q, q)| (for i-tuples). -/
theorem th138 {i p q : TarskiSet.{u}}
    (hp : FINSEQ_2.isTupleOf i NUMBERS.REAL p) (hq : FINSEQ_2.isTupleOf i NUMBERS.REAL q) :
    dot (VALUED_1.fadd p q) (VALUED_1.fadd p q) =
      (dot p p +ᶜ two *ᶜ dot p q) +ᶜ dot q q :=
  th128 hp.1.1 hq.1.1 hp.1.2 hq.1.2 (hp.2.trans hq.2.symm)

/-- RVSUM_1:139 (Th139) — |(p - q, p - q)| = |(p, p)| - 2 * |(p, q)| + |(q, q)| (for i-tuples). -/
theorem th139 {i p q : TarskiSet.{u}}
    (hp : FINSEQ_2.isTupleOf i NUMBERS.REAL p) (hq : FINSEQ_2.isTupleOf i NUMBERS.REAL q) :
    dot (VALUED_1.fsub p q) (VALUED_1.fsub p q) =
      (dot p p -ᶜ two *ᶜ dot p q) +ᶜ dot q q :=
  th129 hp.1.1 hq.1.1 hp.1.2 hq.1.2 (hp.2.trans hq.2.symm)

/-- RVSUM_1:140 — |(p, q)| ≤ |(p, p)| + |(q, q)| (actually 2*|(p,q)| ≤ |(p,p)| + |(q,q)|, and |(p,q)| ≤ |(p,p)| + |(q,q)|). -/
theorem th140 {i p q : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_2.isTupleOf i NUMBERS.REAL p) (hq : FINSEQ_2.isTupleOf i NUMBERS.REAL q) :
    dot p q ≤ᵉ dot p p +ᶜ dot q q := by
  -- From 0 ≤ |(p - q, p - q)| = |(p, p)| - 2*|(p, q)| + |(q, q)| and 0 ≤ |(p, p)|, 0 ≤ |(q, q)|
  have hpp := dot_isReal hp.1.1 hp.1.1 hp.1.2 hp.1.2
  have hqq := dot_isReal hq.1.1 hq.1.1 hq.1.2 hq.1.2
  have hpq := dot_isReal hp.1.1 hq.1.1 hp.1.2 hq.1.2
  have hpp0 : (∅ : TarskiSet.{u}) ≤ᵉ dot p p := th119 hp.1.1 hp.1.2
  have hqq0 : (∅ : TarskiSet.{u}) ≤ᵉ dot q q := th119 hq.1.1 hq.1.2
  have hsum0 : (∅ : TarskiSet.{u}) ≤ᵉ dot p p +ᶜ dot q q := by
    have h := XREAL_1.th7 zero_isReal hpp zero_isReal hqq hpp0 hqq0
    rwa [add_zero_c zero_isComplex] at h
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal hpq) (XXREAL_0.real_isExtReal zero_isReal) with hle0 | hge0
  · exact XXREAL_0.th2 (XXREAL_0.real_isExtReal hpq) (XXREAL_0.real_isExtReal zero_isReal)
      (XXREAL_0.real_isExtReal (XREAL_0.add_isReal hpp hqq)) hle0 hsum0
  · have hsub0 : (∅ : TarskiSet.{u}) ≤ᵉ dot (VALUED_1.fsub p q) (VALUED_1.fsub p q) :=
      th119 (fsub_isTupleOf_REAL hi hp hq).1.1 (fsub_isTupleOf_REAL hi hp hq).1.2
    rw [th139 hp hq] at hsub0
    have h2le : two *ᶜ dot p q ≤ᵉ dot p p +ᶜ dot q q := by
      have h1 := (XREAL_1.th6 zero_isReal
        (XREAL_0.add_isReal (XREAL_0.sub_isReal hpp (XREAL_0.mul_isReal two_isReal hpq)) hqq)
        (XREAL_0.mul_isReal two_isReal hpq)).mp hsub0
      rw [zero_add_c (XREAL_0.real_isComplex (XREAL_0.mul_isReal two_isReal hpq))] at h1
      have hrhs : ((dot p p -ᶜ two *ᶜ dot p q) +ᶜ dot q q) +ᶜ two *ᶜ dot p q = dot p p +ᶜ dot q q := by
        have c1 := XREAL_0.real_isComplex hpp
        have c2 := XREAL_0.real_isComplex (XREAL_0.mul_isReal two_isReal hpq)
        have c3 := XREAL_0.real_isComplex hqq
        rw [← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex c1 c2) c3 c2,
            XCMPLX_0.add_comm c3 c2,
            XCMPLX_1.th1 (XCMPLX_0.sub_isComplex c1 c2) c2 c3,
            ← XCMPLX_1.th27 c1 c2]
      rwa [hrhs] at h1
    have h1le2 : dot p q ≤ᵉ two *ᶜ dot p q := by
      rw [two_mul_c (XREAL_0.real_isComplex hpq)]
      have h := (XREAL_1.th6 zero_isReal hpq hpq).mp hge0
      rwa [zero_add_c (XREAL_0.real_isComplex hpq)] at h
    exact XXREAL_0.th2 (XXREAL_0.real_isExtReal hpq)
      (XXREAL_0.real_isExtReal (XREAL_0.mul_isReal two_isReal hpq))
      (XXREAL_0.real_isExtReal (XREAL_0.add_isReal hpp hqq)) h1le2 h2le

/-- RVSUM_1:def 17 — Orthogonality predicate p, q are_orthogonal ↔ |(p, q)| = 0. -/
def areOrthogonal (p q : TarskiSet.{u}) : Prop :=
  dot p q = ∅

theorem areOrthogonal_symm {p q : TarskiSet.{u}}
    (hp : FUNCT_1.isFunction p) (hq : FUNCT_1.isFunction q)
    (hrp : VALUED_0.isRealValued p) (hrq : VALUED_0.isRealValued q)
    (h : areOrthogonal p q) : areOrthogonal q p := by
  unfold areOrthogonal at h ⊢
  rw [dot_comm hq hp hrq hrp]; exact h

/-- RVSUM_1:141 — p, q are_orthogonal → a * p, q are_orthogonal. -/
theorem th141 {i a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : FINSEQ_2.isTupleOf i NUMBERS.REAL p) (hq : FINSEQ_2.isTupleOf i NUMBERS.REAL q)
    (h : areOrthogonal p q) : areOrthogonal (VALUED_1.smul a p) q := by
  unfold areOrthogonal at h ⊢
  rw [th131 ha hp hq, h, mul_zero_c (XREAL_0.real_isComplex ha)]

/-- RVSUM_1:142 — Sum <*r1, r2, r3, r4*> = r1 + r2 + r3 + r4. -/
theorem th142 {r1 r2 r3 r4 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr3 : XREAL_0.isReal r3) (hr4 : XREAL_0.isReal r4) :
    Sum (FINSEQ_1.concat (FINSEQ_1.tripleSeq r1 r2 r3) (FINSEQ_1.singletonSeq r4)) =
      ((r1 +ᶜ r2) +ᶜ r3) +ᶜ r4 := by
  have ht : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.tripleSeq r1 r2 r3) :=
    concat_isFinSeqOf (concat_isFinSeqOf (single_isFinSeqOf_REAL hr1) (single_isFinSeqOf_REAL hr2))
      (single_isFinSeqOf_REAL hr3)
  rw [th74 ht hr4, th78 hr1 hr2 hr3]

/-- RVSUM_1:143 (Th143) — len f = len (sqr f) ∧ dom f = dom (sqr f). -/
theorem th143 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hc : VALUED_0.isComplexValued f) :
    FINSEQ_1.len f = FINSEQ_1.len (VALUED_1.fsq f) ∧ RELAT_1.dom f = RELAT_1.dom (VALUED_1.fsq f) := by
  have hdom : RELAT_1.dom f = RELAT_1.dom (VALUED_1.fsq f) :=
    (VALUED_1.th11 hf.1 hc).1.symm
  refine ⟨(len_eq_of_dom_seg (VALUED_1.fmul_isFinSequence hf hf) (FINSEQ_1.len_isNatural hf)
    (hdom.symm.trans (FINSEQ_1.def3 hf).symm)).symm, hdom⟩

/-- RVSUM_1:144 — sqr (f ^ g) = (sqr f) ^ (sqr g). -/
theorem th144 {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f)
    (hg : FINSEQ_1.isFinSequenceOf NUMBERS.REAL g) :
    VALUED_1.fsq (FINSEQ_1.concat f g) = FINSEQ_1.concat (VALUED_1.fsq f) (VALUED_1.fsq g) := by
  have hfg := concat_isFinSeqOf hf hg
  have hsf := fsq_isFinSeqOf_REAL hf
  have hsg := fsq_isFinSeqOf_REAL hg
  have hsfg := concat_isFinSeqOf hsf hsg
  have hlen : FINSEQ_1.len (VALUED_1.fsq (FINSEQ_1.concat f g)) =
      FINSEQ_1.len (FINSEQ_1.concat (VALUED_1.fsq f) (VALUED_1.fsq g)) := by
    rw [← (th143 hfg.1 (isFinSeqOf_REAL_isComplexValued hfg)).1,
        FINSEQ_1.th22 hf.1 hg.1, FINSEQ_1.th22 hsf.1 hsg.1,
        (th143 hf.1 (isFinSeqOf_REAL_isComplexValued hf)).1,
        (th143 hg.1 (isFinSeqOf_REAL_isComplexValued hg)).1]
  have hdom : RELAT_1.dom (VALUED_1.fsq (FINSEQ_1.concat f g)) =
      RELAT_1.dom (FINSEQ_1.concat (VALUED_1.fsq f) (VALUED_1.fsq g)) := by
    rw [← FINSEQ_1.def3 (fsq_isFinSeqOf_REAL hfg).1, ← FINSEQ_1.def3 hsfg.1, hlen]
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) hsfg.1.1 hdom fun c hc => ?_
  have hcfg : c ∈ RELAT_1.dom (FINSEQ_1.concat f g) :=
    (VALUED_1.th11 hfg.1.1 (isFinSeqOf_REAL_isComplexValued hfg)).1 ▸ hc
  rw [(VALUED_1.th11 hfg.1.1 (isFinSeqOf_REAL_isComplexValued hfg)).2 c]
  have hcN : ORDINAL1.isNatural c :=
    ((FINSEQ_1.def1 (FINSEQ_1.len (FINSEQ_1.concat f g)) c).mp ((FINSEQ_1.def3 hfg.1).symm ▸ hcfg)).1
  rcases FINSEQ_1.th25 hf.1 hg.1 hcN hcfg with hcf | ⟨k, _, hkg, rfl⟩
  · have hcsf : c ∈ RELAT_1.dom (VALUED_1.fsq f) :=
      (th143 hf.1 (isFinSeqOf_REAL_isComplexValued hf)).2 ▸ hcf
    rw [(FINSEQ_1.def7 hf.1 hg.1).2.1 c hcf, (FINSEQ_1.def7 hsf.1 hsg.1).2.1 c hcsf,
        (VALUED_1.th11 hf.1.1 (isFinSeqOf_REAL_isComplexValued hf)).2 c]
  · have hksg : k ∈ RELAT_1.dom (VALUED_1.fsq g) :=
      (th143 hg.1 (isFinSeqOf_REAL_isComplexValued hg)).2 ▸ hkg
    rw [(FINSEQ_1.def7 hf.1 hg.1).2.2 k hkg,
        (th143 hf.1 (isFinSeqOf_REAL_isComplexValued hf)).1,
        (FINSEQ_1.def7 hsf.1 hsg.1).2.2 k hksg,
        (VALUED_1.th11 hg.1.1 (isFinSeqOf_REAL_isComplexValued hg)).2 k]

/-- RVSUM_1:145 — Every real-valued FinSequence is a FinSequence of REAL. -/
theorem th145 {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequence F) (hr : VALUED_0.isRealValued F) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL F :=
  ⟨hF, hr⟩

end RVSUM_1
