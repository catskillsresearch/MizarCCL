/-
  MizarCCL.RFUNCT_3 — Translation of MML article RFUNCT_3
  "Properties of Real Functions" by Jarosław Kotowicz and Yuji Sakai.

  Translates all 84 theorems (th1–th84), 14 definitions (Def1–Def14),
  redefinitions, and cluster registrations from vendor/mml/rfunct_3.miz
  into pure TarskiSet constructions.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.CLASSES1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.BINOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSOP_1
public import MizarCCL.RVSUM_1
public import MizarCCL.RFINSEQ
public import MizarCCL.RFUNCT_1
public import MizarCCL.LIMFUNC1

@[expose] public section

namespace RFUNCT_3

open TARSKI XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem eq_of_mem {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem two_isReal : XREAL_0.isReal (RVSUM_1.two : TarskiSet.{u}) :=
  XREAL_0.add_isReal one_isReal one_isReal

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem two_isComplex : XCMPLX_0.isComplex (RVSUM_1.two : TarskiSet.{u}) :=
  XREAL_0.real_isComplex two_isReal

private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isExtReal zero_isReal

private theorem one_isExtReal : XXREAL_0.isExtReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isExtReal one_isReal

private theorem real_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => not_mem_empty ∅ (h ▸ zero_isReal)

private theorem nonempty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ ∅ :=
  fun h => not_mem_empty x (h ▸ hx)

private theorem real_zero_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) +ᶜ r = r := by
  have hc := XREAL_0.real_isComplex hr
  have h := XCMPLX_1.th27 hc hc
  rw [XCMPLX_1.th14 hc] at h
  exact h.symm

private theorem real_add_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r +ᶜ (∅ : TarskiSet.{u}) = r := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) zero_isComplex, real_zero_add hr]

private theorem real_sub_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r -ᶜ (∅ : TarskiSet.{u}) = r := by
  have hc := XREAL_0.real_isComplex hr
  have h0 : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    have h := XCMPLX_1.th14 zero_isComplex
    rw [show (∅ : TarskiSet.{u}) -ᶜ ∅ = ∅ +ᶜ (-ᶜ ∅) from XCMPLX_0.def8 ∅ ∅,
        real_zero_add (XREAL_0.neg_isReal zero_isReal)] at h
    exact h
  rw [XCMPLX_0.def8, h0, real_add_zero hr]

private theorem real_zero_sub {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) -ᶜ r = -ᶜ r := by
  rw [XCMPLX_0.def8, real_zero_add (XREAL_0.neg_isReal hr)]

private theorem real_mul_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have hc := XREAL_0.real_isComplex hr
  have h := XCMPLX_1.th40 hc zero_isComplex zero_isComplex
  rw [XCMPLX_1.th14 zero_isComplex, XCMPLX_1.th14 (XCMPLX_0.mul_isComplex hc zero_isComplex)] at h
  exact h

private theorem real_zero_mul {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) *ᶜ r = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex (XREAL_0.real_isComplex hr), real_mul_zero hr]

private theorem real_one_mul {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (FUNCT_3.one : TarskiSet.{u}) *ᶜ r = r := by
  rw [XCMPLX_0.mul_comm one_isComplex (XREAL_0.real_isComplex hr)]
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  have hr' : r = ARYTM_0.mkComplex r ∅ := ((ARYTM_0.def5 r ∅).1 rfl).symm
  rw [show r *ᶜ FUNCT_3.one = ARYTM_0.mkComplex r ∅ *ᶜ ARYTM_0.mkComplex FUNCT_3.one ∅ by rw [← hr', ← h1],
      XCMPLX_0.mul_mkComplex hr zero_isReal one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl,
      ARYTM_0.th12 zero_isReal zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.th19 zero_isReal one_isReal rfl,
      ARYTM_0.th11 zero_isReal zero_isReal rfl, ← hr']

private theorem real_neg_neg {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    -ᶜ (-ᶜ r) = r := by
  have hc := XREAL_0.real_isComplex hr
  have hnc := XCMPLX_0.neg_isComplex hc
  have h1 := XCMPLX_0.def6 hc
  have h2 := XCMPLX_0.def6 hnc
  have h3 : (-ᶜ r) +ᶜ (-ᶜ (-ᶜ r)) = (-ᶜ r) +ᶜ r := by
    rw [h2, XCMPLX_0.add_comm hnc hc, h1]
  exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex hnc) hc hnc
    (by rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hnc) hnc, XCMPLX_0.add_comm hc hnc]; exact h3)

private theorem real_neg_le_zero_of_nonneg {r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ r) : (-ᶜ r) ≤ᵉ (∅ : TarskiSet.{u}) := by
  have h1 := (XREAL_1.th24 zero_isReal hr).mp h
  have h0 : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    rw [← real_zero_sub zero_isReal, XCMPLX_1.th14 zero_isComplex]
  rwa [h0] at h1

private theorem real_nonneg_of_neg_le_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h : r ≤ᵉ (∅ : TarskiSet.{u})) : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ r) := by
  have h1 := (XREAL_1.th24 hr zero_isReal).mp h
  have h0 : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    rw [← real_zero_sub zero_isReal, XCMPLX_1.th14 zero_isComplex]
  rwa [h0] at h1

private theorem partFunc_isRealValued {D F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) : VALUED_0.isRealValued F := by
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff F y).mp hy
  exact (ZFMISC_1.th87.mp (hF.2 _ hxy)).2

private theorem partFunc_isComplexValued {D F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) : VALUED_0.isComplexValued F :=
  fun y hy => XREAL_0.real_isComplex (partFunc_isRealValued hF y hy)

private theorem partFunc_apply_isReal {D F x : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) : XREAL_0.isReal (FUNCT_1.apply F x) := by
  by_cases hx : x ∈ RELAT_1.dom F
  · exact partFunc_isRealValued hF _ ((FUNCT_1.def3 hF.1.2).mpr ⟨x, hx, rfl⟩)
  · rw [(FUNCT_1.def2).2 hx]; exact zero_isReal

private theorem partFunc_dom_sub {D C F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D C) : RELAT_1.dom F ⊆ D := by
  intro x hx
  obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff F x).mp hx
  exact (ZFMISC_1.th87.mp (hF.2 _ hxy)).1

private theorem partFunc_mk {D C F : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction F) (hdom : RELAT_1.dom F ⊆ D) (hrng : RELAT_1.rng F ⊆ C) :
    PARTFUN1.isPartFunc F D C := by
  refine ⟨hf, ?_⟩
  intro p hp
  obtain ⟨x, y, rfl⟩ := hf.1 p hp
  exact ZFMISC_1.th87.mpr ⟨hdom x ((RELAT_1.dom_iff F x).mpr ⟨y, hp⟩),
    hrng y ((RELAT_1.rng_iff F y).mpr ⟨x, hp⟩)⟩

private theorem partFunc_mem_PFuncs {D C F : TarskiSet.{u}} :
    F ∈ PARTFUN1.PFuncs D C ↔ PARTFUN1.isPartFunc F D C := by
  rw [PARTFUN1.def3]
  constructor
  · rintro ⟨f, hfun, rfl, hdom, hrng⟩
    exact partFunc_mk hfun hdom hrng
  · intro hF
    refine ⟨F, hF.1, rfl, partFunc_dom_sub hF, ?_⟩
    intro y hy
    obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff F y).mp hy
    exact (ZFMISC_1.th87.mp (hF.2 _ hxy)).2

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

private theorem preimage_singleton_iff {F y x : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    x ∈ RELAT_1.invimage F (TARSKI.singleton y) ↔ x ∈ RELAT_1.dom F ∧ FUNCT_1.apply F x = y := by
  rw [FUNCT_1.def7 hF.2]
  constructor
  · rintro ⟨hx, hmem⟩; exact ⟨hx, (TARSKI.def1 y _).mp hmem⟩
  · rintro ⟨hx, heq⟩; exact ⟨hx, (TARSKI.def1 y _).mpr heq⟩

private theorem pfuncs_ne_empty (X Y : TarskiSet.{u}) : PARTFUN1.PFuncs X Y ≠ ∅ := by
  refine nonempty_of_mem (x := (∅ : TarskiSet.{u})) (partFunc_mem_PFuncs.mpr ?_)
  refine partFunc_mk FUNCT_1.empty_isFunction ?_ ?_
  · rw [RELAT_1.th38.1]; exact XBOOLE_1.th2
  · rw [RELAT_1.th38.2]; exact XBOOLE_1.th2

private theorem finseqOf_isFinSeq {D f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) : FINSEQ_1.isFinSequence f := hf.1

private theorem finseqOf_rng_sub {D f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) : RELAT_1.rng f ⊆ D := hf.2

private theorem finseqOf_apply_mem {D f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hn : n ∈ RELAT_1.dom f) :
    FUNCT_1.apply f n ∈ D :=
  hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hn, rfl⟩)

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h0 | h1
    · exact absurd h0 (not_mem_empty x)
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact ORDINAL1.succ_isNatural ((ORDINAL1.def12 (∅ : TarskiSet.{u})).mp NUMBERS.zero_mem_NAT)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨NAT_1.nat_nonneg one_isNatural, ?_⟩
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
    rw [one_eq_succ_zero]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 ∅ ∅).mpr rfl))
  rw [← h] at h0
  exact not_mem_empty ∅ h0

private theorem finseq_len_zero_iff {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len p = ∅ ↔ p = ∅ := by
  constructor
  · intro h
    exact Classical.byContradiction fun hne => by
      have h1 := (FINSEQ_1.th20 hp).mp hne
      rw [h] at h1
      exact zero_lt_one.2 (XXREAL_0.th1 zero_isExtReal one_isExtReal zero_lt_one.1 h1)
  · rintro rfl; exact FINSEQ_1.len_empty

private theorem seg_mem_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k := by
  obtain ⟨hN, _, _⟩ := (FINSEQ_1.def1 n k).mp hk
  exact hN

private theorem finite_card_isNatural {X : TarskiSet.{u}} (h : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) :=
  CARD_1.card_finite_mem_omega h

private theorem add_sub_add_right {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a +ᶜ c) -ᶜ (b +ᶜ c) = a -ᶜ b := by
  have h0add : ∀ z, XCMPLX_0.isComplex z → (∅ : TarskiSet.{u}) +ᶜ z = z := fun z hz => by
    obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
    rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex zero_isReal zero_isReal hr hs,
        ARYTM_0.add_comm zero_isReal hr, ARYTM_0.th11 hr zero_isReal rfl,
        ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]
  rw [XCMPLX_0.def8 (a +ᶜ c) (b +ᶜ c), XCMPLX_1.th160 hb hc, XCMPLX_0.def8 (-ᶜ c) b,
      ← XCMPLX_1.th1 ha hc (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hc) (XCMPLX_0.neg_isComplex hb)),
      XCMPLX_1.th1 hc (XCMPLX_0.neg_isComplex hc) (XCMPLX_0.neg_isComplex hb),
      XCMPLX_0.def6 hc, h0add _ (XCMPLX_0.neg_isComplex hb), ← XCMPLX_0.def8 a b]

private theorem real_lt_of_sub_pos {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) <ᵉ (b -ᶜ a)) : a <ᵉ b := by
  have h1 := XREAL_1.th8 zero_isReal (XREAL_0.sub_isReal hb ha) ha ha h (XXREAL_0.le_refl (XREAL_0.real_isExtReal ha))
  rwa [real_zero_add ha, ← XCMPLX_1.th27 (XREAL_0.real_isComplex hb) (XREAL_0.real_isComplex ha)] at h1

private theorem inter_self (X : TarskiSet.{u}) : X ∩ X = X :=
  XBOOLE_1.th28 (TARSKI.subset_refl X)

private theorem succ_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k +ᶜ FUNCT_3.one ≠ ∅ := by
  have hk0 : (∅ : TarskiSet.{u}) ≤ᵉ k := NAT_1.nat_nonneg hk
  have hkR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hk)
  have h1 : FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := by
    have h := XREAL_1.th7 zero_isReal hkR one_isReal one_isReal hk0 (XXREAL_0.le_refl one_isExtReal)
    rwa [real_zero_add one_isReal] at h
  intro heq
  rw [heq] at h1
  exact zero_lt_one.2 (XXREAL_0.th1 zero_isExtReal one_isExtReal zero_lt_one.1 h1)

-- ============================================================================
-- Section 1: Def1–Def2 (max+, max-) and Theorems 1–13
-- ============================================================================

/-- RFUNCT_3:def 1 (Def1): max+(r) = max(r, 0). -/
noncomputable def maxPos (r : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_0.max r (∅ : TarskiSet.{u})

/-- RFUNCT_3:def 2 (Def2): max-(r) = max(-r, 0). -/
noncomputable def maxNeg (r : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_0.max (-ᶜ r) (∅ : TarskiSet.{u})

theorem maxPos_isReal {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    XREAL_0.isReal (maxPos r) := by
  unfold maxPos XXREAL_0.max
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ r
  · rw [ite_eq_left h]; exact hr
  · rw [ite_eq_right h]; exact zero_isReal

theorem maxNeg_isReal {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    XREAL_0.isReal (maxNeg r) :=
  maxPos_isReal (XREAL_0.neg_isReal hr)

theorem maxPos_of_nonneg {r : TarskiSet.{u}} (_hr : XREAL_0.isReal r)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ r) : maxPos r = r := by
  unfold maxPos XXREAL_0.max; rw [ite_eq_left h]

theorem maxPos_of_nonpos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h : r ≤ᵉ (∅ : TarskiSet.{u})) : maxPos r = ∅ := by
  unfold maxPos XXREAL_0.max
  by_cases h0 : (∅ : TarskiSet.{u}) ≤ᵉ r
  · rw [ite_eq_left h0]; exact XXREAL_0.th1 (XREAL_0.real_isExtReal hr) zero_isExtReal h h0
  · rw [ite_eq_right h0]

theorem maxNeg_of_nonneg {r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ r) : maxNeg r = ∅ :=
  maxPos_of_nonpos (XREAL_0.neg_isReal hr) (real_neg_le_zero_of_nonneg hr h)

theorem maxNeg_of_nonpos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h : r ≤ᵉ (∅ : TarskiSet.{u})) : maxNeg r = -ᶜ r :=
  maxPos_of_nonneg (XREAL_0.neg_isReal hr) (real_nonneg_of_neg_le_zero hr h)

theorem maxPos_nonneg {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) ≤ᵉ maxPos r := by
  rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hr) with h | h
  · rw [maxPos_of_nonneg hr h]; exact h
  · rw [maxPos_of_nonpos hr h]; exact XXREAL_0.le_refl zero_isExtReal

theorem maxNeg_nonneg {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) ≤ᵉ maxNeg r :=
  maxPos_nonneg (XREAL_0.neg_isReal hr)

theorem le_maxPos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r ≤ᵉ maxPos r := by
  rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hr) with h | h
  · rw [maxPos_of_nonneg hr h]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal hr)
  · rw [maxPos_of_nonpos hr h]; exact h

/-- RFUNCT_3:1 (Th1): r = max+(r) - max-(r). -/
theorem th1 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r = maxPos r -ᶜ maxNeg r := by
  rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hr) with h | h
  · rw [maxPos_of_nonneg hr h, maxNeg_of_nonneg hr h, real_sub_zero hr]
  · rw [maxPos_of_nonpos hr h, maxNeg_of_nonpos hr h, real_zero_sub (XREAL_0.neg_isReal hr),
        real_neg_neg hr]

/-- RFUNCT_3:2 (Th2): abs(r) = max+(r) + max-(r). -/
theorem th2 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    COMPLEX1.cabs r = maxPos r +ᶜ maxNeg r := by
  rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hr) with h | h
  · rw [maxPos_of_nonneg hr h, maxNeg_of_nonneg hr h, real_add_zero hr, COMPLEX1.th43 hr h]
  · rw [maxPos_of_nonpos hr h, maxNeg_of_nonpos hr h, real_zero_add (XREAL_0.neg_isReal hr)]
    exact COMPLEX1.th70 hr h

/-- RFUNCT_3:3 (Th3): 2 * max+(r) = r + abs(r). -/
theorem th3 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    RVSUM_1.two *ᶜ maxPos r = r +ᶜ COMPLEX1.cabs r := by
  have hp := XREAL_0.real_isComplex (maxPos_isReal hr)
  have hm := XREAL_0.real_isComplex (maxNeg_isReal hr)
  calc RVSUM_1.two *ᶜ maxPos r
      = (FUNCT_3.one +ᶜ FUNCT_3.one) *ᶜ maxPos r := rfl
    _ = FUNCT_3.one *ᶜ maxPos r +ᶜ FUNCT_3.one *ᶜ maxPos r := by
        rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex one_isComplex one_isComplex) hp,
            XCMPLX_1.th8 hp one_isComplex one_isComplex,
            XCMPLX_0.mul_comm hp one_isComplex]
    _ = maxPos r +ᶜ maxPos r := by rw [real_one_mul (maxPos_isReal hr)]
    _ = (maxPos r -ᶜ maxNeg r) +ᶜ (maxPos r +ᶜ maxNeg r) := by
        symm
        rw [show maxPos r -ᶜ maxNeg r = maxPos r +ᶜ (-ᶜ maxNeg r) from XCMPLX_0.def8 _ _,
            ← XCMPLX_1.th1 hp (XCMPLX_0.neg_isComplex hm) (XCMPLX_0.add_isComplex hp hm),
            XCMPLX_1.th1 (XCMPLX_0.neg_isComplex hm) hp hm,
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hm) hp,
            ← XCMPLX_1.th1 hp (XCMPLX_0.neg_isComplex hm) hm,
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hm) hm,
            XCMPLX_0.def6 hm,
            real_add_zero (maxPos_isReal hr)]
    _ = r +ᶜ COMPLEX1.cabs r := by rw [← th1 hr, ← th2 hr]

/-- RFUNCT_3:4 (Th4): 0 ≤ r → max+(r * s) = r * max+(s). -/
theorem th4 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r) :
    maxPos (r *ᶜ s) = r *ᶜ maxPos s := by
  rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hs) with hs0 | hs0
  · rw [maxPos_of_nonneg hs hs0,
        maxPos_of_nonneg (XREAL_0.mul_isReal hr hs) (XREAL_1.th127 hr hs hr0 hs0)]
  · rw [maxPos_of_nonpos hs hs0, real_mul_zero hr]
    have hprod : (r *ᶜ s) ≤ᵉ (∅ : TarskiSet.{u}) := by
      have h1 := XREAL_1.th64 hs zero_isReal hr hs0 hr0
      rwa [real_zero_mul hr, XCMPLX_0.mul_comm (XREAL_0.real_isComplex hs) (XREAL_0.real_isComplex hr)] at h1
    exact maxPos_of_nonpos (XREAL_0.mul_isReal hr hs) hprod

/-- RFUNCT_3:5 (Th5): max+(r + s) ≤ max+(r) + max+(s). -/
theorem th5 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    maxPos (r +ᶜ s) ≤ᵉ maxPos r +ᶜ maxPos s := by
  rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal (XREAL_0.add_isReal hr hs)) with h | h
  · rw [maxPos_of_nonneg (XREAL_0.add_isReal hr hs) h]
    exact XREAL_1.th7 hr (maxPos_isReal hr) hs (maxPos_isReal hs) (le_maxPos hr) (le_maxPos hs)
  · rw [maxPos_of_nonpos (XREAL_0.add_isReal hr hs) h]
    have hsum := XREAL_1.th7 zero_isReal (maxPos_isReal hr) zero_isReal (maxPos_isReal hs)
      (maxPos_nonneg hr) (maxPos_nonneg hs)
    rwa [real_zero_add zero_isReal] at hsum

/-- RFUNCT_3:6 (Th6): r ≠ 0 → F"{s / r} = (r (#) F)"{s}. -/
theorem th6 {D F r s : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) (hr0 : r ≠ ∅) :
    RELAT_1.invimage F (TARSKI.singleton (s /ᶜ r)) =
    RELAT_1.invimage (VALUED_1.smul r F) (TARSKI.singleton s) := by
  have hrc := XREAL_0.real_isComplex hr
  have hsc := XREAL_0.real_isComplex hs
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff hF.1, preimage_singleton_iff (VALUED_1.smul_isFunction r F),
      VALUED_1.def5_dom r F]
  constructor
  · rintro ⟨hx, hFx⟩
    refine ⟨hx, ?_⟩
    rw [VALUED_1.th6 hrc x, hFx, XCMPLX_0.mul_comm hrc (XCMPLX_0.div_isComplex hsc hrc),
        XCMPLX_1.th87 hsc hrc hr0]
  · rintro ⟨hx, hFx⟩
    refine ⟨hx, ?_⟩
    rw [VALUED_1.th6 hrc x] at hFx
    have hFxc := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := x))
    rw [← hFx, XCMPLX_0.mul_comm hrc hFxc, ← XCMPLX_1.th89 hFxc hrc hr0]

/-- RFUNCT_3:7 (Th7): (0 (#) F)"{0} = dom F. -/
theorem th7 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (_hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    RELAT_1.invimage (VALUED_1.smul (∅ : TarskiSet.{u}) F) (TARSKI.singleton (∅ : TarskiSet.{u})) =
    RELAT_1.dom F := by
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff (VALUED_1.smul_isFunction ∅ F), VALUED_1.def5_dom ∅ F]
  exact ⟨And.left, fun hx => ⟨hx, by rw [VALUED_1.th6 zero_isComplex x, real_zero_mul (partFunc_apply_isReal _hF)]⟩⟩

/-- RFUNCT_3:8 (Th8): 0 < r → abs(F)"{r} = F"{-r, r}. -/
theorem th8 {D F r : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    RELAT_1.invimage (VALUED_1.fabs F) (TARSKI.singleton r) =
    RELAT_1.invimage F (TARSKI.upair (-ᶜ r) r) := by
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff (VALUED_1.fabs_isFunction F), VALUED_1.def11_dom F,
      FUNCT_1.def7 hF.1.2, TARSKI.def2]
  have hFxR : XREAL_0.isReal (FUNCT_1.apply F x) := partFunc_apply_isReal hF
  constructor
  · rintro ⟨hx, habs⟩
    rw [VALUED_1.th18 F x] at habs
    refine ⟨hx, ?_⟩
    rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hFxR) with hge | hle
    · rw [COMPLEX1.th43 hFxR hge] at habs; exact Or.inr habs
    · by_cases hz : FUNCT_1.apply F x = ∅
      · rw [hz, COMPLEX1.th44] at habs; exact absurd habs hr0.2
      · rw [COMPLEX1.th70 hFxR hle] at habs
        left
        rw [← habs, real_neg_neg hFxR]
  · rintro ⟨hx, h | h⟩
    · refine ⟨hx, ?_⟩
      rw [VALUED_1.th18 F x, h, COMPLEX1.th52 (XREAL_0.real_isComplex hr), COMPLEX1.th43 hr hr0.1]
    · refine ⟨hx, ?_⟩
      rw [VALUED_1.th18 F x, h, COMPLEX1.th43 hr hr0.1]

/-- RFUNCT_3:9 (Th9): abs(F)"{0} = F"{0}. -/
theorem th9 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    RELAT_1.invimage (VALUED_1.fabs F) (TARSKI.singleton (∅ : TarskiSet.{u})) =
    RELAT_1.invimage F (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff (VALUED_1.fabs_isFunction F), VALUED_1.def11_dom F,
      preimage_singleton_iff hF.1, VALUED_1.th18 F x]
  have hFxC := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := x))
  exact ⟨fun ⟨hx, h⟩ => ⟨hx, COMPLEX1.th45 hFxC h⟩,
         fun ⟨hx, h⟩ => ⟨hx, by rw [h]; exact COMPLEX1.th44⟩⟩

/-- RFUNCT_3:10 (Th10): r < 0 → abs(F)"{r} = ∅. -/
theorem th10 {D F r : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hr0 : r <ᵉ (∅ : TarskiSet.{u})) :
    RELAT_1.invimage (VALUED_1.fabs F) (TARSKI.singleton r) = ∅ := by
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff (VALUED_1.fabs_isFunction F), VALUED_1.th18 F x]
  refine ⟨?_, fun h => absurd h (not_mem_empty x)⟩
  rintro ⟨_, heq⟩
  have hge : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply F x) :=
    COMPLEX1.th46 (XREAL_0.real_isComplex (partFunc_apply_isReal hF))
  rw [heq] at hge
  exact False.elim (hr0.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hr) zero_isExtReal hr0.1 hge))

/-- RFUNCT_3:11 (Th11): r ≠ 0 → (F, G fiberwise equipotent ↔ r(#)F, r(#)G fiberwise equipotent). -/
theorem th11 {D C F G r : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    CLASSES1.areFiberwiseEquipotent F G ↔
    CLASSES1.areFiberwiseEquipotent (VALUED_1.smul r F) (VALUED_1.smul r G) := by
  have hrc := XREAL_0.real_isComplex hr
  constructor
  · intro hfg y
    unfold RELAT_1.Coim
    by_cases hy : XREAL_0.isReal y
    · rw [← th6 hD hF hr hy hr0, ← th6 hC hG hr hy hr0]
      exact hfg (y /ᶜ r)
    · have h1 : RELAT_1.invimage (VALUED_1.smul r F) (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x
        rw [preimage_singleton_iff (VALUED_1.smul_isFunction r F), VALUED_1.th6 hrc x]
        exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ XREAL_0.mul_isReal hr (partFunc_apply_isReal hF)) hy,
               fun h => absurd h (not_mem_empty x)⟩
      have h2 : RELAT_1.invimage (VALUED_1.smul r G) (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x
        rw [preimage_singleton_iff (VALUED_1.smul_isFunction r G), VALUED_1.th6 hrc x]
        exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ XREAL_0.mul_isReal hr (partFunc_apply_isReal hG)) hy,
               fun h => absurd h (not_mem_empty x)⟩
      rw [h1, h2]
  · intro hfg y
    unfold RELAT_1.Coim
    by_cases hy : XREAL_0.isReal y
    · have hyc := XREAL_0.real_isComplex hy
      have heq : (y *ᶜ r) /ᶜ r = y := (XCMPLX_1.th89 hyc hrc hr0).symm
      rw [← heq, th6 hD hF hr (XREAL_0.mul_isReal hy hr) hr0,
          th6 hC hG hr (XREAL_0.mul_isReal hy hr) hr0]
      exact hfg (y *ᶜ r)
    · have h1 : RELAT_1.invimage F (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x
        rw [preimage_singleton_iff hF.1]
        exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal hF) hy,
               fun h => absurd h (not_mem_empty x)⟩
      have h2 : RELAT_1.invimage G (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x
        rw [preimage_singleton_iff hG.1]
        exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal hG) hy,
               fun h => absurd h (not_mem_empty x)⟩
      rw [h1, h2]

/-- RFUNCT_3:12: F, G fiberwise equipotent ↔ -F, -G fiberwise equipotent. -/
theorem th12 {D C F G : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL) :
    CLASSES1.areFiberwiseEquipotent F G ↔
    CLASSES1.areFiberwiseEquipotent (VALUED_1.fneg F) (VALUED_1.fneg G) := by
  have hm1_ne : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) ≠ ∅ := by
    intro h
    have h1 : (FUNCT_3.one : TarskiSet.{u}) = ∅ := by
      rw [← real_neg_neg one_isReal, h, ← real_zero_sub zero_isReal, XCMPLX_1.th14 zero_isComplex]
    exact zero_lt_one.2 h1.symm
  have hneg_smul : ∀ {X H : TarskiSet.{u}}, PARTFUN1.isPartFunc H X NUMBERS.REAL →
      VALUED_1.fneg H = VALUED_1.smul (-ᶜ FUNCT_3.one) H := by
    intro X H hH
    have ⟨hdom, happ⟩ := VALUED_1.th8 hH.1 (partFunc_isComplexValued hH)
    refine FUNCT_1.th2 (VALUED_1.fneg_isFunction H) (VALUED_1.smul_isFunction (-ᶜ FUNCT_3.one) H) ?_ ?_
    · rw [hdom, VALUED_1.def5_dom]
    · intro x _
      have hxR := partFunc_apply_isReal hH (x := x)
      rw [happ x, VALUED_1.th6 (XCMPLX_0.neg_isComplex one_isComplex) x,
          XCMPLX_1.th174 one_isComplex (XREAL_0.real_isComplex hxR), real_one_mul hxR]
  have hFneg := hneg_smul hF
  have hGneg := hneg_smul hG
  rw [hFneg, hGneg]
  exact th11 hD hC hF hG (XREAL_0.neg_isReal one_isReal) hm1_ne

/-- RFUNCT_3:13: F, G fiberwise equipotent → abs(F), abs(G) fiberwise equipotent. -/
theorem th13 {D C F G : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL)
    (hfg : CLASSES1.areFiberwiseEquipotent F G) :
    CLASSES1.areFiberwiseEquipotent (VALUED_1.fabs F) (VALUED_1.fabs G) := by
  intro y
  unfold RELAT_1.Coim
  by_cases hy : XREAL_0.isReal y
  · rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hy) with hge | hle
    · by_cases hy0 : y = ∅
      · rw [hy0, th9 hD hF, th9 hC hG]; exact hfg ∅
      · have hpos : (∅ : TarskiSet.{u}) <ᵉ y := ⟨hge, Ne.symm hy0⟩
        rw [th8 hD hF hy hpos, th8 hC hG hy hpos]
        exact (CLASSES1.th78 hF.1 hG.1).mp hfg (TARSKI.upair (-ᶜ y) y)
    · by_cases hy0 : y = ∅
      · rw [hy0, th9 hD hF, th9 hC hG]; exact hfg ∅
      · rw [th10 hD hF hy ⟨hle, hy0⟩, th10 hC hG hy ⟨hle, hy0⟩]
  · have h1 : RELAT_1.invimage (VALUED_1.fabs F) (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x
      rw [preimage_singleton_iff (VALUED_1.fabs_isFunction F), VALUED_1.th18 F x]
      exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ COMPLEX1.cabs_isReal _) hy,
             fun h => absurd h (not_mem_empty x)⟩
    have h2 : RELAT_1.invimage (VALUED_1.fabs G) (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x
      rw [preimage_singleton_iff (VALUED_1.fabs_isFunction G), VALUED_1.th18 G x]
      exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ COMPLEX1.cabs_isReal _) hy,
             fun h => absurd h (not_mem_empty x)⟩
    rw [h1, h2]

-- ============================================================================
-- Section 2: Def3–Def9 (PartFunc-set, addpfunc, Sum, CHI, R(#)f, f#d) & Th14–Th33
-- ============================================================================

/-- RFUNCT_3:def 3 (Def3): Mode PartFunc-set of X, Y. -/
def isPartFuncSet (X Y IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ IT → PARTFUN1.isPartFunc x X Y

theorem def3 (X Y IT : TarskiSet.{u}) :
    isPartFuncSet X Y IT ↔ ∀ x, x ∈ IT → PARTFUN1.isPartFunc x X Y := Iff.rfl

/-- Registration: Existence of a non-empty PartFunc-set of X, Y. -/
theorem reg_partFuncSet_nonempty_exists (X Y : TarskiSet.{u}) :
    ∃ IT, IT ≠ ∅ ∧ isPartFuncSet X Y IT :=
  ⟨PARTFUN1.PFuncs X Y, pfuncs_ne_empty X Y, fun _ hx => partFunc_mem_PFuncs.mp hx⟩

/-- Mode PFUNC_DOMAIN of X, Y: non-empty PartFunc-set of X, Y. -/
def isPFuncDomain (X Y IT : TarskiSet.{u}) : Prop :=
  IT ≠ ∅ ∧ isPartFuncSet X Y IT

/-- Redefinition: PFuncs(X, Y) is a PartFunc-set of X, Y. -/
theorem redef_PFuncs_isPartFuncSet (X Y : TarskiSet.{u}) :
    isPartFuncSet X Y (PARTFUN1.PFuncs X Y) :=
  fun _ hx => partFunc_mem_PFuncs.mp hx

/-- Redefinition: X --> c ∈ PFuncs(D, C) for X ⊆ D, c ∈ C. -/
theorem redef_mapsTo_mem_PFuncs {D C X c : TarskiSet.{u}}
    (hX : X ⊆ D) (hc : c ∈ C) :
    FUNCOP_1.mapsTo X c ∈ PARTFUN1.PFuncs D C := by
  refine partFunc_mem_PFuncs.mpr (partFunc_mk
    ⟨FUNCOP_1.mapsTo_isRelation X c, FUNCOP_1.mapsTo_isFunctionLike X c⟩ ?_ ?_)
  · rw [(FUNCOP_1.th13 X c).1]; exact hX
  · intro y hy
    have hsub := (FUNCOP_1.th13 X c).2
    rw [(TARSKI.def1 c y).mp (hsub y hy)]
    exact hc

/-- Redefinition: F1 + F2 ∈ PFuncs(D, REAL). -/
theorem redef_fadd_mem_PFuncs {D F1 F2 : TarskiSet.{u}}
    (h1 : F1 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) (h2 : F2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    VALUED_1.fadd F1 F2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL :=
  partFunc_mem_PFuncs.mpr (VALUED_1.fadd_isPartFunc_REAL
    (partFunc_mem_PFuncs.mp h1) (partFunc_mem_PFuncs.mp h2))

/-- Redefinition: abs(F) ∈ PFuncs(D, REAL). -/
theorem redef_fabs_mem_PFuncs {D F : TarskiSet.{u}}
    (hF : F ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    VALUED_1.fabs F ∈ PARTFUN1.PFuncs D NUMBERS.REAL := by
  have hp := partFunc_mem_PFuncs.mp hF
  refine partFunc_mem_PFuncs.mpr (partFunc_mk (VALUED_1.fabs_isFunction F) ?_ ?_)
  · rw [VALUED_1.def11_dom F]; exact partFunc_dom_sub hp
  · intro y hy
    obtain ⟨x, _, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fabs_isFunction F).2).mp hy
    rw [VALUED_1.th18 F x]
    exact COMPLEX1.cabs_isReal _

/-- Redefinition: r (#) F ∈ PFuncs(D, REAL). -/
theorem redef_smul_mem_PFuncs {D F r : TarskiSet.{u}}
    (hF : F ∈ PARTFUN1.PFuncs D NUMBERS.REAL) (hr : XREAL_0.isReal r) :
    VALUED_1.smul r F ∈ PARTFUN1.PFuncs D NUMBERS.REAL := by
  have hp := partFunc_mem_PFuncs.mp hF
  refine partFunc_mem_PFuncs.mpr (partFunc_mk (VALUED_1.smul_isFunction r F) ?_ ?_)
  · rw [VALUED_1.def5_dom r F]; exact partFunc_dom_sub hp
  · intro y hy
    obtain ⟨x, _, rfl⟩ := (FUNCT_1.def3 (VALUED_1.smul_isFunction r F).2).mp hy
    rw [VALUED_1.th6 (XREAL_0.real_isComplex hr) x]
    exact XREAL_0.mul_isReal hr (partFunc_apply_isReal hp)

/-- RFUNCT_3:def 4 (Def4): addpfunc(D) : BinOp of PFuncs(D, REAL). -/
noncomputable def addpfunc (D : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_2.sch_Lambda1
    (ZFMISC_1.product (PARTFUN1.PFuncs D NUMBERS.REAL) (PARTFUN1.PFuncs D NUMBERS.REAL))
    (PARTFUN1.PFuncs D NUMBERS.REAL)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p))
    (fun p hp => by
      obtain ⟨F1, F2, h1, h2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact redef_fadd_mem_PFuncs h1 h2))

theorem addpfunc_isBinOp (D : TarskiSet.{u}) :
    BINOP_1.isBinOp (addpfunc D) (PARTFUN1.PFuncs D NUMBERS.REAL) :=
  (Classical.choose_spec (FUNCT_2.sch_Lambda1
    (ZFMISC_1.product (PARTFUN1.PFuncs D NUMBERS.REAL) (PARTFUN1.PFuncs D NUMBERS.REAL))
    (PARTFUN1.PFuncs D NUMBERS.REAL)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p))
    (fun p hp => by
      obtain ⟨F1, F2, h1, h2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact redef_fadd_mem_PFuncs h1 h2))).1

theorem def4 {D F1 F2 : TarskiSet.{u}}
    (h1 : F1 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) (h2 : F2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    BINOP_1.apply2 (addpfunc D) F1 F2 = VALUED_1.fadd F1 F2 := by
  have hspec := (Classical.choose_spec (FUNCT_2.sch_Lambda1
    (ZFMISC_1.product (PARTFUN1.PFuncs D NUMBERS.REAL) (PARTFUN1.PFuncs D NUMBERS.REAL))
    (PARTFUN1.PFuncs D NUMBERS.REAL)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p))
    (fun p hp => by
      obtain ⟨A, B, hA, hB, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact redef_fadd_mem_PFuncs hA hB))).2
  unfold BINOP_1.apply2 addpfunc
  rw [hspec (TARSKI.pair F1 F2) (ZFMISC_1.th87.mpr ⟨h1, h2⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

private theorem fadd_comm {D F1 F2 : TarskiSet.{u}}
    (h1 : F1 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) (h2 : F2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    VALUED_1.fadd F1 F2 = VALUED_1.fadd F2 F1 := by
  have hp1 := partFunc_mem_PFuncs.mp h1
  have hp2 := partFunc_mem_PFuncs.mp h2
  refine VALUED_1.def1_unique (VALUED_1.fadd_isFunction F1 F2) ?_ ?_
  · rw [VALUED_1.def1_dom, XBOOLE_0.inter_comm]
  · intro c hc
    rw [VALUED_1.def1_apply hc]
    exact XCMPLX_0.add_comm (XREAL_0.real_isComplex (partFunc_apply_isReal hp1))
      (XREAL_0.real_isComplex (partFunc_apply_isReal hp2))

private theorem fadd_assoc {D F1 F2 F3 : TarskiSet.{u}}
    (h1 : F1 ∈ PARTFUN1.PFuncs D NUMBERS.REAL)
    (h2 : F2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL)
    (h3 : F3 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    VALUED_1.fadd (VALUED_1.fadd F1 F2) F3 = VALUED_1.fadd F1 (VALUED_1.fadd F2 F3) := by
  have hp1 := partFunc_mem_PFuncs.mp h1
  have hp2 := partFunc_mem_PFuncs.mp h2
  have hp3 := partFunc_mem_PFuncs.mp h3
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fadd_isFunction _ _) ?_ ?_
  · rw [VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom]
    exact XBOOLE_1.th16
  · intro c hc
    have hc12 : c ∈ RELAT_1.dom (VALUED_1.fadd F1 F2) := by
      rw [VALUED_1.def1_dom] at hc; exact (XBOOLE_0.def4 _ _ _).mp hc |>.1
    have hc23 : c ∈ RELAT_1.dom (VALUED_1.fadd F2 F3) := by
      rw [VALUED_1.def1_dom, VALUED_1.def1_dom] at hc
      rw [VALUED_1.def1_dom]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp hc).1).2,
        ((XBOOLE_0.def4 _ _ _).mp hc).2⟩
    have hcR : c ∈ RELAT_1.dom (VALUED_1.fadd F1 (VALUED_1.fadd F2 F3)) := by
      rw [VALUED_1.def1_dom, VALUED_1.def1_dom] at hc
      rw [VALUED_1.def1_dom]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp hc).1).1, hc23⟩
    rw [VALUED_1.def1_apply hc, VALUED_1.def1_apply hc12,
        VALUED_1.def1_apply hcR, VALUED_1.def1_apply hc23]
    exact (XCMPLX_1.th1 (XREAL_0.real_isComplex (partFunc_apply_isReal hp1))
      (XREAL_0.real_isComplex (partFunc_apply_isReal hp2))
      (XREAL_0.real_isComplex (partFunc_apply_isReal hp3))).symm

private theorem pfuncs_isElement_iff {D F : TarskiSet.{u}} :
    SUBSET_1.isElement F (PARTFUN1.PFuncs D NUMBERS.REAL) ↔ F ∈ PARTFUN1.PFuncs D NUMBERS.REAL := by
  have hne : ¬ XBOOLE_0.isEmpty (PARTFUN1.PFuncs D NUMBERS.REAL) :=
    fun h => pfuncs_ne_empty D NUMBERS.REAL (XBOOLE_0.empty_eq h)
  rw [SUBSET_1.def1]
  exact ⟨fun h => (h.resolve_left (fun ⟨he, _⟩ => hne he)).2, fun h => Or.inr ⟨hne, h⟩⟩

/-- RFUNCT_3:14 (Th14): addpfunc(D) is commutative. -/
theorem th14 {D : TarskiSet.{u}} (_hD : D ≠ ∅) :
    BINOP_1.isCommutative (addpfunc D) (PARTFUN1.PFuncs D NUMBERS.REAL) := by
  intro F1 F2 h1 h2
  have h1' := pfuncs_isElement_iff.mp h1
  have h2' := pfuncs_isElement_iff.mp h2
  rw [def4 h1' h2', def4 h2' h1']
  exact fadd_comm h1' h2'

/-- RFUNCT_3:15 (Th15): addpfunc(D) is associative. -/
theorem th15 {D : TarskiSet.{u}} (_hD : D ≠ ∅) :
    BINOP_1.isAssociative (addpfunc D) (PARTFUN1.PFuncs D NUMBERS.REAL) := by
  intro F1 F2 F3 h1 h2 h3
  have h1' := pfuncs_isElement_iff.mp h1
  have h2' := pfuncs_isElement_iff.mp h2
  have h3' := pfuncs_isElement_iff.mp h3
  rw [def4 h1' h2', def4 (redef_fadd_mem_PFuncs h1' h2') h3',
      def4 h2' h3', def4 h1' (redef_fadd_mem_PFuncs h2' h3')]
  exact (fadd_assoc h1' h2' h3').symm

/-- RFUNCT_3:16 (Th16): D --> 0 is a unity wrt addpfunc(D). -/
theorem th16 {D : TarskiSet.{u}} (_hD : D ≠ ∅) :
    BINOP_1.is_a_unity_wrt (FUNCOP_1.mapsTo D (∅ : TarskiSet.{u}))
      (addpfunc D) (PARTFUN1.PFuncs D NUMBERS.REAL) := by
  have he : FUNCOP_1.mapsTo D (∅ : TarskiSet.{u}) ∈ PARTFUN1.PFuncs D NUMBERS.REAL :=
    redef_mapsTo_mem_PFuncs (TARSKI.subset_refl D) zero_isReal
  have he_el : SUBSET_1.isElement (FUNCOP_1.mapsTo D (∅ : TarskiSet.{u})) (PARTFUN1.PFuncs D NUMBERS.REAL) :=
    pfuncs_isElement_iff.mpr he
  have hleft : BINOP_1.is_a_left_unity_wrt (FUNCOP_1.mapsTo D (∅ : TarskiSet.{u}))
      (addpfunc D) (PARTFUN1.PFuncs D NUMBERS.REAL) := by
    intro F hF
    have hF' := pfuncs_isElement_iff.mp hF
    rw [def4 he hF']
    have hp := partFunc_mem_PFuncs.mp hF'
    refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) hp.1 ?_ ?_
    · rw [VALUED_1.def1_dom, (FUNCOP_1.th13 D ∅).1, XBOOLE_0.inter_comm]
      exact XBOOLE_1.th28 (partFunc_dom_sub hp)
    · intro c hc
      rw [VALUED_1.def1_apply hc]
      have hcD : c ∈ D := by
        rw [VALUED_1.def1_dom, (FUNCOP_1.th13 D ∅).1] at hc
        exact ((XBOOLE_0.def4 _ _ _).mp hc).1
      rw [FUNCOP_1.th7 hcD, real_zero_add (partFunc_apply_isReal hp)]
  refine ⟨hleft, fun F hF => ?_⟩
  rw [th14 _hD F _ hF he_el]
  exact hleft F hF

/-- RFUNCT_3:18 (Th18): addpfunc(D) is having_a_unity. -/
theorem th18 {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    SETWISEO.isHavingAUnity (addpfunc D) (PARTFUN1.PFuncs D NUMBERS.REAL) :=
  ⟨FUNCOP_1.mapsTo D (∅ : TarskiSet.{u}),
   pfuncs_isElement_iff.mpr (redef_mapsTo_mem_PFuncs (TARSKI.subset_refl D) zero_isReal), th16 hD⟩

/-- RFUNCT_3:17 (Th17): the_unity_wrt addpfunc(D) = D --> 0. -/
theorem th17 {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    BINOP_1.the_unity_wrt (th18 hD) =
    FUNCOP_1.mapsTo D (∅ : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement (th18 hD))
    (pfuncs_isElement_iff.mpr (redef_mapsTo_mem_PFuncs (TARSKI.subset_refl D) zero_isReal))
    (BINOP_1.def8 (th18 hD)) (th16 hD)

/-- RFUNCT_3:def 5 (Def5): Sum(f) = addpfunc(D) $ f for f : FinSequence of PFuncs(D, REAL). -/
noncomputable def SumPFunc (D f : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp (PARTFUN1.PFuncs D NUMBERS.REAL) (addpfunc D) f

theorem SumPFunc_mem {D f : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f) :
    SumPFunc D f ∈ PARTFUN1.PFuncs D NUMBERS.REAL :=
  FINSOP_1.foldOp_mem (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D)
    hf (Or.inl (th18 hD))

/-- RFUNCT_3:19 (Th19): Sum(<*> PFuncs(D, REAL)) = D --> 0. -/
theorem th19 {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    SumPFunc D (∅ : TarskiSet.{u}) = FUNCOP_1.mapsTo D (∅ : TarskiSet.{u}) := by
  unfold SumPFunc
  rw [FINSOP_1.th10 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D) (th18 hD)]
  exact BINOP_1.th10 (SETWISEO.unity_isElement (th18 hD))
    (pfuncs_isElement_iff.mpr (redef_mapsTo_mem_PFuncs (TARSKI.subset_refl D) zero_isReal))
    (SETWISEO.unity_spec (th18 hD)) (th16 hD)

/-- RFUNCT_3:20 (Th20): Sum(f ^ <*G*>) = Sum(f) + G. -/
theorem th20 {D f G : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hG : G ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    SumPFunc D (FINSEQ_1.concat f (FINSEQ_1.singletonSeq G)) =
    VALUED_1.fadd (SumPFunc D f) G := by
  have hsm := SumPFunc_mem hD hf
  unfold SumPFunc at hsm ⊢
  rw [FINSOP_1.th4 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D)
        hf hG (Or.inl (th18 hD)),
      def4 hsm hG]

/-- RFUNCT_3:21 (Th21): Sum(f1 ^ f2) = Sum(f1) + Sum(f2). -/
theorem th21 {D f1 f2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf1 : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f1)
    (hf2 : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f2) :
    SumPFunc D (FINSEQ_1.concat f1 f2) =
    VALUED_1.fadd (SumPFunc D f1) (SumPFunc D f2) := by
  have hsm1 := SumPFunc_mem hD hf1
  have hsm2 := SumPFunc_mem hD hf2
  unfold SumPFunc at hsm1 hsm2 ⊢
  rw [FINSOP_1.th5 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D)
        hf1 hf2 (th15 hD) (Or.inl (th18 hD)),
      def4 hsm1 hsm2]

/-- RFUNCT_3:22: Sum(<*G*> ^ f) = G + Sum(f). -/
theorem th22 {D f G : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hG : G ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    SumPFunc D (FINSEQ_1.concat (FINSEQ_1.singletonSeq G) f) =
    VALUED_1.fadd G (SumPFunc D f) := by
  have hsm := SumPFunc_mem hD hf
  unfold SumPFunc at hsm ⊢
  rw [FINSOP_1.th6 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D)
        hf hG (th15 hD) (Or.inl (th18 hD)),
      def4 hG hsm]

/-- RFUNCT_3:23 (Th23): Sum(<*G1, G2*>) = G1 + G2. -/
theorem th23 {D G1 G2 : TarskiSet.{u}} (_hD : D ≠ ∅)
    (h1 : G1 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) (h2 : G2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    SumPFunc D (FINSEQ_1.pairSeq G1 G2) = VALUED_1.fadd G1 G2 := by
  unfold SumPFunc
  rw [FINSOP_1.th12 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D) h1 h2, def4 h1 h2]

/-- RFUNCT_3:24: Sum(<*G1, G2, G3*>) = G1 + G2 + G3. -/
theorem th24 {D G1 G2 G3 : TarskiSet.{u}} (_hD : D ≠ ∅)
    (h1 : G1 ∈ PARTFUN1.PFuncs D NUMBERS.REAL)
    (h2 : G2 ∈ PARTFUN1.PFuncs D NUMBERS.REAL)
    (h3 : G3 ∈ PARTFUN1.PFuncs D NUMBERS.REAL) :
    SumPFunc D (FINSEQ_1.tripleSeq G1 G2 G3) = VALUED_1.fadd (VALUED_1.fadd G1 G2) G3 := by
  unfold SumPFunc
  rw [FINSOP_1.th14 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D) h1 h2 h3,
      def4 h1 h2, def4 (redef_fadd_mem_PFuncs h1 h2) h3]

/-- RFUNCT_3:25: Fiberwise equipotent FinSequences of PFuncs(D, REAL) have equal Sum. -/
theorem th25 {D f g : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hg : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) g)
    (hfg : CLASSES1.areFiberwiseEquipotent f g) :
    SumPFunc D f = SumPFunc D g := by
  have hdomEq : RELAT_1.dom f = RELAT_1.dom g := (RFINSEQ.th3 hf.1 hg.1 hfg).2
  obtain ⟨P, hPperm, hfgP⟩ := (CLASSES1.th80 hf.1.1 hg.1.1 hdomEq).mp hfg
  have hPfun : FUNCT_2.isPermutation P (RELAT_1.dom g) := hdomEq ▸ hPperm
  unfold SumPFunc
  exact (FINSOP_1.th7 (pfuncs_ne_empty D NUMBERS.REAL) (addpfunc_isBinOp D)
    hg hf (th14 hD) (th15 hD) (Or.inl (th18 hD)) hPfun hfgP).symm

/-- RFUNCT_3:def 6 (Def6): CHI(f, D) : FinSequence of PFuncs(D, REAL). -/
noncomputable def CHI (f D : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun n => FUNCT_3.chi (FUNCT_1.apply f n) D)

theorem CHI_spec {D f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) (CHI f D) ∧
    FINSEQ_1.len (CHI f D) = FINSEQ_1.len f ∧
    ∀ n, n ∈ RELAT_1.dom (CHI f D) →
      FUNCT_1.apply (CHI f D) n = FUNCT_3.chi (FUNCT_1.apply f n) D := by
  have hfun := VALUED_1.mkFun_isFunction (RELAT_1.dom f) (fun n => FUNCT_3.chi (FUNCT_1.apply f n) D)
  have hdom : RELAT_1.dom (CHI f D) = RELAT_1.dom f := VALUED_1.mkFun_dom _ _
  have hfs : FINSEQ_1.isFinSequence (CHI f D) :=
    ⟨hfun, FINSEQ_1.len f, FINSEQ_1.len_isNatural hf, by rw [hdom, (FINSEQ_1.def3 hf).symm]⟩
  have hlen : FINSEQ_1.len (CHI f D) = FINSEQ_1.len f := by
    have h1 := (FINSEQ_1.def3 hfs).symm
    rw [hdom, (FINSEQ_1.def3 hf).symm] at h1
    exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hf) h1.symm
  have hrng : RELAT_1.rng (CHI f D) ⊆ PARTFUN1.PFuncs D NUMBERS.REAL := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.mkFun_apply (hdom ▸ hn)]
    refine partFunc_mem_PFuncs.mpr (partFunc_mk (FUNCT_3.chi_isFunctionOf _ D).1.1 ?_ ?_)
    · rw [funcOf_dom (nonempty_of_mem ((TARSKI.def2 ∅ FUNCT_3.one ∅).mpr (Or.inl rfl))) (FUNCT_3.chi_isFunctionOf _ D)]
    · intro z hz
      have h01 := funcOf_rng_sub (FUNCT_3.chi_isFunctionOf (FUNCT_1.apply f n) D) z hz
      rcases (TARSKI.def2 ∅ FUNCT_3.one z).mp h01 with h | h
      · rw [h]; exact zero_isReal
      · rw [h]; exact one_isReal
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => VALUED_1.mkFun_apply (hdom ▸ hn)⟩

/-- RFUNCT_3:def 7 (Def7): R (#) f : FinSequence of PFuncs(D, REAL). -/
noncomputable def smulFinSeq (R f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (FINSEQ_1.Seg (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)))
    (fun n => VALUED_1.smul (FUNCT_1.apply R n) (FUNCT_1.apply f n))

theorem smulFinSeq_spec {D f R : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) (smulFinSeq R f) ∧
    FINSEQ_1.len (smulFinSeq R f) = XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f) ∧
    ∀ n, n ∈ RELAT_1.dom (smulFinSeq R f) →
      FUNCT_1.apply (smulFinSeq R f) n = VALUED_1.smul (FUNCT_1.apply R n) (FUNCT_1.apply f n) := by
  have hmNat : ORDINAL1.isNatural (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)) := by
    unfold XXREAL_0.min
    by_cases h : FINSEQ_1.len R ≤ᵉ FINSEQ_1.len f
    · rw [ite_eq_left h]; exact FINSEQ_1.len_isNatural hR.1
    · rw [ite_eq_right h]; exact FINSEQ_1.len_isNatural hf.1
  have hfun := VALUED_1.mkFun_isFunction (FINSEQ_1.Seg (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)))
    (fun n => VALUED_1.smul (FUNCT_1.apply R n) (FUNCT_1.apply f n))
  have hdom : RELAT_1.dom (smulFinSeq R f) = FINSEQ_1.Seg (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)) :=
    VALUED_1.mkFun_dom _ _
  have hfs : FINSEQ_1.isFinSequence (smulFinSeq R f) := ⟨hfun, _, hmNat, hdom⟩
  have hlen : FINSEQ_1.len (smulFinSeq R f) = XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f) :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hmNat (((FINSEQ_1.def3 hfs).symm).symm.trans hdom)
  have hleR : XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f) ≤ᵉ FINSEQ_1.len R := by
    unfold XXREAL_0.min
    by_cases h : FINSEQ_1.len R ≤ᵉ FINSEQ_1.len f
    · rw [ite_eq_left h]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hR.1))))
    · rw [ite_eq_right h]
      rcases XXREAL_0.le_connected
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hR.1))))
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hf.1)))) with h1 | h2
      · exact absurd h1 h
      · exact h2
  have hlef : XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f) ≤ᵉ FINSEQ_1.len f := by
    unfold XXREAL_0.min
    by_cases h : FINSEQ_1.len R ≤ᵉ FINSEQ_1.len f
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hf.1))))
  have hrng : RELAT_1.rng (smulFinSeq R f) ⊆ PARTFUN1.PFuncs D NUMBERS.REAL := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    have hnSeg : n ∈ FINSEQ_1.Seg (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)) := hdom ▸ hn
    rw [VALUED_1.mkFun_apply hnSeg]
    have hnR : n ∈ RELAT_1.dom R := by
      rw [(FINSEQ_1.def3 hR.1).symm]; exact (FINSEQ_1.th5 hmNat (FINSEQ_1.len_isNatural hR.1)).mp hleR n hnSeg
    have hnf : n ∈ RELAT_1.dom f := by
      rw [(FINSEQ_1.def3 hf.1).symm]; exact (FINSEQ_1.th5 hmNat (FINSEQ_1.len_isNatural hf.1)).mp hlef n hnSeg
    exact redef_smul_mem_PFuncs (finseqOf_apply_mem hf hnf) (finseqOf_apply_mem hR hnR)
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => VALUED_1.mkFun_apply (hdom ▸ hn)⟩

/-- RFUNCT_3:def 8 (Def8): f # d : FinSequence of REAL with (f # d).n = (f.n).d. -/
noncomputable def evalAt (f d : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun n => FUNCT_1.apply (FUNCT_1.apply f n) d)

theorem evalAt_spec {D f d : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (evalAt f d) ∧
    FINSEQ_1.len (evalAt f d) = FINSEQ_1.len f ∧
    ∀ n, n ∈ RELAT_1.dom (evalAt f d) →
      FUNCT_1.apply (evalAt f d) n = FUNCT_1.apply (FUNCT_1.apply f n) d := by
  have hfun := VALUED_1.mkFun_isFunction (RELAT_1.dom f) (fun n => FUNCT_1.apply (FUNCT_1.apply f n) d)
  have hdom : RELAT_1.dom (evalAt f d) = RELAT_1.dom f := VALUED_1.mkFun_dom _ _
  have hfs : FINSEQ_1.isFinSequence (evalAt f d) :=
    ⟨hfun, FINSEQ_1.len f, FINSEQ_1.len_isNatural hf.1, by rw [hdom, (FINSEQ_1.def3 hf.1).symm]⟩
  have hlen : FINSEQ_1.len (evalAt f d) = FINSEQ_1.len f :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hf.1)
      (((FINSEQ_1.def3 hfs).symm).symm.trans (hdom.trans ((FINSEQ_1.def3 hf.1).symm)))
  have hrng : RELAT_1.rng (evalAt f d) ⊆ NUMBERS.REAL := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.mkFun_apply (hdom ▸ hn)]
    exact partFunc_apply_isReal (partFunc_mem_PFuncs.mp (finseqOf_apply_mem hf (hdom ▸ hn)))
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => VALUED_1.mkFun_apply (hdom ▸ hn)⟩

/-- RFUNCT_3:def 9 (Def9): d is_common_for_dom f. -/
def isCommonForDom (f d : TarskiSet.{u}) : Prop :=
  ∀ n, n ∈ RELAT_1.dom f → d ∈ RELAT_1.dom (FUNCT_1.apply f n)

theorem def9 (f d : TarskiSet.{u}) :
    isCommonForDom f d ↔ ∀ n, n ∈ RELAT_1.dom f → d ∈ RELAT_1.dom (FUNCT_1.apply f n) := Iff.rfl

/-- RFUNCT_3:26 (Th26): d is_common_for_dom f ∧ n ≠ 0 → d is_common_for_dom (f | Seg n). -/
theorem th26 {D C f d n : TarskiSet.{u}} (_hD : D ≠ ∅) (_hC : C ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D C) f)
    (hcom : isCommonForDom f d) (_hn : ORDINAL1.isNatural n) (_hn0 : n ≠ ∅) :
    isCommonForDom (RELAT_1.restrict f (FINSEQ_1.Seg n)) d := by
  intro k hk
  have hkf : k ∈ RELAT_1.dom f ∧ k ∈ FINSEQ_1.Seg n := by
    rw [RELAT_1.th61] at hk
    exact (XBOOLE_0.def4 _ _ _).mp hk
  rw [FUNCT_1.th49 hf.1.1.2 hkf.2]
  exact hcom k hkf.1

/-- RFUNCT_3:27: d is_common_for_dom f → d is_common_for_dom (f /^ n). -/
theorem th27 {D C f d n : TarskiSet.{u}} (_hD : D ≠ ∅) (_hC : C ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D C) f)
    (hcom : isCommonForDom f d) (hn : ORDINAL1.isNatural n) :
    isCommonForDom (RFINSEQ.drop f n) d := by
  intro k hk
  have hfs := RFINSEQ.drop_isFinSequence f n
  by_cases hle : n ≤ᵉ FINSEQ_1.len f
  · obtain ⟨hlen, happ⟩ := RFINSEQ.def1_pos hf.1 hn hle
    rw [happ k hk]
    have hlf := FINSEQ_1.len_isNatural hf.1
    have hld := FINSEQ_1.len_isNatural hfs
    rw [← FINSEQ_1.def3 hfs] at hk
    have hkN : ORDINAL1.isNatural k := seg_mem_isNatural hk
    have ⟨h1k, hklen⟩ := (FINSEQ_1.th1 hkN).mp hk
    rw [hlen] at hklen
    have hknN := NAT_1.add_isNatural hkN hn
    have h1kn : FUNCT_3.one ≤ᵉ k +ᶜ n :=
      XXREAL_0.th2 one_isExtReal (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hkN)))
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hknN)))
        h1k (NAT_1.th11 hkN hn)
    have hkn_le : k +ᶜ n ≤ᵉ FINSEQ_1.len f := by
      have hkR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hkN)
      have hnR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hn)
      have hlfR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)
      have h1 := XREAL_1.th7 hkR (XREAL_0.sub_isReal hlfR hnR) hnR hnR hklen (XXREAL_0.le_refl (XREAL_0.real_isExtReal hnR))
      rw [← XCMPLX_1.th27 (XREAL_0.real_isComplex hlfR) (XREAL_0.real_isComplex hnR)] at h1
      exact h1
    exact hcom (k +ᶜ n) ((FINSEQ_1.def3 hf.1) ▸ (FINSEQ_1.th1 hknN).mpr ⟨h1kn, hkn_le⟩)
  · have hlt : FINSEQ_1.len f <ᵉ n := by
      have hlf := FINSEQ_1.len_isNatural hf.1
      rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)))
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hn))) with h | h
      · exact ⟨h, fun heq => hle (heq.symm ▸ XXREAL_0.le_refl (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hn))))⟩
      · exact absurd h hle
    rw [RFINSEQ.drop_eq_empty_of_lt hf.1 hn hlt, RELAT_1.th38.1] at hk
    exact absurd hk (not_mem_empty k)

/-- RFUNCT_3:28 (Th28): len f ≠ 0 → (d is_common_for_dom f ↔ d ∈ dom Sum(f)). -/
theorem th28 {D d f : TarskiSet.{u}} (hD : D ≠ ∅) (hd : d ∈ D)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hlen : FINSEQ_1.len f ≠ ∅) :
    isCommonForDom f d ↔ d ∈ RELAT_1.dom (SumPFunc D f) := by
  have key : ∀ n, ORDINAL1.isNatural n →
      ∀ g, FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) g →
        FINSEQ_1.len g = n → n ≠ ∅ →
        (isCommonForDom g d ↔ d ∈ RELAT_1.dom (SumPFunc D g)) := by
    refine NAT_1.sch_NatInd (fun n =>
      ∀ g, FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) g →
        FINSEQ_1.len g = n → n ≠ ∅ →
        (isCommonForDom g d ↔ d ∈ RELAT_1.dom (SumPFunc D g))) ?_ ?_
    · intro _ _ _ h0; exact absurd rfl h0
    · intro k hk ih g hg hgl _
      obtain ⟨g', G, hg', hG, hcat⟩ := FINSEQ_2.th19 hg (hgl.symm ▸ succ_ne_zero hk)
      rw [hcat, th20 hD hg' hG, VALUED_1.def1_dom]
      have hg'len : FINSEQ_1.len g' = k := by
        have h1 := FINSEQ_1.th22 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G)
        rw [← hcat, hgl, FINSEQ_1.len_singletonSeq G] at h1
        exact (XCMPLX_1.th2
          (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hk)))
          (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hg'.1))))
          one_isComplex h1).symm
      by_cases hk0 : k = ∅
      · have hg'0 : g' = ∅ := (finseq_len_zero_iff hg'.1).mp (hg'len.trans hk0)
        rw [hg'0, th19 hD, (FUNCOP_1.th13 D ∅).1, XBOOLE_0.def4]
        constructor
        · intro hcom
          refine ⟨hd, ?_⟩
          have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat ∅ (FINSEQ_1.singletonSeq G)) := by
            rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence G)).2, (FINSEQ_1.def8 G).1, FINSEQ_1.th2.1]
            exact (TARSKI.def1 _ _).mpr rfl
          have h := hcom FUNCT_3.one h1dom
          rwa [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence G)).2, (FINSEQ_1.def8 G).2] at h
        · rintro ⟨_, hdG⟩ m hm
          rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence G)).2] at hm ⊢
          rw [(FINSEQ_1.def8 G).1, FINSEQ_1.th2.1] at hm
          rw [(TARSKI.def1 FUNCT_3.one m).mp hm, (FINSEQ_1.def8 G).2]
          exact hdG
      · rw [XBOOLE_0.def4, ← ih g' hg' hg'len hk0]
        constructor
        · intro hcom
          refine ⟨fun m hm => ?_, ?_⟩
          · have hmcat : m ∈ RELAT_1.dom (FINSEQ_1.concat g' (FINSEQ_1.singletonSeq G)) :=
              FINSEQ_1.th26 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G) m hm
            have h := hcom m hmcat
            rwa [(FINSEQ_1.def7 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G)).2.1 m hm] at h
          · have hk1 : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom (FINSEQ_1.concat g' (FINSEQ_1.singletonSeq G)) := by
              rw [← hcat, (FINSEQ_1.def3 hg.1).symm, hgl]
              exact (FINSEQ_1.th3 (NAT_1.add_isNatural hk one_isNatural)).resolve_left (succ_ne_zero hk)
            have h := hcom _ hk1
            rwa [← hg'len, FINSEQ_1.th42 hg'.1 G] at h
        · rintro ⟨hcom', hdG⟩ m hm
          by_cases hm' : m ∈ RELAT_1.dom g'
          · rw [(FINSEQ_1.def7 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G)).2.1 m hm']
            exact hcom' m hm'
          · have hm_eq : m = FINSEQ_1.len g' +ᶜ FUNCT_3.one := by
              rw [← hcat, (FINSEQ_1.def3 hg.1).symm, hgl] at hm
              rw [(FINSEQ_1.def3 hg'.1).symm, hg'len] at hm'
              have hmnat := seg_mem_isNatural hm
              have ⟨h1m, hmk1⟩ := (FINSEQ_1.th1 hmnat).mp hm
              rw [hg'len]
              exact Classical.byContradiction fun hne => by
                have hmk : m ≤ᵉ k := (NAT_1.th13 hmnat hk).mp ⟨hmk1, hne⟩
                exact hm' ((FINSEQ_1.th1 hmnat).mpr ⟨h1m, hmk⟩)
            rw [hm_eq, FINSEQ_1.th42 hg'.1 G]
            exact hdG
  exact key (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hf.1) f hf rfl hlen

/-- RFUNCT_3:29 (Th29): (f | Seg n) # d = (f # d) | Seg n. -/
theorem th29 {D f d n : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (_hn : ORDINAL1.isNatural n) :
    evalAt (RELAT_1.restrict f (FINSEQ_1.Seg n)) d =
    RELAT_1.restrict (evalAt f d) (FINSEQ_1.Seg n) := by
  have h1 := VALUED_1.mkFun_isFunction (RELAT_1.dom (RELAT_1.restrict f (FINSEQ_1.Seg n)))
    (fun k => FUNCT_1.apply (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg n)) k) d)
  have h2 : FUNCT_1.isFunction (RELAT_1.restrict (evalAt f d) (FINSEQ_1.Seg n)) :=
    FUNCT_1.restrict_isFunction (VALUED_1.mkFun_isFunction (RELAT_1.dom f)
      (fun k => FUNCT_1.apply (FUNCT_1.apply f k) d))
  refine FUNCT_1.th2 h1 h2 ?_ ?_
  · rw [evalAt, VALUED_1.mkFun_dom, RELAT_1.th61, RELAT_1.th61, evalAt, VALUED_1.mkFun_dom]
  · intro k hk
    rw [evalAt, VALUED_1.mkFun_dom, RELAT_1.th61] at hk
    obtain ⟨hkf, hkSeg⟩ := (XBOOLE_0.def4 _ _ _).mp hk
    rw [evalAt, VALUED_1.mkFun_apply (by rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hkf, hkSeg⟩),
        FUNCT_1.th49 hf.1.1.2 hkSeg,
        FUNCT_1.th49 (evalAt_spec hf).1.1.1.2 hkSeg,
        evalAt, VALUED_1.mkFun_apply hkf]

/-- RFUNCT_3:30 (Th30): d is_common_for_dom CHI(f, D). -/
theorem th30 {D f d : TarskiSet.{u}} (hd : d ∈ D) (hf : FINSEQ_1.isFinSequence f) :
    isCommonForDom (CHI f D) d := by
  obtain ⟨_, _, happ⟩ := CHI_spec (D := D) hf
  intro n hn
  rw [happ n hn, funcOf_dom (nonempty_of_mem ((TARSKI.def2 ∅ FUNCT_3.one ∅).mpr (Or.inl rfl))) (FUNCT_3.chi_isFunctionOf _ D)]
  exact hd

/-- RFUNCT_3:31 (Th31): d is_common_for_dom f → d is_common_for_dom (R (#) f). -/
theorem th31 {D d f R : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hcom : isCommonForDom f d) :
    isCommonForDom (smulFinSeq R f) d := by
  obtain ⟨_, hlen, happ⟩ := smulFinSeq_spec hf hR
  intro n hn
  rw [happ n hn, VALUED_1.def5_dom]
  have hnSeg : n ∈ FINSEQ_1.Seg (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)) := by
    rwa [smulFinSeq, VALUED_1.mkFun_dom] at hn
  have hmNat : ORDINAL1.isNatural (XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f)) := by
    rw [← hlen]; exact FINSEQ_1.len_isNatural (smulFinSeq_spec hf hR).1.1
  have hlef : XXREAL_0.min (FINSEQ_1.len R) (FINSEQ_1.len f) ≤ᵉ FINSEQ_1.len f := by
    unfold XXREAL_0.min
    by_cases h : FINSEQ_1.len R ≤ᵉ FINSEQ_1.len f
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hf.1))))
  exact hcom n (by rw [(FINSEQ_1.def3 hf.1).symm]; exact (FINSEQ_1.th5 hmNat (FINSEQ_1.len_isNatural hf.1)).mp hlef n hnSeg)

/-- RFUNCT_3:32: d is_common_for_dom (R (#) CHI(f, D)). -/
theorem th32 {D f R d : TarskiSet.{u}} (hd : d ∈ D)
    (hf : FINSEQ_1.isFinSequence f) (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    isCommonForDom (smulFinSeq R (CHI f D)) d :=
  th31 (CHI_spec hf).1 hR (th30 hd hf)

/-- RFUNCT_3:33: d is_common_for_dom f → (Sum(f)).d = Sum(f # d). -/
theorem th33 {D d f : TarskiSet.{u}} (hD : D ≠ ∅) (hd : d ∈ D)
    (hf : FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) f)
    (hcom : isCommonForDom f d) :
    FUNCT_1.apply (SumPFunc D f) d = RVSUM_1.Sum (evalAt f d) := by
  have key : ∀ n, ORDINAL1.isNatural n →
      ∀ g, FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) g →
        FINSEQ_1.len g = n → isCommonForDom g d →
        FUNCT_1.apply (SumPFunc D g) d = RVSUM_1.Sum (evalAt g d) := by
    refine NAT_1.sch_NatInd (fun n =>
      ∀ g, FINSEQ_1.isFinSequenceOf (PARTFUN1.PFuncs D NUMBERS.REAL) g →
        FINSEQ_1.len g = n → isCommonForDom g d →
        FUNCT_1.apply (SumPFunc D g) d = RVSUM_1.Sum (evalAt g d)) ?_ ?_
    · intro g hg hgl _
      have hg0 : g = ∅ := (finseq_len_zero_iff hg.1).mp hgl
      rw [hg0, th19 hD, FUNCOP_1.th7 hd]
      have hev0 : evalAt (∅ : TarskiSet.{u}) d = ∅ := by
        have ⟨hfs, hlen, _⟩ := evalAt_spec (D := D) (d := d) (hg0 ▸ hg)
        exact (finseq_len_zero_iff hfs.1).mp (hlen.trans FINSEQ_1.len_empty)
      rw [hev0, RVSUM_1.th72]
    · intro k hk ih g hg hgl hcomg
      obtain ⟨g', G, hg', hG, hcat⟩ := FINSEQ_2.th19 hg (hgl.symm ▸ succ_ne_zero hk)
      have hg'len : FINSEQ_1.len g' = k := by
        have h1 := FINSEQ_1.th22 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G)
        rw [← hcat, hgl, FINSEQ_1.len_singletonSeq G] at h1
        exact (XCMPLX_1.th2
          (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hk)))
          (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hg'.1))))
          one_isComplex h1).symm
      have hcom' : isCommonForDom g' d := by
        intro m hm
        have hmcat : m ∈ RELAT_1.dom g := hcat ▸ FINSEQ_1.th26 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G) m hm
        have h := hcomg m hmcat
        rwa [hcat, (FINSEQ_1.def7 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G)).2.1 m hm] at h
      have hdG : d ∈ RELAT_1.dom G := by
        have hk1 : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom g := by
          rw [(FINSEQ_1.def3 hg.1).symm, hgl]
          exact (FINSEQ_1.th3 (NAT_1.add_isNatural hk one_isNatural)).resolve_left (succ_ne_zero hk)
        have h := hcomg _ hk1
        rwa [hcat, ← hg'len, FINSEQ_1.th42 hg'.1 G] at h
      have hdSum : d ∈ RELAT_1.dom (SumPFunc D g') := by
        by_cases hk0 : k = ∅
        · have hg'0 : g' = ∅ := (finseq_len_zero_iff hg'.1).mp (hg'len.trans hk0)
          rw [hg'0, th19 hD, (FUNCOP_1.th13 D ∅).1]; exact hd
        · exact (th28 hD hd hg' (hg'len ▸ hk0)).mp hcom'
      have hev_cat : evalAt g d = FINSEQ_1.concat (evalAt g' d) (FINSEQ_1.singletonSeq (FUNCT_1.apply G d)) := by
        obtain ⟨hev, hevlen, hevapp⟩ := evalAt_spec (d := d) hg
        obtain ⟨hev', hev'len, hev'app⟩ := evalAt_spec (d := d) hg'
        have hcat_fs := FINSEQ_1.concat_isFinSequence hev'.1 (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply G d))
        refine FINSEQ_1.th14 hev.1 hcat_fs ?_ ?_
        · rw [FINSEQ_1.th22 hev'.1 (FINSEQ_1.singletonSeq_isFinSequence _), hevlen, hev'len,
              FINSEQ_1.len_singletonSeq, hcat, FINSEQ_1.th22 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq]
        · intro m hmN h1m hmlen
          have hmdom : m ∈ RELAT_1.dom (evalAt g d) := by
            rw [← FINSEQ_1.def3 hev.1]; exact (FINSEQ_1.th1 hmN).mpr ⟨h1m, hmlen⟩
          rw [hevapp m hmdom]
          have hmg : m ∈ RELAT_1.dom g := by rwa [evalAt, VALUED_1.mkFun_dom] at hmdom
          by_cases hm' : m ∈ RELAT_1.dom g'
          · have hmev' : m ∈ RELAT_1.dom (evalAt g' d) := by rwa [evalAt, VALUED_1.mkFun_dom]
            rw [hcat, (FINSEQ_1.def7 hg'.1 (FINSEQ_1.singletonSeq_isFinSequence G)).2.1 m hm',
                (FINSEQ_1.def7 hev'.1 (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 m hmev',
                hev'app m hmev']
          · have hm_eq : m = FINSEQ_1.len g' +ᶜ FUNCT_3.one := by
              rw [(FINSEQ_1.def3 hg.1).symm, hgl] at hmg
              rw [(FINSEQ_1.def3 hg'.1).symm, hg'len] at hm'
              have hmnat := seg_mem_isNatural hmg
              have ⟨h1m, hmk1⟩ := (FINSEQ_1.th1 hmnat).mp hmg
              rw [hg'len]
              exact Classical.byContradiction fun hne =>
                hm' ((FINSEQ_1.th1 hmnat).mpr ⟨h1m, (NAT_1.th13 hmnat hk).mp ⟨hmk1, hne⟩⟩)
            rw [hcat, hm_eq, FINSEQ_1.th42 hg'.1 G, ← hev'len, FINSEQ_1.th42 hev'.1]
      rw [hcat, th20 hD hg' hG,
          VALUED_1.def1_apply (by rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hdSum, hdG⟩),
          ih g' hg' hg'len hcom', ← hcat, hev_cat,
          RVSUM_1.th74 (evalAt_spec hg').1 (partFunc_apply_isReal (partFunc_mem_PFuncs.mp hG))]
  exact key (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hf.1) f hf rfl hcom

-- ============================================================================
-- Section 3: Def10–Def11 (max+(F), max-(F)), Registration, and Theorems 34–51
-- ============================================================================

/-- RFUNCT_3:def 10 (Def10): max+(F) for F : PartFunc of D, REAL. -/
noncomputable def maxPosF (F : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom F) (fun d => maxPos (FUNCT_1.apply F d))

/-- RFUNCT_3:def 11 (Def11): max-(F) for F : PartFunc of D, REAL. -/
noncomputable def maxNegF (F : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom F) (fun d => maxNeg (FUNCT_1.apply F d))

theorem maxPosF_isPartFunc {D F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    PARTFUN1.isPartFunc (maxPosF F) D NUMBERS.REAL := by
  unfold maxPosF
  refine partFunc_mk (VALUED_1.mkFun_isFunction _ _) ?_ ?_
  · rw [VALUED_1.mkFun_dom]; exact partFunc_dom_sub hF
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
    rw [VALUED_1.mkFun_dom] at hx
    rw [VALUED_1.mkFun_apply hx]
    exact maxPos_isReal (partFunc_apply_isReal hF)

theorem maxNegF_isPartFunc {D F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    PARTFUN1.isPartFunc (maxNegF F) D NUMBERS.REAL := by
  unfold maxNegF
  refine partFunc_mk (VALUED_1.mkFun_isFunction _ _) ?_ ?_
  · rw [VALUED_1.mkFun_dom]; exact partFunc_dom_sub hF
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
    rw [VALUED_1.mkFun_dom] at hx
    rw [VALUED_1.mkFun_apply hx]
    exact maxNeg_isReal (partFunc_apply_isReal hF)

theorem maxPosF_isFunction (F : TarskiSet.{u}) : FUNCT_1.isFunction (maxPosF F) :=
  VALUED_1.mkFun_isFunction _ _

theorem maxNegF_isFunction (F : TarskiSet.{u}) : FUNCT_1.isFunction (maxNegF F) :=
  VALUED_1.mkFun_isFunction _ _

theorem def10_dom (F : TarskiSet.{u}) : RELAT_1.dom (maxPosF F) = RELAT_1.dom F :=
  VALUED_1.mkFun_dom _ _

theorem def10_apply {F d : TarskiSet.{u}} (hd : d ∈ RELAT_1.dom F) :
    FUNCT_1.apply (maxPosF F) d = maxPos (FUNCT_1.apply F d) :=
  VALUED_1.mkFun_apply hd

theorem def11_dom (F : TarskiSet.{u}) : RELAT_1.dom (maxNegF F) = RELAT_1.dom F :=
  VALUED_1.mkFun_dom _ _

theorem def11_apply {F d : TarskiSet.{u}} (hd : d ∈ RELAT_1.dom F) :
    FUNCT_1.apply (maxNegF F) d = maxNeg (FUNCT_1.apply F d) :=
  VALUED_1.mkFun_apply hd

/-- RFUNCT_3:34: F = max+(F) - max-(F), abs(F) = max+(F) + max-(F), 2(#)max+(F) = F + abs(F). -/
theorem th34 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    F = VALUED_1.fsub (maxPosF F) (maxNegF F) ∧
    VALUED_1.fabs F = VALUED_1.fadd (maxPosF F) (maxNegF F) ∧
    VALUED_1.smul RVSUM_1.two (maxPosF F) = VALUED_1.fadd F (VALUED_1.fabs F) := by
  have hmp := maxPosF_isPartFunc hF
  have hmn := maxNegF_isPartFunc hF
  refine ⟨?_, ?_, ?_⟩
  · refine FUNCT_1.th2 hF.1 (VALUED_1.fsub_isFunction _ _) ?_ ?_
    · rw [VALUED_1.th12, def10_dom, def11_dom, inter_self]
    · intro x hx
      have hxs : x ∈ RELAT_1.dom (VALUED_1.fsub (maxPosF F) (maxNegF F)) := by
        rw [VALUED_1.th12, def10_dom, def11_dom, inter_self]; exact hx
      rw [VALUED_1.th13 hmn.1 (partFunc_isComplexValued hmn) hxs,
          def10_apply hx, def11_apply hx]
      exact th1 (partFunc_apply_isReal hF)
  · refine FUNCT_1.th2 (VALUED_1.fabs_isFunction F) (VALUED_1.fadd_isFunction _ _) ?_ ?_
    · rw [VALUED_1.def11_dom, VALUED_1.def1_dom, def10_dom, def11_dom, inter_self]
    · intro x hx
      rw [VALUED_1.def11_dom] at hx
      have hxa : x ∈ RELAT_1.dom (VALUED_1.fadd (maxPosF F) (maxNegF F)) := by
        rw [VALUED_1.def1_dom, def10_dom, def11_dom, inter_self]; exact hx
      rw [VALUED_1.th18 F x, VALUED_1.def1_apply hxa, def10_apply hx, def11_apply hx]
      exact th2 (partFunc_apply_isReal hF)
  · refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fadd_isFunction _ _) ?_ ?_
    · rw [VALUED_1.def5_dom, def10_dom, VALUED_1.def1_dom, VALUED_1.def11_dom, inter_self]
    · intro x hx
      rw [VALUED_1.def5_dom, def10_dom] at hx
      have hxa : x ∈ RELAT_1.dom (VALUED_1.fadd F (VALUED_1.fabs F)) := by
        rw [VALUED_1.def1_dom, VALUED_1.def11_dom, inter_self]; exact hx
      rw [VALUED_1.th6 two_isComplex x, def10_apply hx, VALUED_1.def1_apply hxa, VALUED_1.th18 F x]
      exact th3 (partFunc_apply_isReal hF)

/-- RFUNCT_3:35 (Th35): 0 < r → F"{r} = max+(F)"{r}. -/
theorem th35 {D F r : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    RELAT_1.invimage F (TARSKI.singleton r) =
    RELAT_1.invimage (maxPosF F) (TARSKI.singleton r) := by
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff hF.1, preimage_singleton_iff (maxPosF_isFunction F), def10_dom]
  constructor
  · rintro ⟨hx, hFx⟩
    exact ⟨hx, by rw [def10_apply hx, hFx, maxPos_of_nonneg hr hr0.1]⟩
  · rintro ⟨hx, hmx⟩
    rw [def10_apply hx] at hmx
    refine ⟨hx, ?_⟩
    rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal (partFunc_apply_isReal hF (x := x))) with hge | hle
    · rwa [maxPos_of_nonneg (partFunc_apply_isReal hF) hge] at hmx
    · rw [maxPos_of_nonpos (partFunc_apply_isReal hF) hle] at hmx; exact absurd hmx hr0.2

/-- RFUNCT_3:36 (Th36): F"(left_closed_halfline 0) = max+(F)"{0}. -/
theorem th36 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    RELAT_1.invimage F (LIMFUNC1.left_closed_halfline (∅ : TarskiSet.{u})) =
    RELAT_1.invimage (maxPosF F) (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  apply eq_of_mem; intro x
  rw [FUNCT_1.def7 hF.1.2, preimage_singleton_iff (maxPosF_isFunction F), def10_dom]
  have hFxR : XREAL_0.isReal (FUNCT_1.apply F x) := partFunc_apply_isReal hF
  constructor
  · rintro ⟨hx, hmem⟩
    have hle : FUNCT_1.apply F x ≤ᵉ (∅ : TarskiSet.{u}) :=
      (LIMFUNC1.mem_left_closed_halfline zero_isReal).mp hmem |>.2
    exact ⟨hx, by rw [def10_apply hx, maxPos_of_nonpos hFxR hle]⟩
  · rintro ⟨hx, hmx⟩
    rw [def10_apply hx] at hmx
    refine ⟨hx, (LIMFUNC1.mem_left_closed_halfline zero_isReal).mpr ⟨hFxR, ?_⟩⟩
    rw [← hmx]; exact le_maxPos hFxR

/-- RFUNCT_3:37 (Th37): 0 ≤ (max+ F).d. -/
theorem th37 {D F d : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (maxPosF F) d := by
  by_cases hd : d ∈ RELAT_1.dom F
  · rw [def10_apply hd]; exact maxPos_nonneg (partFunc_apply_isReal hF)
  · rw [(FUNCT_1.def2).2 (def10_dom F ▸ hd)]; exact XXREAL_0.le_refl zero_isExtReal

/-- RFUNCT_3:38 (Th38): 0 < r → F"{-r} = max-(F)"{r}. -/
theorem th38 {D F r : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    RELAT_1.invimage F (TARSKI.singleton (-ᶜ r)) =
    RELAT_1.invimage (maxNegF F) (TARSKI.singleton r) := by
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff hF.1, preimage_singleton_iff (maxNegF_isFunction F), def11_dom]
  have hFxR : XREAL_0.isReal (FUNCT_1.apply F x) := partFunc_apply_isReal hF
  constructor
  · rintro ⟨hx, hFx⟩
    refine ⟨hx, ?_⟩
    rw [def11_apply hx, hFx, show maxNeg (-ᶜ r) = maxPos (-ᶜ (-ᶜ r)) from rfl, real_neg_neg hr]
    exact maxPos_of_nonneg hr hr0.1
  · rintro ⟨hx, hmx⟩
    rw [def11_apply hx] at hmx
    refine ⟨hx, ?_⟩
    rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hFxR) with hge | hle
    · rw [maxNeg_of_nonneg hFxR hge] at hmx; exact absurd hmx hr0.2
    · rw [maxNeg_of_nonpos hFxR hle] at hmx
      rw [← hmx, real_neg_neg hFxR]

/-- RFUNCT_3:39 (Th39): F"(right_closed_halfline 0) = max-(F)"{0}. -/
theorem th39 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    RELAT_1.invimage F (LIMFUNC1.right_closed_halfline (∅ : TarskiSet.{u})) =
    RELAT_1.invimage (maxNegF F) (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  apply eq_of_mem; intro x
  rw [FUNCT_1.def7 hF.1.2, preimage_singleton_iff (maxNegF_isFunction F), def11_dom]
  have hFxR : XREAL_0.isReal (FUNCT_1.apply F x) := partFunc_apply_isReal hF
  constructor
  · rintro ⟨hx, hmem⟩
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F x :=
      (LIMFUNC1.mem_right_closed_halfline zero_isReal).mp hmem |>.2
    exact ⟨hx, by rw [def11_apply hx, maxNeg_of_nonneg hFxR hge]⟩
  · rintro ⟨hx, hmx⟩
    rw [def11_apply hx] at hmx
    refine ⟨hx, (LIMFUNC1.mem_right_closed_halfline zero_isReal).mpr ⟨hFxR, ?_⟩⟩
    have hle : (-ᶜ FUNCT_1.apply F x) ≤ᵉ (∅ : TarskiSet.{u}) := by
      rw [← hmx]; exact le_maxPos (XREAL_0.neg_isReal hFxR)
    have h := real_nonneg_of_neg_le_zero (XREAL_0.neg_isReal hFxR) hle
    rwa [real_neg_neg hFxR] at h

/-- RFUNCT_3:40 (Th40): 0 ≤ (max- F).d. -/
theorem th40 {D F d : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (maxNegF F) d := by
  by_cases hd : d ∈ RELAT_1.dom F
  · rw [def11_apply hd]; exact maxNeg_nonneg (partFunc_apply_isReal hF)
  · rw [(FUNCT_1.def2).2 (def11_dom F ▸ hd)]; exact XXREAL_0.le_refl zero_isExtReal

/-- RFUNCT_3:41: F, G fiberwise equipotent → max+(F), max+(G) fiberwise equipotent. -/
theorem th41 {D C F G : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL)
    (hfg : CLASSES1.areFiberwiseEquipotent F G) :
    CLASSES1.areFiberwiseEquipotent (maxPosF F) (maxPosF G) := by
  intro y
  unfold RELAT_1.Coim
  by_cases hy : XREAL_0.isReal y
  · rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hy) with hge | hle
    · by_cases hy0 : y = ∅
      · rw [hy0, ← th36 hD hF, ← th36 hC hG]
        exact (CLASSES1.th78 hF.1 hG.1).mp hfg _
      · rw [← th35 hD hF hy ⟨hge, Ne.symm hy0⟩, ← th35 hC hG hy ⟨hge, Ne.symm hy0⟩]
        exact hfg y
    · by_cases hy0 : y = ∅
      · rw [hy0, ← th36 hD hF, ← th36 hC hG]
        exact (CLASSES1.th78 hF.1 hG.1).mp hfg _
      · have hlt : y <ᵉ (∅ : TarskiSet.{u}) := ⟨hle, hy0⟩
        have h1 : RELAT_1.invimage (maxPosF F) (TARSKI.singleton y) = ∅ := by
          apply eq_of_mem; intro x
          rw [preimage_singleton_iff (maxPosF_isFunction F)]
          exact ⟨fun ⟨_, heq⟩ => absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal hy) zero_isExtReal hlt.1 (heq ▸ th37 hD hF)) hlt.2,
                 fun h => absurd h (not_mem_empty x)⟩
        have h2 : RELAT_1.invimage (maxPosF G) (TARSKI.singleton y) = ∅ := by
          apply eq_of_mem; intro x
          rw [preimage_singleton_iff (maxPosF_isFunction G)]
          exact ⟨fun ⟨_, heq⟩ => absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal hy) zero_isExtReal hlt.1 (heq ▸ th37 hC hG)) hlt.2,
                 fun h => absurd h (not_mem_empty x)⟩
        rw [h1, h2]
  · have h1 : RELAT_1.invimage (maxPosF F) (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x
      rw [preimage_singleton_iff (maxPosF_isFunction F)]
      exact ⟨fun ⟨hx, heq⟩ => absurd (heq ▸ partFunc_apply_isReal (maxPosF_isPartFunc hF)) hy,
             fun h => absurd h (not_mem_empty x)⟩
    have h2 : RELAT_1.invimage (maxPosF G) (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x
      rw [preimage_singleton_iff (maxPosF_isFunction G)]
      exact ⟨fun ⟨hx, heq⟩ => absurd (heq ▸ partFunc_apply_isReal (maxPosF_isPartFunc hG)) hy,
             fun h => absurd h (not_mem_empty x)⟩
    rw [h1, h2]

/-- RFUNCT_3:42: F, G fiberwise equipotent → max-(F), max-(G) fiberwise equipotent. -/
theorem th42 {D C F G : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL)
    (hfg : CLASSES1.areFiberwiseEquipotent F G) :
    CLASSES1.areFiberwiseEquipotent (maxNegF F) (maxNegF G) := by
  intro y
  unfold RELAT_1.Coim
  by_cases hy : XREAL_0.isReal y
  · rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hy) with hge | hle
    · by_cases hy0 : y = ∅
      · rw [hy0, ← th39 hD hF, ← th39 hC hG]
        exact (CLASSES1.th78 hF.1 hG.1).mp hfg _
      · rw [← th38 hD hF hy ⟨hge, Ne.symm hy0⟩, ← th38 hC hG hy ⟨hge, Ne.symm hy0⟩]
        exact hfg (-ᶜ y)
    · by_cases hy0 : y = ∅
      · rw [hy0, ← th39 hD hF, ← th39 hC hG]
        exact (CLASSES1.th78 hF.1 hG.1).mp hfg _
      · have hlt : y <ᵉ (∅ : TarskiSet.{u}) := ⟨hle, hy0⟩
        have h1 : RELAT_1.invimage (maxNegF F) (TARSKI.singleton y) = ∅ := by
          apply eq_of_mem; intro x
          rw [preimage_singleton_iff (maxNegF_isFunction F)]
          exact ⟨fun ⟨_, heq⟩ => absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal hy) zero_isExtReal hlt.1 (heq ▸ th40 hD hF)) hlt.2,
                 fun h => absurd h (not_mem_empty x)⟩
        have h2 : RELAT_1.invimage (maxNegF G) (TARSKI.singleton y) = ∅ := by
          apply eq_of_mem; intro x
          rw [preimage_singleton_iff (maxNegF_isFunction G)]
          exact ⟨fun ⟨_, heq⟩ => absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal hy) zero_isExtReal hlt.1 (heq ▸ th40 hC hG)) hlt.2,
                 fun h => absurd h (not_mem_empty x)⟩
        rw [h1, h2]
  · have h1 : RELAT_1.invimage (maxNegF F) (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x
      rw [preimage_singleton_iff (maxNegF_isFunction F)]
      exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal (maxNegF_isPartFunc hF)) hy,
             fun h => absurd h (not_mem_empty x)⟩
    have h2 : RELAT_1.invimage (maxNegF G) (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x
      rw [preimage_singleton_iff (maxNegF_isFunction G)]
      exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal (maxNegF_isPartFunc hG)) hy,
             fun h => absurd h (not_mem_empty x)⟩
    rw [h1, h2]

/-- Registration: finite F → max+(F) is finite. -/
theorem reg_maxPosF_finite {D F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hfin : FINSET_1.isFinite F) :
    FINSET_1.isFinite (maxPosF F) := by
  have hdomfin : FINSET_1.isFinite (RELAT_1.dom (maxPosF F)) := by
    rw [def10_dom]; exact FINSET_1.finite_relation_dom hF.1.1 hfin
  exact (FINSET_1.th10 (VALUED_1.mkFun_isFunction _ _)).mp hdomfin

/-- RFUNCT_3:43: For finite F, G, if max+(F), max+(G) and max-(F), max-(G) are fiberwise
equipotent, then F, G are fiberwise equipotent. -/
theorem th43 {D C F G : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL)
    (hFfin : FINSET_1.isFinite F) (hGfin : FINSET_1.isFinite G)
    (hpos : CLASSES1.areFiberwiseEquipotent (maxPosF F) (maxPosF G))
    (hneg : CLASSES1.areFiberwiseEquipotent (maxNegF F) (maxNegF G)) :
    CLASSES1.areFiberwiseEquipotent F G := by
  intro y
  unfold RELAT_1.Coim
  by_cases hy : XREAL_0.isReal y
  · by_cases hy0 : y = ∅
    · rw [hy0]
      · -- y = 0: card(F"{0}) = card(dom F) - card(F"(pos)) - card(F"(neg))
        -- More directly: F"(left_closed_halfline 0) = F"{0} ∪ F"(neg) disjoint, and
        -- F"(right_closed_halfline 0) = F"{0} ∪ F"(pos) disjoint, and dom F = F"(left) ∪ F"(pos)!
        -- Let's use the exact partition: dom F = F"(left_closed 0) ∪ F"(open_pos) (disjoint),
        -- and F"(left_closed 0) = F"{0} ∪ (dom F \ F"(right_closed 0)) (disjoint)!
        have hdomEq : CARD_1.card (RELAT_1.dom F) = CARD_1.card (RELAT_1.dom G) := by
          have := CLASSES1.th81 (maxPosF_isFunction F) (maxPosF_isFunction G) hpos
          rw [def10_dom, def10_dom] at this
          exact this
        have hL_eq : CARD_1.card (RELAT_1.invimage F (LIMFUNC1.left_closed_halfline ∅)) =
            CARD_1.card (RELAT_1.invimage G (LIMFUNC1.left_closed_halfline ∅)) := by
          rw [th36 hD hF, th36 hC hG]; exact hpos ∅
        have hR_eq : CARD_1.card (RELAT_1.invimage F (LIMFUNC1.right_closed_halfline ∅)) =
            CARD_1.card (RELAT_1.invimage G (LIMFUNC1.right_closed_halfline ∅)) := by
          rw [th39 hD hF, th39 hC hG]; exact hneg ∅
        have hFdom_fin : FINSET_1.isFinite (RELAT_1.dom F) := FINSET_1.finite_relation_dom hF.1.1 hFfin
        have hGdom_fin : FINSET_1.isFinite (RELAT_1.dom G) := FINSET_1.finite_relation_dom hG.1.1 hGfin
        have hFL_fin : FINSET_1.isFinite (RELAT_1.invimage F (LIMFUNC1.left_closed_halfline ∅)) :=
          FINSET_1.subset_isFinite (fun _ hx => ((FUNCT_1.def7 hF.1.2).mp hx).1) hFdom_fin
        have hFR_fin : FINSET_1.isFinite (RELAT_1.invimage F (LIMFUNC1.right_closed_halfline ∅)) :=
          FINSET_1.subset_isFinite (fun _ hx => ((FUNCT_1.def7 hF.1.2).mp hx).1) hFdom_fin
        have hGL_fin : FINSET_1.isFinite (RELAT_1.invimage G (LIMFUNC1.left_closed_halfline ∅)) :=
          FINSET_1.subset_isFinite (fun _ hx => ((FUNCT_1.def7 hG.1.2).mp hx).1) hGdom_fin
        have hGR_fin : FINSET_1.isFinite (RELAT_1.invimage G (LIMFUNC1.right_closed_halfline ∅)) :=
          FINSET_1.subset_isFinite (fun _ hx => ((FUNCT_1.def7 hG.1.2).mp hx).1) hGdom_fin
        -- L ∪ R = dom, L ∩ R = coimage {0}
        have hF_u : RELAT_1.invimage F (LIMFUNC1.left_closed_halfline ∅) ∪
            RELAT_1.invimage F (LIMFUNC1.right_closed_halfline ∅) = RELAT_1.dom F := by
          apply eq_of_mem; intro x
          rw [XBOOLE_0.def3, FUNCT_1.def7 hF.1.2, FUNCT_1.def7 hF.1.2]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hR := partFunc_apply_isReal hF (x := x)
            rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hR) zero_isExtReal with h | h
            · exact Or.inl ⟨hx, (LIMFUNC1.mem_left_closed_halfline zero_isReal).mpr ⟨hR, h⟩⟩
            · exact Or.inr ⟨hx, (LIMFUNC1.mem_right_closed_halfline zero_isReal).mpr ⟨hR, h⟩⟩
        have hF_i : RELAT_1.invimage F (LIMFUNC1.left_closed_halfline ∅) ∩
            RELAT_1.invimage F (LIMFUNC1.right_closed_halfline ∅) =
            RELAT_1.invimage F (TARSKI.singleton ∅) := by
          apply eq_of_mem; intro x
          rw [XBOOLE_0.def4, FUNCT_1.def7 hF.1.2, FUNCT_1.def7 hF.1.2, preimage_singleton_iff hF.1]
          constructor
          · rintro ⟨⟨hx, hL⟩, ⟨_, hR⟩⟩
            have h1 := ((LIMFUNC1.mem_left_closed_halfline zero_isReal).mp hL).2
            have h2 := ((LIMFUNC1.mem_right_closed_halfline zero_isReal).mp hR).2
            exact ⟨hx, XXREAL_0.th1 (XREAL_0.real_isExtReal (partFunc_apply_isReal hF)) zero_isExtReal h1 h2⟩
          · rintro ⟨hx, h0⟩
            rw [h0]
            exact ⟨⟨hx, (LIMFUNC1.mem_left_closed_halfline zero_isReal).mpr ⟨zero_isReal, XXREAL_0.le_refl zero_isExtReal⟩⟩,
                   ⟨hx, (LIMFUNC1.mem_right_closed_halfline zero_isReal).mpr ⟨zero_isReal, XXREAL_0.le_refl zero_isExtReal⟩⟩⟩
        have hG_u : RELAT_1.invimage G (LIMFUNC1.left_closed_halfline ∅) ∪
            RELAT_1.invimage G (LIMFUNC1.right_closed_halfline ∅) = RELAT_1.dom G := by
          apply eq_of_mem; intro x
          rw [XBOOLE_0.def3, FUNCT_1.def7 hG.1.2, FUNCT_1.def7 hG.1.2]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hR := partFunc_apply_isReal hG (x := x)
            rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hR) zero_isExtReal with h | h
            · exact Or.inl ⟨hx, (LIMFUNC1.mem_left_closed_halfline zero_isReal).mpr ⟨hR, h⟩⟩
            · exact Or.inr ⟨hx, (LIMFUNC1.mem_right_closed_halfline zero_isReal).mpr ⟨hR, h⟩⟩
        have hG_i : RELAT_1.invimage G (LIMFUNC1.left_closed_halfline ∅) ∩
            RELAT_1.invimage G (LIMFUNC1.right_closed_halfline ∅) =
            RELAT_1.invimage G (TARSKI.singleton ∅) := by
          apply eq_of_mem; intro x
          rw [XBOOLE_0.def4, FUNCT_1.def7 hG.1.2, FUNCT_1.def7 hG.1.2, preimage_singleton_iff hG.1]
          constructor
          · rintro ⟨⟨hx, hL⟩, ⟨_, hR⟩⟩
            have h1 := ((LIMFUNC1.mem_left_closed_halfline zero_isReal).mp hL).2
            have h2 := ((LIMFUNC1.mem_right_closed_halfline zero_isReal).mp hR).2
            exact ⟨hx, XXREAL_0.th1 (XREAL_0.real_isExtReal (partFunc_apply_isReal hG)) zero_isExtReal h1 h2⟩
          · rintro ⟨hx, h0⟩
            rw [h0]
            exact ⟨⟨hx, (LIMFUNC1.mem_left_closed_halfline zero_isReal).mpr ⟨zero_isReal, XXREAL_0.le_refl zero_isExtReal⟩⟩,
                   ⟨hx, (LIMFUNC1.mem_right_closed_halfline zero_isReal).mpr ⟨zero_isReal, XXREAL_0.le_refl zero_isExtReal⟩⟩⟩
        have hcardF := CARD_2.th45 hFL_fin hFR_fin
        rw [hF_u, hF_i] at hcardF
        have hcardG := CARD_2.th45 hGL_fin hGR_fin
        rw [hG_u, hG_i] at hcardG
        -- card(dom F) + card(F"{0}) = card(FL) + card(FR) = card(GL) + card(GR) = card(dom G) + card(G"{0})
        have hF0_fin : FINSET_1.isFinite (RELAT_1.invimage F (TARSKI.singleton ∅)) :=
          FINSET_1.subset_isFinite (fun _ hx => ((FUNCT_1.def7 hF.1.2).mp hx).1) hFdom_fin
        have hG0_fin : FINSET_1.isFinite (RELAT_1.invimage G (TARSKI.singleton ∅)) :=
          FINSET_1.subset_isFinite (fun _ hx => ((FUNCT_1.def7 hG.1.2).mp hx).1) hGdom_fin
        have hcFL := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hFL_fin)))
        have hcFR := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hFR_fin)))
        have hcGL := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hGL_fin)))
        have hcGR := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hGR_fin)))
        have hcF0 := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hF0_fin)))
        have hcG0 := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hG0_fin)))
        have hsumF : CARD_1.card (RELAT_1.dom F) +ᶜ CARD_1.card (RELAT_1.invimage F (TARSKI.singleton ∅)) =
            CARD_1.card (RELAT_1.invimage F (LIMFUNC1.left_closed_halfline ∅)) +ᶜ
            CARD_1.card (RELAT_1.invimage F (LIMFUNC1.right_closed_halfline ∅)) := by
          rw [hcardF, ← XCMPLX_1.th27 (XCMPLX_0.add_isComplex hcFL hcFR) hcF0]
        have hsumG : CARD_1.card (RELAT_1.dom G) +ᶜ CARD_1.card (RELAT_1.invimage G (TARSKI.singleton ∅)) =
            CARD_1.card (RELAT_1.invimage G (LIMFUNC1.left_closed_halfline ∅)) +ᶜ
            CARD_1.card (RELAT_1.invimage G (LIMFUNC1.right_closed_halfline ∅)) := by
          rw [hcardG, ← XCMPLX_1.th27 (XCMPLX_0.add_isComplex hcGL hcGR) hcG0]
        have heq_sum : CARD_1.card (RELAT_1.dom F) +ᶜ CARD_1.card (RELAT_1.invimage F (TARSKI.singleton ∅)) =
            CARD_1.card (RELAT_1.dom F) +ᶜ CARD_1.card (RELAT_1.invimage G (TARSKI.singleton ∅)) := by
          rw [hsumF, hL_eq, hR_eq, ← hsumG, hdomEq]
        have hcD := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hFdom_fin)))
        have hc1 := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hF0_fin)))
        have hc2 := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hG0_fin)))
        rw [XCMPLX_0.add_comm hcD hc1, XCMPLX_0.add_comm hcD hc2] at heq_sum
        exact XCMPLX_1.th2 hc1 hc2 hcD heq_sum
    · rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hy) with hge | hle
      · rw [th35 hD hF hy ⟨hge, Ne.symm hy0⟩, th35 hC hG hy ⟨hge, Ne.symm hy0⟩]
        exact hpos y
      · have hpos_neg : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ y) := by
          refine ⟨real_nonneg_of_neg_le_zero hy hle, ?_⟩
          intro h
          have : y = ∅ := by rw [← real_neg_neg hy, ← h, ← real_zero_sub zero_isReal, XCMPLX_1.th14 zero_isComplex]
          exact hy0 this
        have hny : -ᶜ (-ᶜ y) = y := real_neg_neg hy
        rw [← hny, th38 hD hF (XREAL_0.neg_isReal hy) hpos_neg,
            th38 hC hG (XREAL_0.neg_isReal hy) hpos_neg]
        exact hneg (-ᶜ y)
  · have h1 : RELAT_1.invimage F (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x; rw [preimage_singleton_iff hF.1]
      exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal hF) hy, fun h => absurd h (not_mem_empty x)⟩
    have h2 : RELAT_1.invimage G (TARSKI.singleton y) = ∅ := by
      apply eq_of_mem; intro x; rw [preimage_singleton_iff hG.1]
      exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal hG) hy, fun h => absurd h (not_mem_empty x)⟩
    rw [h1, h2]

/-- RFUNCT_3:44 (Th44): (max+ F) | X = max+ (F | X). -/
theorem th44 {D F X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    RELAT_1.restrict (maxPosF F) X = maxPosF (RELAT_1.restrict F X) := by
  refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction (VALUED_1.mkFun_isFunction _ _))
    (VALUED_1.mkFun_isFunction _ _) ?_ ?_
  · rw [RELAT_1.th61, def10_dom, def10_dom, RELAT_1.th61]
  · intro x hx
    rw [RELAT_1.th61, def10_dom] at hx
    obtain ⟨hxF, hxX⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    rw [FUNCT_1.th49 (maxPosF_isFunction F).2 hxX, def10_apply hxF,
        def10_apply (by rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxF, hxX⟩),
        FUNCT_1.th49 hF.1.2 hxX]

/-- RFUNCT_3:45: (max- F) | X = max- (F | X). -/
theorem th45 {D F X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    RELAT_1.restrict (maxNegF F) X = maxNegF (RELAT_1.restrict F X) := by
  refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction (VALUED_1.mkFun_isFunction _ _))
    (VALUED_1.mkFun_isFunction _ _) ?_ ?_
  · rw [RELAT_1.th61, def11_dom, def11_dom, RELAT_1.th61]
  · intro x hx
    rw [RELAT_1.th61, def11_dom] at hx
    obtain ⟨hxF, hxX⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    rw [FUNCT_1.th49 (maxNegF_isFunction F).2 hxX, def11_apply hxF,
        def11_apply (by rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxF, hxX⟩),
        FUNCT_1.th49 hF.1.2 hxX]

/-- RFUNCT_3:46 (Th46): (∀ d ∈ dom F, F.d ≥ 0) → max+(F) = F. -/
theorem th46 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hnn : ∀ d, d ∈ RELAT_1.dom F → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F d) :
    maxPosF F = F := by
  refine FUNCT_1.th2 (VALUED_1.mkFun_isFunction _ _) hF.1 (def10_dom F) ?_
  intro x hx
  rw [def10_dom] at hx
  rw [def10_apply hx, maxPos_of_nonneg (partFunc_apply_isReal hF) (hnn x hx)]

/-- RFUNCT_3:47: (∀ d ∈ dom F, F.d ≤ 0) → max-(F) = -F. -/
theorem th47 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hnp : ∀ d, d ∈ RELAT_1.dom F → FUNCT_1.apply F d ≤ᵉ (∅ : TarskiSet.{u})) :
    maxNegF F = VALUED_1.fneg F := by
  refine FUNCT_1.th2 (VALUED_1.mkFun_isFunction _ _) (VALUED_1.fneg_isFunction F) ?_ ?_
  · rw [def11_dom, (VALUED_1.th8 hF.1 (partFunc_isComplexValued hF)).1]
  · intro x hx
    rw [def11_dom] at hx
    rw [def11_apply hx, maxNeg_of_nonpos (partFunc_apply_isReal hF) (hnp x hx),
        (VALUED_1.th8 hF.1 (partFunc_isComplexValued hF)).2 x]

/-- RFUNCT_3:48 (Th48): F - 0 = F. -/
theorem th48 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    VALUED_1.fsubr F (∅ : TarskiSet.{u}) = F := by
  obtain ⟨hdom, happ⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) zero_isComplex
  refine FUNCT_1.th2 (VALUED_1.fsubr_isFunction F ∅) hF.1 hdom ?_
  intro x hx
  rw [hdom] at hx
  rw [happ x hx, real_sub_zero (partFunc_apply_isReal hF)]

/-- RFUNCT_3:49: (F | X) - r = (F - r) | X. -/
theorem th49 {D F r X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hr : XREAL_0.isReal r) :
    VALUED_1.fsubr (RELAT_1.restrict F X) r = RELAT_1.restrict (VALUED_1.fsubr F r) X := by
  have hFX : PARTFUN1.isPartFunc (RELAT_1.restrict F X) D NUMBERS.REAL :=
    partFunc_mk (FUNCT_1.restrict_isFunction hF.1)
      (XBOOLE_1.th1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th17) (partFunc_dom_sub hF))
      (XBOOLE_1.th1 RELAT_1.th70 (partFunc_isRealValued hF))
  obtain ⟨hdom1, happ1⟩ := VALUED_1.th3 hFX.1 (partFunc_isComplexValued hFX) (XREAL_0.real_isComplex hr)
  obtain ⟨hdom2, happ2⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) (XREAL_0.real_isComplex hr)
  refine FUNCT_1.th2 (VALUED_1.fsubr_isFunction _ r)
    (FUNCT_1.restrict_isFunction (VALUED_1.fsubr_isFunction F r)) ?_ ?_
  · rw [hdom1, RELAT_1.th61, RELAT_1.th61, hdom2]
  · intro x hx
    rw [hdom1, RELAT_1.th61] at hx
    obtain ⟨hxF, hxX⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    rw [happ1 x (by rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxF, hxX⟩),
        FUNCT_1.th49 hF.1.2 hxX,
        FUNCT_1.th49 (VALUED_1.fsubr_isFunction F r).2 hxX,
        happ2 x hxF]

/-- RFUNCT_3:50 (Th50): F"{s + r} = (F - r)"{s}. -/
theorem th50 {D F r s : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    RELAT_1.invimage F (TARSKI.singleton (s +ᶜ r)) =
    RELAT_1.invimage (VALUED_1.fsubr F r) (TARSKI.singleton s) := by
  obtain ⟨hdom, happ⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) (XREAL_0.real_isComplex hr)
  have hrc := XREAL_0.real_isComplex hr
  have hsc := XREAL_0.real_isComplex hs
  apply eq_of_mem; intro x
  rw [preimage_singleton_iff hF.1, preimage_singleton_iff (VALUED_1.fsubr_isFunction F r), hdom]
  constructor
  · rintro ⟨hx, hFx⟩
    refine ⟨hx, ?_⟩
    rw [happ x hx, hFx, ← XCMPLX_1.th26 hsc hrc]
  · rintro ⟨hx, hFx⟩
    refine ⟨hx, ?_⟩
    rw [happ x hx] at hFx
    have hFxc := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := x))
    rw [← hFx, ← XCMPLX_1.th27 hFxc hrc]

/-- RFUNCT_3:51: F, G fiberwise equipotent ↔ F - r, G - r fiberwise equipotent. -/
theorem th51 {D C F G r : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G C NUMBERS.REAL)
    (hr : XREAL_0.isReal r) :
    CLASSES1.areFiberwiseEquipotent F G ↔
    CLASSES1.areFiberwiseEquipotent (VALUED_1.fsubr F r) (VALUED_1.fsubr G r) := by
  have hrc := XREAL_0.real_isComplex hr
  constructor
  · intro hfg y
    unfold RELAT_1.Coim
    by_cases hy : XREAL_0.isReal y
    · rw [← th50 hD hF hr hy, ← th50 hC hG hr hy]
      exact hfg (y +ᶜ r)
    · obtain ⟨hdomF, happF⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) hrc
      obtain ⟨hdomG, happG⟩ := VALUED_1.th3 hG.1 (partFunc_isComplexValued hG) hrc
      have h1 : RELAT_1.invimage (VALUED_1.fsubr F r) (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x; rw [preimage_singleton_iff (VALUED_1.fsubr_isFunction F r), hdomF]
        exact ⟨fun ⟨hx, heq⟩ => absurd (heq ▸ (happF x hx ▸ XREAL_0.sub_isReal (partFunc_apply_isReal hF) hr)) hy,
               fun h => absurd h (not_mem_empty x)⟩
      have h2 : RELAT_1.invimage (VALUED_1.fsubr G r) (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x; rw [preimage_singleton_iff (VALUED_1.fsubr_isFunction G r), hdomG]
        exact ⟨fun ⟨hx, heq⟩ => absurd (heq ▸ (happG x hx ▸ XREAL_0.sub_isReal (partFunc_apply_isReal hG) hr)) hy,
               fun h => absurd h (not_mem_empty x)⟩
      rw [h1, h2]
  · intro hfg y
    unfold RELAT_1.Coim
    by_cases hy : XREAL_0.isReal y
    · have heq : (y -ᶜ r) +ᶜ r = y := (XCMPLX_1.th27 (XREAL_0.real_isComplex hy) hrc).symm
      rw [← heq, th50 hD hF hr (XREAL_0.sub_isReal hy hr),
          th50 hC hG hr (XREAL_0.sub_isReal hy hr)]
      exact hfg (y -ᶜ r)
    · have h1 : RELAT_1.invimage F (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x; rw [preimage_singleton_iff hF.1]
        exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal hF) hy, fun h => absurd h (not_mem_empty x)⟩
      have h2 : RELAT_1.invimage G (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x; rw [preimage_singleton_iff hG.1]
        exact ⟨fun ⟨_, heq⟩ => absurd (heq ▸ partFunc_apply_isReal hG) hy, fun h => absurd h (not_mem_empty x)⟩
      rw [h1, h2]


-- ============================================================================
-- Section 4: Def12 (is_convex_on) and Theorems 52–62
-- ============================================================================

/-- RFUNCT_3:def 12 (Def12): F is_convex_on X. -/
def isConvexOn (F X : TarskiSet.{u}) : Prop :=
  X ⊆ RELAT_1.dom F ∧
  ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) ≤ᵉ p → p ≤ᵉ FUNCT_3.one →
    ∀ r s, XREAL_0.isReal r → XREAL_0.isReal s →
      r ∈ X → s ∈ X → (p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ s) ∈ X →
      FUNCT_1.apply F (p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ s) ≤ᵉ
      p *ᶜ FUNCT_1.apply F r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ FUNCT_1.apply F s

theorem def12 (F X : TarskiSet.{u}) :
    isConvexOn F X ↔
      X ⊆ RELAT_1.dom F ∧
      ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) ≤ᵉ p → p ≤ᵉ FUNCT_3.one →
        ∀ r s, XREAL_0.isReal r → XREAL_0.isReal s →
          r ∈ X → s ∈ X → (p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ s) ∈ X →
          FUNCT_1.apply F (p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ s) ≤ᵉ
          p *ᶜ FUNCT_1.apply F r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ FUNCT_1.apply F s := Iff.rfl

private theorem real_one_sub_nonneg {p : TarskiSet.{u}} (hp : XREAL_0.isReal p)
    (hp1 : p ≤ᵉ FUNCT_3.one) : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ p) := by
  have h := (XREAL_1.th9 hp one_isReal hp).mp hp1
  rwa [XCMPLX_1.th14 (XREAL_0.real_isComplex hp)] at h

private theorem real_convex_comb_mem_closedInt {a b p r s : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hp : XREAL_0.isReal p) (hp0 : (∅ : TarskiSet.{u}) ≤ᵉ p) (hp1 : p ≤ᵉ FUNCT_3.one)
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (hrI : r ∈ XXREAL_1.closedInt a b) (hsI : s ∈ XXREAL_1.closedInt a b) :
    (p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ s) ∈ XXREAL_1.closedInt a b := by
  have h1p : XREAL_0.isReal (FUNCT_3.one -ᶜ p) := XREAL_0.sub_isReal one_isReal hp
  have h1p0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ p) := real_one_sub_nonneg hp hp1
  have ⟨har, hrb⟩ := (XXREAL_1.th1 (XREAL_0.real_isExtReal hr)).mp hrI
  have ⟨has, hsb⟩ := (XXREAL_1.th1 (XREAL_0.real_isExtReal hs)).mp hsI
  have hcombR := XREAL_0.add_isReal (XREAL_0.mul_isReal hp hr) (XREAL_0.mul_isReal h1p hs)
  have hpc := XREAL_0.real_isComplex hp
  have h1pc := XREAL_0.real_isComplex h1p
  have hsum_id : ∀ t, XREAL_0.isReal t → p *ᶜ t +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ t = t := by
    intro t ht
    have htc := XREAL_0.real_isComplex ht
    rw [XCMPLX_0.mul_comm hpc htc, XCMPLX_0.mul_comm h1pc htc,
        ← XCMPLX_1.th8 htc hpc h1pc,
        XCMPLX_0.add_comm hpc h1pc, ← XCMPLX_1.th27 one_isComplex hpc,
        XCMPLX_0.mul_comm htc one_isComplex, real_one_mul ht]
  refine (XXREAL_1.th1 (XREAL_0.real_isExtReal hcombR)).mpr ⟨?_, ?_⟩
  · have h1 := XREAL_1.th64 ha hr hp har hp0
    have h2 := XREAL_1.th64 ha hs h1p has h1p0
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex ha) hpc, XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) hpc] at h1
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex ha) h1pc, XCMPLX_0.mul_comm (XREAL_0.real_isComplex hs) h1pc] at h2
    have h3 := XREAL_1.th7 (XREAL_0.mul_isReal hp ha) (XREAL_0.mul_isReal hp hr)
      (XREAL_0.mul_isReal h1p ha) (XREAL_0.mul_isReal h1p hs) h1 h2
    rwa [hsum_id a ha] at h3
  · have h1 := XREAL_1.th64 hr hb hp hrb hp0
    have h2 := XREAL_1.th64 hs hb h1p hsb h1p0
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) hpc, XCMPLX_0.mul_comm (XREAL_0.real_isComplex hb) hpc] at h1
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex hs) h1pc, XCMPLX_0.mul_comm (XREAL_0.real_isComplex hb) h1pc] at h2
    have h3 := XREAL_1.th7 (XREAL_0.mul_isReal hp hr) (XREAL_0.mul_isReal hp hb)
      (XREAL_0.mul_isReal h1p hs) (XREAL_0.mul_isReal h1p hb) h1 h2
    rwa [hsum_id b hb] at h3

/-- RFUNCT_3:52 (Th52): F is_convex_on [.a, b.] ↔ [.a, b.] ⊆ dom F ∧ convex inequality on [.a, b.]. -/
theorem th52 {a b F : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (_hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL) :
    isConvexOn F (XXREAL_1.closedInt a b) ↔
      XXREAL_1.closedInt a b ⊆ RELAT_1.dom F ∧
      ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) ≤ᵉ p → p ≤ᵉ FUNCT_3.one →
        ∀ r s, XREAL_0.isReal r → XREAL_0.isReal s →
          r ∈ XXREAL_1.closedInt a b → s ∈ XXREAL_1.closedInt a b →
          FUNCT_1.apply F (p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ s) ≤ᵉ
          p *ᶜ FUNCT_1.apply F r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ FUNCT_1.apply F s := by
  constructor
  · rintro ⟨hsub, hconv⟩
    exact ⟨hsub, fun p hp hp0 hp1 r s hr hs hrI hsI =>
      hconv p hp hp0 hp1 r s hr hs hrI hsI (real_convex_comb_mem_closedInt ha hb hp hp0 hp1 hr hs hrI hsI)⟩
  · rintro ⟨hsub, hconv⟩
    exact ⟨hsub, fun p hp hp0 hp1 r s hr hs hrI hsI _ => hconv p hp hp0 hp1 r s hr hs hrI hsI⟩

/-- RFUNCT_3:53: F is_convex_on [.a, b.] ↔ [.a, b.] ⊆ dom F ∧ slope monotonicity on [.a, b.]. -/
theorem th53 {a b F : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL) :
    isConvexOn F (XXREAL_1.closedInt a b) ↔
      XXREAL_1.closedInt a b ⊆ RELAT_1.dom F ∧
      ∀ x1 x2 x3, XREAL_0.isReal x1 → XREAL_0.isReal x2 → XREAL_0.isReal x3 →
        x1 ∈ XXREAL_1.closedInt a b → x2 ∈ XXREAL_1.closedInt a b → x3 ∈ XXREAL_1.closedInt a b →
        x1 <ᵉ x2 → x2 <ᵉ x3 →
        (FUNCT_1.apply F x1 -ᶜ FUNCT_1.apply F x2) /ᶜ (x1 -ᶜ x2) ≤ᵉ
        (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x3) /ᶜ (x2 -ᶜ x3) := by
  rw [th52 ha hb hF]
  constructor
  · rintro ⟨hsub, hconv⟩
    refine ⟨hsub, fun x1 x2 x3 hx1 hx2 hx3 h1I h2I h3I h12 h23 => ?_⟩
    -- Let p = (x3 - x2) / (x3 - x1). Then 0 ≤ p ≤ 1, 1 - p = (x2 - x1) / (x3 - x1),
    -- and p * x1 + (1 - p) * x3 = x2.
    have hx1c := XREAL_0.real_isComplex hx1
    have hx2c := XREAL_0.real_isComplex hx2
    have hx3c := XREAL_0.real_isComplex hx3
    have h13 : x1 <ᵉ x3 := XXREAL_0.th2 (XREAL_0.real_isExtReal hx1) (XREAL_0.real_isExtReal hx2)
      (XREAL_0.real_isExtReal hx3) h12.1 h23.1 |> fun hle =>
      ⟨hle, fun heq => h12.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hx1) (XREAL_0.real_isExtReal hx2)
        h12.1 (heq ▸ h23.1))⟩
    have hd13_pos : (∅ : TarskiSet.{u}) <ᵉ (x3 -ᶜ x1) := XREAL_1.th50 hx1 hx3 h13
    have hd12_pos : (∅ : TarskiSet.{u}) <ᵉ (x2 -ᶜ x1) := XREAL_1.th50 hx1 hx2 h12
    have hd23_pos : (∅ : TarskiSet.{u}) <ᵉ (x3 -ᶜ x2) := XREAL_1.th50 hx2 hx3 h23
    have hd13R := XREAL_0.sub_isReal hx3 hx1
    have hd12R := XREAL_0.sub_isReal hx2 hx1
    have hd23R := XREAL_0.sub_isReal hx3 hx2
    have hd13c := XREAL_0.real_isComplex hd13R
    have hd12c := XREAL_0.real_isComplex hd12R
    have hd23c := XREAL_0.real_isComplex hd23R
    have hd13_ne : x3 -ᶜ x1 ≠ ∅ := Ne.symm hd13_pos.2
    have hd12_ne : x2 -ᶜ x1 ≠ ∅ := Ne.symm hd12_pos.2
    have hd23_ne : x3 -ᶜ x2 ≠ ∅ := Ne.symm hd23_pos.2
    let p := (x3 -ᶜ x2) /ᶜ (x3 -ᶜ x1)
    have hpR : XREAL_0.isReal p := XREAL_0.div_isReal hd23R hd13R
    have hp0 : (∅ : TarskiSet.{u}) ≤ᵉ p := (XREAL_1.th139 hd23R hd13R hd23_pos hd13_pos).1
    have h1mp : FUNCT_3.one -ᶜ p = (x2 -ᶜ x1) /ᶜ (x3 -ᶜ x1) := by
      have hsum : (x3 -ᶜ x2) +ᶜ (x2 -ᶜ x1) = x3 -ᶜ x1 := by
        rw [XCMPLX_0.def8 x3 x2, XCMPLX_0.def8 x2 x1, XCMPLX_0.def8 x3 x1,
            ← XCMPLX_1.th1 hx3c (XCMPLX_0.neg_isComplex hx2c) (XCMPLX_0.add_isComplex hx2c (XCMPLX_0.neg_isComplex hx1c)),
            XCMPLX_1.th1 (XCMPLX_0.neg_isComplex hx2c) hx2c (XCMPLX_0.neg_isComplex hx1c),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hx2c) hx2c, XCMPLX_0.def6 hx2c,
            real_zero_add (XREAL_0.neg_isReal hx1)]
      have h1 : p +ᶜ (x2 -ᶜ x1) /ᶜ (x3 -ᶜ x1) = FUNCT_3.one := by
        rw [XCMPLX_1.th62 hd23c hd12c hd13c, hsum, XCMPLX_1.th60 hd13c hd13_ne]
      rw [← h1, XCMPLX_0.add_comm (XREAL_0.real_isComplex hpR) (XREAL_0.real_isComplex (XREAL_0.div_isReal hd12R hd13R)),
          ← XCMPLX_1.th26 (XREAL_0.real_isComplex (XREAL_0.div_isReal hd12R hd13R)) (XREAL_0.real_isComplex hpR)]
    have hp1 : p ≤ᵉ FUNCT_3.one := by
      have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ p) := by
        rw [h1mp]; exact (XREAL_1.th139 hd12R hd13R hd12_pos hd13_pos).1
      have h := XREAL_1.th7 zero_isReal (XREAL_0.sub_isReal one_isReal hpR) hpR hpR hge0
        (XXREAL_0.le_refl (XREAL_0.real_isExtReal hpR))
      rw [real_zero_add hpR, ← XCMPLX_1.th27 one_isComplex (XREAL_0.real_isComplex hpR)] at h
      exact h
    have hcomb : p *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ x3 = x2 := by
      rw [h1mp]
      have hmul_div : ∀ u v, XREAL_0.isReal u → XREAL_0.isReal v →
          (u /ᶜ (x3 -ᶜ x1)) *ᶜ v = (u *ᶜ v) /ᶜ (x3 -ᶜ x1) := by
        intro u v hu hv
        have huc := XREAL_0.real_isComplex hu; have hvc := XREAL_0.real_isComplex hv
        rw [XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex huc hd13c) hvc,
            XCMPLX_1.th74 hvc huc hd13c, XCMPLX_0.mul_comm hvc huc]
      rw [hmul_div _ _ hd23R hx1, hmul_div _ _ hd12R hx3,
          XCMPLX_1.th62 (XCMPLX_0.mul_isComplex hd23c hx1c) (XCMPLX_0.mul_isComplex hd12c hx3c) hd13c]
      have hnum : (x3 -ᶜ x2) *ᶜ x1 +ᶜ (x2 -ᶜ x1) *ᶜ x3 = x2 *ᶜ (x3 -ᶜ x1) := by
        rw [XCMPLX_0.mul_comm hd23c hx1c, XCMPLX_1.th40 hx1c hx3c hx2c,
            XCMPLX_0.mul_comm hd12c hx3c, XCMPLX_1.th40 hx3c hx2c hx1c,
            XCMPLX_1.th40 hx2c hx3c hx1c,
            XCMPLX_0.def8 (x1 *ᶜ x3) (x1 *ᶜ x2), XCMPLX_0.def8 (x3 *ᶜ x2) (x3 *ᶜ x1),
            XCMPLX_0.def8 (x2 *ᶜ x3) (x2 *ᶜ x1)]
        have h13c := XCMPLX_0.mul_isComplex hx1c hx3c
        have h21c := XCMPLX_0.mul_isComplex hx2c hx1c
        have h23c := XCMPLX_0.mul_isComplex hx2c hx3c
        rw [XCMPLX_0.mul_comm hx3c hx1c, XCMPLX_0.mul_comm hx3c hx2c, XCMPLX_0.mul_comm hx1c hx2c,
            ← XCMPLX_1.th1 h13c (XCMPLX_0.neg_isComplex h21c) (XCMPLX_0.add_isComplex h23c (XCMPLX_0.neg_isComplex h13c)),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex h21c) (XCMPLX_0.add_isComplex h23c (XCMPLX_0.neg_isComplex h13c)),
            ← XCMPLX_1.th1 h23c (XCMPLX_0.neg_isComplex h13c) (XCMPLX_0.neg_isComplex h21c),
            XCMPLX_0.add_comm h23c (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex h13c) (XCMPLX_0.neg_isComplex h21c)),
            XCMPLX_1.th1 h13c (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex h13c) (XCMPLX_0.neg_isComplex h21c)) h23c,
            XCMPLX_1.th1 h13c (XCMPLX_0.neg_isComplex h13c) (XCMPLX_0.neg_isComplex h21c),
            XCMPLX_0.def6 h13c,
            real_zero_add (XREAL_0.neg_isReal (XREAL_0.mul_isReal hx2 hx1)),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex h21c) h23c]
      rw [hnum, ← XCMPLX_1.th89 hx2c hd13c hd13_ne]
    have hci := hconv p hpR hp0 hp1 x1 x3 hx1 hx3 h1I h3I
    rw [hcomb, h1mp] at hci
    -- Multiply hci by (x3 - x1) > 0:
    have hf1 := partFunc_apply_isReal hF (x := x1)
    have hf2 := partFunc_apply_isReal hF (x := x2)
    have hf3 := partFunc_apply_isReal hF (x := x3)
    have hf1c := XREAL_0.real_isComplex hf1
    have hf2c := XREAL_0.real_isComplex hf2
    have hf3c := XREAL_0.real_isComplex hf3
    have hci_mul := XREAL_1.th64 hf2
      (XREAL_0.add_isReal (XREAL_0.mul_isReal hpR hf1) (XREAL_0.mul_isReal (XREAL_0.div_isReal hd12R hd13R) hf3))
      hd13R hci hd13_pos.1
    -- Simplify RHS * (x3 - x1) = (x3 - x2) * F.x1 + (x2 - x1) * F.x3
    have hrhs_eq : (p *ᶜ FUNCT_1.apply F x1 +ᶜ (x2 -ᶜ x1) /ᶜ (x3 -ᶜ x1) *ᶜ FUNCT_1.apply F x3) *ᶜ (x3 -ᶜ x1) =
        (x3 -ᶜ x2) *ᶜ FUNCT_1.apply F x1 +ᶜ (x2 -ᶜ x1) *ᶜ FUNCT_1.apply F x3 := by
      have h1 := XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex hpR) hf1c)
        (XCMPLX_0.mul_isComplex (XCMPLX_0.div_isComplex hd12c hd13c) hf3c)) hd13c
      rw [h1, XCMPLX_1.th8 hd13c (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex hpR) hf1c)
        (XCMPLX_0.mul_isComplex (XCMPLX_0.div_isComplex hd12c hd13c) hf3c)]
      have hterm : ∀ u v, XREAL_0.isReal u → XREAL_0.isReal v →
          (x3 -ᶜ x1) *ᶜ ((u /ᶜ (x3 -ᶜ x1)) *ᶜ v) = u *ᶜ v := by
        intro u v hu hv
        have huc := XREAL_0.real_isComplex hu
        have hvc := XREAL_0.real_isComplex hv
        rw [XCMPLX_1.th4 hd13c (XCMPLX_0.div_isComplex huc hd13c) hvc,
            XCMPLX_0.mul_comm hd13c (XCMPLX_0.div_isComplex huc hd13c),
            XCMPLX_1.th87 huc hd13c hd13_ne]
      rw [hterm _ _ hd23R hf1, hterm _ _ hd12R hf3]
    rw [hrhs_eq] at hci_mul
    -- Rewrite LHS: F.x2 * (x3 - x1) = F.x2 * (x3 - x2) + F.x2 * (x2 - x1)
    have hlhs_eq : FUNCT_1.apply F x2 *ᶜ (x3 -ᶜ x1) =
        (x3 -ᶜ x2) *ᶜ FUNCT_1.apply F x2 +ᶜ (x2 -ᶜ x1) *ᶜ FUNCT_1.apply F x2 := by
      have hsum : (x3 -ᶜ x2) +ᶜ (x2 -ᶜ x1) = x3 -ᶜ x1 := by
        rw [XCMPLX_0.def8 x3 x2, XCMPLX_0.def8 x2 x1, XCMPLX_0.def8 x3 x1,
            ← XCMPLX_1.th1 hx3c (XCMPLX_0.neg_isComplex hx2c) (XCMPLX_0.add_isComplex hx2c (XCMPLX_0.neg_isComplex hx1c)),
            XCMPLX_1.th1 (XCMPLX_0.neg_isComplex hx2c) hx2c (XCMPLX_0.neg_isComplex hx1c),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hx2c) hx2c, XCMPLX_0.def6 hx2c,
            real_zero_add (XREAL_0.neg_isReal hx1)]
      rw [← hsum, XCMPLX_1.th8 hf2c hd23c hd12c, XCMPLX_0.mul_comm hf2c hd23c, XCMPLX_0.mul_comm hf2c hd12c]
    rw [hlhs_eq] at hci_mul
    -- Move terms: (x3 - x2) * (F.x2 - F.x1) ≤ (x2 - x1) * (F.x3 - F.x2)
    have hdiff_le : (x3 -ᶜ x2) *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) ≤ᵉ
        (x2 -ᶜ x1) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) := by
      have hsub_both := (XREAL_1.th9
        (XREAL_0.add_isReal (XREAL_0.mul_isReal hd23R hf2) (XREAL_0.mul_isReal hd12R hf2))
        (XREAL_0.add_isReal (XREAL_0.mul_isReal hd23R hf1) (XREAL_0.mul_isReal hd12R hf3))
        (XREAL_0.add_isReal (XREAL_0.mul_isReal hd23R hf1) (XREAL_0.mul_isReal hd12R hf2))).mp hci_mul
      have hL' : ((x3 -ᶜ x2) *ᶜ FUNCT_1.apply F x2 +ᶜ (x2 -ᶜ x1) *ᶜ FUNCT_1.apply F x2) -ᶜ
          ((x3 -ᶜ x2) *ᶜ FUNCT_1.apply F x1 +ᶜ (x2 -ᶜ x1) *ᶜ FUNCT_1.apply F x2) =
          (x3 -ᶜ x2) *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) := by
        rw [XCMPLX_1.th40 hd23c hf2c hf1c]
        exact add_sub_add_right (XCMPLX_0.mul_isComplex hd23c hf2c) (XCMPLX_0.mul_isComplex hd23c hf1c)
          (XCMPLX_0.mul_isComplex hd12c hf2c)
      have hR' : ((x3 -ᶜ x2) *ᶜ FUNCT_1.apply F x1 +ᶜ (x2 -ᶜ x1) *ᶜ FUNCT_1.apply F x3) -ᶜ
          ((x3 -ᶜ x2) *ᶜ FUNCT_1.apply F x1 +ᶜ (x2 -ᶜ x1) *ᶜ FUNCT_1.apply F x2) =
          (x2 -ᶜ x1) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) := by
        rw [XCMPLX_1.th40 hd12c hf3c hf2c,
            XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hd23c hf1c) (XCMPLX_0.mul_isComplex hd12c hf3c),
            XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hd23c hf1c) (XCMPLX_0.mul_isComplex hd12c hf2c)]
        exact add_sub_add_right (XCMPLX_0.mul_isComplex hd12c hf3c) (XCMPLX_0.mul_isComplex hd12c hf2c)
          (XCMPLX_0.mul_isComplex hd23c hf1c)
      rwa [hL', hR'] at hsub_both
    -- Divide by (x2 - x1) * (x3 - x2) > 0:
    have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) :=
      XREAL_1.th129 hd12R hd23R hd12_pos hd23_pos
    have hdiv := XREAL_1.th72
      (XREAL_0.mul_isReal hd12R (XREAL_0.sub_isReal hf3 hf2))
      (XREAL_0.mul_isReal hd23R (XREAL_0.sub_isReal hf2 hf1))
      (XREAL_0.mul_isReal hd12R hd23R) hprod_pos.1 hdiff_le
    have hneg_div : ∀ u v, XCMPLX_0.isComplex u → XCMPLX_0.isComplex v →
        u /ᶜ v = (-ᶜ u) /ᶜ (-ᶜ v) := fun _ _ hu hv => (XCMPLX_1.th191 hu hv).symm
    have hcancel1 : ((x3 -ᶜ x2) *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1)) /ᶜ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) =
        (FUNCT_1.apply F x1 -ᶜ FUNCT_1.apply F x2) /ᶜ (x1 -ᶜ x2) := by
      have h1 : ((x3 -ᶜ x2) *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1)) /ᶜ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) =
          (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) /ᶜ (x2 -ᶜ x1) := by
        rw [XCMPLX_0.mul_comm hd23c (XCMPLX_0.sub_isComplex hf2c hf1c)]
        exact (XCMPLX_1.th91 (XCMPLX_0.sub_isComplex hf2c hf1c) hd12c hd23c hd23_ne).symm
      rw [h1, hneg_div _ _ (XCMPLX_0.sub_isComplex hf2c hf1c) hd12c,
          XCMPLX_1.th142 hf2c hf1c, XCMPLX_1.th142 hx2c hx1c]
    have hcancel2 : ((x2 -ᶜ x1) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2)) /ᶜ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) =
        (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x3) /ᶜ (x2 -ᶜ x3) := by
      have h1 : ((x2 -ᶜ x1) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2)) /ᶜ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) =
          (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) /ᶜ (x3 -ᶜ x2) := by
        rw [XCMPLX_0.mul_comm hd12c (XCMPLX_0.sub_isComplex hf3c hf2c),
            XCMPLX_0.mul_comm hd12c hd23c]
        exact (XCMPLX_1.th91 (XCMPLX_0.sub_isComplex hf3c hf2c) hd23c hd12c hd12_ne).symm
      rw [h1, hneg_div _ _ (XCMPLX_0.sub_isComplex hf3c hf2c) hd23c,
          XCMPLX_1.th142 hf3c hf2c, XCMPLX_1.th142 hx3c hx2c]
    rwa [hcancel1, hcancel2] at hdiv
  · rintro ⟨hsub, hslope⟩
    refine ⟨hsub, fun p hp hp0 hp1 r s hr hs hrI hsI => ?_⟩
    -- Handle degenerate cases p = 0, p = 1, r = s
    by_cases hp_zero : p = ∅
    · rw [hp_zero, real_zero_mul hr, real_sub_zero one_isReal, real_one_mul hs,
          real_zero_add hs, real_zero_mul (partFunc_apply_isReal hF),
          real_one_mul (partFunc_apply_isReal hF), real_zero_add (partFunc_apply_isReal hF)]
      exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (partFunc_apply_isReal hF))
    · by_cases hp_one : p = FUNCT_3.one
      · rw [hp_one, real_one_mul hr, XCMPLX_1.th14 one_isComplex, real_zero_mul hs,
            real_add_zero hr, real_one_mul (partFunc_apply_isReal hF),
            real_zero_mul (partFunc_apply_isReal hF), real_add_zero (partFunc_apply_isReal hF)]
        exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (partFunc_apply_isReal hF))
      · by_cases hrs : r = s
        · have hpc := XREAL_0.real_isComplex hp
          have h1p := XREAL_0.sub_isReal one_isReal hp
          have h1pc := XREAL_0.real_isComplex h1p
          have hsum_id : ∀ t, XREAL_0.isReal t → p *ᶜ t +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ t = t := by
            intro t ht
            have htc := XREAL_0.real_isComplex ht
            rw [XCMPLX_0.mul_comm hpc htc, XCMPLX_0.mul_comm h1pc htc,
                ← XCMPLX_1.th8 htc hpc h1pc,
                XCMPLX_0.add_comm hpc h1pc, ← XCMPLX_1.th27 one_isComplex hpc,
                XCMPLX_0.mul_comm htc one_isComplex, real_one_mul ht]
          rw [hrs, hsum_id s hs, hsum_id _ (partFunc_apply_isReal hF)]
          exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (partFunc_apply_isReal hF))
        · -- Core case: 0 < p < 1 and r ≠ s. WLOG via helper for x1 < x3.
          have hcore : ∀ x1 x3 q, XREAL_0.isReal x1 → XREAL_0.isReal x3 → XREAL_0.isReal q →
              (∅ : TarskiSet.{u}) <ᵉ q → q <ᵉ FUNCT_3.one →
              x1 ∈ XXREAL_1.closedInt a b → x3 ∈ XXREAL_1.closedInt a b → x1 <ᵉ x3 →
              FUNCT_1.apply F (q *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x3) ≤ᵉ
              q *ᶜ FUNCT_1.apply F x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ FUNCT_1.apply F x3 := by
            intro x1 x3 q hx1 hx3 hq hq0 hq1 h1I h3I h13
            have h1q : XREAL_0.isReal (FUNCT_3.one -ᶜ q) := XREAL_0.sub_isReal one_isReal hq
            have h1q0 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one -ᶜ q) := XREAL_1.th50 hq one_isReal hq1
            let x2 := q *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x3
            have hx2 : XREAL_0.isReal x2 := XREAL_0.add_isReal (XREAL_0.mul_isReal hq hx1) (XREAL_0.mul_isReal h1q hx3)
            have h2I : x2 ∈ XXREAL_1.closedInt a b :=
              real_convex_comb_mem_closedInt ha hb hq hq0.1 hq1.1 hx1 hx3 h1I h3I
            have hx1c := XREAL_0.real_isComplex hx1
            have hx2c := XREAL_0.real_isComplex hx2
            have hx3c := XREAL_0.real_isComplex hx3
            have hqc := XREAL_0.real_isComplex hq
            have h1qc := XREAL_0.real_isComplex h1q
            have hd13_pos : (∅ : TarskiSet.{u}) <ᵉ (x3 -ᶜ x1) := XREAL_1.th50 hx1 hx3 h13
            have hd13R := XREAL_0.sub_isReal hx3 hx1
            -- x2 - x1 = (1 - q) * (x3 - x1) > 0, x3 - x2 = q * (x3 - x1) > 0
            have hx2_sub_x1 : x2 -ᶜ x1 = (FUNCT_3.one -ᶜ q) *ᶜ (x3 -ᶜ x1) := by
              have h1 : x1 = q *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x1 := by
                rw [XCMPLX_0.mul_comm hqc hx1c, XCMPLX_0.mul_comm h1qc hx1c,
                    ← XCMPLX_1.th8 hx1c hqc h1qc, XCMPLX_0.add_comm hqc h1qc,
                    ← XCMPLX_1.th27 one_isComplex hqc, XCMPLX_0.mul_comm hx1c one_isComplex, real_one_mul hx1]
              rw [show x2 -ᶜ x1 = (q *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x3) -ᶜ (q *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x1) by rw [← h1],
                  XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hqc hx1c) (XCMPLX_0.mul_isComplex h1qc hx3c),
                  XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hqc hx1c) (XCMPLX_0.mul_isComplex h1qc hx1c),
                  add_sub_add_right (XCMPLX_0.mul_isComplex h1qc hx3c) (XCMPLX_0.mul_isComplex h1qc hx1c) (XCMPLX_0.mul_isComplex hqc hx1c),
                  ← XCMPLX_1.th40 h1qc hx3c hx1c]
            have hx3_sub_x2 : x3 -ᶜ x2 = q *ᶜ (x3 -ᶜ x1) := by
              have h3 : x3 = q *ᶜ x3 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x3 := by
                rw [XCMPLX_0.mul_comm hqc hx3c, XCMPLX_0.mul_comm h1qc hx3c,
                    ← XCMPLX_1.th8 hx3c hqc h1qc, XCMPLX_0.add_comm hqc h1qc,
                    ← XCMPLX_1.th27 one_isComplex hqc, XCMPLX_0.mul_comm hx3c one_isComplex, real_one_mul hx3]
              rw [show x3 -ᶜ x2 = (q *ᶜ x3 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x3) -ᶜ (q *ᶜ x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ x3) by rw [← h3],
                  add_sub_add_right (XCMPLX_0.mul_isComplex hqc hx3c) (XCMPLX_0.mul_isComplex hqc hx1c) (XCMPLX_0.mul_isComplex h1qc hx3c),
                  ← XCMPLX_1.th40 hqc hx3c hx1c]
            have h12 : x1 <ᵉ x2 := real_lt_of_sub_pos hx1 hx2 (hx2_sub_x1 ▸ XREAL_1.th129 h1q hd13R h1q0 hd13_pos)
            have h23 : x2 <ᵉ x3 := real_lt_of_sub_pos hx2 hx3 (hx3_sub_x2 ▸ XREAL_1.th129 hq hd13R hq0 hd13_pos)
            have hsl := hslope x1 x2 x3 hx1 hx2 hx3 h1I h2I h3I h12 h23
            -- Rewrite slopes as (F.x2 - F.x1)/(x2 - x1) ≤ (F.x3 - F.x2)/(x3 - x2)
            have hf1 := partFunc_apply_isReal hF (x := x1)
            have hf2 := partFunc_apply_isReal hF (x := x2)
            have hf3 := partFunc_apply_isReal hF (x := x3)
            have hf1c := XREAL_0.real_isComplex hf1
            have hf2c := XREAL_0.real_isComplex hf2
            have hf3c := XREAL_0.real_isComplex hf3
            have hd12_pos : (∅ : TarskiSet.{u}) <ᵉ (x2 -ᶜ x1) := XREAL_1.th50 hx1 hx2 h12
            have hd23_pos : (∅ : TarskiSet.{u}) <ᵉ (x3 -ᶜ x2) := XREAL_1.th50 hx2 hx3 h23
            have hd12R := XREAL_0.sub_isReal hx2 hx1
            have hd23R := XREAL_0.sub_isReal hx3 hx2
            have hd12c := XREAL_0.real_isComplex hd12R
            have hd23c := XREAL_0.real_isComplex hd23R
            have hd12_ne : x2 -ᶜ x1 ≠ ∅ := Ne.symm hd12_pos.2
            have hd23_ne : x3 -ᶜ x2 ≠ ∅ := Ne.symm hd23_pos.2
            have hsl' : (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) /ᶜ (x2 -ᶜ x1) ≤ᵉ
                (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) /ᶜ (x3 -ᶜ x2) := by
              rw [← XCMPLX_1.th191 (XCMPLX_0.sub_isComplex hf2c hf1c) hd12c,
                  XCMPLX_1.th142 hf2c hf1c, XCMPLX_1.th142 hx2c hx1c,
                  ← XCMPLX_1.th191 (XCMPLX_0.sub_isComplex hf3c hf2c) hd23c,
                  XCMPLX_1.th142 hf3c hf2c, XCMPLX_1.th142 hx3c hx2c]
              exact hsl
            -- Multiply by (x2 - x1) * (x3 - x2) > 0:
            have hmul := XREAL_1.th64
              (XREAL_0.div_isReal (XREAL_0.sub_isReal hf2 hf1) hd12R)
              (XREAL_0.div_isReal (XREAL_0.sub_isReal hf3 hf2) hd23R)
              (XREAL_0.mul_isReal hd12R hd23R) hsl'
              (XREAL_1.th129 hd12R hd23R hd12_pos hd23_pos).1
            have hL1 : ((FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) /ᶜ (x2 -ᶜ x1)) *ᶜ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) =
                (x3 -ᶜ x2) *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) := by
              rw [XCMPLX_1.th4 (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex hf2c hf1c) hd12c) hd12c hd23c,
                  XCMPLX_1.th87 (XCMPLX_0.sub_isComplex hf2c hf1c) hd12c hd12_ne,
                  XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex hf2c hf1c) hd23c]
            have hR1 : ((FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) /ᶜ (x3 -ᶜ x2)) *ᶜ ((x2 -ᶜ x1) *ᶜ (x3 -ᶜ x2)) =
                (x2 -ᶜ x1) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) := by
              rw [XCMPLX_0.mul_comm hd12c hd23c,
                  XCMPLX_1.th4 (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex hf3c hf2c) hd23c) hd23c hd12c,
                  XCMPLX_1.th87 (XCMPLX_0.sub_isComplex hf3c hf2c) hd23c hd23_ne,
                  XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex hf3c hf2c) hd12c]
            rw [hL1, hR1, hx3_sub_x2, hx2_sub_x1] at hmul
            -- Divide both sides by (x3 - x1) > 0:
            have hd13c := XREAL_0.real_isComplex hd13R
            have hd13_ne : x3 -ᶜ x1 ≠ ∅ := Ne.symm hd13_pos.2
            have hdiv2 := XREAL_1.th72
              (XREAL_0.mul_isReal (XREAL_0.mul_isReal h1q hd13R) (XREAL_0.sub_isReal hf3 hf2))
              (XREAL_0.mul_isReal (XREAL_0.mul_isReal hq hd13R) (XREAL_0.sub_isReal hf2 hf1))
              hd13R hd13_pos.1 hmul
            have hL2 : ((q *ᶜ (x3 -ᶜ x1)) *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1)) /ᶜ (x3 -ᶜ x1) =
                q *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) := by
              rw [← XCMPLX_1.th4 hqc hd13c (XCMPLX_0.sub_isComplex hf2c hf1c),
                  XCMPLX_0.mul_comm hd13c (XCMPLX_0.sub_isComplex hf2c hf1c),
                  XCMPLX_1.th4 hqc (XCMPLX_0.sub_isComplex hf2c hf1c) hd13c,
                  ← XCMPLX_1.th89 (XCMPLX_0.mul_isComplex hqc (XCMPLX_0.sub_isComplex hf2c hf1c)) hd13c hd13_ne]
            have hR2 : (((FUNCT_3.one -ᶜ q) *ᶜ (x3 -ᶜ x1)) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2)) /ᶜ (x3 -ᶜ x1) =
                (FUNCT_3.one -ᶜ q) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) := by
              rw [← XCMPLX_1.th4 h1qc hd13c (XCMPLX_0.sub_isComplex hf3c hf2c),
                  XCMPLX_0.mul_comm hd13c (XCMPLX_0.sub_isComplex hf3c hf2c),
                  XCMPLX_1.th4 h1qc (XCMPLX_0.sub_isComplex hf3c hf2c) hd13c,
                  ← XCMPLX_1.th89 (XCMPLX_0.mul_isComplex h1qc (XCMPLX_0.sub_isComplex hf3c hf2c)) hd13c hd13_ne]
            rw [hL2, hR2] at hdiv2
            -- Add q * F.x1 + (1 - q) * F.x2 to both sides:
            have hadd := XREAL_1.th7
              (XREAL_0.mul_isReal hq (XREAL_0.sub_isReal hf2 hf1))
              (XREAL_0.mul_isReal h1q (XREAL_0.sub_isReal hf3 hf2))
              (XREAL_0.add_isReal (XREAL_0.mul_isReal hq hf1) (XREAL_0.mul_isReal h1q hf2))
              (XREAL_0.add_isReal (XREAL_0.mul_isReal hq hf1) (XREAL_0.mul_isReal h1q hf2))
              hdiv2 (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.add_isReal (XREAL_0.mul_isReal hq hf1) (XREAL_0.mul_isReal h1q hf2))))
            have hL3 : q *ᶜ (FUNCT_1.apply F x2 -ᶜ FUNCT_1.apply F x1) +ᶜ
                (q *ᶜ FUNCT_1.apply F x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ FUNCT_1.apply F x2) =
                FUNCT_1.apply F x2 := by
              rw [XCMPLX_1.th40 hqc hf2c hf1c,
                  XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hqc hf2c) (XCMPLX_0.mul_isComplex hqc hf1c))
                    (XCMPLX_0.mul_isComplex hqc hf1c) (XCMPLX_0.mul_isComplex h1qc hf2c),
                  ← XCMPLX_1.th27 (XCMPLX_0.mul_isComplex hqc hf2c) (XCMPLX_0.mul_isComplex hqc hf1c),
                  XCMPLX_0.mul_comm hqc hf2c, XCMPLX_0.mul_comm h1qc hf2c,
                  ← XCMPLX_1.th8 hf2c hqc h1qc, XCMPLX_0.add_comm hqc h1qc,
                  ← XCMPLX_1.th27 one_isComplex hqc, XCMPLX_0.mul_comm hf2c one_isComplex, real_one_mul hf2]
            have hR3 : (FUNCT_3.one -ᶜ q) *ᶜ (FUNCT_1.apply F x3 -ᶜ FUNCT_1.apply F x2) +ᶜ
                (q *ᶜ FUNCT_1.apply F x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ FUNCT_1.apply F x2) =
                q *ᶜ FUNCT_1.apply F x1 +ᶜ (FUNCT_3.one -ᶜ q) *ᶜ FUNCT_1.apply F x3 := by
              rw [XCMPLX_1.th40 h1qc hf3c hf2c,
                  XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hqc hf1c) (XCMPLX_0.mul_isComplex h1qc hf2c),
                  XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex h1qc hf3c) (XCMPLX_0.mul_isComplex h1qc hf2c))
                    (XCMPLX_0.mul_isComplex h1qc hf2c) (XCMPLX_0.mul_isComplex hqc hf1c),
                  ← XCMPLX_1.th27 (XCMPLX_0.mul_isComplex h1qc hf3c) (XCMPLX_0.mul_isComplex h1qc hf2c),
                  XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex h1qc hf3c) (XCMPLX_0.mul_isComplex hqc hf1c)]
            rwa [hL3, hR3] at hadd
          rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hr) (XREAL_0.real_isExtReal hs) with hle | hle
          · exact hcore r s p hr hs hp ⟨hp0, Ne.symm hp_zero⟩ ⟨hp1, hp_one⟩ hrI hsI ⟨hle, hrs⟩
          · have h1p := XREAL_0.sub_isReal one_isReal hp
            have h1p0 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one -ᶜ p) := XREAL_1.th50 hp one_isReal ⟨hp1, hp_one⟩
            have h1p1 : (FUNCT_3.one -ᶜ p) <ᵉ FUNCT_3.one :=
              XREAL_1.th44 hp one_isReal ⟨hp0, Ne.symm hp_zero⟩
            have h11p : FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ p) = p :=
              XCMPLX_1.th18 one_isComplex (XREAL_0.real_isComplex hp)
            have h := hcore s r (FUNCT_3.one -ᶜ p) hs hr h1p h1p0 h1p1 hsI hrI ⟨hle, Ne.symm hrs⟩
            rw [h11p, XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex h1p) (XREAL_0.real_isComplex hs))
                  (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex hp) (XREAL_0.real_isComplex hr)),
                XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex h1p) (XREAL_0.real_isComplex (partFunc_apply_isReal hF)))
                  (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex hp) (XREAL_0.real_isComplex (partFunc_apply_isReal hF)))] at h
            exact h

/-- RFUNCT_3:54: F is_convex_on X ∧ Y ⊆ X → F is_convex_on Y. -/
theorem th54 {F X Y : TarskiSet.{u}} (_hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hconv : isConvexOn F X) (hsub : Y ⊆ X) : isConvexOn F Y :=
  ⟨XBOOLE_1.th1 hsub hconv.1,
   fun p hp hp0 hp1 r s hr hs hrY hsY hcY =>
     hconv.2 p hp hp0 hp1 r s hr hs (hsub r hrY) (hsub s hsY) (hsub _ hcY)⟩

/-- RFUNCT_3:55: F is_convex_on X ↔ F - r is_convex_on X. -/
theorem th55 {F X r : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) :
    isConvexOn F X ↔ isConvexOn (VALUED_1.fsubr F r) X := by
  have hrc := XREAL_0.real_isComplex hr
  obtain ⟨hdom, happ⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) hrc
  have hshift : ∀ p u v, XREAL_0.isReal p → XREAL_0.isReal u → XREAL_0.isReal v →
      p *ᶜ (u -ᶜ r) +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ (v -ᶜ r) = (p *ᶜ u +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ v) -ᶜ r := by
    intro p u v hp hu hv
    have hpc := XREAL_0.real_isComplex hp
    have h1p := XREAL_0.sub_isReal one_isReal hp
    have h1pc := XREAL_0.real_isComplex h1p
    have huc := XREAL_0.real_isComplex hu
    have hvc := XREAL_0.real_isComplex hv
    rw [XCMPLX_1.th40 hpc huc hrc, XCMPLX_1.th40 h1pc hvc hrc,
        XCMPLX_0.def8 (p *ᶜ u) (p *ᶜ r), XCMPLX_0.def8 ((FUNCT_3.one -ᶜ p) *ᶜ v) ((FUNCT_3.one -ᶜ p) *ᶜ r),
        XCMPLX_0.def8 (p *ᶜ u +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ v) r]
    have hpr : p *ᶜ r +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ r = r := by
      rw [XCMPLX_0.mul_comm hpc hrc, XCMPLX_0.mul_comm h1pc hrc,
          ← XCMPLX_1.th8 hrc hpc h1pc, XCMPLX_0.add_comm hpc h1pc,
          ← XCMPLX_1.th27 one_isComplex hpc, XCMPLX_0.mul_comm hrc one_isComplex, real_one_mul hr]
    have hneg_r : -ᶜ r = (-ᶜ (p *ᶜ r)) +ᶜ (-ᶜ ((FUNCT_3.one -ᶜ p) *ᶜ r)) := by
      have h1 := XCMPLX_1.th160 (XCMPLX_0.mul_isComplex hpc hrc) (XCMPLX_0.mul_isComplex h1pc hrc)
      rw [hpr, XCMPLX_0.def8 (-ᶜ ((FUNCT_3.one -ᶜ p) *ᶜ r)) (p *ᶜ r),
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex h1pc hrc))
            (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hpc hrc))] at h1
      exact h1
    rw [hneg_r]
    have hA := XCMPLX_0.mul_isComplex hpc huc
    have hB := XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hpc hrc)
    have hC := XCMPLX_0.mul_isComplex h1pc hvc
    have hD := XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex h1pc hrc)
    rw [← XCMPLX_1.th1 hA hB (XCMPLX_0.add_isComplex hC hD),
        XCMPLX_1.th1 hB hC hD, XCMPLX_0.add_comm hB hC,
        ← XCMPLX_1.th1 hC hB hD, XCMPLX_1.th1 hA hC (XCMPLX_0.add_isComplex hB hD)]
  constructor
  · rintro ⟨hX, hconv⟩
    refine ⟨hdom ▸ hX, fun p hp hp0 hp1 x y hx hy hxX hyX hcX => ?_⟩
    rw [happ _ (hX _ hcX), happ _ (hX _ hxX), happ _ (hX _ hyX),
        hshift p _ _ hp (partFunc_apply_isReal hF) (partFunc_apply_isReal hF)]
    exact (XREAL_1.th9 (partFunc_apply_isReal hF)
      (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
        (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF)))
      hr).mp (hconv p hp hp0 hp1 x y hx hy hxX hyX hcX)
  · rintro ⟨hX, hconv⟩
    have hX' : X ⊆ RELAT_1.dom F := hdom ▸ hX
    refine ⟨hX', fun p hp hp0 hp1 x y hx hy hxX hyX hcX => ?_⟩
    have h := hconv p hp hp0 hp1 x y hx hy hxX hyX hcX
    rw [happ _ (hX' _ hcX), happ _ (hX' _ hxX), happ _ (hX' _ hyX),
        hshift p _ _ hp (partFunc_apply_isReal hF) (partFunc_apply_isReal hF)] at h
    have hadd := XREAL_1.th7
      (XREAL_0.sub_isReal (partFunc_apply_isReal hF) hr)
      (XREAL_0.sub_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
        (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF))) hr)
      hr hr h (XXREAL_0.le_refl (XREAL_0.real_isExtReal hr))
    rwa [← XCMPLX_1.th27 (XREAL_0.real_isComplex (partFunc_apply_isReal hF)) hrc,
         ← XCMPLX_1.th27 (XREAL_0.real_isComplex (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
           (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF)))) hrc] at hadd

/-- RFUNCT_3:56: 0 < r → (F is_convex_on X ↔ r(#)F is_convex_on X). -/
theorem th56 {F X r : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    isConvexOn F X ↔ isConvexOn (VALUED_1.smul r F) X := by
  have hrc := XREAL_0.real_isComplex hr
  have hscale : ∀ p u v, XREAL_0.isReal p → XREAL_0.isReal u → XREAL_0.isReal v →
      p *ᶜ (r *ᶜ u) +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ (r *ᶜ v) =
      r *ᶜ (p *ᶜ u +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ v) := by
    intro p u v hp hu hv
    have hpc := XREAL_0.real_isComplex hp
    have h1pc := XREAL_0.real_isComplex (XREAL_0.sub_isReal one_isReal hp)
    have huc := XREAL_0.real_isComplex hu
    have hvc := XREAL_0.real_isComplex hv
    rw [XCMPLX_1.th8 hrc (XCMPLX_0.mul_isComplex hpc huc) (XCMPLX_0.mul_isComplex h1pc hvc),
        XCMPLX_1.th4 hpc hrc huc, XCMPLX_0.mul_comm hpc hrc, ← XCMPLX_1.th4 hrc hpc huc,
        XCMPLX_1.th4 h1pc hrc hvc, XCMPLX_0.mul_comm h1pc hrc, ← XCMPLX_1.th4 hrc h1pc hvc]
  constructor
  · rintro ⟨hX, hconv⟩
    refine ⟨by rw [VALUED_1.def5_dom]; exact hX, fun p hp hp0 hp1 x y hx hy hxX hyX hcX => ?_⟩
    rw [VALUED_1.th6 hrc, VALUED_1.th6 hrc, VALUED_1.th6 hrc,
        hscale p _ _ hp (partFunc_apply_isReal hF) (partFunc_apply_isReal hF)]
    have h := XREAL_1.th64 (partFunc_apply_isReal hF)
      (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
        (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF)))
      hr (hconv p hp hp0 hp1 x y hx hy hxX hyX hcX) hr0.1
    rwa [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (partFunc_apply_isReal hF)) hrc,
         XCMPLX_0.mul_comm (XREAL_0.real_isComplex (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
           (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF)))) hrc] at h
  · rintro ⟨hX, hconv⟩
    rw [VALUED_1.def5_dom] at hX
    refine ⟨hX, fun p hp hp0 hp1 x y hx hy hxX hyX hcX => ?_⟩
    have h := hconv p hp hp0 hp1 x y hx hy hxX hyX hcX
    rw [VALUED_1.th6 hrc, VALUED_1.th6 hrc, VALUED_1.th6 hrc,
        hscale p _ _ hp (partFunc_apply_isReal hF) (partFunc_apply_isReal hF)] at h
    have hdiv := XREAL_1.th72
      (XREAL_0.mul_isReal hr (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
        (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF))))
      (XREAL_0.mul_isReal hr (partFunc_apply_isReal hF))
      hr hr0.1 h
    have hne : r ≠ ∅ := Ne.symm hr0.2
    rw [XCMPLX_0.mul_comm hrc (XREAL_0.real_isComplex (partFunc_apply_isReal hF)),
        ← XCMPLX_1.th89 (XREAL_0.real_isComplex (partFunc_apply_isReal hF)) hrc hne,
        XCMPLX_0.mul_comm hrc (XREAL_0.real_isComplex (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
          (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF)))),
        ← XCMPLX_1.th89 (XREAL_0.real_isComplex (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF))
          (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hp) (partFunc_apply_isReal hF)))) hrc hne] at hdiv
    exact hdiv

/-- RFUNCT_3:57: X ⊆ dom F → (0(#)F) is_convex_on X. -/
theorem th57 {F X : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hX : X ⊆ RELAT_1.dom F) : isConvexOn (VALUED_1.smul (∅ : TarskiSet.{u}) F) X := by
  refine ⟨by rw [VALUED_1.def5_dom]; exact hX, fun p hp _ _ x y _ _ _ _ _ => ?_⟩
  rw [VALUED_1.th6 zero_isComplex, VALUED_1.th6 zero_isComplex, VALUED_1.th6 zero_isComplex,
      real_zero_mul (partFunc_apply_isReal hF), real_zero_mul (partFunc_apply_isReal hF),
      real_zero_mul (partFunc_apply_isReal hF), real_mul_zero hp,
      real_mul_zero (XREAL_0.sub_isReal one_isReal hp), real_zero_add zero_isReal]
  exact XXREAL_0.le_refl zero_isExtReal

/-- RFUNCT_3:58: F is_convex_on X ∧ G is_convex_on X → (F + G) is_convex_on X. -/
theorem th58 {F G X : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hG : PARTFUN1.isPartFunc G NUMBERS.REAL NUMBERS.REAL)
    (hcF : isConvexOn F X) (hcG : isConvexOn G X) :
    isConvexOn (VALUED_1.fadd F G) X := by
  have hdom : X ⊆ RELAT_1.dom (VALUED_1.fadd F G) := by
    rw [VALUED_1.def1_dom]
    exact fun x hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hcF.1 x hx, hcG.1 x hx⟩
  refine ⟨hdom, fun p hp hp0 hp1 x y hx hy hxX hyX hcX => ?_⟩
  rw [VALUED_1.def1_apply (hdom _ hcX), VALUED_1.def1_apply (hdom _ hxX),
      VALUED_1.def1_apply (hdom _ hyX)]
  have h1 := hcF.2 p hp hp0 hp1 x y hx hy hxX hyX hcX
  have h2 := hcG.2 p hp hp0 hp1 x y hx hy hxX hyX hcX
  have hpc := XREAL_0.real_isComplex hp
  have h1p := XREAL_0.sub_isReal one_isReal hp
  have h1pc := XREAL_0.real_isComplex h1p
  have hf1c := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := x))
  have hf2c := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := y))
  have hg1c := XREAL_0.real_isComplex (partFunc_apply_isReal hG (x := x))
  have hg2c := XREAL_0.real_isComplex (partFunc_apply_isReal hG (x := y))
  have hsum := XREAL_1.th7 (partFunc_apply_isReal hF)
    (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hF)) (XREAL_0.mul_isReal h1p (partFunc_apply_isReal hF)))
    (partFunc_apply_isReal hG)
    (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (partFunc_apply_isReal hG)) (XREAL_0.mul_isReal h1p (partFunc_apply_isReal hG)))
    h1 h2
  have hrearr : (p *ᶜ FUNCT_1.apply F x +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ FUNCT_1.apply F y) +ᶜ
      (p *ᶜ FUNCT_1.apply G x +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ FUNCT_1.apply G y) =
      p *ᶜ (FUNCT_1.apply F x +ᶜ FUNCT_1.apply G x) +ᶜ
      (FUNCT_3.one -ᶜ p) *ᶜ (FUNCT_1.apply F y +ᶜ FUNCT_1.apply G y) := by
    rw [XCMPLX_1.th8 hpc hf1c hg1c, XCMPLX_1.th8 h1pc hf2c hg2c]
    have hA := XCMPLX_0.mul_isComplex hpc hf1c
    have hB := XCMPLX_0.mul_isComplex h1pc hf2c
    have hC := XCMPLX_0.mul_isComplex hpc hg1c
    have hD := XCMPLX_0.mul_isComplex h1pc hg2c
    rw [← XCMPLX_1.th1 hA hB (XCMPLX_0.add_isComplex hC hD),
        XCMPLX_1.th1 hB hC hD, XCMPLX_0.add_comm hB hC,
        ← XCMPLX_1.th1 hC hB hD, XCMPLX_1.th1 hA hC (XCMPLX_0.add_isComplex hB hD)]
  rwa [hrearr] at hsum

/-- RFUNCT_3:59 (Th59): F is_convex_on X → max+(F - r) is_convex_on X. -/
theorem th59 {F X r : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hconv : isConvexOn F X) :
    isConvexOn (maxPosF (VALUED_1.fsubr F r)) X := by
  have hFr : PARTFUN1.isPartFunc (VALUED_1.fsubr F r) NUMBERS.REAL NUMBERS.REAL := by
    obtain ⟨hdom, happ⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) (XREAL_0.real_isComplex hr)
    refine partFunc_mk (VALUED_1.fsubr_isFunction F r) (hdom ▸ partFunc_dom_sub hF) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fsubr_isFunction F r).2).mp hy
    rw [happ x (hdom ▸ hx)]
    exact XREAL_0.sub_isReal (partFunc_apply_isReal hF) hr
  have hcFr := (th55 hF hr).mp hconv
  have hdom : X ⊆ RELAT_1.dom (maxPosF (VALUED_1.fsubr F r)) := by
    rw [def10_dom]; exact hcFr.1
  refine ⟨hdom, fun p hp hp0 hp1 x y hx hy hxX hyX hcX => ?_⟩
  rw [def10_apply (hcFr.1 _ hcX), def10_apply (hcFr.1 _ hxX), def10_apply (hcFr.1 _ hyX)]
  have h1p := XREAL_0.sub_isReal one_isReal hp
  have h1p0 := real_one_sub_nonneg hp hp1
  have hFx := partFunc_apply_isReal hFr (x := x)
  have hFy := partFunc_apply_isReal hFr (x := y)
  have hFc := partFunc_apply_isReal hFr (x := p *ᶜ x +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ y)
  have hcomb_le := hcFr.2 p hp hp0 hp1 x y hx hy hxX hyX hcX
  -- max+(F_r(comb)) ≤ max+(p*F_r(x) + (1-p)*F_r(y)) ≤ max+(p*F_r(x)) + max+((1-p)*F_r(y)) = p*max+(F_r(x)) + (1-p)*max+(F_r(y))
  have hstep1 : maxPos (FUNCT_1.apply (VALUED_1.fsubr F r) (p *ᶜ x +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ y)) ≤ᵉ
      maxPos (p *ᶜ FUNCT_1.apply (VALUED_1.fsubr F r) x +ᶜ (FUNCT_3.one -ᶜ p) *ᶜ FUNCT_1.apply (VALUED_1.fsubr F r) y) := by
    have hR := XREAL_0.add_isReal (XREAL_0.mul_isReal hp hFx) (XREAL_0.mul_isReal h1p hFy)
    rcases XXREAL_0.le_connected zero_isExtReal (XREAL_0.real_isExtReal hFc) with hge | hle
    · rw [maxPos_of_nonneg hFc hge]
      exact XXREAL_0.th2 (XREAL_0.real_isExtReal hFc) (XREAL_0.real_isExtReal hR)
        (XREAL_0.real_isExtReal (maxPos_isReal hR)) hcomb_le (le_maxPos hR)
    · rw [maxPos_of_nonpos hFc hle]; exact maxPos_nonneg hR
  have hstep2 := th5 (XREAL_0.mul_isReal hp hFx) (XREAL_0.mul_isReal h1p hFy)
  rw [th4 hp hFx hp0, th4 h1p hFy h1p0] at hstep2
  exact XXREAL_0.th2 (XREAL_0.real_isExtReal (maxPos_isReal hFc))
    (XREAL_0.real_isExtReal (maxPos_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal hp hFx) (XREAL_0.mul_isReal h1p hFy))))
    (XREAL_0.real_isExtReal (XREAL_0.add_isReal (XREAL_0.mul_isReal hp (maxPos_isReal hFx)) (XREAL_0.mul_isReal h1p (maxPos_isReal hFy))))
    hstep1 hstep2

/-- RFUNCT_3:60: F is_convex_on X → max+(F) is_convex_on X. -/
theorem th60 {F X : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F NUMBERS.REAL NUMBERS.REAL)
    (hconv : isConvexOn F X) : isConvexOn (maxPosF F) X := by
  have h := th59 hF zero_isReal hconv
  rwa [th48 (nonempty_of_mem zero_isReal) hF] at h

/-- RFUNCT_3:61 (Th61): id(REAL) is_convex_on REAL. -/
theorem th61 : isConvexOn (RELAT_1.id NUMBERS.REAL) NUMBERS.REAL := by
  refine ⟨by rw [(RELAT_1.th45 (X := NUMBERS.REAL)).1], ?_⟩
  intro p _ _ _ r s hr hs _ _ hc
  rw [FUNCT_1.th18 hc, FUNCT_1.th18 hr, FUNCT_1.th18 hs]
  exact XXREAL_0.le_refl (XREAL_0.real_isExtReal hc)

/-- RFUNCT_3:62: max+(id(REAL) - r) is_convex_on REAL. -/
theorem th62 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    isConvexOn (maxPosF (VALUED_1.fsubr (RELAT_1.id NUMBERS.REAL) r)) NUMBERS.REAL := by
  have hid : PARTFUN1.isPartFunc (RELAT_1.id NUMBERS.REAL) NUMBERS.REAL NUMBERS.REAL :=
    partFunc_mk (FUNCT_1.id_isFunction NUMBERS.REAL)
      (by rw [(RELAT_1.th45 (X := NUMBERS.REAL)).1])
      (by rw [(RELAT_1.th45 (X := NUMBERS.REAL)).2])
  exact th59 hid hr th61


-- ============================================================================
-- Section 5: Def13 (FinS), Theorems 63–76, Def14 (Sum(F, X)), Theorems 77–84
-- ============================================================================

private theorem fiberwise_rng_eq {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hfg : CLASSES1.areFiberwiseEquipotent F G) :
    RELAT_1.rng F = RELAT_1.rng G :=
  CLASSES1.th75 hF hG hfg

private theorem fiberwise_symm {F G : TarskiSet.{u}}
    (h : CLASSES1.areFiberwiseEquipotent F G) :
    CLASSES1.areFiberwiseEquipotent G F :=
  fun x => (h x).symm

private theorem fiberwise_trans {F G H : TarskiSet.{u}}
    (h1 : CLASSES1.areFiberwiseEquipotent F G)
    (h2 : CLASSES1.areFiberwiseEquipotent G H) :
    CLASSES1.areFiberwiseEquipotent F H :=
  fun x => (h1 x).trans (h2 x)

private theorem fiberwise_refl (F : TarskiSet.{u}) :
    CLASSES1.areFiberwiseEquipotent F F :=
  fun _ => rfl

private theorem inter_mono_right {A B C : TarskiSet.{u}} (h : B ⊆ C) : A ∩ B ⊆ A ∩ C :=
  fun x hx => let ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx; (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h x h2⟩

private theorem inter_sub_right {X Y : TarskiSet.{u}} : X ∩ Y ⊆ Y :=
  fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2

private theorem union_sub_right {X Y : TarskiSet.{u}} : Y ⊆ X ∪ Y :=
  fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)

private theorem inter_empty_right (X : TarskiSet.{u}) : X ∩ (∅ : TarskiSet.{u}) = ∅ :=
  eq_of_mem fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ _).mp h).2, fun h => absurd h (not_mem_empty x)⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (eq_of_mem fun x => ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun h0 => absurd h0 (not_mem_empty x)⟩)

private theorem rel_eq_empty_of_dom_empty {R : TarskiSet.{u}}
    (hR : RELAT_1.isRelation R) (h : RELAT_1.dom R = ∅) : R = ∅ := by
  apply eq_of_mem; intro p
  refine ⟨fun hp => ?_, fun h0 => absurd h0 (not_mem_empty p)⟩
  obtain ⟨x, y, rfl⟩ := hR p hp
  have hx : x ∈ RELAT_1.dom R := (RELAT_1.dom_iff R x).mpr ⟨y, hp⟩
  rw [h] at hx; exact absurd hx (not_mem_empty x)

private theorem card_eq_empty_iff {X : TarskiSet.{u}} : CARD_1.card X = ∅ ↔ X = ∅ := by
  constructor
  · intro h
    have heq := CARD_1.def2 X
    rw [h] at heq
    obtain ⟨Z, hZ⟩ := heq
    apply eq_of_mem; intro x
    refine ⟨fun hx => ?_, fun h0 => absurd h0 (not_mem_empty x)⟩
    obtain ⟨y, hy, _⟩ := hZ.1 x hx
    exact absurd hy (not_mem_empty y)
  · rintro rfl; exact CARD_1.th27

private theorem equipotent_finite {X Y : TarskiSet.{u}}
    (hX : FINSET_1.isFinite X) (heq : TARSKI.are_equipotent X Y) :
    FINSET_1.isFinite Y := by
  have hcard : CARD_1.card Y = CARD_1.card X := ((CARD_1.th5 X Y).mp heq).symm
  have hcN : ORDINAL1.isNatural (CARD_1.card Y) := hcard ▸ finite_card_isNatural hX
  obtain ⟨W, hW1, hW2, hW3⟩ := CARD_1.def2 Y
  let f := VALUED_1.mkFun (CARD_1.card Y) (fun k =>
    if hk : k ∈ CARD_1.card Y then Classical.choose (hW2 k hk) else ∅)
  refine ⟨f, VALUED_1.mkFun_isFunction _ _, ?_, by rw [VALUED_1.mkFun_dom]; exact hcN⟩
  apply eq_of_mem; intro y
  constructor
  · intro hy
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
    rw [VALUED_1.mkFun_dom] at hk
    rw [VALUED_1.mkFun_apply hk, dite_eq_left hk]
    exact (Classical.choose_spec (hW2 k hk)).1
  · intro hy
    obtain ⟨k, hk, hWk⟩ := hW1 y hy
    refine (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mpr ⟨k, by rw [VALUED_1.mkFun_dom]; exact hk, ?_⟩
    rw [VALUED_1.mkFun_apply hk, dite_eq_left hk]
    have hsp := Classical.choose_spec (hW2 k hk)
    exact ((hW3 _ _ _ _ hsp.2 hWk).mpr rfl).symm

private theorem constSeq_dom {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (a : TarskiSet.{u}) :
    RELAT_1.dom (FINSEQ_2.constSeq i a) = FINSEQ_1.Seg i := by
  rw [← FINSEQ_1.def3 (FINSEQ_2.constSeq_isFinSequence hi a), FINSEQ_2.constSeq_len hi a]

private theorem finS_exists {D F X : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X))) :
    ∃ R, FINSEQ_1.isFinSequenceOf NUMBERS.REAL R ∧ VALUED_0.isNonIncreasing R ∧
      CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F X) R := by
  have hFX_fun : FUNCT_1.isFunction (RELAT_1.restrict F X) := FUNCT_1.restrict_isFunction hF.1
  have hFX_dom : RELAT_1.restrict (RELAT_1.restrict F X) (RELAT_1.dom (RELAT_1.restrict F X)) =
      RELAT_1.restrict F X := by
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hFX_fun) hFX_fun ?_ ?_
    · rw [RELAT_1.th61, inter_self]
    · intro x hx
      rw [RELAT_1.th61, inter_self] at hx
      exact FUNCT_1.th49 hFX_fun.2 hx
  obtain ⟨f, hfs, hfeq⟩ := RFINSEQ.th5 hFX_fun hfin
  rw [hFX_dom] at hfeq
  have hf_real : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f := by
    refine ⟨hfs, ?_⟩
    rw [← fiberwise_rng_eq hFX_fun hfs.1 hfeq]
    exact XBOOLE_1.th1 RELAT_1.th70 (partFunc_isRealValued hF)
  obtain ⟨R, hRof, hRni, hfR⟩ := RFINSEQ.th22 hf_real
  exact ⟨R, hRof, hRni, fiberwise_trans hfeq hfR⟩

/-- RFUNCT_3:def 13 (Def13): FinS(F, X) — the unique non-increasing FinSequence of REAL
fiberwise equipotent to F | X (when dom(F | X) is finite). -/
noncomputable def FinS (F X : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ R, FINSEQ_1.isFinSequenceOf NUMBERS.REAL R ∧ VALUED_0.isNonIncreasing R ∧
      CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F X) R
  then Classical.choose h
  else (∅ : TarskiSet.{u})

theorem def13_spec {D F X : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X))) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FinS F X) ∧
    VALUED_0.isNonIncreasing (FinS F X) ∧
    CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F X) (FinS F X) := by
  have hex := finS_exists hF hfin
  unfold FinS
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem def13_unique {D F X R : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hRof : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hRni : VALUED_0.isNonIncreasing R)
    (hReq : CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F X) R) :
    FinS F X = R := by
  obtain ⟨h1, h2, h3⟩ := def13_spec hF hfin
  exact RFINSEQ.th23 h1 hRof h2 hRni (fiberwise_trans (fiberwise_symm h3) hReq)

/-- RFUNCT_3:63 (Th63): dom(F|X) is finite → FinS(F, dom(F|X)) = FinS(F, X). -/
theorem th63 {D F X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X))) :
    FinS F (RELAT_1.dom (RELAT_1.restrict F X)) = FinS F X := by
  have hrestrict_eq : RELAT_1.restrict F (RELAT_1.dom (RELAT_1.restrict F X)) = RELAT_1.restrict F X := by
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hF.1) (FUNCT_1.restrict_isFunction hF.1) ?_ ?_
    · rw [RELAT_1.th61, RELAT_1.th61, ← XBOOLE_1.th16, inter_self]
    · intro x hx
      rw [RELAT_1.th61] at hx
      obtain ⟨_, hx1⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      have hxX : x ∈ X := by rw [RELAT_1.th61] at hx1; exact ((XBOOLE_0.def4 _ _ _).mp hx1).2
      rw [FUNCT_1.th49 hF.1.2 hx1, FUNCT_1.th49 hF.1.2 hxX]
  obtain ⟨h1, h2, h3⟩ := def13_spec hF hfin
  exact def13_unique hF (hrestrict_eq.symm ▸ hfin) h1 h2 (hrestrict_eq.symm ▸ h3)

/-- RFUNCT_3:64 (Th64): dom(F|X) is finite → FinS(F|X, X) = FinS(F, X). -/
theorem th64 {D F X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X))) :
    FinS (RELAT_1.restrict F X) X = FinS F X := by
  have hFX : PARTFUN1.isPartFunc (RELAT_1.restrict F X) D NUMBERS.REAL :=
    partFunc_mk (FUNCT_1.restrict_isFunction hF.1)
      (XBOOLE_1.th1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th17) (partFunc_dom_sub hF))
      (XBOOLE_1.th1 RELAT_1.th70 (partFunc_isRealValued hF))
  have hrr : RELAT_1.restrict (RELAT_1.restrict F X) X = RELAT_1.restrict F X := by
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hFX.1) hFX.1 ?_ ?_
    · rw [RELAT_1.th61, RELAT_1.th61, XBOOLE_1.th16, inter_self]
    · intro x hx
      rw [RELAT_1.th61] at hx
      exact FUNCT_1.th49 hFX.1.2 ((XBOOLE_0.def4 _ _ _).mp hx).2
  obtain ⟨h1, h2, h3⟩ := def13_spec hF hfin
  exact def13_unique hFX (hrr.symm ▸ hfin) h1 h2 (hrr.symm ▸ h3)

private theorem fiberwise_concat_singleton {F G r : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequence F) (hG : FUNCT_1.isFunction G)
    (hfin : FINSET_1.isFinite (RELAT_1.dom G))
    {d : TarskiSet.{u}} (hd : d ∈ RELAT_1.dom G) (hGd : FUNCT_1.apply G d = r)
    (heq : CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict G (RELAT_1.dom G \ TARSKI.singleton d)) F) :
    CLASSES1.areFiberwiseEquipotent (FINSEQ_1.concat F (FINSEQ_1.singletonSeq r)) G := by
  intro y
  unfold RELAT_1.Coim
  have hcat_fs := FINSEQ_1.concat_isFinSequence hF (FINSEQ_1.singletonSeq_isFinSequence r)
  have hGsub_fun : FUNCT_1.isFunction (RELAT_1.restrict G (RELAT_1.dom G \ TARSKI.singleton d)) :=
    FUNCT_1.restrict_isFunction hG
  -- Compare Coim (F ^ <*r*>) y with Coim F y and Coim G y with Coim (G | (dom G \ {d})) y
  have hcoim_Gsub : RELAT_1.invimage (RELAT_1.restrict G (RELAT_1.dom G \ TARSKI.singleton d)) (TARSKI.singleton y) =
      RELAT_1.invimage G (TARSKI.singleton y) \ TARSKI.singleton d := by
    apply eq_of_mem; intro x
    rw [preimage_singleton_iff hGsub_fun, XBOOLE_0.def5, preimage_singleton_iff hG, RELAT_1.th61, XBOOLE_0.def4, XBOOLE_0.def5]
    constructor
    · rintro ⟨⟨hxG, _, hxd⟩, happ⟩
      have hmem : x ∈ RELAT_1.dom G \ TARSKI.singleton d := (XBOOLE_0.def5 _ _ _).mpr ⟨hxG, hxd⟩
      rw [FUNCT_1.th49 hG.2 hmem] at happ
      exact ⟨⟨hxG, happ⟩, hxd⟩
    · rintro ⟨⟨hxG, happ⟩, hxd⟩
      have hmem : x ∈ RELAT_1.dom G \ TARSKI.singleton d := (XBOOLE_0.def5 _ _ _).mpr ⟨hxG, hxd⟩
      exact ⟨⟨hxG, hxG, hxd⟩, by rw [FUNCT_1.th49 hG.2 hmem]; exact happ⟩
  have hcoim_cat : RELAT_1.invimage (FINSEQ_1.concat F (FINSEQ_1.singletonSeq r)) (TARSKI.singleton y) =
      if y = r
      then RELAT_1.invimage F (TARSKI.singleton y) ∪ TARSKI.singleton (FINSEQ_1.len F +ᶜ FUNCT_3.one)
      else RELAT_1.invimage F (TARSKI.singleton y) := by
    have hlf := FINSEQ_1.len_isNatural hF
    have hlast_dom : (FINSEQ_1.len F +ᶜ FUNCT_3.one) ∈ RELAT_1.dom (FINSEQ_1.concat F (FINSEQ_1.singletonSeq r)) := by
      rw [← FINSEQ_1.def3 hcat_fs, FINSEQ_1.th22 hF (FINSEQ_1.singletonSeq_isFinSequence r), FINSEQ_1.len_singletonSeq]
      exact (FINSEQ_1.th3 (NAT_1.add_isNatural hlf one_isNatural)).resolve_left (succ_ne_zero hlf)
    have hlast_not_F : (FINSEQ_1.len F +ᶜ FUNCT_3.one) ∉ RELAT_1.dom F := by
      rw [← FINSEQ_1.def3 hF]
      intro hmem
      have ⟨_, hle⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hlf one_isNatural)).mp hmem
      have hlt : FINSEQ_1.len F <ᵉ (FINSEQ_1.len F +ᶜ FUNCT_3.one) := by
        have h := XREAL_1.th8 zero_isReal one_isReal
          (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf))
          (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf))
          zero_lt_one (XXREAL_0.le_refl (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf))))
        rw [real_zero_add (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)),
            XCMPLX_0.add_comm one_isComplex (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)))] at h
        exact h
      exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)))
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (NAT_1.add_isNatural hlf one_isNatural))))
        hlt.1 hle)
    by_cases hyr : y = r
    · rw [ite_eq_left hyr]; apply eq_of_mem; intro k
      rw [preimage_singleton_iff hcat_fs.1, XBOOLE_0.def3, preimage_singleton_iff hF.1, TARSKI.def1]
      constructor
      · rintro ⟨hkdom, hkapp⟩
        by_cases hkF : k ∈ RELAT_1.dom F
        · rw [(FINSEQ_1.def7 hF (FINSEQ_1.singletonSeq_isFinSequence r)).2.1 k hkF] at hkapp
          exact Or.inl ⟨hkF, hkapp⟩
        · right
          rw [← FINSEQ_1.def3 hcat_fs, FINSEQ_1.th22 hF (FINSEQ_1.singletonSeq_isFinSequence r), FINSEQ_1.len_singletonSeq] at hkdom
          rw [← FINSEQ_1.def3 hF] at hkF
          have hkN := seg_mem_isNatural hkdom
          have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hkdom
          exact Classical.byContradiction fun hne =>
            hkF ((FINSEQ_1.th1 hkN).mpr ⟨h1k, (NAT_1.th13 hkN hlf).mp ⟨hkle, hne⟩⟩)
      · rintro (⟨hkF, hkapp⟩ | rfl)
        · exact ⟨FINSEQ_1.th26 hF (FINSEQ_1.singletonSeq_isFinSequence r) k hkF,
                 by rw [(FINSEQ_1.def7 hF (FINSEQ_1.singletonSeq_isFinSequence r)).2.1 k hkF]; exact hkapp⟩
        · exact ⟨hlast_dom, by rw [FINSEQ_1.th42 hF r, hyr]⟩
    · rw [ite_eq_right hyr]; apply eq_of_mem; intro k
      rw [preimage_singleton_iff hcat_fs.1, preimage_singleton_iff hF.1]
      constructor
      · rintro ⟨hkdom, hkapp⟩
        by_cases hkF : k ∈ RELAT_1.dom F
        · rw [(FINSEQ_1.def7 hF (FINSEQ_1.singletonSeq_isFinSequence r)).2.1 k hkF] at hkapp
          exact ⟨hkF, hkapp⟩
        · rw [← FINSEQ_1.def3 hcat_fs, FINSEQ_1.th22 hF (FINSEQ_1.singletonSeq_isFinSequence r), FINSEQ_1.len_singletonSeq] at hkdom
          rw [← FINSEQ_1.def3 hF] at hkF
          have hkN := seg_mem_isNatural hkdom
          have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hkdom
          have hkeq : k = FINSEQ_1.len F +ᶜ FUNCT_3.one := Classical.byContradiction fun hne =>
            hkF ((FINSEQ_1.th1 hkN).mpr ⟨h1k, (NAT_1.th13 hkN hlf).mp ⟨hkle, hne⟩⟩)
          rw [hkeq, FINSEQ_1.th42 hF r] at hkapp
          exact absurd hkapp.symm hyr
      · rintro ⟨hkF, hkapp⟩
        exact ⟨FINSEQ_1.th26 hF (FINSEQ_1.singletonSeq_isFinSequence r) k hkF,
               by rw [(FINSEQ_1.def7 hF (FINSEQ_1.singletonSeq_isFinSequence r)).2.1 k hkF]; exact hkapp⟩
  have hFsub_fin : FINSET_1.isFinite (RELAT_1.invimage F (TARSKI.singleton y)) := by
    have hFdom_fin : FINSET_1.isFinite (RELAT_1.dom F) := by
      have h1 := CLASSES1.th81 hGsub_fun hF.1 heq
      have hsub_fin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict G (RELAT_1.dom G \ TARSKI.singleton d))) :=
        FINSET_1.subset_isFinite (by rw [RELAT_1.th61]; exact XBOOLE_1.th17) hfin
      have hcard_eq : CARD_1.card (RELAT_1.dom F) = CARD_1.card (RELAT_1.dom (RELAT_1.restrict G (RELAT_1.dom G \ TARSKI.singleton d))) := h1.symm
      exact equipotent_finite hsub_fin ((CARD_1.th5 _ _).mpr hcard_eq.symm)
    exact FINSET_1.subset_isFinite (fun _ hx => ((preimage_singleton_iff hF.1).mp hx).1) hFdom_fin
  have hGy_fin : FINSET_1.isFinite (RELAT_1.invimage G (TARSKI.singleton y)) :=
    FINSET_1.subset_isFinite (fun _ hx => ((preimage_singleton_iff hG).mp hx).1) hfin
  have heqy := heq y
  unfold RELAT_1.Coim at heqy
  rw [hcoim_Gsub] at heqy
  by_cases hyr : y = r
  · rw [hcoim_cat, ite_eq_left hyr]
    have hd_mem : d ∈ RELAT_1.invimage G (TARSKI.singleton y) :=
      (preimage_singleton_iff hG).mpr ⟨hd, hGd.trans hyr.symm⟩
    have hG_union : (RELAT_1.invimage G (TARSKI.singleton y) \ TARSKI.singleton d) ∪ TARSKI.singleton d =
        RELAT_1.invimage G (TARSKI.singleton y) := by
      apply eq_of_mem; intro x
      rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
      constructor
      · rintro (⟨hx, _⟩ | rfl); exact hx; exact hd_mem
      · intro hx; by_cases hxd : x = d; exact Or.inr hxd; exact Or.inl ⟨hx, hxd⟩
    have hlast_not : (FINSEQ_1.len F +ᶜ FUNCT_3.one) ∉ RELAT_1.invimage F (TARSKI.singleton y) := by
      intro hm
      have hdom := ((preimage_singleton_iff hF.1).mp hm).1
      rw [← FINSEQ_1.def3 hF] at hdom
      have hlf := FINSEQ_1.len_isNatural hF
      have ⟨_, hle⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hlf one_isNatural)).mp hdom
      have hlt : FINSEQ_1.len F <ᵉ (FINSEQ_1.len F +ᶜ FUNCT_3.one) := by
        have h := XREAL_1.th8 zero_isReal one_isReal
          (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf))
          (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf))
          zero_lt_one (XXREAL_0.le_refl (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf))))
        rw [real_zero_add (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)),
            XCMPLX_0.add_comm one_isComplex (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)))] at h
        exact h
      exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlf)))
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (NAT_1.add_isNatural hlf one_isNatural))))
        hlt.1 hle)
    have hd_not : d ∉ RELAT_1.invimage G (TARSKI.singleton y) \ TARSKI.singleton d := fun hm =>
      ((XBOOLE_0.def5 _ _ _).mp hm).2 ((TARSKI.def1 d d).mpr rfl)
    have hGsub_fin : FINSET_1.isFinite (RELAT_1.invimage G (TARSKI.singleton y) \ TARSKI.singleton d) :=
      FINSET_1.subset_isFinite XBOOLE_1.th36 hGy_fin
    rw [CARD_2.th41 hFsub_fin hlast_not, ← heqy, ← CARD_2.th41 hGsub_fin hd_not, hG_union]
  · rw [hcoim_cat, ite_eq_right hyr]
    have hd_not : d ∉ RELAT_1.invimage G (TARSKI.singleton y) := by
      intro hm; exact hyr ((preimage_singleton_iff hG).mp hm |>.2.symm.trans hGd)
    have hsame : RELAT_1.invimage G (TARSKI.singleton y) \ TARSKI.singleton d =
        RELAT_1.invimage G (TARSKI.singleton y) := by
      apply eq_of_mem; intro x; rw [XBOOLE_0.def5, TARSKI.def1]
      exact ⟨And.left, fun hx => ⟨hx, fun hxd => hd_not (hxd ▸ hx)⟩⟩
    rw [← heqy, hsame]

/-- RFUNCT_3:66 (Th66): dom(F|X) is finite ∧ d ∈ dom(F|X) →
FinS(F, X \ {d}) ^ <*F.d*>, F|X are_fiberwise_equipotent. -/
theorem th66 {D d X F : TarskiSet.{u}} (_hD : D ≠ ∅) (_hdD : d ∈ D)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hd : d ∈ RELAT_1.dom (RELAT_1.restrict F X)) :
    CLASSES1.areFiberwiseEquipotent
      (FINSEQ_1.concat (FinS F (X \ TARSKI.singleton d)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F d)))
      (RELAT_1.restrict F X) := by
  have hsub_fin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (X \ TARSKI.singleton d))) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right XBOOLE_1.th36) hfin
  obtain ⟨hFSof, _, hFSeq⟩ := def13_spec hF hsub_fin
  have hFX_fun : FUNCT_1.isFunction (RELAT_1.restrict F X) := FUNCT_1.restrict_isFunction hF.1
  have hrestrict_eq : RELAT_1.restrict (RELAT_1.restrict F X)
      (RELAT_1.dom (RELAT_1.restrict F X) \ TARSKI.singleton d) =
      RELAT_1.restrict F (X \ TARSKI.singleton d) := by
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hFX_fun) (FUNCT_1.restrict_isFunction hF.1) ?_ ?_
    · apply eq_of_mem; intro x
      simp only [RELAT_1.th61, XBOOLE_0.def4, XBOOLE_0.def5]
      exact ⟨fun ⟨⟨hxF, hxX⟩, _, hxd⟩ => ⟨hxF, hxX, hxd⟩,
             fun ⟨hxF, hxX, hxd⟩ => ⟨⟨hxF, hxX⟩, ⟨hxF, hxX⟩, hxd⟩⟩
    · intro x hx
      rw [RELAT_1.th61] at hx
      have hxDm : x ∈ RELAT_1.dom (RELAT_1.restrict F X) \ TARSKI.singleton d := ((XBOOLE_0.def4 _ _ _).mp hx).2
      have hxFX : x ∈ RELAT_1.dom (RELAT_1.restrict F X) := ((XBOOLE_0.def5 _ _ _).mp hxDm).1
      have hxd : x ∉ TARSKI.singleton d := ((XBOOLE_0.def5 _ _ _).mp hxDm).2
      have hxX : x ∈ X := by rw [RELAT_1.th61] at hxFX; exact ((XBOOLE_0.def4 _ _ _).mp hxFX).2
      have hxXm : x ∈ X \ TARSKI.singleton d := (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, hxd⟩
      rw [FUNCT_1.th49 hFX_fun.2 hxDm, FUNCT_1.th49 hF.1.2 hxX, FUNCT_1.th49 hF.1.2 hxXm]
  have hdX : d ∈ X := by rw [RELAT_1.th61] at hd; exact ((XBOOLE_0.def4 _ _ _).mp hd).2
  exact fiberwise_concat_singleton hFSof.1 hFX_fun hfin hd (FUNCT_1.th49 hF.1.2 hdX)
    (hrestrict_eq.symm ▸ hFSeq)

/-- RFUNCT_3:65 (Th65): X is finite ∧ d ∈ dom(F|X) →
FinS(F, X \ {d}) ^ <*F.d*>, F|X are_fiberwise_equipotent. -/
theorem th65 {D d X F : TarskiSet.{u}} (hD : D ≠ ∅) (hdD : d ∈ D)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hXfin : FINSET_1.isFinite X) (hd : d ∈ RELAT_1.dom (RELAT_1.restrict F X)) :
    CLASSES1.areFiberwiseEquipotent
      (FINSEQ_1.concat (FinS F (X \ TARSKI.singleton d)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F d)))
      (RELAT_1.restrict F X) :=
  th66 hD hdD hF
    (FINSET_1.subset_isFinite (by rw [RELAT_1.th61]; exact inter_sub_right) hXfin) hd

/-- RFUNCT_3:67 (Th67): Y = dom(F|X) is finite → len FinS(F, X) = card Y. -/
theorem th67 {D F X Y : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hYfin : FINSET_1.isFinite Y) (hY : Y = RELAT_1.dom (RELAT_1.restrict F X)) :
    FINSEQ_1.len (FinS F X) = CARD_1.card Y := by
  have hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) := hY ▸ hYfin
  obtain ⟨hFSof, _, hFSeq⟩ := def13_spec hF hfin
  have hcard := CLASSES1.th81 (FUNCT_1.restrict_isFunction hF.1) hFSof.1.1 hFSeq
  rw [← hY, ← FINSEQ_1.def3 hFSof.1, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hFSof.1)] at hcard
  exact hcard.symm

/-- RFUNCT_3:68 (Th68): FinS(F, ∅) = ∅. -/
theorem th68 {D F : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    FinS F (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hdom0 : RELAT_1.dom (RELAT_1.restrict F ∅) = ∅ := by
    rw [RELAT_1.th61, inter_empty_right (RELAT_1.dom F)]
  have hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F ∅)) := by
    rw [hdom0]; exact FINSET_1.empty_isFinite
  have hlen := th67 _hD hF FINSET_1.empty_isFinite hdom0.symm
  rw [CARD_1.th27] at hlen
  exact (finseq_len_zero_iff (def13_spec hF hfin).1.1).mp hlen

/-- RFUNCT_3:69 (Th69): d ∈ dom F → FinS(F, {d}) = <* F.d *>. -/
theorem th69 {D F d : TarskiSet.{u}} (_hD : D ≠ ∅) (_hdD : d ∈ D)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hd : d ∈ RELAT_1.dom F) :
    FinS F (TARSKI.singleton d) = FINSEQ_1.singletonSeq (FUNCT_1.apply F d) := by
  have hdom1 : RELAT_1.dom (RELAT_1.restrict F (TARSKI.singleton d)) = TARSKI.singleton d := by
    rw [RELAT_1.th61]
    apply eq_of_mem; intro x; rw [XBOOLE_0.def4, TARSKI.def1]
    exact ⟨And.right, fun h => ⟨h ▸ hd, h⟩⟩
  have hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (TARSKI.singleton d))) := by
    rw [hdom1]; exact FINSET_1.singleton_isFinite d
  have hs_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.singletonSeq (FUNCT_1.apply F d)) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => by
      rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
      rw [(TARSKI.def1 _ y).mp hy]; exact partFunc_apply_isReal hF⟩
  have hs_ni : VALUED_0.isNonIncreasing (FINSEQ_1.singletonSeq (FUNCT_1.apply F d)) := by
    intro e1 e2 _ _ h1 h2 _
    rw [(FINSEQ_1.def8 _).1, FINSEQ_1.th2.1] at h1 h2
    rw [(TARSKI.def1 _ _).mp h1, (TARSKI.def1 _ _).mp h2, (FINSEQ_1.def8 _).2]
    exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (partFunc_apply_isReal hF))
  have heq : CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F (TARSKI.singleton d))
      (FINSEQ_1.singletonSeq (FUNCT_1.apply F d)) := by
    have h66 := th66 _hD _hdD hF hfin (by rw [hdom1]; exact (TARSKI.def1 d d).mpr rfl)
    have hdiff : TARSKI.singleton d \ TARSKI.singleton d = ∅ := XBOOLE_1.th37.mpr (TARSKI.subset_refl _)
    rw [hdiff, th68 _hD hF, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).2] at h66
    exact fiberwise_symm h66
  exact def13_unique hF hfin hs_of hs_ni heq

/-- RFUNCT_3:70 (Th70): dom(F|X) is finite ∧ d ∈ dom(F|X) ∧ FinS(F,X).(len FinS(F,X)) = F.d →
FinS(F, X) = FinS(F, X \ {d}) ^ <*F.d*>. -/
theorem th70 {D F X d : TarskiSet.{u}} (hD : D ≠ ∅) (hdD : d ∈ D)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hd : d ∈ RELAT_1.dom (RELAT_1.restrict F X))
    (hmin : FUNCT_1.apply (FinS F X) (FINSEQ_1.len (FinS F X)) = FUNCT_1.apply F d) :
    FinS F X = FINSEQ_1.concat (FinS F (X \ TARSKI.singleton d)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F d)) := by
  have hsub_fin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (X \ TARSKI.singleton d))) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right XBOOLE_1.th36) hfin
  obtain ⟨hFSof, hFSni, hFSeq⟩ := def13_spec hF hfin
  obtain ⟨hSubof, hSubni, hSubeq⟩ := def13_spec hF hsub_fin
  have hcat_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL
      (FINSEQ_1.concat (FinS F (X \ TARSKI.singleton d)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F d))) := by
    refine ⟨FINSEQ_1.concat_isFinSequence hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _), fun y hy => ?_⟩
    rw [FINSEQ_1.th31 hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _)] at hy
    rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
    · exact hSubof.2 y h1
    · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at h2
      rw [(TARSKI.def1 _ y).mp h2]; exact partFunc_apply_isReal hF
  -- Every value in rng(FinS(F, X \ {d})) is ≥ F.d because it is in rng(FinS(F, X)) and FinS(F, X) is non-increasing!
  have hge_last : ∀ k, k ∈ RELAT_1.dom (FinS F (X \ TARSKI.singleton d)) →
      FUNCT_1.apply F d ≤ᵉ FUNCT_1.apply (FinS F (X \ TARSKI.singleton d)) k := by
    intro k hk
    have hval_rng : FUNCT_1.apply (FinS F (X \ TARSKI.singleton d)) k ∈ RELAT_1.rng (FinS F X) := by
      have h1 : FUNCT_1.apply (FinS F (X \ TARSKI.singleton d)) k ∈ RELAT_1.rng (FinS F (X \ TARSKI.singleton d)) :=
        (FUNCT_1.def3 hSubof.1.1.2).mpr ⟨k, hk, rfl⟩
      rw [← fiberwise_rng_eq (FUNCT_1.restrict_isFunction hF.1) hSubof.1.1 hSubeq] at h1
      rw [← fiberwise_rng_eq (FUNCT_1.restrict_isFunction hF.1) hFSof.1.1 hFSeq]
      obtain ⟨x, hxdom, hxapp⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hF.1).2).mp h1
      rw [RELAT_1.th61, XBOOLE_0.def4, XBOOLE_0.def5] at hxdom
      have hxFX : x ∈ RELAT_1.dom (RELAT_1.restrict F X) := by
        rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxdom.1, hxdom.2.1⟩
      refine (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hF.1).2).mpr ⟨x, hxFX, ?_⟩
      rw [FUNCT_1.th49 hF.1.2 hxdom.2.1, ← FUNCT_1.th49 hF.1.2 ((XBOOLE_0.def5 _ _ _).mpr hxdom.2)]
      exact hxapp
    obtain ⟨m, hm, hmapp⟩ := (FUNCT_1.def3 hFSof.1.1.2).mp hval_rng
    have hlen_ne : FINSEQ_1.len (FinS F X) ≠ ∅ := by
      intro h0
      have hE := (finseq_len_zero_iff hFSof.1).mp h0
      rw [hE, RELAT_1.th38.1] at hm; exact not_mem_empty m hm
    have hlast_dom : FINSEQ_1.len (FinS F X) ∈ RELAT_1.dom (FinS F X) := by
      rw [← FINSEQ_1.def3 hFSof.1]
      exact (FINSEQ_1.th3 (FINSEQ_1.len_isNatural hFSof.1)).resolve_left hlen_ne
    have hm_le : m ≤ᵉ FINSEQ_1.len (FinS F X) := by
      rw [← FINSEQ_1.def3 hFSof.1] at hm
      exact ((FINSEQ_1.th1 (seg_mem_isNatural hm)).mp hm).2
    rw [hmapp, ← hmin]
    exact hFSni m (FINSEQ_1.len (FinS F X))
      (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (seg_mem_isNatural ((FINSEQ_1.def3 hFSof.1) ▸ hm)))))
      (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hFSof.1))))
      hm hlast_dom hm_le
  have hcat_ni : VALUED_0.isNonIncreasing
      (FINSEQ_1.concat (FinS F (X \ TARSKI.singleton d)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F d))) := by
    intro e1 e2 he1 he2 h1 h2 hle
    have hlf := FINSEQ_1.len_isNatural hSubof.1
    by_cases h1sub : e1 ∈ RELAT_1.dom (FinS F (X \ TARSKI.singleton d))
    · rw [(FINSEQ_1.def7 hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 e1 h1sub]
      by_cases h2sub : e2 ∈ RELAT_1.dom (FinS F (X \ TARSKI.singleton d))
      · rw [(FINSEQ_1.def7 hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 e2 h2sub]
        exact hSubni e1 e2 he1 he2 h1sub h2sub hle
      · rw [← FINSEQ_1.def3 hcat_of.1, FINSEQ_1.th22 hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq] at h2
        rw [← FINSEQ_1.def3 hSubof.1] at h2sub
        have he2N := seg_mem_isNatural h2
        have ⟨h12, h2le⟩ := (FINSEQ_1.th1 he2N).mp h2
        have he2_eq : e2 = FINSEQ_1.len (FinS F (X \ TARSKI.singleton d)) +ᶜ FUNCT_3.one :=
          Classical.byContradiction fun hne => h2sub ((FINSEQ_1.th1 he2N).mpr ⟨h12, (NAT_1.th13 he2N hlf).mp ⟨h2le, hne⟩⟩)
        rw [he2_eq, FINSEQ_1.th42 hSubof.1 _]
        exact hge_last e1 h1sub
    · -- e1 must be the last element, so e2 ≥ e1 must also be the last element!
      rw [← FINSEQ_1.def3 hcat_of.1, FINSEQ_1.th22 hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq] at h1 h2
      rw [← FINSEQ_1.def3 hSubof.1] at h1sub
      have he1N := seg_mem_isNatural h1
      have he2N := seg_mem_isNatural h2
      have ⟨h11, h1le⟩ := (FINSEQ_1.th1 he1N).mp h1
      have ⟨_, h2le⟩ := (FINSEQ_1.th1 he2N).mp h2
      have he1_eq : e1 = FINSEQ_1.len (FinS F (X \ TARSKI.singleton d)) +ᶜ FUNCT_3.one :=
        Classical.byContradiction fun hne => h1sub ((FINSEQ_1.th1 he1N).mpr ⟨h11, (NAT_1.th13 he1N hlf).mp ⟨h1le, hne⟩⟩)
      have he2_eq : e2 = e1 := XXREAL_0.th1
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr he2N)))
        (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr he1N)))
        (he1_eq.symm ▸ h2le) hle
      rw [he2_eq]
      have h1dom : e1 ∈ RELAT_1.dom (FINSEQ_1.concat (FinS F (X \ TARSKI.singleton d)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F d))) := by
        rw [← FINSEQ_1.def3 hcat_of.1, FINSEQ_1.th22 hSubof.1 (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq]
        exact h1
      exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (hcat_of.2 _ ((FUNCT_1.def3 hcat_of.1.1.2).mpr ⟨e1, h1dom, rfl⟩)))
  exact def13_unique hF hfin hcat_of hcat_ni (fiberwise_symm (th66 hD hdD hF hfin hd))

/-- RFUNCT_3:76 (Th76): dom(F|(X ∪ Y)) is finite ∧ X misses Y →
FinS(F, X ∪ Y), FinS(F, X) ^ FinS(F, Y) are_fiberwise_equipotent. -/
theorem th76 {D F X Y : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (X ∪ Y))))
    (hdisj : X ∩ Y = ∅) :
    CLASSES1.areFiberwiseEquipotent (FinS F (X ∪ Y))
      (FINSEQ_1.concat (FinS F X) (FinS F Y)) := by
  have hfinX : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right XBOOLE_1.th7) hfin
  have hfinY : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F Y)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right union_sub_right) hfin
  obtain ⟨hXYof, _, hXYeq⟩ := def13_spec hF hfin
  obtain ⟨hXof, _, hXeq⟩ := def13_spec hF hfinX
  obtain ⟨hYof, _, hYeq⟩ := def13_spec hF hfinY
  have hcat_fs := FINSEQ_1.concat_isFinSequence hXof.1 hYof.1
  refine fiberwise_trans (fiberwise_symm hXYeq) ?_
  intro y
  unfold RELAT_1.Coim
  -- Coim (F|(X ∪ Y)) y = Coim (F|X) y ∪ Coim (F|Y) y (disjoint)
  have hU : RELAT_1.invimage (RELAT_1.restrict F (X ∪ Y)) (TARSKI.singleton y) =
      RELAT_1.invimage (RELAT_1.restrict F X) (TARSKI.singleton y) ∪
      RELAT_1.invimage (RELAT_1.restrict F Y) (TARSKI.singleton y) := by
    apply eq_of_mem; intro x
    rw [preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1), XBOOLE_0.def3,
        preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1),
        preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1),
        RELAT_1.th61, RELAT_1.th61, RELAT_1.th61, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def3]
    constructor
    · rintro ⟨⟨hxF, hxX | hxY⟩, happ⟩
      · rw [FUNCT_1.th49 hF.1.2 ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hxX))] at happ
        exact Or.inl ⟨⟨hxF, hxX⟩, by rw [FUNCT_1.th49 hF.1.2 hxX]; exact happ⟩
      · rw [FUNCT_1.th49 hF.1.2 ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hxY))] at happ
        exact Or.inr ⟨⟨hxF, hxY⟩, by rw [FUNCT_1.th49 hF.1.2 hxY]; exact happ⟩
    · rintro (⟨⟨hxF, hxX⟩, happ⟩ | ⟨⟨hxF, hxY⟩, happ⟩)
      · rw [FUNCT_1.th49 hF.1.2 hxX] at happ
        exact ⟨⟨hxF, Or.inl hxX⟩, by rw [FUNCT_1.th49 hF.1.2 ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hxX))]; exact happ⟩
      · rw [FUNCT_1.th49 hF.1.2 hxY] at happ
        exact ⟨⟨hxF, Or.inr hxY⟩, by rw [FUNCT_1.th49 hF.1.2 ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hxY))]; exact happ⟩
  have hI : RELAT_1.invimage (RELAT_1.restrict F X) (TARSKI.singleton y) ∩
      RELAT_1.invimage (RELAT_1.restrict F Y) (TARSKI.singleton y) = ∅ := by
    apply eq_of_mem; intro x
    rw [XBOOLE_0.def4, preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1),
        preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1), RELAT_1.th61, RELAT_1.th61, XBOOLE_0.def4, XBOOLE_0.def4]
    refine ⟨?_, fun h => absurd h (not_mem_empty x)⟩
    rintro ⟨⟨⟨_, hxX⟩, _⟩, ⟨⟨_, hxY⟩, _⟩⟩
    have : x ∈ X ∩ Y := (XBOOLE_0.def4 _ _ _).mpr ⟨hxX, hxY⟩
    rwa [hdisj] at this
  -- Similarly for concat: card (Coim (A ^ B) y) = card (Coim A y) + card (Coim B y)
  have hcard_cat : CARD_1.card (RELAT_1.invimage (FINSEQ_1.concat (FinS F X) (FinS F Y)) (TARSKI.singleton y)) =
      CARD_1.card (RELAT_1.invimage (FinS F X) (TARSKI.singleton y)) +ᶜ
      CARD_1.card (RELAT_1.invimage (FinS F Y) (TARSKI.singleton y)) := by
    -- Partition Coim (A ^ B) y into Coim A y and shift(Coim B y)
    let A := FinS F X
    let B := FinS F Y
    let S1 := RELAT_1.invimage A (TARSKI.singleton y)
    let S2 := RELAT_1.invimage (FINSEQ_1.concat A B) (TARSKI.singleton y) \ RELAT_1.dom A
    have hU2 : RELAT_1.invimage (FINSEQ_1.concat A B) (TARSKI.singleton y) = S1 ∪ S2 := by
      apply eq_of_mem; intro k
      rw [XBOOLE_0.def3, XBOOLE_0.def5, preimage_singleton_iff hcat_fs.1, preimage_singleton_iff hXof.1.1]
      constructor
      · rintro ⟨hkc, hka⟩
        by_cases hkA : k ∈ RELAT_1.dom A
        · rw [(FINSEQ_1.def7 hXof.1 hYof.1).2.1 k hkA] at hka
          exact Or.inl ⟨hkA, hka⟩
        · exact Or.inr ⟨⟨hkc, hka⟩, hkA⟩
      · rintro (⟨hkA, hka⟩ | ⟨⟨hkc, hka⟩, _⟩)
        · exact ⟨FINSEQ_1.th26 hXof.1 hYof.1 k hkA,
                 by rw [(FINSEQ_1.def7 hXof.1 hYof.1).2.1 k hkA]; exact hka⟩
        · exact ⟨hkc, hka⟩
    have hI2 : S1 ∩ S2 = ∅ := by
      apply eq_of_mem; intro k; rw [XBOOLE_0.def4, XBOOLE_0.def5, preimage_singleton_iff hXof.1.1]
      exact ⟨fun ⟨⟨hkA, _⟩, ⟨_, hnot⟩⟩ => absurd hkA hnot, fun h => absurd h (not_mem_empty k)⟩
    -- S2 is equipotent to Coim B y via m ↦ len A + m
    have heqp : TARSKI.are_equipotent (RELAT_1.invimage B (TARSKI.singleton y)) S2 := by
      let φ := VALUED_1.mkFun (RELAT_1.invimage B (TARSKI.singleton y)) (fun m => FINSEQ_1.len A +ᶜ m)
      have hφfun := VALUED_1.mkFun_isFunction (RELAT_1.invimage B (TARSKI.singleton y)) (fun m => FINSEQ_1.len A +ᶜ m)
      have hφdom : RELAT_1.dom φ = RELAT_1.invimage B (TARSKI.singleton y) := VALUED_1.mkFun_dom _ _
      have hφinj : FUNCT_1.isOneToOne φ := by
        intro x1 x2 hx1 hx2 heq
        rw [hφdom] at hx1 hx2
        rw [VALUED_1.mkFun_apply hx1, VALUED_1.mkFun_apply hx2] at heq
        have hlA := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hXof.1)))
        have hx1d := ((preimage_singleton_iff hYof.1.1).mp hx1).1
        have hx2d := ((preimage_singleton_iff hYof.1.1).mp hx2).1
        rw [← FINSEQ_1.def3 hYof.1] at hx1d hx2d
        have hx1c := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (seg_mem_isNatural hx1d)))
        have hx2c := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (seg_mem_isNatural hx2d)))
        rw [XCMPLX_0.add_comm hlA hx1c, XCMPLX_0.add_comm hlA hx2c] at heq
        exact XCMPLX_1.th2 hx1c hx2c hlA heq
      have hφrng : RELAT_1.rng φ = S2 := by
        apply eq_of_mem; intro k
        constructor
        · intro hk
          obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hφfun.2).mp hk
          rw [hφdom] at hm
          rw [VALUED_1.mkFun_apply hm]
          obtain ⟨hmB, hmapp⟩ := (preimage_singleton_iff hYof.1.1).mp hm
          have hmN : ORDINAL1.isNatural m := seg_mem_isNatural ((FINSEQ_1.def3 hYof.1) ▸ hmB)
          have h1m : FUNCT_3.one ≤ᵉ m := ((FINSEQ_1.th1 hmN).mp ((FINSEQ_1.def3 hYof.1) ▸ hmB)).1
          have hdom_k : (FINSEQ_1.len A +ᶜ m) ∈ RELAT_1.dom (FINSEQ_1.concat A B) := by
            rw [← FINSEQ_1.def3 hcat_fs, FINSEQ_1.th22 hXof.1 hYof.1]
            have hmlen : m ≤ᵉ FINSEQ_1.len B := ((FINSEQ_1.th1 hmN).mp ((FINSEQ_1.def3 hYof.1) ▸ hmB)).2
            have hlAN := FINSEQ_1.len_isNatural hXof.1
            have hlAR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlAN)
            have hmR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hmN)
            have hlBR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (FINSEQ_1.len_isNatural hYof.1))
            refine (FINSEQ_1.th1 (NAT_1.add_isNatural hlAN hmN)).mpr ⟨?_, ?_⟩
            · have h := XREAL_1.th7 zero_isReal hlAR one_isReal hmR (NAT_1.nat_nonneg hlAN) h1m
              rwa [real_zero_add one_isReal] at h
            · exact XREAL_1.th7 hlAR hlAR hmR hlBR (XXREAL_0.le_refl (XREAL_0.real_isExtReal hlAR)) hmlen
          have hnotA : (FINSEQ_1.len A +ᶜ m) ∉ RELAT_1.dom A := by
            rw [← FINSEQ_1.def3 hXof.1]; intro hmem
            have hlAN := FINSEQ_1.len_isNatural hXof.1
            have hlAR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlAN)
            have hmR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hmN)
            have ⟨_, hle⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hlAN hmN)).mp hmem
            have hmpos : (∅ : TarskiSet.{u}) <ᵉ m := ⟨NAT_1.nat_nonneg hmN, fun h0 =>
              zero_lt_one.2 (XXREAL_0.th1 zero_isExtReal one_isExtReal zero_lt_one.1 (h0 ▸ h1m))⟩
            have hlt : FINSEQ_1.len A <ᵉ (FINSEQ_1.len A +ᶜ m) := by
              have h := XREAL_1.th8 zero_isReal hmR hlAR hlAR hmpos (XXREAL_0.le_refl (XREAL_0.real_isExtReal hlAR))
              rwa [real_zero_add hlAR, XCMPLX_0.add_comm (XREAL_0.real_isComplex hmR) (XREAL_0.real_isComplex hlAR)] at h
            exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hlAR) (XREAL_0.real_isExtReal (XREAL_0.add_isReal hlAR hmR)) hlt.1 hle)
          refine (XBOOLE_0.def5 _ _ _).mpr ⟨(preimage_singleton_iff hcat_fs.1).mpr ⟨hdom_k, ?_⟩, hnotA⟩
          rw [(FINSEQ_1.def7 hXof.1 hYof.1).2.2 m hmB]; exact hmapp
        · intro hk
          obtain ⟨hkc, hnotA⟩ := (XBOOLE_0.def5 _ _ _).mp hk
          obtain ⟨hkdom, hkapp⟩ := (preimage_singleton_iff hcat_fs.1).mp hkc
          have hkN := seg_mem_isNatural ((FINSEQ_1.def3 hcat_fs) ▸ hkdom)
          rcases FINSEQ_1.th25 hXof.1 hYof.1 hkN hkdom with hkA | ⟨m, _, hmB, rfl⟩
          · exact absurd hkA hnotA
          · rw [(FINSEQ_1.def7 hXof.1 hYof.1).2.2 m hmB] at hkapp
            have hmS : m ∈ RELAT_1.invimage B (TARSKI.singleton y) := (preimage_singleton_iff hYof.1.1).mpr ⟨hmB, hkapp⟩
            exact (FUNCT_1.def3 hφfun.2).mpr ⟨m, hφdom.symm ▸ hmS, (VALUED_1.mkFun_apply hmS).symm⟩
      refine ⟨φ, ?_, ?_, ?_⟩
      · intro m hm
        have hm' : m ∈ RELAT_1.dom φ := hφdom.symm ▸ hm
        refine ⟨FUNCT_1.apply φ m, hφrng ▸ (FUNCT_1.def3 hφfun.2).mpr ⟨m, hm', rfl⟩,
                (FUNCT_1.def2 (f := φ)).1 hm'⟩
      · intro k hk
        rw [← hφrng] at hk
        obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hφfun.2).mp hk
        exact ⟨m, hφdom ▸ hm, (FUNCT_1.def2 (f := φ)).1 hm⟩
      · intro x1 y1 x2 y2 hp1 hp2
        have hx1 : x1 ∈ RELAT_1.dom φ := ((FUNCT_1.th1 hφfun.2).mp hp1).1
        have hx2 : x2 ∈ RELAT_1.dom φ := ((FUNCT_1.th1 hφfun.2).mp hp2).1
        have hy1 : y1 = FUNCT_1.apply φ x1 := ((FUNCT_1.th1 hφfun.2).mp hp1).2
        have hy2 : y2 = FUNCT_1.apply φ x2 := ((FUNCT_1.th1 hφfun.2).mp hp2).2
        exact ⟨fun h => by rw [hy1, hy2, h], fun h => hφinj x1 x2 hx1 hx2 (by rw [← hy1, ← hy2, h])⟩
    have hS1_fin : FINSET_1.isFinite S1 :=
      FINSET_1.subset_isFinite (fun _ hx => ((preimage_singleton_iff hXof.1.1).mp hx).1)
        (by rw [← FINSEQ_1.def3 hXof.1]; exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hXof.1))
    have hB_fin : FINSET_1.isFinite (RELAT_1.invimage B (TARSKI.singleton y)) :=
      FINSET_1.subset_isFinite (fun _ hx => ((preimage_singleton_iff hYof.1.1).mp hx).1)
        (by rw [← FINSEQ_1.def3 hYof.1]; exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hYof.1))
    have hS2_fin : FINSET_1.isFinite S2 := equipotent_finite hB_fin heqp
    rw [hU2, CARD_2.th40 hS1_fin hS2_fin hI2, ← (CARD_1.th5 _ _).mp heqp]
  have hFX_y_fin : FINSET_1.isFinite (RELAT_1.invimage (RELAT_1.restrict F X) (TARSKI.singleton y)) :=
    FINSET_1.subset_isFinite (fun _ hx => ((preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1)).mp hx).1) hfinX
  have hFY_y_fin : FINSET_1.isFinite (RELAT_1.invimage (RELAT_1.restrict F Y) (TARSKI.singleton y)) :=
    FINSET_1.subset_isFinite (fun _ hx => ((preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1)).mp hx).1) hfinY
  have hx_eq := hXeq y; unfold RELAT_1.Coim at hx_eq
  have hy_eq := hYeq y; unfold RELAT_1.Coim at hy_eq
  rw [hU, CARD_2.th40 hFX_y_fin hFY_y_fin hI, hx_eq, hy_eq, ← hcard_cat]

/-- RFUNCT_3:71: dom(F|X) is finite ∧ Y ⊆ X ∧ (∀ d1 ∈ dom(F|Y), d2 ∈ dom(F|(X\Y)), F.d1 ≥ F.d2) →
FinS(F, X) = FinS(F, Y) ^ FinS(F, X \ Y). -/
theorem th71 {D F X Y : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hsub : Y ⊆ X)
    (hge : ∀ d1 d2, d1 ∈ RELAT_1.dom (RELAT_1.restrict F Y) →
      d2 ∈ RELAT_1.dom (RELAT_1.restrict F (X \ Y)) →
      FUNCT_1.apply F d2 ≤ᵉ FUNCT_1.apply F d1) :
    FinS F X = FINSEQ_1.concat (FinS F Y) (FinS F (X \ Y)) := by
  have hU : Y ∪ (X \ Y) = X := (XBOOLE_1.th45 hsub).symm
  have hdisj : Y ∩ (X \ Y) = ∅ := by rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th79
  have hfinY : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F Y)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right hsub) hfin
  have hfinXY : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (X \ Y))) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right XBOOLE_1.th36) hfin
  obtain ⟨hFSof, hFSni, _⟩ := def13_spec hF hfin
  obtain ⟨hYof, hYni, hYeq⟩ := def13_spec hF hfinY
  obtain ⟨hXYof, hXYni, hXYeq⟩ := def13_spec hF hfinXY
  have hcat_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.concat (FinS F Y) (FinS F (X \ Y))) := by
    refine ⟨FINSEQ_1.concat_isFinSequence hYof.1 hXYof.1, fun y hy => ?_⟩
    rw [FINSEQ_1.th31 hYof.1 hXYof.1] at hy
    rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
    · exact hYof.2 y h1
    · exact hXYof.2 y h2
  have hcat_ni : VALUED_0.isNonIncreasing (FINSEQ_1.concat (FinS F Y) (FinS F (X \ Y))) := by
    intro e1 e2 he1 he2 h1 h2 hle
    by_cases h1Y : e1 ∈ RELAT_1.dom (FinS F Y)
    · rw [(FINSEQ_1.def7 hYof.1 hXYof.1).2.1 e1 h1Y]
      by_cases h2Y : e2 ∈ RELAT_1.dom (FinS F Y)
      · rw [(FINSEQ_1.def7 hYof.1 hXYof.1).2.1 e2 h2Y]
        exact hYni e1 e2 he1 he2 h1Y h2Y hle
      · have he2N := seg_mem_isNatural ((FINSEQ_1.def3 hcat_of.1) ▸ h2)
        rcases FINSEQ_1.th25 hYof.1 hXYof.1 he2N h2 with h2Y' | ⟨m, _, hmXY, rfl⟩
        · exact absurd h2Y' h2Y
        · rw [(FINSEQ_1.def7 hYof.1 hXYof.1).2.2 m hmXY]
          -- (FinS F Y).e1 ∈ rng(F|Y) and (FinS F (X\Y)).m ∈ rng(F|(X\Y))
          have hv1 : FUNCT_1.apply (FinS F Y) e1 ∈ RELAT_1.rng (RELAT_1.restrict F Y) := by
            rw [fiberwise_rng_eq (FUNCT_1.restrict_isFunction hF.1) hYof.1.1 hYeq]
            exact (FUNCT_1.def3 hYof.1.1.2).mpr ⟨e1, h1Y, rfl⟩
          have hv2 : FUNCT_1.apply (FinS F (X \ Y)) m ∈ RELAT_1.rng (RELAT_1.restrict F (X \ Y)) := by
            rw [fiberwise_rng_eq (FUNCT_1.restrict_isFunction hF.1) hXYof.1.1 hXYeq]
            exact (FUNCT_1.def3 hXYof.1.1.2).mpr ⟨m, hmXY, rfl⟩
          obtain ⟨d1, hd1, hd1app⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hF.1).2).mp hv1
          obtain ⟨d2, hd2, hd2app⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hF.1).2).mp hv2
          have hd1Y : d1 ∈ Y := by rw [RELAT_1.th61] at hd1; exact ((XBOOLE_0.def4 _ _ _).mp hd1).2
          have hd2XY : d2 ∈ X \ Y := by rw [RELAT_1.th61] at hd2; exact ((XBOOLE_0.def4 _ _ _).mp hd2).2
          rw [FUNCT_1.th49 hF.1.2 hd1Y] at hd1app
          rw [FUNCT_1.th49 hF.1.2 hd2XY] at hd2app
          rw [hd1app, hd2app]
          exact hge d1 d2 hd1 hd2
    · have he1N := seg_mem_isNatural ((FINSEQ_1.def3 hcat_of.1) ▸ h1)
      have he2N := seg_mem_isNatural ((FINSEQ_1.def3 hcat_of.1) ▸ h2)
      rcases FINSEQ_1.th25 hYof.1 hXYof.1 he1N h1 with h1Y' | ⟨m1, hm1N, hm1XY, rfl⟩
      · exact absurd h1Y' h1Y
      · rcases FINSEQ_1.th25 hYof.1 hXYof.1 he2N h2 with h2Y' | ⟨m2, hm2N, hm2XY, rfl⟩
        · -- impossible: e1 > len Y ≥ e2
          rw [← FINSEQ_1.def3 hYof.1] at h2Y'
          have ⟨_, h2le⟩ := (FINSEQ_1.th1 he2N).mp h2Y'
          have ⟨h1m1, _⟩ := (FINSEQ_1.th1 hm1N).mp ((FINSEQ_1.def3 hXYof.1) ▸ hm1XY)
          have hlYN := FINSEQ_1.len_isNatural hYof.1
          have hlYR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlYN)
          have hm1R := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hm1N)
          have hm1pos : (∅ : TarskiSet.{u}) <ᵉ m1 := ⟨NAT_1.nat_nonneg hm1N, fun h0 =>
            zero_lt_one.2 (XXREAL_0.th1 zero_isExtReal one_isExtReal zero_lt_one.1 (h0 ▸ h1m1))⟩
          have hlt : FINSEQ_1.len (FinS F Y) <ᵉ (FINSEQ_1.len (FinS F Y) +ᶜ m1) := by
            have h := XREAL_1.th8 zero_isReal hm1R hlYR hlYR hm1pos (XXREAL_0.le_refl (XREAL_0.real_isExtReal hlYR))
            rwa [real_zero_add hlYR, XCMPLX_0.add_comm (XREAL_0.real_isComplex hm1R) (XREAL_0.real_isComplex hlYR)] at h
          have hle2 := XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.add_isReal hlYR hm1R))
            (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr he2N)))
            (XREAL_0.real_isExtReal hlYR) hle h2le
          exact False.elim (hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hlYR) (XREAL_0.real_isExtReal (XREAL_0.add_isReal hlYR hm1R)) hlt.1 hle2))
        · rw [(FINSEQ_1.def7 hYof.1 hXYof.1).2.2 m1 hm1XY, (FINSEQ_1.def7 hYof.1 hXYof.1).2.2 m2 hm2XY]
          have hlYN := FINSEQ_1.len_isNatural hYof.1
          have hlYR := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hlYN)
          have hm1R := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hm1N)
          have hm2R := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hm2N)
          have hmle : m1 ≤ᵉ m2 := by
            have h := (XREAL_1.th6 hm1R hm2R hlYR).mpr
              (by rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hm1R) (XREAL_0.real_isComplex hlYR),
                      XCMPLX_0.add_comm (XREAL_0.real_isComplex hm2R) (XREAL_0.real_isComplex hlYR)]; exact hle)
            exact h
          exact hXYni m1 m2
            (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hm1N)))
            (XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hm2N)))
            hm1XY hm2XY hmle
  have heq := th76 hD hF (hU.symm ▸ hfin) hdisj
  rw [hU] at heq
  exact RFINSEQ.th23 hFSof hcat_of hFSni hcat_ni heq

/-- RFUNCT_3:73 (Th73): Z = dom(F|X) is finite → FinS(F - r, X) = FinS(F, X) - (card Z |-> r). -/
theorem th73 {D F r X Z : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hr : XREAL_0.isReal r)
    (hZfin : FINSET_1.isFinite Z) (hZ : Z = RELAT_1.dom (RELAT_1.restrict F X)) :
    FinS (VALUED_1.fsubr F r) X = VALUED_1.fsub (FinS F X) (FINSEQ_2.constSeq (CARD_1.card Z) r) := by
  have hrc := XREAL_0.real_isComplex hr
  obtain ⟨hdomFr, happFr⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) hrc
  have hFr : PARTFUN1.isPartFunc (VALUED_1.fsubr F r) D NUMBERS.REAL := by
    refine partFunc_mk (VALUED_1.fsubr_isFunction F r) (hdomFr ▸ partFunc_dom_sub hF) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fsubr_isFunction F r).2).mp hy
    rw [happFr x (hdomFr ▸ hx)]
    exact XREAL_0.sub_isReal (partFunc_apply_isReal hF) hr
  have hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) := hZ ▸ hZfin
  have hdom_eq : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fsubr F r) X) = RELAT_1.dom (RELAT_1.restrict F X) := by
    rw [RELAT_1.th61, RELAT_1.th61, hdomFr]
  have hfinFr : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict (VALUED_1.fsubr F r) X)) := hdom_eq ▸ hfin
  obtain ⟨hFSof, hFSni, hFSeq⟩ := def13_spec hF hfin
  have hlenZ : FINSEQ_1.len (FinS F X) = CARD_1.card Z := th67 hD hF hZfin hZ
  have hcN : ORDINAL1.isNatural (CARD_1.card Z) := finite_card_isNatural hZfin
  let C := FINSEQ_2.constSeq (CARD_1.card Z) r
  have hC_dom : RELAT_1.dom C = FINSEQ_1.Seg (CARD_1.card Z) := (constSeq_dom hcN r)
  have hFS_dom : RELAT_1.dom (FinS F X) = FINSEQ_1.Seg (CARD_1.card Z) := by
    rw [← FINSEQ_1.def3 hFSof.1, hlenZ]
  -- Show R := FinS(F, X) - (card Z |-> r) is a non-increasing FinSeq of REAL equal to fsubr (FinS F X) r!
  let R := VALUED_1.fsub (FinS F X) C
  have hR_eq_fsubr : R = VALUED_1.fsubr (FinS F X) r := by
    have hFS_cv : VALUED_0.isComplexValued (FinS F X) := fun y hy => XREAL_0.real_isComplex (hFSof.2 y hy)
    have hC_cv : VALUED_0.isComplexValued C := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 ((FINSEQ_2.constSeq_isFinSequence hcN r).1).2).mp hy
      rw [FINSEQ_2.th57 (hC_dom ▸ hk)]; exact hrc
    obtain ⟨hdomS, happS⟩ := VALUED_1.th3 hFSof.1.1 hFS_cv hrc
    refine FUNCT_1.th2 (VALUED_1.fsub_isFunction _ _) (VALUED_1.fsubr_isFunction _ r) ?_ ?_
    · rw [VALUED_1.th12, hdomS, hFS_dom, hC_dom, inter_self]
    · intro k hk
      rw [VALUED_1.th12, hFS_dom, hC_dom, inter_self] at hk
      rw [VALUED_1.th13 ((FINSEQ_2.constSeq_isFinSequence hcN r).1) hC_cv (by rw [VALUED_1.th12, hFS_dom, hC_dom, inter_self]; exact hk),
          FINSEQ_2.th57 hk, happS k (hFS_dom.symm ▸ hk)]
  have hR_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R := by
    have hdomR : RELAT_1.dom R = FINSEQ_1.Seg (CARD_1.card Z) := by
      rw [VALUED_1.th12, hFS_dom, hC_dom, inter_self]
    refine ⟨⟨VALUED_1.fsub_isFunction _ _, CARD_1.card Z, hcN, hdomR⟩, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fsub_isFunction _ _).2).mp hy
    have hC_cv : VALUED_0.isComplexValued C := fun z hz => by
      obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 ((FINSEQ_2.constSeq_isFinSequence hcN r).1).2).mp hz
      rw [FINSEQ_2.th57 (hC_dom ▸ hj)]; exact hrc
    rw [VALUED_1.th13 ((FINSEQ_2.constSeq_isFinSequence hcN r).1) hC_cv hk, FINSEQ_2.th57 (hdomR ▸ hk)]
    exact XREAL_0.sub_isReal (hFSof.2 _ ((FUNCT_1.def3 hFSof.1.1.2).mpr ⟨k, hFS_dom.symm ▸ (hdomR ▸ hk), rfl⟩)) hr
  have hR_ni : VALUED_0.isNonIncreasing R := by
    intro e1 e2 he1 he2 h1 h2 hle
    have hFS_cv : VALUED_0.isComplexValued (FinS F X) := fun y hy => XREAL_0.real_isComplex (hFSof.2 y hy)
    obtain ⟨hdomS, happS⟩ := VALUED_1.th3 hFSof.1.1 hFS_cv hrc
    rw [hR_eq_fsubr, hdomS] at h1 h2
    rw [hR_eq_fsubr, happS e1 h1, happS e2 h2]
    exact (XREAL_1.th9 (hFSof.2 _ ((FUNCT_1.def3 hFSof.1.1.2).mpr ⟨e2, h2, rfl⟩))
      (hFSof.2 _ ((FUNCT_1.def3 hFSof.1.1.2).mpr ⟨e1, h1, rfl⟩)) hr).mp (hFSni e1 e2 he1 he2 h1 h2 hle)
  have hR_eq : CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict (VALUED_1.fsubr F r) X) R := by
    rw [hR_eq_fsubr, ← th49 hD hF hr]
    have hFX : PARTFUN1.isPartFunc (RELAT_1.restrict F X) D NUMBERS.REAL :=
      partFunc_mk (FUNCT_1.restrict_isFunction hF.1)
        (XBOOLE_1.th1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th17) (partFunc_dom_sub hF))
        (XBOOLE_1.th1 RELAT_1.th70 (partFunc_isRealValued hF))
    have hFS_pf : PARTFUN1.isPartFunc (FinS F X) (RELAT_1.dom (FinS F X)) NUMBERS.REAL :=
      partFunc_mk hFSof.1.1 (TARSKI.subset_refl _) hFSof.2
    by_cases hdomE : RELAT_1.dom (FinS F X) = ∅
    · have h0 : FinS F X = ∅ := rel_eq_empty_of_dom_empty hFSof.1.1.1 hdomE
      have hcard0 : CARD_1.card Z = ∅ := hlenZ ▸ h0 ▸ FINSEQ_1.len_empty
      have hZ0 : Z = ∅ := card_eq_empty_iff.mp hcard0
      have hFX0 : RELAT_1.restrict F X = ∅ := rel_eq_empty_of_dom_empty (FUNCT_1.restrict_isFunction hF.1).1 (hZ ▸ hZ0)
      rw [hFX0, h0]
      exact fiberwise_refl _
    · exact (th51 hD hdomE hFX hFS_pf hr).mp hFSeq
  exact def13_unique hFr hfinFr hR_of hR_ni hR_eq

/-- RFUNCT_3:72 (Th72): dom(F|X) is finite ∧ d ∈ dom(F|X) →
(FinS(F-r, X).(len FinS(F-r, X)) = (F-r).d ↔ FinS(F, X).(len FinS(F, X)) = F.d). -/
theorem th72 {D F r X d : TarskiSet.{u}} (hD : D ≠ ∅) (_hdD : d ∈ D)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hr : XREAL_0.isReal r)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hd : d ∈ RELAT_1.dom (RELAT_1.restrict F X)) :
    FUNCT_1.apply (FinS (VALUED_1.fsubr F r) X) (FINSEQ_1.len (FinS (VALUED_1.fsubr F r) X)) =
      FUNCT_1.apply (VALUED_1.fsubr F r) d ↔
    FUNCT_1.apply (FinS F X) (FINSEQ_1.len (FinS F X)) = FUNCT_1.apply F d := by
  have hrc := XREAL_0.real_isComplex hr
  obtain ⟨hdomFr, happFr⟩ := VALUED_1.th3 hF.1 (partFunc_isComplexValued hF) hrc
  have hFr : PARTFUN1.isPartFunc (VALUED_1.fsubr F r) D NUMBERS.REAL := by
    refine partFunc_mk (VALUED_1.fsubr_isFunction F r) (hdomFr ▸ partFunc_dom_sub hF) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fsubr_isFunction F r).2).mp hy
    rw [happFr x (hdomFr ▸ hx)]
    exact XREAL_0.sub_isReal (partFunc_apply_isReal hF) hr
  have hdom_eq : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fsubr F r) X) = RELAT_1.dom (RELAT_1.restrict F X) := by
    rw [RELAT_1.th61, RELAT_1.th61, hdomFr]
  have hlen1 := th67 hD hF hfin rfl
  have hlen2 := th67 hD hFr hfin hdom_eq.symm
  rw [hlen2, ← hlen1, th73 hD hF hr hfin rfl]
  have hFSof := (def13_spec hF hfin).1
  have hdF : d ∈ RELAT_1.dom F := by rw [RELAT_1.th61] at hd; exact ((XBOOLE_0.def4 _ _ _).mp hd).1
  rw [happFr d hdF]
  have hlen_ne : FINSEQ_1.len (FinS F X) ≠ ∅ := by
    intro h0
    have hZ0 : RELAT_1.dom (RELAT_1.restrict F X) = ∅ := (card_eq_empty_iff).mp (hlen1.symm.trans h0)
    rw [hZ0] at hd; exact not_mem_empty d hd
  have hlast_seg : FINSEQ_1.len (FinS F X) ∈ FINSEQ_1.Seg (FINSEQ_1.len (FinS F X)) :=
    (FINSEQ_1.th3 (FINSEQ_1.len_isNatural hFSof.1)).resolve_left hlen_ne
  have hcN := finite_card_isNatural hfin
  have hC_cv : VALUED_0.isComplexValued (FINSEQ_2.constSeq (CARD_1.card (RELAT_1.dom (RELAT_1.restrict F X))) r) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 ((FINSEQ_2.constSeq_isFinSequence hcN r).1).2).mp hy
    rw [FINSEQ_2.th57 ((constSeq_dom hcN r) ▸ hk)]; exact hrc
  have hdom_sub : FINSEQ_1.len (FinS F X) ∈
      RELAT_1.dom (VALUED_1.fsub (FinS F X) (FINSEQ_2.constSeq (CARD_1.card (RELAT_1.dom (RELAT_1.restrict F X))) r)) := by
    rw [VALUED_1.th12, ← FINSEQ_1.def3 hFSof.1, constSeq_dom hcN r, ← hlen1, inter_self]
    exact hlast_seg
  rw [VALUED_1.th13 ((FINSEQ_2.constSeq_isFinSequence hcN r).1) hC_cv hdom_sub,
      FINSEQ_2.th57 (hlen1 ▸ hlast_seg)]
  have hlc := XREAL_0.real_isComplex (hFSof.2 _ ((FUNCT_1.def3 hFSof.1.1.2).mpr ⟨_, (FINSEQ_1.def3 hFSof.1) ▸ hlast_seg, rfl⟩))
  have hfc := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := d))
  constructor
  · intro heq
    have h1 : (FUNCT_1.apply (FinS F X) (FINSEQ_1.len (FinS F X)) -ᶜ r) +ᶜ r = (FUNCT_1.apply F d -ᶜ r) +ᶜ r :=
      congrArg (fun z => z +ᶜ r) heq
    rwa [← XCMPLX_1.th27 hlc hrc, ← XCMPLX_1.th27 hfc hrc] at h1
  · intro heq; rw [heq]

/-- RFUNCT_3:74: dom(F|X) is finite ∧ (∀ d ∈ dom(F|X), F.d ≥ 0) → FinS(max+ F, X) = FinS(F, X). -/
theorem th74 {D F X : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hnn : ∀ d, d ∈ RELAT_1.dom (RELAT_1.restrict F X) → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F d) :
    FinS (maxPosF F) X = FinS F X := by
  have hFX : PARTFUN1.isPartFunc (RELAT_1.restrict F X) D NUMBERS.REAL :=
    partFunc_mk (FUNCT_1.restrict_isFunction hF.1)
      (XBOOLE_1.th1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th17) (partFunc_dom_sub hF))
      (XBOOLE_1.th1 RELAT_1.th70 (partFunc_isRealValued hF))
  have hmp_eq : RELAT_1.restrict (maxPosF F) X = RELAT_1.restrict F X := by
    rw [th44 _hD hF]
    exact th46 _hD hFX (fun d hd => by
      have hdX : d ∈ X := by rw [RELAT_1.th61] at hd; exact ((XBOOLE_0.def4 _ _ _).mp hd).2
      rw [FUNCT_1.th49 hF.1.2 hdX]; exact hnn d hd)
  obtain ⟨h1, h2, h3⟩ := def13_spec hF hfin
  exact def13_unique (maxPosF_isPartFunc hF) (hmp_eq.symm ▸ hfin) h1 h2 (hmp_eq.symm ▸ h3)

/-- RFUNCT_3:75: Z = dom(F|X) is finite ∧ rng(F|X) = {r} → FinS(F, X) = card(Z) |-> r. -/
theorem th75 {D F X r Z : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hr : XREAL_0.isReal r)
    (hZfin : FINSET_1.isFinite Z) (hZ : Z = RELAT_1.dom (RELAT_1.restrict F X))
    (hrng : RELAT_1.rng (RELAT_1.restrict F X) = TARSKI.singleton r) :
    FinS F X = FINSEQ_2.constSeq (CARD_1.card Z) r := by
  have hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) := hZ ▸ hZfin
  have hcN := finite_card_isNatural hZfin
  let C := FINSEQ_2.constSeq (CARD_1.card Z) r
  have hC_fun := (FINSEQ_2.constSeq_isFinSequence hcN r).1
  have hC_dom := constSeq_dom hcN r
  have hC_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL C := by
    refine ⟨⟨hC_fun, CARD_1.card Z, hcN, hC_dom⟩, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hC_fun.2).mp hy
    rw [FINSEQ_2.th57 (hC_dom ▸ hk)]; exact hr
  have hC_ni : VALUED_0.isNonIncreasing C := by
    intro e1 e2 _ _ h1 h2 _
    rw [hC_dom] at h1 h2
    rw [FINSEQ_2.th57 h1, FINSEQ_2.th57 h2]
    exact XXREAL_0.le_refl (XREAL_0.real_isExtReal hr)
  have hC_eq : CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F X) C := by
    intro y
    unfold RELAT_1.Coim
    by_cases hyr : y = r
    · have h1 : RELAT_1.invimage (RELAT_1.restrict F X) (TARSKI.singleton y) = Z := by
        apply eq_of_mem; intro x
        rw [preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1), hZ]
        refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
        have hm : FUNCT_1.apply (RELAT_1.restrict F X) x ∈ RELAT_1.rng (RELAT_1.restrict F X) :=
          (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hF.1).2).mpr ⟨x, hx, rfl⟩
        rw [hrng, TARSKI.def1] at hm; exact hm.trans hyr.symm
      have h2 : RELAT_1.invimage C (TARSKI.singleton y) = FINSEQ_1.Seg (CARD_1.card Z) := by
        apply eq_of_mem; intro k
        rw [preimage_singleton_iff hC_fun, hC_dom]
        exact ⟨And.left, fun hk => ⟨hk, by rw [FINSEQ_2.th57 hk, hyr]⟩⟩
      rw [h1, h2, FINSEQ_1.th57 hcN]
    · have h1 : RELAT_1.invimage (RELAT_1.restrict F X) (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro x
        rw [preimage_singleton_iff (FUNCT_1.restrict_isFunction hF.1)]
        refine ⟨fun ⟨hx, happ⟩ => ?_, fun h => absurd h (not_mem_empty x)⟩
        have hm : y ∈ RELAT_1.rng (RELAT_1.restrict F X) :=
          (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hF.1).2).mpr ⟨x, hx, happ.symm⟩
        rw [hrng, TARSKI.def1] at hm; exact absurd hm hyr
      have h2 : RELAT_1.invimage C (TARSKI.singleton y) = ∅ := by
        apply eq_of_mem; intro k
        rw [preimage_singleton_iff hC_fun, hC_dom]
        exact ⟨fun ⟨hk, happ⟩ => absurd (happ.symm.trans (FINSEQ_2.th57 hk)) hyr,
               fun h => absurd h (not_mem_empty k)⟩
      rw [h1, h2]
  exact def13_unique hF hfin hC_of hC_ni hC_eq

/-- RFUNCT_3:def 14 (Def14): Sum(F, X) = Sum FinS(F, X). -/
noncomputable def SumF (F X : TarskiSet.{u}) : TarskiSet.{u} :=
  RVSUM_1.Sum (FinS F X)

theorem def14 (F X : TarskiSet.{u}) : SumF F X = RVSUM_1.Sum (FinS F X) := rfl

/-- RFUNCT_3:77 (Th77): dom(F|X) is finite → Sum(r(#)F, X) = r * Sum(F, X). -/
theorem th77 {D F X r : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hr : XREAL_0.isReal r)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X))) :
    SumF (VALUED_1.smul r F) X = r *ᶜ SumF F X := by
  have hrc := XREAL_0.real_isComplex hr
  have hrF : PARTFUN1.isPartFunc (VALUED_1.smul r F) D NUMBERS.REAL :=
    partFunc_mem_PFuncs.mp (redef_smul_mem_PFuncs (partFunc_mem_PFuncs.mpr hF) hr)
  have hdom_eq : RELAT_1.dom (RELAT_1.restrict (VALUED_1.smul r F) X) = RELAT_1.dom (RELAT_1.restrict F X) := by
    rw [RELAT_1.th61, RELAT_1.th61, VALUED_1.def5_dom]
  have hfin_rF : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict (VALUED_1.smul r F) X)) := hdom_eq ▸ hfin
  obtain ⟨hFSof, _, hFSeq⟩ := def13_spec hF hfin
  obtain ⟨hrFSof, _, hrFSeq⟩ := def13_spec hrF hfin_rF
  unfold SumF
  by_cases hr0 : r = ∅
  · subst hr0
    rw [real_zero_mul (RVSUM_1.Sum_isReal hFSof)]
    -- Every value of (0(#)F)|X is 0, so FinS(0(#)F, X) = card |-> 0 (or empty if dom = ∅)
    by_cases hdomE : RELAT_1.dom (RELAT_1.restrict (VALUED_1.smul ∅ F) X) = ∅
    · have hlen := th67 hD hrF FINSET_1.empty_isFinite hdomE.symm
      rw [CARD_1.th27] at hlen
      rw [(finseq_len_zero_iff hrFSof.1).mp hlen, RVSUM_1.th72]
    · have hrng0 : RELAT_1.rng (RELAT_1.restrict (VALUED_1.smul ∅ F) X) = TARSKI.singleton ∅ := by
        apply eq_of_mem; intro y; rw [TARSKI.def1]
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hrF.1).2).mp hy
          have hxX : x ∈ X := by rw [RELAT_1.th61] at hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2
          rw [FUNCT_1.th49 hrF.1.2 hxX, VALUED_1.th6 zero_isComplex x, real_zero_mul (partFunc_apply_isReal hF)]
        · rintro rfl
          obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hdomE
          have hxX : x ∈ X := by rw [RELAT_1.th61] at hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2
          refine (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hrF.1).2).mpr ⟨x, hx, ?_⟩
          rw [FUNCT_1.th49 hrF.1.2 hxX, VALUED_1.th6 zero_isComplex x, real_zero_mul (partFunc_apply_isReal hF)]
      rw [th75 hD hrF zero_isReal hfin_rF rfl hrng0,
          RVSUM_1.th80 (finite_card_isNatural hfin_rF) zero_isReal,
          real_mul_zero (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hfin_rF)))]
  · -- r ≠ 0: FinS(r(#)F, X) is fiberwise equipotent to r(#)FinS(F, X), so their Sums are equal!
    have hsmul_restrict : RELAT_1.restrict (VALUED_1.smul r F) X = VALUED_1.smul r (RELAT_1.restrict F X) := by
      refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hrF.1) (VALUED_1.smul_isFunction r _) ?_ ?_
      · rw [RELAT_1.th61, VALUED_1.def5_dom, VALUED_1.def5_dom, RELAT_1.th61]
      · intro x hx
        have hxX : x ∈ X := by rw [RELAT_1.th61] at hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2
        rw [FUNCT_1.th49 hrF.1.2 hxX, VALUED_1.th6 hrc x, VALUED_1.th6 hrc x, FUNCT_1.th49 hF.1.2 hxX]
    have hsmul_fs : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.smul r (FinS F X)) := by
      refine ⟨⟨VALUED_1.smul_isFunction r _, FINSEQ_1.len (FinS F X), FINSEQ_1.len_isNatural hFSof.1,
              by rw [VALUED_1.def5_dom, ← FINSEQ_1.def3 hFSof.1]⟩, fun y hy => ?_⟩
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (VALUED_1.smul_isFunction r _).2).mp hy
      rw [VALUED_1.def5_dom] at hk
      rw [VALUED_1.th6 hrc k]
      exact XREAL_0.mul_isReal hr (hFSof.2 _ ((FUNCT_1.def3 hFSof.1.1.2).mpr ⟨k, hk, rfl⟩))
    have hfw : CLASSES1.areFiberwiseEquipotent (FinS (VALUED_1.smul r F) X) (VALUED_1.smul r (FinS F X)) := by
      refine fiberwise_trans (fiberwise_symm hrFSeq) ?_
      rw [hsmul_restrict]
      by_cases hdomE : RELAT_1.dom (FinS F X) = ∅
      · have h0 : FinS F X = ∅ := rel_eq_empty_of_dom_empty hFSof.1.1.1 hdomE
        have hcard0 : CARD_1.card (RELAT_1.dom (RELAT_1.restrict F X)) = ∅ :=
          (th67 hD hF hfin rfl).symm.trans (h0 ▸ FINSEQ_1.len_empty)
        have hFX0 : RELAT_1.restrict F X = ∅ :=
          rel_eq_empty_of_dom_empty (FUNCT_1.restrict_isFunction hF.1).1 (card_eq_empty_iff.mp hcard0)
        rw [hFX0, h0]; exact fiberwise_refl _
      · have hFX : PARTFUN1.isPartFunc (RELAT_1.restrict F X) D NUMBERS.REAL :=
          partFunc_mk (FUNCT_1.restrict_isFunction hF.1)
            (XBOOLE_1.th1 (by rw [RELAT_1.th61]; exact XBOOLE_1.th17) (partFunc_dom_sub hF))
            (XBOOLE_1.th1 RELAT_1.th70 (partFunc_isRealValued hF))
        have hFS_pf : PARTFUN1.isPartFunc (FinS F X) (RELAT_1.dom (FinS F X)) NUMBERS.REAL :=
          partFunc_mk hFSof.1.1 (TARSKI.subset_refl _) hFSof.2
        exact (th11 hD hdomE hFX hFS_pf hr hr0).mp hFSeq
    rw [RFINSEQ.th9 hrFSof hsmul_fs hfw, RVSUM_1.th87 hr hFSof]

/-- RFUNCT_3:81: Sum(F, ∅) = 0. -/
theorem th81 {D F : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) :
    SumF F (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold SumF; rw [th68 hD hF, RVSUM_1.th72]

/-- RFUNCT_3:82: d ∈ dom F → Sum(F, {d}) = F.d. -/
theorem th82 {D F d : TarskiSet.{u}} (hD : D ≠ ∅) (hdD : d ∈ D)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hd : d ∈ RELAT_1.dom F) :
    SumF F (TARSKI.singleton d) = FUNCT_1.apply F d := by
  unfold SumF; rw [th69 hD hdD hF hd, RVSUM_1.th73 (partFunc_apply_isReal hF)]

/-- RFUNCT_3:83: dom(F|(X ∪ Y)) is finite ∧ X misses Y → Sum(F, X ∪ Y) = Sum(F, X) + Sum(F, Y). -/
theorem th83 {D F X Y : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (X ∪ Y))))
    (hdisj : X ∩ Y = ∅) :
    SumF F (X ∪ Y) = SumF F X +ᶜ SumF F Y := by
  have hfinX : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right XBOOLE_1.th7) hfin
  have hfinY : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F Y)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right union_sub_right) hfin
  have hXYof := (def13_spec hF hfin).1
  have hXof := (def13_spec hF hfinX).1
  have hYof := (def13_spec hF hfinY).1
  have hcat_of : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.concat (FinS F X) (FinS F Y)) := by
    refine ⟨FINSEQ_1.concat_isFinSequence hXof.1 hYof.1, fun y hy => ?_⟩
    rw [FINSEQ_1.th31 hXof.1 hYof.1] at hy
    rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
    · exact hXof.2 y h1
    · exact hYof.2 y h2
  unfold SumF
  rw [RFINSEQ.th9 hXYof hcat_of (th76 hD hF hfin hdisj), RVSUM_1.th75 hXof hYof]

/-- RFUNCT_3:84: dom(F|(X ∪ Y)) is finite ∧ dom(F|X) misses dom(F|Y) →
Sum(F, X ∪ Y) = Sum(F, X) + Sum(F, Y). -/
theorem th84 {D F X Y : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (X ∪ Y))))
    (hdisj : RELAT_1.dom (RELAT_1.restrict F X) ∩ RELAT_1.dom (RELAT_1.restrict F Y) = ∅) :
    SumF F (X ∪ Y) = SumF F X +ᶜ SumF F Y := by
  have hfinX : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right XBOOLE_1.th7) hfin
  have hfinY : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F Y)) :=
    FINSET_1.subset_isFinite (by rw [RELAT_1.th61, RELAT_1.th61]; exact inter_mono_right union_sub_right) hfin
  have hdomU : RELAT_1.dom (RELAT_1.restrict F (X ∪ Y)) =
      RELAT_1.dom (RELAT_1.restrict F X) ∪ RELAT_1.dom (RELAT_1.restrict F Y) := by
    rw [RELAT_1.th61, RELAT_1.th61, RELAT_1.th61, XBOOLE_1.th23]
  have hfinU : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F
      (RELAT_1.dom (RELAT_1.restrict F X) ∪ RELAT_1.dom (RELAT_1.restrict F Y)))) := by
    rw [← hdomU, RELAT_1.th61, RELAT_1.th61, ← XBOOLE_1.th16, inter_self, ← RELAT_1.th61]
    exact hfin
  have h83 := th83 hD hF hfinU hdisj
  unfold SumF at h83 ⊢
  rw [← hdomU, th63 hD hF hfin, th63 hD hF hfinX, th63 hD hF hfinY] at h83
  exact h83

/-- RFUNCT_3:78 (Th78): Y = dom(F|X) is finite ∧ dom(F|X) = dom(G|X) →
Sum(F + G, X) = Sum(F, X) + Sum(G, X). -/
theorem th78 {D F G X Y : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G D NUMBERS.REAL)
    (hYfin : FINSET_1.isFinite Y) (hY : Y = RELAT_1.dom (RELAT_1.restrict F X))
    (hdomEq : RELAT_1.dom (RELAT_1.restrict F X) = RELAT_1.dom (RELAT_1.restrict G X)) :
    SumF (VALUED_1.fadd F G) X = SumF F X +ᶜ SumF G X := by
  have hFG : PARTFUN1.isPartFunc (VALUED_1.fadd F G) D NUMBERS.REAL :=
    partFunc_mem_PFuncs.mp (redef_fadd_mem_PFuncs (partFunc_mem_PFuncs.mpr hF) (partFunc_mem_PFuncs.mpr hG))
  have hkey : ∀ n, ORDINAL1.isNatural n →
      ∀ Z, FINSET_1.isFinite Z → CARD_1.card Z = n →
        Z = RELAT_1.dom (RELAT_1.restrict F Z) →
        Z = RELAT_1.dom (RELAT_1.restrict G Z) →
        SumF (VALUED_1.fadd F G) Z = SumF F Z +ᶜ SumF G Z := by
    refine NAT_1.sch_NatInd (fun n =>
      ∀ Z, FINSET_1.isFinite Z → CARD_1.card Z = n →
        Z = RELAT_1.dom (RELAT_1.restrict F Z) →
        Z = RELAT_1.dom (RELAT_1.restrict G Z) →
        SumF (VALUED_1.fadd F G) Z = SumF F Z +ᶜ SumF G Z) ?_ ?_
    · intro Z _ hcard0 _ _
      have hZ0 : Z = ∅ := (card_eq_empty_iff).mp hcard0
      rw [hZ0, th81 hD hFG, th81 hD hF, th81 hD hG, real_zero_add zero_isReal]
    · intro k hk ih Z hZfin hcard hZF hZG
      have hZne : Z ≠ ∅ := fun h0 => succ_ne_zero hk (hcard.symm.trans (h0 ▸ CARD_1.th27))
      obtain ⟨d, hdZ⟩ := exists_mem_of_ne_empty hZne
      have hdF : d ∈ RELAT_1.dom F := by
        have h := hZF ▸ hdZ; rw [RELAT_1.th61] at h; exact ((XBOOLE_0.def4 _ _ _).mp h).1
      have hdG : d ∈ RELAT_1.dom G := by
        have h := hZG ▸ hdZ; rw [RELAT_1.th61] at h; exact ((XBOOLE_0.def4 _ _ _).mp h).1
      have hdD : d ∈ D := partFunc_dom_sub hF d hdF
      have hdFG : d ∈ RELAT_1.dom (VALUED_1.fadd F G) := by
        rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hdF, hdG⟩
      let Z' := Z \ TARSKI.singleton d
      have hZ'fin : FINSET_1.isFinite Z' := FINSET_1.subset_isFinite XBOOLE_1.th36 hZfin
      have hZ_union : Z' ∪ TARSKI.singleton d = Z := by
        apply eq_of_mem; intro x; rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
        exact ⟨fun h => h.elim And.left (fun hx => hx ▸ hdZ),
               fun hx => by by_cases hxd : x = d; exact Or.inr hxd; exact Or.inl ⟨hx, hxd⟩⟩
      have hdisj : Z' ∩ TARSKI.singleton d = ∅ := by
        apply eq_of_mem; intro x; rw [XBOOLE_0.def4, XBOOLE_0.def5, TARSKI.def1]
        exact ⟨fun ⟨⟨_, hne⟩, heq⟩ => absurd heq hne, fun h => absurd h (not_mem_empty x)⟩
      have hZ'card : CARD_1.card Z' = k := by
        have hd_not : d ∉ Z' := fun hm => ((XBOOLE_0.def5 _ _ _).mp hm).2 ((TARSKI.def1 d d).mpr rfl)
        have h1 := CARD_2.th41 hZ'fin hd_not
        rw [hZ_union, hcard] at h1
        exact (XCMPLX_1.th2 (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hk)))
          (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr (finite_card_isNatural hZ'fin))))
          one_isComplex h1).symm
      have hZ'F : Z' = RELAT_1.dom (RELAT_1.restrict F Z') := by
        apply eq_of_mem; intro x; rw [RELAT_1.th61, XBOOLE_0.def4]
        refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
        have hxZ : x ∈ Z := XBOOLE_1.th36 x hx
        have h := hZF ▸ hxZ; rw [RELAT_1.th61] at h; exact ((XBOOLE_0.def4 _ _ _).mp h).1
      have hZ'G : Z' = RELAT_1.dom (RELAT_1.restrict G Z') := by
        apply eq_of_mem; intro x; rw [RELAT_1.th61, XBOOLE_0.def4]
        refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
        have hxZ : x ∈ Z := XBOOLE_1.th36 x hx
        have h := hZG ▸ hxZ; rw [RELAT_1.th61] at h; exact ((XBOOLE_0.def4 _ _ _).mp h).1
      have hfin_FG_Z : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict (VALUED_1.fadd F G) (Z' ∪ TARSKI.singleton d))) := by
        rw [hZ_union, RELAT_1.th61]; exact FINSET_1.subset_isFinite inter_sub_right hZfin
      have hfin_F_Z : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F (Z' ∪ TARSKI.singleton d))) := by
        rw [hZ_union, RELAT_1.th61]; exact FINSET_1.subset_isFinite inter_sub_right hZfin
      have hfin_G_Z : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict G (Z' ∪ TARSKI.singleton d))) := by
        rw [hZ_union, RELAT_1.th61]; exact FINSET_1.subset_isFinite inter_sub_right hZfin
      rw [← hZ_union, th83 hD hFG hfin_FG_Z hdisj, th83 hD hF hfin_F_Z hdisj, th83 hD hG hfin_G_Z hdisj,
          ih Z' hZ'fin hZ'card hZ'F hZ'G,
          th82 hD hdD hFG hdFG, th82 hD hdD hF hdF, th82 hD hdD hG hdG,
          VALUED_1.def1_apply hdFG]
      have hA := XREAL_0.real_isComplex (RVSUM_1.Sum_isReal (def13_spec hF (hZ'F ▸ hZ'fin)).1)
      have hB := XREAL_0.real_isComplex (RVSUM_1.Sum_isReal (def13_spec hG (hZ'G ▸ hZ'fin)).1)
      have hC := XREAL_0.real_isComplex (partFunc_apply_isReal hF (x := d))
      have hDc := XREAL_0.real_isComplex (partFunc_apply_isReal hG (x := d))
      unfold SumF
      rw [← XCMPLX_1.th1 hA hB (XCMPLX_0.add_isComplex hC hDc),
          XCMPLX_1.th1 hB hC hDc, XCMPLX_0.add_comm hB hC,
          ← XCMPLX_1.th1 hC hB hDc, XCMPLX_1.th1 hA hC (XCMPLX_0.add_isComplex hB hDc)]
  have hYFG : Y = RELAT_1.dom (RELAT_1.restrict (VALUED_1.fadd F G) X) := by
    rw [RELAT_1.th61, VALUED_1.def1_dom]
    apply eq_of_mem; intro x; rw [XBOOLE_0.def4, XBOOLE_0.def4]
    constructor
    · intro hx
      have hxF : x ∈ RELAT_1.dom (RELAT_1.restrict F X) := hY ▸ hx
      have hxG : x ∈ RELAT_1.dom (RELAT_1.restrict G X) := hdomEq ▸ hxF
      rw [RELAT_1.th61, XBOOLE_0.def4] at hxF hxG
      exact ⟨⟨hxF.1, hxG.1⟩, hxF.2⟩
    · rintro ⟨⟨hxF, _⟩, hxX⟩
      rw [hY, RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxF, hxX⟩
  have hYF : Y = RELAT_1.dom (RELAT_1.restrict F Y) := by
    rw [hY, RELAT_1.th61, RELAT_1.th61, ← XBOOLE_1.th16, inter_self]
  have hYG : Y = RELAT_1.dom (RELAT_1.restrict G Y) := by
    rw [hY, hdomEq, RELAT_1.th61, RELAT_1.th61, ← XBOOLE_1.th16, inter_self]
  have hfinF : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) := hY ▸ hYfin
  have hfinG : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict G X)) := hdomEq ▸ hfinF
  have hfinFG : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict (VALUED_1.fadd F G) X)) := hYFG ▸ hYfin
  have hbase := hkey (CARD_1.card Y) (finite_card_isNatural hYfin) Y hYfin rfl hYF hYG
  unfold SumF at hbase ⊢
  rw [← th63 hD hFG hfinFG, ← hYFG, ← th63 hD hF hfinF, ← hY, ← th63 hD hG hfinG, ← hdomEq, ← hY]
  exact hbase

/-- RFUNCT_3:79: dom(F|X) is finite ∧ dom(F|X) = dom(G|X) →
Sum(F - G, X) = Sum(F, X) - Sum(G, X). -/
theorem th79 {D F G X : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hG : PARTFUN1.isPartFunc G D NUMBERS.REAL)
    (hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)))
    (hdomEq : RELAT_1.dom (RELAT_1.restrict F X) = RELAT_1.dom (RELAT_1.restrict G X)) :
    SumF (VALUED_1.fsub F G) X = SumF F X -ᶜ SumF G X := by
  have hm1 : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) := XREAL_0.neg_isReal one_isReal
  have hm1G : PARTFUN1.isPartFunc (VALUED_1.smul (-ᶜ FUNCT_3.one) G) D NUMBERS.REAL :=
    partFunc_mem_PFuncs.mp (redef_smul_mem_PFuncs (partFunc_mem_PFuncs.mpr hG) hm1)
  have hfsub_eq : VALUED_1.fsub F G = VALUED_1.fadd F (VALUED_1.smul (-ᶜ FUNCT_3.one) G) := by
    refine FUNCT_1.th2 (VALUED_1.fsub_isFunction F G) (VALUED_1.fadd_isFunction F _) ?_ ?_
    · rw [VALUED_1.th12, VALUED_1.def1_dom, VALUED_1.def5_dom]
    · intro x hx
      have hx' : x ∈ RELAT_1.dom (VALUED_1.fadd F (VALUED_1.smul (-ᶜ FUNCT_3.one) G)) := by
        rwa [VALUED_1.def1_dom, VALUED_1.def5_dom, ← VALUED_1.th12]
      rw [VALUED_1.th13 hG.1 (partFunc_isComplexValued hG) hx,
          VALUED_1.def1_apply hx', VALUED_1.th6 (XCMPLX_0.neg_isComplex one_isComplex) x,
          XCMPLX_1.th174 one_isComplex (XREAL_0.real_isComplex (partFunc_apply_isReal hG)),
          real_one_mul (partFunc_apply_isReal hG), XCMPLX_0.def8]
  have hdomEq' : RELAT_1.dom (RELAT_1.restrict F X) = RELAT_1.dom (RELAT_1.restrict (VALUED_1.smul (-ᶜ FUNCT_3.one) G) X) := by
    rw [hdomEq, RELAT_1.th61, RELAT_1.th61, VALUED_1.def5_dom]
  rw [hfsub_eq, th78 hD hF hm1G hfin rfl hdomEq', th77 hD hG hm1 (hdomEq ▸ hfin)]
  unfold SumF
  rw [XCMPLX_1.th174 one_isComplex (XREAL_0.real_isComplex (RVSUM_1.Sum_isReal (def13_spec hG (hdomEq ▸ hfin)).1)),
      real_one_mul (RVSUM_1.Sum_isReal (def13_spec hG (hdomEq ▸ hfin)).1), ← XCMPLX_0.def8]

/-- RFUNCT_3:80: Y = dom(F|X) is finite → Sum(F - r, X) = Sum(F, X) - r * card(Y). -/
theorem th80 {D F X r Y : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : PARTFUN1.isPartFunc F D NUMBERS.REAL) (hr : XREAL_0.isReal r)
    (hYfin : FINSET_1.isFinite Y) (hY : Y = RELAT_1.dom (RELAT_1.restrict F X)) :
    SumF (VALUED_1.fsubr F r) X = SumF F X -ᶜ r *ᶜ CARD_1.card Y := by
  have hfin : FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrict F X)) := hY ▸ hYfin
  have hFSof := (def13_spec hF hfin).1
  have hcN := finite_card_isNatural hYfin
  have hFS_tup : FINSEQ_2.isTupleOf (CARD_1.card Y) NUMBERS.REAL (FinS F X) :=
    ⟨hFSof, th67 hD hF hYfin hY⟩
  have hC_tup : FINSEQ_2.isTupleOf (CARD_1.card Y) NUMBERS.REAL (FINSEQ_2.constSeq (CARD_1.card Y) r) :=
    ⟨⟨FINSEQ_2.constSeq_isFinSequence hcN r,
      fun y hy => by
        obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (FINSEQ_2.constSeq_isFinSequence hcN r).1.2).mp hy
        rw [FINSEQ_2.th57 ((constSeq_dom hcN r) ▸ hk)]; exact hr⟩,
     FINSEQ_2.constSeq_len hcN r⟩
  unfold SumF
  rw [th73 hD hF hr hYfin hY, RVSUM_1.th90 hcN hFS_tup hC_tup, RVSUM_1.th80 hcN hr,
      XCMPLX_0.mul_comm (XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mpr hcN)))
        (XREAL_0.real_isComplex hr)]

end RFUNCT_3
