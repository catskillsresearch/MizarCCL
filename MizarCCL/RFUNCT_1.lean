module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2

/-!
# RFUNCT_1 — Partial Functions from a Domain to the Set of Real Numbers

Translation of Mizar 7.13.01 / MML 4.181.1147 `vendor/mml/rfunct_1.miz`
(by Jaroslaw Kotowicz, May 27, 1990) into Lean 4 using pure `TarskiSet`.

Contains:
- 2 definitions (`pdiv` / `f1 / f2` / `def1`, `pinv` / `f^` / `def2`) and
  5 redefinitions (`pdiv_isPartFunc_COMPLEX`, `pdiv_isPartFunc_REAL`,
  `pinv_isPartFunc_COMPLEX`, `pinv_isPartFunc_REAL`, `chi_isPartFunc_REAL`).
- All 94 numbered theorems (`th1`–`th94`, 0 canceled).
-/

@[expose] public section

namespace RFUNCT_1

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

/-! ## Local helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
    apply eq_of_mem; intro x
    show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
    rw [TARSKI.def1, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id⟩
  rw [h]
  exact XREAL_0.natural_isReal
    ((ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1))

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem neg_one_isComplex : XCMPLX_0.isComplex (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XCMPLX_0.neg_isComplex one_isComplex

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0R h0R,
      ARYTM_0.th11 hr h0R rfl, ARYTM_0.th11 hs h0R rfl]

private theorem neg_zero_c : -ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (XCMPLX_0.neg_uniq zero_isComplex zero_isComplex (add_zero_c zero_isComplex)).symm

private theorem neg_one_ne_zero : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) ≠ ∅ := fun h => by
  have h1 := XCMPLX_0.neg_involutive one_isComplex
  rw [h, neg_zero_c] at h1
  exact one_ne_zero h1.symm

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

private theorem complexValued_apply {f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : VALUED_0.isComplexValued f) (hd : c ∈ RELAT_1.dom f) :
    XCMPLX_0.isComplex (FUNCT_1.apply f c) :=
  hc _ (FUNCT_1.th3 hf.2 hd)

private theorem realValued_apply {f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hr : VALUED_0.isRealValued f) (hd : c ∈ RELAT_1.dom f) :
    XREAL_0.isReal (FUNCT_1.apply f c) :=
  (XREAL_0.def1 _).mpr (hr _ (FUNCT_1.th3 hf.2 hd))

private theorem realValued_isComplexValued {f : TarskiSet.{u}} (hr : VALUED_0.isRealValued f) :
    VALUED_0.isComplexValued f :=
  XBOOLE_1.th1 hr XCMPLX_0.lm4

private theorem dom_subset_pf {C D f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C D) :
    RELAT_1.dom f ⊆ C := fun x hx => by
  obtain ⟨b, hb⟩ := (RELAT_1.dom_iff _ x).mp hx
  obtain ⟨a', b', ha', _, heq⟩ := (ZFMISC_1.def2 C D _).mp (hf.2 _ hb)
  have ⟨hx', _⟩ := XTUPLE_0.th1 heq
  exact hx'.symm ▸ ha'

private theorem rng_subset_pf {C D f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C D) :
    RELAT_1.rng f ⊆ D := fun y hy => by
  obtain ⟨a, ha⟩ := (RELAT_1.rng_iff _ y).mp hy
  obtain ⟨a', b', _, hb', heq⟩ := (ZFMISC_1.def2 C D _).mp (hf.2 _ ha)
  have ⟨_, hy'⟩ := XTUPLE_0.th1 heq
  exact hy'.symm ▸ hb'

private theorem mem_invimage_zero {f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    c ∈ RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) ↔
      c ∈ RELAT_1.dom f ∧ FUNCT_1.apply f c = ∅ := by
  constructor
  · intro hc
    obtain ⟨y, hcy, hy⟩ := (RELAT_1.def14 f (TARSKI.singleton ∅) c).mp hc
    have ⟨hcd, hyeq⟩ := (FUNCT_1.th1 hf.2).mp hcy
    exact ⟨hcd, hyeq.symm.trans ((TARSKI.def1 _ _).mp hy)⟩
  · rintro ⟨hcd, h0⟩
    exact (RELAT_1.def14 f (TARSKI.singleton ∅) c).mpr
      ⟨∅, (FUNCT_1.th1 hf.2).mpr ⟨hcd, h0.symm⟩, (TARSKI.def1 _ _).mpr rfl⟩

private theorem mem_dom_sdiff_zero {f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    c ∈ RELAT_1.dom f \ RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) ↔
      c ∈ RELAT_1.dom f ∧ FUNCT_1.apply f c ≠ ∅ := by
  rw [XBOOLE_0.def5, mem_invimage_zero hf]
  exact ⟨fun ⟨hd, hn⟩ => ⟨hd, fun h0 => hn ⟨hd, h0⟩⟩, fun ⟨hd, hn⟩ => ⟨hd, fun h => hn h.2⟩⟩

/-! ## Definitions 1 & 2 (`f1 / f2` and `f^`) and Redefinitions -/

/-- `RFUNCT_1:def 1` — Partial division `f1 / f2` of complex-valued functions,
with `dom (f1 / f2) = dom f1 ∩ (dom f2 \ f2"{0})`. -/
noncomputable def pdiv (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f1 ∩ (RELAT_1.dom f2 \ RELAT_1.invimage f2 (TARSKI.singleton (∅ : TarskiSet.{u}))))
    (fun c => FUNCT_1.apply f1 c *ᶜ invᶜ (FUNCT_1.apply f2 c))

theorem pdiv_isFunction (f1 f2 : TarskiSet.{u}) : FUNCT_1.isFunction (pdiv f1 f2) :=
  VALUED_1.mkFun_isFunction _ _

theorem def1_dom (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (pdiv f1 f2) =
      RELAT_1.dom f1 ∩ (RELAT_1.dom f2 \ RELAT_1.invimage f2 (TARSKI.singleton (∅ : TarskiSet.{u}))) :=
  VALUED_1.mkFun_dom _ _

theorem def1_apply {f1 f2 c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (pdiv f1 f2)) :
    FUNCT_1.apply (pdiv f1 f2) c = FUNCT_1.apply f1 c *ᶜ invᶜ (FUNCT_1.apply f2 c) :=
  VALUED_1.mkFun_apply (def1_dom f1 f2 ▸ hc)

theorem def1 {f1 f2 g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) :
    g = pdiv f1 f2 ↔
      RELAT_1.dom g = RELAT_1.dom f1 ∩ (RELAT_1.dom f2 \ RELAT_1.invimage f2 (TARSKI.singleton (∅ : TarskiSet.{u}))) ∧
      ∀ c, c ∈ RELAT_1.dom g → FUNCT_1.apply g c = FUNCT_1.apply f1 c *ᶜ invᶜ (FUNCT_1.apply f2 c) := by
  constructor
  · rintro rfl; exact ⟨def1_dom f1 f2, fun _ hc => def1_apply hc⟩
  · rintro ⟨hd, ha⟩
    exact FUNCT_1.th2 hg (pdiv_isFunction f1 f2) (hd.trans (def1_dom f1 f2).symm)
      fun c hc => (ha c hc).trans (def1_apply ((def1_dom f1 f2).symm ▸ (hd ▸ hc))).symm

theorem pdiv_isComplexValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_0.isComplexValued (pdiv f1 f2) := fun y hy => by
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (pdiv_isFunction f1 f2).2).mp hy
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (def1_dom f1 f2 ▸ hc)
  have h2d := ((XBOOLE_0.def5 _ _ _).mp h2).1
  rw [def1_apply hc]
  exact XCMPLX_0.mul_isComplex (complexValued_apply hf1 hc1 h1)
    (XCMPLX_0.inv_isComplex (complexValued_apply hf2 hc2 h2d))

theorem pdiv_isRealValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : VALUED_0.isRealValued f1) (hr2 : VALUED_0.isRealValued f2) :
    VALUED_0.isRealValued (pdiv f1 f2) := fun y hy => by
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (pdiv_isFunction f1 f2).2).mp hy
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (def1_dom f1 f2 ▸ hc)
  have h2d := ((XBOOLE_0.def5 _ _ _).mp h2).1
  rw [def1_apply hc]
  exact (XREAL_0.def1 _).mp (XREAL_0.mul_isReal (realValued_apply hf1 hr1 h1)
    (XREAL_0.inv_isReal (realValued_apply hf2 hr2 h2d)))

theorem pdiv_isPartFunc_COMPLEX {C D f1 f2 : TarskiSet.{u}} (hD : D ⊆ NUMBERS.COMPLEX)
    (hf1 : PARTFUN1.isPartFunc f1 C D) (hf2 : PARTFUN1.isPartFunc f2 C D) :
    PARTFUN1.isPartFunc (pdiv f1 f2) C NUMBERS.COMPLEX := by
  have hfn := pdiv_isFunction f1 f2
  have hc1 : VALUED_0.isComplexValued f1 := XBOOLE_1.th1 (rng_subset_pf hf1) hD
  have hc2 : VALUED_0.isComplexValued f2 := XBOOLE_1.th1 (rng_subset_pf hf2) hD
  have hrng := pdiv_isComplexValued hf1.1 hf2.1 hc1 hc2
  have hdom : RELAT_1.dom (pdiv f1 f2) ⊆ C := fun c hc =>
    dom_subset_pf hf1 c ((XBOOLE_0.def4 _ _ _).mp (def1_dom f1 f2 ▸ hc)).1
  exact ⟨hfn, fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    exact (ZFMISC_1.def2 C NUMBERS.COMPLEX _).mpr
      ⟨a, b, hdom a ((RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩),
       hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩), rfl⟩⟩

theorem pdiv_isPartFunc_REAL {C D f1 f2 : TarskiSet.{u}} (hD : D ⊆ NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 C D) (hf2 : PARTFUN1.isPartFunc f2 C D) :
    PARTFUN1.isPartFunc (pdiv f1 f2) C NUMBERS.REAL := by
  have hfn := pdiv_isFunction f1 f2
  have hr1 : VALUED_0.isRealValued f1 := XBOOLE_1.th1 (rng_subset_pf hf1) hD
  have hr2 : VALUED_0.isRealValued f2 := XBOOLE_1.th1 (rng_subset_pf hf2) hD
  have hrng := pdiv_isRealValued hf1.1 hf2.1 hr1 hr2
  have hdom : RELAT_1.dom (pdiv f1 f2) ⊆ C := fun c hc =>
    dom_subset_pf hf1 c ((XBOOLE_0.def4 _ _ _).mp (def1_dom f1 f2 ▸ hc)).1
  exact ⟨hfn, fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    exact (ZFMISC_1.def2 C NUMBERS.REAL _).mpr
      ⟨a, b, hdom a ((RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩),
       hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩), rfl⟩⟩

/-- `RFUNCT_1:def 2` — Partial reciprocal `f^` of a complex-valued function,
with `dom (f^) = dom f \ f"{0}`. -/
noncomputable def pinv (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f \ RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})))
    (fun c => invᶜ (FUNCT_1.apply f c))

theorem pinv_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (pinv f) :=
  VALUED_1.mkFun_isFunction _ _

theorem def2_dom (f : TarskiSet.{u}) :
    RELAT_1.dom (pinv f) = RELAT_1.dom f \ RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) :=
  VALUED_1.mkFun_dom _ _

theorem def2_apply {f c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (pinv f)) :
    FUNCT_1.apply (pinv f) c = invᶜ (FUNCT_1.apply f c) :=
  VALUED_1.mkFun_apply (def2_dom f ▸ hc)

theorem def2 {f g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) :
    g = pinv f ↔
      RELAT_1.dom g = RELAT_1.dom f \ RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) ∧
      ∀ c, c ∈ RELAT_1.dom g → FUNCT_1.apply g c = invᶜ (FUNCT_1.apply f c) := by
  constructor
  · rintro rfl; exact ⟨def2_dom f, fun _ hc => def2_apply hc⟩
  · rintro ⟨hd, ha⟩
    exact FUNCT_1.th2 hg (pinv_isFunction f) (hd.trans (def2_dom f).symm)
      fun c hc => (ha c hc).trans (def2_apply ((def2_dom f).symm ▸ (hd ▸ hc))).symm

theorem pinv_isComplexValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : VALUED_0.isComplexValued f) : VALUED_0.isComplexValued (pinv f) := fun y hy => by
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (pinv_isFunction f).2).mp hy
  rw [def2_apply hcd]
  exact XCMPLX_0.inv_isComplex (complexValued_apply hf hc ((XBOOLE_0.def5 _ _ _).mp (def2_dom f ▸ hcd)).1)

theorem pinv_isRealValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hr : VALUED_0.isRealValued f) : VALUED_0.isRealValued (pinv f) := fun y hy => by
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (pinv_isFunction f).2).mp hy
  rw [def2_apply hcd]
  exact (XREAL_0.def1 _).mp (XREAL_0.inv_isReal (realValued_apply hf hr ((XBOOLE_0.def5 _ _ _).mp (def2_dom f ▸ hcd)).1))

theorem pinv_isPartFunc_COMPLEX {C D f : TarskiSet.{u}} (hD : D ⊆ NUMBERS.COMPLEX)
    (hf : PARTFUN1.isPartFunc f C D) :
    PARTFUN1.isPartFunc (pinv f) C NUMBERS.COMPLEX := by
  have hfn := pinv_isFunction f
  have hrng := pinv_isComplexValued hf.1 (XBOOLE_1.th1 (rng_subset_pf hf) hD)
  have hdom : RELAT_1.dom (pinv f) ⊆ C := fun c hc =>
    dom_subset_pf hf c ((XBOOLE_0.def5 _ _ _).mp (def2_dom f ▸ hc)).1
  exact ⟨hfn, fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    exact (ZFMISC_1.def2 C NUMBERS.COMPLEX _).mpr
      ⟨a, b, hdom a ((RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩),
       hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩), rfl⟩⟩

theorem pinv_isPartFunc_REAL {C D f : TarskiSet.{u}} (hD : D ⊆ NUMBERS.REAL)
    (hf : PARTFUN1.isPartFunc f C D) :
    PARTFUN1.isPartFunc (pinv f) C NUMBERS.REAL := by
  have hfn := pinv_isFunction f
  have hrng := pinv_isRealValued hf.1 (XBOOLE_1.th1 (rng_subset_pf hf) hD)
  have hdom : RELAT_1.dom (pinv f) ⊆ C := fun c hc =>
    dom_subset_pf hf c ((XBOOLE_0.def5 _ _ _).mp (def2_dom f ▸ hc)).1
  exact ⟨hfn, fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    exact (ZFMISC_1.def2 C NUMBERS.REAL _).mpr
      ⟨a, b, hdom a ((RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩),
       hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩), rfl⟩⟩

/-! ## Theorems 1–25: Zero preimages and basic algebraic laws -/

/-- `RFUNCT_1:1` (`Th1`) — `dom (g^) ⊆ dom g` and `dom g ∩ (dom g \ g"{0}) = dom g \ g"{0}`. -/
theorem th1 (g : TarskiSet.{u}) :
    RELAT_1.dom (pinv g) ⊆ RELAT_1.dom g ∧
    RELAT_1.dom g ∩ (RELAT_1.dom g \ RELAT_1.invimage g (TARSKI.singleton (∅ : TarskiSet.{u}))) =
      RELAT_1.dom g \ RELAT_1.invimage g (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  constructor
  · intro c hc; exact ((XBOOLE_0.def5 _ _ _).mp (def2_dom g ▸ hc)).1
  · exact eq_of_mem fun c => by
      rw [XBOOLE_0.def4, XBOOLE_0.def5]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- `RFUNCT_1:2` (`Th2`) — `dom (f1 (#) f2) \ (f1 (#) f2)"{0} = (dom f1 \ f1"{0}) ∩ (dom f2 \ f2"{0})`. -/
theorem th2 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    RELAT_1.dom (VALUED_1.fmul f1 f2) \ RELAT_1.invimage (VALUED_1.fmul f1 f2) (TARSKI.singleton (∅ : TarskiSet.{u})) =
      (RELAT_1.dom f1 \ RELAT_1.invimage f1 (TARSKI.singleton (∅ : TarskiSet.{u}))) ∩
      (RELAT_1.dom f2 \ RELAT_1.invimage f2 (TARSKI.singleton (∅ : TarskiSet.{u}))) := by
  refine eq_of_mem fun c => ?_
  rw [mem_dom_sdiff_zero (VALUED_1.fmul_isFunction f1 f2), XBOOLE_0.def4,
      mem_dom_sdiff_zero hf1, mem_dom_sdiff_zero hf2]
  constructor
  · rintro ⟨hd, hne⟩
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hd)
    rw [VALUED_1.def4_apply hd] at hne
    refine ⟨⟨h1, fun h0 => hne (by rw [h0]; exact zero_mul_c (complexValued_apply hf2 hc2 h2))⟩,
            ⟨h2, fun h0 => hne (by rw [h0]; exact mul_zero_c (complexValued_apply hf1 hc1 h1))⟩⟩
  · rintro ⟨⟨h1, hne1⟩, ⟨h2, hne2⟩⟩
    have hd : c ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) :=
      (VALUED_1.def4_dom f1 f2).symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩
    refine ⟨hd, fun h0 => ?_⟩
    rw [VALUED_1.def4_apply hd] at h0
    rcases XCMPLX_1.th6 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2) h0 with h | h
    · exact hne1 h
    · exact hne2 h

/-- `RFUNCT_1:3` (`Th3`) — `c ∈ dom (f^) → f.c ≠ 0`. -/
theorem th3 {f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : c ∈ RELAT_1.dom (pinv f)) :
    FUNCT_1.apply f c ≠ ∅ :=
  ((mem_dom_sdiff_zero hf).mp (def2_dom f ▸ hc)).2

/-- `RFUNCT_1:4` (`Th4`) — `(f^)"{0} = ∅`. -/
theorem th4 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
   RELAT_1.invimage (pinv f) (TARSKI.singleton (∅ : TarskiSet.{u})) = ∅ := by
  refine eq_of_mem fun c => ⟨fun hm => ?_, fun hm => ((XBOOLE_0.empty_iff _).mp hm).elim⟩
  have ⟨hd, h0⟩ := (mem_invimage_zero (pinv_isFunction f)).mp hm
  rw [def2_apply hd] at h0
  have ⟨hfd, hne⟩ := (mem_dom_sdiff_zero hf).mp (def2_dom f ▸ hd)
  exact (XCMPLX_0.inv_nonzero (complexValued_apply hf hc hfd) hne h0).elim

/-- `RFUNCT_1:5` (`Th5`) — `(abs f)"{0} = f"{0}` and `(-f)"{0} = f"{0}`. -/
theorem th5 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
   RELAT_1.invimage (VALUED_1.fabs f) (TARSKI.singleton (∅ : TarskiSet.{u})) =
      RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) ∧
   RELAT_1.invimage (VALUED_1.fneg f) (TARSKI.singleton (∅ : TarskiSet.{u})) =
      RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  constructor
  · refine eq_of_mem fun c => ?_
    rw [mem_invimage_zero (VALUED_1.fabs_isFunction f), mem_invimage_zero hf]
    constructor
    · rintro ⟨hd, h0⟩
      have hfd : c ∈ RELAT_1.dom f := VALUED_1.def11_dom f ▸ hd
      rw [VALUED_1.def11_apply hd] at h0
      exact ⟨hfd, COMPLEX1.th45 (complexValued_apply hf hc hfd) h0⟩
    · rintro ⟨hfd, h0⟩
      have hd : c ∈ RELAT_1.dom (VALUED_1.fabs f) := (VALUED_1.def11_dom f).symm ▸ hfd
      exact ⟨hd, by rw [VALUED_1.def11_apply hd, h0]; exact COMPLEX1.th44⟩
  · refine eq_of_mem fun c => ?_
    rw [mem_invimage_zero (VALUED_1.fneg_isFunction f), mem_invimage_zero hf]
    have hdom : RELAT_1.dom (VALUED_1.fneg f) = RELAT_1.dom f := VALUED_1.def5_dom _ f
    constructor
    · rintro ⟨hd, h0⟩
      have hfd : c ∈ RELAT_1.dom f := hdom ▸ hd
      rw [(VALUED_1.th8 hf hc).2 c] at h0
      have h1 := XCMPLX_0.neg_involutive (complexValued_apply hf hc hfd)
      rw [h0, neg_zero_c] at h1
      exact ⟨hfd, h1.symm⟩
    · rintro ⟨hfd, h0⟩
      have hd : c ∈ RELAT_1.dom (VALUED_1.fneg f) := hdom.symm ▸ hfd
      exact ⟨hd, by rw [(VALUED_1.th8 hf hc).2 c, h0]; exact neg_zero_c⟩

/-- `RFUNCT_1:6` (`Th6`) — `dom (f^^) = dom (f | dom (f^))`. -/
theorem th6 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    RELAT_1.dom (pinv (pinv f)) = RELAT_1.dom (RELAT_1.restrict f (RELAT_1.dom (pinv f))) := by
  rw [def2_dom (pinv f), th4 hf hc, RELAT_1.th61]
  refine eq_of_mem fun c => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def4]
  exact ⟨fun ⟨hd, _⟩ => ⟨(th1 f).1 c hd, hd⟩, fun ⟨_, hd⟩ => ⟨hd, (XBOOLE_0.empty_iff c).mp⟩⟩

/-- `RFUNCT_1:7` (`Th7`) — `r ≠ 0 → (r (#) f)"{0} = f"{0}`. -/
theorem th7 {f r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f)
    (hr : XCMPLX_0.isComplex r) (hr0 : r ≠ ∅) :
   RELAT_1.invimage (VALUED_1.smul r f) (TARSKI.singleton (∅ : TarskiSet.{u})) =
      RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  refine eq_of_mem fun c => ?_
  rw [mem_invimage_zero (VALUED_1.smul_isFunction r f), mem_invimage_zero hf]
  constructor
  · rintro ⟨hd, h0⟩
    have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom r f ▸ hd
    rw [VALUED_1.def5_apply hd] at h0
    exact ⟨hfd, (XCMPLX_1.th6 hr (complexValued_apply hf hc hfd) h0).resolve_left hr0⟩
  · rintro ⟨hfd, h0⟩
    have hd : c ∈ RELAT_1.dom (VALUED_1.smul r f) := (VALUED_1.def5_dom r f).symm ▸ hfd
    exact ⟨hd, by rw [VALUED_1.def5_apply hd, h0]; exact mul_zero_c hr⟩

/-- `RFUNCT_1:8` — `(f1 + f2) + f3 = f1 + (f2 + f3)`. -/
theorem th8 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fadd (VALUED_1.fadd f1 f2) f3 = VALUED_1.fadd f1 (VALUED_1.fadd f2 f3) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd (VALUED_1.fadd f1 f2) f3) =
      RELAT_1.dom (VALUED_1.fadd f1 (VALUED_1.fadd f2 f3)) := by
    rw [VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fadd f1 (VALUED_1.fadd f2 f3)) := hdom ▸ hc
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc)
  have ⟨h1, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc')
  have ⟨_, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ h12)
  rw [VALUED_1.def1_apply hc, VALUED_1.def1_apply h12, VALUED_1.def1_apply hc', VALUED_1.def1_apply h23]
  exact (XCMPLX_1.th1 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2) (complexValued_apply hf3 hc3 h3)).symm

/-- `RFUNCT_1:9` (`Th9`) — `(f1 (#) f2) (#) f3 = f1 (#) (f2 (#) f3)`. -/
theorem th9 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fmul (VALUED_1.fmul f1 f2) f3 = VALUED_1.fmul f1 (VALUED_1.fmul f2 f3) := by
  have hdom : RELAT_1.dom (VALUED_1.fmul (VALUED_1.fmul f1 f2) f3) =
      RELAT_1.dom (VALUED_1.fmul f1 (VALUED_1.fmul f2 f3)) := by
    rw [VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def4_dom]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fmul f1 (VALUED_1.fmul f2 f3)) := hdom ▸ hc
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
  have ⟨h1, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc')
  have ⟨_, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ h12)
  rw [VALUED_1.def4_apply hc, VALUED_1.def4_apply h12, VALUED_1.def4_apply hc', VALUED_1.def4_apply h23]
  exact (XCMPLX_1.th4 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2) (complexValued_apply hf3 hc3 h3)).symm

/-- `RFUNCT_1:10` (`Th10`) — `(f1 + f2) (#) f3 = f1 (#) f3 + f2 (#) f3`. -/
theorem th10 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fmul (VALUED_1.fadd f1 f2) f3 =
      VALUED_1.fadd (VALUED_1.fmul f1 f3) (VALUED_1.fmul f2 f3) := by
  have hdom : RELAT_1.dom (VALUED_1.fmul (VALUED_1.fadd f1 f2) f3) =
      RELAT_1.dom (VALUED_1.fadd (VALUED_1.fmul f1 f3) (VALUED_1.fmul f2 f3)) := by
    rw [VALUED_1.def4_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def4_dom, VALUED_1.def4_dom]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.fmul f1 f3) (VALUED_1.fmul f2 f3)) := hdom ▸ hc
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
  have ⟨h13, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc')
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ h12)
  rw [VALUED_1.def4_apply hc, VALUED_1.def1_apply h12, VALUED_1.def1_apply hc',
      VALUED_1.def4_apply h13, VALUED_1.def4_apply h23]
  have c1 := complexValued_apply hf1 hc1 h1
  have c2 := complexValued_apply hf2 hc2 h2
  have c3 := complexValued_apply hf3 hc3 h3
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex c1 c2) c3, XCMPLX_1.th8 c3 c1 c2,
      XCMPLX_0.mul_comm c3 c1, XCMPLX_0.mul_comm c3 c2]

/-- `RFUNCT_1:11` — `f3 (#) (f1 + f2) = f3 (#) f1 + f3 (#) f2`. -/
theorem th11 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fmul f3 (VALUED_1.fadd f1 f2) =
      VALUED_1.fadd (VALUED_1.fmul f3 f1) (VALUED_1.fmul f3 f2) := by
  have hcomm : ∀ a b, FUNCT_1.isFunction a → FUNCT_1.isFunction b →
      VALUED_0.isComplexValued a → VALUED_0.isComplexValued b →
      VALUED_1.fmul a b = VALUED_1.fmul b a := fun a b ha hb hca hcb => by
    have hd : RELAT_1.dom (VALUED_1.fmul a b) = RELAT_1.dom (VALUED_1.fmul b a) := by
      rw [VALUED_1.def4_dom, VALUED_1.def4_dom]; exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hd fun c hc => ?_
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
    rw [VALUED_1.def4_apply hc, VALUED_1.def4_apply (hd ▸ hc)]
    exact XCMPLX_0.mul_comm (complexValued_apply ha hca h1) (complexValued_apply hb hcb h2)
  rw [hcomm f3 (VALUED_1.fadd f1 f2) hf3 (VALUED_1.fadd_isFunction f1 f2) hc3 (VALUED_1.fadd_isComplexValued hf1 hc1 hf2 hc2),
      hcomm f3 f1 hf3 hf1 hc3 hc1, hcomm f3 f2 hf3 hf2 hc3 hc2]
  exact th10 hf1 hf2 hf3 hc1 hc2 hc3

/-- `RFUNCT_1:12` (`Th12`) — `r (#) (f1 (#) f2) = (r (#) f1) (#) f2`. -/
theorem th12 {f1 f2 r : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hr : XCMPLX_0.isComplex r) :
    VALUED_1.smul r (VALUED_1.fmul f1 f2) = VALUED_1.fmul (VALUED_1.smul r f1) f2 := by
  have hdom : RELAT_1.dom (VALUED_1.smul r (VALUED_1.fmul f1 f2)) =
      RELAT_1.dom (VALUED_1.fmul (VALUED_1.smul r f1) f2) := by
    rw [VALUED_1.def5_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def5_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fmul (VALUED_1.smul r f1) f2) := hdom ▸ hc
  have h12 : c ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) := VALUED_1.def5_dom _ _ ▸ hc
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ h12)
  have h1r : c ∈ RELAT_1.dom (VALUED_1.smul r f1) := (VALUED_1.def5_dom _ _).symm ▸ h1
  rw [VALUED_1.def5_apply hc, VALUED_1.def4_apply h12, VALUED_1.def4_apply hc', VALUED_1.def5_apply h1r]
  exact XCMPLX_1.th4 hr (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2)

/-- `RFUNCT_1:13` (`Th13`) — `r (#) (f1 (#) f2) = f1 (#) (r (#) f2)`. -/
theorem th13 {f1 f2 r : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hr : XCMPLX_0.isComplex r) :
    VALUED_1.smul r (VALUED_1.fmul f1 f2) = VALUED_1.fmul f1 (VALUED_1.smul r f2) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r (VALUED_1.fmul f1 f2)) =
      RELAT_1.dom (VALUED_1.fmul f1 (VALUED_1.smul r f2)) := by
    rw [VALUED_1.def5_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def5_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fmul f1 (VALUED_1.smul r f2)) := hdom ▸ hc
  have h12 : c ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) := VALUED_1.def5_dom _ _ ▸ hc
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ h12)
  have h2r : c ∈ RELAT_1.dom (VALUED_1.smul r f2) := (VALUED_1.def5_dom _ _).symm ▸ h2
  rw [VALUED_1.def5_apply hc, VALUED_1.def4_apply h12, VALUED_1.def4_apply hc', VALUED_1.def5_apply h2r]
  have c1 := complexValued_apply hf1 hc1 h1
  have c2 := complexValued_apply hf2 hc2 h2
  calc r *ᶜ (FUNCT_1.apply f1 c *ᶜ FUNCT_1.apply f2 c)
      = (r *ᶜ FUNCT_1.apply f1 c) *ᶜ FUNCT_1.apply f2 c := XCMPLX_1.th4 hr c1 c2
    _ = (FUNCT_1.apply f1 c *ᶜ r) *ᶜ FUNCT_1.apply f2 c := by rw [XCMPLX_0.mul_comm hr c1]
    _ = FUNCT_1.apply f1 c *ᶜ (r *ᶜ FUNCT_1.apply f2 c) := (XCMPLX_1.th4 c1 hr c2).symm

/-- `RFUNCT_1:14` (`Th14`) — `(f1 - f2) (#) f3 = f1 (#) f3 - f2 (#) f3`. -/
theorem th14 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fmul (VALUED_1.fsub f1 f2) f3 =
      VALUED_1.fsub (VALUED_1.fmul f1 f3) (VALUED_1.fmul f2 f3) := by
  have hdom : RELAT_1.dom (VALUED_1.fmul (VALUED_1.fsub f1 f2) f3) =
      RELAT_1.dom (VALUED_1.fsub (VALUED_1.fmul f1 f3) (VALUED_1.fmul f2 f3)) := by
    rw [VALUED_1.def4_dom, VALUED_1.th12, VALUED_1.th12, VALUED_1.def4_dom, VALUED_1.def4_dom]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fsub_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fsub (VALUED_1.fmul f1 f3) (VALUED_1.fmul f2 f3)) := hdom ▸ hc
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
  have ⟨h13, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ hc')
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ h12)
  rw [VALUED_1.def4_apply hc, VALUED_1.th13 hf2 hc2 h12,
      VALUED_1.th13 (VALUED_1.fmul_isFunction f2 f3) (VALUED_1.fmul_isComplexValued hf2 hc2 hf3 hc3) hc',
      VALUED_1.def4_apply h13, VALUED_1.def4_apply h23]
  have c1 := complexValued_apply hf1 hc1 h1
  have c2 := complexValued_apply hf2 hc2 h2
  have c3 := complexValued_apply hf3 hc3 h3
  rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex c1 c2) c3, XCMPLX_1.th40 c3 c1 c2,
      XCMPLX_0.mul_comm c3 c1, XCMPLX_0.mul_comm c3 c2]

/-- `RFUNCT_1:15` — `f3 (#) f1 - f3 (#) f2 = f3 (#) (f1 - f2)`. -/
theorem th15 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fsub (VALUED_1.fmul f3 f1) (VALUED_1.fmul f3 f2) =
      VALUED_1.fmul f3 (VALUED_1.fsub f1 f2) := by
  have hcomm : ∀ a b, FUNCT_1.isFunction a → FUNCT_1.isFunction b →
      VALUED_0.isComplexValued a → VALUED_0.isComplexValued b →
      VALUED_1.fmul a b = VALUED_1.fmul b a := fun a b ha hb hca hcb => by
    have hd : RELAT_1.dom (VALUED_1.fmul a b) = RELAT_1.dom (VALUED_1.fmul b a) := by
      rw [VALUED_1.def4_dom, VALUED_1.def4_dom]; exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hd fun c hc => ?_
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
    rw [VALUED_1.def4_apply hc, VALUED_1.def4_apply (hd ▸ hc)]
    exact XCMPLX_0.mul_comm (complexValued_apply ha hca h1) (complexValued_apply hb hcb h2)
  rw [hcomm f3 f1 hf3 hf1 hc3 hc1, hcomm f3 f2 hf3 hf2 hc3 hc2,
      hcomm f3 (VALUED_1.fsub f1 f2) hf3 (VALUED_1.fsub_isFunction f1 f2) hc3 (VALUED_1.fadd_isComplexValued hf1 hc1 (VALUED_1.fneg_isFunction f2) (VALUED_1.fneg_isComplexValued hf2 hc2))]
  exact (th14 hf1 hf2 hf3 hc1 hc2 hc3).symm

/-- `RFUNCT_1:16` — `r (#) (f1 + f2) = r (#) f1 + r (#) f2`. -/
theorem th16 {f1 f2 r : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hr : XCMPLX_0.isComplex r) :
    VALUED_1.smul r (VALUED_1.fadd f1 f2) =
      VALUED_1.fadd (VALUED_1.smul r f1) (VALUED_1.smul r f2) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r (VALUED_1.fadd f1 f2)) =
      RELAT_1.dom (VALUED_1.fadd (VALUED_1.smul r f1) (VALUED_1.smul r f2)) := by
    rw [VALUED_1.def5_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def5_dom, VALUED_1.def5_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.smul r f1) (VALUED_1.smul r f2)) := hdom ▸ hc
  have h12 : c ∈ RELAT_1.dom (VALUED_1.fadd f1 f2) := VALUED_1.def5_dom _ _ ▸ hc
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ h12)
  rw [VALUED_1.def5_apply hc, VALUED_1.def1_apply h12, VALUED_1.def1_apply hc',
      VALUED_1.def5_apply ((VALUED_1.def5_dom _ _).symm ▸ h1),
      VALUED_1.def5_apply ((VALUED_1.def5_dom _ _).symm ▸ h2)]
  exact XCMPLX_1.th8 hr (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2)

/-- `RFUNCT_1:17` — `(r * p) (#) f = r (#) (p (#) f)`. -/
theorem th17 {f r p : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f)
    (hr : XCMPLX_0.isComplex r) (hp : XCMPLX_0.isComplex p) :
    VALUED_1.smul (r *ᶜ p) f = VALUED_1.smul r (VALUED_1.smul p f) := by
  have hdom : RELAT_1.dom (VALUED_1.smul (r *ᶜ p) f) = RELAT_1.dom (VALUED_1.smul r (VALUED_1.smul p f)) := by
    rw [VALUED_1.def5_dom, VALUED_1.def5_dom, VALUED_1.def5_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.smul_isFunction _ _) hdom fun c hcd => ?_
  have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hcd
  rw [VALUED_1.def5_apply hcd, VALUED_1.def5_apply (hdom ▸ hcd),
      VALUED_1.def5_apply ((VALUED_1.def5_dom p f).symm ▸ hfd)]
  exact (XCMPLX_1.th4 hr hp (complexValued_apply hf hc hfd)).symm

/-- `RFUNCT_1:18` — `r (#) (f1 - f2) = r (#) f1 - r (#) f2`. -/
theorem th18 {f1 f2 r : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hr : XCMPLX_0.isComplex r) :
    VALUED_1.smul r (VALUED_1.fsub f1 f2) =
      VALUED_1.fsub (VALUED_1.smul r f1) (VALUED_1.smul r f2) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r (VALUED_1.fsub f1 f2)) =
      RELAT_1.dom (VALUED_1.fsub (VALUED_1.smul r f1) (VALUED_1.smul r f2)) := by
    rw [VALUED_1.def5_dom, VALUED_1.th12, VALUED_1.th12, VALUED_1.def5_dom, VALUED_1.def5_dom]
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fsub_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fsub (VALUED_1.smul r f1) (VALUED_1.smul r f2)) := hdom ▸ hc
  have h12 : c ∈ RELAT_1.dom (VALUED_1.fsub f1 f2) := VALUED_1.def5_dom _ _ ▸ hc
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ h12)
  rw [VALUED_1.def5_apply hc, VALUED_1.th13 hf2 hc2 h12,
      VALUED_1.th13 (VALUED_1.smul_isFunction r f2) (VALUED_1.smul_isComplexValued hr hf2 hc2) hc',
      VALUED_1.def5_apply ((VALUED_1.def5_dom _ _).symm ▸ h1),
      VALUED_1.def5_apply ((VALUED_1.def5_dom _ _).symm ▸ h2)]
  exact XCMPLX_1.th40 hr (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2)

/-- `RFUNCT_1:19` — `f1 - f2 = (-1) (#) (f2 - f1)`. -/
theorem th19 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fsub f1 f2 = VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.fsub f2 f1) := by
  have hdom : RELAT_1.dom (VALUED_1.fsub f1 f2) =
      RELAT_1.dom (VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.fsub f2 f1)) := by
    rw [VALUED_1.def5_dom, VALUED_1.th12, VALUED_1.th12]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fsub_isFunction _ _) (VALUED_1.smul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.fsub f2 f1)) := hdom ▸ hc
  have h21 : c ∈ RELAT_1.dom (VALUED_1.fsub f2 f1) := VALUED_1.def5_dom _ _ ▸ hc'
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ hc)
  rw [VALUED_1.th13 hf2 hc2 hc, VALUED_1.def5_apply hc', VALUED_1.th13 hf1 hc1 h21,
      neg_one_mul_c (XCMPLX_0.sub_isComplex (complexValued_apply hf2 hc2 h2) (complexValued_apply hf1 hc1 h1)),
      XCMPLX_1.th142 (complexValued_apply hf2 hc2 h2) (complexValued_apply hf1 hc1 h1)]

/-- `RFUNCT_1:20` — `f1 - (f2 + f3) = f1 - f2 - f3`. -/
theorem th20 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fsub f1 (VALUED_1.fadd f2 f3) = VALUED_1.fsub (VALUED_1.fsub f1 f2) f3 := by
  have hdom : RELAT_1.dom (VALUED_1.fsub f1 (VALUED_1.fadd f2 f3)) =
      RELAT_1.dom (VALUED_1.fsub (VALUED_1.fsub f1 f2) f3) := by
    rw [VALUED_1.th12, VALUED_1.def1_dom, VALUED_1.th12, VALUED_1.th12]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fsub_isFunction _ _) (VALUED_1.fsub_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fsub (VALUED_1.fsub f1 f2) f3) := hdom ▸ hc
  have ⟨h1, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ hc)
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ hc')
  have ⟨h2, _⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ h23)
  rw [VALUED_1.th13 (VALUED_1.fadd_isFunction f2 f3) (VALUED_1.fadd_isComplexValued hf2 hc2 hf3 hc3) hc,
      VALUED_1.def1_apply h23,
      VALUED_1.th13 hf3 hc3 hc',
      VALUED_1.th13 hf2 hc2 h12]
  exact XCMPLX_1.th36 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2) (complexValued_apply hf3 hc3 h3)

/-- `RFUNCT_1:21` — `1 (#) f = f`. -/
theorem th21 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    VALUED_1.smul FUNCT_3.one f = f := by
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) hf (VALUED_1.def5_dom _ _) fun c hcd => ?_
  rw [VALUED_1.def5_apply hcd]
  exact one_mul_c (complexValued_apply hf hc (VALUED_1.def5_dom _ _ ▸ hcd))

/-- `RFUNCT_1:22` — `f1 - (f2 - f3) = f1 - f2 + f3`. -/
theorem th22 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fsub f1 (VALUED_1.fsub f2 f3) = VALUED_1.fadd (VALUED_1.fsub f1 f2) f3 := by
  have hdom : RELAT_1.dom (VALUED_1.fsub f1 (VALUED_1.fsub f2 f3)) =
      RELAT_1.dom (VALUED_1.fadd (VALUED_1.fsub f1 f2) f3) := by
    rw [VALUED_1.th12, VALUED_1.th12, VALUED_1.def1_dom, VALUED_1.th12]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fsub_isFunction _ _) (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.fsub f1 f2) f3) := hdom ▸ hc
  have ⟨h1, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ hc)
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc')
  have ⟨h2, _⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ h23)
  rw [VALUED_1.th13 (VALUED_1.fsub_isFunction f2 f3) (VALUED_1.fadd_isComplexValued hf2 hc2 (VALUED_1.fneg_isFunction f3) (VALUED_1.fneg_isComplexValued hf3 hc3)) hc,
      VALUED_1.th13 hf3 hc3 h23, VALUED_1.def1_apply hc', VALUED_1.th13 hf2 hc2 h12]
  exact XCMPLX_1.th37 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2) (complexValued_apply hf3 hc3 h3)

/-- `RFUNCT_1:23` — `f1 + (f2 - f3) = f1 + f2 - f3`. -/
theorem th23 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hf3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fadd f1 (VALUED_1.fsub f2 f3) = VALUED_1.fsub (VALUED_1.fadd f1 f2) f3 := by
  have hdom : RELAT_1.dom (VALUED_1.fadd f1 (VALUED_1.fsub f2 f3)) =
      RELAT_1.dom (VALUED_1.fsub (VALUED_1.fadd f1 f2) f3) := by
    rw [VALUED_1.def1_dom, VALUED_1.th12, VALUED_1.th12, VALUED_1.def1_dom]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fsub_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fsub (VALUED_1.fadd f1 f2) f3) := hdom ▸ hc
  have ⟨h1, h23⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc)
  have ⟨h12, h3⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ hc')
  have ⟨h2, _⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 _ _ ▸ h23)
  rw [VALUED_1.def1_apply hc, VALUED_1.th13 hf3 hc3 h23,
      VALUED_1.th13 hf3 hc3 hc',
      VALUED_1.def1_apply h12]
  exact XCMPLX_1.th1 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2) (XCMPLX_0.neg_isComplex (complexValued_apply hf3 hc3 h3))

/-- `RFUNCT_1:24` (`Th24`) — `abs (f1 (#) f2) = abs f1 (#) abs f2`. -/
theorem th24 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fabs (VALUED_1.fmul f1 f2) = VALUED_1.fmul (VALUED_1.fabs f1) (VALUED_1.fabs f2) := by
  have hdom : RELAT_1.dom (VALUED_1.fabs (VALUED_1.fmul f1 f2)) =
      RELAT_1.dom (VALUED_1.fmul (VALUED_1.fabs f1) (VALUED_1.fabs f2)) := by
    rw [VALUED_1.def11_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def11_dom, VALUED_1.def11_dom]
  refine FUNCT_1.th2 (VALUED_1.fabs_isFunction _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  have h12 : c ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) := VALUED_1.def11_dom _ ▸ hc
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ h12)
  rw [VALUED_1.def11_apply hc, VALUED_1.def4_apply h12, VALUED_1.def4_apply (hdom ▸ hc),
      VALUED_1.def11_apply ((VALUED_1.def11_dom f1).symm ▸ h1),
      VALUED_1.def11_apply ((VALUED_1.def11_dom f2).symm ▸ h2)]
  exact COMPLEX1.th65 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2)

/-- `RFUNCT_1:25` — `abs (r (#) f) = abs r (#) abs f`. -/
theorem th25 {f r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f)
    (hr : XCMPLX_0.isComplex r) :
    VALUED_1.fabs (VALUED_1.smul r f) = VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs f) := by
  have hdom : RELAT_1.dom (VALUED_1.fabs (VALUED_1.smul r f)) =
      RELAT_1.dom (VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs f)) := by
    rw [VALUED_1.def11_dom, VALUED_1.def5_dom, VALUED_1.def5_dom, VALUED_1.def11_dom]
  refine FUNCT_1.th2 (VALUED_1.fabs_isFunction _) (VALUED_1.smul_isFunction _ _) hdom fun c hcd => ?_
  have hrf : c ∈ RELAT_1.dom (VALUED_1.smul r f) := VALUED_1.def11_dom _ ▸ hcd
  have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hrf
  rw [VALUED_1.def11_apply hcd, VALUED_1.def5_apply hrf, VALUED_1.def5_apply (hdom ▸ hcd),
      VALUED_1.def11_apply ((VALUED_1.def11_dom f).symm ▸ hfd)]
  exact COMPLEX1.th65 hr (complexValued_apply hf hc hfd)

/-! ## Theorems 26–43: Reciprocal and Division Laws -/

/-- `RFUNCT_1:26` (`Th26`) — `f^^ = f | dom (f^)`. -/
theorem th26 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    pinv (pinv f) = RELAT_1.restrict f (RELAT_1.dom (pinv f)) := by
  have hdom := th6 hf hc
  have hres : FUNCT_1.isFunction (RELAT_1.restrict f (RELAT_1.dom (pinv f))) := FUNCT_1.restrict_isFunction hf
  refine FUNCT_1.th2 (pinv_isFunction _) hres hdom fun c hcd => ?_
  have hp : c ∈ RELAT_1.dom (pinv f) := ((XBOOLE_0.def5 _ _ _).mp (def2_dom (pinv f) ▸ hcd)).1
  have hfd : c ∈ RELAT_1.dom f := (th1 f).1 c hp
  rw [def2_apply hcd, def2_apply hp, FUNCT_1.th49 hf.2 hp]
  exact XCMPLX_0.inv_involutive (complexValued_apply hf hc hfd)

/-- `RFUNCT_1:27` (`Th27`) — `(f1 (#) f2)^ = (f1^) (#) (f2^)`. -/
theorem th27 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    pinv (VALUED_1.fmul f1 f2) = VALUED_1.fmul (pinv f1) (pinv f2) := by
  have hdom : RELAT_1.dom (pinv (VALUED_1.fmul f1 f2)) =
      RELAT_1.dom (VALUED_1.fmul (pinv f1) (pinv f2)) := by
    rw [def2_dom, th2 hf1 hf2 hc1 hc2, VALUED_1.def4_dom, def2_dom, def2_dom]
  refine FUNCT_1.th2 (pinv_isFunction _) (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fmul (pinv f1) (pinv f2)) := hdom ▸ hc
  have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc')
  have h1 := (th1 f1).1 c hp1
  have h2 := (th1 f2).1 c hp2
  have h12 : c ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) := (th1 _).1 c hc
  rw [def2_apply hc, VALUED_1.def4_apply h12, VALUED_1.def4_apply hc', def2_apply hp1, def2_apply hp2]
  exact (XCMPLX_1.th204 (complexValued_apply hf1 hc1 h1) (complexValued_apply hf2 hc2 h2)).symm

/-- `RFUNCT_1:28` (`Th28`) — `r ≠ 0 → (r (#) f)^ = r" (#) (f^)`. -/
theorem th28 {f r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f)
    (hr : XCMPLX_0.isComplex r) (hr0 : r ≠ ∅) :
    pinv (VALUED_1.smul r f) = VALUED_1.smul (invᶜ r) (pinv f) := by
  have hdom : RELAT_1.dom (pinv (VALUED_1.smul r f)) =
      RELAT_1.dom (VALUED_1.smul (invᶜ r) (pinv f)) := by
    rw [def2_dom, VALUED_1.def5_dom, th7 hf hc hr hr0, VALUED_1.def5_dom, def2_dom]
  refine FUNCT_1.th2 (pinv_isFunction _) (VALUED_1.smul_isFunction _ _) hdom fun c hcd => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.smul (invᶜ r) (pinv f)) := hdom ▸ hcd
  have hp : c ∈ RELAT_1.dom (pinv f) := VALUED_1.def5_dom _ _ ▸ hc'
  have hfd : c ∈ RELAT_1.dom f := (th1 f).1 c hp
  rw [def2_apply hcd, VALUED_1.def5_apply ((th1 _).1 c hcd), VALUED_1.def5_apply hc', def2_apply hp]
  exact (XCMPLX_1.th204 hr (complexValued_apply hf hc hfd)).symm

/-- `RFUNCT_1:29` — `(-f)^ = (-1) (#) (f^)`. -/
theorem th29 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    pinv (VALUED_1.fneg f) = VALUED_1.smul (-ᶜ FUNCT_3.one) (pinv f) := by
  have h1 : invᶜ (-ᶜ (FUNCT_3.one : TarskiSet.{u})) = -ᶜ FUNCT_3.one := by
    refine (XCMPLX_0.inv_uniq neg_one_isComplex neg_one_isComplex ?_ (fun h => (neg_one_ne_zero h).elim)).symm
    intro _; rw [neg_one_mul_c neg_one_isComplex, XCMPLX_0.neg_involutive one_isComplex]
  rw [← h1]
  exact th28 hf hc neg_one_isComplex neg_one_ne_zero

/-- `RFUNCT_1:30` (`Th30`) — `(abs f)^ = abs (f^)`. -/
theorem th30 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    pinv (VALUED_1.fabs f) = VALUED_1.fabs (pinv f) := by
  have hdom : RELAT_1.dom (pinv (VALUED_1.fabs f)) = RELAT_1.dom (VALUED_1.fabs (pinv f)) := by
    rw [def2_dom, VALUED_1.def11_dom, (th5 hf hc).1, VALUED_1.def11_dom, def2_dom]
  refine FUNCT_1.th2 (pinv_isFunction _) (VALUED_1.fabs_isFunction _) hdom fun c hcd => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fabs (pinv f)) := hdom ▸ hcd
  have hp : c ∈ RELAT_1.dom (pinv f) := VALUED_1.def11_dom _ ▸ hc'
  have hfd : c ∈ RELAT_1.dom f := (th1 f).1 c hp
  rw [def2_apply hcd, VALUED_1.def11_apply ((th1 _).1 c hcd), VALUED_1.def11_apply hc', def2_apply hp]
  exact (COMPLEX1.th66 (complexValued_apply hf hc hfd)).symm

/-- `RFUNCT_1:31` (`Th31`) — `f / g = f (#) (g^)`. -/
theorem th31 (f g : TarskiSet.{u}) :
    pdiv f g = VALUED_1.fmul f (pinv g) := by
  have hdom : RELAT_1.dom (pdiv f g) = RELAT_1.dom (VALUED_1.fmul f (pinv g)) := by
    rw [def1_dom, VALUED_1.def4_dom, def2_dom]
  refine FUNCT_1.th2 (pdiv_isFunction f g) (VALUED_1.fmul_isFunction f (pinv g)) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (VALUED_1.fmul f (pinv g)) := hdom ▸ hc
  have ⟨_, hpg⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc')
  rw [def1_apply hc, VALUED_1.def4_apply hc', def2_apply hpg]

/-- `RFUNCT_1:32` (`Th32`) — `r (#) (g / f) = (r (#) g) / f`. -/
theorem th32 {f g r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hcf : VALUED_0.isComplexValued f) (hcg : VALUED_0.isComplexValued g) (hr : XCMPLX_0.isComplex r) :
    VALUED_1.smul r (pdiv g f) = pdiv (VALUED_1.smul r g) f := by
  rw [th31, th31]
  exact th12 hg (pinv_isFunction f) hcg (pinv_isComplexValued hf hcf) hr

/-- `RFUNCT_1:33` — `(f / g) (#) g = f | dom (g^)`. -/
theorem th33 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hcf : VALUED_0.isComplexValued f) (hcg : VALUED_0.isComplexValued g) :
    VALUED_1.fmul (pdiv f g) g = RELAT_1.restrict f (RELAT_1.dom (pinv g)) := by
  have hres : FUNCT_1.isFunction (RELAT_1.restrict f (RELAT_1.dom (pinv g))) := FUNCT_1.restrict_isFunction hf
  have hdom : RELAT_1.dom (VALUED_1.fmul (pdiv f g) g) =
      RELAT_1.dom (RELAT_1.restrict f (RELAT_1.dom (pinv g))) := by
    rw [VALUED_1.def4_dom, def1_dom, RELAT_1.th61, def2_dom]
    exact eq_of_mem fun c => by
      simp only [XBOOLE_0.def4, XBOOLE_0.def5]; grind
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) hres hdom fun c hc => ?_
  have ⟨hdv, hgd⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
  have ⟨hfd, hpg⟩ := (XBOOLE_0.def4 _ _ _).mp (def1_dom f g ▸ hdv)
  have hpg' : c ∈ RELAT_1.dom (pinv g) := (def2_dom g).symm ▸ hpg
  rw [VALUED_1.def4_apply hc, def1_apply hdv, FUNCT_1.th49 hf.2 hpg']
  have cf := complexValued_apply hf hcf hfd
  have cg := complexValued_apply hg hcg hgd
  rw [← XCMPLX_1.th4 cf (XCMPLX_0.inv_isComplex cg) cg, XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex cg) cg,
      (XCMPLX_0.def7 cg).1 (th3 hg hpg'), mul_one_c cf]

/-- `RFUNCT_1:34` (`Th34`) — `(f / g) (#) (f1 / g1) = (f (#) f1) / (g (#) g1)`. -/
theorem th34 {f g f1 g1 : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf1 : FUNCT_1.isFunction f1) (hg1 : FUNCT_1.isFunction g1)
    (hcf : VALUED_0.isComplexValued f) (hcg : VALUED_0.isComplexValued g)
    (hcf1 : VALUED_0.isComplexValued f1) (hcg1 : VALUED_0.isComplexValued g1) :
    VALUED_1.fmul (pdiv f g) (pdiv f1 g1) = pdiv (VALUED_1.fmul f f1) (VALUED_1.fmul g g1) := by
  have hcomm : ∀ a b, FUNCT_1.isFunction a → FUNCT_1.isFunction b →
      VALUED_0.isComplexValued a → VALUED_0.isComplexValued b →
      VALUED_1.fmul a b = VALUED_1.fmul b a := fun a b ha hb hca hcb => by
    have hd : RELAT_1.dom (VALUED_1.fmul a b) = RELAT_1.dom (VALUED_1.fmul b a) := by
      rw [VALUED_1.def4_dom, VALUED_1.def4_dom]; exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hd fun c hc => ?_
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
    rw [VALUED_1.def4_apply hc, VALUED_1.def4_apply (hd ▸ hc)]
    exact XCMPLX_0.mul_comm (complexValued_apply ha hca h1) (complexValued_apply hb hcb h2)
  have hpg := pinv_isFunction g; have hpgc := pinv_isComplexValued hg hcg
  have hpg1 := pinv_isFunction g1; have hpg1c := pinv_isComplexValued hg1 hcg1
  rw [th31, th31, th31, th27 hg hg1 hcg hcg1,
      ← th9 (VALUED_1.fmul_isFunction f (pinv g)) hf1 hpg1 (VALUED_1.fmul_isComplexValued hf hcf hpg hpgc) hcf1 hpg1c,
      th9 hf hpg hf1 hcf hpgc hcf1,
      hcomm (pinv g) f1 hpg hf1 hpgc hcf1,
      ← th9 hf hf1 hpg hcf hcf1 hpgc,
      th9 (VALUED_1.fmul_isFunction f f1) hpg hpg1 (VALUED_1.fmul_isComplexValued hf hcf hf1 hcf1) hpgc hpg1c]

/-- `RFUNCT_1:35` (`Th35`) — `(f1 / f2)^ = (f2 | dom (f2^)) / f1`. -/
theorem th35 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    pinv (pdiv f1 f2) = pdiv (RELAT_1.restrict f2 (RELAT_1.dom (pinv f2))) f1 := by
  have hcomm : ∀ a b, FUNCT_1.isFunction a → FUNCT_1.isFunction b →
      VALUED_0.isComplexValued a → VALUED_0.isComplexValued b →
      VALUED_1.fmul a b = VALUED_1.fmul b a := fun a b ha hb hca hcb => by
    have hd : RELAT_1.dom (VALUED_1.fmul a b) = RELAT_1.dom (VALUED_1.fmul b a) := by
      rw [VALUED_1.def4_dom, VALUED_1.def4_dom]; exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _) hd fun c hc => ?_
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom _ _ ▸ hc)
    rw [VALUED_1.def4_apply hc, VALUED_1.def4_apply (hd ▸ hc)]
    exact XCMPLX_0.mul_comm (complexValued_apply ha hca h1) (complexValued_apply hb hcb h2)
  rw [th31, th27 hf1 (pinv_isFunction f2) hc1 (pinv_isComplexValued hf2 hc2),
      th26 hf2 hc2, th31]
  exact hcomm (pinv f1) (RELAT_1.restrict f2 (RELAT_1.dom (pinv f2)))
    (pinv_isFunction f1) (FUNCT_1.restrict_isFunction hf2)
    (pinv_isComplexValued hf1 hc1) (XBOOLE_1.th1 RELAT_1.th70 hc2)

/-- `RFUNCT_1:36` (`Th36`) — `g (#) (f1 / f2) = (g (#) f1) / f2`. -/
theorem th36 {f1 f2 g : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hg : FUNCT_1.isFunction g)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hcg : VALUED_0.isComplexValued g) :
    VALUED_1.fmul g (pdiv f1 f2) = pdiv (VALUED_1.fmul g f1) f2 := by
  rw [th31, th31]
  exact (th9 hg hf1 (pinv_isFunction f2) hcg hc1 (pinv_isComplexValued hf2 hc2)).symm

/-- `RFUNCT_1:37` — `g / (f1 / f2) = (g (#) (f2 | dom (f2^))) / f1`. -/
theorem th37 {f1 f2 g : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) (hg : FUNCT_1.isFunction g)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hcg : VALUED_0.isComplexValued g) :
    pdiv g (pdiv f1 f2) = pdiv (VALUED_1.fmul g (RELAT_1.restrict f2 (RELAT_1.dom (pinv f2)))) f1 := by
  rw [th31 g (pdiv f1 f2), th35 hf1 hf2 hc1 hc2]
  exact th36 (FUNCT_1.restrict_isFunction hf2) hf1 hg (XBOOLE_1.th1 RELAT_1.th70 hc2) hc1 hcg

/-- `RFUNCT_1:38` — `-(f / g) = (-f) / g` and `f / (-g) = -(f / g)`. -/
theorem th38 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hcf : VALUED_0.isComplexValued f) (hcg : VALUED_0.isComplexValued g) :
    VALUED_1.fneg (pdiv f g) = pdiv (VALUED_1.fneg f) g ∧
    pdiv f (VALUED_1.fneg g) = VALUED_1.fneg (pdiv f g) := by
  constructor
  · exact th32 hg hf hcg hcf neg_one_isComplex
  · rw [th31, th29 hg hcg, ← th13 hf (pinv_isFunction g) hcf (pinv_isComplexValued hg hcg) neg_one_isComplex, ← th31]
    rfl

/-- `RFUNCT_1:39` — `f1 / f + f2 / f = (f1 + f2) / f` and `f1 / f - f2 / f = (f1 - f2) / f`. -/
theorem th39 {f f1 f2 : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hcf : VALUED_0.isComplexValued f) (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fadd (pdiv f1 f) (pdiv f2 f) = pdiv (VALUED_1.fadd f1 f2) f ∧
    VALUED_1.fsub (pdiv f1 f) (pdiv f2 f) = pdiv (VALUED_1.fsub f1 f2) f := by
  constructor
  · rw [th31, th31, th31]
    exact (th10 hf1 hf2 (pinv_isFunction f) hc1 hc2 (pinv_isComplexValued hf hcf)).symm
  · rw [th31, th31, th31]
    exact (th14 hf1 hf2 (pinv_isFunction f) hc1 hc2 (pinv_isComplexValued hf hcf)).symm

/-- `RFUNCT_1:40` (`Th40`) — `f1 / f + g1 / g = (f1 (#) g + g1 (#) f) / (f (#) g)`. -/
theorem th40 {f f1 g g1 : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isFunction f1)
    (hg : FUNCT_1.isFunction g) (hg1 : FUNCT_1.isFunction g1)
    (hcf : VALUED_0.isComplexValued f) (hc1 : VALUED_0.isComplexValued f1)
    (hcg : VALUED_0.isComplexValued g) (hcg1 : VALUED_0.isComplexValued g1) :
    VALUED_1.fadd (pdiv f1 f) (pdiv g1 g) =
      pdiv (VALUED_1.fadd (VALUED_1.fmul f1 g) (VALUED_1.fmul g1 f)) (VALUED_1.fmul f g) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd (pdiv f1 f) (pdiv g1 g)) =
      RELAT_1.dom (pdiv (VALUED_1.fadd (VALUED_1.fmul f1 g) (VALUED_1.fmul g1 f)) (VALUED_1.fmul f g)) := by
    rw [VALUED_1.def1_dom, def1_dom, def1_dom, def1_dom, VALUED_1.def1_dom,
        VALUED_1.def4_dom, VALUED_1.def4_dom, th2 hf hg hcf hcg]
    exact eq_of_mem fun c => by simp only [XBOOLE_0.def4, XBOOLE_0.def5]; grind
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (pdiv_isFunction _ _) hdom fun c hc => ?_
  have hc' : c ∈ RELAT_1.dom (pdiv (VALUED_1.fadd (VALUED_1.fmul f1 g) (VALUED_1.fmul g1 f)) (VALUED_1.fmul f g)) := hdom ▸ hc
  have ⟨hd1, hd2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hc)
  have ⟨hf1d, hfp⟩ := (XBOOLE_0.def4 _ _ _).mp (def1_dom _ _ ▸ hd1)
  have ⟨hg1d, hgp⟩ := (XBOOLE_0.def4 _ _ _).mp (def1_dom _ _ ▸ hd2)
  have ⟨hfd, hfne⟩ := (mem_dom_sdiff_zero hf).mp hfp
  have ⟨hgd, hgne⟩ := (mem_dom_sdiff_zero hg).mp hgp
  have hadd : c ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.fmul f1 g) (VALUED_1.fmul g1 f)) :=
    ((XBOOLE_0.def4 _ _ _).mp (def1_dom _ _ ▸ hc')).1
  have ⟨hm1, hm2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom _ _ ▸ hadd)
  have hfg : c ∈ RELAT_1.dom (VALUED_1.fmul f g) := (VALUED_1.def4_dom f g).symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hfd, hgd⟩
  rw [VALUED_1.def1_apply hc, def1_apply hd1, def1_apply hd2, def1_apply hc',
      VALUED_1.def1_apply hadd, VALUED_1.def4_apply hm1, VALUED_1.def4_apply hm2, VALUED_1.def4_apply hfg]
  have cf := complexValued_apply hf hcf hfd
  have cf1 := complexValued_apply hf1 hc1 hf1d
  have cg := complexValued_apply hg hcg hgd
  have cg1 := complexValued_apply hg1 hcg1 hg1d
  have h1 := XCMPLX_1.th116 cf1 cf cg1 cg hfne hgne
  simpa only [XCMPLX_0.def9] using h1

/-- `RFUNCT_1:41` — `(f / g) / (f1 / g1) = (f (#) (g1 | dom (g1^))) / (g (#) f1)`. -/
theorem th41 {f g f1 g1 : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf1 : FUNCT_1.isFunction f1) (hg1 : FUNCT_1.isFunction g1)
    (hcf : VALUED_0.isComplexValued f) (hcg : VALUED_0.isComplexValued g)
    (hcf1 : VALUED_0.isComplexValued f1) (hcg1 : VALUED_0.isComplexValued g1) :
    pdiv (pdiv f g) (pdiv f1 g1) =
      pdiv (VALUED_1.fmul f (RELAT_1.restrict g1 (RELAT_1.dom (pinv g1)))) (VALUED_1.fmul g f1) := by
  rw [th31 (pdiv f g) (pdiv f1 g1), th35 hf1 hg1 hcf1 hcg1]
  exact th34 hf hg (FUNCT_1.restrict_isFunction hg1) hf1 hcf hcg (XBOOLE_1.th1 RELAT_1.th70 hcg1) hcf1

/-- `RFUNCT_1:42` — `f1 / f - g1 / g = (f1 (#) g - g1 (#) f) / (f (#) g)`. -/
theorem th42 {f f1 g g1 : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isFunction f1)
    (hg : FUNCT_1.isFunction g) (hg1 : FUNCT_1.isFunction g1)
    (hcf : VALUED_0.isComplexValued f) (hc1 : VALUED_0.isComplexValued f1)
    (hcg : VALUED_0.isComplexValued g) (hcg1 : VALUED_0.isComplexValued g1) :
    VALUED_1.fsub (pdiv f1 f) (pdiv g1 g) =
      pdiv (VALUED_1.fsub (VALUED_1.fmul f1 g) (VALUED_1.fmul g1 f)) (VALUED_1.fmul f g) := by
  have hsub : VALUED_1.fsub (pdiv f1 f) (pdiv g1 g) = VALUED_1.fadd (pdiv f1 f) (VALUED_1.fneg (pdiv g1 g)) := rfl
  have hsub2 : VALUED_1.fsub (VALUED_1.fmul f1 g) (VALUED_1.fmul g1 f) =
      VALUED_1.fadd (VALUED_1.fmul f1 g) (VALUED_1.fneg (VALUED_1.fmul g1 f)) := rfl
  rw [hsub, (th38 hg1 hg hcg1 hcg).1,
      th40 hf hf1 hg (VALUED_1.fneg_isFunction g1) hcf hc1 hcg (VALUED_1.fneg_isComplexValued hg1 hcg1),
      hsub2]
  have hneg : VALUED_1.fmul (VALUED_1.fneg g1) f = VALUED_1.fneg (VALUED_1.fmul g1 f) :=
    (th12 hg1 hf hcg1 hcf neg_one_isComplex).symm
  rw [hneg]

/-- `RFUNCT_1:43` — `abs (f1 / f2) = abs f1 / abs f2`. -/
theorem th43 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fabs (pdiv f1 f2) = pdiv (VALUED_1.fabs f1) (VALUED_1.fabs f2) := by
  rw [th31, th24 hf1 (pinv_isFunction f2) hc1 (pinv_isComplexValued hf2 hc2), ← th30 hf2 hc2, ← th31]

/-! ## Theorems 44–49: Restriction Laws -/

/-- `RFUNCT_1:44` (`Th44`) — Restriction commutes with `+`. -/
theorem th44 {f1 f2 X : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (VALUED_1.fadd f1 f2) X = VALUED_1.fadd (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (VALUED_1.fadd f1 f2) X = VALUED_1.fadd (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (VALUED_1.fadd f1 f2) X = VALUED_1.fadd f1 (RELAT_1.restrict f2 X) := by
  have hres12 : FUNCT_1.isFunction (RELAT_1.restrict (VALUED_1.fadd f1 f2) X) :=
    FUNCT_1.restrict_isFunction (VALUED_1.fadd_isFunction f1 f2)
  refine ⟨?_, ?_, ?_⟩
  · have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fadd f1 f2) X) =
        RELAT_1.dom (VALUED_1.fadd (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X)) := by
      rw [RELAT_1.th61, VALUED_1.def1_dom, VALUED_1.def1_dom, RELAT_1.th61, RELAT_1.th61]
      exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 hres12 (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
    have ⟨h12, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fadd_isFunction f1 f2).2 hX, VALUED_1.def1_apply h12,
        VALUED_1.def1_apply (hdom ▸ hc), FUNCT_1.th49 hf1.2 hX, FUNCT_1.th49 hf2.2 hX]
  · have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fadd f1 f2) X) =
        RELAT_1.dom (VALUED_1.fadd (RELAT_1.restrict f1 X) f2) := by
      rw [RELAT_1.th61, VALUED_1.def1_dom, VALUED_1.def1_dom, RELAT_1.th61]
      exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 hres12 (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
    have ⟨h12, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fadd_isFunction f1 f2).2 hX, VALUED_1.def1_apply h12,
        VALUED_1.def1_apply (hdom ▸ hc), FUNCT_1.th49 hf1.2 hX]
  · have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fadd f1 f2) X) =
        RELAT_1.dom (VALUED_1.fadd f1 (RELAT_1.restrict f2 X)) := by
      rw [RELAT_1.th61, VALUED_1.def1_dom, VALUED_1.def1_dom, RELAT_1.th61]
      exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 hres12 (VALUED_1.fadd_isFunction _ _) hdom fun c hc => ?_
    have ⟨h12, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fadd_isFunction f1 f2).2 hX, VALUED_1.def1_apply h12,
        VALUED_1.def1_apply (hdom ▸ hc), FUNCT_1.th49 hf2.2 hX]

/-- `RFUNCT_1:45` (`Th45`) — Restriction commutes with `(#)`. -/
theorem th45 {f1 f2 X : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (VALUED_1.fmul f1 f2) X = VALUED_1.fmul (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (VALUED_1.fmul f1 f2) X = VALUED_1.fmul (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (VALUED_1.fmul f1 f2) X = VALUED_1.fmul f1 (RELAT_1.restrict f2 X) := by
  have hres12 : FUNCT_1.isFunction (RELAT_1.restrict (VALUED_1.fmul f1 f2) X) :=
    FUNCT_1.restrict_isFunction (VALUED_1.fmul_isFunction f1 f2)
  refine ⟨?_, ?_, ?_⟩
  · have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fmul f1 f2) X) =
        RELAT_1.dom (VALUED_1.fmul (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X)) := by
      rw [RELAT_1.th61, VALUED_1.def4_dom, VALUED_1.def4_dom, RELAT_1.th61, RELAT_1.th61]
      exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 hres12 (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
    have ⟨h12, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fmul_isFunction f1 f2).2 hX, VALUED_1.def4_apply h12,
        VALUED_1.def4_apply (hdom ▸ hc), FUNCT_1.th49 hf1.2 hX, FUNCT_1.th49 hf2.2 hX]
  · have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fmul f1 f2) X) =
        RELAT_1.dom (VALUED_1.fmul (RELAT_1.restrict f1 X) f2) := by
      rw [RELAT_1.th61, VALUED_1.def4_dom, VALUED_1.def4_dom, RELAT_1.th61]
      exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 hres12 (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
    have ⟨h12, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fmul_isFunction f1 f2).2 hX, VALUED_1.def4_apply h12,
        VALUED_1.def4_apply (hdom ▸ hc), FUNCT_1.th49 hf1.2 hX]
  · have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fmul f1 f2) X) =
        RELAT_1.dom (VALUED_1.fmul f1 (RELAT_1.restrict f2 X)) := by
      rw [RELAT_1.th61, VALUED_1.def4_dom, VALUED_1.def4_dom, RELAT_1.th61]
      exact eq_of_mem fun c => by simp only [XBOOLE_0.def4]; grind
    refine FUNCT_1.th2 hres12 (VALUED_1.fmul_isFunction _ _) hdom fun c hc => ?_
    have ⟨h12, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fmul_isFunction f1 f2).2 hX, VALUED_1.def4_apply h12,
        VALUED_1.def4_apply (hdom ▸ hc), FUNCT_1.th49 hf2.2 hX]

/-- `RFUNCT_1:49` (`Th49`) — `(r (#) f) | X = r (#) (f | X)`. -/
theorem th49 {f r X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.restrict (VALUED_1.smul r f) X = VALUED_1.smul r (RELAT_1.restrict f X) := by
  have hres : FUNCT_1.isFunction (RELAT_1.restrict (VALUED_1.smul r f) X) :=
    FUNCT_1.restrict_isFunction (VALUED_1.smul_isFunction r f)
  have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.smul r f) X) =
      RELAT_1.dom (VALUED_1.smul r (RELAT_1.restrict f X)) := by
    rw [RELAT_1.th61, VALUED_1.def5_dom, VALUED_1.def5_dom, RELAT_1.th61]
  refine FUNCT_1.th2 hres (VALUED_1.smul_isFunction _ _) hdom fun c hc => ?_
  have ⟨hs, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
  rw [FUNCT_1.th49 (VALUED_1.smul_isFunction r f).2 hX, VALUED_1.def5_apply hs,
      VALUED_1.def5_apply (hdom ▸ hc), FUNCT_1.th49 hf.2 hX]

/-- `RFUNCT_1:46` (`Th46`) — Restriction commutes with `-`, `^`, and `abs`. -/
theorem th46 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.restrict (VALUED_1.fneg f) X = VALUED_1.fneg (RELAT_1.restrict f X) ∧
    RELAT_1.restrict (pinv f) X = pinv (RELAT_1.restrict f X) ∧
    RELAT_1.restrict (VALUED_1.fabs f) X = VALUED_1.fabs (RELAT_1.restrict f X) := by
  refine ⟨th49 hf, ?_, ?_⟩
  · have hres : FUNCT_1.isFunction (RELAT_1.restrict (pinv f) X) := FUNCT_1.restrict_isFunction (pinv_isFunction f)
    have hdom : RELAT_1.dom (RELAT_1.restrict (pinv f) X) = RELAT_1.dom (pinv (RELAT_1.restrict f X)) := by
      refine eq_of_mem fun c => ?_
      rw [RELAT_1.th61, XBOOLE_0.def4, def2_dom, mem_dom_sdiff_zero hf,
          def2_dom, mem_dom_sdiff_zero (FUNCT_1.restrict_isFunction hf), RELAT_1.th61, XBOOLE_0.def4]
      constructor
      · rintro ⟨⟨hfd, hne⟩, hX⟩
        exact ⟨⟨hfd, hX⟩, by rw [FUNCT_1.th49 hf.2 hX]; exact hne⟩
      · rintro ⟨⟨hfd, hX⟩, hne⟩
        rw [FUNCT_1.th49 hf.2 hX] at hne
        exact ⟨⟨hfd, hne⟩, hX⟩
    refine FUNCT_1.th2 hres (pinv_isFunction _) hdom fun c hc => ?_
    have ⟨hp, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (pinv_isFunction f).2 hX, def2_apply hp, def2_apply (hdom ▸ hc), FUNCT_1.th49 hf.2 hX]
  · have hres : FUNCT_1.isFunction (RELAT_1.restrict (VALUED_1.fabs f) X) :=
      FUNCT_1.restrict_isFunction (VALUED_1.fabs_isFunction f)
    have hdom : RELAT_1.dom (RELAT_1.restrict (VALUED_1.fabs f) X) =
        RELAT_1.dom (VALUED_1.fabs (RELAT_1.restrict f X)) := by
      rw [RELAT_1.th61, VALUED_1.def11_dom, VALUED_1.def11_dom, RELAT_1.th61]
    refine FUNCT_1.th2 hres (VALUED_1.fabs_isFunction _) hdom fun c hc => ?_
    have ⟨ha, hX⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hc)
    rw [FUNCT_1.th49 (VALUED_1.fabs_isFunction f).2 hX, VALUED_1.def11_apply ha,
        VALUED_1.def11_apply (hdom ▸ hc), FUNCT_1.th49 hf.2 hX]

/-- `RFUNCT_1:47` — Restriction commutes with `-` (binary). -/
theorem th47 {f1 f2 X : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (VALUED_1.fsub f1 f2) X = VALUED_1.fsub (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (VALUED_1.fsub f1 f2) X = VALUED_1.fsub (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (VALUED_1.fsub f1 f2) X = VALUED_1.fsub f1 (RELAT_1.restrict f2 X) := by
  have h1 := th44 (X := X) hf1 (VALUED_1.fneg_isFunction f2)
  have hneg := (th46 (X := X) hf2).1
  refine ⟨by rw [VALUED_1.fsub, h1.1, hneg]; rfl,
          by rw [VALUED_1.fsub, h1.2.1]; rfl,
          by rw [VALUED_1.fsub, h1.2.2, hneg]; rfl⟩

/-- `RFUNCT_1:48` — Restriction commutes with `/`. -/
theorem th48 {f1 f2 X : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (pdiv f1 f2) X = pdiv (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (pdiv f1 f2) X = pdiv (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (pdiv f1 f2) X = pdiv f1 (RELAT_1.restrict f2 X) := by
  have h1 := th45 (X := X) hf1 (pinv_isFunction f2)
  have hinv := (th46 (X := X) hf2).2.1
  refine ⟨by rw [th31, h1.1, hinv, ← th31],
          by rw [th31, h1.2.1, ← th31],
          by rw [th31, h1.2.2, hinv, ← th31]⟩

/-! ## Theorems 50–60: Totality and Pointwise Evaluation -/

/-- `RFUNCT_1:50` (`Th50`) — Totality of `f1 + f2`, `f1 - f2`, `f1 (#) f2`. -/
theorem th50 {C D f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C D) (hf2 : PARTFUN1.isPartFunc f2 C D) :
    ((PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (VALUED_1.fadd f1 f2) C) ∧
    ((PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (VALUED_1.fsub f1 f2) C) ∧
    ((PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (VALUED_1.fmul f1 f2) C) := by
  have hsub1 := dom_subset_pf hf1
  have hsub2 := dom_subset_pf hf2
  have helper : ∀ S, S = RELAT_1.dom f1 ∩ RELAT_1.dom f2 →
      ((RELAT_1.dom f1 = C ∧ RELAT_1.dom f2 = C) ↔ S = C) := fun S hS => by
    rw [hS]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    · intro hI
      exact ⟨eq_of_mem fun x => ⟨fun hx => hsub1 x hx, fun hx => ((XBOOLE_0.def4 _ _ _).mp (hI.symm ▸ hx)).1⟩,
             eq_of_mem fun x => ⟨fun hx => hsub2 x hx, fun hx => ((XBOOLE_0.def4 _ _ _).mp (hI.symm ▸ hx)).2⟩⟩
  exact ⟨helper _ (VALUED_1.def1_dom f1 f2), helper _ (VALUED_1.th12 f1 f2), helper _ (VALUED_1.def4_dom f1 f2)⟩

/-- `RFUNCT_1:51` (`Th51`) — `f is total ↔ r (#) f is total`. -/
theorem th51 (C f r : TarskiSet.{u}) :
    PARTFUN1.isTotal f C ↔ PARTFUN1.isTotal (VALUED_1.smul r f) C := by
  unfold PARTFUN1.isTotal; rw [VALUED_1.def5_dom]

/-- `RFUNCT_1:52` — `f is total ↔ -f is total`. -/
theorem th52 (C f : TarskiSet.{u}) :
    PARTFUN1.isTotal f C ↔ PARTFUN1.isTotal (VALUED_1.fneg f) C :=
  th51 C f (-ᶜ FUNCT_3.one)

/-- `RFUNCT_1:53` — `f is total ↔ abs f is total`. -/
theorem th53 (C f : TarskiSet.{u}) :
    PARTFUN1.isTotal f C ↔ PARTFUN1.isTotal (VALUED_1.fabs f) C := by
  unfold PARTFUN1.isTotal; rw [VALUED_1.def11_dom]

/-- `RFUNCT_1:54` (`Th54`) — `f^ is total ↔ f"{0} = ∅ ∧ f is total`. -/
theorem th54 {C D f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C D) :
    PARTFUN1.isTotal (pinv f) C ↔
      RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) = ∅ ∧ PARTFUN1.isTotal f C := by
  unfold PARTFUN1.isTotal; rw [def2_dom]
  have hsub := dom_subset_pf hf
  constructor
  · intro h
    have hdom : RELAT_1.dom f = C := eq_of_mem fun x =>
      ⟨fun hx => hsub x hx, fun hx => ((XBOOLE_0.def5 _ _ _).mp (h.symm ▸ hx)).1⟩
    have hinv : RELAT_1.invimage f (TARSKI.singleton (∅ : TarskiSet.{u})) = ∅ :=
      eq_of_mem fun x => ⟨fun hx => by
        have hxd : x ∈ RELAT_1.dom f := ((mem_invimage_zero hf.1).mp hx).1
        have hxC : x ∈ C := hdom ▸ hxd
        exact (((XBOOLE_0.def5 _ _ _).mp (h.symm ▸ hxC)).2 hx).elim,
        fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
    exact ⟨hinv, hdom⟩
  · rintro ⟨hinv, hdom⟩
    rw [hinv, hdom]
    exact eq_of_mem fun x => by
      rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, (XBOOLE_0.empty_iff x).mp⟩⟩

/-- `RFUNCT_1:55` (`Th55`) — `f1 is total ∧ f2"{0} = ∅ ∧ f2 is total ↔ f1 / f2 is total`. -/
theorem th55 {C D f1 f2 : TarskiSet.{u}} (_hD : D ⊆ NUMBERS.COMPLEX)
    (hf1 : PARTFUN1.isPartFunc f1 C D) (hf2 : PARTFUN1.isPartFunc f2 C D) :
    (PARTFUN1.isTotal f1 C ∧
     RELAT_1.invimage f2 (TARSKI.singleton (∅ : TarskiSet.{u})) = ∅ ∧
     PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (pdiv f1 f2) C := by
  rw [th31]
  unfold PARTFUN1.isTotal; rw [VALUED_1.def4_dom, def2_dom]
  have hsub1 := dom_subset_pf hf1
  have hsub2 := dom_subset_pf hf2
  constructor
  · rintro ⟨h1, hinv, h2⟩
    rw [h1, h2, hinv]
    exact eq_of_mem fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def5]
      exact ⟨fun h => h.1, fun h => ⟨h, h, (XBOOLE_0.empty_iff x).mp⟩⟩
  · intro hI
    have h1 : RELAT_1.dom f1 = C := eq_of_mem fun x =>
      ⟨fun hx => hsub1 x hx, fun hx => ((XBOOLE_0.def4 _ _ _).mp (hI.symm ▸ hx)).1⟩
    have h2 : RELAT_1.dom f2 = C := eq_of_mem fun x =>
      ⟨fun hx => hsub2 x hx, fun hx => ((XBOOLE_0.def5 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hI.symm ▸ hx)).2).1⟩
    have hinv : RELAT_1.invimage f2 (TARSKI.singleton (∅ : TarskiSet.{u})) = ∅ :=
      eq_of_mem fun x => ⟨fun hx => by
        have hxC : x ∈ C := h2 ▸ ((mem_invimage_zero hf2.1).mp hx).1
        exact (((XBOOLE_0.def5 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hI.symm ▸ hxC)).2).2 hx).elim,
        fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
    exact ⟨h1, hinv, h2⟩

/-- `RFUNCT_1:56` — Pointwise evaluation of total `f1 + f2`, `f1 - f2`, `f1 (#) f2`. -/
theorem th56 {C f1 f2 c : TarskiSet.{u}}
    (_hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (_hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2)
    (ht1 : PARTFUN1.isTotal f1 C) (ht2 : PARTFUN1.isTotal f2 C) (hc : c ∈ C) :
    FUNCT_1.apply (VALUED_1.fadd f1 f2) c = FUNCT_1.apply f1 c +ᶜ FUNCT_1.apply f2 c ∧
    FUNCT_1.apply (VALUED_1.fsub f1 f2) c = FUNCT_1.apply f1 c -ᶜ FUNCT_1.apply f2 c ∧
    FUNCT_1.apply (VALUED_1.fmul f1 f2) c = FUNCT_1.apply f1 c *ᶜ FUNCT_1.apply f2 c := by
  have h1 : c ∈ RELAT_1.dom f1 := ht1.symm ▸ hc
  have h2 : c ∈ RELAT_1.dom f2 := ht2.symm ▸ hc
  have h12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩
  exact ⟨VALUED_1.def1_apply ((VALUED_1.def1_dom f1 f2).symm ▸ h12),
         VALUED_1.th13 hf2 hc2 ((VALUED_1.th12 f1 f2).symm ▸ h12),
         VALUED_1.def4_apply ((VALUED_1.def4_dom f1 f2).symm ▸ h12)⟩

/-- `RFUNCT_1:57` — Pointwise evaluation of total `r (#) f`. -/
theorem th57 {C f r c : TarskiSet.{u}} (ht : PARTFUN1.isTotal f C) (hc : c ∈ C) :
    FUNCT_1.apply (VALUED_1.smul r f) c = r *ᶜ FUNCT_1.apply f c :=
  VALUED_1.def5_apply ((VALUED_1.def5_dom r f).symm ▸ (ht.symm ▸ hc))

/-- `RFUNCT_1:58` — Pointwise evaluation of total `-f` and `abs f`. -/
theorem th58 {C f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hcf : VALUED_0.isComplexValued f)
    (ht : PARTFUN1.isTotal f C) (hc : c ∈ C) :
    FUNCT_1.apply (VALUED_1.fneg f) c = -ᶜ FUNCT_1.apply f c ∧
    FUNCT_1.apply (VALUED_1.fabs f) c = COMPLEX1.cabs (FUNCT_1.apply f c) :=
  ⟨(VALUED_1.th8 hf hcf).2 c,
   VALUED_1.def11_apply ((VALUED_1.def11_dom f).symm ▸ (ht.symm ▸ hc))⟩

/-- `RFUNCT_1:59` — Pointwise evaluation of total `f^`. -/
theorem th59 {C f c : TarskiSet.{u}} (ht : PARTFUN1.isTotal (pinv f) C) (hc : c ∈ C) :
    FUNCT_1.apply (pinv f) c = invᶜ (FUNCT_1.apply f c) :=
  def2_apply (ht.symm ▸ hc)

/-- `RFUNCT_1:60` — Pointwise evaluation of total `f1 / f2`. -/
theorem th60 {C f1 f2 c : TarskiSet.{u}}
    (ht1 : PARTFUN1.isTotal f1 C) (ht2 : PARTFUN1.isTotal (pinv f2) C) (hc : c ∈ C) :
    FUNCT_1.apply (pdiv f1 f2) c = FUNCT_1.apply f1 c *ᶜ invᶜ (FUNCT_1.apply f2 c) := by
  have hd : c ∈ RELAT_1.dom (pdiv f1 f2) := by
    rw [def1_dom, ← def2_dom]
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨ht1.symm ▸ hc, ht2.symm ▸ hc⟩
  exact def1_apply hd

/-! ## Redefinition of `chi(X, C)` and Theorems 61–69 -/

theorem chi_isPartFunc_REAL (X C : TarskiSet.{u}) :
    PARTFUN1.isPartFunc (FUNCT_3.chi X C) C NUMBERS.REAL := by
  have hfn := FUNCT_3.chi_isFunction X C
  have hdom := FUNCT_3.chi_dom X C
  have hrng : RELAT_1.rng (FUNCT_3.chi X C) ⊆ NUMBERS.REAL := fun y hy => by
    rcases (TARSKI.def2 _ _ _).mp (FUNCT_3.th39 y hy) with rfl | rfl
    · exact (XREAL_0.def1 _).mp zero_isReal
    · exact (XREAL_0.def1 _).mp one_isReal
  exact ⟨hfn, fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    exact (ZFMISC_1.def2 C NUMBERS.REAL _).mpr
      ⟨a, b, hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩,
       hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩), rfl⟩⟩

/-- `RFUNCT_1:61` (`Th61`) — Characterization of `chi(X, C)`. -/
theorem th61 {C X f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    f = FUNCT_3.chi X C ↔
      RELAT_1.dom f = C ∧
      ∀ c, c ∈ C → (c ∈ X → FUNCT_1.apply f c = FUNCT_3.one) ∧ (c ∉ X → FUNCT_1.apply f c = ∅) := by
  constructor
  · rintro rfl; exact ⟨FUNCT_3.chi_dom X C, fun c hc => FUNCT_3.def3 hc⟩
  · rintro ⟨hd, ha⟩
    refine FUNCT_1.th2 hf (FUNCT_3.chi_isFunction X C) (hd.trans (FUNCT_3.chi_dom X C).symm) fun c hcd => ?_
    have hc : c ∈ C := hd ▸ hcd
    by_cases hx : c ∈ X
    · rw [(ha c hc).1 hx, (FUNCT_3.def3 hc).1 hx]
    · rw [(ha c hc).2 hx, (FUNCT_3.def3 hc).2 hx]

/-- `RFUNCT_1:62` — `chi(X, C) is total`. -/
theorem th62 (X C : TarskiSet.{u}) : PARTFUN1.isTotal (FUNCT_3.chi X C) C :=
  FUNCT_3.chi_dom X C

/-- `RFUNCT_1:63` — `c ∈ X ↔ chi(X, C).c = 1` (for `c ∈ C`). -/
theorem th63 {C X c : TarskiSet.{u}} (hc : c ∈ C) :
    c ∈ X ↔ FUNCT_1.apply (FUNCT_3.chi X C) c = FUNCT_3.one :=
  ⟨(FUNCT_3.def3 hc).1, FUNCT_3.th36⟩

/-- `RFUNCT_1:64` — `c ∉ X ↔ chi(X, C).c = 0` (for `c ∈ C`). -/
theorem th64 {C X c : TarskiSet.{u}} (hc : c ∈ C) :
    c ∉ X ↔ FUNCT_1.apply (FUNCT_3.chi X C) c = ∅ :=
  ⟨(FUNCT_3.def3 hc).2, fun h0 hx => one_ne_zero (((FUNCT_3.def3 hc).1 hx).symm.trans h0)⟩

/-- `RFUNCT_1:65` — `c ∈ C \ X ↔ chi(X, C).c = 0` (for `c ∈ C`). -/
theorem th65 {C X c : TarskiSet.{u}} (hc : c ∈ C) :
    c ∈ C \ X ↔ FUNCT_1.apply (FUNCT_3.chi X C) c = ∅ := by
  rw [XBOOLE_0.def5, th64 hc]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-- `RFUNCT_1:66` — `chi(C, C).c = 1` (for `c ∈ C`). -/
theorem th66 {C c : TarskiSet.{u}} (hc : c ∈ C) :
    FUNCT_1.apply (FUNCT_3.chi C C) c = FUNCT_3.one :=
  (FUNCT_3.def3 hc).1 hc

/-- `RFUNCT_1:67` (`Th67`) — `chi(X, C).c ≠ 1 ↔ chi(X, C).c = 0` (for `c ∈ C`). -/
theorem th67 {C X c : TarskiSet.{u}} (hc : c ∈ C) :
    FUNCT_1.apply (FUNCT_3.chi X C) c ≠ FUNCT_3.one ↔ FUNCT_1.apply (FUNCT_3.chi X C) c = ∅ := by
  rw [← th64 hc]
  exact ⟨fun hne hx => hne ((th63 hc).mp hx), fun hnx h1 => hnx ((th63 hc).mpr h1)⟩

/-- `RFUNCT_1:68` — `X misses Y → chi(X, C) + chi(Y, C) = chi(X ∪ Y, C)`. -/
theorem th68 {C X Y : TarskiSet.{u}} (hdisj : XBOOLE_0.misses X Y) :
    VALUED_1.fadd (FUNCT_3.chi X C) (FUNCT_3.chi Y C) = FUNCT_3.chi (X ∪ Y) C := by
  have hdom : RELAT_1.dom (VALUED_1.fadd (FUNCT_3.chi X C) (FUNCT_3.chi Y C)) = C := by
    rw [VALUED_1.def1_dom, FUNCT_3.chi_dom, FUNCT_3.chi_dom]
    exact eq_of_mem fun c => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine (th61 (VALUED_1.fadd_isFunction _ _)).mpr ⟨hdom, fun c hc => ?_⟩
  have hcd : c ∈ RELAT_1.dom (VALUED_1.fadd (FUNCT_3.chi X C) (FUNCT_3.chi Y C)) := hdom.symm ▸ hc
  rw [VALUED_1.def1_apply hcd]
  constructor
  · intro hU
    rcases (XBOOLE_0.def3 _ _ _).mp hU with hx | hy
    · have hny : c ∉ Y := fun hy => by
        have hm : c ∈ X ∩ Y := (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hy⟩
        rw [hdisj] at hm; exact (XBOOLE_0.empty_iff _).mp hm
      rw [(FUNCT_3.def3 hc).1 hx, (FUNCT_3.def3 hc).2 hny, add_zero_c one_isComplex]
    · have hnx : c ∉ X := fun hx => by
        have hm : c ∈ X ∩ Y := (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hy⟩
        rw [hdisj] at hm; exact (XBOOLE_0.empty_iff _).mp hm
      rw [(FUNCT_3.def3 hc).2 hnx, (FUNCT_3.def3 hc).1 hy,
          XCMPLX_0.add_comm zero_isComplex one_isComplex, add_zero_c one_isComplex]
  · intro hnU
    have hnx : c ∉ X := fun hx => hnU ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
    have hny : c ∉ Y := fun hy => hnU ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hy))
    rw [(FUNCT_3.def3 hc).2 hnx, (FUNCT_3.def3 hc).2 hny, add_zero_c zero_isComplex]

/-- `RFUNCT_1:69` — `chi(X, C) (#) chi(Y, C) = chi(X ∩ Y, C)`. -/
theorem th69 (C X Y : TarskiSet.{u}) :
    VALUED_1.fmul (FUNCT_3.chi X C) (FUNCT_3.chi Y C) = FUNCT_3.chi (X ∩ Y) C := by
  have hdom : RELAT_1.dom (VALUED_1.fmul (FUNCT_3.chi X C) (FUNCT_3.chi Y C)) = C := by
    rw [VALUED_1.def4_dom, FUNCT_3.chi_dom, FUNCT_3.chi_dom]
    exact eq_of_mem fun c => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  refine (th61 (VALUED_1.fmul_isFunction _ _)).mpr ⟨hdom, fun c hc => ?_⟩
  have hcd : c ∈ RELAT_1.dom (VALUED_1.fmul (FUNCT_3.chi X C) (FUNCT_3.chi Y C)) := hdom.symm ▸ hc
  rw [VALUED_1.def4_apply hcd]
  constructor
  · intro hI
    have ⟨hx, hy⟩ := (XBOOLE_0.def4 _ _ _).mp hI
    rw [(FUNCT_3.def3 hc).1 hx, (FUNCT_3.def3 hc).1 hy, mul_one_c one_isComplex]
  · intro hnI
    by_cases hx : c ∈ X
    · have hny : c ∉ Y := fun hy => hnI ((XBOOLE_0.def4 _ _ _).mpr ⟨hx, hy⟩)
      rw [(FUNCT_3.def3 hc).1 hx, (FUNCT_3.def3 hc).2 hny, mul_zero_c one_isComplex]
    · rw [(FUNCT_3.def3 hc).2 hx]
      by_cases hy : c ∈ Y
      · rw [(FUNCT_3.def3 hc).1 hy, zero_mul_c one_isComplex]
      · rw [(FUNCT_3.def3 hc).2 hy, zero_mul_c zero_isComplex]

/-! ## Real-order helpers for Boundedness & Constancy (Theorems 70–94) -/

private theorem real_le_refl {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : r ≤ᵉ r :=
  XXREAL_0.le_refl (XXREAL_0.real_isExtReal hr)

private theorem real_le_trans {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1 h2

private theorem real_le_antisymm {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1 h2

private theorem real_lt_of_le_of_lt {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨real_le_trans ha hb hc h1 h2.1, fun he => h2.2 (real_le_antisymm hb hc h2.1 (he ▸ h1))⟩

private theorem real_lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨real_le_trans ha hb hc h1.1 h2, fun he => h1.2 (real_le_antisymm ha hb h1.1 (he.symm ▸ h2))⟩

private theorem zero_lt_one_real : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  have heq : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro x
    show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
    rw [TARSKI.def1, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id⟩
  have hnat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
    rw [heq]; exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)
  exact ⟨NAT_1.th2 hnat, fun h => one_ne_zero h.symm⟩

private theorem lt_add_one {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r <ᵉ r +ᶜ FUNCT_3.one := by
  have hle : r ≤ᵉ r +ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th6 zero_isReal one_isReal hr).mp zero_lt_one_real.1
    rw [XCMPLX_0.add_comm zero_isComplex (XREAL_0.real_isComplex hr), add_zero_c (XREAL_0.real_isComplex hr),
        XCMPLX_0.add_comm one_isComplex (XREAL_0.real_isComplex hr)] at h
    exact h
  exact ⟨hle, fun heq => one_ne_zero (XCMPLX_1.th3 (XREAL_0.real_isComplex hr) one_isComplex heq)⟩

private theorem sub_one_lt {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r -ᶜ FUNCT_3.one <ᵉ r := by
  have h1 := lt_add_one (XREAL_0.sub_isReal hr one_isReal)
  rwa [← XCMPLX_1.th27 (XREAL_0.real_isComplex hr) one_isComplex] at h1

private theorem cabs_isReal (z : TarskiSet.{u}) : XREAL_0.isReal (COMPLEX1.cabs z) :=
  (XREAL_0.def1 _).mpr (COMPLEX1.cabs_mem_REAL z)

private theorem cabs_nonneg {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs x :=
  COMPLEX1.th46 (XREAL_0.real_isComplex hx)

/-! ## Theorems 70–87: Boundedness of Real-Valued Functions -/

/-- `RFUNCT_1:70` (`Th70`) — `f | Y is bounded_above ↔ ∃ r, ∀ c ∈ Y ∩ dom f, f.c ≤ r`. -/
theorem th70 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    SEQ_2.isBoundedAbove (RELAT_1.restrict f Y) ↔
      ∃ r, XREAL_0.isReal r ∧ ∀ c, c ∈ Y ∩ RELAT_1.dom f → FUNCT_1.apply f c ≤ᵉ r := by
  constructor
  · rintro ⟨r, hr, hlt⟩
    refine ⟨r, hr, fun c hc => ?_⟩
    have ⟨hY, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hcd : c ∈ RELAT_1.dom (RELAT_1.restrict f Y) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfd, hY⟩
    have h1 := hlt c hcd
    rw [FUNCT_1.th49 hf.2 hY] at h1
    exact h1.1
  · rintro ⟨r, hr, hle⟩
    refine ⟨r +ᶜ FUNCT_3.one, XREAL_0.add_isReal hr one_isReal, fun c hcd => ?_⟩
    have ⟨hfd, hY⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hcd)
    rw [FUNCT_1.th49 hf.2 hY]
    exact real_lt_of_le_of_lt (realValued_apply hf hfr hfd) hr (XREAL_0.add_isReal hr one_isReal)
      (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) (lt_add_one hr)

/-- `RFUNCT_1:71` (`Th71`) — `f | Y is bounded_below ↔ ∃ r, ∀ c ∈ Y ∩ dom f, r ≤ f.c`. -/
theorem th71 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    SEQ_2.isBoundedBelow (RELAT_1.restrict f Y) ↔
      ∃ r, XREAL_0.isReal r ∧ ∀ c, c ∈ Y ∩ RELAT_1.dom f → r ≤ᵉ FUNCT_1.apply f c := by
  constructor
  · rintro ⟨r, hr, hlt⟩
    refine ⟨r, hr, fun c hc => ?_⟩
    have ⟨hY, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hcd : c ∈ RELAT_1.dom (RELAT_1.restrict f Y) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfd, hY⟩
    have h1 := hlt c hcd
    rw [FUNCT_1.th49 hf.2 hY] at h1
    exact h1.1
  · rintro ⟨r, hr, hle⟩
    refine ⟨r -ᶜ FUNCT_3.one, XREAL_0.sub_isReal hr one_isReal, fun c hcd => ?_⟩
    have ⟨hfd, hY⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hcd)
    rw [FUNCT_1.th49 hf.2 hY]
    exact real_lt_of_lt_of_le (XREAL_0.sub_isReal hr one_isReal) hr (realValued_apply hf hfr hfd)
      (sub_one_lt hr) (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩))

/-- `RFUNCT_1:72` (`Th72`) — `f is bounded ↔ ∃ r, ∀ c ∈ dom f, abs (f.c) ≤ r`. -/
theorem th72 {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (_hfr : VALUED_0.isRealValued f) :
    COMSEQ_2.isBounded f ↔
      ∃ r, XREAL_0.isReal r ∧ ∀ c, c ∈ RELAT_1.dom f → COMPLEX1.cabs (FUNCT_1.apply f c) ≤ᵉ r := by
  constructor
  · rintro ⟨r, hr, hlt⟩; exact ⟨r, hr, fun c hc => (hlt c hc).1⟩
  · rintro ⟨r, hr, hle⟩
    refine ⟨r +ᶜ FUNCT_3.one, XREAL_0.add_isReal hr one_isReal, fun c hc => ?_⟩
    exact real_lt_of_le_of_lt (cabs_isReal _) hr (XREAL_0.add_isReal hr one_isReal)
      (hle c hc) (lt_add_one hr)

/-- `RFUNCT_1:73` — `f | Y is bounded ↔ ∃ r, ∀ c ∈ Y ∩ dom f, abs (f.c) ≤ r`. -/
theorem th73 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    COMSEQ_2.isBounded (RELAT_1.restrict f Y) ↔
      ∃ r, XREAL_0.isReal r ∧ ∀ c, c ∈ Y ∩ RELAT_1.dom f → COMPLEX1.cabs (FUNCT_1.apply f c) ≤ᵉ r := by
  have hres : FUNCT_1.isFunction (RELAT_1.restrict f Y) := FUNCT_1.restrict_isFunction hf
  have hresr : VALUED_0.isRealValued (RELAT_1.restrict f Y) := XBOOLE_1.th1 RELAT_1.th70 hfr
  rw [th72 hres hresr]
  constructor
  · rintro ⟨r, hr, hle⟩
    refine ⟨r, hr, fun c hc => ?_⟩
    have ⟨hY, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hcd : c ∈ RELAT_1.dom (RELAT_1.restrict f Y) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfd, hY⟩
    have h1 := hle c hcd
    rwa [FUNCT_1.th49 hf.2 hY] at h1
  · rintro ⟨r, hr, hle⟩
    refine ⟨r, hr, fun c hcd => ?_⟩
    have ⟨hfd, hY⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hcd)
    rw [FUNCT_1.th49 hf.2 hY]
    exact hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)

/-- `RFUNCT_1:74` — Monotonicity of boundedness under subset restriction. -/
theorem th74 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hYX : Y ⊆ X) :
    (SEQ_2.isBoundedAbove (RELAT_1.restrict f X) → SEQ_2.isBoundedAbove (RELAT_1.restrict f Y)) ∧
    (SEQ_2.isBoundedBelow (RELAT_1.restrict f X) → SEQ_2.isBoundedBelow (RELAT_1.restrict f Y)) ∧
    (COMSEQ_2.isBounded (RELAT_1.restrict f X) → COMSEQ_2.isBounded (RELAT_1.restrict f Y)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, hle⟩ := (th70 hf hfr).mp h
    exact (th70 hf hfr).mpr ⟨r, hr, fun c hc =>
      hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hYX c ((XBOOLE_0.def4 _ _ _).mp hc).1, ((XBOOLE_0.def4 _ _ _).mp hc).2⟩)⟩
  · obtain ⟨r, hr, hle⟩ := (th71 hf hfr).mp h
    exact (th71 hf hfr).mpr ⟨r, hr, fun c hc =>
      hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hYX c ((XBOOLE_0.def4 _ _ _).mp hc).1, ((XBOOLE_0.def4 _ _ _).mp hc).2⟩)⟩
  · obtain ⟨r, hr, hle⟩ := (th73 hf hfr).mp h
    exact (th73 hf hfr).mpr ⟨r, hr, fun c hc =>
      hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hYX c ((XBOOLE_0.def4 _ _ _).mp hc).1, ((XBOOLE_0.def4 _ _ _).mp hc).2⟩)⟩

/-- `RFUNCT_1:75` — `f | X` bounded above and `f | Y` bounded below ⇒ `f | (X ∩ Y)` bounded. -/
theorem th75 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hA : SEQ_2.isBoundedAbove (RELAT_1.restrict f X))
    (hB : SEQ_2.isBoundedBelow (RELAT_1.restrict f Y)) :
    COMSEQ_2.isBounded (RELAT_1.restrict f (X ∩ Y)) := by
  have hres : FUNCT_1.isFunction (RELAT_1.restrict f (X ∩ Y)) := FUNCT_1.restrict_isFunction hf
  have hresr : VALUED_0.isRealValued (RELAT_1.restrict f (X ∩ Y)) := XBOOLE_1.th1 RELAT_1.th70 hfr
  have hsubX : X ∩ Y ⊆ X := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hsubY : X ∩ Y ⊆ Y := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  exact SEQ_2.boundedAbove_below_imp_bounded hres hresr
    ((th74 hf hfr hsubX).1 hA) ((th74 hf hfr hsubY).2.1 hB)

/-- `RFUNCT_1:76` — `X misses dom f → f | X is bounded`. -/
theorem th76 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hdisj : XBOOLE_0.misses X (RELAT_1.dom f)) :
    COMSEQ_2.isBounded (RELAT_1.restrict f X) := by
  refine (th73 hf hfr).mpr ⟨∅, zero_isReal, fun c hc => ?_⟩
  rw [hdisj] at hc; exact ((XBOOLE_0.empty_iff _).mp hc).elim

/-- `RFUNCT_1:77` — `(0 (#) f) | Y is bounded`. -/
theorem th77 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.smul (∅ : TarskiSet.{u}) f) Y) := by
  have hsf := VALUED_1.smul_isFunction (∅ : TarskiSet.{u}) f
  have hsr := VALUED_1.smul_isRealValued zero_isReal hf hfr
  refine (th73 hsf hsr).mpr ⟨∅, zero_isReal, fun c hc => ?_⟩
  have ⟨_, hsd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hsd
  rw [VALUED_1.def5_apply hsd, zero_mul_c (XREAL_0.real_isComplex (realValued_apply hf hfr hfd)),
      COMPLEX1.th44]
  exact real_le_refl zero_isReal

/-- `RFUNCT_1:78` (`Th78`) — Scaling a bounded-above function by `r ≥ 0` or `r ≤ 0`. -/
theorem th78 {f r Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hr : XREAL_0.isReal r) :
    (SEQ_2.isBoundedAbove (RELAT_1.restrict f Y) → (∅ : TarskiSet.{u}) ≤ᵉ r →
      SEQ_2.isBoundedAbove (RELAT_1.restrict (VALUED_1.smul r f) Y)) ∧
    (SEQ_2.isBoundedAbove (RELAT_1.restrict f Y) → r ≤ᵉ (∅ : TarskiSet.{u}) →
      SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.smul r f) Y)) := by
  have hsf := VALUED_1.smul_isFunction r f
  have hsr := VALUED_1.smul_isRealValued hr hf hfr
  constructor
  · intro hA hr0
    obtain ⟨M, hM, hle⟩ := (th70 hf hfr).mp hA
    refine (th70 hsf hsr).mpr ⟨r *ᶜ M, XREAL_0.mul_isReal hr hM, fun c hc => ?_⟩
    have ⟨hY, hsd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hsd
    rw [VALUED_1.def5_apply hsd]
    have h1 := XREAL_1.th64 (realValued_apply hf hfr hfd) hM hr (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) hr0
    rwa [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (realValued_apply hf hfr hfd)) (XREAL_0.real_isComplex hr),
         XCMPLX_0.mul_comm (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex hr)] at h1
  · intro hA hr0
    obtain ⟨M, hM, hle⟩ := (th70 hf hfr).mp hA
    refine (th71 hsf hsr).mpr ⟨r *ᶜ M, XREAL_0.mul_isReal hr hM, fun c hc => ?_⟩
    have ⟨hY, hsd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hsd
    rw [VALUED_1.def5_apply hsd]
    have h1 := XREAL_1.th65 (realValued_apply hf hfr hfd) hM hr (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) hr0
    rwa [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (realValued_apply hf hfr hfd)) (XREAL_0.real_isComplex hr),
         XCMPLX_0.mul_comm (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex hr)] at h1

/-- `RFUNCT_1:79` (`Th79`) — Scaling a bounded-below function by `r ≥ 0` or `r ≤ 0`. -/
theorem th79 {f r Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hr : XREAL_0.isReal r) :
    (SEQ_2.isBoundedBelow (RELAT_1.restrict f Y) → (∅ : TarskiSet.{u}) ≤ᵉ r →
      SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.smul r f) Y)) ∧
    (SEQ_2.isBoundedBelow (RELAT_1.restrict f Y) → r ≤ᵉ (∅ : TarskiSet.{u}) →
      SEQ_2.isBoundedAbove (RELAT_1.restrict (VALUED_1.smul r f) Y)) := by
  have hsf := VALUED_1.smul_isFunction r f
  have hsr := VALUED_1.smul_isRealValued hr hf hfr
  constructor
  · intro hB hr0
    obtain ⟨M, hM, hle⟩ := (th71 hf hfr).mp hB
    refine (th71 hsf hsr).mpr ⟨r *ᶜ M, XREAL_0.mul_isReal hr hM, fun c hc => ?_⟩
    have ⟨hY, hsd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hsd
    rw [VALUED_1.def5_apply hsd]
    have h1 := XREAL_1.th64 hM (realValued_apply hf hfr hfd) hr (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) hr0
    rwa [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (realValued_apply hf hfr hfd)) (XREAL_0.real_isComplex hr),
         XCMPLX_0.mul_comm (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex hr)] at h1
  · intro hB hr0
    obtain ⟨M, hM, hle⟩ := (th71 hf hfr).mp hB
    refine (th70 hsf hsr).mpr ⟨r *ᶜ M, XREAL_0.mul_isReal hr hM, fun c hc => ?_⟩
    have ⟨hY, hsd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hsd
    rw [VALUED_1.def5_apply hsd]
    have h1 := XREAL_1.th65 hM (realValued_apply hf hfr hfd) hr (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) hr0
    rwa [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (realValued_apply hf hfr hfd)) (XREAL_0.real_isComplex hr),
         XCMPLX_0.mul_comm (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex hr)] at h1

/-- `RFUNCT_1:80` (`Th80`) — `f | Y is bounded → (r (#) f) | Y is bounded`. -/
theorem th80 {f r Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hr : XREAL_0.isReal r) (hb : COMSEQ_2.isBounded (RELAT_1.restrict f Y)) :
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.smul r f) Y) := by
  have hsf := VALUED_1.smul_isFunction r f
  have hsr := VALUED_1.smul_isRealValued hr hf hfr
  obtain ⟨M, hM, hle⟩ := (th73 hf hfr).mp hb
  refine (th73 hsf hsr).mpr ⟨COMPLEX1.cabs r *ᶜ M, XREAL_0.mul_isReal (cabs_isReal r) hM, fun c hc => ?_⟩
  have ⟨hY, hsd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  have hfd : c ∈ RELAT_1.dom f := VALUED_1.def5_dom _ _ ▸ hsd
  rw [VALUED_1.def5_apply hsd, COMPLEX1.th65 (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex (realValued_apply hf hfr hfd))]
  have h1 := XREAL_1.th64 (cabs_isReal _) hM (cabs_isReal r) (hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) (cabs_nonneg hr)
  rwa [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (cabs_isReal _)) (XREAL_0.real_isComplex (cabs_isReal r)),
       XCMPLX_0.mul_comm (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex (cabs_isReal r))] at h1

/-- `RFUNCT_1:81` — `(abs f) | X is bounded_below`. -/
theorem th81 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.fabs f) X) := by
  have haf := VALUED_1.fabs_isFunction f
  have har : VALUED_0.isRealValued (VALUED_1.fabs f) := VALUED_1.fabs_isRealValued f
  refine (th71 haf har).mpr ⟨∅, zero_isReal, fun c hc => ?_⟩
  have ⟨_, had⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  have hfd : c ∈ RELAT_1.dom f := VALUED_1.def11_dom f ▸ had
  rw [VALUED_1.def11_apply had]
  exact cabs_nonneg (realValued_apply hf hfr hfd)

/-- `RFUNCT_1:82` (`Th82`) — `f | Y is bounded → (abs f) | Y is bounded ∧ (-f) | Y is bounded`. -/
theorem th82 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hb : COMSEQ_2.isBounded (RELAT_1.restrict f Y)) :
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fabs f) Y) ∧
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fneg f) Y) := by
  refine ⟨?_, th80 hf hfr neg_one_isReal hb⟩
  have haf := VALUED_1.fabs_isFunction f
  have har : VALUED_0.isRealValued (VALUED_1.fabs f) := VALUED_1.fabs_isRealValued f
  obtain ⟨M, hM, hle⟩ := (th73 hf hfr).mp hb
  refine (th73 haf har).mpr ⟨M, hM, fun c hc => ?_⟩
  have ⟨hY, had⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  have hfd : c ∈ RELAT_1.dom f := VALUED_1.def11_dom f ▸ had
  rw [VALUED_1.def11_apply had]
  have habs_eq : COMPLEX1.cabs (COMPLEX1.cabs (FUNCT_1.apply f c)) = COMPLEX1.cabs (FUNCT_1.apply f c) := by
    have hr' := cabs_isReal (FUNCT_1.apply f c)
    have hnn := cabs_nonneg (realValued_apply hf hfr hfd)
    rcases ABSVALUE.th1 hr' with heq | heq
    · exact heq
    · have hle0 : COMPLEX1.cabs (FUNCT_1.apply f c) ≤ᵉ (∅ : TarskiSet.{u}) := by
        have h1 : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ COMPLEX1.cabs (FUNCT_1.apply f c) := heq ▸ cabs_nonneg hr'
        have h2 := (XREAL_1.th6 zero_isReal (XREAL_0.neg_isReal hr') hr').mp h1
        rw [XCMPLX_0.add_comm zero_isComplex (XREAL_0.real_isComplex hr'), add_zero_c (XREAL_0.real_isComplex hr'),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XREAL_0.real_isComplex hr')) (XREAL_0.real_isComplex hr'),
            XCMPLX_0.def6 (XREAL_0.real_isComplex hr')] at h2
        exact h2
      have hz := real_le_antisymm hr' zero_isReal hle0 hnn
      rw [heq, hz, neg_zero_c]
  rw [habs_eq]
  exact hle c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)

/-- `RFUNCT_1:83` (`Th83`) — Boundedness of `(f1 + f2) | (X ∩ Y)`. -/
theorem th83 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : VALUED_0.isRealValued f1) (hr2 : VALUED_0.isRealValued f2) :
    (SEQ_2.isBoundedAbove (RELAT_1.restrict f1 X) → SEQ_2.isBoundedAbove (RELAT_1.restrict f2 Y) →
      SEQ_2.isBoundedAbove (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y))) ∧
    (SEQ_2.isBoundedBelow (RELAT_1.restrict f1 X) → SEQ_2.isBoundedBelow (RELAT_1.restrict f2 Y) →
      SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y))) ∧
    (COMSEQ_2.isBounded (RELAT_1.restrict f1 X) → COMSEQ_2.isBounded (RELAT_1.restrict f2 Y) →
      COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y))) := by
  have haf := VALUED_1.fadd_isFunction f1 f2
  have har := VALUED_1.fadd_isRealValued hf1 hr1 hf2 hr2
  have hA : SEQ_2.isBoundedAbove (RELAT_1.restrict f1 X) → SEQ_2.isBoundedAbove (RELAT_1.restrict f2 Y) →
      SEQ_2.isBoundedAbove (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y)) := fun h1 h2 => by
    obtain ⟨r1, hr1', hle1⟩ := (th70 hf1 hr1).mp h1
    obtain ⟨r2, hr2', hle2⟩ := (th70 hf2 hr2).mp h2
    refine (th70 haf har).mpr ⟨r1 +ᶜ r2, XREAL_0.add_isReal hr1' hr2', fun c hc => ?_⟩
    have ⟨hXY, had⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have ⟨hX, hY⟩ := (XBOOLE_0.def4 _ _ _).mp hXY
    have ⟨h1d, h2d⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ had)
    rw [VALUED_1.def1_apply had]
    exact XREAL_1.th7 (realValued_apply hf1 hr1 h1d) hr1' (realValued_apply hf2 hr2 h2d) hr2'
      (hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, h1d⟩)) (hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, h2d⟩))
  have hB : SEQ_2.isBoundedBelow (RELAT_1.restrict f1 X) → SEQ_2.isBoundedBelow (RELAT_1.restrict f2 Y) →
      SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y)) := fun h1 h2 => by
    obtain ⟨r1, hr1', hle1⟩ := (th71 hf1 hr1).mp h1
    obtain ⟨r2, hr2', hle2⟩ := (th71 hf2 hr2).mp h2
    refine (th71 haf har).mpr ⟨r1 +ᶜ r2, XREAL_0.add_isReal hr1' hr2', fun c hc => ?_⟩
    have ⟨hXY, had⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have ⟨hX, hY⟩ := (XBOOLE_0.def4 _ _ _).mp hXY
    have ⟨h1d, h2d⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ had)
    rw [VALUED_1.def1_apply had]
    exact XREAL_1.th7 hr1' (realValued_apply hf1 hr1 h1d) hr2' (realValued_apply hf2 hr2 h2d)
      (hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, h1d⟩)) (hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, h2d⟩))
  refine ⟨hA, hB, fun h1 h2 => ?_⟩
  have ⟨h1A, h1B⟩ := SEQ_2.bounded_imp_boundedAbove_below (FUNCT_1.restrict_isFunction hf1) (XBOOLE_1.th1 RELAT_1.th70 hr1) h1
  have ⟨h2A, h2B⟩ := SEQ_2.bounded_imp_boundedAbove_below (FUNCT_1.restrict_isFunction hf2) (XBOOLE_1.th1 RELAT_1.th70 hr2) h2
  exact SEQ_2.boundedAbove_below_imp_bounded (FUNCT_1.restrict_isFunction haf) (XBOOLE_1.th1 RELAT_1.th70 har)
    (hA h1A h2A) (hB h1B h2B)

/-- `RFUNCT_1:84` — `f1 | X` and `f2 | Y` bounded ⇒ `(f1 (#) f2) | (X ∩ Y)` and `(f1 - f2) | (X ∩ Y)` bounded. -/
theorem th84 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : VALUED_0.isRealValued f1) (hr2 : VALUED_0.isRealValued f2)
    (hb1 : COMSEQ_2.isBounded (RELAT_1.restrict f1 X))
    (hb2 : COMSEQ_2.isBounded (RELAT_1.restrict f2 Y)) :
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fmul f1 f2) (X ∩ Y)) ∧
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fsub f1 f2) (X ∩ Y)) := by
  constructor
  · have hmf := VALUED_1.fmul_isFunction f1 f2
    have hmr := VALUED_1.fmul_isRealValued hf1 hr1 hf2 hr2
    obtain ⟨r1, hr1', hle1⟩ := (th73 hf1 hr1).mp hb1
    obtain ⟨r2, hr2', hle2⟩ := (th73 hf2 hr2).mp hb2
    have hM1 := XREAL_0.add_isReal (cabs_isReal r1) one_isReal
    have hM2 := XREAL_0.add_isReal (cabs_isReal r2) one_isReal
    refine (th73 hmf hmr).mpr ⟨(COMPLEX1.cabs r1 +ᶜ FUNCT_3.one) *ᶜ (COMPLEX1.cabs r2 +ᶜ FUNCT_3.one),
        XREAL_0.mul_isReal hM1 hM2, fun c hc => ?_⟩
    have ⟨hXY, hmd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    have ⟨hX, hY⟩ := (XBOOLE_0.def4 _ _ _).mp hXY
    have ⟨h1d, h2d⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hmd)
    rw [VALUED_1.def4_apply hmd,
        COMPLEX1.th65 (XREAL_0.real_isComplex (realValued_apply hf1 hr1 h1d))
                      (XREAL_0.real_isComplex (realValued_apply hf2 hr2 h2d))]
    have ha1 := real_le_trans (cabs_isReal _) hr1' hM1
      (hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, h1d⟩))
      (real_le_trans hr1' (cabs_isReal r1) hM1 (ABSVALUE.th4 hr1').2 (lt_add_one (cabs_isReal r1)).1)
    have ha2 := real_le_trans (cabs_isReal _) hr2' hM2
      (hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, h2d⟩))
      (real_le_trans hr2' (cabs_isReal r2) hM2 (ABSVALUE.th4 hr2').2 (lt_add_one (cabs_isReal r2)).1)
    exact XREAL_1.th66 (cabs_isReal _) hM1 (cabs_isReal _) hM2
      (cabs_nonneg (realValued_apply hf1 hr1 h1d)) ha1
      (cabs_nonneg (realValued_apply hf2 hr2 h2d)) ha2
  · exact (th83 hf1 (VALUED_1.fneg_isFunction f2) hr1 (VALUED_1.fneg_isRealValued hf2 hr2)).2.2
      hb1 (th82 hf2 hr2 hb2).2

/-- `RFUNCT_1:85` (`Th85`) — `f | X` and `f | Y` bounded above ⇒ `f | (X ∪ Y)` bounded above. -/
theorem th85 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (h1 : SEQ_2.isBoundedAbove (RELAT_1.restrict f X))
    (h2 : SEQ_2.isBoundedAbove (RELAT_1.restrict f Y)) :
    SEQ_2.isBoundedAbove (RELAT_1.restrict f (X ∪ Y)) := by
  obtain ⟨r1, hr1, hle1⟩ := (th70 hf hfr).mp h1
  obtain ⟨r2, hr2, hle2⟩ := (th70 hf hfr).mp h2
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal hr1) (XXREAL_0.real_isExtReal hr2) with h12 | h21
  · refine (th70 hf hfr).mpr ⟨r2, hr2, fun c hc => ?_⟩
    have ⟨hU, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    rcases (XBOOLE_0.def3 _ _ _).mp hU with hX | hY
    · exact real_le_trans (realValued_apply hf hfr hfd) hr1 hr2 (hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, hfd⟩)) h12
    · exact hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)
  · refine (th70 hf hfr).mpr ⟨r1, hr1, fun c hc => ?_⟩
    have ⟨hU, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    rcases (XBOOLE_0.def3 _ _ _).mp hU with hX | hY
    · exact hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, hfd⟩)
    · exact real_le_trans (realValued_apply hf hfr hfd) hr2 hr1 (hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)) h21

/-- `RFUNCT_1:86` (`Th86`) — `f | X` and `f | Y` bounded below ⇒ `f | (X ∪ Y)` bounded below. -/
theorem th86 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (h1 : SEQ_2.isBoundedBelow (RELAT_1.restrict f X))
    (h2 : SEQ_2.isBoundedBelow (RELAT_1.restrict f Y)) :
    SEQ_2.isBoundedBelow (RELAT_1.restrict f (X ∪ Y)) := by
  obtain ⟨r1, hr1, hle1⟩ := (th71 hf hfr).mp h1
  obtain ⟨r2, hr2, hle2⟩ := (th71 hf hfr).mp h2
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal hr1) (XXREAL_0.real_isExtReal hr2) with h12 | h21
  · refine (th71 hf hfr).mpr ⟨r1, hr1, fun c hc => ?_⟩
    have ⟨hU, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    rcases (XBOOLE_0.def3 _ _ _).mp hU with hX | hY
    · exact hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, hfd⟩)
    · exact real_le_trans hr1 hr2 (realValued_apply hf hfr hfd) h12 (hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩))
  · refine (th71 hf hfr).mpr ⟨r2, hr2, fun c hc => ?_⟩
    have ⟨hU, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hc
    rcases (XBOOLE_0.def3 _ _ _).mp hU with hX | hY
    · exact real_le_trans hr2 hr1 (realValued_apply hf hfr hfd) h21 (hle1 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hX, hfd⟩))
    · exact hle2 c ((XBOOLE_0.def4 _ _ _).mpr ⟨hY, hfd⟩)

/-- `RFUNCT_1:87` — `f | X` and `f | Y` bounded ⇒ `f | (X ∪ Y)` bounded. -/
theorem th87 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (h1 : COMSEQ_2.isBounded (RELAT_1.restrict f X))
    (h2 : COMSEQ_2.isBounded (RELAT_1.restrict f Y)) :
    COMSEQ_2.isBounded (RELAT_1.restrict f (X ∪ Y)) := by
  have ⟨h1A, h1B⟩ := SEQ_2.bounded_imp_boundedAbove_below (FUNCT_1.restrict_isFunction hf) (XBOOLE_1.th1 RELAT_1.th70 hfr) h1
  have ⟨h2A, h2B⟩ := SEQ_2.bounded_imp_boundedAbove_below (FUNCT_1.restrict_isFunction hf) (XBOOLE_1.th1 RELAT_1.th70 hfr) h2
  exact SEQ_2.boundedAbove_below_imp_bounded (FUNCT_1.restrict_isFunction hf) (XBOOLE_1.th1 RELAT_1.th70 hfr)
    (th85 hf hfr h1A h2A) (th86 hf hfr h1B h2B)

/-! ## Theorems 88–94: Constant Real-Valued Functions -/

private theorem const_bounded {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfr : VALUED_0.isRealValued f) (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    COMSEQ_2.isBounded (RELAT_1.restrict f Y) := by
  by_cases hem : Y ∩ RELAT_1.dom f = ∅
  · exact th76 hf hfr hem
  · have ⟨c0, hc0⟩ : ∃ x, x ∈ Y ∩ RELAT_1.dom f :=
      Classical.byContradiction fun h => hem (eq_of_mem fun z =>
        ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)
    have ⟨hY0, hfd0⟩ := (XBOOLE_0.def4 _ _ _).mp hc0
    have hcd0 : c0 ∈ RELAT_1.dom (RELAT_1.restrict f Y) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfd0, hY0⟩
    refine (th73 hf hfr).mpr ⟨COMPLEX1.cabs (FUNCT_1.apply f c0), cabs_isReal _, fun c hcm => ?_⟩
    have ⟨hY, hfd⟩ := (XBOOLE_0.def4 _ _ _).mp hcm
    have hcd : c ∈ RELAT_1.dom (RELAT_1.restrict f Y) := by
      rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfd, hY⟩
    have heq := hc c c0 hcd hcd0
    rw [FUNCT_1.th49 hf.2 hY, FUNCT_1.th49 hf.2 hY0] at heq
    rw [heq]
    exact real_le_refl (cabs_isReal _)

/-- `RFUNCT_1:88` — `f1 | X` and `f2 | Y` constant ⇒ `f1 + f2`, `f1 - f2`, `f1 (#) f2` constant on `X ∩ Y`. -/
theorem th88 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (_hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2)
    (h1 : FUNCT_1.isConstant (RELAT_1.restrict f1 X))
    (h2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y)) ∧
    FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.fsub f1 f2) (X ∩ Y)) ∧
    FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.fmul f1 f2) (X ∩ Y)) := by
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have ⟨hax, hXYx⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)
    have ⟨hay, hXYy⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)
    have ⟨hXx, hYx⟩ := (XBOOLE_0.def4 _ _ _).mp hXYx
    have ⟨hXy, hYy⟩ := (XBOOLE_0.def4 _ _ _).mp hXYy
    have ⟨h1x, h2x⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ hax)
    have ⟨h1y, h2y⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ hay)
    have heq1 := h1 x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1x, hXx⟩)
                        (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1y, hXy⟩)
    have heq2 := h2 x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2x, hYx⟩)
                        (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2y, hYy⟩)
    rw [FUNCT_1.th49 hf1.2 hXx, FUNCT_1.th49 hf1.2 hXy] at heq1
    rw [FUNCT_1.th49 hf2.2 hYx, FUNCT_1.th49 hf2.2 hYy] at heq2
    rw [FUNCT_1.th49 (VALUED_1.fadd_isFunction f1 f2).2 hXYx,
        FUNCT_1.th49 (VALUED_1.fadd_isFunction f1 f2).2 hXYy,
        VALUED_1.def1_apply hax, VALUED_1.def1_apply hay, heq1, heq2]
  · have ⟨hax, hXYx⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)
    have ⟨hay, hXYy⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)
    have ⟨hXx, hYx⟩ := (XBOOLE_0.def4 _ _ _).mp hXYx
    have ⟨hXy, hYy⟩ := (XBOOLE_0.def4 _ _ _).mp hXYy
    have ⟨h1x, h2x⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 f1 f2 ▸ hax)
    have ⟨h1y, h2y⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.th12 f1 f2 ▸ hay)
    have heq1 := h1 x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1x, hXx⟩)
                        (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1y, hXy⟩)
    have heq2 := h2 x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2x, hYx⟩)
                        (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2y, hYy⟩)
    rw [FUNCT_1.th49 hf1.2 hXx, FUNCT_1.th49 hf1.2 hXy] at heq1
    rw [FUNCT_1.th49 hf2.2 hYx, FUNCT_1.th49 hf2.2 hYy] at heq2
    rw [FUNCT_1.th49 (VALUED_1.fsub_isFunction f1 f2).2 hXYx,
        FUNCT_1.th49 (VALUED_1.fsub_isFunction f1 f2).2 hXYy,
        VALUED_1.th13 hf2 hc2 hax, VALUED_1.th13 hf2 hc2 hay, heq1, heq2]
  · have ⟨hax, hXYx⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)
    have ⟨hay, hXYy⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)
    have ⟨hXx, hYx⟩ := (XBOOLE_0.def4 _ _ _).mp hXYx
    have ⟨hXy, hYy⟩ := (XBOOLE_0.def4 _ _ _).mp hXYy
    have ⟨h1x, h2x⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hax)
    have ⟨h1y, h2y⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hay)
    have heq1 := h1 x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1x, hXx⟩)
                        (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h1y, hXy⟩)
    have heq2 := h2 x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2x, hYx⟩)
                        (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨h2y, hYy⟩)
    rw [FUNCT_1.th49 hf1.2 hXx, FUNCT_1.th49 hf1.2 hXy] at heq1
    rw [FUNCT_1.th49 hf2.2 hYx, FUNCT_1.th49 hf2.2 hYy] at heq2
    rw [FUNCT_1.th49 (VALUED_1.fmul_isFunction f1 f2).2 hXYx,
        FUNCT_1.th49 (VALUED_1.fmul_isFunction f1 f2).2 hXYy,
        VALUED_1.def4_apply hax, VALUED_1.def4_apply hay, heq1, heq2]

/-- `RFUNCT_1:89` (`Th89`) — `f | Y is constant → (p (#) f) | Y is constant`. -/
theorem th89 {f p Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.smul p f) Y) := fun x y hx hy => by
  have ⟨hsx, hYx⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)
  have ⟨hsy, hYy⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)
  have heq := hc x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨VALUED_1.def5_dom p f ▸ hsx, hYx⟩)
                     (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨VALUED_1.def5_dom p f ▸ hsy, hYy⟩)
  rw [FUNCT_1.th49 hf.2 hYx, FUNCT_1.th49 hf.2 hYy] at heq
  rw [FUNCT_1.th49 (VALUED_1.smul_isFunction p f).2 hYx,
      FUNCT_1.th49 (VALUED_1.smul_isFunction p f).2 hYy,
      VALUED_1.def5_apply hsx, VALUED_1.def5_apply hsy, heq]

/-- `RFUNCT_1:90` (`Th90`) — `f | Y is constant → (-f) | Y is constant`. -/
theorem th90 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.fneg f) Y) :=
  th89 hf hc

/-- `RFUNCT_1:91` (`Th91`) — `f | Y is constant → (abs f) | Y is constant`. -/
theorem th91 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.fabs f) Y) := fun x y hx hy => by
  have ⟨hax, hYx⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)
  have ⟨hay, hYy⟩ := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)
  have heq := hc x y (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨VALUED_1.def11_dom f ▸ hax, hYx⟩)
                     (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨VALUED_1.def11_dom f ▸ hay, hYy⟩)
  rw [FUNCT_1.th49 hf.2 hYx, FUNCT_1.th49 hf.2 hYy] at heq
  rw [FUNCT_1.th49 (VALUED_1.fabs_isFunction f).2 hYx,
      FUNCT_1.th49 (VALUED_1.fabs_isFunction f).2 hYy,
      VALUED_1.def11_apply hax, VALUED_1.def11_apply hay, heq]

/-- `RFUNCT_1:92` — `f | Y is constant → (∀ r, (r (#) f) | Y is bounded) ∧ (-f) | Y is bounded ∧ (abs f) | Y is bounded`. -/
theorem th92 {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f)
    (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    (∀ r, XREAL_0.isReal r → COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.smul r f) Y)) ∧
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fneg f) Y) ∧
    COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fabs f) Y) := by
  have hb := const_bounded hf hfr hc
  exact ⟨fun r hr => th80 hf hfr hr hb, (th82 hf hfr hb).2, (th82 hf hfr hb).1⟩

/-- `RFUNCT_1:93` — Adding a constant function preserves boundedness above/below/both. -/
theorem th93 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : VALUED_0.isRealValued f1) (hr2 : VALUED_0.isRealValued f2)
    (h2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    (SEQ_2.isBoundedAbove (RELAT_1.restrict f1 X) →
      SEQ_2.isBoundedAbove (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y))) ∧
    (SEQ_2.isBoundedBelow (RELAT_1.restrict f1 X) →
      SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y))) ∧
    (COMSEQ_2.isBounded (RELAT_1.restrict f1 X) →
      COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fadd f1 f2) (X ∩ Y))) := by
  have hb2 := const_bounded hf2 hr2 h2
  have ⟨h2A, h2B⟩ := SEQ_2.bounded_imp_boundedAbove_below (FUNCT_1.restrict_isFunction hf2) (XBOOLE_1.th1 RELAT_1.th70 hr2) hb2
  have h83 := th83 (X := X) (Y := Y) hf1 hf2 hr1 hr2
  exact ⟨fun h => h83.1 h h2A, fun h => h83.2.1 h h2B, fun h => h83.2.2 h hb2⟩

/-- `RFUNCT_1:94` — Subtracting a constant function preserves boundedness above/below/both. -/
theorem th94 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : VALUED_0.isRealValued f1) (hr2 : VALUED_0.isRealValued f2)
    (h2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    (SEQ_2.isBoundedAbove (RELAT_1.restrict f1 X) →
      SEQ_2.isBoundedAbove (RELAT_1.restrict (VALUED_1.fsub f1 f2) (X ∩ Y))) ∧
    (SEQ_2.isBoundedBelow (RELAT_1.restrict f1 X) →
      SEQ_2.isBoundedBelow (RELAT_1.restrict (VALUED_1.fsub f1 f2) (X ∩ Y))) ∧
    (COMSEQ_2.isBounded (RELAT_1.restrict f1 X) →
      COMSEQ_2.isBounded (RELAT_1.restrict (VALUED_1.fsub f1 f2) (X ∩ Y))) :=
  th93 hf1 (VALUED_1.fneg_isFunction f2) hr1 (VALUED_1.fneg_isRealValued hf2 hr2) (th90 hf2 h2)

end RFUNCT_1
