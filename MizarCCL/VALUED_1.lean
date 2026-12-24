module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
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
public import MizarCCL.RAT_1
public import MizarCCL.MEMBERED
public import MizarCCL.VALUED_0
public import MizarCCL.COMPLEX1
public import MizarCCL.XXREAL_2
public import MizarCCL.FINSEQ_1

/-
Translated from MML 4.181.1147 `VALUED_1` (`vendor/mml/valued_1.miz`).
Original Mizar article copyright (c) 1990-2012 Association of Mizar Users,
by Library Committee.
See `doc/COPYING.*` and the notices in `vendor/mml/valued_1.miz`.
-/

/-!
# `VALUED_1` — Properties of Number-Valued Functions

Translates MML 4.181.1147 `VALUED_1` (`vendor/mml/valued_1.miz`, index 78 of 368).

Covers:
- All 15 definitions: `fadd` (`def1`), `sadd` (`def2`), `fsubr` (`def3`), `fmul` (`def4`),
  `smul` (`def5`), `fneg` (`def6`), `finv` (`def7`), `fsq` (`def8`), `fsub` (`def9`),
  `fdiv` (`def10`), `fabs` (`def11`), `Shift` (`def12`), `LastLoc` (`def13`),
  `CutLastLoc` (`def14`), `FirstLoc` (`def15`).
- All 39 theorems (`th1`–`th39`, 0 canceled).
- All cluster registrations (`complex-valued`, `real-valued`, `RAT-valued`, `INT-valued`,
  `natural-valued`, `PartFunc`, `total`, `FinSequence-like`, `X-defined`, `X-valued`,
  rational `|.r.|`, `CutLastLoc` empty on 1-element functions).
-/

@[expose] public section

open TarskiSet TARSKI

namespace VALUED_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Helpers -/

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn

private theorem mem_omega_nat {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n := XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n := XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 ∅).mpr ORDINAL1.def11.2.1

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  nat_isComplex zero_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  nat_isReal zero_isNatural

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  unfold FUNCT_3.one ORDINAL1.succ
  exact eq_of_sub
    (fun z hz => (XBOOLE_0.def3 ∅ (TARSKI.singleton ∅) z).mpr (Or.inr hz))
    (fun z hz => by
      rcases (XBOOLE_0.def3 ∅ (TARSKI.singleton ∅) z).mp hz with h | h
      · exact ((XBOOLE_0.empty_iff z).mp h).elim
      · exact h)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  nat_isComplex one_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  nat_isReal one_isNatural

private theorem add_zero_right {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a +ᶜ ∅ = a := by
  have h1 : a +ᶜ (a +ᶜ (-ᶜ a)) = (a +ᶜ a) +ᶜ (-ᶜ a) :=
    XCMPLX_1.th1 ha ha (XCMPLX_0.neg_isComplex ha)
  rw [XCMPLX_0.def6 ha] at h1
  rw [h1]
  change (a +ᶜ a) -ᶜ a = a
  exact (XCMPLX_1.th26 ha ha).symm

private theorem mul_zero_right {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a *ᶜ ∅ = ∅ := by
  have h : a *ᶜ ∅ = a *ᶜ ∅ +ᶜ a *ᶜ ∅ := by
    calc a *ᶜ ∅ = a *ᶜ (∅ +ᶜ ∅) := by rw [add_zero_right zero_isComplex]
      _ = a *ᶜ ∅ +ᶜ a *ᶜ ∅ := XCMPLX_1.th8 ha zero_isComplex zero_isComplex
  exact XCMPLX_1.th3 (XCMPLX_0.mul_isComplex ha zero_isComplex)
    (XCMPLX_0.mul_isComplex ha zero_isComplex) h

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h0 => by
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0 ▸ hmem)

private theorem mul_one_left {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one *ᶜ a = a := by
  by_cases ha0 : a = ∅
  · subst ha0; exact mul_zero_right one_isComplex
  · have h11 : FUNCT_3.one *ᶜ FUNCT_3.one = FUNCT_3.one := by
      have hdiv : FUNCT_3.one /ᶜ FUNCT_3.one = FUNCT_3.one := XCMPLX_1.th60 one_isComplex one_ne_zero
      have h99 := XCMPLX_1.th99 one_isComplex one_isComplex
      rw [hdiv] at h99
      exact h99
    have hainv0 : XCMPLX_0.inv a ≠ ∅ := fun h =>
      one_ne_zero (by rw [← (XCMPLX_0.def7 ha).1 ha0, h, mul_zero_right ha])
    have heq : (FUNCT_3.one *ᶜ a) *ᶜ XCMPLX_0.inv a = a *ᶜ XCMPLX_0.inv a := by
      rw [← XCMPLX_1.th4 one_isComplex ha (XCMPLX_0.inv_isComplex ha),
          (XCMPLX_0.def7 ha).1 ha0, h11]
    exact XCMPLX_1.th5 (XCMPLX_0.mul_isComplex one_isComplex ha) ha (XCMPLX_0.inv_isComplex ha) hainv0 heq

private theorem apply_mem_rng {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩

private theorem dom_sub_of_relOf {f X Y : TarskiSet.{u}} (hf : RELSET_1.isRelationOf f X Y) :
    RELAT_1.dom f ⊆ X := by
  intro x hx
  obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff f x).mp hx
  exact (ZFMISC_1.th87.mp (hf _ hxy)).1

private theorem rng_sub_of_relOf {f X Y : TarskiSet.{u}} (hf : RELSET_1.isRelationOf f X Y) :
    RELAT_1.rng f ⊆ Y := by
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf _ hxy)).2

private theorem complexValued_apply_isComplex {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : VALUED_0.isComplexValued f) (x : TarskiSet.{u}) :
    XCMPLX_0.isComplex (FUNCT_1.apply f x) := by
  by_cases h : x ∈ RELAT_1.dom f
  · exact hc (FUNCT_1.apply f x) (apply_mem_rng hf h)
  · rw [FUNCT_1.apply_of_not_mem h]; exact zero_isComplex

private theorem realValued_apply_isReal {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hr : VALUED_0.isRealValued f) (x : TarskiSet.{u}) :
    XREAL_0.isReal (FUNCT_1.apply f x) := by
  by_cases h : x ∈ RELAT_1.dom f
  · exact hr (FUNCT_1.apply f x) (apply_mem_rng hf h)
  · rw [FUNCT_1.apply_of_not_mem h]; exact zero_isReal

private theorem ratValued_apply_isRational {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hr : VALUED_0.isRatValued f) (x : TarskiSet.{u}) :
    RAT_1.isRational (FUNCT_1.apply f x) := by
  by_cases h : x ∈ RELAT_1.dom f
  · exact (RAT_1.def2 _).mpr (hr (FUNCT_1.apply f x) (apply_mem_rng hf h))
  · rw [FUNCT_1.apply_of_not_mem h]; exact RAT_1.integer_isRational INT_1.zero_isInteger

private theorem intValued_apply_isInteger {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hi : VALUED_0.isIntValued f) (x : TarskiSet.{u}) :
    INT_1.isInteger (FUNCT_1.apply f x) := by
  by_cases h : x ∈ RELAT_1.dom f
  · exact (INT_1.def2 _).mpr (hi (FUNCT_1.apply f x) (apply_mem_rng hf h))
  · rw [FUNCT_1.apply_of_not_mem h]; exact INT_1.zero_isInteger

private theorem naturalValued_apply_isNatural {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hn : VALUED_0.isNaturalValued f) (x : TarskiSet.{u}) :
    ORDINAL1.isNatural (FUNCT_1.apply f x) := by
  by_cases h : x ∈ RELAT_1.dom f
  · exact mem_omega_nat (hn (FUNCT_1.apply f x) (apply_mem_rng hf h))
  · rw [FUNCT_1.apply_of_not_mem h]; exact zero_isNatural

private theorem add_isNatural {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (a +ᶜ b) := NAT_1.add_isNatural ha hb

private theorem mul_isNatural {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (a *ᶜ b) := NAT_1.mul_isNatural ha hb

noncomputable def mkFun (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda D F)

theorem mkFun_isFunction (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkFun D F) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda D F)).1

theorem mkFun_dom (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    RELAT_1.dom (mkFun D F) = D :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda D F)).2.1

theorem mkFun_apply {D : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    {x : TarskiSet.{u}} (hx : x ∈ D) :
    FUNCT_1.apply (mkFun D F) x = F x :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda D F)).2.2 x hx

private theorem partFunc_of_dom_rng {f C Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f ⊆ C) (hrng : RELAT_1.rng f ⊆ Y) :
    PARTFUN1.isPartFunc f C Y :=
  ⟨hf, RELSET_1.th4 hf.1 hdom hrng⟩

/-! ## Early registrations -/

/-- `VALUED_1` cluster: there exists a complex-valued `FinSequence`. -/
theorem exists_complexValued_finSequence :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequence p ∧ VALUED_0.isComplexValued p :=
  ⟨∅, FINSEQ_1.empty_isFinSequence, fun y hy => ((XBOOLE_0.empty_iff y).mp (RELAT_1.th38.2 ▸ hy)).elim⟩

/-- `VALUED_1` cluster: `|.r.|` is rational for rational `r`. -/
theorem abs_isRational {r : TarskiSet.{u}} (hr : RAT_1.isRational r) :
    RAT_1.isRational (COMPLEX1.cabs r) := by
  have hreal : XREAL_0.isReal r := NUMBERS.th12 r ((RAT_1.def2 r).mp hr)
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal zero_isReal) (XXREAL_0.real_isExtReal hreal) with h0r | hr0
  · rw [COMPLEX1.th43 hreal h0r]; exact hr
  · rw [COMPLEX1.th70 hreal hr0]; exact RAT_1.neg_isRational hr

/-! ## `f1 + f2` (`Def1`, registrations, `Th1`) -/

/-- `VALUED_1:def 1` — Pointwise sum `f1 + f2` of complex-valued functions. -/
noncomputable def fadd (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (RELAT_1.dom f1 ∩ RELAT_1.dom f2) (fun c => FUNCT_1.apply f1 c +ᶜ FUNCT_1.apply f2 c)

theorem fadd_isFunction (f1 f2 : TarskiSet.{u}) : FUNCT_1.isFunction (fadd f1 f2) :=
  mkFun_isFunction _ _

theorem def1_dom (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fadd f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 :=
  mkFun_dom _ _

theorem def1_apply {f1 f2 c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (fadd f1 f2)) :
    FUNCT_1.apply (fadd f1 f2) c = FUNCT_1.apply f1 c +ᶜ FUNCT_1.apply f2 c :=
  mkFun_apply (def1_dom f1 f2 ▸ hc)

theorem def1_unique {f1 f2 g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom g = RELAT_1.dom f1 ∩ RELAT_1.dom f2)
    (hval : ∀ c, c ∈ RELAT_1.dom g → FUNCT_1.apply g c = FUNCT_1.apply f1 c +ᶜ FUNCT_1.apply f2 c) :
    g = fadd f1 f2 :=
  FUNCT_1.th2 hg (fadd_isFunction f1 f2) (hdom.trans (def1_dom f1 f2).symm)
    (fun c hc => (hval c hc).trans (def1_apply (def1_dom f1 f2 ▸ hdom ▸ hc)).symm)

theorem fadd_isComplexValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hc1 : VALUED_0.isComplexValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_0.isComplexValued (fadd f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fadd_isFunction f1 f2).2).mp hy
  rw [def1_apply hc]
  exact XCMPLX_0.add_isComplex (complexValued_apply_isComplex hf1 hc1 c) (complexValued_apply_isComplex hf2 hc2 c)

theorem fadd_isRealValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hr1 : VALUED_0.isRealValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hr2 : VALUED_0.isRealValued f2) :
    VALUED_0.isRealValued (fadd f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fadd_isFunction f1 f2).2).mp hy
  rw [def1_apply hc]
  exact XREAL_0.add_isReal (realValued_apply_isReal hf1 hr1 c) (realValued_apply_isReal hf2 hr2 c)

theorem fadd_isRatValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hr1 : VALUED_0.isRatValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hr2 : VALUED_0.isRatValued f2) :
    VALUED_0.isRatValued (fadd f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fadd_isFunction f1 f2).2).mp hy
  rw [def1_apply hc]
  exact (RAT_1.def2 _).mp (RAT_1.add_isRational (ratValued_apply_isRational hf1 hr1 c) (ratValued_apply_isRational hf2 hr2 c))

theorem fadd_isIntValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hi1 : VALUED_0.isIntValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hi2 : VALUED_0.isIntValued f2) :
    VALUED_0.isIntValued (fadd f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fadd_isFunction f1 f2).2).mp hy
  rw [def1_apply hc]
  exact (INT_1.def2 _).mp (INT_1.add_isInteger (intValued_apply_isInteger hf1 hi1 c) (intValued_apply_isInteger hf2 hi2 c))

theorem fadd_isNaturalValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hn1 : VALUED_0.isNaturalValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hn2 : VALUED_0.isNaturalValued f2) :
    VALUED_0.isNaturalValued (fadd f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fadd_isFunction f1 f2).2).mp hy
  rw [def1_apply hc]
  exact nat_mem_omega (add_isNatural (naturalValued_apply_isNatural hf1 hn1 c) (naturalValued_apply_isNatural hf2 hn2 c))

theorem fadd_isPartFunc_COMPLEX {C f1 f2 : TarskiSet.{u}}
    (h1 : PARTFUN1.isPartFunc f1 C NUMBERS.COMPLEX) (h2 : PARTFUN1.isPartFunc f2 C NUMBERS.COMPLEX) :
    PARTFUN1.isPartFunc (fadd f1 f2) C NUMBERS.COMPLEX :=
  partFunc_of_dom_rng (fadd_isFunction f1 f2)
    (by rw [def1_dom]; exact XBOOLE_1.th1 XBOOLE_1.th17 (dom_sub_of_relOf h1.2))
    (fadd_isComplexValued h1.1 (rng_sub_of_relOf h1.2) h2.1 (rng_sub_of_relOf h2.2))

theorem fadd_isPartFunc_REAL {C f1 f2 : TarskiSet.{u}}
    (h1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (h2 : PARTFUN1.isPartFunc f2 C NUMBERS.REAL) :
    PARTFUN1.isPartFunc (fadd f1 f2) C NUMBERS.REAL :=
  partFunc_of_dom_rng (fadd_isFunction f1 f2)
    (by rw [def1_dom]; exact XBOOLE_1.th1 XBOOLE_1.th17 (dom_sub_of_relOf h1.2))
    (fadd_isRealValued h1.1 (rng_sub_of_relOf h1.2) h2.1 (rng_sub_of_relOf h2.2))

theorem fadd_isPartFunc_RAT {C f1 f2 : TarskiSet.{u}}
    (h1 : PARTFUN1.isPartFunc f1 C NUMBERS.RAT) (h2 : PARTFUN1.isPartFunc f2 C NUMBERS.RAT) :
    PARTFUN1.isPartFunc (fadd f1 f2) C NUMBERS.RAT :=
  partFunc_of_dom_rng (fadd_isFunction f1 f2)
    (by rw [def1_dom]; exact XBOOLE_1.th1 XBOOLE_1.th17 (dom_sub_of_relOf h1.2))
    (fadd_isRatValued h1.1 (rng_sub_of_relOf h1.2) h2.1 (rng_sub_of_relOf h2.2))

theorem fadd_isPartFunc_INT {C f1 f2 : TarskiSet.{u}}
    (h1 : PARTFUN1.isPartFunc f1 C NUMBERS.INT) (h2 : PARTFUN1.isPartFunc f2 C NUMBERS.INT) :
    PARTFUN1.isPartFunc (fadd f1 f2) C NUMBERS.INT :=
  partFunc_of_dom_rng (fadd_isFunction f1 f2)
    (by rw [def1_dom]; exact XBOOLE_1.th1 XBOOLE_1.th17 (dom_sub_of_relOf h1.2))
    (fadd_isIntValued h1.1 (rng_sub_of_relOf h1.2) h2.1 (rng_sub_of_relOf h2.2))

theorem fadd_isPartFunc_NAT {C f1 f2 : TarskiSet.{u}}
    (h1 : PARTFUN1.isPartFunc f1 C NUMBERS.NAT) (h2 : PARTFUN1.isPartFunc f2 C NUMBERS.NAT) :
    PARTFUN1.isPartFunc (fadd f1 f2) C NUMBERS.NAT :=
  partFunc_of_dom_rng (fadd_isFunction f1 f2)
    (by rw [def1_dom]; exact XBOOLE_1.th1 XBOOLE_1.th17 (dom_sub_of_relOf h1.2))
    (fadd_isNaturalValued h1.1 (rng_sub_of_relOf h1.2) h2.1 (rng_sub_of_relOf h2.2))

theorem fadd_isTotal {C f1 f2 : TarskiSet.{u}}
    (h1 : PARTFUN1.isTotal f1 C) (h2 : PARTFUN1.isTotal f2 C) :
    PARTFUN1.isTotal (fadd f1 f2) C := by
  change RELAT_1.dom (fadd f1 f2) = C
  rw [def1_dom, h1, h2]
  exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 C C x).mpr ⟨hx, hx⟩)

/-- `VALUED_1:1` (`Th1`) — For total functions `f1 : C → D1`, `f2 : C → D2` and `c ∈ C`, `(f1 + f2).c = f1.c + f2.c`. -/
theorem th1 {C D1 D2 f1 f2 c : TarskiSet.{u}} (hD1 : D1 ≠ ∅) (hD2 : D2 ≠ ∅)
    (hf1 : FUNCT_2.isFunctionOf f1 C D1) (hf2 : FUNCT_2.isFunctionOf f2 C D2)
    (hc : c ∈ C) :
    FUNCT_1.apply (fadd f1 f2) c = FUNCT_1.apply f1 c +ᶜ FUNCT_1.apply f2 c := by
  have hdom : RELAT_1.dom (fadd f1 f2) = C := by
    rw [def1_dom, hf1.2.1 hD1, hf2.2.1 hD2]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 C C x).mpr ⟨hx, hx⟩)
  exact def1_apply (hdom ▸ hc)

private theorem seg_inter_eq_min {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ∃ k, ORDINAL1.isNatural k ∧ FINSEQ_1.Seg m ∩ FINSEQ_1.Seg n = FINSEQ_1.Seg k := by
  rcases XXREAL_0.le_connected (nat_isExtReal hm) (nat_isExtReal hn) with hmn | hnm
  · refine ⟨m, hm, eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (FINSEQ_1.th5 hm hn).mp hmn x hx⟩)⟩
  · refine ⟨n, hn, eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨(FINSEQ_1.th5 hn hm).mp hnm x hx, hx⟩)⟩

/-- `VALUED_1:19` (`Th19`) — If `dom h = dom f ∩ dom g` for `FinSequence`s `f, g`, then `h` is a `FinSequence`. -/
theorem th19 {f g h : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hh : FUNCT_1.isFunction h) (hdom : RELAT_1.dom h = RELAT_1.dom f ∩ RELAT_1.dom g) :
    FINSEQ_1.isFinSequence h := by
  obtain ⟨m, hm, hfm⟩ := hf.2
  obtain ⟨n, hn, hgn⟩ := hg.2
  obtain ⟨k, hk, hseg⟩ := seg_inter_eq_min hm hn
  exact ⟨hh, k, hk, hdom.trans (by rw [hfm, hgn, hseg])⟩

theorem fadd_isFinSequence {f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2) :
    FINSEQ_1.isFinSequence (fadd f1 f2) :=
  th19 hf1 hf2 (fadd_isFunction f1 f2) (def1_dom f1 f2)

/-! ## `r + f` (`Def2`, registrations, `Th2`) and `f - r` (`Def3`, `Th3`, `Th4`) -/

/-- `VALUED_1:def 2` — Scalar addition `r + f`. -/
noncomputable def sadd (r f : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (RELAT_1.dom f) (fun c => r +ᶜ FUNCT_1.apply f c)

theorem sadd_isFunction (r f : TarskiSet.{u}) : FUNCT_1.isFunction (sadd r f) :=
  mkFun_isFunction _ _

theorem def2_dom (r f : TarskiSet.{u}) : RELAT_1.dom (sadd r f) = RELAT_1.dom f :=
  mkFun_dom _ _

theorem def2_apply {r f c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (sadd r f)) :
    FUNCT_1.apply (sadd r f) c = r +ᶜ FUNCT_1.apply f c :=
  mkFun_apply (def2_dom r f ▸ hc)

theorem sadd_isComplexValued {r f : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    VALUED_0.isComplexValued (sadd r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (sadd_isFunction r f).2).mp hy
  rw [def2_apply hcd]
  exact XCMPLX_0.add_isComplex hr (complexValued_apply_isComplex hf hc c)

theorem sadd_isRealValued {r f : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    VALUED_0.isRealValued (sadd r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (sadd_isFunction r f).2).mp hy
  rw [def2_apply hcd]
  exact XREAL_0.add_isReal hr (realValued_apply_isReal hf hfr c)

theorem sadd_isRatValued {r f : TarskiSet.{u}} (hr : RAT_1.isRational r)
    (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRatValued f) :
    VALUED_0.isRatValued (sadd r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (sadd_isFunction r f).2).mp hy
  rw [def2_apply hcd]
  exact (RAT_1.def2 _).mp (RAT_1.add_isRational hr (ratValued_apply_isRational hf hfr c))

theorem sadd_isIntValued {r f : TarskiSet.{u}} (hr : INT_1.isInteger r)
    (hf : FUNCT_1.isFunction f) (hfi : VALUED_0.isIntValued f) :
    VALUED_0.isIntValued (sadd r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (sadd_isFunction r f).2).mp hy
  rw [def2_apply hcd]
  exact (INT_1.def2 _).mp (INT_1.add_isInteger hr (intValued_apply_isInteger hf hfi c))

theorem sadd_isNaturalValued {r f : TarskiSet.{u}} (hr : ORDINAL1.isNatural r)
    (hf : FUNCT_1.isFunction f) (hfn : VALUED_0.isNaturalValued f) :
    VALUED_0.isNaturalValued (sadd r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (sadd_isFunction r f).2).mp hy
  rw [def2_apply hcd]
  exact nat_mem_omega (add_isNatural hr (naturalValued_apply_isNatural hf hfn c))

theorem sadd_isFinSequence {r f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (sadd r f) := by
  obtain ⟨n, hn, hdom⟩ := hf.2
  exact ⟨sadd_isFunction r f, n, hn, (def2_dom r f).trans hdom⟩

/-- `VALUED_1:2` (`Th2`) — For `f : C → D`, `c ∈ C`, `(r + f).c = r + f.c`. -/
theorem th2 {C D f r c : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hc : c ∈ C) :
    FUNCT_1.apply (sadd r f) c = r +ᶜ FUNCT_1.apply f c :=
  def2_apply (by rw [def2_dom, hf.2.1 hD]; exact hc)

/-- `VALUED_1:def 3` — `f - r = (-r) + f`. -/
noncomputable def fsubr (f r : TarskiSet.{u}) : TarskiSet.{u} :=
  sadd (-ᶜ r) f

theorem fsubr_isFunction (f r : TarskiSet.{u}) : FUNCT_1.isFunction (fsubr f r) :=
  sadd_isFunction _ _

/-- `VALUED_1:3` (`Th3`) — `dom (f - r) = dom f` and `∀ c ∈ dom f, (f - r).c = f.c - r`. -/
theorem th3 {f r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : VALUED_0.isComplexValued f)
    (hr : XCMPLX_0.isComplex r) :
    RELAT_1.dom (fsubr f r) = RELAT_1.dom f ∧
    ∀ c, c ∈ RELAT_1.dom f → FUNCT_1.apply (fsubr f r) c = FUNCT_1.apply f c -ᶜ r := by
  refine ⟨def2_dom (-ᶜ r) f, fun c hc => ?_⟩
  rw [fsubr, def2_apply (def2_dom (-ᶜ r) f ▸ hc)]
  exact XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hr) (complexValued_apply_isComplex hf hfc c)

/-- `VALUED_1:4` (`Th4`) — For `f : C → D`, `c ∈ C`, `(f - r).c = f.c - r`. -/
theorem th4 {C D f r c : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hfc : VALUED_0.isComplexValued f)
    (hr : XCMPLX_0.isComplex r) (hc : c ∈ C) :
    FUNCT_1.apply (fsubr f r) c = FUNCT_1.apply f c -ᶜ r :=
  (th3 hf.1.1 hfc hr).2 c (hf.2.1 hD ▸ hc)

theorem fsubr_isFinSequence {f r : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (fsubr f r) :=
  sadd_isFinSequence hf

/-! ## `f1 (#) f2` (`Def4`, `Th5`, registrations) -/

/-- `VALUED_1:def 4` — Pointwise product `f1 (#) f2`. -/
noncomputable def fmul (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (RELAT_1.dom f1 ∩ RELAT_1.dom f2) (fun c => FUNCT_1.apply f1 c *ᶜ FUNCT_1.apply f2 c)

theorem fmul_isFunction (f1 f2 : TarskiSet.{u}) : FUNCT_1.isFunction (fmul f1 f2) :=
  mkFun_isFunction _ _

theorem def4_dom (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fmul f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 :=
  mkFun_dom _ _

theorem def4_apply {f1 f2 c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (fmul f1 f2)) :
    FUNCT_1.apply (fmul f1 f2) c = FUNCT_1.apply f1 c *ᶜ FUNCT_1.apply f2 c :=
  mkFun_apply (def4_dom f1 f2 ▸ hc)

/-- `VALUED_1:5` (`Th5`) — For all `c`, `(f1 (#) f2).c = f1.c * f2.c`. -/
theorem th5 {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hc1 : VALUED_0.isComplexValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hc2 : VALUED_0.isComplexValued f2)
    (c : TarskiSet.{u}) :
    FUNCT_1.apply (fmul f1 f2) c = FUNCT_1.apply f1 c *ᶜ FUNCT_1.apply f2 c := by
  by_cases h : c ∈ RELAT_1.dom (fmul f1 f2)
  · exact def4_apply h
  · rw [FUNCT_1.apply_of_not_mem h]
    rw [def4_dom] at h
    by_cases h1 : c ∈ RELAT_1.dom f1
    · have h2 : c ∉ RELAT_1.dom f2 := fun h2 => h ((XBOOLE_0.def4 _ _ c).mpr ⟨h1, h2⟩)
      rw [FUNCT_1.apply_of_not_mem h2, mul_zero_right (complexValued_apply_isComplex hf1 hc1 c)]
    · rw [FUNCT_1.apply_of_not_mem h1,
          XCMPLX_0.mul_comm zero_isComplex (complexValued_apply_isComplex hf2 hc2 c),
          mul_zero_right (complexValued_apply_isComplex hf2 hc2 c)]

theorem fmul_isComplexValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hc1 : VALUED_0.isComplexValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_0.isComplexValued (fmul f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fmul_isFunction f1 f2).2).mp hy
  rw [def4_apply hc]
  exact XCMPLX_0.mul_isComplex (complexValued_apply_isComplex hf1 hc1 c) (complexValued_apply_isComplex hf2 hc2 c)

theorem fmul_isRealValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hr1 : VALUED_0.isRealValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hr2 : VALUED_0.isRealValued f2) :
    VALUED_0.isRealValued (fmul f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fmul_isFunction f1 f2).2).mp hy
  rw [def4_apply hc]
  exact XREAL_0.mul_isReal (realValued_apply_isReal hf1 hr1 c) (realValued_apply_isReal hf2 hr2 c)

theorem fmul_isRatValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hr1 : VALUED_0.isRatValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hr2 : VALUED_0.isRatValued f2) :
    VALUED_0.isRatValued (fmul f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fmul_isFunction f1 f2).2).mp hy
  rw [def4_apply hc]
  exact (RAT_1.def2 _).mp (RAT_1.mul_isRational (ratValued_apply_isRational hf1 hr1 c) (ratValued_apply_isRational hf2 hr2 c))

theorem fmul_isIntValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hi1 : VALUED_0.isIntValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hi2 : VALUED_0.isIntValued f2) :
    VALUED_0.isIntValued (fmul f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fmul_isFunction f1 f2).2).mp hy
  rw [def4_apply hc]
  exact (INT_1.def2 _).mp (INT_1.mul_isInteger (intValued_apply_isInteger hf1 hi1 c) (intValued_apply_isInteger hf2 hi2 c))

theorem fmul_isNaturalValued {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hn1 : VALUED_0.isNaturalValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hn2 : VALUED_0.isNaturalValued f2) :
    VALUED_0.isNaturalValued (fmul f1 f2) := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 (fmul_isFunction f1 f2).2).mp hy
  rw [def4_apply hc]
  exact nat_mem_omega (mul_isNatural (naturalValued_apply_isNatural hf1 hn1 c) (naturalValued_apply_isNatural hf2 hn2 c))

theorem fmul_isFinSequence {f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2) :
    FINSEQ_1.isFinSequence (fmul f1 f2) :=
  th19 hf1 hf2 (fmul_isFunction f1 f2) (def4_dom f1 f2)

/-! ## `r (#) f` (`Def5`, `Th6`, `Th7`, registrations) -/

/-- `VALUED_1:def 5` — Scalar multiplication `r (#) f`. -/
noncomputable def smul (r f : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (RELAT_1.dom f) (fun c => r *ᶜ FUNCT_1.apply f c)

theorem smul_isFunction (r f : TarskiSet.{u}) : FUNCT_1.isFunction (smul r f) :=
  mkFun_isFunction _ _

theorem def5_dom (r f : TarskiSet.{u}) : RELAT_1.dom (smul r f) = RELAT_1.dom f :=
  mkFun_dom _ _

theorem def5_apply {r f c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (smul r f)) :
    FUNCT_1.apply (smul r f) c = r *ᶜ FUNCT_1.apply f c :=
  mkFun_apply (def5_dom r f ▸ hc)

/-- `VALUED_1:6` (`Th6`) — For all `c`, `(r (#) f).c = r * f.c`. -/
theorem th6 {f r : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (c : TarskiSet.{u}) :
    FUNCT_1.apply (smul r f) c = r *ᶜ FUNCT_1.apply f c := by
  by_cases h : c ∈ RELAT_1.dom f
  · exact def5_apply (def5_dom r f ▸ h)
  · rw [FUNCT_1.apply_of_not_mem (def5_dom r f ▸ h), FUNCT_1.apply_of_not_mem h, mul_zero_right hr]

/-- `VALUED_1:7` (`Th7`) — Uniqueness of `r (#) f` on total functions. -/
theorem th7 {C D f r g : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C D) (hr : XCMPLX_0.isComplex r)
    (hg : FUNCT_2.isFunctionOf g C NUMBERS.COMPLEX)
    (hval : ∀ c, c ∈ C → FUNCT_1.apply g c = r *ᶜ FUNCT_1.apply f c) :
    g = smul r f := by
  have hCne : NUMBERS.COMPLEX ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff ∅).mp (h0 ▸ zero_isComplex)
  have hdomg : RELAT_1.dom g = C := hg.2.1 hCne
  have hdomf : RELAT_1.dom f = C := hf.2.1 hD
  exact FUNCT_1.th2 hg.1.1 (smul_isFunction r f) (hdomg.trans (hdomf.symm.trans (def5_dom r f).symm))
    (fun c hc => (hval c (hdomg ▸ hc)).trans (th6 hr c).symm)

theorem smul_isComplexValued {r f : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    VALUED_0.isComplexValued (smul r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (smul_isFunction r f).2).mp hy
  rw [def5_apply hcd]
  exact XCMPLX_0.mul_isComplex hr (complexValued_apply_isComplex hf hc c)

theorem smul_isRealValued {r f : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRealValued f) :
    VALUED_0.isRealValued (smul r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (smul_isFunction r f).2).mp hy
  rw [def5_apply hcd]
  exact XREAL_0.mul_isReal hr (realValued_apply_isReal hf hfr c)

theorem smul_isRatValued {r f : TarskiSet.{u}} (hr : RAT_1.isRational r)
    (hf : FUNCT_1.isFunction f) (hfr : VALUED_0.isRatValued f) :
    VALUED_0.isRatValued (smul r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (smul_isFunction r f).2).mp hy
  rw [def5_apply hcd]
  exact (RAT_1.def2 _).mp (RAT_1.mul_isRational hr (ratValued_apply_isRational hf hfr c))

theorem smul_isIntValued {r f : TarskiSet.{u}} (hr : INT_1.isInteger r)
    (hf : FUNCT_1.isFunction f) (hfi : VALUED_0.isIntValued f) :
    VALUED_0.isIntValued (smul r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (smul_isFunction r f).2).mp hy
  rw [def5_apply hcd]
  exact (INT_1.def2 _).mp (INT_1.mul_isInteger hr (intValued_apply_isInteger hf hfi c))

theorem smul_isNaturalValued {r f : TarskiSet.{u}} (hr : ORDINAL1.isNatural r)
    (hf : FUNCT_1.isFunction f) (hfn : VALUED_0.isNaturalValued f) :
    VALUED_0.isNaturalValued (smul r f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (smul_isFunction r f).2).mp hy
  rw [def5_apply hcd]
  exact nat_mem_omega (mul_isNatural hr (naturalValued_apply_isNatural hf hfn c))

theorem smul_isFinSequence {r f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (smul r f) := by
  obtain ⟨n, hn, hdom⟩ := hf.2
  exact ⟨smul_isFunction r f, n, hn, (def5_dom r f).trans hdom⟩

/-! ## `-f` (`Def6`, `Th8`, `Th9`), `f"` (`Def7`, `Th10`), `f^2` (`Def8`, `Th11`) -/

/-- `VALUED_1:def 6` — Pointwise negation `-f = (-1) (#) f`. -/
noncomputable def fneg (f : TarskiSet.{u}) : TarskiSet.{u} :=
  smul (-ᶜ FUNCT_3.one) f

theorem fneg_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (fneg f) :=
  smul_isFunction _ _

theorem fneg_isComplexValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    VALUED_0.isComplexValued (fneg f) :=
  smul_isComplexValued (XCMPLX_0.neg_isComplex one_isComplex) hf hc

theorem fneg_isRealValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hr : VALUED_0.isRealValued f) :
    VALUED_0.isRealValued (fneg f) :=
  smul_isRealValued (XREAL_0.neg_isReal one_isReal) hf hr

theorem fneg_isRatValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hr : VALUED_0.isRatValued f) :
    VALUED_0.isRatValued (fneg f) :=
  smul_isRatValued (RAT_1.neg_isRational (RAT_1.integer_isRational INT_1.one_isInteger)) hf hr

theorem fneg_isIntValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hi : VALUED_0.isIntValued f) :
    VALUED_0.isIntValued (fneg f) :=
  smul_isIntValued (INT_1.neg_isInteger INT_1.one_isInteger) hf hi

theorem fneg_isFinSequence {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (fneg f) := smul_isFinSequence hf

/-- `VALUED_1:8` (`Th8`) — `dom (-f) = dom f` and `∀ c, (-f).c = -(f.c)`. -/
theorem th8 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    RELAT_1.dom (fneg f) = RELAT_1.dom f ∧
    ∀ c, FUNCT_1.apply (fneg f) c = -ᶜ (FUNCT_1.apply f c) := by
  refine ⟨def5_dom _ f, fun c => ?_⟩
  rw [fneg, th6 (XCMPLX_0.neg_isComplex one_isComplex) c]
  have hfc := complexValued_apply_isComplex hf hc c
  rw [XCMPLX_1.th174 one_isComplex hfc, mul_one_left hfc]

/-- `VALUED_1:9` (`Th9`) — Uniqueness of `-f`. -/
theorem th9 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f)
    (hg : FUNCT_1.isFunction g) (hdom : RELAT_1.dom f = RELAT_1.dom g)
    (hval : ∀ c, c ∈ RELAT_1.dom f → FUNCT_1.apply g c = -ᶜ (FUNCT_1.apply f c)) :
    g = fneg f :=
  FUNCT_1.th2 hg (fneg_isFunction f) (hdom.symm.trans (th8 hf hc).1.symm)
    (fun c hcg => (hval c (hdom ▸ hcg)).trans ((th8 hf hc).2 c).symm)

/-- `VALUED_1:def 7` — Pointwise reciprocal `f"`. -/
noncomputable def finv (f : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (RELAT_1.dom f) (fun c => XCMPLX_0.inv (FUNCT_1.apply f c))

theorem finv_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (finv f) :=
  mkFun_isFunction _ _

theorem def7_dom (f : TarskiSet.{u}) : RELAT_1.dom (finv f) = RELAT_1.dom f :=
  mkFun_dom _ _

theorem def7_apply {f c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (finv f)) :
    FUNCT_1.apply (finv f) c = XCMPLX_0.inv (FUNCT_1.apply f c) :=
  mkFun_apply (def7_dom f ▸ hc)

/-- `VALUED_1:10` (`Th10`) — For all `c`, `(f").c = (f.c)"`. -/
theorem th10 (f c : TarskiSet.{u}) :
    FUNCT_1.apply (finv f) c = XCMPLX_0.inv (FUNCT_1.apply f c) := by
  by_cases h : c ∈ RELAT_1.dom f
  · exact def7_apply (def7_dom f ▸ h)
  · rw [FUNCT_1.apply_of_not_mem (def7_dom f ▸ h), FUNCT_1.apply_of_not_mem h, XCMPLX_0.inv_zero]

theorem finv_isComplexValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    VALUED_0.isComplexValued (finv f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (finv_isFunction f).2).mp hy
  rw [def7_apply hcd]
  exact XCMPLX_0.inv_isComplex (complexValued_apply_isComplex hf hc c)

theorem finv_isRealValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hr : VALUED_0.isRealValued f) :
    VALUED_0.isRealValued (finv f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (finv_isFunction f).2).mp hy
  rw [def7_apply hcd]
  exact XREAL_0.inv_isReal (realValued_apply_isReal hf hr c)

theorem finv_isRatValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hr : VALUED_0.isRatValued f) :
    VALUED_0.isRatValued (finv f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (finv_isFunction f).2).mp hy
  rw [def7_apply hcd]
  exact (RAT_1.def2 _).mp (RAT_1.inv_isRational (ratValued_apply_isRational hf hr c))

theorem finv_isFinSequence {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (finv f) := by
  obtain ⟨n, hn, hdom⟩ := hf.2
  exact ⟨finv_isFunction f, n, hn, (def7_dom f).trans hdom⟩

/-- `VALUED_1:def 8` — Pointwise square `f^2 = f (#) f`. -/
noncomputable def fsq (f : TarskiSet.{u}) : TarskiSet.{u} :=
  fmul f f

theorem fsq_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (fsq f) :=
  fmul_isFunction f f

/-- `VALUED_1:11` (`Th11`) — `dom (f^2) = dom f` and `∀ c, (f^2).c = (f.c)^2`. -/
theorem th11 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hc : VALUED_0.isComplexValued f) :
    RELAT_1.dom (fsq f) = RELAT_1.dom f ∧
    ∀ c, FUNCT_1.apply (fsq f) c = SQUARE_1.sq (FUNCT_1.apply f c) := by
  refine ⟨by rw [fsq, def4_dom]; exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩),
    fun c => th5 hf hc hf hc c⟩

/-! ## `f1 - f2` (`Def9`, `Th12`–`Th15`), `f1 /" f2` (`Def10`, `Th16`–`Th17`), `|.f.|` (`Def11`, `Th18`) -/

/-- `VALUED_1:def 9` — Pointwise difference `f1 - f2 = f1 + (-f2)`. -/
noncomputable def fsub (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  fadd f1 (fneg f2)

theorem fsub_isFunction (f1 f2 : TarskiSet.{u}) : FUNCT_1.isFunction (fsub f1 f2) :=
  fadd_isFunction _ _

/-- `VALUED_1:12` (`Th12`) — `dom (f1 - f2) = dom f1 ∩ dom f2`. -/
theorem th12 (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fsub f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by
  rw [fsub, def1_dom, fneg, def5_dom]

/-- `VALUED_1:13` (`Th13`) — For `c ∈ dom (f1 - f2)`, `(f1 - f2).c = f1.c - f2.c`. -/
theorem th13 {f1 f2 c : TarskiSet.{u}}
    (hf2 : FUNCT_1.isFunction f2) (hc2 : VALUED_0.isComplexValued f2)
    (hc : c ∈ RELAT_1.dom (fsub f1 f2)) :
    FUNCT_1.apply (fsub f1 f2) c = FUNCT_1.apply f1 c -ᶜ FUNCT_1.apply f2 c := by
  rw [fsub, def1_apply hc, (th8 hf2 hc2).2 c]
  rfl

/-- `VALUED_1:14` (`Th14`) — Uniqueness of `f1 - f2`. -/
theorem th14 {f1 f2 f : TarskiSet.{u}}
    (hf2 : FUNCT_1.isFunction f2) (hc2 : VALUED_0.isComplexValued f2)
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = RELAT_1.dom (fsub f1 f2))
    (hval : ∀ c, c ∈ RELAT_1.dom f → FUNCT_1.apply f c = FUNCT_1.apply f1 c -ᶜ FUNCT_1.apply f2 c) :
    f = fsub f1 f2 :=
  FUNCT_1.th2 hf (fsub_isFunction f1 f2) hdom
    (fun c hc => (hval c hc).trans (th13 hf2 hc2 (hdom ▸ hc)).symm)

/-- `VALUED_1:15` (`Th15`) — For total `f1 : C → D1`, `f2 : C → D2`, `c ∈ C`, `(f1 - f2).c = f1.c - f2.c`. -/
theorem th15 {C D1 D2 f1 f2 c : TarskiSet.{u}} (hD1 : D1 ≠ ∅) (hD2 : D2 ≠ ∅)
    (hf1 : FUNCT_2.isFunctionOf f1 C D1) (hf2 : FUNCT_2.isFunctionOf f2 C D2)
    (hc2 : VALUED_0.isComplexValued f2) (hc : c ∈ C) :
    FUNCT_1.apply (fsub f1 f2) c = FUNCT_1.apply f1 c -ᶜ FUNCT_1.apply f2 c := by
  have hdom : RELAT_1.dom (fsub f1 f2) = C := by
    rw [th12, hf1.2.1 hD1, hf2.2.1 hD2]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 C C x).mpr ⟨hx, hx⟩)
  exact th13 hf2.1.1 hc2 (hdom ▸ hc)

/-- `VALUED_1:def 10` — Pointwise quotient `f1 /" f2 = f1 (#) (f2")`. -/
noncomputable def fdiv (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  fmul f1 (finv f2)

theorem fdiv_isFunction (f1 f2 : TarskiSet.{u}) : FUNCT_1.isFunction (fdiv f1 f2) :=
  fmul_isFunction _ _

/-- `VALUED_1:16` (`Th16`) — `dom (f1 /" f2) = dom f1 ∩ dom f2`. -/
theorem th16 (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fdiv f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by
  rw [fdiv, def4_dom, def7_dom]

/-- `VALUED_1:17` (`Th17`) — For all `c`, `(f1 /" f2).c = f1.c / f2.c`. -/
theorem th17 {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hc1 : VALUED_0.isComplexValued f1)
    (hf2 : FUNCT_1.isFunction f2) (hc2 : VALUED_0.isComplexValued f2)
    (c : TarskiSet.{u}) :
    FUNCT_1.apply (fdiv f1 f2) c = FUNCT_1.apply f1 c /ᶜ FUNCT_1.apply f2 c := by
  rw [fdiv, th5 hf1 hc1 (finv_isFunction f2) (finv_isComplexValued hf2 hc2) c, th10 f2 c]
  rfl

/-- `VALUED_1:def 11` — Pointwise absolute value `|.f.|`. -/
noncomputable def fabs (f : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (RELAT_1.dom f) (fun c => COMPLEX1.cabs (FUNCT_1.apply f c))

theorem fabs_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (fabs f) :=
  mkFun_isFunction _ _

theorem def11_dom (f : TarskiSet.{u}) : RELAT_1.dom (fabs f) = RELAT_1.dom f :=
  mkFun_dom _ _

theorem def11_apply {f c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom (fabs f)) :
    FUNCT_1.apply (fabs f) c = COMPLEX1.cabs (FUNCT_1.apply f c) :=
  mkFun_apply (def11_dom f ▸ hc)

/-- `VALUED_1:18` (`Th18`) — For all `c`, `|.f.|.c = |.f.c.|`. -/
theorem th18 (f c : TarskiSet.{u}) :
    FUNCT_1.apply (fabs f) c = COMPLEX1.cabs (FUNCT_1.apply f c) := by
  by_cases h : c ∈ RELAT_1.dom f
  · exact def11_apply (def11_dom f ▸ h)
  · rw [FUNCT_1.apply_of_not_mem (def11_dom f ▸ h), FUNCT_1.apply_of_not_mem h, COMPLEX1.th44]

theorem fabs_isRealValued (f : TarskiSet.{u}) :
    VALUED_0.isRealValued (fabs f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (fabs_isFunction f).2).mp hy
  rw [def11_apply hcd]
  exact COMPLEX1.cabs_isReal (FUNCT_1.apply f c)

theorem fabs_isRatValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hr : VALUED_0.isRatValued f) :
    VALUED_0.isRatValued (fabs f) := by
  intro y hy
  obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 (fabs_isFunction f).2).mp hy
  rw [def11_apply hcd]
  exact (RAT_1.def2 _).mp (abs_isRational (ratValued_apply_isRational hf hr c))

theorem fabs_isFinSequence {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (fabs f) := by
  obtain ⟨n, hn, hdom⟩ := hf.2
  exact ⟨fabs_isFunction f, n, hn, (def11_dom f).trans hdom⟩

/-! ## `Shift(p, k)` (`Def12`, `Th20`–`Th29`, `Th39`) -/

noncomputable def shiftDom (p k : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (mkFun (RELAT_1.dom p ∩ ORDINAL1.omega) (fun m => m +ᶜ k))

theorem mem_shiftDom_iff (p k z : TarskiSet.{u}) :
    z ∈ shiftDom p k ↔ ∃ m, ORDINAL1.isNatural m ∧ m ∈ RELAT_1.dom p ∧ z = m +ᶜ k := by
  unfold shiftDom
  rw [FUNCT_1.def3 (mkFun_isFunction _ _).2]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [mkFun_dom] at hm
    have ⟨hmp, hmo⟩ := (XBOOLE_0.def4 _ _ m).mp hm
    exact ⟨m, mem_omega_nat hmo, hmp, mkFun_apply hm⟩
  · rintro ⟨m, hm, hmp, rfl⟩
    have hm' : m ∈ RELAT_1.dom p ∩ ORDINAL1.omega := (XBOOLE_0.def4 _ _ m).mpr ⟨hmp, nat_mem_omega hm⟩
    exact ⟨m, mkFun_dom _ _ ▸ hm', (mkFun_apply (F := fun m => m +ᶜ k) hm').symm⟩

/-- `VALUED_1:def 12` — Shifted function `Shift(p, k)`. -/
noncomputable def Shift (p k : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFun (shiftDom p k) (fun z => FUNCT_1.apply p (z -ᶜ k))

theorem Shift_isFunction (p k : TarskiSet.{u}) : FUNCT_1.isFunction (Shift p k) :=
  mkFun_isFunction _ _

theorem def12_dom (p k : TarskiSet.{u}) :
    RELAT_1.dom (Shift p k) = shiftDom p k :=
  mkFun_dom _ _

/-- `VALUED_1:39` (`Th39`) — `i ∈ dom Shift(f, n) → ∃ j : Nat, j ∈ dom f ∧ i = j + n`. -/
theorem th39 {f i n : TarskiSet.{u}} (hi : i ∈ RELAT_1.dom (Shift f n)) :
    ∃ j, ORDINAL1.isNatural j ∧ j ∈ RELAT_1.dom f ∧ i = j +ᶜ n :=
  (mem_shiftDom_iff f n i).mp (def12_dom f n ▸ hi)

/-- `VALUED_1:24` (`Th24`) — `il ∈ dom p → il + k ∈ dom Shift(p, k)`. -/
theorem th24 {p k il : TarskiSet.{u}} (hil : ORDINAL1.isNatural il) (hdom : il ∈ RELAT_1.dom p) :
    il +ᶜ k ∈ RELAT_1.dom (Shift p k) :=
  def12_dom p k ▸ (mem_shiftDom_iff p k (il +ᶜ k)).mpr ⟨il, hil, hdom, rfl⟩

theorem def12_apply {p k m : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hm : ORDINAL1.isNatural m) (hdom : m ∈ RELAT_1.dom p) :
    FUNCT_1.apply (Shift p k) (m +ᶜ k) = FUNCT_1.apply p m := by
  have hmem : m +ᶜ k ∈ shiftDom p k := (mem_shiftDom_iff p k _).mpr ⟨m, hm, hdom, rfl⟩
  rw [Shift, mkFun_apply hmem, ← XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex hk)]

theorem def12_unique {p k g : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom g = shiftDom p k)
    (hval : ∀ m, ORDINAL1.isNatural m → m ∈ RELAT_1.dom p → FUNCT_1.apply g (m +ᶜ k) = FUNCT_1.apply p m) :
    g = Shift p k := by
  refine FUNCT_1.th2 hg (Shift_isFunction p k) (hdom.trans (def12_dom p k).symm) fun z hz => ?_
  obtain ⟨m, hm, hmp, rfl⟩ := (mem_shiftDom_iff p k z).mp (hdom ▸ hz)
  exact (hval m hm hmp).trans (def12_apply hk hm hmp).symm

/-- `VALUED_1:20` (`Th20`) — `P ⊆ Q → Shift(P, k) ⊆ Shift(Q, k)`. -/
theorem th20 {P Q k : TarskiSet.{u}} (hP : FUNCT_1.isFunction P) (hQ : FUNCT_1.isFunction Q)
    (hk : ORDINAL1.isNatural k) (hsub : P ⊆ Q) :
    Shift P k ⊆ Shift Q k := by
  have ⟨hdomPQ, hvalPQ⟩ := (GRFUNC_1.th2 hP hQ).mp hsub
  refine (GRFUNC_1.th2 (Shift_isFunction P k) (Shift_isFunction Q k)).mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨m, hm, hmp, rfl⟩ := th39 hz
    exact th24 hm (hdomPQ m hmp)
  · intro z hz
    obtain ⟨m, hm, hmp, rfl⟩ := th39 hz
    rw [def12_apply hk hm hmp, def12_apply hk hm (hdomPQ m hmp)]
    exact hvalPQ m hmp

/-- `VALUED_1:21` (`Th21`) — `Shift(Shift(I, m), n) = Shift(I, m + n)`. -/
theorem th21 {I m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    Shift (Shift I m) n = Shift I (m +ᶜ n) := by
  have hmn : ORDINAL1.isNatural (m +ᶜ n) := add_isNatural hm hn
  refine def12_unique hmn (Shift_isFunction _ n) ?_ ?_
  · apply eq_of_sub
    · intro z hz
      obtain ⟨j, hj, hjdom, rfl⟩ := th39 hz
      obtain ⟨i, hi, hidom, rfl⟩ := th39 hjdom
      rw [← XCMPLX_1.th1 (nat_isComplex hi) (nat_isComplex hm) (nat_isComplex hn)]
      exact (mem_shiftDom_iff I (m +ᶜ n) _).mpr ⟨i, hi, hidom, rfl⟩
    · intro z hz
      obtain ⟨i, hi, hidom, rfl⟩ := (mem_shiftDom_iff I (m +ᶜ n) z).mp hz
      rw [XCMPLX_1.th1 (nat_isComplex hi) (nat_isComplex hm) (nat_isComplex hn)]
      exact th24 (add_isNatural hi hm) (th24 hi hidom)
  · intro i hi hidom
    rw [XCMPLX_1.th1 (nat_isComplex hi) (nat_isComplex hm) (nat_isComplex hn),
        def12_apply hn (add_isNatural hi hm) (th24 hi hidom),
        def12_apply hm hi hidom]

/-- `VALUED_1:22` (`Th22`) — `Shift(f * s, n) = f * Shift(s, n)`. -/
theorem th22 {s f n : TarskiSet.{u}} (hs : FUNCT_1.isFunction s) (hf : FUNCT_1.isFunction f)
    (hn : ORDINAL1.isNatural n) :
    Shift (RELAT_1.comp s f) n = RELAT_1.comp (Shift s n) f := by
  have hSn := Shift_isFunction s n
  refine FUNCT_1.th2 (Shift_isFunction _ n) (FUNCT_1.comp_isFunction hSn hf) ?_ ?_
  · apply eq_of_sub
    · intro z hz
      obtain ⟨m, hm, hmd, rfl⟩ := th39 hz
      have ⟨hms, hfm⟩ := (FUNCT_1.th11 hs.2).mp hmd
      exact (FUNCT_1.th11 hSn.2).mpr ⟨th24 hm hms, by rw [def12_apply hn hm hms]; exact hfm⟩
    · intro z hz
      have ⟨hzS, hfz⟩ := (FUNCT_1.th11 hSn.2).mp hz
      obtain ⟨m, hm, hms, rfl⟩ := th39 hzS
      rw [def12_apply hn hm hms] at hfz
      exact th24 hm ((FUNCT_1.th11 hs.2).mpr ⟨hms, hfz⟩)
  · intro z hz
    obtain ⟨m, hm, hmd, rfl⟩ := th39 hz
    have ⟨hms, hfm⟩ := (FUNCT_1.th11 hs.2).mp hmd
    have hcomp : m +ᶜ n ∈ RELAT_1.dom (RELAT_1.comp (Shift s n) f) :=
      (FUNCT_1.th11 hSn.2).mpr ⟨th24 hm hms, by rw [def12_apply hn hm hms]; exact hfm⟩
    rw [def12_apply hn hm hmd, FUNCT_1.th12 hs.2 hf.2 hmd, FUNCT_1.th12 hSn.2 hf.2 hcomp, def12_apply hn hm hms]

/-- `VALUED_1:23` (`Th23`) — `Shift(I +* J, n) = Shift(I, n) +* Shift(J, n)`. -/
theorem th23 {I J n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    Shift (FUNCT_4.override I J) n = FUNCT_4.override (Shift I n) (Shift J n) := by
  have hSI := Shift_isFunction I n
  have hSJ := Shift_isFunction J n
  have hSISJ := (FUNCT_4.def1 (Shift I n) (Shift J n)).1
  refine FUNCT_1.th2 (Shift_isFunction _ n) hSISJ ?_ ?_
  · apply eq_of_sub
    · intro z hz
      obtain ⟨m, hm, hmd, rfl⟩ := th39 hz
      rw [(FUNCT_4.def1 I J).2.1] at hmd
      rw [(FUNCT_4.def1 (Shift I n) (Shift J n)).2.1]
      rcases (XBOOLE_0.def3 _ _ m).mp hmd with hmI | hmJ
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (th24 hm hmI))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th24 hm hmJ))
    · intro z hz
      rw [(FUNCT_4.def1 (Shift I n) (Shift J n)).2.1] at hz
      rcases (XBOOLE_0.def3 _ _ z).mp hz with hzI | hzJ
      · obtain ⟨m, hm, hmI, rfl⟩ := th39 hzI
        exact th24 hm ((FUNCT_4.def1 I J).2.1 ▸ (XBOOLE_0.def3 _ _ m).mpr (Or.inl hmI))
      · obtain ⟨m, hm, hmJ, rfl⟩ := th39 hzJ
        exact th24 hm ((FUNCT_4.def1 I J).2.1 ▸ (XBOOLE_0.def3 _ _ m).mpr (Or.inr hmJ))
  · intro z hz
    obtain ⟨m, hm, hmd, rfl⟩ := th39 hz
    rw [def12_apply hn hm hmd]
    by_cases hmJ : m ∈ RELAT_1.dom J
    · have hmkJ : m +ᶜ n ∈ RELAT_1.dom (Shift J n) := th24 hm hmJ
      rw [FUNCT_4.th13 hmJ, FUNCT_4.th13 hmkJ, def12_apply hn hm hmJ]
    · have hmkJ : m +ᶜ n ∉ RELAT_1.dom (Shift J n) := by
        intro hmem
        obtain ⟨j, hj, hjJ, heq⟩ := th39 hmem
        have hmj : m = j := by
          have h := congrArg (fun x => x -ᶜ n) heq
          rw [← XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex hn),
              ← XCMPLX_1.th26 (nat_isComplex hj) (nat_isComplex hn)] at h
          exact h
        exact hmJ (hmj ▸ hjJ)
      have hmI : m ∈ RELAT_1.dom I := by
        rw [(FUNCT_4.def1 I J).2.1] at hmd
        exact ((XBOOLE_0.def3 _ _ m).mp hmd).resolve_right hmJ
      rw [FUNCT_4.th11 hmJ, FUNCT_4.th11 hmkJ, def12_apply hn hm hmI]

/-- `VALUED_1:25` (`Th25`) — `rng Shift(p, k) ⊆ rng p`. -/
theorem th25 {p k : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hk : ORDINAL1.isNatural k) :
    RELAT_1.rng (Shift p k) ⊆ RELAT_1.rng p := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 (Shift_isFunction p k).2).mp hy
  obtain ⟨m, hm, hmp, rfl⟩ := th39 hz
  rw [def12_apply hk hm hmp]
  exact apply_mem_rng hp hmp

/-- `VALUED_1:26` (`Th26`) — For `dom p ⊆ NAT`, `rng Shift(p, k) = rng p`. -/
theorem th26 {p k : TarskiSet.{u}} (hp : FUNCT_1.isFunction p) (hdom : RELAT_1.dom p ⊆ NUMBERS.NAT)
    (hk : ORDINAL1.isNatural k) :
    RELAT_1.rng (Shift p k) = RELAT_1.rng p := by
  refine eq_of_sub (th25 hp hk) fun y hy => ?_
  obtain ⟨m, hmp, rfl⟩ := (FUNCT_1.def3 hp.2).mp hy
  have hm : ORDINAL1.isNatural m := mem_omega_nat (hdom m hmp)
  have hmem : m +ᶜ k ∈ RELAT_1.dom (Shift p k) := th24 hm hmp
  rw [← def12_apply hk hm hmp]
  exact apply_mem_rng (Shift_isFunction p k) hmem

/-- `VALUED_1:27` (`Th27`) — For `NAT`-defined `F`, `dom F` and `dom Shift(F, k)` are equipotent. -/
theorem th27 {F k : TarskiSet.{u}} (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hk : ORDINAL1.isNatural k) :
    TARSKI.are_equipotent (RELAT_1.dom F) (RELAT_1.dom (Shift F k)) := by
  let g := mkFun (RELAT_1.dom F) (fun m => m +ᶜ k)
  have hg : FUNCT_1.isFunction g := mkFun_isFunction _ _
  have hdomg : RELAT_1.dom g = RELAT_1.dom F := mkFun_dom _ _
  have h11 : FUNCT_1.isOneToOne g := by
    refine (FUNCT_1.def4 g).mpr fun x1 x2 hx1 hx2 heq => ?_
    rw [hdomg] at hx1 hx2
    have h1 : ORDINAL1.isNatural x1 := mem_omega_nat (hdom x1 hx1)
    have h2 : ORDINAL1.isNatural x2 := mem_omega_nat (hdom x2 hx2)
    rw [mkFun_apply hx1, mkFun_apply hx2] at heq
    have h := congrArg (fun x => x -ᶜ k) heq
    rw [← XCMPLX_1.th26 (nat_isComplex h1) (nat_isComplex hk),
        ← XCMPLX_1.th26 (nat_isComplex h2) (nat_isComplex hk)] at h
    exact h
  have hrngg : RELAT_1.rng g = RELAT_1.dom (Shift F k) := by
    apply eq_of_sub
    · intro y hy
      obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
      rw [hdomg] at hm
      rw [mkFun_apply hm]
      exact th24 (mem_omega_nat (hdom m hm)) hm
    · intro z hz
      obtain ⟨m, _, hmF, rfl⟩ := th39 hz
      have hgm : FUNCT_1.apply g m = m +ᶜ k := mkFun_apply hmF
      rw [← hgm]
      exact apply_mem_rng hg (hdomg ▸ hmF)
  exact (WELLORD2.are_equipotent_fun _ _).mpr ⟨g, hg, h11, hdomg, hrngg⟩

/-- `VALUED_1:28` (`Th28`) — For `NAT`-defined `F`, `Shift(F, 0) = F`. -/
theorem th28 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) :
    Shift F ∅ = F := by
  refine (def12_unique zero_isNatural hF ?_ ?_).symm
  · apply eq_of_sub
    · intro m hm
      have hmn := mem_omega_nat (hdom m hm)
      have hm0 : m = m +ᶜ ∅ := (add_zero_right (nat_isComplex hmn)).symm
      exact (mem_shiftDom_iff F ∅ m).mpr ⟨m, hmn, hm, hm0⟩
    · intro z hz
      obtain ⟨m, hm, hmF, rfl⟩ := (mem_shiftDom_iff F ∅ z).mp hz
      rw [add_zero_right (nat_isComplex hm)]
      exact hmF
  · intro m hm _
    rw [add_zero_right (nat_isComplex hm)]

/-- `VALUED_1:29` (`Th29`) — If `k > 0`, then `0 ∉ dom Shift(F, k)`. -/
theorem th29 {F k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hpos : (∅ : TarskiSet.{u}) <ᵉ k) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.dom (Shift F k) := by
  intro h0
  obtain ⟨j, hj, _, heq⟩ := th39 h0
  have hkle : k ≤ᵉ j +ᶜ k := by
    rw [XCMPLX_0.add_comm (nat_isComplex hj) (nat_isComplex hk)]
    exact NAT_1.th11 hk hj
  rw [← heq] at hkle
  exact hpos.2 (XXREAL_0.th1 (nat_isExtReal zero_isNatural) (nat_isExtReal hk) hpos.1 hkle)

/-! ## `LastLoc`, `CutLastLoc`, `FirstLoc` (`Def13`–`Def15`, `Th30`–`Th38`) -/

private theorem dom_isExtRealMembered_of_natDef {F : TarskiSet.{u}} (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) :
    MEMBERED.isExtRealMembered (RELAT_1.dom F) :=
  fun x hx => nat_isExtReal (mem_omega_nat (hdom x hx))

private theorem dom_nonempty_of_nonempty {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅) :
    RELAT_1.dom F ≠ ∅ := by
  intro hd0
  obtain ⟨z, hz⟩ := XBOOLE_0.th7 hne
  obtain ⟨x, y, rfl⟩ := hF.1 z hz
  exact (XBOOLE_0.empty_iff x).mp (hd0 ▸ (RELAT_1.dom_iff F x).mpr ⟨y, hz⟩)

private theorem dom_finite_of_finite {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hfin : FINSET_1.isFinite F) :
    FINSET_1.isFinite (RELAT_1.dom F) := by
  obtain ⟨p, hp, hrngp, hdomp⟩ := hfin
  let q := mkFun (RELAT_1.dom p) (fun i => XTUPLE_0.fst (FUNCT_1.apply p i))
  refine ⟨q, mkFun_isFunction _ _, ?_, mkFun_dom _ _ ▸ hdomp⟩
  apply eq_of_sub
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (mkFun_isFunction _ _).2).mp hx
    rw [mkFun_dom] at hi
    rw [mkFun_apply hi]
    have hmem : FUNCT_1.apply p i ∈ F := hrngp ▸ apply_mem_rng hp hi
    obtain ⟨a, b, hab⟩ := hF.1 _ hmem
    rw [hab, XTUPLE_0.fst_pair]
    exact (RELAT_1.dom_iff F a).mpr ⟨b, hab ▸ hmem⟩
  · intro x hx
    obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff F x).mp hx
    obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hp.2).mp (hrngp.symm ▸ hxy)
    have hqi : FUNCT_1.apply q i = x := by
      rw [mkFun_apply hi, ← heq, XTUPLE_0.fst_pair]
    rw [← hqi]
    exact apply_mem_rng (mkFun_isFunction _ _) (mkFun_dom _ _ ▸ hi)

/-- `VALUED_1:def 13` — `LastLoc F = max (dom F)`. -/
noncomputable def LastLoc (F : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_2.max (RELAT_1.dom F)

/-- `VALUED_1:30` (`Th30`) — `LastLoc F ∈ dom F` for non-empty `NAT`-defined finite `F`. -/
theorem th30 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    LastLoc F ∈ RELAT_1.dom F :=
  (XXREAL_2.finite_left_right_end (dom_isExtRealMembered_of_natDef hdom)
    (dom_finite_of_finite hF hfin) (dom_nonempty_of_nonempty hF hne)).2

theorem LastLoc_isNatural {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    ORDINAL1.isNatural (LastLoc F) :=
  mem_omega_nat (hdom _ (th30 hF hne hdom hfin))

/-- `VALUED_1:31` (`Th31`) — `F ⊆ G → LastLoc F ≤ LastLoc G`. -/
theorem th31 {F G : TarskiSet.{u}}
    (hdomF : RELAT_1.dom F ⊆ NUMBERS.NAT) (hdomG : RELAT_1.dom G ⊆ NUMBERS.NAT)
    (hsub : F ⊆ G) :
    LastLoc F ≤ᵉ LastLoc G :=
  XXREAL_2.th59 (dom_isExtRealMembered_of_natDef hdomF)
    (dom_isExtRealMembered_of_natDef hdomG) (RELAT_1.th11 hsub).1

/-- `VALUED_1:32` (`Th32`) — `l ∈ dom F → l ≤ LastLoc F`. -/
theorem th32 {F l : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F)
    (hl : l ∈ RELAT_1.dom F) :
    l ≤ᵉ LastLoc F := by
  have hR := th30 hF hne hdom hfin
  exact ((XXREAL_2.def8 (dom_isExtRealMembered_of_natDef hdom) hR
    (nat_isExtReal (LastLoc_isNatural hF hne hdom hfin))).mp rfl).2 l hl

/-- `VALUED_1:def 14` — `CutLastLoc F = F \ (LastLoc F .--> F.(LastLoc F))`. -/
noncomputable def CutLastLoc (F : TarskiSet.{u}) : TarskiSet.{u} :=
  F \ FUNCOP_1.dotArrow (LastLoc F) (FUNCT_1.apply F (LastLoc F))

theorem CutLastLoc_isFunction {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    FUNCT_1.isFunction (CutLastLoc F) := by
  unfold CutLastLoc
  exact ⟨fun z hz => hF.1 z (XBOOLE_1.th36 z hz),
   fun x y1 y2 h1 h2 => hF.2 x y1 y2 (XBOOLE_1.th36 _ h1) (XBOOLE_1.th36 _ h2)⟩

/-- `VALUED_1:def 15` — `FirstLoc F = min (dom F)`. -/
noncomputable def FirstLoc (F : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_2.min (RELAT_1.dom F)

/-- `VALUED_1:33` (`Th33`) — `FirstLoc F ∈ dom F` for non-empty `NAT`-defined finite `F`. -/
theorem th33 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    FirstLoc F ∈ RELAT_1.dom F :=
  (XXREAL_2.finite_left_right_end (dom_isExtRealMembered_of_natDef hdom)
    (dom_finite_of_finite hF hfin) (dom_nonempty_of_nonempty hF hne)).1

theorem FirstLoc_isNatural {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    ORDINAL1.isNatural (FirstLoc F) :=
  mem_omega_nat (hdom _ (th33 hF hne hdom hfin))

/-- `VALUED_1:34` (`Th34`) — `F ⊆ G → FirstLoc G ≤ FirstLoc F`. -/
theorem th34 {F G : TarskiSet.{u}}
    (hdomF : RELAT_1.dom F ⊆ NUMBERS.NAT) (hdomG : RELAT_1.dom G ⊆ NUMBERS.NAT)
    (hsub : F ⊆ G) :
    FirstLoc G ≤ᵉ FirstLoc F :=
  XXREAL_2.th60 (dom_isExtRealMembered_of_natDef hdomF)
    (dom_isExtRealMembered_of_natDef hdomG) (RELAT_1.th11 hsub).1

/-- `VALUED_1:35` (`Th35`) — `l1 ∈ dom F → FirstLoc F ≤ l1`. -/
theorem th35 {F l1 : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F)
    (hl : l1 ∈ RELAT_1.dom F) :
    FirstLoc F ≤ᵉ l1 := by
  have hL := th33 hF hne hdom hfin
  exact ((XXREAL_2.def7 (dom_isExtRealMembered_of_natDef hdom) hL
    (nat_isExtReal (FirstLoc_isNatural hF hne hdom hfin))).mp rfl).2 l1 hl

private theorem dotArrow_eq_singleton_pair (x y : TarskiSet.{u}) :
    FUNCOP_1.dotArrow x y = TARSKI.singleton (TARSKI.pair x y) := by
  have hda : FUNCT_1.isFunction (FUNCOP_1.dotArrow x y) := FUNCOP_1.dotArrow_isFunction x y
  have hsp : FUNCT_1.isFunction (TARSKI.singleton (TARSKI.pair x y)) := FUNCT_1.singleton_pair_isFunction x y
  have hdomda : RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x :=
    (FUNCOP_1.th13 (TARSKI.singleton x) y).1
  refine FUNCT_1.th2 hda hsp ?_ ?_
  · rw [hdomda]
    apply eq_of_sub
    · intro u hu
      rw [(TARSKI.def1 _ _).mp hu]
      exact (RELAT_1.dom_iff _ x).mpr ⟨y, (TARSKI.def1 _ _).mpr rfl⟩
    · intro u hu
      obtain ⟨v, huv⟩ := (RELAT_1.dom_iff _ u).mp hu
      exact (TARSKI.def1 _ _).mpr (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp huv)).1
  · intro z hz
    rw [hdomda] at hz
    have hzx : z = x := (TARSKI.def1 _ _).mp hz
    subst hzx
    rw [FUNCOP_1.th72]
    exact ((FUNCT_1.th1 hsp.2).mp ((TARSKI.def1 _ _).mpr rfl)).2

/-- `VALUED_1:36` (`Th36`) — `dom (CutLastLoc F) = dom F \ {LastLoc F}`. -/
theorem th36 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    RELAT_1.dom (CutLastLoc F) = RELAT_1.dom F \ TARSKI.singleton (LastLoc F) := by
  have hL : LastLoc F ∈ RELAT_1.dom F := th30 hF hne hdom hfin
  apply eq_of_sub
  · intro x hx
    obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff _ x).mp hx
    have ⟨hxyF, hxyN⟩ := (XBOOLE_0.def5 _ _ _).mp hxy
    have hxF : x ∈ RELAT_1.dom F := (RELAT_1.dom_iff F x).mpr ⟨y, hxyF⟩
    refine (XBOOLE_0.def5 _ _ x).mpr ⟨hxF, fun hxs => ?_⟩
    have hxL : x = LastLoc F := (TARSKI.def1 _ _).mp hxs
    subst hxL
    have hy : y = FUNCT_1.apply F (LastLoc F) := ((FUNCT_1.th1 hF.2).mp hxyF).2
    subst hy
    rw [dotArrow_eq_singleton_pair] at hxyN
    exact hxyN ((TARSKI.def1 _ _).mpr rfl)
  · intro x hx
    have ⟨hxF, hxN⟩ := (XBOOLE_0.def5 _ _ x).mp hx
    have hpair : TARSKI.pair x (FUNCT_1.apply F x) ∈ F := (FUNCT_1.th1 hF.2).mpr ⟨hxF, rfl⟩
    refine (RELAT_1.dom_iff _ x).mpr ⟨FUNCT_1.apply F x, (XBOOLE_0.def5 _ _ _).mpr ⟨hpair, fun hmem => ?_⟩⟩
    rw [dotArrow_eq_singleton_pair] at hmem
    have heq := (TARSKI.def1 _ _).mp hmem
    have hxL : x = LastLoc F := (XTUPLE_0.th1 heq).1
    exact hxN ((TARSKI.def1 _ _).mpr hxL)

/-- `VALUED_1:37` (`Th37`) — `dom F = dom (CutLastLoc F) ∪ {LastLoc F}`. -/
theorem th37 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    RELAT_1.dom F = RELAT_1.dom (CutLastLoc F) ∪ TARSKI.singleton (LastLoc F) := by
  have hL : LastLoc F ∈ RELAT_1.dom F := th30 hF hne hdom hfin
  rw [th36 hF hne hdom hfin]
  apply eq_of_sub
  · intro x hx
    by_cases hxL : x = LastLoc F
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 _ _).mpr hxL))
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def5 _ _ x).mpr ⟨hx, fun hs => hxL ((TARSKI.def1 _ _).mp hs)⟩))
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact ((XBOOLE_0.def5 _ _ x).mp h1).1
    · rw [(TARSKI.def1 _ _).mp h2]; exact hL

/-- `VALUED_1:38` (`Th38`) — `card (CutLastLoc F) = card F - 1`. -/
theorem th38 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F) :
    CARD_1.card (CutLastLoc F) = CARD_1.card F -ᶜ FUNCT_3.one := by
  have hL : LastLoc F ∈ RELAT_1.dom F := th30 hF hne hdom hfin
  have hpair : TARSKI.pair (LastLoc F) (FUNCT_1.apply F (LastLoc F)) ∈ F :=
    (FUNCT_1.th1 hF.2).mpr ⟨hL, rfl⟩
  have hsub : TARSKI.singleton (TARSKI.pair (LastLoc F) (FUNCT_1.apply F (LastLoc F))) ⊆ F :=
    fun z hz => (TARSKI.def1 _ _).mp hz ▸ hpair
  have hcard1 : CARD_1.card (TARSKI.singleton (TARSKI.pair (LastLoc F) (FUNCT_1.apply F (LastLoc F)))) = FUNCT_3.one := by
    rw [CARD_1.th30, one_eq_succ_zero]; rfl
  rw [CutLastLoc, dotArrow_eq_singleton_pair, CARD_2.th44 hfin (FINSET_1.singleton_isFinite _) hsub, hcard1]

/-- `VALUED_1` cluster: `CutLastLoc F` is `X`-valued if `F` is `X`-valued. -/
theorem CutLastLoc_isXvalued {F X : TarskiSet.{u}} (h : RELAT_1.rng F ⊆ X) :
    RELAT_1.rng (CutLastLoc F) ⊆ X := by
  unfold CutLastLoc
  exact XBOOLE_1.th1 (RELAT_1.th11 XBOOLE_1.th36).2 h

/-- `VALUED_1` cluster: `CutLastLoc F` is empty when `card F = 1`. -/
theorem CutLastLoc_empty_of_card_one {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hne : F ≠ ∅)
    (hdom : RELAT_1.dom F ⊆ NUMBERS.NAT) (hfin : FINSET_1.isFinite F)
    (hcard : CARD_1.card F = FUNCT_3.one) :
    CutLastLoc F = ∅ := by
  have h0 : CARD_1.card (CutLastLoc F) = ∅ := by
    rw [th38 hF hne hdom hfin, hcard, XCMPLX_1.th14 one_isComplex]
  have heq : TARSKI.are_equipotent (CutLastLoc F) ∅ :=
    (CARD_1.th5 _ _).mpr (h0.trans CARD_1.th27.symm)
  obtain ⟨g, hg, _, hdomg, hrngg⟩ := (WELLORD2.are_equipotent_fun _ _).mp heq
  exact Classical.byContradiction fun hne => by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    exact (XBOOLE_0.empty_iff (FUNCT_1.apply g x)).mp (hrngg ▸ apply_mem_rng hg (hdomg.symm ▸ hx))

end VALUED_1
