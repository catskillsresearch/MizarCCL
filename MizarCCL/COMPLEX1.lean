/-
Copyright (c) 2026 Catskills Research. All rights reserved.
Released under the GNU General Public License, version 3, as described in the file LICENSE.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_4
public import MizarCCL.CARD_1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.REAL_1
public import MizarCCL.SQUARE_1
public import MizarCCL.MEMBERED

/-!
# COMPLEX1 — The Complex Numbers

Lean 4 translation of `vendor/mml/complex1.miz` (index 61 of 368).

Translates all 80 theorems (`th1`–`th80`, 0 canceled), all definitions and
redefinitions (`Re`, `Im`, `one_r` = `1r`, `conj` = `z*'`, `cabs` = `|.z.|`,
`abs` synonym, and algebraic redefinitions `def3`–`def10`), all local lemmas
(`lm1`–`lm26`), and all cluster registrations.
-/

@[expose] public section

namespace COMPLEX1

open XCMPLX_0 (isComplex)
open XREAL_0 (isReal)
open SQUARE_1 (sq sqrt)

-- Local notation matching XCMPLX_0 / XXREAL_0
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local postfix:100 "⁻¹ᶜ" => XCMPLX_0.inv
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem real_isComplex {x : TarskiSet.{u}} (hx : isReal x) : isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem zero_isReal : isReal (∅ : TarskiSet.{u}) := ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1
private theorem one_isReal : isReal (FUNCT_3.one : TarskiSet.{u}) := ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2
private theorem two_isReal : isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural ARYTM_3.lm2))

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem two_eq_upair : (NUMBERS.two : TarskiSet.{u}) = TARSKI.upair ∅ FUNCT_3.one := by
  apply TARSKI.th1; intro x
  rw [TARSKI.def2]
  change x ∈ ORDINAL1.succ FUNCT_3.one ↔ _
  rw [ORDINAL1.th8, ORDINAL3.th15, TARSKI.def1]

private theorem two_ne_zero : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := by
  intro h; have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ XCMPLX_1.two := ORDINAL1.th6 FUNCT_3.one
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1
private theorem zero_isComplex : isComplex (∅ : TarskiSet.{u}) := real_isComplex zero_isReal
private theorem one_isComplex : isComplex (FUNCT_3.one : TarskiSet.{u}) := real_isComplex one_isReal

private theorem add_zero {a : TarskiSet.{u}} (ha : isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add {a : TarskiSet.{u}} (ha : isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha, add_zero ha]

private theorem neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]

private theorem sub_self {a : TarskiSet.{u}} (ha : isComplex a) : a -ᶜ a = ∅ :=
  XCMPLX_0.def6 ha

private theorem sub_zero {a : TarskiSet.{u}} (ha : isComplex a) : a -ᶜ ∅ = a := by
  change a +ᶜ (-ᶜ ∅) = a; rw [neg_zero, add_zero ha]

private theorem zero_sub {a : TarskiSet.{u}} (ha : isComplex a) : ∅ -ᶜ a = -ᶜ a := by
  change ∅ +ᶜ (-ᶜ a) = -ᶜ a; exact zero_add (XCMPLX_0.neg_isComplex ha)

private theorem mul_one {a : TarskiSet.{u}} (ha : isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl,
      ARYTM_0.th12 hs zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.th19 hs one_isReal rfl,
      ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]

private theorem one_mul {a : TarskiSet.{u}} (ha : isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha, mul_one ha]

private theorem mul_zero {a : TarskiSet.{u}} (ha : isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th12 hr zero_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_isReal zero_isReal rfl]

private theorem zero_mul {a : TarskiSet.{u}} (ha : isComplex a) : ∅ *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex ha, mul_zero ha]

private theorem div_zero {a : TarskiSet.{u}} (ha : isComplex a) : a /ᶜ ∅ = ∅ := by
  change a *ᶜ (∅⁻¹ᶜ) = ∅; rw [XCMPLX_0.inv_zero, mul_zero ha]

private theorem zero_div {a : TarskiSet.{u}} (ha : isComplex a) : ∅ /ᶜ a = ∅ := by
  change ∅ *ᶜ (a⁻¹ᶜ) = ∅; exact zero_mul (XCMPLX_0.inv_isComplex ha)

private theorem one_div {a : TarskiSet.{u}} (ha : isComplex a) : FUNCT_3.one /ᶜ a = a⁻¹ᶜ := by
  change FUNCT_3.one *ᶜ (a⁻¹ᶜ) = a⁻¹ᶜ; exact one_mul (XCMPLX_0.inv_isComplex ha)

private theorem mul_neg {a b : TarskiSet.{u}} (ha : isComplex a) (hb : isComplex b) :
    a *ᶜ (-ᶜ b) = -ᶜ (a *ᶜ b) :=
  (XCMPLX_1.th175 ha hb).symm.trans (XCMPLX_1.th174 ha hb)

private theorem div_self_mul {a : TarskiSet.{u}} (ha : isComplex a) (ha0 : a ≠ ∅) :
    a /ᶜ (a *ᶜ a) = a⁻¹ᶜ := by
  have h := XCMPLX_1.th91 one_isComplex ha ha ha0
  rw [one_mul ha, one_div ha] at h
  exact h.symm

private theorem sub_neg {a b : TarskiSet.{u}} (_ha : isComplex a) (hb : isComplex b) :
    a -ᶜ (-ᶜ b) = a +ᶜ b := by
  change a +ᶜ (-ᶜ (-ᶜ b)) = a +ᶜ b; rw [XCMPLX_0.neg_involutive hb]

private theorem two_mul_eq {a : TarskiSet.{u}} (ha : isComplex a) :
    XCMPLX_1.two *ᶜ a = a +ᶜ a := by
  have h2 : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
    have h1 := one_isReal
    have h1p : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
    have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp ARYTM_3.lm2
    rw [XCMPLX_0.add_real h1 h1, ARYTM_0.add_pos_pos h1p h1p,
        ARYTM_2.lm47 (ARYTM_2.lm5 _ h1w) (ARYTM_2.lm5 _ h1w),
        ← ARYTM_2.lm45 h1w h1w]
    have hadd : ORDINAL2.ordinalAdd (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one = ORDINAL1.succ FUNCT_3.one := by
      have h1s : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := NUMBERS.lm2
      have hstep := ORDINAL2.th28 (ORDINAL1.natural_isOrdinal ARYTM_3.lm2)
                                  (ORDINAL1.natural_isOrdinal ORDINAL1.empty_isNatural)
      rw [ORDINAL2.th27 (ORDINAL1.natural_isOrdinal ARYTM_3.lm2), ← h1s] at hstep
      exact hstep
    exact hadd.symm
  rw [h2, XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex one_isComplex one_isComplex) ha, XCMPLX_1.th8 ha one_isComplex one_isComplex, mul_one ha]

private theorem add_real_zero_left {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) :
    ARYTM_0.add ∅ a = a := by
  rw [ARYTM_0.add_comm zero_isReal ha]; exact ARYTM_0.th11 ha zero_isReal rfl

private theorem add_real_zero_right {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) :
    ARYTM_0.add a ∅ = a := ARYTM_0.th11 ha zero_isReal rfl

private theorem mul_real_zero_left {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) :
    ARYTM_0.mul ∅ a = ∅ := by
  rw [ARYTM_0.mul_comm zero_isReal ha]; exact ARYTM_0.th12 ha zero_isReal rfl

private theorem mul_real_zero_right {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) :
    ARYTM_0.mul a ∅ = ∅ := ARYTM_0.th12 ha zero_isReal rfl


/-! ## Auxiliary theorems (`Th1`, `Lm1`) -/

/-- `COMPLEX1:Lm1` — `0 ≤ a^2 + b^2`. -/
theorem lm1 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    (∅ : TarskiSet.{u}) ≤ᵉ (sq a +ᶜ sq b) := by
  have ha2 : (∅ : TarskiSet.{u}) ≤ᵉ sq a := XREAL_1.th63 ha
  have hb2 : (∅ : TarskiSet.{u}) ≤ᵉ sq b := XREAL_1.th63 hb
  have h := XREAL_1.th7 zero_isReal (SQUARE_1.sq_isReal ha) zero_isReal (SQUARE_1.sq_isReal hb) ha2 hb2
  rw [zero_add (real_isComplex zero_isReal)] at h
  exact h

/-- `COMPLEX1:1` — `a^2 + b^2 = 0 → a = 0`. -/
theorem th1 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b)
    (h : sq a +ᶜ sq b = ∅) : a = ∅ := by
  have ha2 : (∅ : TarskiSet.{u}) ≤ᵉ sq a := XREAL_1.th63 ha
  have hb2 : (∅ : TarskiSet.{u}) ≤ᵉ sq b := XREAL_1.th63 hb
  have hle : sq a ≤ᵉ (∅ : TarskiSet.{u}) := by
    have h1 := XREAL_1.th31 (SQUARE_1.sq_isReal hb) (SQUARE_1.sq_isReal ha) hb2
    rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal hb)) (real_isComplex (SQUARE_1.sq_isReal ha)), h] at h1
    exact h1
  have hsq0 : sq a = ∅ := XXREAL_0.th1 (XREAL_0.real_isExtReal (SQUARE_1.sq_isReal ha)) (XREAL_0.real_isExtReal zero_isReal) hle ha2
  exact XCMPLX_1.th6 (real_isComplex ha) (real_isComplex ha) hsq0 |>.elim id id

theorem sq_add_sq_eq_zero_iff {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    sq a +ᶜ sq b = ∅ ↔ a = ∅ ∧ b = ∅ := by
  constructor
  · intro h
    refine ⟨th1 ha hb h, th1 hb ha ?_⟩
    rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal hb))
          (real_isComplex (SQUARE_1.sq_isReal ha))]
    exact h
  · rintro ⟨rfl, rfl⟩
    change (∅ *ᶜ ∅) +ᶜ (∅ *ᶜ ∅) = ∅
    rw [zero_mul (real_isComplex zero_isReal),
        zero_add (real_isComplex zero_isReal)]

/-! ## Real and imaginary parts (`Def1`–`Def2`, registrations, `Th2`–`Th3`) -/

/-- `COMPLEX1:def 1` — real part `Re z`. -/
noncomputable def Re (z : TarskiSet.{u}) : TarskiSet.{u} :=
  XCMPLX_0.re z

/-- `COMPLEX1:def 2` — imaginary part `Im z`. -/
noncomputable def Im (z : TarskiSet.{u}) : TarskiSet.{u} :=
  XCMPLX_0.im z

theorem Re_of_real {a : TarskiSet.{u}} (ha : isReal a) : Re a = a :=
  XCMPLX_0.re_of_real ha

theorem Im_of_real {a : TarskiSet.{u}} (ha : isReal a) : Im a = ∅ :=
  XCMPLX_0.im_of_real ha

/-- Helper: `(0,1) --> (a,b)` is a function from `2` to `REAL`. -/
private theorem pairMapsTo_isFunctionOf_two_REAL {a b : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.REAL) (hb : b ∈ NUMBERS.REAL) :
    FUNCT_2.isFunctionOf (FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b) NUMBERS.two NUMBERS.REAL := by
  rw [two_eq_upair]; exact FUNCT_4.pairMapsTo_isFunctionOf ha hb

/-- `COMPLEX1:def 1` characterization. -/
theorem def1 {z : TarskiSet.{u}} (hz : isComplex z) :
    (z ∈ NUMBERS.REAL → Re z = z) ∧
    (z ∉ NUMBERS.REAL → ∃ f : TarskiSet.{u},
      FUNCT_2.isFunctionOf f NUMBERS.two NUMBERS.REAL ∧ z = f ∧ Re z = FUNCT_1.apply f ∅) := by
  refine ⟨fun hr => Re_of_real hr, fun hnr => ?_⟩
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
  have hs0 : s ≠ ∅ := by
    intro h0; subst h0
    have hmr : ARYTM_0.mkComplex r ∅ = r := (ARYTM_0.def5 r ∅).1 rfl; exact hnr (hmr.symm ▸ hr)
  have heq : ARYTM_0.mkComplex r s = FUNCT_4.pairMapsTo ∅ FUNCT_3.one r s :=
    (ARYTM_0.def5 r s).2 hs0
  refine ⟨ARYTM_0.mkComplex r s, heq ▸ pairMapsTo_isFunctionOf_two_REAL hr hs, rfl, ?_⟩
  rw [Re, XCMPLX_0.re_mkComplex hr hs, heq,
      (FUNCT_4.th63 ∅ FUNCT_3.one r s).1 zero_ne_one]

/-- `COMPLEX1:def 2` characterization. -/
theorem def2 {z : TarskiSet.{u}} (hz : isComplex z) :
    (z ∈ NUMBERS.REAL → Im z = ∅) ∧
    (z ∉ NUMBERS.REAL → ∃ f : TarskiSet.{u},
      FUNCT_2.isFunctionOf f NUMBERS.two NUMBERS.REAL ∧ z = f ∧ Im z = FUNCT_1.apply f FUNCT_3.one) := by
  refine ⟨fun hr => Im_of_real hr, fun hnr => ?_⟩
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
  have hs0 : s ≠ ∅ := by
    intro h0; subst h0
    have hmr : ARYTM_0.mkComplex r ∅ = r := (ARYTM_0.def5 r ∅).1 rfl; exact hnr (hmr.symm ▸ hr)
  have heq : ARYTM_0.mkComplex r s = FUNCT_4.pairMapsTo ∅ FUNCT_3.one r s :=
    (ARYTM_0.def5 r s).2 hs0
  refine ⟨ARYTM_0.mkComplex r s, heq ▸ pairMapsTo_isFunctionOf_two_REAL hr hs, rfl, ?_⟩
  rw [Im, XCMPLX_0.im_mkComplex hr hs, heq, (FUNCT_4.th63 ∅ FUNCT_3.one r s).2]

/-- Registration: `Re z -> real` and `Re z -> Real`. -/
theorem Re_isReal {z : TarskiSet.{u}} (hz : isComplex z) : isReal (Re z) :=
  XCMPLX_0.re_mem_REAL hz

theorem Re_mem_REAL {z : TarskiSet.{u}} (hz : isComplex z) : Re z ∈ NUMBERS.REAL :=
  XCMPLX_0.re_mem_REAL hz

/-- Registration: `Im z -> real` and `Im z -> Real`. -/
theorem Im_isReal {z : TarskiSet.{u}} (hz : isComplex z) : isReal (Im z) :=
  XCMPLX_0.im_mem_REAL hz

theorem Im_mem_REAL {z : TarskiSet.{u}} (hz : isComplex z) : Im z ∈ NUMBERS.REAL :=
  XCMPLX_0.im_mem_REAL hz

/-- `COMPLEX1:2` — every function `f : 2 → REAL` equals `(0,1) --> (a,b)` for some `a, b ∈ REAL`. -/
theorem th2 {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f NUMBERS.two NUMBERS.REAL) :
    ∃ a b : TarskiSet.{u}, a ∈ NUMBERS.REAL ∧ b ∈ NUMBERS.REAL ∧
      f = FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b := by
  have hRne : NUMBERS.REAL ≠ (∅ : TarskiSet.{u}) := fun h =>
    (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isReal)
  have hdom : RELAT_1.dom f = NUMBERS.two := FUNCT_2.functionOf_dom_eq hf hRne
  have hrng : RELAT_1.rng f ⊆ NUMBERS.REAL := FUNCT_2.functionOf_rng_sub hf
  have h0_mem : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [hdom, two_eq_upair]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h1_mem : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [hdom, two_eq_upair]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have ha : FUNCT_1.apply f ∅ ∈ NUMBERS.REAL :=
    hrng _ ((FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hf).2).mpr ⟨∅, h0_mem, rfl⟩)
  have hb : FUNCT_1.apply f FUNCT_3.one ∈ NUMBERS.REAL :=
    hrng _ ((FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hf).2).mpr ⟨FUNCT_3.one, h1_mem, rfl⟩)
  refine ⟨FUNCT_1.apply f ∅, FUNCT_1.apply f FUNCT_3.one, ha, hb, ?_⟩
  apply FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hf)
    (FUNCT_4.pairMapsTo_isFunction ∅ FUNCT_3.one _ _)
  · rw [hdom, two_eq_upair, (FUNCT_4.th62 ∅ FUNCT_3.one (FUNCT_1.apply f ∅) (FUNCT_1.apply f FUNCT_3.one)).1]
  · intro x hx
    rw [hdom, two_eq_upair] at hx
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · exact ((FUNCT_4.th63 ∅ FUNCT_3.one _ _).1 zero_ne_one).symm
    · exact (FUNCT_4.th63 ∅ FUNCT_3.one _ _).2.symm

/-- `COMPLEX1:Lm2` — `Re [*a, b*] = a ∧ Im [*a, b*] = b`. -/
theorem lm2 {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) (hb : b ∈ NUMBERS.REAL) :
    Re (ARYTM_0.mkComplex a b) = a ∧ Im (ARYTM_0.mkComplex a b) = b :=
  ⟨XCMPLX_0.re_mkComplex ha hb, XCMPLX_0.im_mkComplex ha hb⟩

/-- `COMPLEX1:Lm3` — `[*Re z, Im z*] = z`. -/
theorem lm3 {z : TarskiSet.{u}} (hz : isComplex z) :
    ARYTM_0.mkComplex (Re z) (Im z) = z :=
  XCMPLX_0.mkComplex_re_im hz

/-- `COMPLEX1:3` — `Re z1 = Re z2 ∧ Im z1 = Im z2 → z1 = z2`. -/
theorem th3 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2)
    (hre : Re z1 = Re z2) (him : Im z1 = Im z2) : z1 = z2 := by
  rw [← lm3 hz1, ← lm3 hz2, hre, him]

/-- `COMPLEX1:def 3` — equality redefinition for complex numbers. -/
theorem def3 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 = z2 ↔ Re z1 = Re z2 ∧ Im z1 = Im z2 :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => th3 hz1 hz2 h1 h2⟩

/-- `COMPLEX1:def 4` — `1r = 1` as an element of `COMPLEX`. -/
noncomputable def one_r : TarskiSet.{u} := FUNCT_3.one

theorem def4 : (one_r : TarskiSet.{u}) = FUNCT_3.one := rfl

theorem one_r_mem_COMPLEX : (one_r : TarskiSet.{u}) ∈ NUMBERS.COMPLEX :=
  real_isComplex one_isReal

theorem i_mem_COMPLEX : (XCMPLX_0.i : TarskiSet.{u}) ∈ NUMBERS.COMPLEX :=
  XCMPLX_0.i_isComplex

/-- `COMPLEX1:Lm4` — `0 = [*0, 0*]`. -/
theorem lm4 : (∅ : TarskiSet.{u}) = ARYTM_0.mkComplex ∅ ∅ := XCMPLX_0.lm1

/-- `COMPLEX1:Lm5` — `1r = [*1, 0*]`. -/
theorem lm5 : (one_r : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
  ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm

/-- `COMPLEX1:4` — `Re 0 = 0 ∧ Im 0 = 0`. -/
theorem th4 : Re (∅ : TarskiSet.{u}) = ∅ ∧ Im (∅ : TarskiSet.{u}) = ∅ :=
  ⟨Re_of_real zero_isReal, Im_of_real zero_isReal⟩

/-- `COMPLEX1:5` — `z = 0 ↔ (Re z)^2 + (Im z)^2 = 0`. -/
theorem th5 {z : TarskiSet.{u}} (hz : isComplex z) :
    z = ∅ ↔ sq (Re z) +ᶜ sq (Im z) = ∅ := by
  rw [def3 hz (real_isComplex zero_isReal), th4.1, th4.2,
      sq_add_sq_eq_zero_iff (Re_isReal hz) (Im_isReal hz)]

/-- `COMPLEX1:6` — `Re 1r = 1 ∧ Im 1r = 0`. -/
theorem th6 : Re (one_r : TarskiSet.{u}) = FUNCT_3.one ∧ Im (one_r : TarskiSet.{u}) = ∅ :=
  ⟨Re_of_real one_isReal, Im_of_real one_isReal⟩

/-- `COMPLEX1:Lm6` — `<i> = [*0, 1*]`. -/
theorem lm6 : (XCMPLX_0.i : TarskiSet.{u}) = ARYTM_0.mkComplex ∅ FUNCT_3.one :=
  ((ARYTM_0.def5 ∅ FUNCT_3.one).2 zero_ne_one.symm).symm

/-- `COMPLEX1:7` — `Re <i> = 0 ∧ Im <i> = 1`. -/
theorem th7 : Re (XCMPLX_0.i : TarskiSet.{u}) = ∅ ∧ Im (XCMPLX_0.i : TarskiSet.{u}) = FUNCT_3.one := by
  rw [lm6]; exact lm2 zero_isReal one_isReal

/-! ## Arithmetic of Re and Im (`Lm7`–`Lm21`, `Def5`–`Def10`, `Th8`–`Th26`) -/

/-- `COMPLEX1:Lm7` — `x ∈ REAL ∧ x = [*x1, x2*] → x2 = 0 ∧ x = x1`. -/
theorem lm7 {x x1 x2 : TarskiSet.{u}} (hx : isReal x)
    (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (heq : x = ARYTM_0.mkComplex x1 x2) : x2 = ∅ ∧ x = x1 := by
  have ⟨hre, him⟩ := lm2 hx1 hx2
  rw [← heq, Re_of_real hx] at hre; rw [← heq, Im_of_real hx] at him
  exact ⟨him.symm, hre⟩

/-- `COMPLEX1:Lm8` — `ARYTM_0.add` agrees with `XCMPLX_0.add` on `REAL`. -/
theorem lm8 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    ARYTM_0.add x y = x +ᶜ y := (XCMPLX_0.add_real hx hy).symm

/-- `COMPLEX1:Lm9` — `ARYTM_0.opp` agrees with `XCMPLX_0.neg` on `REAL`. -/
theorem lm9 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    ARYTM_0.opp x = -ᶜ x := (XCMPLX_0.neg_real hx).symm

/-- `COMPLEX1:Lm10` — `ARYTM_0.mul` agrees with `XCMPLX_0.mul` on `REAL`. -/
theorem lm10 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    ARYTM_0.mul x y = x *ᶜ y := (XCMPLX_0.mul_real hx hy).symm

/-- `COMPLEX1:Lm11` & `Lm12` & `Lm18` & `Th8` — `Re(z1+z2) = Re z1 + Re z2 ∧ Im(z1+z2) = Im z1 + Im z2`. -/
theorem th8 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    Re (z1 +ᶜ z2) = Re z1 +ᶜ Re z2 ∧ Im (z1 +ᶜ z2) = Im z1 +ᶜ Im z2 := by
  have hr1 := Re_mem_REAL hz1; have hi1 := Im_mem_REAL hz1
  have hr2 := Re_mem_REAL hz2; have hi2 := Im_mem_REAL hz2
  have hadd : z1 +ᶜ z2 = ARYTM_0.mkComplex (ARYTM_0.add (Re z1) (Re z2)) (ARYTM_0.add (Im z1) (Im z2)) := rfl
  rw [hadd]
  have ⟨hre, him⟩ := lm2 (ARYTM_0.add_mem_REAL hr1 hr2) (ARYTM_0.add_mem_REAL hi1 hi2)
  exact ⟨hre.trans (lm8 hr1 hr2), him.trans (lm8 hi1 hi2)⟩

theorem lm11 {x y z : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) (h : z = x +ᶜ y) :
    Re z = Re x +ᶜ Re y := h ▸ (th8 hx hy).1

theorem lm12 {x y z : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) (h : z = x +ᶜ y) :
    Im z = Im x +ᶜ Im y := h ▸ (th8 hx hy).2

/-- `COMPLEX1:Lm15` — `z1 + z2 = [*Re z1 + Re z2, Im z1 + Im z2*]`. -/
theorem lm15 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 +ᶜ z2 = ARYTM_0.mkComplex (Re z1 +ᶜ Re z2) (Im z1 +ᶜ Im z2) := by
  rw [← lm3 (XCMPLX_0.add_isComplex hz1 hz2), (th8 hz1 hz2).1, (th8 hz1 hz2).2]

/-- `COMPLEX1:9` (and `Lm13`, `Lm14`, `Lm17`) — `Re(z1*z2)` and `Im(z1*z2)`. -/
theorem th9 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    Re (z1 *ᶜ z2) = (Re z1 *ᶜ Re z2) -ᶜ (Im z1 *ᶜ Im z2) ∧
    Im (z1 *ᶜ z2) = (Re z1 *ᶜ Im z2) +ᶜ (Re z2 *ᶜ Im z1) := by
  have hr1 := Re_mem_REAL hz1; have hi1 := Im_mem_REAL hz1
  have hr2 := Re_mem_REAL hz2; have hi2 := Im_mem_REAL hz2
  have hmul := XCMPLX_0.mul_mkComplex hr1 hi1 hr2 hi2
  rw [lm3 hz1, lm3 hz2] at hmul
  rw [hmul]
  have ⟨hre, him⟩ := lm2
    (ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL hr1 hr2) (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hi1 hi2)))
    (ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL hr1 hi2) (ARYTM_0.mul_mem_REAL hi1 hr2))
  refine ⟨hre.trans ?_, him.trans ?_⟩
  · rw [lm8 (ARYTM_0.mul_mem_REAL hr1 hr2) (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hi1 hi2)),
        lm9 (ARYTM_0.mul_mem_REAL hi1 hi2), lm10 hr1 hr2, lm10 hi1 hi2]; rfl
  · rw [lm8 (ARYTM_0.mul_mem_REAL hr1 hi2) (ARYTM_0.mul_mem_REAL hi1 hr2),
        lm10 hr1 hi2, lm10 hi1 hr2,
        XCMPLX_0.mul_comm (real_isComplex hi1) (real_isComplex hr2)]

theorem lm13 {x y z : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) (h : z = x *ᶜ y) :
    Re z = (Re x *ᶜ Re y) -ᶜ (Im x *ᶜ Im y) := h ▸ (th9 hx hy).1

theorem lm14 {x y z : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) (h : z = x *ᶜ y) :
    Im z = (Re x *ᶜ Im y) +ᶜ (Re y *ᶜ Im x) := h ▸ (th9 hx hy).2

/-- `COMPLEX1:Lm16` — `z1 * z2 = [*Re z1 * Re z2 - Im z1 * Im z2, Re z1 * Im z2 + Re z2 * Im z1*]`. -/
theorem lm16 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 *ᶜ z2 = ARYTM_0.mkComplex ((Re z1 *ᶜ Re z2) -ᶜ (Im z1 *ᶜ Im z2))
      ((Re z1 *ᶜ Im z2) +ᶜ (Re z2 *ᶜ Im z1)) := by
  rw [← lm3 (XCMPLX_0.mul_isComplex hz1 hz2), (th9 hz1 hz2).1, (th9 hz1 hz2).2]

/-- `COMPLEX1:10` (and `Lm19`) — `Re (a * <i>) = 0`. -/
theorem th10 {a : TarskiSet.{u}} (ha : isReal a) :
    Re (a *ᶜ XCMPLX_0.i) = ∅ := by
  rw [(th9 (real_isComplex ha) i_mem_COMPLEX).1,
      Re_of_real ha, Im_of_real ha, th7.1, th7.2,
      mul_zero (real_isComplex ha),
      zero_mul (real_isComplex one_isReal),
      sub_self (real_isComplex zero_isReal)]

/-- `COMPLEX1:11` (and `Lm20`) — `Im (a * <i>) = a`. -/
theorem th11 {a : TarskiSet.{u}} (ha : isReal a) :
    Im (a *ᶜ XCMPLX_0.i) = a := by
  rw [(th9 (real_isComplex ha) i_mem_COMPLEX).2,
      Re_of_real ha, Im_of_real ha, th7.1, th7.2,
      mul_one (real_isComplex ha),
      zero_mul (real_isComplex zero_isReal),
      add_zero (real_isComplex ha)]

/-- `COMPLEX1:Lm21` — `[*x, y*] = x + y * <i>`. -/
theorem lm21 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    ARYTM_0.mkComplex x y = x +ᶜ (y *ᶜ XCMPLX_0.i) := by
  have h1 : isComplex (ARYTM_0.mkComplex x y) := ARYTM_0.mkComplex_mem_COMPLEX hx hy
  have h2 : isComplex (x +ᶜ (y *ᶜ XCMPLX_0.i)) :=
    XCMPLX_0.add_isComplex (real_isComplex hx) (XCMPLX_0.mul_isComplex (real_isComplex hy) i_mem_COMPLEX)
  apply th3 h1 h2
  · rw [(lm2 hx hy).1, (th8 (real_isComplex hx) (XCMPLX_0.mul_isComplex (real_isComplex hy) i_mem_COMPLEX)).1,
        Re_of_real hx, th10 hy, add_zero (real_isComplex hx)]
  · rw [(lm2 hx hy).2, (th8 (real_isComplex hx) (XCMPLX_0.mul_isComplex (real_isComplex hy) i_mem_COMPLEX)).2,
        Im_of_real hx, th11 hy, zero_add (real_isComplex hy)]

/-- `COMPLEX1:12` — `Re(a + b * <i>) = a ∧ Im(a + b * <i>) = b`. -/
theorem th12 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    Re (a +ᶜ (b *ᶜ XCMPLX_0.i)) = a ∧ Im (a +ᶜ (b *ᶜ XCMPLX_0.i)) = b := by
  rw [← lm21 ha hb]; exact lm2 ha hb

/-- `COMPLEX1:13` — `Re z + (Im z) * <i> = z`. -/
theorem th13 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re z +ᶜ (Im z *ᶜ XCMPLX_0.i) = z := by
  rw [← lm21 (Re_mem_REAL hz) (Im_mem_REAL hz), lm3 hz]

/-- `COMPLEX1:def 5` — addition redefinition `z1 + z2 = (Re z1 + Re z2) + (Im z1 + Im z2) * <i>`. -/
theorem def5 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 +ᶜ z2 = (Re z1 +ᶜ Re z2) +ᶜ ((Im z1 +ᶜ Im z2) *ᶜ XCMPLX_0.i) := by
  rw [← lm21 (XREAL_0.add_isReal (Re_isReal hz1) (Re_isReal hz2))
             (XREAL_0.add_isReal (Im_isReal hz1) (Im_isReal hz2)),
      ← lm15 hz1 hz2]

/-- `COMPLEX1:def 6` — multiplication redefinition. -/
theorem def6 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 *ᶜ z2 = ((Re z1 *ᶜ Re z2) -ᶜ (Im z1 *ᶜ Im z2)) +ᶜ
      (((Re z1 *ᶜ Im z2) +ᶜ (Re z2 *ᶜ Im z1)) *ᶜ XCMPLX_0.i) := by
  rw [← lm21 (XREAL_0.sub_isReal (XREAL_0.mul_isReal (Re_isReal hz1) (Re_isReal hz2))
                                 (XREAL_0.mul_isReal (Im_isReal hz1) (Im_isReal hz2)))
             (XREAL_0.add_isReal (XREAL_0.mul_isReal (Re_isReal hz1) (Im_isReal hz2))
                                 (XREAL_0.mul_isReal (Re_isReal hz2) (Im_isReal hz1))),
      ← lm16 hz1 hz2]

/-- `COMPLEX1:14` — `Im z1 = 0 ∧ Im z2 = 0 → Re(z1*z2) = Re z1 * Re z2 ∧ Im(z1*z2) = 0`. -/
theorem th14 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2)
    (hi1 : Im z1 = ∅) (hi2 : Im z2 = ∅) :
    Re (z1 *ᶜ z2) = Re z1 *ᶜ Re z2 ∧ Im (z1 *ᶜ z2) = ∅ := by
  have ⟨hre, him⟩ := th9 hz1 hz2
  rw [hi1, hi2,
      zero_mul (real_isComplex zero_isReal),
      sub_zero (real_isComplex (XREAL_0.mul_isReal (Re_isReal hz1) (Re_isReal hz2)))] at hre
  rw [hi1, hi2,
      mul_zero (real_isComplex (Re_isReal hz1)),
      mul_zero (real_isComplex (Re_isReal hz2)),
      zero_add (real_isComplex zero_isReal)] at him
  exact ⟨hre, him⟩

/-- `COMPLEX1:15` — `Re z1 = 0 ∧ Re z2 = 0 → Re(z1*z2) = -(Im z1 * Im z2) ∧ Im(z1*z2) = 0`. -/
theorem th15 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2)
    (hr1 : Re z1 = ∅) (hr2 : Re z2 = ∅) :
    Re (z1 *ᶜ z2) = -ᶜ (Im z1 *ᶜ Im z2) ∧ Im (z1 *ᶜ z2) = ∅ := by
  have ⟨hre, him⟩ := th9 hz1 hz2
  rw [hr1, hr2,
      zero_mul (real_isComplex zero_isReal),
      zero_sub (real_isComplex (XREAL_0.mul_isReal (Im_isReal hz1) (Im_isReal hz2)))] at hre
  rw [hr1, hr2,
      zero_mul (real_isComplex (Im_isReal hz2)),
      zero_mul (real_isComplex (Im_isReal hz1)),
      zero_add (real_isComplex zero_isReal)] at him
  exact ⟨hre, him⟩

/-- `COMPLEX1:16` — `Re(z*z) = (Re z)^2 - (Im z)^2 ∧ Im(z*z) = 2 * (Re z * Im z)`. -/
theorem th16 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (z *ᶜ z) = sq (Re z) -ᶜ sq (Im z) ∧ Im (z *ᶜ z) = XCMPLX_1.two *ᶜ (Re z *ᶜ Im z) := by
  have ⟨hre, him⟩ := th9 hz hz
  refine ⟨hre, ?_⟩
  rw [him, ← two_mul_eq (real_isComplex (XREAL_0.mul_isReal (Re_isReal hz) (Im_isReal hz)))]

/-- `COMPLEX1:17` — `Re(-z) = -(Re z) ∧ Im(-z) = -(Im z)`. -/
theorem th17 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (-ᶜ z) = -ᶜ (Re z) ∧ Im (-ᶜ z) = -ᶜ (Im z) := by
  have hr := Re_mem_REAL hz; have hi := Im_mem_REAL hz
  have hneg := XCMPLX_0.neg_mkComplex hr hi
  rw [lm3 hz] at hneg
  rw [hneg]
  have ⟨hre, him⟩ := lm2 (ARYTM_0.opp_mem_REAL hr) (ARYTM_0.opp_mem_REAL hi)
  exact ⟨hre.trans (lm9 hr), him.trans (lm9 hi)⟩

/-- `COMPLEX1:def 7` — negation redefinition `-z = -Re z + (-Im z) * <i>`. -/
theorem def7 {z : TarskiSet.{u}} (hz : isComplex z) :
    -ᶜ z = (-ᶜ Re z) +ᶜ ((-ᶜ Im z) *ᶜ XCMPLX_0.i) := by
  rw [← (th17 hz).1, ← (th17 hz).2, th13 (XCMPLX_0.neg_isComplex hz)]

/-- `COMPLEX1:18` — `<i> * <i> = -1r`. -/
theorem th18 : (XCMPLX_0.i : TarskiSet.{u}) *ᶜ XCMPLX_0.i = -ᶜ one_r := by
  apply th3 (XCMPLX_0.mul_isComplex i_mem_COMPLEX i_mem_COMPLEX)
            (XCMPLX_0.neg_isComplex one_r_mem_COMPLEX)
  · rw [(th15 i_mem_COMPLEX i_mem_COMPLEX th7.1 th7.1).1, th7.2,
        mul_one (real_isComplex one_isReal),
        (th17 one_r_mem_COMPLEX).1, th6.1]
  · rw [(th15 i_mem_COMPLEX i_mem_COMPLEX th7.1 th7.1).2,
        (th17 one_r_mem_COMPLEX).2, th6.2, neg_zero]

/-- `COMPLEX1:19` — `Re(z1 - z2) = Re z1 - Re z2 ∧ Im(z1 - z2) = Im z1 - Im z2`. -/
theorem th19 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    Re (z1 -ᶜ z2) = Re z1 -ᶜ Re z2 ∧ Im (z1 -ᶜ z2) = Im z1 -ᶜ Im z2 := by
  change Re (z1 +ᶜ (-ᶜ z2)) = _ ∧ Im (z1 +ᶜ (-ᶜ z2)) = _
  rw [(th8 hz1 (XCMPLX_0.neg_isComplex hz2)).1, (th8 hz1 (XCMPLX_0.neg_isComplex hz2)).2,
      (th17 hz2).1, (th17 hz2).2]
  exact ⟨rfl, rfl⟩

/-- `COMPLEX1:def 8` — subtraction redefinition. -/
theorem def8 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 -ᶜ z2 = (Re z1 -ᶜ Re z2) +ᶜ ((Im z1 -ᶜ Im z2) *ᶜ XCMPLX_0.i) := by
  rw [← (th19 hz1 hz2).1, ← (th19 hz1 hz2).2, th13 (XCMPLX_0.sub_isComplex hz1 hz2)]

/-- `COMPLEX1:def 9` — reciprocal redefinition `z" = Re z / ((Re z)^2 + (Im z)^2) + ((-Im z) / ((Re z)^2 + (Im z)^2)) * <i>`. -/
theorem def9 {z : TarskiSet.{u}} (hz : isComplex z) :
    z⁻¹ᶜ = (Re z /ᶜ (sq (Re z) +ᶜ sq (Im z))) +ᶜ
      (((-ᶜ Im z) /ᶜ (sq (Re z) +ᶜ sq (Im z))) *ᶜ XCMPLX_0.i) := by
  have hr := Re_isReal hz; have hi := Im_isReal hz
  have hrc := real_isComplex hr; have hic := real_isComplex hi
  let d := sq (Re z) +ᶜ sq (Im z)
  have hd : isReal d := XREAL_0.add_isReal (SQUARE_1.sq_isReal hr) (SQUARE_1.sq_isReal hi)
  have hdc := real_isComplex hd
  by_cases hz0 : z = ∅
  · subst hz0
    have hd0 : sq (Re (∅ : TarskiSet.{u})) +ᶜ sq (Im (∅ : TarskiSet.{u})) = ∅ := (th5 (real_isComplex zero_isReal)).mp rfl
    rw [XCMPLX_0.inv_zero, hd0, div_zero hrc,
        div_zero (XCMPLX_0.neg_isComplex hic),
        zero_mul i_mem_COMPLEX,
        zero_add (real_isComplex zero_isReal)]
  · have hd0 : d ≠ ∅ := fun h => hz0 ((th5 hz).mpr h)
    let w := (Re z /ᶜ d) +ᶜ (((-ᶜ Im z) /ᶜ d) *ᶜ XCMPLX_0.i)
    have hw : isComplex w :=
      XCMPLX_0.add_isComplex (XCMPLX_0.div_isComplex hrc hdc)
        (XCMPLX_0.mul_isComplex (XCMPLX_0.div_isComplex (XCMPLX_0.neg_isComplex hic) hdc) i_mem_COMPLEX)
    have hzw : z *ᶜ w = FUNCT_3.one := by
      have hwre := (th12 (XREAL_0.div_isReal hr hd) (XREAL_0.div_isReal (XREAL_0.neg_isReal hi) hd)).1
      have hwim := (th12 (XREAL_0.div_isReal hr hd) (XREAL_0.div_isReal (XREAL_0.neg_isReal hi) hd)).2
      apply th3 (XCMPLX_0.mul_isComplex hz hw) one_r_mem_COMPLEX
      · rw [(th9 hz hw).1, hwre, hwim, th6.1]
        rw [XCMPLX_1.th74 hrc hrc hdc,
            XCMPLX_1.th74 hic (XCMPLX_0.neg_isComplex hic) hdc,
            mul_neg hic hic,
            ← XCMPLX_1.th187 (XCMPLX_0.mul_isComplex hic hic) hdc,
            sub_neg (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hrc hrc) hdc)
                             (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hic hic) hdc),
            XCMPLX_1.th62 (XCMPLX_0.mul_isComplex hrc hrc) (XCMPLX_0.mul_isComplex hic hic) hdc]
        exact XCMPLX_1.th60 hdc hd0
      · rw [(th9 hz hw).2, hwre, hwim, th6.2]
        rw [XCMPLX_1.th74 hrc (XCMPLX_0.neg_isComplex hic) hdc,
            mul_neg hrc hic,
            ← XCMPLX_1.th187 (XCMPLX_0.mul_isComplex hrc hic) hdc,
            XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex hrc hdc) hic, XCMPLX_1.th74 hic hrc hdc, XCMPLX_0.mul_comm hic hrc,
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hrc hic) hdc))
          (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hrc hic) hdc),
        XCMPLX_0.def6 (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hrc hic) hdc)]
    exact (XCMPLX_1.th210 hw hz (by rw [XCMPLX_0.mul_comm hw hz]; exact hzw)).symm

/-- `COMPLEX1:20` — `Re(z") = Re z / ((Re z)^2 + (Im z)^2) ∧ Im(z") = (-Im z) / ((Re z)^2 + (Im z)^2)`. -/
theorem th20 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (z⁻¹ᶜ) = Re z /ᶜ (sq (Re z) +ᶜ sq (Im z)) ∧
    Im (z⁻¹ᶜ) = (-ᶜ Im z) /ᶜ (sq (Re z) +ᶜ sq (Im z)) := by
  rw [def9 hz]
  have hr := Re_isReal hz; have hi := Im_isReal hz
  have hd := XREAL_0.add_isReal (SQUARE_1.sq_isReal hr) (SQUARE_1.sq_isReal hi)
  exact th12 (XREAL_0.div_isReal hr hd) (XREAL_0.div_isReal (XREAL_0.neg_isReal hi) hd)

/-- `COMPLEX1:21` — `<i>" = -<i>`. -/
theorem th21 : (XCMPLX_0.i : TarskiSet.{u})⁻¹ᶜ = -ᶜ XCMPLX_0.i := by
  have h : (-ᶜ XCMPLX_0.i) *ᶜ XCMPLX_0.i = FUNCT_3.one := by
    rw [XCMPLX_1.th174 i_mem_COMPLEX i_mem_COMPLEX, th18,
        XCMPLX_0.neg_involutive one_r_mem_COMPLEX]; rfl
  exact (XCMPLX_1.th210 (XCMPLX_0.neg_isComplex i_mem_COMPLEX) i_mem_COMPLEX h).symm

/-- `COMPLEX1:22` — `Re z ≠ 0 ∧ Im z = 0 → Re(z") = (Re z)" ∧ Im(z") = 0`. -/
theorem th22 {z : TarskiSet.{u}} (hz : isComplex z) (hre : Re z ≠ ∅) (him : Im z = ∅) :
    Re (z⁻¹ᶜ) = (Re z)⁻¹ᶜ ∧ Im (z⁻¹ᶜ) = ∅ := by
  have hrc := real_isComplex (Re_isReal hz)
  have ⟨h1, h2⟩ := th20 hz
  have hsq0 : sq (Im z) = ∅ := by rw [him]; exact zero_mul (real_isComplex zero_isReal)
  rw [hsq0, SQUARE_1.def1, add_zero (XCMPLX_0.mul_isComplex hrc hrc)] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    change Re z /ᶜ (Re z *ᶜ Re z) = (Re z)⁻¹ᶜ
    exact div_self_mul hrc hre
  · rw [h2, him, neg_zero, zero_div (XCMPLX_0.mul_isComplex hrc hrc)]

/-- `COMPLEX1:23` — `Re z = 0 ∧ Im z ≠ 0 → Re(z") = 0 ∧ Im(z") = -(Im z)"`. -/
theorem th23 {z : TarskiSet.{u}} (hz : isComplex z) (hre : Re z = ∅) (him : Im z ≠ ∅) :
    Re (z⁻¹ᶜ) = ∅ ∧ Im (z⁻¹ᶜ) = -ᶜ ((Im z)⁻¹ᶜ) := by
  have hic := real_isComplex (Im_isReal hz)
  have ⟨h1, h2⟩ := th20 hz
  have hsq0 : sq (Re z) = ∅ := by rw [hre]; exact zero_mul (real_isComplex zero_isReal)
  rw [hsq0, SQUARE_1.def1, zero_add (XCMPLX_0.mul_isComplex hic hic)] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1, hre, zero_div (XCMPLX_0.mul_isComplex hic hic)]
  · rw [h2, ← XCMPLX_1.th187 hic (XCMPLX_0.mul_isComplex hic hic)]
    congr 1
    exact div_self_mul hic him

/-- `COMPLEX1:24` — `Re(z1 / z2)` and `Im(z1 / z2)`. -/
theorem th24 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    Re (z1 /ᶜ z2) = ((Re z1 *ᶜ Re z2) +ᶜ (Im z1 *ᶜ Im z2)) /ᶜ (sq (Re z2) +ᶜ sq (Im z2)) ∧
    Im (z1 /ᶜ z2) = ((Re z2 *ᶜ Im z1) -ᶜ (Re z1 *ᶜ Im z2)) /ᶜ (sq (Re z2) +ᶜ sq (Im z2)) := by
  have hr1 := real_isComplex (Re_isReal hz1); have hi1 := real_isComplex (Im_isReal hz1)
  have hr2 := real_isComplex (Re_isReal hz2); have hi2 := real_isComplex (Im_isReal hz2)
  let d := sq (Re z2) +ᶜ sq (Im z2)
  have hd := real_isComplex (XREAL_0.add_isReal (SQUARE_1.sq_isReal (Re_isReal hz2))
                                                (SQUARE_1.sq_isReal (Im_isReal hz2)))
  show Re (z1 *ᶜ (z2⁻¹ᶜ)) = _ ∧ Im (z1 *ᶜ (z2⁻¹ᶜ)) = _
  rw [(th9 hz1 (XCMPLX_0.inv_isComplex hz2)).1, (th9 hz1 (XCMPLX_0.inv_isComplex hz2)).2,
      (th20 hz2).1, (th20 hz2).2]
  refine ⟨?_, ?_⟩
  · rw [XCMPLX_1.th74 hr1 hr2 hd,
        XCMPLX_1.th74 hi1 (XCMPLX_0.neg_isComplex hi2) hd,
        mul_neg hi1 hi2,
        ← XCMPLX_1.th187 (XCMPLX_0.mul_isComplex hi1 hi2) hd,
        sub_neg (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hr1 hr2) hd)
                         (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hi1 hi2) hd),
        XCMPLX_1.th62 (XCMPLX_0.mul_isComplex hr1 hr2) (XCMPLX_0.mul_isComplex hi1 hi2) hd]
  · rw [XCMPLX_1.th74 hr1 (XCMPLX_0.neg_isComplex hi2) hd,
        mul_neg hr1 hi2,
        ← XCMPLX_1.th187 (XCMPLX_0.mul_isComplex hr1 hi2) hd,
        XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex hr2 hd) hi1, XCMPLX_1.th74 hi1 hr2 hd, XCMPLX_0.mul_comm hi1 hr2,
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hr1 hi2) hd))
                          (XCMPLX_0.div_isComplex (XCMPLX_0.mul_isComplex hr2 hi1) hd),
        ← XCMPLX_1.th120 (XCMPLX_0.mul_isComplex hr2 hi1) (XCMPLX_0.mul_isComplex hr1 hi2) hd]; rfl

/-- `COMPLEX1:def 10` — division redefinition. -/
theorem def10 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 /ᶜ z2 = (((Re z1 *ᶜ Re z2) +ᶜ (Im z1 *ᶜ Im z2)) /ᶜ (sq (Re z2) +ᶜ sq (Im z2))) +ᶜ
      ((((Re z2 *ᶜ Im z1) -ᶜ (Re z1 *ᶜ Im z2)) /ᶜ (sq (Re z2) +ᶜ sq (Im z2))) *ᶜ XCMPLX_0.i) := by
  rw [← (th24 hz1 hz2).1, ← (th24 hz1 hz2).2, th13 (XCMPLX_0.div_isComplex hz1 hz2)]

/-- `COMPLEX1:25` — `Im z1 = 0 ∧ Im z2 = 0 ∧ Re z2 ≠ 0 → Re(z1/z2) = Re z1 / Re z2 ∧ Im(z1/z2) = 0`. -/
theorem th25 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2)
    (hi1 : Im z1 = ∅) (hi2 : Im z2 = ∅) (hr2 : Re z2 ≠ ∅) :
    Re (z1 /ᶜ z2) = Re z1 /ᶜ Re z2 ∧ Im (z1 /ᶜ z2) = ∅ := by
  have hrc1 := real_isComplex (Re_isReal hz1); have hrc2 := real_isComplex (Re_isReal hz2)
  have ⟨h1, h2⟩ := th24 hz1 hz2
  have hsq0 : sq (Im z2) = ∅ := by rw [hi2]; exact zero_mul (real_isComplex zero_isReal)
  rw [hsq0, SQUARE_1.def1, hi1, hi2,
      zero_mul (real_isComplex zero_isReal),
      add_zero (XCMPLX_0.mul_isComplex hrc1 hrc2),
      add_zero (XCMPLX_0.mul_isComplex hrc2 hrc2)] at h1
  rw [hsq0, SQUARE_1.def1, hi1, hi2,
      mul_zero hrc2, mul_zero hrc1,
      sub_self (real_isComplex zero_isReal),
      add_zero (XCMPLX_0.mul_isComplex hrc2 hrc2),
      zero_div (XCMPLX_0.mul_isComplex hrc2 hrc2)] at h2
  refine ⟨?_, h2⟩
  rw [h1]
  exact (XCMPLX_1.th91 hrc1 hrc2 hrc2 hr2).symm

/-- `COMPLEX1:26` — `Re z1 = 0 ∧ Re z2 = 0 ∧ Im z2 ≠ 0 → Re(z1/z2) = Im z1 / Im z2 ∧ Im(z1/z2) = 0`. -/
theorem th26 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2)
    (hr1 : Re z1 = ∅) (hr2 : Re z2 = ∅) (hi2 : Im z2 ≠ ∅) :
    Re (z1 /ᶜ z2) = Im z1 /ᶜ Im z2 ∧ Im (z1 /ᶜ z2) = ∅ := by
  have hic1 := real_isComplex (Im_isReal hz1); have hic2 := real_isComplex (Im_isReal hz2)
  have ⟨h1, h2⟩ := th24 hz1 hz2
  have hsq0 : sq (Re z2) = ∅ := by rw [hr2]; exact zero_mul (real_isComplex zero_isReal)
  rw [hsq0, SQUARE_1.def1, hr1, hr2,
      zero_mul (real_isComplex zero_isReal),
      zero_add (XCMPLX_0.mul_isComplex hic1 hic2),
      zero_add (XCMPLX_0.mul_isComplex hic2 hic2)] at h1
  rw [hsq0, SQUARE_1.def1, hr1, hr2,
      zero_mul hic1, zero_mul hic2,
      sub_self (real_isComplex zero_isReal),
      zero_add (XCMPLX_0.mul_isComplex hic2 hic2),
      zero_div (XCMPLX_0.mul_isComplex hic2 hic2)] at h2
  refine ⟨?_, h2⟩
  rw [h1]
  exact (XCMPLX_1.th91 hic1 hic2 hic2 hi2).symm


/-! ## Complex conjugate (`Def11`, `Th27`–`Th42`) -/

/-- `COMPLEX1:def 11` — complex conjugate `z*' = Re z + (-Im z) * <i>`. -/
noncomputable def conj (z : TarskiSet.{u}) : TarskiSet.{u} :=
  Re z +ᶜ ((-ᶜ Im z) *ᶜ XCMPLX_0.i)

theorem def11 (z : TarskiSet.{u}) :
    conj z = Re z +ᶜ ((-ᶜ Im z) *ᶜ XCMPLX_0.i) := rfl

theorem conj_isComplex {z : TarskiSet.{u}} (hz : isComplex z) : isComplex (conj z) :=
  XCMPLX_0.add_isComplex (real_isComplex (Re_isReal hz))
    (XCMPLX_0.mul_isComplex (XCMPLX_0.neg_isComplex (real_isComplex (Im_isReal hz))) i_mem_COMPLEX)

theorem conj_mem_COMPLEX {z : TarskiSet.{u}} (hz : isComplex z) : conj z ∈ NUMBERS.COMPLEX :=
  conj_isComplex hz

/-- `COMPLEX1:27` — `Re(z*') = Re z ∧ Im(z*') = -Im z`. -/
theorem th27 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (conj z) = Re z ∧ Im (conj z) = -ᶜ Im z :=
  th12 (Re_isReal hz) (XREAL_0.neg_isReal (Im_isReal hz))

/-- Involutiveness of `conj`: `(z*')*' = z`. -/
theorem conj_involutive {z : TarskiSet.{u}} (hz : isComplex z) :
    conj (conj z) = z := by
  apply th3 (conj_isComplex (conj_isComplex hz)) hz
  · rw [(th27 (conj_isComplex hz)).1, (th27 hz).1]
  · rw [(th27 (conj_isComplex hz)).2, (th27 hz).2,
        XCMPLX_0.neg_involutive (real_isComplex (Im_isReal hz))]

/-- `COMPLEX1:28` — `0*' = 0`. -/
theorem th28 : conj (∅ : TarskiSet.{u}) = ∅ := by
  apply th3 (conj_isComplex zero_isComplex) zero_isComplex
  · rw [(th27 zero_isComplex).1, th4.1]
  · rw [(th27 zero_isComplex).2, th4.2, neg_zero]

/-- `COMPLEX1:29` — `z*' = 0 → z = 0`. -/
theorem th29 {z : TarskiSet.{u}} (hz : isComplex z) (h : conj z = ∅) : z = ∅ := by
  rw [← conj_involutive hz, h, th28]

/-- `COMPLEX1:30` — `1r*' = 1r`. -/
theorem th30 : conj (one_r : TarskiSet.{u}) = one_r := by
  apply th3 (conj_isComplex one_r_mem_COMPLEX) one_r_mem_COMPLEX
  · rw [(th27 one_r_mem_COMPLEX).1, th6.1]
  · rw [(th27 one_r_mem_COMPLEX).2, th6.2, neg_zero]

/-- `COMPLEX1:31` — `<i>*' = -<i>`. -/
theorem th31 : conj (XCMPLX_0.i : TarskiSet.{u}) = -ᶜ XCMPLX_0.i := by
  apply th3 (conj_isComplex i_mem_COMPLEX) (XCMPLX_0.neg_isComplex i_mem_COMPLEX)
  · rw [(th27 i_mem_COMPLEX).1, (th17 i_mem_COMPLEX).1, th7.1, neg_zero]
  · rw [(th27 i_mem_COMPLEX).2, (th17 i_mem_COMPLEX).2]

/-- `COMPLEX1:32` — `(z1 + z2)*' = z1*' + z2*'`. -/
theorem th32 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    conj (z1 +ᶜ z2) = conj z1 +ᶜ conj z2 := by
  apply th3 (conj_isComplex (XCMPLX_0.add_isComplex hz1 hz2))
            (XCMPLX_0.add_isComplex (conj_isComplex hz1) (conj_isComplex hz2))
  · rw [(th27 (XCMPLX_0.add_isComplex hz1 hz2)).1, (th8 hz1 hz2).1,
        (th8 (conj_isComplex hz1) (conj_isComplex hz2)).1, (th27 hz1).1, (th27 hz2).1]
  · rw [(th27 (XCMPLX_0.add_isComplex hz1 hz2)).2, (th8 hz1 hz2).2,
        (th8 (conj_isComplex hz1) (conj_isComplex hz2)).2, (th27 hz1).2, (th27 hz2).2,
        XCMPLX_1.th141 (real_isComplex (Im_isReal hz1)) (real_isComplex (Im_isReal hz2))]
    exact XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex (real_isComplex (Im_isReal hz1)))
                                                          (XCMPLX_0.neg_isComplex (real_isComplex (Im_isReal hz2))))

/-- `COMPLEX1:33` — `(-z)*' = -(z*')`. -/
theorem th33 {z : TarskiSet.{u}} (hz : isComplex z) :
    conj (-ᶜ z) = -ᶜ (conj z) := by
  apply th3 (conj_isComplex (XCMPLX_0.neg_isComplex hz))
            (XCMPLX_0.neg_isComplex (conj_isComplex hz))
  · rw [(th27 (XCMPLX_0.neg_isComplex hz)).1, (th17 hz).1,
        (th17 (conj_isComplex hz)).1, (th27 hz).1]
  · rw [(th27 (XCMPLX_0.neg_isComplex hz)).2, (th17 hz).2,
        (th17 (conj_isComplex hz)).2, (th27 hz).2]

/-- `COMPLEX1:34` — `(z1 - z2)*' = z1*' - z2*'`. -/
theorem th34 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    conj (z1 -ᶜ z2) = conj z1 -ᶜ conj z2 := by
  change conj (z1 +ᶜ (-ᶜ z2)) = conj z1 +ᶜ (-ᶜ conj z2)
  rw [th32 hz1 (XCMPLX_0.neg_isComplex hz2), th33 hz2]

/-- `COMPLEX1:35` — `(z1 * z2)*' = z1*' * z2*'`. -/
theorem th35 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    conj (z1 *ᶜ z2) = conj z1 *ᶜ conj z2 := by
  have hr1 := real_isComplex (Re_isReal hz1); have hi1 := real_isComplex (Im_isReal hz1)
  have hr2 := real_isComplex (Re_isReal hz2); have hi2 := real_isComplex (Im_isReal hz2)
  apply th3 (conj_isComplex (XCMPLX_0.mul_isComplex hz1 hz2))
            (XCMPLX_0.mul_isComplex (conj_isComplex hz1) (conj_isComplex hz2))
  · rw [(th27 (XCMPLX_0.mul_isComplex hz1 hz2)).1, (th9 hz1 hz2).1,
        (th9 (conj_isComplex hz1) (conj_isComplex hz2)).1,
        (th27 hz1).1, (th27 hz1).2, (th27 hz2).1, (th27 hz2).2,
        XCMPLX_1.th176 hi1 hi2]
  · rw [(th27 (XCMPLX_0.mul_isComplex hz1 hz2)).2, (th9 hz1 hz2).2,
        (th9 (conj_isComplex hz1) (conj_isComplex hz2)).2,
        (th27 hz1).1, (th27 hz1).2, (th27 hz2).1, (th27 hz2).2,
        mul_neg hr1 hi2, mul_neg hr2 hi1,
        XCMPLX_1.th141 (XCMPLX_0.mul_isComplex hr1 hi2) (XCMPLX_0.mul_isComplex hr2 hi1)]
    exact XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hr1 hi2))
                                                          (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hr2 hi1)))

/-- `COMPLEX1:36` — `(z")*' = (z*')" `. -/
theorem th36 {z : TarskiSet.{u}} (hz : isComplex z) :
    conj (z⁻¹ᶜ) = (conj z)⁻¹ᶜ := by
  by_cases hz0 : z = ∅
  · subst hz0; rw [XCMPLX_0.inv_zero, th28, XCMPLX_0.inv_zero]
  · have h : conj (z⁻¹ᶜ) *ᶜ conj z = FUNCT_3.one := by
      rw [← th35 (XCMPLX_0.inv_isComplex hz) hz,
          XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hz) hz,
          (XCMPLX_0.def7 hz).1 hz0]
      exact th30
    exact XCMPLX_1.th210 (conj_isComplex (XCMPLX_0.inv_isComplex hz)) (conj_isComplex hz) h

/-- `COMPLEX1:37` — `(z1 / z2)*' = (z1*') / (z2*')`. -/
theorem th37 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    conj (z1 /ᶜ z2) = conj z1 /ᶜ conj z2 := by
  change conj (z1 *ᶜ (z2⁻¹ᶜ)) = conj z1 *ᶜ ((conj z2)⁻¹ᶜ)
  rw [th35 hz1 (XCMPLX_0.inv_isComplex hz2), th36 hz2]

/-- `COMPLEX1:38` — `Im z = 0 → z*' = z`. -/
theorem th38 {z : TarskiSet.{u}} (hz : isComplex z) (him : Im z = ∅) :
    conj z = z := by
  apply th3 (conj_isComplex hz) hz
  · exact (th27 hz).1
  · rw [(th27 hz).2, him, neg_zero]

/-- `COMPLEX1:39` — `Re z = 0 → z*' = -z`. -/
theorem th39 {z : TarskiSet.{u}} (hz : isComplex z) (hre : Re z = ∅) :
    conj z = -ᶜ z := by
  apply th3 (conj_isComplex hz) (XCMPLX_0.neg_isComplex hz)
  · rw [(th27 hz).1, (th17 hz).1, hre, neg_zero]
  · rw [(th27 hz).2, (th17 hz).2]

/-- `COMPLEX1:40` — `Re(z * z*') = (Re z)^2 + (Im z)^2 ∧ Im(z * z*') = 0`. -/
theorem th40 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (z *ᶜ conj z) = sq (Re z) +ᶜ sq (Im z) ∧ Im (z *ᶜ conj z) = ∅ := by
  have hr := real_isComplex (Re_isReal hz); have hi := real_isComplex (Im_isReal hz)
  have ⟨hre, him⟩ := th9 hz (conj_isComplex hz)
  rw [(th27 hz).1, (th27 hz).2] at hre; rw [(th27 hz).1, (th27 hz).2] at him
  refine ⟨?_, ?_⟩
  · rw [hre, mul_neg hi hi, sub_neg (XCMPLX_0.mul_isComplex hr hr) (XCMPLX_0.mul_isComplex hi hi)]
    rfl
  · rw [him, mul_neg hr hi,
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hr hi)) (XCMPLX_0.mul_isComplex hr hi),
        XCMPLX_0.def6 (XCMPLX_0.mul_isComplex hr hi)]

/-- `COMPLEX1:41` — `Re(z + z*') = 2 * Re z ∧ Im(z + z*') = 0`. -/
theorem th41 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (z +ᶜ conj z) = XCMPLX_1.two *ᶜ Re z ∧ Im (z +ᶜ conj z) = ∅ := by
  have hr := real_isComplex (Re_isReal hz); have hi := real_isComplex (Im_isReal hz)
  have ⟨hre, him⟩ := th8 hz (conj_isComplex hz)
  rw [(th27 hz).1] at hre; rw [(th27 hz).2] at him
  exact ⟨hre.trans (two_mul_eq hr).symm, him.trans (XCMPLX_0.def6 hi)⟩

/-- `COMPLEX1:42` — `Re(z - z*') = 0 ∧ Im(z - z*') = 2 * Im z`. -/
theorem th42 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re (z -ᶜ conj z) = ∅ ∧ Im (z -ᶜ conj z) = XCMPLX_1.two *ᶜ Im z := by
  have hr := real_isComplex (Re_isReal hz); have hi := real_isComplex (Im_isReal hz)
  have ⟨hre, him⟩ := th19 hz (conj_isComplex hz)
  rw [(th27 hz).1] at hre; rw [(th27 hz).2] at him
  exact ⟨hre.trans (sub_self hr),
         him.trans ((sub_neg hi hi).trans (two_mul_eq hi).symm)⟩

/-! ## Complex modulus (`Def12`, registrations, `Lm22`–`Lm26`, `Th43`–`Th80`) -/

/-- `COMPLEX1:def 12` — complex modulus `|.z.| = sqrt ((Re z)^2 + (Im z)^2)`. -/
noncomputable def cabs (z : TarskiSet.{u}) : TarskiSet.{u} :=
  sqrt (sq (Re z) +ᶜ sq (Im z))

/-- Synonym `abs z` for `|.z.|`. -/
noncomputable abbrev abs (z : TarskiSet.{u}) : TarskiSet.{u} := cabs z

theorem def12 (z : TarskiSet.{u}) :
    cabs z = sqrt (sq (Re z) +ᶜ sq (Im z)) := rfl

/-- Registration: `|.z.| -> real` and `|.z.| -> Real`. -/
theorem cabs_isReal (z : TarskiSet.{u}) : isReal (cabs z) :=
  SQUARE_1.sqrt_isReal _

theorem cabs_mem_REAL (z : TarskiSet.{u}) : cabs z ∈ NUMBERS.REAL :=
  SQUARE_1.sqrt_REAL _

/-- `COMPLEX1:46` & registration: `0 ≤ |.z.|`. -/
theorem th46 {z : TarskiSet.{u}} (hz : isComplex z) :
    (∅ : TarskiSet.{u}) ≤ᵉ cabs z :=
  (SQUARE_1.def2 (XREAL_0.add_isReal (SQUARE_1.sq_isReal (Re_isReal hz))
                                     (SQUARE_1.sq_isReal (Im_isReal hz)))
                 (lm1 (Re_isReal hz) (Im_isReal hz))).1

theorem cabs_nonneg {z : TarskiSet.{u}} (hz : isComplex z) :
    (∅ : TarskiSet.{u}) ≤ᵉ cabs z := th46 hz

/-- Helper: `(|.z.|)^2 = (Re z)^2 + (Im z)^2`. -/
theorem cabs_sq {z : TarskiSet.{u}} (hz : isComplex z) :
    sq (cabs z) = sq (Re z) +ᶜ sq (Im z) :=
  (SQUARE_1.def2 (XREAL_0.add_isReal (SQUARE_1.sq_isReal (Re_isReal hz))
                                     (SQUARE_1.sq_isReal (Im_isReal hz)))
                 (lm1 (Re_isReal hz) (Im_isReal hz))).2

/-- `COMPLEX1:Lm24` & `COMPLEX1:72` — for real `a`, `sqrt (a^2) = |.a.|`. -/
theorem lm24 {a : TarskiSet.{u}} (ha : isReal a) :
    sqrt (sq a) = cabs a := by
  unfold cabs
  rw [Re_of_real ha, Im_of_real ha]
  have hsq0 : sq (∅ : TarskiSet.{u}) = ∅ := zero_mul zero_isComplex
  rw [hsq0, add_zero (real_isComplex (SQUARE_1.sq_isReal ha))]

/-- `COMPLEX1:43` — `0 ≤ a → |.a.| = a`. -/
theorem th43 {a : TarskiSet.{u}} (ha : isReal a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    cabs a = a := by
  rw [← lm24 ha]; exact SQUARE_1.th22 ha ha0

/-- Projectivity of `cabs`: `|.|.z.|.| = |.z.|`. -/
theorem cabs_projective {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (cabs z) = cabs z :=
  th43 (cabs_isReal z) (th46 hz)

/-- `COMPLEX1:44` & registration `|.0.| -> zero` — `|.0.| = 0`. -/
theorem th44 : cabs (∅ : TarskiSet.{u}) = ∅ :=
  th43 zero_isReal (XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal))

/-- `COMPLEX1:45` & registration `|.z.| -> non zero` — `|.z.| = 0 → z = 0`. -/
theorem th45 {z : TarskiSet.{u}} (hz : isComplex z) (h : cabs z = ∅) : z = ∅ := by
  have hd := XREAL_0.add_isReal (SQUARE_1.sq_isReal (Re_isReal hz)) (SQUARE_1.sq_isReal (Im_isReal hz))
  have h0 := SQUARE_1.th24 hd (lm1 (Re_isReal hz) (Im_isReal hz)) h
  exact (th5 hz).mpr h0

theorem cabs_nonzero {z : TarskiSet.{u}} (hz : isComplex z) (hz0 : z ≠ ∅) :
    cabs z ≠ ∅ := fun h => hz0 (th45 hz h)

/-- `COMPLEX1:47` — `z ≠ 0 ↔ 0 < |.z.|`. -/
theorem th47 {z : TarskiSet.{u}} (hz : isComplex z) :
    z ≠ ∅ ↔ (∅ : TarskiSet.{u}) <ᵉ cabs z :=
  ⟨fun hz0 => ⟨th46 hz, fun h => cabs_nonzero hz hz0 h.symm⟩,
   fun hlt h0 => by subst h0; exact hlt.2 th44.symm⟩

/-- `COMPLEX1:48` — `|.1r.| = 1`. -/
theorem th48 : cabs (one_r : TarskiSet.{u}) = FUNCT_3.one :=
  th43 one_isReal XREAL_0.lm8

/-- `COMPLEX1:49` — `|.<i>.| = 1`. -/
theorem th49 : cabs (XCMPLX_0.i : TarskiSet.{u}) = FUNCT_3.one := by
  unfold cabs
  rw [th7.1, th7.2]
  have h0 : sq (∅ : TarskiSet.{u}) = ∅ := zero_mul zero_isComplex
  have h1 : sq (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one := mul_one one_isComplex
  rw [h0, h1, zero_add one_isComplex, SQUARE_1.th18]

/-- `COMPLEX1:Lm22` & `COMPLEX1:52` — `|.-z.| = |.z.|`. -/
theorem lm22 {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (-ᶜ z) = cabs z := by
  unfold cabs
  rw [(th17 hz).1, (th17 hz).2,
      SQUARE_1.th3 (real_isComplex (Re_isReal hz)),
      SQUARE_1.th3 (real_isComplex (Im_isReal hz))]

theorem th52 {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (-ᶜ z) = cabs z := lm22 hz

/-- `COMPLEX1:Lm23` & `COMPLEX1:70` — `a ≤ 0 → |.a.| = -a`. -/
theorem lm23 {a : TarskiSet.{u}} (ha : isReal a) (ha0 : a ≤ᵉ (∅ : TarskiSet.{u})) :
    cabs a = -ᶜ a := by
  rw [← lm24 ha]; exact SQUARE_1.th23 ha ha0

theorem th70 {a : TarskiSet.{u}} (ha : isReal a) (ha0 : a ≤ᵉ (∅ : TarskiSet.{u})) :
    cabs a = -ᶜ a := lm23 ha ha0

/-- `COMPLEX1:50` — `Im z = 0 → |.z.| = |.Re z.|`. -/
theorem th50 {z : TarskiSet.{u}} (hz : isComplex z) (him : Im z = ∅) :
    cabs z = cabs (Re z) := by
  unfold cabs
  rw [him, Re_of_real (Re_isReal hz), Im_of_real (Re_isReal hz)]

/-- `COMPLEX1:51` — `Re z = 0 → |.z.| = |.Im z.|`. -/
theorem th51 {z : TarskiSet.{u}} (hz : isComplex z) (hre : Re z = ∅) :
    cabs z = cabs (Im z) := by
  unfold cabs
  rw [hre, Re_of_real (Im_isReal hz), Im_of_real (Im_isReal hz),
      XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal zero_isReal))
                        (real_isComplex (SQUARE_1.sq_isReal (Im_isReal hz)))]

/-- `COMPLEX1:53` — `|.z*'.| = |.z.|`. -/
theorem th53 {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (conj z) = cabs z := by
  unfold cabs
  rw [(th27 hz).1, (th27 hz).2, SQUARE_1.th3 (real_isComplex (Im_isReal hz))]

/-- `COMPLEX1:Lm25` & `COMPLEX1:76` — `-|.a.| ≤ a ∧ a ≤ |.a.|`. -/
theorem lm25 {a : TarskiSet.{u}} (ha : isReal a) :
    (-ᶜ cabs a) ≤ᵉ a ∧ a ≤ᵉ cabs a := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal ha) with ha0 | ha0
  · rw [th43 ha ha0]
    have hna : (-ᶜ a) ≤ᵉ (∅ : TarskiSet.{u}) := by
      have := (XREAL_1.th24 zero_isReal ha).mp ha0
      rw [neg_zero] at this; exact this
    exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.neg_isReal ha))
                           (XREAL_0.real_isExtReal zero_isReal)
                           (XREAL_0.real_isExtReal ha) hna ha0,
           XXREAL_0.le_refl (XREAL_0.real_isExtReal ha)⟩
  · rw [th70 ha ha0, XCMPLX_0.neg_involutive (real_isComplex ha)]
    have hna : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a) := by
      have := (XREAL_1.th24 ha zero_isReal).mp ha0
      rw [neg_zero] at this; exact this
    exact ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal ha),
           XXREAL_0.th2 (XREAL_0.real_isExtReal ha)
                           (XREAL_0.real_isExtReal zero_isReal)
                           (XREAL_0.real_isExtReal (XREAL_0.neg_isReal ha)) ha0 hna⟩

theorem th76 {a : TarskiSet.{u}} (ha : isReal a) :
    (-ᶜ cabs a) ≤ᵉ a ∧ a ≤ᵉ cabs a := lm25 ha

/-- `COMPLEX1:54` — `Re z ≤ |.z.|`. -/
theorem th54 {z : TarskiSet.{u}} (hz : isComplex z) :
    Re z ≤ᵉ cabs z := by
  have hr := Re_isReal hz; have hi := Im_isReal hz
  have h1 : sq (Re z) ≤ᵉ (sq (Re z) +ᶜ sq (Im z)) := by
    rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal hr)) (real_isComplex (SQUARE_1.sq_isReal hi))]
    exact XREAL_1.th31 (SQUARE_1.sq_isReal hi) (SQUARE_1.sq_isReal hr) (XREAL_1.th63 hi)
  have h2 : sqrt (sq (Re z)) ≤ᵉ cabs z :=
    SQUARE_1.th26 (SQUARE_1.sq_isReal hr)
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal hr) (SQUARE_1.sq_isReal hi))
      (XREAL_1.th63 hr) h1
  rw [lm24 hr] at h2
  exact XXREAL_0.th2 (XREAL_0.real_isExtReal hr) (XREAL_0.real_isExtReal (cabs_isReal (Re z)))
                        (XREAL_0.real_isExtReal (cabs_isReal z)) (lm25 hr).2 h2

/-- `COMPLEX1:55` — `Im z ≤ |.z.|`. -/
theorem th55 {z : TarskiSet.{u}} (hz : isComplex z) :
    Im z ≤ᵉ cabs z := by
  have hr := Re_isReal hz; have hi := Im_isReal hz
  have h1 : sq (Im z) ≤ᵉ (sq (Re z) +ᶜ sq (Im z)) :=
    XREAL_1.th31 (SQUARE_1.sq_isReal hr) (SQUARE_1.sq_isReal hi) (XREAL_1.th63 hr)
  have h2 : sqrt (sq (Im z)) ≤ᵉ cabs z :=
    SQUARE_1.th26 (SQUARE_1.sq_isReal hi)
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal hr) (SQUARE_1.sq_isReal hi))
      (XREAL_1.th63 hi) h1
  rw [lm24 hi] at h2
  exact XXREAL_0.th2 (XREAL_0.real_isExtReal hi) (XREAL_0.real_isExtReal (cabs_isReal (Im z)))
                        (XREAL_0.real_isExtReal (cabs_isReal z)) (lm25 hi).2 h2

/-- `COMPLEX1:65` — `|.z1 * z2.| = |.z1.| * |.z2.|`. -/
theorem th65 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs (z1 *ᶜ z2) = cabs z1 *ᶜ cabs z2 := by
  have hr1 := Re_isReal hz1; have hi1 := Im_isReal hz1
  have hr2 := Re_isReal hz2; have hi2 := Im_isReal hz2
  have hrc1 := real_isComplex hr1; have hic1 := real_isComplex hi1
  have hrc2 := real_isComplex hr2; have hic2 := real_isComplex hi2
  have hd1 := XREAL_0.add_isReal (SQUARE_1.sq_isReal hr1) (SQUARE_1.sq_isReal hi1)
  have hd2 := XREAL_0.add_isReal (SQUARE_1.sq_isReal hr2) (SQUARE_1.sq_isReal hi2)
  have hident : sq (Re (z1 *ᶜ z2)) +ᶜ sq (Im (z1 *ᶜ z2)) =
      (sq (Re z1) +ᶜ sq (Im z1)) *ᶜ (sq (Re z2) +ᶜ sq (Im z2)) := by
    have h1 := (th40 (XCMPLX_0.mul_isComplex hz1 hz2)).1
    have h2 : (z1 *ᶜ z2) *ᶜ conj (z1 *ᶜ z2) = (z1 *ᶜ conj z1) *ᶜ (z2 *ᶜ conj z2) := by
      rw [th35 hz1 hz2]
      have hc1 := conj_isComplex hz1; have hc2 := conj_isComplex hz2
      rw [← XCMPLX_1.th4 hz1 hz2 (XCMPLX_0.mul_isComplex hc1 hc2),
          XCMPLX_1.th4 hz2 hc1 hc2,
          XCMPLX_0.mul_comm hz2 hc1,
          ← XCMPLX_1.th4 hc1 hz2 hc2,
          XCMPLX_1.th4 hz1 hc1 (XCMPLX_0.mul_isComplex hz2 hc2)]
    rw [← h1, h2,
        (th14 (XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz1))
              (XCMPLX_0.mul_isComplex hz2 (conj_isComplex hz2))
              (th40 hz1).2 (th40 hz2).2).1,
        (th40 hz1).1, (th40 hz2).1]
  unfold cabs
  rw [hident, SQUARE_1.th29 hd1 hd2 (lm1 hr1 hi1) (lm1 hr2 hi2)]

/-- `COMPLEX1:56` — triangle inequality `|.z1 + z2.| ≤ |.z1.| + |.z2.|`. -/
theorem th56 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs (z1 +ᶜ z2) ≤ᵉ (cabs z1 +ᶜ cabs z2) := by
  have h1 := cabs_isReal z1; have h2 := cabs_isReal z2
  have h12 := XREAL_0.add_isReal h1 h2
  have h12_nonneg : (∅ : TarskiSet.{u}) ≤ᵉ (cabs z1 +ᶜ cabs z2) := by
    have h := XREAL_1.th7 zero_isReal h1 zero_isReal h2 (th46 hz1) (th46 hz2)
    rw [zero_add zero_isComplex] at h; exact h
  have hre_le : Re (z1 *ᶜ conj z2) ≤ᵉ (cabs z1 *ᶜ cabs z2) := by
    have h := th54 (XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz2))
    rw [th65 hz1 (conj_isComplex hz2), th53 hz2] at h
    exact h
  have h2re_le : XCMPLX_1.two *ᶜ Re (z1 *ᶜ conj z2) ≤ᵉ (XCMPLX_1.two *ᶜ (cabs z1 *ᶜ cabs z2)) := by
    have h2pos : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_1.two := by
      have h := XREAL_1.th7 zero_isReal one_isReal zero_isReal one_isReal XREAL_0.lm8 XREAL_0.lm8
      rw [zero_add zero_isComplex] at h
      have h2eq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
        have := two_mul_eq one_isComplex; rw [mul_one (real_isComplex two_isReal)] at this; exact this
      rw [← h2eq] at h; exact h
    have := XREAL_1.th64 (Re_isReal (XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz2)))
                         (XREAL_0.mul_isReal h1 h2) two_isReal hre_le h2pos
    rw [XCMPLX_0.mul_comm (real_isComplex (Re_isReal (XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz2))))
                          (real_isComplex two_isReal),
        XCMPLX_0.mul_comm (real_isComplex (XREAL_0.mul_isReal h1 h2))
                          (real_isComplex two_isReal)] at this
    exact this
  -- Expand |(z1+z2)|^2 = |z1|^2 + 2 Re(z1 * conj z2) + |z2|^2
  have hexp1 : sq (cabs (z1 +ᶜ z2)) = (sq (cabs z1) +ᶜ (XCMPLX_1.two *ᶜ Re (z1 *ᶜ conj z2))) +ᶜ sq (cabs z2) := by
    rw [cabs_sq (XCMPLX_0.add_isComplex hz1 hz2), ← (th40 (XCMPLX_0.add_isComplex hz1 hz2)).1,
        th32 hz1 hz2,
        XCMPLX_1.th8 (XCMPLX_0.add_isComplex hz1 hz2) (conj_isComplex hz1) (conj_isComplex hz2),
        XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hz1 hz2) (conj_isComplex hz1),
        XCMPLX_1.th8 (conj_isComplex hz1) hz1 hz2,
        XCMPLX_0.mul_comm (conj_isComplex hz1) hz1,
        XCMPLX_0.mul_comm (conj_isComplex hz1) hz2,
        XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hz1 hz2) (conj_isComplex hz2),
        XCMPLX_1.th8 (conj_isComplex hz2) hz1 hz2,
        XCMPLX_0.mul_comm (conj_isComplex hz2) hz1,
        XCMPLX_0.mul_comm (conj_isComplex hz2) hz2]
    have ha := XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz1)
    have hb := XCMPLX_0.mul_isComplex hz2 (conj_isComplex hz1)
    have hc := XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz2)
    have hd := XCMPLX_0.mul_isComplex hz2 (conj_isComplex hz2)
    rw [(th8 (XCMPLX_0.add_isComplex ha hb) (XCMPLX_0.add_isComplex hc hd)).1,
        (th8 ha hb).1, (th8 hc hd).1,
        (th40 hz1).1, (th40 hz2).1, ← cabs_sq hz1, ← cabs_sq hz2]
    have hconj : conj (z1 *ᶜ conj z2) = z2 *ᶜ conj z1 := by
      rw [th35 hz1 (conj_isComplex hz2), conj_involutive hz2,
          XCMPLX_0.mul_comm (conj_isComplex hz1) hz2]
    have hre_bc : Re (z2 *ᶜ conj z1) = Re (z1 *ᶜ conj z2) := by
      rw [← hconj, (th27 hc).1]
    rw [hre_bc]
    have hs1 := real_isComplex (SQUARE_1.sq_isReal h1)
    have hs2 := real_isComplex (SQUARE_1.sq_isReal h2)
    have hrc := real_isComplex (Re_isReal hc)
    rw [← XCMPLX_1.th1 hs1 hrc (XCMPLX_0.add_isComplex hrc hs2),
        XCMPLX_1.th1 hrc hrc hs2,
        XCMPLX_1.th1 hs1 (XCMPLX_0.add_isComplex hrc hrc) hs2,
        ← two_mul_eq hrc]
  have hexp2 : sq (cabs z1 +ᶜ cabs z2) = (sq (cabs z1) +ᶜ (XCMPLX_1.two *ᶜ (cabs z1 *ᶜ cabs z2))) +ᶜ sq (cabs z2) := by
    have hc1 := real_isComplex h1; have hc2 := real_isComplex h2
    change (cabs z1 +ᶜ cabs z2) *ᶜ (cabs z1 +ᶜ cabs z2) = _
    rw [XCMPLX_1.th8 (XCMPLX_0.add_isComplex hc1 hc2) hc1 hc2,
        XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hc1 hc2) hc1,
        XCMPLX_1.th8 hc1 hc1 hc2,
        XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hc1 hc2) hc2,
        XCMPLX_1.th8 hc2 hc1 hc2,
        XCMPLX_0.mul_comm hc2 hc1]
    have hs1 := XCMPLX_0.mul_isComplex hc1 hc1
    have hs2 := XCMPLX_0.mul_isComplex hc2 hc2
    have h12m := XCMPLX_0.mul_isComplex hc1 hc2
    rw [← XCMPLX_1.th1 hs1 h12m (XCMPLX_0.add_isComplex h12m hs2),
        XCMPLX_1.th1 h12m h12m hs2,
        XCMPLX_1.th1 hs1 (XCMPLX_0.add_isComplex h12m h12m) hs2,
        ← two_mul_eq h12m]; rfl
  have hsq_le : sq (cabs (z1 +ᶜ z2)) ≤ᵉ sq (cabs z1 +ᶜ cabs z2) := by
    rw [hexp1, hexp2]
    have hstep1 : (sq (cabs z1) +ᶜ (XCMPLX_1.two *ᶜ Re (z1 *ᶜ conj z2))) ≤ᵉ
                  (sq (cabs z1) +ᶜ (XCMPLX_1.two *ᶜ (cabs z1 *ᶜ cabs z2))) := by
      have ha1 := XREAL_0.mul_isReal two_isReal (Re_isReal (XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz2)))
      have ha2 := XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal h1 h2)
      rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal h1)) (real_isComplex ha1),
          XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal h1)) (real_isComplex ha2)]
      exact (XREAL_1.th6 ha1 ha2 (SQUARE_1.sq_isReal h1)).mp h2re_le
    exact (XREAL_1.th6
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal h1) (XREAL_0.mul_isReal two_isReal (Re_isReal (XCMPLX_0.mul_isComplex hz1 (conj_isComplex hz2)))))
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal h1) (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal h1 h2)))
      (SQUARE_1.sq_isReal h2)).mp hstep1
  have hsqrt := SQUARE_1.th26 (SQUARE_1.sq_isReal (cabs_isReal (z1 +ᶜ z2)))
                              (SQUARE_1.sq_isReal h12)
                              (XREAL_1.th63 (cabs_isReal (z1 +ᶜ z2))) hsq_le
  rw [SQUARE_1.th22 (cabs_isReal (z1 +ᶜ z2)) (th46 (XCMPLX_0.add_isComplex hz1 hz2)),
      SQUARE_1.th22 h12 h12_nonneg] at hsqrt
  exact hsqrt

/-- `COMPLEX1:57` — `|.z1 - z2.| ≤ |.z1.| + |.z2.|`. -/
theorem th57 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs (z1 -ᶜ z2) ≤ᵉ (cabs z1 +ᶜ cabs z2) := by
  change cabs (z1 +ᶜ (-ᶜ z2)) ≤ᵉ _
  have h := th56 hz1 (XCMPLX_0.neg_isComplex hz2)
  rw [th52 hz2] at h; exact h

/-- `COMPLEX1:58` — `|.z1.| - |.z2.| ≤ |.z1 + z2.|`. -/
theorem th58 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    (cabs z1 -ᶜ cabs z2) ≤ᵉ cabs (z1 +ᶜ z2) := by
  have h1 : (z1 +ᶜ z2) -ᶜ z2 = z1 := (XCMPLX_1.th26 hz1 hz2).symm
  have h2 : cabs z1 ≤ᵉ (cabs (z1 +ᶜ z2) +ᶜ cabs z2) := by
    have := th57 (XCMPLX_0.add_isComplex hz1 hz2) hz2
    rwa [h1] at this
  have h3 := (XREAL_1.th6 (cabs_isReal z1) (XREAL_0.add_isReal (cabs_isReal (z1 +ᶜ z2)) (cabs_isReal z2))
                          (XREAL_0.neg_isReal (cabs_isReal z2))).mp h2
  have h4 : (cabs (z1 +ᶜ z2) +ᶜ cabs z2) +ᶜ (-ᶜ cabs z2) = cabs (z1 +ᶜ z2) :=
    (XCMPLX_1.th26 (real_isComplex (cabs_isReal (z1 +ᶜ z2))) (real_isComplex (cabs_isReal z2))).symm
  rw [h4] at h3; exact h3

/-- `COMPLEX1:59` — `|.z1.| - |.z2.| ≤ |.z1 - z2.|`. -/
theorem th59 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    (cabs z1 -ᶜ cabs z2) ≤ᵉ cabs (z1 -ᶜ z2) := by
  have h := th58 hz1 (XCMPLX_0.neg_isComplex hz2)
  rw [th52 hz2] at h; exact h

/-- `COMPLEX1:60` — `|.z1 - z2.| = |.z2 - z1.|`. -/
theorem th60 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs (z1 -ᶜ z2) = cabs (z2 -ᶜ z1) := by
  rw [← th52 (XCMPLX_0.sub_isComplex hz1 hz2), XCMPLX_1.th142 hz1 hz2]

/-- `COMPLEX1:61` — `|.z1 - z2.| = 0 ↔ z1 = z2`. -/
theorem th61 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs (z1 -ᶜ z2) = ∅ ↔ z1 = z2 := by
  constructor
  · intro h
    have h0 := th45 (XCMPLX_0.sub_isComplex hz1 hz2) h
    exact XCMPLX_1.th15 hz1 hz2 h0
  · rintro rfl; rw [sub_self hz1, th44]

/-- `COMPLEX1:62` — `z1 ≠ z2 ↔ 0 < |.z1 - z2.|`. -/
theorem th62 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    z1 ≠ z2 ↔ (∅ : TarskiSet.{u}) <ᵉ cabs (z1 -ᶜ z2) := by
  rw [← th47 (XCMPLX_0.sub_isComplex hz1 hz2)]
  exact ⟨fun h h0 => h (XCMPLX_1.th15 hz1 hz2 h0), fun h h0 => h (h0 ▸ sub_self hz1)⟩

/-- `COMPLEX1:63` — `|.z1 - z2.| ≤ |.z1 - z.| + |.z - z2.|`. -/
theorem th63 {z1 z2 z : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) (hz : isComplex z) :
    cabs (z1 -ᶜ z2) ≤ᵉ (cabs (z1 -ᶜ z) +ᶜ cabs (z -ᶜ z2)) := by
  have heq : (z1 -ᶜ z) +ᶜ (z -ᶜ z2) = z1 -ᶜ z2 := by
    change (z1 -ᶜ z) +ᶜ (z +ᶜ (-ᶜ z2)) = z1 +ᶜ (-ᶜ z2)
    rw [XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hz1 hz) hz (XCMPLX_0.neg_isComplex hz2),
        ← XCMPLX_1.th27 hz1 hz]
  rw [← heq]
  exact th56 (XCMPLX_0.sub_isComplex hz1 hz) (XCMPLX_0.sub_isComplex hz hz2)

/-- `COMPLEX1:Lm26` — `-b ≤ a ∧ a ≤ b ↔ |.a.| ≤ b`. -/
theorem lm26 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    ((-ᶜ b) ≤ᵉ a ∧ a ≤ᵉ b) ↔ cabs a ≤ᵉ b := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal ha) with ha0 | ha0
    · rw [th43 ha ha0]; exact h2
    · rw [th70 ha ha0]
      have := (XREAL_1.th24 (XREAL_0.neg_isReal hb) ha).mp h1
      rw [XCMPLX_0.neg_involutive (real_isComplex hb)] at this
      exact this
  · intro h
    have ⟨hl, hr⟩ := lm25 ha
    refine ⟨?_, XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal (cabs_isReal a))
                                (XREAL_0.real_isExtReal hb) hr h⟩
    have hnb : (-ᶜ b) ≤ᵉ (-ᶜ cabs a) := (XREAL_1.th24 (cabs_isReal a) hb).mp h
    exact XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.neg_isReal hb))
                          (XREAL_0.real_isExtReal (XREAL_0.neg_isReal (cabs_isReal a)))
                          (XREAL_0.real_isExtReal ha) hnb hl

/-- `COMPLEX1:64` — reverse triangle inequality `|.|.z1.| - |.z2.|.| ≤ |.z1 - z2.|`. -/
theorem th64 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs (cabs z1 -ᶜ cabs z2) ≤ᵉ cabs (z1 -ᶜ z2) := by
  rw [← lm26 (XREAL_0.sub_isReal (cabs_isReal z1) (cabs_isReal z2)) (cabs_isReal (z1 -ᶜ z2))]
  refine ⟨?_, th59 hz1 hz2⟩
  have h := th59 hz2 hz1
  rw [th60 hz2 hz1] at h
  have h2 := (XREAL_1.th24 (XREAL_0.sub_isReal (cabs_isReal z2) (cabs_isReal z1)) (cabs_isReal (z1 -ᶜ z2))).mp h
  rw [XCMPLX_1.th142 (real_isComplex (cabs_isReal z2)) (real_isComplex (cabs_isReal z1))] at h2
  exact h2

/-- `COMPLEX1:66` — `|.z".| = |.z." `. -/
theorem th66 {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (z⁻¹ᶜ) = (cabs z)⁻¹ᶜ := by
  by_cases hz0 : z = ∅
  · subst hz0; rw [XCMPLX_0.inv_zero, th44, XCMPLX_0.inv_zero]
  · have h : cabs (z⁻¹ᶜ) *ᶜ cabs z = FUNCT_3.one := by
      rw [← th65 (XCMPLX_0.inv_isComplex hz) hz,
          XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hz) hz,
          (XCMPLX_0.def7 hz).1 hz0]
      exact th48
    exact XCMPLX_1.th210 (real_isComplex (cabs_isReal (z⁻¹ᶜ))) (real_isComplex (cabs_isReal z)) h

/-- `COMPLEX1:67` — `|.z1.| / |.z2.| = |.z1 / z2.|`. -/
theorem th67 {z1 z2 : TarskiSet.{u}} (hz1 : isComplex z1) (hz2 : isComplex z2) :
    cabs z1 /ᶜ cabs z2 = cabs (z1 /ᶜ z2) := by
  change cabs z1 *ᶜ ((cabs z2)⁻¹ᶜ) = cabs (z1 *ᶜ (z2⁻¹ᶜ))
  rw [th65 hz1 (XCMPLX_0.inv_isComplex hz2), th66 hz2]

/-- `COMPLEX1:68` — `|.z * z.| = (Re z)^2 + (Im z)^2`. -/
theorem th68 {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (z *ᶜ z) = sq (Re z) +ᶜ sq (Im z) := by
  rw [th65 hz hz]; exact cabs_sq hz

/-- `COMPLEX1:69` — `|.z * z.| = |.z * z*'.|`. -/
theorem th69 {z : TarskiSet.{u}} (hz : isComplex z) :
    cabs (z *ᶜ z) = cabs (z *ᶜ conj z) := by
  rw [th65 hz hz, th65 hz (conj_isComplex hz), th53 hz]

/-- `COMPLEX1:71` — `|.a.| = a ∨ |.a.| = -a`. -/
theorem th71 {a : TarskiSet.{u}} (ha : isReal a) :
    cabs a = a ∨ cabs a = -ᶜ a := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal ha) with ha0 | ha0
  · exact Or.inl (th43 ha ha0)
  · exact Or.inr (th70 ha ha0)

/-- `COMPLEX1:72` — `sqrt (a^2) = |.a.|`. -/
theorem th72 {a : TarskiSet.{u}} (ha : isReal a) :
    sqrt (sq a) = cabs a := lm24 ha

private theorem add_add_sub_eq_two_mul {a b : TarskiSet.{u}} (ha : isComplex a) (hb : isComplex b) :
    (a +ᶜ b) +ᶜ (a -ᶜ b) = XCMPLX_1.two *ᶜ a := by
  rw [← XCMPLX_1.th1 ha hb (XCMPLX_0.sub_isComplex ha hb),
      XCMPLX_0.add_comm hb (XCMPLX_0.sub_isComplex ha hb),
      ← XCMPLX_1.th27 ha hb, ← two_mul_eq ha]

private theorem add_sub_sub_eq_two_mul {a b : TarskiSet.{u}} (ha : isComplex a) (hb : isComplex b) :
    (a +ᶜ b) -ᶜ (a -ᶜ b) = XCMPLX_1.two *ᶜ b := by
  rw [XCMPLX_1.th37 (XCMPLX_0.add_isComplex ha hb) ha hb,
      XCMPLX_0.add_comm ha hb, ← XCMPLX_1.th26 hb ha, ← two_mul_eq hb]

/-- `COMPLEX1:73` — `min(a, b) = (a + b - |.a - b.|) / 2`. -/
theorem th73 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    XXREAL_0.min a b = ((a +ᶜ b) -ᶜ cabs (a -ᶜ b)) /ᶜ XCMPLX_1.two := by
  have hac := real_isComplex ha; have hbc := real_isComplex hb
  have h2c := real_isComplex two_isReal
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) with hab | hba
  · rw [XXREAL_0.def9, ite_eq_left hab]
    have hsub : (a -ᶜ b) ≤ᵉ (∅ : TarskiSet.{u}) := XREAL_1.th47 ha hb hab
    rw [th70 (XREAL_0.sub_isReal ha hb) hsub,
        sub_neg (XCMPLX_0.add_isComplex hac hbc) (XCMPLX_0.sub_isComplex hac hbc),
        add_add_sub_eq_two_mul hac hbc, XCMPLX_0.mul_comm h2c hac]
    exact XCMPLX_1.th89 hac h2c two_ne_zero
  · rw [XXREAL_0.def9]
    have hsub : (∅ : TarskiSet.{u}) ≤ᵉ (a -ᶜ b) := XREAL_1.th48 hb ha hba
    by_cases hab : a ≤ᵉ b
    · have heq : a = b := XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) hab hba
      subst heq
      rw [ite_eq_left hab, sub_self hac, th44, sub_zero (XCMPLX_0.add_isComplex hac hac),
          ← two_mul_eq hac, XCMPLX_0.mul_comm h2c hac]
      exact XCMPLX_1.th89 hac h2c two_ne_zero
    · rw [ite_eq_right hab, th43 (XREAL_0.sub_isReal ha hb) hsub,
          add_sub_sub_eq_two_mul hac hbc, XCMPLX_0.mul_comm h2c hbc]
      exact XCMPLX_1.th89 hbc h2c two_ne_zero

/-- `COMPLEX1:74` — `max(a, b) = (a + b + |.a - b.|) / 2`. -/
theorem th74 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    XXREAL_0.max a b = ((a +ᶜ b) +ᶜ cabs (a -ᶜ b)) /ᶜ XCMPLX_1.two := by
  have hac := real_isComplex ha; have hbc := real_isComplex hb
  have h2c := real_isComplex two_isReal
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) with hab | hba
  · rw [XXREAL_0.def10]
    have hsub : (a -ᶜ b) ≤ᵉ (∅ : TarskiSet.{u}) := XREAL_1.th47 ha hb hab
    by_cases hba : b ≤ᵉ a
    · have heq : a = b := XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) hab hba
      subst heq
      rw [ite_eq_left hba, sub_self hac, th44, add_zero (XCMPLX_0.add_isComplex hac hac),
          ← two_mul_eq hac, XCMPLX_0.mul_comm h2c hac]
      exact XCMPLX_1.th89 hac h2c two_ne_zero
    · rw [ite_eq_right hba, th70 (XREAL_0.sub_isReal ha hb) hsub]
      change b = ((a +ᶜ b) -ᶜ (a -ᶜ b)) /ᶜ XCMPLX_1.two
      rw [add_sub_sub_eq_two_mul hac hbc, XCMPLX_0.mul_comm h2c hbc]
      exact XCMPLX_1.th89 hbc h2c two_ne_zero
  · rw [XXREAL_0.def10, ite_eq_left hba]
    have hsub : (∅ : TarskiSet.{u}) ≤ᵉ (a -ᶜ b) := XREAL_1.th48 hb ha hba
    rw [th43 (XREAL_0.sub_isReal ha hb) hsub,
        add_add_sub_eq_two_mul hac hbc, XCMPLX_0.mul_comm h2c hac]
    exact XCMPLX_1.th89 hac h2c two_ne_zero

/-- `COMPLEX1:75` — `|.a.|^2 = a^2`. -/
theorem th75 {a : TarskiSet.{u}} (ha : isReal a) :
    sq (cabs a) = sq a := by
  rw [cabs_sq (real_isComplex ha), Re_of_real ha, Im_of_real ha]
  have h0 : sq (∅ : TarskiSet.{u}) = ∅ := zero_mul zero_isComplex
  rw [h0, add_zero (real_isComplex (SQUARE_1.sq_isReal ha))]

/-- `COMPLEX1:77` — `a + b * <i> = c + d * <i> → a = c ∧ b = d`. -/
theorem th77 {a b c d : TarskiSet.{u}}
    (ha : isReal a) (hb : isReal b) (hc : isReal c) (hd : isReal d)
    (h : a +ᶜ (b *ᶜ XCMPLX_0.i) = c +ᶜ (d *ᶜ XCMPLX_0.i)) : a = c ∧ b = d := by
  have ⟨ha', hb'⟩ := th12 ha hb
  have ⟨hc', hd'⟩ := th12 hc hd
  rw [h] at ha' hb'
  exact ⟨ha'.symm.trans hc', hb'.symm.trans hd'⟩

/-- `COMPLEX1:78` — `sqrt (a^2 + b^2) ≤ |.a.| + |.b.|`. -/
theorem th78 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    sqrt (sq a +ᶜ sq b) ≤ᵉ (cabs a +ᶜ cabs b) := by
  have hz : isComplex (a +ᶜ (b *ᶜ XCMPLX_0.i)) :=
    XCMPLX_0.add_isComplex (real_isComplex ha) (XCMPLX_0.mul_isComplex (real_isComplex hb) i_mem_COMPLEX)
  have h1 : cabs (a +ᶜ (b *ᶜ XCMPLX_0.i)) = sqrt (sq a +ᶜ sq b) := by
    unfold cabs; rw [(th12 ha hb).1, (th12 ha hb).2]
  have h2 := th56 (real_isComplex ha) (XCMPLX_0.mul_isComplex (real_isComplex hb) i_mem_COMPLEX)
  rw [h1, th65 (real_isComplex hb) i_mem_COMPLEX, th49,
      mul_one (real_isComplex (cabs_isReal b))] at h2
  exact h2

/-- `COMPLEX1:79` — `|.a.| ≤ sqrt (a^2 + b^2)`. -/
theorem th79 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    cabs a ≤ᵉ sqrt (sq a +ᶜ sq b) := by
  rw [← lm24 ha]
  have h1 : sq a ≤ᵉ (sq a +ᶜ sq b) := by
    rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal ha)) (real_isComplex (SQUARE_1.sq_isReal hb))]
    exact XREAL_1.th31 (SQUARE_1.sq_isReal hb) (SQUARE_1.sq_isReal ha) (XREAL_1.th63 hb)
  exact SQUARE_1.th26 (SQUARE_1.sq_isReal ha)
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal ha) (SQUARE_1.sq_isReal hb))
    (XREAL_1.th63 ha) h1

/-- `COMPLEX1:80` — `|.1 / z1.| = 1 / |.z1.|`. -/
theorem th80 {z1 : TarskiSet.{u}} (hz1 : isComplex z1) :
    cabs (FUNCT_3.one /ᶜ z1) = FUNCT_3.one /ᶜ cabs z1 := by
  rw [← th67 one_isComplex hz1, ← def4, th48]; rfl

end COMPLEX1
