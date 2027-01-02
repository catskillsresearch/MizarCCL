/-
Copyright (c) 2026 Catskills Research. All rights reserved.
Released under the GNU General Public License, version 3, as described in the file LICENSE.
-/
module

public import MizarCCL.XBOOLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL3
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.REAL_1
public import MizarCCL.SQUARE_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.COMPLEX1

/-!
# ABSVALUE — Some Properties of Functions Modul and Signum

Lean 4 translation of `vendor/mml/absvalue.miz` (index 62 of 368).

Translates all 29 theorems (`th1`–`th18`, `th20`–`th30`; 1 canceled slot `th19`),
both definitions (`def1` redefinition of `|.x.|` on reals, `def2` `sgn x` with
projectivity), and the cluster registrations (`sgn x -> integer`, `sgn x -> Real`).
-/

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace ABSVALUE

open XCMPLX_0 (isComplex)
open XREAL_0 (isReal)
open SQUARE_1 (sq sqrt)
open COMPLEX1 (cabs)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem real_isComplex {x : TarskiSet.{u}} (hx : isReal x) : isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem zero_isReal : isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_isReal : isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_isComplex : isComplex (∅ : TarskiSet.{u}) := real_isComplex zero_isReal
private theorem one_isComplex : isComplex (FUNCT_3.one : TarskiSet.{u}) := real_isComplex one_isReal

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem neg_lt_neg {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b)
    (h : a <ᵉ b) : (-ᶜ b) <ᵉ (-ᶜ a) :=
  ⟨(XREAL_1.th24 ha hb).mp h.1, fun heq => h.2 (by
    have h2 := congrArg XCMPLX_0.neg heq
    rw [XCMPLX_0.neg_involutive (real_isComplex ha), XCMPLX_0.neg_involutive (real_isComplex hb)] at h2
    exact h2.symm)⟩

private theorem lt_trans {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h1.1 h2.1,
   fun heq => h1.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) h1.1 (heq ▸ h2.1))⟩

private theorem neg_one_lt_zero : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) <ᵉ ∅ := by
  have h := neg_lt_neg zero_isReal one_isReal zero_lt_one
  have h0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
    rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]
  rw [h0] at h; exact h

private theorem neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]

private theorem add_zero {a : TarskiSet.{u}} (ha : isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add {a : TarskiSet.{u}} (ha : isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha, add_zero ha]

private theorem mul_one {a : TarskiSet.{u}} (ha : isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.th19 hs one_isReal rfl, ARYTM_0.add_comm zero_isReal hs,
      ARYTM_0.th11 hs zero_isReal rfl]

private theorem one_mul {a : TarskiSet.{u}} (ha : isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha, mul_one ha]

private theorem mul_zero {a : TarskiSet.{u}} (ha : isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th12 hr zero_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_isReal zero_isReal rfl]

private theorem zero_mul {a : TarskiSet.{u}} (ha : isComplex a) : ∅ *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex ha, mul_zero ha]

private theorem mul_neg {a b : TarskiSet.{u}} (ha : isComplex a) (hb : isComplex b) :
    a *ᶜ (-ᶜ b) = -ᶜ (a *ᶜ b) :=
  (XCMPLX_1.th175 ha hb).symm.trans (XCMPLX_1.th174 ha hb)

private theorem div_zero {a : TarskiSet.{u}} (ha : isComplex a) : a /ᶜ ∅ = ∅ := by
  change a *ᶜ (XCMPLX_0.inv ∅) = ∅; rw [XCMPLX_0.inv_zero, mul_zero ha]

private theorem zero_div {a : TarskiSet.{u}} (ha : isComplex a) : ∅ /ᶜ a = ∅ := by
  change ∅ *ᶜ (XCMPLX_0.inv a) = ∅; exact zero_mul (XCMPLX_0.inv_isComplex ha)

private theorem real_trichotomy {x : TarskiSet.{u}} (hx : isReal x) :
    (∅ : TarskiSet.{u}) <ᵉ x ∨ x <ᵉ ∅ ∨ x = ∅ := by
  by_cases h0 : x = ∅
  · exact Or.inr (Or.inr h0)
  · rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal hx) with h | h
    · exact Or.inl ⟨h, fun heq => h0 heq.symm⟩
    · exact Or.inr (Or.inl ⟨h, h0⟩)

/-! ## Absolute value on reals (`Def1`, `Th1`–`Th13`) -/

/-- `ABSVALUE:def 1` — redefinition of `|.x.|` on real numbers. -/
theorem def1 {x : TarskiSet.{u}} (hx : isReal x) :
    cabs x = if (∅ : TarskiSet.{u}) ≤ᵉ x then x else -ᶜ x := by
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ x
  · rw [ite_eq_left h]; exact COMPLEX1.th43 hx h
  · rw [ite_eq_right h]
    rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal hx) with h1 | h2
    · exact False.elim (h h1)
    · exact COMPLEX1.th70 hx h2

/-- `ABSVALUE:1` — `abs x = x ∨ abs x = -x`. -/
theorem th1 {x : TarskiSet.{u}} (hx : isReal x) :
    cabs x = x ∨ cabs x = -ᶜ x := COMPLEX1.th71 hx

/-- `ABSVALUE:2` — `x = 0 ↔ abs x = 0`. -/
theorem th2 {x : TarskiSet.{u}} (hx : isReal x) :
    x = ∅ ↔ cabs x = ∅ :=
  ⟨fun h => by rw [h]; exact COMPLEX1.th44, fun h => COMPLEX1.th45 (real_isComplex hx) h⟩

/-- `ABSVALUE:3` — `abs x = -x ∧ x ≠ 0 → x < 0`. -/
theorem th3 {x : TarskiSet.{u}} (hx : isReal x)
    (h1 : cabs x = -ᶜ x) (h2 : x ≠ ∅) : x <ᵉ ∅ := by
  rcases real_trichotomy hx with hpos | hneg | h0
  · have hpos_eq : cabs x = x := COMPLEX1.th43 hx hpos.1
    rw [hpos_eq] at h1
    have hsum : x +ᶜ x = ∅ := by
      have := congrArg (fun t => t +ᶜ x) h1
      rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (real_isComplex hx)) (real_isComplex hx),
          XCMPLX_0.def6 (real_isComplex hx)] at this
      exact this
    have hlt := XREAL_1.th8 zero_isReal hx zero_isReal hx hpos hpos.1
    rw [add_zero zero_isComplex, hsum] at hlt
    exact False.elim (hlt.2 rfl)
  · exact hneg
  · exact False.elim (h2 h0)

/-- `ABSVALUE:4` — `-abs x ≤ x ∧ x ≤ abs x`. -/
theorem th4 {x : TarskiSet.{u}} (hx : isReal x) :
    (-ᶜ cabs x) ≤ᵉ x ∧ x ≤ᵉ cabs x := COMPLEX1.th76 hx

/-- `ABSVALUE:5` — `-y ≤ x ∧ x ≤ y ↔ abs x ≤ y`. -/
theorem th5 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    ((-ᶜ y) ≤ᵉ x ∧ x ≤ᵉ y) ↔ cabs x ≤ᵉ y := COMPLEX1.lm26 hx hy

/-- `ABSVALUE:6` — `x ≠ 0 → abs x * abs (1 / x) = 1`. -/
theorem th6 {x : TarskiSet.{u}} (hx : isReal x) (hx0 : x ≠ ∅) :
    cabs x *ᶜ cabs (FUNCT_3.one /ᶜ x) = FUNCT_3.one := by
  rw [← COMPLEX1.th65 (real_isComplex hx) (XCMPLX_0.div_isComplex one_isComplex (real_isComplex hx)),
      XCMPLX_1.th74 (real_isComplex hx) one_isComplex (real_isComplex hx),
      mul_one (real_isComplex hx), XCMPLX_1.th60 (real_isComplex hx) hx0]
  exact COMPLEX1.th48

/-- `ABSVALUE:7` — `abs (1 / x) = 1 / abs x`. -/
theorem th7 {x : TarskiSet.{u}} (hx : isReal x) :
    cabs (FUNCT_3.one /ᶜ x) = FUNCT_3.one /ᶜ cabs x :=
  COMPLEX1.th80 (real_isComplex hx)

/-- `ABSVALUE:8` — `0 ≤ x * y → sqrt (x * y) = sqrt (abs x) * sqrt (abs y)`. -/
theorem th8 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y)
    (hxy : (∅ : TarskiSet.{u}) ≤ᵉ (x *ᶜ y)) :
    sqrt (x *ᶜ y) = sqrt (cabs x) *ᶜ sqrt (cabs y) := by
  have hax := COMPLEX1.cabs_isReal x; have hay := COMPLEX1.cabs_isReal y
  rw [← SQUARE_1.th29 hax hay (COMPLEX1.th46 (real_isComplex hx)) (COMPLEX1.th46 (real_isComplex hy)),
      ← COMPLEX1.th65 (real_isComplex hx) (real_isComplex hy),
      COMPLEX1.th43 (XREAL_0.mul_isReal hx hy) hxy]

/-- `ABSVALUE:9` — `abs x ≤ z ∧ abs y ≤ t → abs (x + y) ≤ z + t`. -/
theorem th9 {x y z t : TarskiSet.{u}}
    (hx : isReal x) (hy : isReal y) (hz : isReal z) (ht : isReal t)
    (hxz : cabs x ≤ᵉ z) (hyt : cabs y ≤ᵉ t) :
    cabs (x +ᶜ y) ≤ᵉ (z +ᶜ t) :=
  XXREAL_0.th2 (XREAL_0.real_isExtReal (COMPLEX1.cabs_isReal (x +ᶜ y)))
               (XREAL_0.real_isExtReal (XREAL_0.add_isReal (COMPLEX1.cabs_isReal x) (COMPLEX1.cabs_isReal y)))
               (XREAL_0.real_isExtReal (XREAL_0.add_isReal hz ht))
               (COMPLEX1.th56 (real_isComplex hx) (real_isComplex hy))
               (XREAL_1.th7 (COMPLEX1.cabs_isReal x) hz (COMPLEX1.cabs_isReal y) ht hxz hyt)

/-- `ABSVALUE:10` — `0 < x / y → sqrt (x / y) = sqrt (abs x) / sqrt (abs y)`. -/
theorem th10 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y)
    (hxy : (∅ : TarskiSet.{u}) <ᵉ (x /ᶜ y)) :
    sqrt (x /ᶜ y) = sqrt (cabs x) /ᶜ sqrt (cabs y) := by
  have hax := COMPLEX1.cabs_isReal x; have hay := COMPLEX1.cabs_isReal y
  rw [← SQUARE_1.th30 hax hay (COMPLEX1.th46 (real_isComplex hx)) (COMPLEX1.th46 (real_isComplex hy)),
      COMPLEX1.th67 (real_isComplex hx) (real_isComplex hy),
      COMPLEX1.th43 (XREAL_0.div_isReal hx hy) hxy.1]

/-- `ABSVALUE:11` — `0 ≤ x * y → abs (x + y) = abs x + abs y`. -/
theorem th11 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y)
    (hxy : (∅ : TarskiSet.{u}) ≤ᵉ (x *ᶜ y)) :
    cabs (x +ᶜ y) = cabs x +ᶜ cabs y := by
  have hax := COMPLEX1.cabs_isReal x; have hay := COMPLEX1.cabs_isReal y
  have hsum_nn : (∅ : TarskiSet.{u}) ≤ᵉ (cabs x +ᶜ cabs y) := by
    have h := XREAL_1.th7 zero_isReal hax zero_isReal hay
                (COMPLEX1.th46 (real_isComplex hx)) (COMPLEX1.th46 (real_isComplex hy))
    rw [add_zero zero_isComplex] at h; exact h
  have hsq : sq (cabs (x +ᶜ y)) = sq (cabs x +ᶜ cabs y) := by
    rw [COMPLEX1.th75 (XREAL_0.add_isReal hx hy)]
    have hxc := real_isComplex hx; have hyc := real_isComplex hy
    have haxc := real_isComplex hax; have hayc := real_isComplex hay
    have hxy_abs : cabs x *ᶜ cabs y = x *ᶜ y := by
      rw [← COMPLEX1.th65 hxc hyc, COMPLEX1.th43 (XREAL_0.mul_isReal hx hy) hxy]
    have h2c : isComplex (XCMPLX_1.two : TarskiSet.{u}) :=
      real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural ARYTM_3.lm2)))
    have h1 : sq (x +ᶜ y) = (sq x +ᶜ (XCMPLX_1.two *ᶜ (x *ᶜ y))) +ᶜ sq y := by
      rw [SQUARE_1.th4 hxc hyc, ← XCMPLX_1.th4 h2c hxc hyc]
    have h2 : sq (cabs x +ᶜ cabs y) = (sq (cabs x) +ᶜ (XCMPLX_1.two *ᶜ (cabs x *ᶜ cabs y))) +ᶜ sq (cabs y) := by
      rw [SQUARE_1.th4 haxc hayc, ← XCMPLX_1.th4 h2c haxc hayc]
    rw [h1, h2, COMPLEX1.th75 hx, COMPLEX1.th75 hy, hxy_abs]
  have hsqrt := congrArg sqrt hsq
  rw [SQUARE_1.th22 (COMPLEX1.cabs_isReal (x +ᶜ y)) (COMPLEX1.th46 (real_isComplex (XREAL_0.add_isReal hx hy))),
      SQUARE_1.th22 (XREAL_0.add_isReal hax hay) hsum_nn] at hsqrt
  exact hsqrt

/-- `ABSVALUE:12` — `abs (x + y) = abs x + abs y → 0 ≤ x * y`. -/
theorem th12 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y)
    (h : cabs (x +ᶜ y) = cabs x +ᶜ cabs y) :
    (∅ : TarskiSet.{u}) ≤ᵉ (x *ᶜ y) := by
  have hxc := real_isComplex hx; have hyc := real_isComplex hy
  have hax := COMPLEX1.cabs_isReal x; have hay := COMPLEX1.cabs_isReal y
  have haxc := real_isComplex hax; have hayc := real_isComplex hay
  have hsq : sq (cabs (x +ᶜ y)) = sq (cabs x +ᶜ cabs y) := congrArg sq h
  have h2c : isComplex (XCMPLX_1.two : TarskiSet.{u}) :=
    real_isComplex (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural ARYTM_3.lm2)))
  rw [COMPLEX1.th75 (XREAL_0.add_isReal hx hy), SQUARE_1.th4 hxc hyc,
      SQUARE_1.th4 haxc hayc, COMPLEX1.th75 hx, COMPLEX1.th75 hy,
      ← XCMPLX_1.th4 h2c hxc hyc, ← XCMPLX_1.th4 h2c haxc hayc] at hsq
  have h1 := XCMPLX_1.th2
    (XCMPLX_0.add_isComplex (real_isComplex (SQUARE_1.sq_isReal hx))
      (XCMPLX_0.mul_isComplex h2c (XCMPLX_0.mul_isComplex hxc hyc)))
    (XCMPLX_0.add_isComplex (real_isComplex (SQUARE_1.sq_isReal hx))
      (XCMPLX_0.mul_isComplex h2c (XCMPLX_0.mul_isComplex haxc hayc)))
    (real_isComplex (SQUARE_1.sq_isReal hy)) hsq
  have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := by
    intro h0; have hmem : (FUNCT_3.one : TarskiSet.{u}) ∈ XCMPLX_1.two := ORDINAL1.th6 FUNCT_3.one
    rw [h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal hx)) (XCMPLX_0.mul_isComplex h2c (XCMPLX_0.mul_isComplex hxc hyc)),
      XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal hx)) (XCMPLX_0.mul_isComplex h2c (XCMPLX_0.mul_isComplex haxc hayc))] at h1
  have h2 := XCMPLX_1.th2 (XCMPLX_0.mul_isComplex h2c (XCMPLX_0.mul_isComplex hxc hyc))
                          (XCMPLX_0.mul_isComplex h2c (XCMPLX_0.mul_isComplex haxc hayc))
                          (real_isComplex (SQUARE_1.sq_isReal hx)) h1
  rw [XCMPLX_0.mul_comm h2c (XCMPLX_0.mul_isComplex hxc hyc),
      XCMPLX_0.mul_comm h2c (XCMPLX_0.mul_isComplex haxc hayc)] at h2
  have h3 := XCMPLX_1.th5 (XCMPLX_0.mul_isComplex hxc hyc) (XCMPLX_0.mul_isComplex haxc hayc) h2c h2ne h2
  rw [h3, ← COMPLEX1.th65 hxc hyc]
  exact COMPLEX1.th46 (XCMPLX_0.mul_isComplex hxc hyc)

/-- `ABSVALUE:13` — `abs(x + y) / (1 + abs(x + y)) ≤ abs x / (1 + abs x) + abs y / (1 + abs y)`. -/
theorem th13 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    (cabs (x +ᶜ y) /ᶜ (FUNCT_3.one +ᶜ cabs (x +ᶜ y))) ≤ᵉ
      ((cabs x /ᶜ (FUNCT_3.one +ᶜ cabs x)) +ᶜ (cabs y /ᶜ (FUNCT_3.one +ᶜ cabs y))) := by
  have ha := COMPLEX1.cabs_isReal x
  have hb := COMPLEX1.cabs_isReal y
  have hc := COMPLEX1.cabs_isReal (x +ᶜ y)
  have ha0 : (∅ : TarskiSet.{u}) ≤ᵉ cabs x := COMPLEX1.th46 (real_isComplex hx)
  have hb0 : (∅ : TarskiSet.{u}) ≤ᵉ cabs y := COMPLEX1.th46 (real_isComplex hy)
  have hc0 : (∅ : TarskiSet.{u}) ≤ᵉ cabs (x +ᶜ y) := COMPLEX1.th46 (real_isComplex (XREAL_0.add_isReal hx hy))
  have h1a : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ cabs x) := by
    have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal ha zero_lt_one ha0
    rw [add_zero zero_isComplex] at h; exact h
  have h1b : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ cabs y) := by
    have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal hb zero_lt_one hb0
    rw [add_zero zero_isComplex] at h; exact h
  have h1c : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ cabs (x +ᶜ y)) := by
    have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal hc zero_lt_one hc0
    rw [add_zero zero_isComplex] at h; exact h
  have h1ab : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y)) := by
    have hab0 : (∅ : TarskiSet.{u}) ≤ᵉ (cabs x +ᶜ cabs y) := by
      have h := XREAL_1.th7 zero_isReal ha zero_isReal hb ha0 hb0
      rw [add_zero zero_isComplex] at h; exact h
    have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal (XREAL_0.add_isReal ha hb) zero_lt_one hab0
    rw [add_zero zero_isComplex] at h; exact h
  -- Step 1: c / (1 + c) ≤ (a + b) / (1 + a + b) since c ≤ a + b
  have htri : cabs (x +ᶜ y) ≤ᵉ (cabs x +ᶜ cabs y) :=
    COMPLEX1.th56 (real_isComplex hx) (real_isComplex hy)
  have hstep1 : (cabs (x +ᶜ y) /ᶜ (FUNCT_3.one +ᶜ cabs (x +ᶜ y))) ≤ᵉ
      ((cabs x +ᶜ cabs y) /ᶜ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y))) := by
    have h1 : (FUNCT_3.one +ᶜ cabs (x +ᶜ y)) ≤ᵉ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y)) := by
      rw [XCMPLX_0.add_comm one_isComplex (real_isComplex hc),
          XCMPLX_0.add_comm one_isComplex (real_isComplex (XREAL_0.add_isReal ha hb))]
      exact (XREAL_1.th6 hc (XREAL_0.add_isReal ha hb) one_isReal).mp htri
    have hinv : (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y))) ≤ᵉ
        (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ cabs (x +ᶜ y))) := by
      have h0 := XREAL_1.th85 (XREAL_0.add_isReal one_isReal hc)
                              (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal ha hb)) h1c h1
      change FUNCT_3.one *ᶜ XCMPLX_0.inv _ ≤ᵉ FUNCT_3.one *ᶜ XCMPLX_0.inv _
      rw [one_mul (XCMPLX_0.inv_isComplex (real_isComplex (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal ha hb)))),
          one_mul (XCMPLX_0.inv_isComplex (real_isComplex (XREAL_0.add_isReal one_isReal hc)))]
      exact h0
    have hsub := (XREAL_1.th24
      (XREAL_0.div_isReal one_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal ha hb)))
      (XREAL_0.div_isReal one_isReal (XREAL_0.add_isReal one_isReal hc))).mp hinv
    have hadd := (XREAL_1.th6
      (XREAL_0.neg_isReal (XREAL_0.div_isReal one_isReal (XREAL_0.add_isReal one_isReal hc)))
      (XREAL_0.neg_isReal (XREAL_0.div_isReal one_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal ha hb))))
      one_isReal).mp hsub
    have hrew : ∀ {u : TarskiSet.{u}}, isReal u → (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ u) →
        (-ᶜ (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ u))) +ᶜ FUNCT_3.one = u /ᶜ (FUNCT_3.one +ᶜ u) := by
      intro u hu h1u
      have huc := real_isComplex hu
      have h1uc := XCMPLX_0.add_isComplex one_isComplex huc
      have h1une : FUNCT_3.one +ᶜ u ≠ ∅ := h1u.2.symm
      rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.div_isComplex one_isComplex h1uc)) one_isComplex]
      change FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ u)) = u /ᶜ (FUNCT_3.one +ᶜ u)
      have h1eq : (FUNCT_3.one : TarskiSet.{u}) = (FUNCT_3.one +ᶜ u) /ᶜ (FUNCT_3.one +ᶜ u) :=
        (XCMPLX_1.th60 h1uc h1une).symm
      calc FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ u))
          = ((FUNCT_3.one +ᶜ u) /ᶜ (FUNCT_3.one +ᶜ u)) -ᶜ (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ u)) := by rw [← h1eq]
        _ = ((FUNCT_3.one +ᶜ u) -ᶜ FUNCT_3.one) /ᶜ (FUNCT_3.one +ᶜ u) := XCMPLX_1.th120 h1uc one_isComplex h1uc
        _ = u /ᶜ (FUNCT_3.one +ᶜ u) := by rw [XCMPLX_0.add_comm one_isComplex huc, ← XCMPLX_1.th26 huc one_isComplex]
    rw [hrew hc h1c, hrew (XREAL_0.add_isReal ha hb) h1ab] at hadd
    exact hadd
  -- Step 2: (a + b) / (1 + a + b) = a/(1+a+b) + b/(1+a+b) ≤ a/(1+a) + b/(1+b)
  have hstep2 : ((cabs x +ᶜ cabs y) /ᶜ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y))) ≤ᵉ
      ((cabs x /ᶜ (FUNCT_3.one +ᶜ cabs x)) +ᶜ (cabs y /ᶜ (FUNCT_3.one +ᶜ cabs y))) := by
    have h1ac := XREAL_0.add_isReal one_isReal ha
    have h1bc := XREAL_0.add_isReal one_isReal hb
    have h1abc := XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal ha hb)
    rw [← XCMPLX_1.th62 (real_isComplex ha) (real_isComplex hb) (real_isComplex h1abc)]
    have hle_a : (FUNCT_3.one +ᶜ cabs x) ≤ᵉ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y)) := by
      have h := XREAL_1.th31 hb ha hb0
      rw [XCMPLX_0.add_comm (real_isComplex hb) (real_isComplex ha)] at h
      rw [XCMPLX_0.add_comm one_isComplex (real_isComplex ha),
          XCMPLX_0.add_comm one_isComplex (real_isComplex (XREAL_0.add_isReal ha hb))]
      exact (XREAL_1.th6 ha (XREAL_0.add_isReal ha hb) one_isReal).mp h
    have hle_b : (FUNCT_3.one +ᶜ cabs y) ≤ᵉ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y)) := by
      have h := XREAL_1.th31 ha hb ha0
      rw [XCMPLX_0.add_comm one_isComplex (real_isComplex hb),
          XCMPLX_0.add_comm one_isComplex (real_isComplex (XREAL_0.add_isReal ha hb))]
      exact (XREAL_1.th6 hb (XREAL_0.add_isReal ha hb) one_isReal).mp h
    have hda : (cabs x /ᶜ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y))) ≤ᵉ (cabs x /ᶜ (FUNCT_3.one +ᶜ cabs x)) :=
      XREAL_1.th118 h1ac h1abc ha h1a ha0 hle_a
    have hdb : (cabs y /ᶜ (FUNCT_3.one +ᶜ (cabs x +ᶜ cabs y))) ≤ᵉ (cabs y /ᶜ (FUNCT_3.one +ᶜ cabs y)) :=
      XREAL_1.th118 h1bc h1abc hb h1b hb0 hle_b
    exact XREAL_1.th7 (XREAL_0.div_isReal ha h1abc) (XREAL_0.div_isReal ha h1ac)
                      (XREAL_0.div_isReal hb h1abc) (XREAL_0.div_isReal hb h1bc) hda hdb
  exact XXREAL_0.th2
    (XREAL_0.real_isExtReal (XREAL_0.div_isReal hc (XREAL_0.add_isReal one_isReal hc)))
    (XREAL_0.real_isExtReal (XREAL_0.div_isReal (XREAL_0.add_isReal ha hb) (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal ha hb))))
    (XREAL_0.real_isExtReal (XREAL_0.add_isReal (XREAL_0.div_isReal ha (XREAL_0.add_isReal one_isReal ha))
                                                (XREAL_0.div_isReal hb (XREAL_0.add_isReal one_isReal hb))))
    hstep1 hstep2

/-! ## Signum function (`Def2`, registrations, `Th14`–`Th30`) -/

/-- `ABSVALUE:def 2` — signum function `sgn x`. -/
noncomputable def sgn (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if (∅ : TarskiSet.{u}) <ᵉ x then FUNCT_3.one
  else if x <ᵉ ∅ then -ᶜ FUNCT_3.one
  else ∅

theorem def2 (x : TarskiSet.{u}) :
    sgn x = if (∅ : TarskiSet.{u}) <ᵉ x then FUNCT_3.one
            else if x <ᵉ ∅ then -ᶜ FUNCT_3.one
            else ∅ := rfl

theorem sgn_pos {x : TarskiSet.{u}} (h : (∅ : TarskiSet.{u}) <ᵉ x) : sgn x = FUNCT_3.one := by
  unfold sgn; rw [ite_eq_left h]

theorem sgn_neg {x : TarskiSet.{u}} (hx : isReal x) (h : x <ᵉ ∅) : sgn x = -ᶜ FUNCT_3.one := by
  unfold sgn
  have hnot : ¬ ((∅ : TarskiSet.{u}) <ᵉ x) := fun h1 =>
    h.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hx) (XREAL_0.real_isExtReal zero_isReal) h.1 h1.1)
  rw [ite_eq_right hnot, ite_eq_left h]

theorem sgn_zero : sgn (∅ : TarskiSet.{u}) = ∅ := by
  unfold sgn
  have hnot : ¬ ((∅ : TarskiSet.{u}) <ᵉ (∅ : TarskiSet.{u})) := fun h => h.2 rfl
  rw [ite_eq_right hnot, ite_eq_right hnot]

/-- Registration: `sgn x -> real` and `sgn x -> Real`. -/
theorem sgn_isReal (x : TarskiSet.{u}) : isReal (sgn x) := by
  unfold sgn
  by_cases h1 : (∅ : TarskiSet.{u}) <ᵉ x
  · rw [ite_eq_left h1]; exact one_isReal
  · rw [ite_eq_right h1]
    by_cases h2 : x <ᵉ ∅
    · rw [ite_eq_left h2]; exact XREAL_0.neg_isReal one_isReal
    · rw [ite_eq_right h2]; exact zero_isReal

theorem sgn_mem_REAL (x : TarskiSet.{u}) : sgn x ∈ NUMBERS.REAL := sgn_isReal x

/-- Registration: `sgn x -> integer`. -/
theorem sgn_isInteger (x : TarskiSet.{u}) : INT_1.isInteger (sgn x) := by
  unfold sgn
  by_cases h1 : (∅ : TarskiSet.{u}) <ᵉ x
  · rw [ite_eq_left h1]
    exact NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ARYTM_3.lm2)
  · rw [ite_eq_right h1]
    by_cases h2 : x <ᵉ ∅
    · rw [ite_eq_left h2]
      exact INT_1.neg_isInteger (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ARYTM_3.lm2))
    · rw [ite_eq_right h2]
      exact NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural)

/-- Projectivity of `sgn`: `sgn (sgn x) = sgn x`. -/
theorem sgn_projective (x : TarskiSet.{u}) : sgn (sgn x) = sgn x := by
  unfold sgn
  by_cases h1 : (∅ : TarskiSet.{u}) <ᵉ x
  · rw [ite_eq_left h1]; exact sgn_pos zero_lt_one
  · rw [ite_eq_right h1]
    by_cases h2 : x <ᵉ ∅
    · rw [ite_eq_left h2]; exact sgn_neg (XREAL_0.neg_isReal one_isReal) neg_one_lt_zero
    · rw [ite_eq_right h2]; exact sgn_zero

/-- `ABSVALUE:14` — `sgn x = 1 → 0 < x`. -/
theorem th14 {x : TarskiSet.{u}} (hx : isReal x) (h : sgn x = FUNCT_3.one) :
    (∅ : TarskiSet.{u}) <ᵉ x := by
  rcases real_trichotomy hx with hp | hn | rfl
  · exact hp
  · rw [sgn_neg hx hn] at h
    have hlt := lt_trans (XREAL_0.neg_isReal one_isReal) zero_isReal one_isReal neg_one_lt_zero zero_lt_one
    exact False.elim (hlt.2 h)
  · rw [sgn_zero] at h; exact False.elim (zero_ne_one h)

/-- `ABSVALUE:15` — `sgn x = -1 → x < 0`. -/
theorem th15 {x : TarskiSet.{u}} (hx : isReal x) (h : sgn x = -ᶜ FUNCT_3.one) :
    x <ᵉ ∅ := by
  rcases real_trichotomy hx with hp | hn | rfl
  · rw [sgn_pos hp] at h
    have hlt := lt_trans (XREAL_0.neg_isReal one_isReal) zero_isReal one_isReal neg_one_lt_zero zero_lt_one
    exact False.elim (hlt.2 h.symm)
  · exact hn
  · rw [sgn_zero] at h; exact False.elim (neg_one_lt_zero.2 h.symm)

/-- `ABSVALUE:16` — `sgn x = 0 → x = 0`. -/
theorem th16 {x : TarskiSet.{u}} (hx : isReal x) (h : sgn x = ∅) : x = ∅ := by
  rcases real_trichotomy hx with hp | hn | rfl
  · rw [sgn_pos hp] at h; exact False.elim (zero_ne_one h.symm)
  · rw [sgn_neg hx hn] at h; exact False.elim (neg_one_lt_zero.2 h)
  · rfl

/-- `ABSVALUE:17` — `x = abs x * sgn x`. -/
theorem th17 {x : TarskiSet.{u}} (hx : isReal x) :
    x = cabs x *ᶜ sgn x := by
  rcases real_trichotomy hx with hp | hn | rfl
  · rw [sgn_pos hp, COMPLEX1.th43 hx hp.1, mul_one (real_isComplex hx)]
  · rw [sgn_neg hx hn, COMPLEX1.th70 hx hn.1,
        mul_neg (XCMPLX_0.neg_isComplex (real_isComplex hx)) one_isComplex,
        mul_one (XCMPLX_0.neg_isComplex (real_isComplex hx)),
        XCMPLX_0.neg_involutive (real_isComplex hx)]
  · rw [sgn_zero, COMPLEX1.th44, mul_zero zero_isComplex]

/-- `ABSVALUE:18` — `sgn (x * y) = sgn x * sgn y`. -/
theorem th18 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    sgn (x *ᶜ y) = sgn x *ᶜ sgn y := by
  rcases real_trichotomy hx with hxp | hxn | rfl
  · rcases real_trichotomy hy with hyp | hyn | rfl
    · rw [sgn_pos hxp, sgn_pos hyp, mul_one one_isComplex, sgn_pos (XREAL_1.th129 hx hy hxp hyp)]
    · rw [sgn_pos hxp, sgn_neg hy hyn, one_mul (XCMPLX_0.neg_isComplex one_isComplex),
          sgn_neg (XREAL_0.mul_isReal hx hy) (XREAL_1.th132 hx hy hxp hyn)]
    · rw [mul_zero (real_isComplex hx), sgn_zero, mul_zero (real_isComplex (sgn_isReal x))]
  · rcases real_trichotomy hy with hyp | hyn | rfl
    · rw [sgn_neg hx hxn, sgn_pos hyp, mul_one (XCMPLX_0.neg_isComplex one_isComplex),
          sgn_neg (XREAL_0.mul_isReal hx hy) (by
            rw [XCMPLX_0.mul_comm (real_isComplex hx) (real_isComplex hy)]
            exact XREAL_1.th132 hy hx hyp hxn)]
    · rw [sgn_neg hx hxn, sgn_neg hy hyn, XCMPLX_1.th176 one_isComplex one_isComplex,
          mul_one one_isComplex, sgn_pos (XREAL_1.th130 hx hy hxn hyn)]
    · rw [mul_zero (real_isComplex hx), sgn_zero, mul_zero (real_isComplex (sgn_isReal x))]
  · rw [zero_mul (real_isComplex hy), sgn_zero, zero_mul (real_isComplex (sgn_isReal y))]

-- ABSVALUE:19 is canceled in vendor/mml/absvalue.miz.

/-- `ABSVALUE:20` — `sgn (x + y) ≤ sgn x + sgn y + 1`. -/
theorem th20 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    sgn (x +ᶜ y) ≤ᵉ ((sgn x +ᶜ sgn y) +ᶜ FUNCT_3.one) := by
  have h1le : ∀ z : TarskiSet.{u}, sgn z ≤ᵉ FUNCT_3.one := fun z => by
    unfold sgn
    by_cases h1 : (∅ : TarskiSet.{u}) <ᵉ z
    · rw [ite_eq_left h1]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal)
    · rw [ite_eq_right h1]
      by_cases h2 : z <ᵉ ∅
      · rw [ite_eq_left h2]
        exact (lt_trans (XREAL_0.neg_isReal one_isReal) zero_isReal one_isReal neg_one_lt_zero zero_lt_one).1
      · rw [ite_eq_right h2]; exact XREAL_0.lm8
  have hn1le : ∀ z : TarskiSet.{u}, (-ᶜ FUNCT_3.one) ≤ᵉ sgn z := fun z => by
    unfold sgn
    by_cases h1 : (∅ : TarskiSet.{u}) <ᵉ z
    · rw [ite_eq_left h1]
      exact (lt_trans (XREAL_0.neg_isReal one_isReal) zero_isReal one_isReal neg_one_lt_zero zero_lt_one).1
    · rw [ite_eq_right h1]
      by_cases h2 : z <ᵉ ∅
      · rw [ite_eq_left h2]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.neg_isReal one_isReal))
      · rw [ite_eq_right h2]; exact neg_one_lt_zero.1
  rcases real_trichotomy hx with hxp | hxn | rfl
  · rcases real_trichotomy hy with hyp | hyn | rfl
    · rw [sgn_pos hxp, sgn_pos hyp, sgn_pos (by
        have h := XREAL_1.th8 zero_isReal hx zero_isReal hy hxp hyp.1
        rw [add_zero zero_isComplex] at h; exact h)]
      have h12 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
        XREAL_1.th31 one_isReal one_isReal XREAL_0.lm8
      have h23 : (FUNCT_3.one +ᶜ FUNCT_3.one) ≤ᵉ ((FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_0.add_comm (XCMPLX_0.add_isComplex one_isComplex one_isComplex) one_isComplex]
        exact XREAL_1.th31 one_isReal (XREAL_0.add_isReal one_isReal one_isReal) XREAL_0.lm8
      exact XXREAL_0.th2 (XREAL_0.real_isExtReal one_isReal)
                         (XREAL_0.real_isExtReal (XREAL_0.add_isReal one_isReal one_isReal))
                         (XREAL_0.real_isExtReal (XREAL_0.add_isReal (XREAL_0.add_isReal one_isReal one_isReal) one_isReal))
                         h12 h23
    · rw [sgn_pos hxp, sgn_neg hy hyn, XCMPLX_0.def6 one_isComplex, zero_add one_isComplex]
      exact h1le (x +ᶜ y)
    · rw [add_zero (real_isComplex hx), sgn_pos hxp, sgn_zero, add_zero one_isComplex]
      exact XREAL_1.th31 one_isReal one_isReal XREAL_0.lm8
  · rcases real_trichotomy hy with hyp | hyn | rfl
    · rw [sgn_neg hx hxn, sgn_pos hyp,
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex one_isComplex) one_isComplex,
          XCMPLX_0.def6 one_isComplex, zero_add one_isComplex]
      exact h1le (x +ᶜ y)
    · rw [sgn_neg hx hxn, sgn_neg hy hyn, sgn_neg (XREAL_0.add_isReal hx hy) (by
        have h := XREAL_1.th8 hx zero_isReal hy zero_isReal hxn hyn.1
        rw [add_zero zero_isComplex] at h; exact h)]
      rw [← XCMPLX_1.th1 (XCMPLX_0.neg_isComplex one_isComplex) (XCMPLX_0.neg_isComplex one_isComplex) one_isComplex,
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex one_isComplex) one_isComplex,
          XCMPLX_0.def6 one_isComplex, add_zero (XCMPLX_0.neg_isComplex one_isComplex)]
      exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.neg_isReal one_isReal))
    · rw [add_zero (real_isComplex hx), sgn_neg hx hxn, sgn_zero,
          add_zero (XCMPLX_0.neg_isComplex one_isComplex),
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex one_isComplex) one_isComplex,
          XCMPLX_0.def6 one_isComplex]
      exact neg_one_lt_zero.1
  · rw [zero_add (real_isComplex hy), sgn_zero, zero_add (real_isComplex (sgn_isReal y)),
        XCMPLX_0.add_comm (real_isComplex (sgn_isReal y)) one_isComplex]
    exact XREAL_1.th31 one_isReal (sgn_isReal y) XREAL_0.lm8

/-- `ABSVALUE:21` — `x ≠ 0 → sgn x * sgn (1 / x) = 1`. -/
theorem th21 {x : TarskiSet.{u}} (hx : isReal x) (hx0 : x ≠ ∅) :
    sgn x *ᶜ sgn (FUNCT_3.one /ᶜ x) = FUNCT_3.one := by
  rw [← th18 hx (XREAL_0.div_isReal one_isReal hx),
      XCMPLX_1.th74 (real_isComplex hx) one_isComplex (real_isComplex hx),
      mul_one (real_isComplex hx), XCMPLX_1.th60 (real_isComplex hx) hx0]
  exact sgn_pos zero_lt_one

/-- `ABSVALUE:22` — `1 / sgn x = sgn (1 / x)`. -/
theorem th22 {x : TarskiSet.{u}} (hx : isReal x) :
    FUNCT_3.one /ᶜ sgn x = sgn (FUNCT_3.one /ᶜ x) := by
  by_cases hx0 : x = ∅
  · subst hx0; rw [sgn_zero, div_zero one_isComplex, sgn_zero]
  · have hne : sgn x ≠ ∅ := fun h => hx0 (th16 hx h)
    have h := th21 hx hx0
    have h2 := congrArg (fun t => t /ᶜ sgn x) h
    rw [XCMPLX_0.mul_comm (real_isComplex (sgn_isReal x)) (real_isComplex (sgn_isReal (FUNCT_3.one /ᶜ x))),
        ← XCMPLX_1.th89 (real_isComplex (sgn_isReal (FUNCT_3.one /ᶜ x))) (real_isComplex (sgn_isReal x)) hne] at h2
    exact h2.symm

/-- Helper: `sgn (-x) = -sgn x`. -/
private theorem sgn_neg_arg {x : TarskiSet.{u}} (hx : isReal x) :
    sgn (-ᶜ x) = -ᶜ sgn x := by
  rcases real_trichotomy hx with hp | hn | rfl
  · rw [sgn_pos hp, sgn_neg (XREAL_0.neg_isReal hx) (by
      have := neg_lt_neg zero_isReal hx hp; rw [neg_zero] at this; exact this)]
  · rw [sgn_neg hx hn, XCMPLX_0.neg_involutive one_isComplex, sgn_pos (by
      have := neg_lt_neg hx zero_isReal hn; rw [neg_zero] at this; exact this)]
  · rw [neg_zero, sgn_zero, neg_zero]

/-- `ABSVALUE:23` — `sgn x + sgn y - 1 ≤ sgn (x + y)`. -/
theorem th23 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    ((sgn x +ᶜ sgn y) -ᶜ FUNCT_3.one) ≤ᵉ sgn (x +ᶜ y) := by
  have h := th20 (XREAL_0.neg_isReal hx) (XREAL_0.neg_isReal hy)
  have harg : (-ᶜ x) +ᶜ (-ᶜ y) = -ᶜ (x +ᶜ y) := by
    have := XCMPLX_1.th141 (real_isComplex hx) (real_isComplex hy)
    have h2 := congrArg XCMPLX_0.neg this
    rw [XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex (real_isComplex hx))
                                                       (XCMPLX_0.neg_isComplex (real_isComplex hy)))] at h2
    exact h2.symm
  rw [harg, sgn_neg_arg (XREAL_0.add_isReal hx hy), sgn_neg_arg hx, sgn_neg_arg hy] at h
  have h2 := (XREAL_1.th24
    (XREAL_0.neg_isReal (sgn_isReal (x +ᶜ y)))
    (XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.neg_isReal (sgn_isReal x))
                                            (XREAL_0.neg_isReal (sgn_isReal y))) one_isReal)).mp h
  rw [XCMPLX_0.neg_involutive (real_isComplex (sgn_isReal (x +ᶜ y)))] at h2
  have hrhs : -ᶜ (((-ᶜ sgn x) +ᶜ (-ᶜ sgn y)) +ᶜ FUNCT_3.one) = (sgn x +ᶜ sgn y) -ᶜ FUNCT_3.one := by
    have hsx := real_isComplex (sgn_isReal x); have hsy := real_isComplex (sgn_isReal y)
    have hs1 : (-ᶜ sgn x) +ᶜ (-ᶜ sgn y) = -ᶜ (sgn x +ᶜ sgn y) := by
      have := XCMPLX_1.th141 hsx hsy
      have h3 := congrArg XCMPLX_0.neg this
      rw [XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hsx) (XCMPLX_0.neg_isComplex hsy))] at h3
      exact h3.symm
    rw [hs1]
    have := XCMPLX_1.th141 (XCMPLX_0.neg_isComplex (XCMPLX_0.add_isComplex hsx hsy)) one_isComplex
    have h3 := congrArg XCMPLX_0.neg this
    rw [XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex (XCMPLX_0.neg_isComplex (XCMPLX_0.add_isComplex hsx hsy)))
                                                       (XCMPLX_0.neg_isComplex one_isComplex)),
        XCMPLX_0.neg_involutive (XCMPLX_0.add_isComplex hsx hsy)] at h3
    exact h3
  rw [hrhs] at h2; exact h2

/-- `ABSVALUE:24` — `sgn x = sgn (1 / x)`. -/
theorem th24 {x : TarskiSet.{u}} (hx : isReal x) :
    sgn x = sgn (FUNCT_3.one /ᶜ x) := by
  rcases real_trichotomy hx with hp | hn | rfl
  · rw [sgn_pos hp, sgn_pos (XREAL_1.th139 one_isReal hx zero_lt_one hp)]
  · have hneg_pos : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ x) := by
      have := neg_lt_neg hx zero_isReal hn; rw [neg_zero] at this; exact this
    have hdiv_pos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ (-ᶜ x)) :=
      XREAL_1.th139 one_isReal (XREAL_0.neg_isReal hx) zero_lt_one hneg_pos
    have hdiv_neg : (FUNCT_3.one /ᶜ x) <ᵉ ∅ := by
      have h := neg_lt_neg zero_isReal (XREAL_0.div_isReal one_isReal (XREAL_0.neg_isReal hx)) hdiv_pos
      rw [neg_zero, ← XCMPLX_1.th188 one_isComplex (XCMPLX_0.neg_isComplex (real_isComplex hx)),
          XCMPLX_0.neg_involutive (real_isComplex hx)] at h
      exact h
    rw [sgn_neg hx hn, sgn_neg (XREAL_0.div_isReal one_isReal hx) hdiv_neg]
  · rw [div_zero one_isComplex]

/-- `ABSVALUE:25` — `sgn (x / y) = sgn x / sgn y`. -/
theorem th25 {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    sgn (x /ᶜ y) = sgn x /ᶜ sgn y := by
  have h1 : x /ᶜ y = x *ᶜ (FUNCT_3.one /ᶜ y) := by
    rw [XCMPLX_1.th74 (real_isComplex hx) one_isComplex (real_isComplex hy),
        mul_one (real_isComplex hx)]
  rw [h1, th18 hx (XREAL_0.div_isReal one_isReal hy), ← th22 hy,
      XCMPLX_1.th74 (real_isComplex (sgn_isReal x)) one_isComplex (real_isComplex (sgn_isReal y)),
      mul_one (real_isComplex (sgn_isReal x))]

/-- `ABSVALUE:26` — `0 ≤ r + abs r`. -/
theorem th26 {r : TarskiSet.{u}} (hr : isReal r) :
    (∅ : TarskiSet.{u}) ≤ᵉ (r +ᶜ cabs r) := by
  have h := (XREAL_1.th6 (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal r)) hr (COMPLEX1.cabs_isReal r)).mp (th4 hr).1
  rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (real_isComplex (COMPLEX1.cabs_isReal r)))
                        (real_isComplex (COMPLEX1.cabs_isReal r)),
      XCMPLX_0.def6 (real_isComplex (COMPLEX1.cabs_isReal r))] at h
  exact h

/-- `ABSVALUE:27` — `0 ≤ -r + abs r`. -/
theorem th27 {r : TarskiSet.{u}} (hr : isReal r) :
    (∅ : TarskiSet.{u}) ≤ᵉ ((-ᶜ r) +ᶜ cabs r) := by
  have h := th26 (XREAL_0.neg_isReal hr)
  rw [COMPLEX1.th52 (real_isComplex hr)] at h; exact h

/-- `ABSVALUE:28` — `abs r = abs s → r = s ∨ r = -s`. -/
theorem th28 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h : cabs r = cabs s) : r = s ∨ r = -ᶜ s := by
  rcases th1 hr with h1 | h1 <;> rcases th1 hs with h2 | h2
  · rw [h1, h2] at h; exact Or.inl h
  · rw [h1, h2] at h; exact Or.inr h
  · rw [h1, h2] at h
    have h3 := congrArg XCMPLX_0.neg h
    rw [XCMPLX_0.neg_involutive (real_isComplex hr)] at h3
    exact Or.inr h3
  · rw [h1, h2] at h
    have h3 := congrArg XCMPLX_0.neg h
    rw [XCMPLX_0.neg_involutive (real_isComplex hr),
        XCMPLX_0.neg_involutive (real_isComplex hs)] at h3
    exact Or.inl h3

/-- `ABSVALUE:29` — for natural `m`, `m = abs m`. -/
theorem th29 {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) :
    m = cabs m := by
  have hmr : isReal m := NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 _).mp hm)
  exact (COMPLEX1.th43 hmr (NAT_1.th2 hm)).symm

/-- `ABSVALUE:30` — `r ≤ 0 → abs r = -r`. -/
theorem th30 {r : TarskiSet.{u}} (hr : isReal r) (hr0 : r ≤ᵉ ∅) :
    cabs r = -ᶜ r := COMPLEX1.th70 hr hr0

end ABSVALUE
