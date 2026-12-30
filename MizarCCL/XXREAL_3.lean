module

public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.REAL_1
public import MizarCCL.XXREAL_2

@[expose] public section

/-!
# Basic Operations on Extended Real Numbers

Lean 4 translation of Mizar MML article `XXREAL_3` (`vendor/mml/xxreal_3.miz`,
index 69 of 368).

Defines extended real addition (`extAdd`), negation (`extNeg`), subtraction
(`extSub`), multiplication (`extMul`), inversion (`extInv`), and division
(`extDiv`), together with all 6 definitions (`def1`–`def6`), 27 local lemmas
(`lm1`–`lm27`), cluster registrations, and all 105 theorems (`th1`–`th105`,
0 canceled).
-/

namespace XXREAL_3

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_mem_omega : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp ARYTM_3.lm2

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem two_mem_omega : (XCMPLX_1.two : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural ARYTM_3.lm2)

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.NAT_sub_REAL XCMPLX_1.two two_mem_omega

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem posInfty_ne_negInfty :
    (XXREAL_0.posInfty : TarskiSet.{u}) ≠ XXREAL_0.negInfty :=
  fun h => XXREAL_0.th7.2 h.symm

private theorem negInfty_ne_posInfty :
    (XXREAL_0.negInfty : TarskiSet.{u}) ≠ XXREAL_0.posInfty :=
  XXREAL_0.th7.2

private theorem real_ne_posInfty {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r ≠ XXREAL_0.posInfty :=
  fun h => XREAL_0.posInfty_not_real (h ▸ hr)

private theorem real_ne_negInfty {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r ≠ XXREAL_0.negInfty :=
  fun h => XREAL_0.negInfty_not_real (h ▸ hr)

private theorem posInfty_isPositive :
    XXREAL_0.isPositive (XXREAL_0.posInfty : TarskiSet.{u}) :=
  XXREAL_0.th9 zero_isReal

private theorem negInfty_isNegative :
    XXREAL_0.isNegative (XXREAL_0.negInfty : TarskiSet.{u}) :=
  XXREAL_0.th12 zero_isReal

private theorem ext_le_refl {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x ≤ᵉ x :=
  XXREAL_0.le_refl hx

private theorem ext_le_total {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) : x ≤ᵉ y ∨ y ≤ᵉ x :=
  XXREAL_0.le_connected hx hy

private theorem ext_not_le {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) : ¬ x ≤ᵉ y ↔ y <ᵉ x := by
  constructor
  · intro h
    rcases ext_le_total hx hy with hxy | hyx
    · exact absurd hxy h
    · exact ⟨hyx, fun heq => h (heq ▸ ext_le_refl hy)⟩
  · intro h hxy
    exact h.2 (XXREAL_0.th1 hy hx h.1 hxy)

private theorem ext_not_lt {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) : ¬ x <ᵉ y ↔ y ≤ᵉ x := by
  constructor
  · intro h
    rcases ext_le_total hx hy with hxy | hyx
    · by_cases heq : x = y
      · rw [heq]; exact ext_le_refl hy
      · exact absurd ⟨hxy, heq⟩ h
    · exact hyx
  · intro hyx hxy
    exact hxy.2 (XXREAL_0.th1 hx hy hxy.1 hyx)

private theorem real_add_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r +ᶜ ∅ = r := by
  rw [XCMPLX_0.add_real hr zero_isReal]; exact ARYTM_0.th11 hr zero_isReal rfl

private theorem real_zero_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∅ +ᶜ r = r := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hr),
      real_add_zero hr]

private theorem neg_zero_real : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h := XCMPLX_0.def6 (XREAL_0.real_isComplex zero_isReal)
  rwa [real_zero_add (XREAL_0.neg_isReal zero_isReal)] at h

/-! ## `XXREAL_3:def 1`, registrations, and `Th1`–`Th3` -/

/-- `XXREAL_3:def 1` — Redefinition of `x ≤ᵉ y` via real elements or `±∞`. -/
theorem def1 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    x ≤ᵉ y ↔
      open Classical in
      if x ∈ NUMBERS.REAL ∧ y ∈ NUMBERS.REAL then
        ∃ p q : TarskiSet.{u}, p ∈ NUMBERS.REAL ∧ q ∈ NUMBERS.REAL ∧ p = x ∧ q = y ∧ p ≤ᵉ q
      else x = XXREAL_0.negInfty ∨ y = XXREAL_0.posInfty := by
  open Classical in
  by_cases hxy : x ∈ NUMBERS.REAL ∧ y ∈ NUMBERS.REAL
  · rw [ite_eq_left hxy]
    constructor
    · intro h; exact ⟨x, y, hxy.1, hxy.2, rfl, rfl, h⟩
    · rintro ⟨p, q, _, _, rfl, rfl, h⟩; exact h
  · rw [ite_eq_right hxy]
    rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · exact absurd ⟨hxr, hyr⟩ hxy
      · exact ⟨fun _ => Or.inr rfl, fun _ => XXREAL_0.th3 x⟩
      · constructor
        · intro h; exact Or.inl (XXREAL_0.th6 h)
        · rintro (h | h)
          · exact absurd h (real_ne_negInfty hxr)
          · exact absurd h negInfty_ne_posInfty
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · constructor
        · intro h; exact absurd (XXREAL_0.th4 h) (real_ne_posInfty hyr)
        · rintro (h | h)
          · exact absurd h posInfty_ne_negInfty
          · exact absurd h (real_ne_posInfty hyr)
      · exact ⟨fun _ => Or.inr rfl, fun _ => XXREAL_0.th3 _⟩
      · constructor
        · intro h; exact absurd (XXREAL_0.th4 h) negInfty_ne_posInfty
        · rintro (h | h)
          · exact absurd h posInfty_ne_negInfty
          · exact absurd h negInfty_ne_posInfty
    · exact ⟨fun _ => Or.inl rfl, fun _ => XXREAL_0.th5 y⟩

/-- Registration: existence of a non-real positive extended real (`+∞`). -/
theorem exists_nonreal_positive :
    ∃ x : TarskiSet.{u}, XXREAL_0.isExtReal x ∧ ¬ XREAL_0.isReal x ∧ XXREAL_0.isPositive x :=
  ⟨XXREAL_0.posInfty, XXREAL_0.posInfty_isExtReal, XREAL_0.posInfty_not_real, posInfty_isPositive⟩

/-- Registration: existence of a non-real negative extended real (`-∞`). -/
theorem exists_nonreal_negative :
    ∃ x : TarskiSet.{u}, XXREAL_0.isExtReal x ∧ ¬ XREAL_0.isReal x ∧ XXREAL_0.isNegative x :=
  ⟨XXREAL_0.negInfty, XXREAL_0.negInfty_isExtReal, XREAL_0.negInfty_not_real, negInfty_isNegative⟩

/-- `XXREAL_3:1` — Any non-real positive extended real equals `+∞`. -/
theorem th1 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hnr : ¬ XREAL_0.isReal x) (hpos : XXREAL_0.isPositive x) :
    x = XXREAL_0.posInfty := by
  rcases XXREAL_0.th14 hx with hr | rfl | rfl
  · exact absurd hr hnr
  · rfl
  · exact absurd (XXREAL_0.th1 XXREAL_0.negInfty_isExtReal (XREAL_0.real_isExtReal zero_isReal)
      negInfty_isNegative.1 hpos.1) negInfty_isNegative.2

/-- `XXREAL_3:2` — Any non-real negative extended real equals `-∞`. -/
theorem th2 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hnr : ¬ XREAL_0.isReal x) (hneg : XXREAL_0.isNegative x) :
    x = XXREAL_0.negInfty := by
  rcases XXREAL_0.th14 hx with hr | rfl | rfl
  · exact absurd hr hnr
  · exact absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal) XXREAL_0.posInfty_isExtReal
      posInfty_isPositive.1 hneg.1) posInfty_isPositive.2
  · rfl

/-- Registration: non-real non-negative extended real is positive. -/
theorem nonreal_nonneg_positive {x : TarskiSet.{u}}
    (hnr : ¬ XREAL_0.isReal x) (hnn : (∅ : TarskiSet.{u}) ≤ᵉ x) :
    XXREAL_0.isPositive x :=
  ⟨hnn, fun h => hnr (h ▸ zero_isReal)⟩

/-- Registration: non-real non-positive extended real is negative. -/
theorem nonreal_nonpos_negative {x : TarskiSet.{u}}
    (hnr : ¬ XREAL_0.isReal x) (hnp : x ≤ᵉ (∅ : TarskiSet.{u})) :
    XXREAL_0.isNegative x :=
  ⟨hnp, fun h => hnr (h ▸ zero_isReal)⟩

/-- `XXREAL_3:3` — Between any two extended reals `x < z`, there is a real `y`
with `x < y < z`. -/
theorem th3 {x z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z) (hxz : x <ᵉ z) :
    ∃ y : TarskiSet.{u}, XREAL_0.isReal y ∧ x <ᵉ y ∧ y <ᵉ z := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
    · exact XREAL_1.th5 hxr hzr hxz
    · refine ⟨x +ᶜ FUNCT_3.one, XREAL_0.add_isReal hxr one_isReal, ?_,
              XXREAL_0.th9 (XREAL_0.add_isReal hxr one_isReal)⟩
      exact XREAL_1.th29 one_isReal hxr zero_lt_one
    · exact absurd (XXREAL_0.th6 hxz.1) (real_ne_negInfty hxr)
  · exact absurd (XXREAL_0.th4 hxz.1) (Ne.symm hxz.2)
  · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
    · refine ⟨z -ᶜ FUNCT_3.one, XREAL_0.sub_isReal hzr one_isReal,
              XXREAL_0.th12 (XREAL_0.sub_isReal hzr one_isReal), ?_⟩
      exact XREAL_1.th44 one_isReal hzr zero_lt_one
    · exact ⟨∅, zero_isReal, negInfty_isNegative, posInfty_isPositive⟩
    · exact absurd rfl hxz.2

/-! ## `XXREAL_3:def 2`–`def 4`: Extended real addition, negation, subtraction -/

/-- `XXREAL_3:def 2` — Extended real addition `x + y`. -/
noncomputable def extAdd (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if XREAL_0.isReal x ∧ XREAL_0.isReal y then x +ᶜ y
  else if (x = XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty) ∨
          (y = XXREAL_0.posInfty ∧ x ≠ XXREAL_0.negInfty) then XXREAL_0.posInfty
  else if (x = XXREAL_0.negInfty ∧ y ≠ XXREAL_0.posInfty) ∨
          (y = XXREAL_0.negInfty ∧ x ≠ XXREAL_0.posInfty) then XXREAL_0.negInfty
  else ∅

local infixl:65 " +ᵉ " => extAdd

theorem extAdd_isExtReal {x y : TarskiSet.{u}} : XXREAL_0.isExtReal (x +ᵉ y) := by
  unfold extAdd
  open Classical in
  by_cases h1 : XREAL_0.isReal x ∧ XREAL_0.isReal y
  · rw [ite_eq_left h1]; exact XREAL_0.real_isExtReal (XREAL_0.add_isReal h1.1 h1.2)
  · rw [ite_eq_right h1]
    by_cases h2 : (x = XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty) ∨
                  (y = XXREAL_0.posInfty ∧ x ≠ XXREAL_0.negInfty)
    · rw [ite_eq_left h2]; exact XXREAL_0.posInfty_isExtReal
    · rw [ite_eq_right h2]
      by_cases h3 : (x = XXREAL_0.negInfty ∧ y ≠ XXREAL_0.posInfty) ∨
                    (y = XXREAL_0.negInfty ∧ x ≠ XXREAL_0.posInfty)
      · rw [ite_eq_left h3]; exact XXREAL_0.negInfty_isExtReal
      · rw [ite_eq_right h3]; exact XREAL_0.real_isExtReal zero_isReal

theorem extAdd_comm (x y : TarskiSet.{u}) : x +ᵉ y = y +ᵉ x := by
  unfold extAdd
  open Classical in
  by_cases h1 : XREAL_0.isReal x ∧ XREAL_0.isReal y
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩]
    exact XCMPLX_0.add_comm (XREAL_0.real_isComplex h1.1) (XREAL_0.real_isComplex h1.2)
  · have h1' : ¬ (XREAL_0.isReal y ∧ XREAL_0.isReal x) := fun h => h1 ⟨h.2, h.1⟩
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : (x = XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty) ∨
                  (y = XXREAL_0.posInfty ∧ x ≠ XXREAL_0.negInfty)
    · rw [ite_eq_left h2, ite_eq_left h2.symm]
    · have h2' : ¬ ((y = XXREAL_0.posInfty ∧ x ≠ XXREAL_0.negInfty) ∨
                    (x = XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty)) := fun h => h2 h.symm
      rw [ite_eq_right h2, ite_eq_right h2']
      by_cases h3 : (x = XXREAL_0.negInfty ∧ y ≠ XXREAL_0.posInfty) ∨
                    (y = XXREAL_0.negInfty ∧ x ≠ XXREAL_0.posInfty)
      · rw [ite_eq_left h3, ite_eq_left h3.symm]
      · have h3' : ¬ ((y = XXREAL_0.negInfty ∧ x ≠ XXREAL_0.posInfty) ∨
                      (x = XXREAL_0.negInfty ∧ y ≠ XXREAL_0.posInfty)) := fun h => h3 h.symm
        rw [ite_eq_right h3, ite_eq_right h3']

theorem extAdd_real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    x +ᵉ y = x +ᶜ y := by
  unfold extAdd; open Classical in rw [ite_eq_left ⟨hx, hy⟩]

theorem extAdd_posInfty_left {y : TarskiSet.{u}} (hy : y ≠ XXREAL_0.negInfty) :
    XXREAL_0.posInfty +ᵉ y = XXREAL_0.posInfty := by
  unfold extAdd
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.posInfty_not_real h.1), ite_eq_left (Or.inl ⟨rfl, hy⟩)]

theorem extAdd_posInfty_right {x : TarskiSet.{u}} (hx : x ≠ XXREAL_0.negInfty) :
    x +ᵉ XXREAL_0.posInfty = XXREAL_0.posInfty := by
  rw [extAdd_comm]; exact extAdd_posInfty_left hx

theorem extAdd_negInfty_left {y : TarskiSet.{u}} (hy : y ≠ XXREAL_0.posInfty) :
    XXREAL_0.negInfty +ᵉ y = XXREAL_0.negInfty := by
  unfold extAdd
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.negInfty_not_real h.1)]
  rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact negInfty_ne_posInfty h; exact hy h)]
  rw [ite_eq_left (Or.inl ⟨rfl, hy⟩)]

theorem extAdd_negInfty_right {x : TarskiSet.{u}} (hx : x ≠ XXREAL_0.posInfty) :
    x +ᵉ XXREAL_0.negInfty = XXREAL_0.negInfty := by
  rw [extAdd_comm]; exact extAdd_negInfty_left hx

theorem extAdd_posInfty_negInfty :
    (XXREAL_0.posInfty : TarskiSet.{u}) +ᵉ XXREAL_0.negInfty = ∅ := by
  unfold extAdd
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.posInfty_not_real h.1)]
  rw [ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact h rfl; exact negInfty_ne_posInfty h)]
  rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact posInfty_ne_negInfty h; exact h rfl)]

theorem extAdd_negInfty_posInfty :
    (XXREAL_0.negInfty : TarskiSet.{u}) +ᵉ XXREAL_0.posInfty = ∅ := by
  rw [extAdd_comm]; exact extAdd_posInfty_negInfty

/-- `XXREAL_3:def 2` characterization. -/
theorem def2 {x y z : TarskiSet.{u}} :
    z = x +ᵉ y ↔
      open Classical in
      if XREAL_0.isReal x ∧ XREAL_0.isReal y then
        ∃ a b : TarskiSet.{u}, XCMPLX_0.isComplex a ∧ XCMPLX_0.isComplex b ∧
          x = a ∧ y = b ∧ z = a +ᶜ b
      else if (x = XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty) ∨
              (y = XXREAL_0.posInfty ∧ x ≠ XXREAL_0.negInfty) then z = XXREAL_0.posInfty
      else if (x = XXREAL_0.negInfty ∧ y ≠ XXREAL_0.posInfty) ∨
              (y = XXREAL_0.negInfty ∧ x ≠ XXREAL_0.posInfty) then z = XXREAL_0.negInfty
      else z = ∅ := by
  unfold extAdd
  open Classical in
  by_cases h1 : XREAL_0.isReal x ∧ XREAL_0.isReal y
  · rw [ite_eq_left h1, ite_eq_left h1]
    constructor
    · intro h; exact ⟨x, y, XREAL_0.real_isComplex h1.1, XREAL_0.real_isComplex h1.2, rfl, rfl, h⟩
    · rintro ⟨a, b, _, _, rfl, rfl, h⟩; exact h
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (x = XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty) ∨
                  (y = XXREAL_0.posInfty ∧ x ≠ XXREAL_0.negInfty)
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : (x = XXREAL_0.negInfty ∧ y ≠ XXREAL_0.posInfty) ∨
                    (y = XXREAL_0.negInfty ∧ x ≠ XXREAL_0.posInfty)
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]

/-- `XXREAL_3:def 3` — Extended real negation `-x`. -/
noncomputable def extNeg (x : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if XREAL_0.isReal x then -ᶜ x
  else if x = XXREAL_0.posInfty then XXREAL_0.negInfty
  else XXREAL_0.posInfty

local prefix:75 "-ᵉ " => extNeg

theorem extNeg_isExtReal {x : TarskiSet.{u}} : XXREAL_0.isExtReal (-ᵉ x) := by
  unfold extNeg
  open Classical in
  by_cases h1 : XREAL_0.isReal x
  · rw [ite_eq_left h1]; exact XREAL_0.real_isExtReal (XREAL_0.neg_isReal h1)
  · rw [ite_eq_right h1]
    by_cases h2 : x = XXREAL_0.posInfty
    · rw [ite_eq_left h2]; exact XXREAL_0.negInfty_isExtReal
    · rw [ite_eq_right h2]; exact XXREAL_0.posInfty_isExtReal

theorem extNeg_real {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : -ᵉ x = -ᶜ x := by
  unfold extNeg; open Classical in rw [ite_eq_left hx]

theorem extNeg_posInfty : -ᵉ (XXREAL_0.posInfty : TarskiSet.{u}) = XXREAL_0.negInfty := by
  unfold extNeg; open Classical in rw [ite_eq_right XREAL_0.posInfty_not_real, ite_eq_left rfl]

theorem extNeg_negInfty : -ᵉ (XXREAL_0.negInfty : TarskiSet.{u}) = XXREAL_0.posInfty := by
  unfold extNeg; open Classical in rw [ite_eq_right XREAL_0.negInfty_not_real, ite_eq_right negInfty_ne_posInfty]

theorem extNeg_involutive {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : -ᵉ (-ᵉ x) = x := by
  rcases XXREAL_0.th14 hx with hr | rfl | rfl
  · rw [extNeg_real hr, extNeg_real (XREAL_0.neg_isReal hr)]
    exact XCMPLX_0.neg_involutive (XREAL_0.real_isComplex hr)
  · rw [extNeg_posInfty, extNeg_negInfty]
  · rw [extNeg_negInfty, extNeg_posInfty]

/-- `XXREAL_3:def 3` characterization. -/
theorem def3 {x z : TarskiSet.{u}} :
    z = -ᵉ x ↔
      open Classical in
      if XREAL_0.isReal x then ∃ a : TarskiSet.{u}, XCMPLX_0.isComplex a ∧ x = a ∧ z = -ᶜ a
      else if x = XXREAL_0.posInfty then z = XXREAL_0.negInfty
      else z = XXREAL_0.posInfty := by
  unfold extNeg
  open Classical in
  by_cases h1 : XREAL_0.isReal x
  · rw [ite_eq_left h1, ite_eq_left h1]
    constructor
    · intro h; exact ⟨x, XREAL_0.real_isComplex h1, rfl, h⟩
    · rintro ⟨a, _, rfl, h⟩; exact h
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : x = XXREAL_0.posInfty
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- `XXREAL_3:def 4` — Extended real subtraction `x - y = x + (-y)`. -/
noncomputable def extSub (x y : TarskiSet.{u}) : TarskiSet.{u} := x +ᵉ (-ᵉ y)

local infixl:65 " -ᵉ " => extSub

theorem def4 (x y : TarskiSet.{u}) : x -ᵉ y = x +ᵉ (-ᵉ y) := rfl

theorem extSub_isExtReal {x y : TarskiSet.{u}} : XXREAL_0.isExtReal (x -ᵉ y) :=
  extAdd_isExtReal

theorem extSub_real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    x -ᵉ y = x -ᶜ y := by
  rw [def4, extNeg_real hy, extAdd_real hx (XREAL_0.neg_isReal hy)]
  rfl

/-! ## Addition/subtraction registrations -/

theorem neg_real_isReal {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : XREAL_0.isReal (-ᵉ r) := by
  rw [extNeg_real hr]; exact XREAL_0.neg_isReal hr

theorem add_real_isReal {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    XREAL_0.isReal (r +ᵉ s) := by
  rw [extAdd_real hr hs]; exact XREAL_0.add_isReal hr hs

theorem sub_real_isReal {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    XREAL_0.isReal (r -ᵉ s) := by
  rw [extSub_real hr hs]; exact XREAL_0.sub_isReal hr hs

theorem add_nonreal_real_not_real {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hnx : ¬ XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    ¬ XREAL_0.isReal (x +ᵉ y) := by
  rcases XXREAL_0.th14 hx with hr | rfl | rfl
  · exact absurd hr hnx
  · rw [extAdd_posInfty_left (real_ne_negInfty hy)]; exact XREAL_0.posInfty_not_real
  · rw [extAdd_negInfty_left (real_ne_posInfty hy)]; exact XREAL_0.negInfty_not_real

theorem add_nonreal_pos_pos_not_real {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hnx : ¬ XREAL_0.isReal x) (hpx : XXREAL_0.isPositive x)
    (hny : ¬ XREAL_0.isReal y) (hpy : XXREAL_0.isPositive y) :
    ¬ XREAL_0.isReal (x +ᵉ y) := by
  rw [th1 hx hnx hpx, th1 hy hny hpy, extAdd_posInfty_left posInfty_ne_negInfty]
  exact XREAL_0.posInfty_not_real

theorem add_nonreal_neg_neg_not_real {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hnx : ¬ XREAL_0.isReal x) (hpx : XXREAL_0.isNegative x)
    (hny : ¬ XREAL_0.isReal y) (hpy : XXREAL_0.isNegative y) :
    ¬ XREAL_0.isReal (x +ᵉ y) := by
  rw [th2 hx hnx hpx, th2 hy hny hpy, extAdd_negInfty_left negInfty_ne_posInfty]
  exact XREAL_0.negInfty_not_real

theorem add_nonreal_pos_neg_zero {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hnx : ¬ XREAL_0.isReal x) (hpx : XXREAL_0.isPositive x)
    (hny : ¬ XREAL_0.isReal y) (hpy : XXREAL_0.isNegative y) :
    XCMPLX_0.isZero (x +ᵉ y) := by
  rw [th1 hx hnx hpx, th2 hy hny hpy, extAdd_posInfty_negInfty]
  rfl

/-! ## `Th4`–`Th34` and `Lm1`–`Lm11` -/

/-- `XXREAL_3:4` — `x + 0 = x`. -/
theorem th4 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x +ᵉ ∅ = x := by
  rcases XXREAL_0.th14 hx with hr | rfl | rfl
  · rw [extAdd_real hr zero_isReal, real_add_zero hr]
  · exact extAdd_posInfty_left (real_ne_negInfty zero_isReal)
  · exact extAdd_negInfty_left (real_ne_posInfty zero_isReal)

/-- `XXREAL_3:5` — `-(-∞) = +∞`. -/
theorem th5 : -ᵉ (XXREAL_0.negInfty : TarskiSet.{u}) = XXREAL_0.posInfty := extNeg_negInfty

/-- `XXREAL_3:6` — `-(+∞) = -∞`. -/
theorem th6 : -ᵉ (XXREAL_0.posInfty : TarskiSet.{u}) = XXREAL_0.negInfty := extNeg_posInfty

/-- `XXREAL_3:Lm1` — `+∞ + +∞ = +∞`. -/
theorem lm1 : (XXREAL_0.posInfty : TarskiSet.{u}) +ᵉ XXREAL_0.posInfty = XXREAL_0.posInfty :=
  extAdd_posInfty_left posInfty_ne_negInfty

/-- `XXREAL_3:Lm2` — `-∞ + -∞ = -∞`. -/
theorem lm2 : (XXREAL_0.negInfty : TarskiSet.{u}) +ᵉ XXREAL_0.negInfty = XXREAL_0.negInfty :=
  extAdd_negInfty_left negInfty_ne_posInfty

/-- `XXREAL_3:7` — `x + (-x) = 0`. -/
theorem th7 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x +ᵉ (-ᵉ x) = ∅ := by
  rcases XXREAL_0.th14 hx with hr | rfl | rfl
  · rw [extNeg_real hr, extAdd_real hr (XREAL_0.neg_isReal hr)]
    exact XCMPLX_0.def6 (XREAL_0.real_isComplex hr)
  · rw [extNeg_posInfty, extAdd_posInfty_negInfty]
  · rw [extNeg_negInfty, extAdd_negInfty_posInfty]

/-- `XXREAL_3:8` — `x + y = 0 → x = -y`. -/
theorem th8 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (h : x +ᵉ y = ∅) :
    x = -ᵉ y := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_real hxr hyr] at h
      rw [extNeg_real hyr]
      exact (XCMPLX_0.neg_uniq (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hxr)
        (by rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hxr)]; exact h))
    · rw [extAdd_posInfty_right (real_ne_negInfty hxr)] at h
      exact absurd h (real_ne_posInfty zero_isReal).symm
    · rw [extAdd_negInfty_right (real_ne_posInfty hxr)] at h
      exact absurd h (real_ne_negInfty zero_isReal).symm
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_posInfty_left (real_ne_negInfty hyr)] at h
      exact absurd h (real_ne_posInfty zero_isReal).symm
    · rw [lm1] at h; exact absurd h (real_ne_posInfty zero_isReal).symm
    · rw [extNeg_negInfty]
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_negInfty_left (real_ne_posInfty hyr)] at h
      exact absurd h (real_ne_negInfty zero_isReal).symm
    · rw [extNeg_posInfty]
    · rw [lm2] at h; exact absurd h (real_ne_negInfty zero_isReal).symm

/-- `XXREAL_3:Lm3` — `-x ∈ REAL ↔ x ∈ REAL`. -/
theorem lm3 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    (-ᵉ x) ∈ NUMBERS.REAL ↔ x ∈ NUMBERS.REAL := by
  constructor
  · intro h
    have h2 : (-ᵉ (-ᵉ x)) ∈ NUMBERS.REAL := neg_real_isReal h
    rwa [extNeg_involutive hx] at h2
  · exact neg_real_isReal

/-- `XXREAL_3:Lm4` — `-(+∞ + -∞) = -(-∞) - +∞`. -/
theorem lm4 :
    -ᵉ ((XXREAL_0.posInfty : TarskiSet.{u}) +ᵉ XXREAL_0.negInfty) =
      (-ᵉ XXREAL_0.negInfty) -ᵉ XXREAL_0.posInfty := by
  rw [extAdd_posInfty_negInfty, extNeg_real zero_isReal, neg_zero_real,
      extNeg_negInfty, def4, extNeg_posInfty, extAdd_posInfty_negInfty]

/-- `XXREAL_3:Lm5` — `-(+∞) = -∞`. -/
theorem lm5 : -ᵉ (XXREAL_0.posInfty : TarskiSet.{u}) = XXREAL_0.negInfty := extNeg_posInfty

/-- `XXREAL_3:Lm6` — `x ∈ REAL → -(x + +∞) = -(+∞) + -x`. -/
theorem lm6 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    -ᵉ (x +ᵉ XXREAL_0.posInfty) = (-ᵉ XXREAL_0.posInfty) +ᵉ (-ᵉ x) := by
  rw [extAdd_posInfty_right (real_ne_negInfty hx), extNeg_posInfty,
      extAdd_negInfty_left (real_ne_posInfty (neg_real_isReal hx))]

/-- `XXREAL_3:Lm7` — `x ∈ REAL → -(x + -∞) = -(-∞) + -x`. -/
theorem lm7 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    -ᵉ (x +ᵉ XXREAL_0.negInfty) = (-ᵉ XXREAL_0.negInfty) +ᵉ (-ᵉ x) := by
  rw [extAdd_negInfty_right (real_ne_posInfty hx), extNeg_negInfty,
      extAdd_posInfty_left (real_ne_negInfty (neg_real_isReal hx))]

/-- `XXREAL_3:9` — `-(x + y) = -x + -y`. -/
theorem th9 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    -ᵉ (x +ᵉ y) = (-ᵉ x) +ᵉ (-ᵉ y) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_real hxr hyr, extNeg_real (XREAL_0.add_isReal hxr hyr),
          extNeg_real hxr, extNeg_real hyr,
          extAdd_real (XREAL_0.neg_isReal hxr) (XREAL_0.neg_isReal hyr)]
      exact XCMPLX_1.th139 (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex hyr)
    · rw [lm6 hxr, extAdd_comm]
    · rw [lm7 hxr, extAdd_comm]
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_comm, lm6 hyr]
    · rw [lm1, extNeg_posInfty, lm2]
    · rw [extAdd_posInfty_negInfty, extNeg_real zero_isReal, neg_zero_real,
          extNeg_posInfty, extNeg_negInfty, extAdd_negInfty_posInfty]
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_comm, lm7 hyr]
    · rw [extAdd_negInfty_posInfty, extNeg_real zero_isReal, neg_zero_real,
          extNeg_negInfty, extNeg_posInfty, extAdd_posInfty_negInfty]
    · rw [lm2, extNeg_negInfty, lm1]

/-- `XXREAL_3:10` — `-f = -g → f = g`. -/
theorem th10 {f g : TarskiSet.{u}}
    (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) (h : -ᵉ f = -ᵉ g) :
    f = g := by
  have h2 := congrArg extNeg h
  rwa [extNeg_involutive hf, extNeg_involutive hg] at h2

/-- `XXREAL_3:Lm8` — `x + y = +∞ → x = +∞ ∨ y = +∞`. -/
theorem lm8 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : x +ᵉ y = XXREAL_0.posInfty) :
    x = XXREAL_0.posInfty ∨ y = XXREAL_0.posInfty := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_real hxr hyr] at h
      exact absurd h (real_ne_posInfty (XREAL_0.add_isReal hxr hyr))
    · exact Or.inr rfl
    · rw [extAdd_negInfty_right (real_ne_posInfty hxr)] at h
      exact absurd h negInfty_ne_posInfty
  · exact Or.inl rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_negInfty_left (real_ne_posInfty hyr)] at h
      exact absurd h negInfty_ne_posInfty
    · exact Or.inr rfl
    · rw [lm2] at h; exact absurd h negInfty_ne_posInfty

/-- `XXREAL_3:Lm9` — `x + y = -∞ → x = -∞ ∨ y = -∞`. -/
theorem lm9 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : x +ᵉ y = XXREAL_0.negInfty) :
    x = XXREAL_0.negInfty ∨ y = XXREAL_0.negInfty := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_real hxr hyr] at h
      exact absurd h (real_ne_negInfty (XREAL_0.add_isReal hxr hyr))
    · rw [extAdd_posInfty_right (real_ne_negInfty hxr)] at h
      exact absurd h posInfty_ne_negInfty
    · exact Or.inr rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_posInfty_left (real_ne_negInfty hyr)] at h
      exact absurd h posInfty_ne_negInfty
    · rw [lm1] at h; exact absurd h posInfty_ne_negInfty
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- `XXREAL_3:11` — `r + f = r + g → f = g` for real `r`. -/
theorem th11 {r f g : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (h : r +ᵉ f = r +ᵉ g) : f = g := by
  rcases XXREAL_0.th14 hf with hfr | rfl | rfl
  · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
    · rw [extAdd_real hr hfr, extAdd_real hr hgr] at h
      rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hfr),
          XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hgr)] at h
      exact XCMPLX_1.th2 (XREAL_0.real_isComplex hfr) (XREAL_0.real_isComplex hgr) (XREAL_0.real_isComplex hr) h
    · rw [extAdd_real hr hfr, extAdd_posInfty_right (real_ne_negInfty hr)] at h
      exact absurd h (real_ne_posInfty (XREAL_0.add_isReal hr hfr))
    · rw [extAdd_real hr hfr, extAdd_negInfty_right (real_ne_posInfty hr)] at h
      exact absurd h (real_ne_negInfty (XREAL_0.add_isReal hr hfr))
  · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
    · rw [extAdd_posInfty_right (real_ne_negInfty hr), extAdd_real hr hgr] at h
      exact absurd h.symm (real_ne_posInfty (XREAL_0.add_isReal hr hgr))
    · rfl
    · rw [extAdd_posInfty_right (real_ne_negInfty hr), extAdd_negInfty_right (real_ne_posInfty hr)] at h
      exact absurd h posInfty_ne_negInfty
  · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
    · rw [extAdd_negInfty_right (real_ne_posInfty hr), extAdd_real hr hgr] at h
      exact absurd h.symm (real_ne_negInfty (XREAL_0.add_isReal hr hgr))
    · rw [extAdd_negInfty_right (real_ne_posInfty hr), extAdd_posInfty_right (real_ne_negInfty hr)] at h
      exact absurd h negInfty_ne_posInfty
    · rfl

/-- `XXREAL_3:12` — `r - f = r - g → f = g` for real `r`. -/
theorem th12 {r f g : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (h : r -ᵉ f = r -ᵉ g) : f = g :=
  th10 hf hg (th11 hr extNeg_isExtReal extNeg_isExtReal h)

/-- `XXREAL_3:13` — `x ≠ +∞ → +∞ - x = +∞ ∧ x - +∞ = -∞`. -/
theorem th13 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (h : x ≠ XXREAL_0.posInfty) :
    XXREAL_0.posInfty -ᵉ x = XXREAL_0.posInfty ∧ x -ᵉ XXREAL_0.posInfty = XXREAL_0.negInfty := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · exact ⟨by rw [def4]; exact extAdd_posInfty_left (real_ne_negInfty (neg_real_isReal hxr)),
           by rw [def4, extNeg_posInfty]; exact extAdd_negInfty_right (real_ne_posInfty hxr)⟩
  · exact absurd rfl h
  · exact ⟨by rw [def4, extNeg_negInfty]; exact lm1,
           by rw [def4, extNeg_posInfty]; exact lm2⟩

/-- `XXREAL_3:14` — `x ≠ -∞ → -∞ - x = -∞ ∧ x - -∞ = +∞`. -/
theorem th14 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (h : x ≠ XXREAL_0.negInfty) :
    XXREAL_0.negInfty -ᵉ x = XXREAL_0.negInfty ∧ x -ᵉ XXREAL_0.negInfty = XXREAL_0.posInfty := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · exact ⟨by rw [def4]; exact extAdd_negInfty_left (real_ne_posInfty (neg_real_isReal hxr)),
           by rw [def4, extNeg_negInfty]; exact extAdd_posInfty_right (real_ne_negInfty hxr)⟩
  · exact ⟨by rw [def4, extNeg_posInfty]; exact lm2,
           by rw [def4, extNeg_negInfty]; exact lm1⟩
  · exact absurd rfl h

/-- `XXREAL_3:15` — `x - 0 = x`. -/
theorem th15 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x -ᵉ ∅ = x := by
  rw [def4, extNeg_real zero_isReal, neg_zero_real]; exact th4 hx

/-- `XXREAL_3:16` — `x + y = +∞ → x = +∞ ∨ y = +∞`. -/
theorem th16 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : x +ᵉ y = XXREAL_0.posInfty) : x = XXREAL_0.posInfty ∨ y = XXREAL_0.posInfty :=
  lm8 hx hy h

/-- `XXREAL_3:17` — `x + y = -∞ → x = -∞ ∨ y = -∞`. -/
theorem th17 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : x +ᵉ y = XXREAL_0.negInfty) : x = XXREAL_0.negInfty ∨ y = XXREAL_0.negInfty :=
  lm9 hx hy h

/-- `XXREAL_3:18` — `x - y = +∞ → x = +∞ ∨ y = -∞`. -/
theorem th18 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : x -ᵉ y = XXREAL_0.posInfty) : x = XXREAL_0.posInfty ∨ y = XXREAL_0.negInfty := by
  rcases lm8 hx extNeg_isExtReal h with rfl | hny
  · exact Or.inl rfl
  · right
    have := congrArg extNeg hny
    rw [extNeg_involutive hy, extNeg_posInfty] at this
    exact this

/-- `XXREAL_3:19` — `x - y = -∞ → x = -∞ ∨ y = +∞`. -/
theorem th19 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : x -ᵉ y = XXREAL_0.negInfty) : x = XXREAL_0.negInfty ∨ y = XXREAL_0.posInfty := by
  rcases lm9 hx extNeg_isExtReal h with rfl | hny
  · exact Or.inl rfl
  · right
    have := congrArg extNeg hny
    rw [extNeg_involutive hy, extNeg_negInfty] at this
    exact this

/-- `XXREAL_3:20` — If `x, y` are not opposite infinities and `x + y ∈ REAL`, then `x, y ∈ REAL`. -/
theorem th20 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hno : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty ∨
              x = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty))
    (hr : (x +ᵉ y) ∈ NUMBERS.REAL) :
    x ∈ NUMBERS.REAL ∧ y ∈ NUMBERS.REAL := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · exact ⟨hxr, hyr⟩
    · rw [extAdd_posInfty_right (real_ne_negInfty hxr)] at hr; exact absurd hr XREAL_0.posInfty_not_real
    · rw [extAdd_negInfty_right (real_ne_posInfty hxr)] at hr; exact absurd hr XREAL_0.negInfty_not_real
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_posInfty_left (real_ne_negInfty hyr)] at hr; exact absurd hr XREAL_0.posInfty_not_real
    · rw [lm1] at hr; exact absurd hr XREAL_0.posInfty_not_real
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hno
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_negInfty_left (real_ne_posInfty hyr)] at hr; exact absurd hr XREAL_0.negInfty_not_real
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hno
    · rw [lm2] at hr; exact absurd hr XREAL_0.negInfty_not_real

/-- `XXREAL_3:21` — If `x, y` are not same infinities and `x - y ∈ REAL`, then `x, y ∈ REAL`. -/
theorem th21 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hno : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty ∨
              x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty))
    (hr : (x -ᵉ y) ∈ NUMBERS.REAL) :
    x ∈ NUMBERS.REAL ∧ y ∈ NUMBERS.REAL := by
  have hno' : ¬ (x = XXREAL_0.posInfty ∧ (-ᵉ y) = XXREAL_0.negInfty ∨
                 x = XXREAL_0.negInfty ∧ (-ᵉ y) = XXREAL_0.posInfty) := by
    rintro (⟨rfl, hny⟩ | ⟨rfl, hny⟩)
    · have := congrArg extNeg hny; rw [extNeg_involutive hy, extNeg_negInfty] at this
      exact hno (Or.inl ⟨rfl, this⟩)
    · have := congrArg extNeg hny; rw [extNeg_involutive hy, extNeg_posInfty] at this
      exact hno (Or.inr ⟨rfl, this⟩)
  have ⟨hxr, hnyr⟩ := th20 hx extNeg_isExtReal hno' hr
  exact ⟨hxr, (lm3 hy).mp hnyr⟩

/-- `XXREAL_3:22` — For real `x`, `y - x + x = y` and `y + x - x = y`. -/
theorem th22 {x y : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XXREAL_0.isExtReal y) :
    (y -ᵉ x) +ᵉ x = y ∧ (y +ᵉ x) -ᵉ x = y := by
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · constructor
    · rw [extSub_real hyr hx, extAdd_real (XREAL_0.sub_isReal hyr hx) hx]
      exact (XCMPLX_1.th27 (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hx)).symm
    · rw [extAdd_real hyr hx, extSub_real (XREAL_0.add_isReal hyr hx) hx]
      exact (XCMPLX_1.th26 (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hx)).symm
  · constructor
    · rw [(th13 (XREAL_0.real_isExtReal hx) (real_ne_posInfty hx)).1,
          extAdd_posInfty_left (real_ne_negInfty hx)]
    · rw [extAdd_posInfty_left (real_ne_negInfty hx),
          (th13 (XREAL_0.real_isExtReal hx) (real_ne_posInfty hx)).1]
  · constructor
    · rw [(th14 (XREAL_0.real_isExtReal hx) (real_ne_negInfty hx)).1,
          extAdd_negInfty_left (real_ne_posInfty hx)]
    · rw [extAdd_negInfty_left (real_ne_posInfty hx),
          (th14 (XREAL_0.real_isExtReal hx) (real_ne_negInfty hx)).1]

/-- `XXREAL_3:23` — `(x = +∞ ↔ -x = -∞) ∧ (x = -∞ ↔ -x = +∞)`. -/
theorem th23 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    (x = XXREAL_0.posInfty ↔ -ᵉ x = XXREAL_0.negInfty) ∧
    (x = XXREAL_0.negInfty ↔ -ᵉ x = XXREAL_0.posInfty) := by
  constructor
  · constructor
    · intro h; rw [h, extNeg_posInfty]
    · intro h; have := congrArg extNeg h; rwa [extNeg_involutive hx, extNeg_negInfty] at this
  · constructor
    · intro h; rw [h, extNeg_negInfty]
    · intro h; have := congrArg extNeg h; rwa [extNeg_involutive hx, extNeg_posInfty] at this

/-- `XXREAL_3:24` — For real `z`, `x = x + z - z`. -/
theorem th24 {x z : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hz : XREAL_0.isReal z) :
    x = (x +ᵉ z) -ᵉ z := (th22 hz hx).2.symm

/-- `XXREAL_3:Lm10` — `-(+∞) = -∞`. -/
theorem lm10 : -ᵉ (XXREAL_0.posInfty : TarskiSet.{u}) = XXREAL_0.negInfty := extNeg_posInfty

/-- `XXREAL_3:Lm11` — `x ∈ REAL → -(x + -∞) = -(-∞) + -x`. -/
theorem lm11 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    -ᵉ (x +ᵉ XXREAL_0.negInfty) = (-ᵉ XXREAL_0.negInfty) +ᵉ (-ᵉ x) := lm7 hx

/-- `XXREAL_3:25` — `-(x + y) = -y - x`. -/
theorem th25 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    -ᵉ (x +ᵉ y) = (-ᵉ y) -ᵉ x := by
  rw [th9 hx hy, extAdd_comm, def4]

/-- `XXREAL_3:26` — `-(x - y) = -x + y ∧ -(x - y) = y - x`. -/
theorem th26 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    -ᵉ (x -ᵉ y) = (-ᵉ x) +ᵉ y ∧ -ᵉ (x -ᵉ y) = y -ᵉ x := by
  have h : -ᵉ (x -ᵉ y) = (-ᵉ x) +ᵉ y := by
    rw [def4, th9 hx extNeg_isExtReal, extNeg_involutive hy]
  exact ⟨h, by rw [h, extAdd_comm, def4]⟩

/-- `XXREAL_3:27` — `-(-x + y) = x - y ∧ -(-x + y) = x + -y`. -/
theorem th27 {x y : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    -ᵉ ((-ᵉ x) +ᵉ y) = x -ᵉ y ∧ -ᵉ ((-ᵉ x) +ᵉ y) = x +ᵉ (-ᵉ y) := by
  have h : -ᵉ ((-ᵉ x) +ᵉ y) = x +ᵉ (-ᵉ y) := by
    rw [th9 extNeg_isExtReal hy, extNeg_involutive hx]
  exact ⟨h, h⟩

/-- `XXREAL_3:28` — `0 ≤ y ∧ y < +∞ → z = z + y - y`. -/
theorem th28 {y z : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h0y : (∅ : TarskiSet.{u}) ≤ᵉ y) (hyp : y <ᵉ XXREAL_0.posInfty) :
    z = (z +ᵉ y) -ᵉ y := by
  have hyr : XREAL_0.isReal y := by
    rcases XXREAL_0.th14 hy with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hyp.2
    · exact absurd (XXREAL_0.th6 h0y) (real_ne_negInfty zero_isReal)
  exact th24 hz hyr

/-- `XXREAL_3:29` — Associativity of `+` when no pair is opposite infinities. -/
theorem th29 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy1 : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty))
    (hxy2 : ¬ (x = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty))
    (hyz : ¬ (y = XXREAL_0.posInfty ∧ z = XXREAL_0.negInfty ∨
              y = XXREAL_0.negInfty ∧ z = XXREAL_0.posInfty))
    (hxz : ¬ (x = XXREAL_0.posInfty ∧ z = XXREAL_0.negInfty ∨
              x = XXREAL_0.negInfty ∧ z = XXREAL_0.posInfty)) :
    (x +ᵉ y) +ᵉ z = x +ᵉ (y +ᵉ z) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_real hxr hyr, extAdd_real (XREAL_0.add_isReal hxr hyr) hzr,
            extAdd_real hyr hzr, extAdd_real hxr (XREAL_0.add_isReal hyr hzr)]
        exact (XCMPLX_1.th1 (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hzr)).symm
      · rw [extAdd_real hxr hyr, extAdd_posInfty_right (real_ne_negInfty (XREAL_0.add_isReal hxr hyr)),
            extAdd_posInfty_right (real_ne_negInfty hyr), extAdd_posInfty_right (real_ne_negInfty hxr)]
      · rw [extAdd_real hxr hyr, extAdd_negInfty_right (real_ne_posInfty (XREAL_0.add_isReal hxr hyr)),
            extAdd_negInfty_right (real_ne_posInfty hyr), extAdd_negInfty_right (real_ne_posInfty hxr)]
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_posInfty_right (real_ne_negInfty hxr), extAdd_posInfty_left (real_ne_negInfty hzr),
            extAdd_posInfty_right (real_ne_negInfty hxr)]
      · rw [extAdd_posInfty_right (real_ne_negInfty hxr), lm1, extAdd_posInfty_right (real_ne_negInfty hxr)]
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hyz
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_negInfty_right (real_ne_posInfty hxr), extAdd_negInfty_left (real_ne_posInfty hzr),
            extAdd_negInfty_right (real_ne_posInfty hxr)]
      · exact absurd (Or.inr ⟨rfl, rfl⟩) hyz
      · rw [extAdd_negInfty_right (real_ne_posInfty hxr), lm2, extAdd_negInfty_right (real_ne_posInfty hxr)]
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_posInfty_left (real_ne_negInfty hyr), extAdd_posInfty_left (real_ne_negInfty hzr),
            extAdd_real hyr hzr, extAdd_posInfty_left (real_ne_negInfty (XREAL_0.add_isReal hyr hzr))]
      · rw [extAdd_posInfty_left (real_ne_negInfty hyr), lm1, extAdd_posInfty_right (real_ne_negInfty hyr), lm1]
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hxz
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [lm1, extAdd_posInfty_left (real_ne_negInfty hzr), lm1]
      · rw [lm1, lm1]
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hyz
    · exact absurd ⟨rfl, rfl⟩ hxy1
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_negInfty_left (real_ne_posInfty hyr), extAdd_negInfty_left (real_ne_posInfty hzr),
            extAdd_real hyr hzr, extAdd_negInfty_left (real_ne_posInfty (XREAL_0.add_isReal hyr hzr))]
      · exact absurd (Or.inr ⟨rfl, rfl⟩) hxz
      · rw [extAdd_negInfty_left (real_ne_posInfty hyr), lm2, extAdd_negInfty_right (real_ne_posInfty hyr), lm2]
    · exact absurd ⟨rfl, rfl⟩ hxy2
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [lm2, extAdd_negInfty_left (real_ne_posInfty hzr), lm2]
      · exact absurd (Or.inr ⟨rfl, rfl⟩) hyz
      · rw [lm2, lm2]

/-- `XXREAL_3:30` — `(x + y) - z = x + (y - z)`. -/
theorem th30 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty))
    (h2 : ¬ (x = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty))
    (h3 : ¬ (y = XXREAL_0.posInfty ∧ z = XXREAL_0.posInfty))
    (h4 : ¬ (y = XXREAL_0.negInfty ∧ z = XXREAL_0.negInfty))
    (h5 : ¬ (x = XXREAL_0.posInfty ∧ z = XXREAL_0.posInfty))
    (h6 : ¬ (x = XXREAL_0.negInfty ∧ z = XXREAL_0.negInfty)) :
    (x +ᵉ y) -ᵉ z = x +ᵉ (y -ᵉ z) := by
  rw [def4, def4]
  exact th29 hx hy extNeg_isExtReal h1 h2
    (by rintro (⟨rfl, hnz⟩ | ⟨rfl, hnz⟩)
        · exact h3 ⟨rfl, (th23 hz).1.mpr hnz⟩
        · exact h4 ⟨rfl, (th23 hz).2.mpr hnz⟩)
    (by rintro (⟨hx', hnz⟩ | ⟨hx', hnz⟩)
        · exact h5 ⟨hx', (th23 hz).1.mpr hnz⟩
        · exact h6 ⟨hx', (th23 hz).2.mpr hnz⟩)

/-- `XXREAL_3:31` — `(x - y) - z = x - (y + z)`. -/
theorem th31 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty))
    (h2 : ¬ (x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty))
    (h3 : ¬ (y = XXREAL_0.posInfty ∧ z = XXREAL_0.negInfty))
    (h4 : ¬ (y = XXREAL_0.negInfty ∧ z = XXREAL_0.posInfty))
    (h5 : ¬ (x = XXREAL_0.posInfty ∧ z = XXREAL_0.posInfty))
    (h6 : ¬ (x = XXREAL_0.negInfty ∧ z = XXREAL_0.negInfty)) :
    (x -ᵉ y) -ᵉ z = x -ᵉ (y +ᵉ z) := by
  rw [def4, def4, def4, th9 hy hz]
  exact th29 hx extNeg_isExtReal extNeg_isExtReal
    (fun ⟨hx', hny⟩ => h1 ⟨hx', (th23 hy).1.mpr hny⟩)
    (fun ⟨hx', hny⟩ => h2 ⟨hx', (th23 hy).2.mpr hny⟩)
    (by rintro (⟨hny, hnz⟩ | ⟨hny, hnz⟩)
        · exact h4 ⟨(th23 hy).2.mpr hny, (th23 hz).1.mpr hnz⟩
        · exact h3 ⟨(th23 hy).1.mpr hny, (th23 hz).2.mpr hnz⟩)
    (by rintro (⟨rfl, hnz⟩ | ⟨rfl, hnz⟩)
        · exact h5 ⟨rfl, (th23 hz).1.mpr hnz⟩
        · exact h6 ⟨rfl, (th23 hz).2.mpr hnz⟩)

/-- `XXREAL_3:32` — `(x - y) + z = x - (y - z)`. -/
theorem th32 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty))
    (h2 : ¬ (x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty))
    (h3 : ¬ (y = XXREAL_0.posInfty ∧ z = XXREAL_0.posInfty))
    (h4 : ¬ (y = XXREAL_0.negInfty ∧ z = XXREAL_0.negInfty))
    (h5 : ¬ (x = XXREAL_0.posInfty ∧ z = XXREAL_0.negInfty))
    (h6 : ¬ (x = XXREAL_0.negInfty ∧ z = XXREAL_0.posInfty)) :
    (x -ᵉ y) +ᵉ z = x -ᵉ (y -ᵉ z) := by
  have h := th31 hx hy extNeg_isExtReal h1 h2
    (fun ⟨hy', hnz⟩ => h3 ⟨hy', (th23 hz).1.mpr hnz⟩)
    (fun ⟨hy', hnz⟩ => h4 ⟨hy', (th23 hz).2.mpr hnz⟩)
    (fun ⟨hx', hnz⟩ => h5 ⟨hx', (th23 hz).2.mpr hnz⟩)
    (fun ⟨hx', hnz⟩ => h6 ⟨hx', (th23 hz).1.mpr hnz⟩)
  rw [def4 (x -ᵉ y) (-ᵉ z), extNeg_involutive hz] at h
  exact h

/-- `XXREAL_3:33` — For real `z`, `(z + x) - (z + y) = x - y`. -/
theorem th33 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XREAL_0.isReal z) :
    (z +ᵉ x) -ᵉ (z +ᵉ y) = x -ᵉ y := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_real hz hxr, extAdd_real hz hyr,
          extSub_real (XREAL_0.add_isReal hz hxr) (XREAL_0.add_isReal hz hyr),
          extSub_real hxr hyr]
      have hsub : (z +ᶜ x) -ᶜ (z +ᶜ y) = (z +ᶜ x) +ᶜ ((-ᶜ z) +ᶜ (-ᶜ y)) := by
        show (z +ᶜ x) +ᶜ (-ᶜ (z +ᶜ y)) = _
        rw [XCMPLX_1.th139 (XREAL_0.real_isComplex hz) (XREAL_0.real_isComplex hyr)]
      rw [hsub, XCMPLX_1.th1 (XCMPLX_0.add_isComplex (XREAL_0.real_isComplex hz) (XREAL_0.real_isComplex hxr))
            (XCMPLX_0.neg_isComplex (XREAL_0.real_isComplex hz)) (XCMPLX_0.neg_isComplex (XREAL_0.real_isComplex hyr)),
          XCMPLX_0.add_comm (XREAL_0.real_isComplex hz) (XREAL_0.real_isComplex hxr),
          ← XCMPLX_1.th1 (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex hz) (XCMPLX_0.neg_isComplex (XREAL_0.real_isComplex hz)),
          XCMPLX_0.def6 (XREAL_0.real_isComplex hz), real_add_zero hxr]
      rfl
    · rw [extAdd_real hz hxr, extAdd_posInfty_right (real_ne_negInfty hz),
          (th13 (XREAL_0.real_isExtReal (XREAL_0.add_isReal hz hxr))
            (real_ne_posInfty (XREAL_0.add_isReal hz hxr))).2,
          (th13 (XREAL_0.real_isExtReal hxr) (real_ne_posInfty hxr)).2]
    · rw [extAdd_real hz hxr, extAdd_negInfty_right (real_ne_posInfty hz),
          (th14 (XREAL_0.real_isExtReal (XREAL_0.add_isReal hz hxr))
            (real_ne_negInfty (XREAL_0.add_isReal hz hxr))).2,
          (th14 (XREAL_0.real_isExtReal hxr) (real_ne_negInfty hxr)).2]
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_posInfty_right (real_ne_negInfty hz), extAdd_real hz hyr,
          (th13 (XREAL_0.real_isExtReal (XREAL_0.add_isReal hz hyr))
            (real_ne_posInfty (XREAL_0.add_isReal hz hyr))).1,
          (th13 (XREAL_0.real_isExtReal hyr) (real_ne_posInfty hyr)).1]
    · rw [extAdd_posInfty_right (real_ne_negInfty hz)]
    · rw [extAdd_posInfty_right (real_ne_negInfty hz), extAdd_negInfty_right (real_ne_posInfty hz)]
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_negInfty_right (real_ne_posInfty hz), extAdd_real hz hyr,
          (th14 (XREAL_0.real_isExtReal (XREAL_0.add_isReal hz hyr))
            (real_ne_negInfty (XREAL_0.add_isReal hz hyr))).1,
          (th14 (XREAL_0.real_isExtReal hyr) (real_ne_negInfty hyr)).1]
    · rw [extAdd_negInfty_right (real_ne_posInfty hz), extAdd_posInfty_right (real_ne_negInfty hz)]
    · rw [extAdd_negInfty_right (real_ne_posInfty hz)]

/-- `XXREAL_3:34` — For real `y`, `(z - y) + (y - x) = z - x`. -/
theorem th34 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XREAL_0.isReal y) (hz : XXREAL_0.isExtReal z) :
    (z -ᵉ y) +ᵉ (y -ᵉ x) = z -ᵉ x := by
  have h := th33 hz hx (neg_real_isReal hy)
  rw [extAdd_comm (-ᵉ y) z, ← def4, extAdd_comm (-ᵉ y) x] at h
  have h2 : -ᵉ (x +ᵉ (-ᵉ y)) = y -ᵉ x := by
    rw [← def4]; exact (th26 hx (XREAL_0.real_isExtReal hy)).2
  rw [def4 (z -ᵉ y), h2] at h
  exact h


/-! ## `Lm12`–`Lm15`, order/sign registrations, and `Th35`–`Th65` -/

/-- `XXREAL_3:Lm12` — `x ≤ y → x + z ≤ y + z`. -/
theorem lm12 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x ≤ᵉ y) : x +ᵉ z ≤ᵉ y +ᵉ z := by
  rcases XXREAL_0.th14 hz with hzr | rfl | rfl
  · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · rw [extAdd_real hxr hzr, extAdd_real hyr hzr]
        exact (XREAL_1.th6 hxr hyr hzr).mp hxy
      · rw [extAdd_posInfty_left (real_ne_negInfty hzr)]
        exact XXREAL_0.th3 _
      · exact absurd (XXREAL_0.th6 hxy) (real_ne_negInfty hxr)
    · rw [XXREAL_0.th4 hxy]; exact ext_le_refl extAdd_isExtReal
    · rw [extAdd_negInfty_left (real_ne_posInfty hzr)]; exact XXREAL_0.th5 _
  · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · rw [extAdd_posInfty_right (real_ne_negInfty hxr)]
      have hyne : y ≠ XXREAL_0.negInfty := by
        intro h; rw [h] at hxy; exact real_ne_negInfty hxr (XXREAL_0.th6 hxy)
      rw [extAdd_posInfty_right hyne]; exact ext_le_refl XXREAL_0.posInfty_isExtReal
    · rw [XXREAL_0.th4 hxy]; exact ext_le_refl extAdd_isExtReal
    · rw [extAdd_negInfty_posInfty]
      rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · rw [extAdd_posInfty_right (real_ne_negInfty hyr)]; exact XXREAL_0.th3 _
      · rw [lm1]; exact XXREAL_0.th3 _
      · rw [extAdd_negInfty_posInfty]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extAdd_negInfty_right (real_ne_posInfty hyr)]
      have hxne : x ≠ XXREAL_0.posInfty := by
        intro h; rw [h] at hxy; exact real_ne_posInfty hyr (XXREAL_0.th4 hxy)
      rw [extAdd_negInfty_right hxne]; exact ext_le_refl XXREAL_0.negInfty_isExtReal
    · rw [extAdd_posInfty_negInfty]
      rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · rw [extAdd_negInfty_right (real_ne_posInfty hxr)]; exact XXREAL_0.th5 _
      · rw [extAdd_posInfty_negInfty]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
      · rw [lm2]; exact XXREAL_0.th5 _
    · rw [XXREAL_0.th6 hxy]; exact ext_le_refl extAdd_isExtReal

/-- `XXREAL_3:Lm13` — `x ≥ 0 ∧ y > 0 → x + y > 0`. -/
theorem lm13 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) <ᵉ y) :
    (∅ : TarskiSet.{u}) <ᵉ x +ᵉ y := by
  have h1 : y ≤ᵉ x +ᵉ y := by
    have := lm12 (XREAL_0.real_isExtReal zero_isReal) hx hy hx0
    rwa [extAdd_comm ∅ y, th4 hy] at this
  exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) hy extAdd_isExtReal hy0.1 h1,
    fun heq => hy0.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal) hy hy0.1 (heq ▸ h1))⟩

/-- `XXREAL_3:Lm14` — `x ≤ 0 ∧ y < 0 → x + y < 0`. -/
theorem lm14 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : x ≤ᵉ (∅ : TarskiSet.{u})) (hy0 : y <ᵉ (∅ : TarskiSet.{u})) :
    x +ᵉ y <ᵉ (∅ : TarskiSet.{u}) := by
  have h1 : x +ᵉ y ≤ᵉ y := by
    have := lm12 hx (XREAL_0.real_isExtReal zero_isReal) hy hx0
    rwa [extAdd_comm ∅ y, th4 hy] at this
  exact ⟨XXREAL_0.th2 extAdd_isExtReal hy (XREAL_0.real_isExtReal zero_isReal) h1 hy0.1,
    fun heq => hy0.2 (XXREAL_0.th1 hy (XREAL_0.real_isExtReal zero_isReal) hy0.1 (heq ▸ h1))⟩

/-- Registration: non-negative + non-negative is non-negative. -/
theorem add_nonneg_nonneg {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y) :
    (∅ : TarskiSet.{u}) ≤ᵉ x +ᵉ y := by
  have h1 := lm12 (XREAL_0.real_isExtReal zero_isReal) hx hy hx0
  rw [extAdd_comm ∅ y, th4 hy] at h1
  exact XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) hy extAdd_isExtReal hy0 h1

/-- Registration: non-positive + non-positive is non-positive. -/
theorem add_nonpos_nonpos {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : x ≤ᵉ (∅ : TarskiSet.{u})) (hy0 : y ≤ᵉ (∅ : TarskiSet.{u})) :
    x +ᵉ y ≤ᵉ (∅ : TarskiSet.{u}) := by
  have h1 := lm12 hx (XREAL_0.real_isExtReal zero_isReal) hy hx0
  rw [extAdd_comm ∅ y, th4 hy] at h1
  exact XXREAL_0.th2 extAdd_isExtReal hy (XREAL_0.real_isExtReal zero_isReal) h1 hy0

/-- Registration: `-x` of non-positive is non-negative. -/
theorem neg_nonpos_nonneg {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : x ≤ᵉ (∅ : TarskiSet.{u})) :
    (∅ : TarskiSet.{u}) ≤ᵉ -ᵉ x := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extNeg_real hxr]; have h := (XREAL_1.th24 hxr zero_isReal).mp hx0; rwa [neg_zero_real] at h
  · exact absurd (XXREAL_0.th4 hx0) (real_ne_posInfty zero_isReal)
  · rw [extNeg_negInfty]; exact XXREAL_0.th3 _

/-- Registration: `-x` of non-negative is non-positive. -/
theorem neg_nonneg_nonpos {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) :
    -ᵉ x ≤ᵉ (∅ : TarskiSet.{u}) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extNeg_real hxr]
    have := XREAL_1.th58 (XREAL_0.neg_isReal hxr)
    -- use XREAL_1.th24 on 0 ≤ r → -r ≤ -0 = 0
    have h := (XREAL_1.th24 zero_isReal hxr).mp hx0
    rwa [neg_zero_real] at h
  · rw [extNeg_posInfty]; exact XXREAL_0.th5 _
  · exact absurd (XXREAL_0.th6 hx0) (real_ne_negInfty zero_isReal)

/-- Registration: `-x` of positive is negative. -/
theorem neg_pos_neg {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : (∅ : TarskiSet.{u}) <ᵉ x) :
    -ᵉ x <ᵉ (∅ : TarskiSet.{u}) := by
  refine ⟨neg_nonneg_nonpos hx hx0.1, fun h => hx0.2 ?_⟩
  have h2 := congrArg extNeg h
  rw [extNeg_involutive hx, extNeg_real zero_isReal, neg_zero_real] at h2
  exact h2.symm

/-- Registration: `-x` of negative is positive. -/
theorem neg_neg_pos {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : x <ᵉ (∅ : TarskiSet.{u})) :
    (∅ : TarskiSet.{u}) <ᵉ -ᵉ x := by
  refine ⟨neg_nonpos_nonneg hx hx0.1, fun h => hx0.2 ?_⟩
  have h2 := congrArg extNeg h.symm
  rw [extNeg_involutive hx, extNeg_real zero_isReal, neg_zero_real] at h2
  exact h2

/-- `XXREAL_3:Lm15` — `x ≤ y → -y ≤ -x`. -/
theorem lm15 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hxy : x ≤ᵉ y) :
    -ᵉ y ≤ᵉ -ᵉ x := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extNeg_real hxr, extNeg_real hyr]; exact (XREAL_1.th24 hxr hyr).mp hxy
    · rw [extNeg_posInfty]; exact XXREAL_0.th5 _
    · exact absurd (XXREAL_0.th6 hxy) (real_ne_negInfty hxr)
  · rw [XXREAL_0.th4 hxy]; exact ext_le_refl extNeg_isExtReal
  · rw [extNeg_negInfty]; exact XXREAL_0.th3 _

/-- `XXREAL_3:35` — `x ≤ y → x + z ≤ y + z`. -/
theorem th35 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x ≤ᵉ y) : x +ᵉ z ≤ᵉ y +ᵉ z := lm12 hx hy hz hxy

/-- `XXREAL_3:36` — `x ≤ y ∧ z ≤ w → x + z ≤ y + w`. -/
theorem th36 {x y z w : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hz : XXREAL_0.isExtReal z) (hw : XXREAL_0.isExtReal w)
    (hxy : x ≤ᵉ y) (hzw : z ≤ᵉ w) : x +ᵉ z ≤ᵉ y +ᵉ w := by
  have h1 := lm12 hx hy hz hxy
  have h2 := lm12 hz hw hy hzw
  rw [extAdd_comm z y, extAdd_comm w y] at h2
  exact XXREAL_0.th2 extAdd_isExtReal extAdd_isExtReal extAdd_isExtReal h1 h2

/-- `XXREAL_3:37` — `x ≤ y ∧ z ≤ w → x - w ≤ y - z`. -/
theorem th37 {x y z w : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hz : XXREAL_0.isExtReal z) (hw : XXREAL_0.isExtReal w)
    (hxy : x ≤ᵉ y) (hzw : z ≤ᵉ w) : x -ᵉ w ≤ᵉ y -ᵉ z :=
  th36 hx hy extNeg_isExtReal extNeg_isExtReal hxy (lm15 hz hw hzw)

/-- `XXREAL_3:38` — `x ≤ y ↔ -y ≤ -x`. -/
theorem th38 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    x ≤ᵉ y ↔ -ᵉ y ≤ᵉ -ᵉ x := by
  constructor
  · exact lm15 hx hy
  · intro h
    have h2 := lm15 extNeg_isExtReal extNeg_isExtReal h
    rwa [extNeg_involutive hx, extNeg_involutive hy] at h2

/-- `XXREAL_3:39` — `0 ≤ z → x ≤ x + z`. -/
theorem th39 {x z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z) (hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z) :
    x ≤ᵉ x +ᵉ z := by
  have h := lm12 (XREAL_0.real_isExtReal zero_isReal) hz hx hz0
  rwa [extAdd_comm ∅ x, th4 hx, extAdd_comm z x] at h

/-- `XXREAL_3:40` — `x ≤ y → 0 ≤ y - x`. -/
theorem th40 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hxy : x ≤ᵉ y) :
    (∅ : TarskiSet.{u}) ≤ᵉ y -ᵉ x := by
  have h := lm12 (z := -ᵉ x) hx hy extNeg_isExtReal hxy
  rwa [th7 hx] at h

/-- `XXREAL_3:41` — `x - y ≤ z → x ≤ z + y` under infinity side conditions. -/
theorem th41 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : z = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty → x ≤ᵉ ∅)
    (h2 : z = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty → x ≤ᵉ ∅)
    (hxyz : x -ᵉ y ≤ᵉ z) : x ≤ᵉ z +ᵉ y := by
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · have h := lm12 extSub_isExtReal hz (XREAL_0.real_isExtReal hyr) hxyz
    rwa [(th22 hyr hx).1] at h
  · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
    · rw [extAdd_posInfty_right (real_ne_negInfty hzr)]; exact XXREAL_0.th3 _
    · rw [lm1]; exact XXREAL_0.th3 _
    · rw [extAdd_negInfty_posInfty]; exact h1 ⟨rfl, rfl⟩
  · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
    · rw [extAdd_negInfty_right (real_ne_posInfty hzr)]
      rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · rw [(th14 (XREAL_0.real_isExtReal hxr) (real_ne_negInfty hxr)).2] at hxyz
        exact absurd (XXREAL_0.th4 hxyz) (real_ne_posInfty hzr)
      · rw [(th14 XXREAL_0.posInfty_isExtReal posInfty_ne_negInfty).2] at hxyz
        exact absurd (XXREAL_0.th4 hxyz) (real_ne_posInfty hzr)
      · exact ext_le_refl XXREAL_0.negInfty_isExtReal
    · rw [extAdd_posInfty_negInfty]; exact h2 ⟨rfl, rfl⟩
    · rw [lm2]
      rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · rw [(th14 (XREAL_0.real_isExtReal hxr) (real_ne_negInfty hxr)).2] at hxyz
        exact absurd (XXREAL_0.th4 hxyz) negInfty_ne_posInfty
      · rw [(th14 XXREAL_0.posInfty_isExtReal posInfty_ne_negInfty).2] at hxyz
        exact absurd (XXREAL_0.th4 hxyz) negInfty_ne_posInfty
      · exact ext_le_refl XXREAL_0.negInfty_isExtReal

/-- `XXREAL_3:42` — `x ≤ z + y → x - y ≤ z` under infinity side conditions. -/
theorem th42 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : x = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty → (∅ : TarskiSet.{u}) ≤ᵉ z)
    (h2 : x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty → (∅ : TarskiSet.{u}) ≤ᵉ z)
    (hxyz : x ≤ᵉ z +ᵉ y) : x -ᵉ y ≤ᵉ z := by
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · have h := lm12 (z := -ᵉ y) hx extAdd_isExtReal extNeg_isExtReal hxyz
    rwa [← def4, ← def4, (th22 hyr hz).2] at h
  · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · rw [(th13 (XREAL_0.real_isExtReal hxr) (real_ne_posInfty hxr)).2]; exact XXREAL_0.th5 _
    · rw [def4, extNeg_posInfty, extAdd_posInfty_negInfty]; exact h1 ⟨rfl, rfl⟩
    · rw [(th13 XXREAL_0.negInfty_isExtReal negInfty_ne_posInfty).2]; exact XXREAL_0.th5 _
  · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_negInfty_right (real_ne_posInfty hzr)] at hxyz
        exact absurd (XXREAL_0.th6 hxyz) (real_ne_negInfty hxr)
      · exact XXREAL_0.th3 _
      · rw [lm2] at hxyz; exact absurd (XXREAL_0.th6 hxyz) (real_ne_negInfty hxr)
    · rcases XXREAL_0.th14 hz with hzr | rfl | rfl
      · rw [extAdd_negInfty_right (real_ne_posInfty hzr)] at hxyz
        exact absurd (XXREAL_0.th6 hxyz) posInfty_ne_negInfty
      · exact XXREAL_0.th3 _
      · rw [lm2] at hxyz; exact absurd (XXREAL_0.th6 hxyz) posInfty_ne_negInfty
    · rw [def4, extNeg_negInfty, extAdd_negInfty_posInfty]; exact h2 ⟨rfl, rfl⟩

/-- `XXREAL_3:43` — For real `z`, `x < y → x + z < y + z ∧ x - z < y - z`. -/
theorem th43 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : z ∈ NUMBERS.REAL)
    (hxy : x <ᵉ y) : x +ᵉ z <ᵉ y +ᵉ z ∧ x -ᵉ z <ᵉ y -ᵉ z := by
  have hadd : ∀ w : TarskiSet.{u}, XREAL_0.isReal w → x +ᵉ w <ᵉ y +ᵉ w := fun w hw =>
    ⟨lm12 hx hy (XREAL_0.real_isExtReal hw) hxy.1, fun heq => by
      rw [extAdd_comm x w, extAdd_comm y w] at heq
      exact hxy.2 (th11 hw hx hy heq)⟩
  exact ⟨hadd z hz, hadd (-ᵉ z) (neg_real_isReal hz)⟩

/-- `XXREAL_3:44` — For non-negative `x, y, z`, `(x + y) + z = x + (y + z)`. -/
theorem th44 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y) (hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z) :
    (x +ᵉ y) +ᵉ z = x +ᵉ (y +ᵉ z) := by
  have hnx : x ≠ XXREAL_0.negInfty := fun h => real_ne_negInfty zero_isReal (XXREAL_0.th6 (h ▸ hx0))
  have hny : y ≠ XXREAL_0.negInfty := fun h => real_ne_negInfty zero_isReal (XXREAL_0.th6 (h ▸ hy0))
  have hnz : z ≠ XXREAL_0.negInfty := fun h => real_ne_negInfty zero_isReal (XXREAL_0.th6 (h ▸ hz0))
  exact th29 hx hy hz (fun ⟨_, h⟩ => hny h) (fun ⟨h, _⟩ => hnx h)
    (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hnz h; exact hny h)
    (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hnz h; exact hnx h)

/-- `XXREAL_3:45` — For real `x`, `y + x ≤ z ↔ y ≤ z - x`. -/
theorem th45 {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z) :
    y +ᵉ x ≤ᵉ z ↔ y ≤ᵉ z -ᵉ x := by
  constructor
  · intro h
    have h2 := lm12 (z := -ᵉ x) extAdd_isExtReal hz extNeg_isExtReal h
    rwa [← def4, ← def4, (th22 hx hy).2] at h2
  · intro h
    have h2 := lm12 hy extSub_isExtReal (XREAL_0.real_isExtReal hx) h
    rwa [(th22 hx hz).1] at h2

/-- `XXREAL_3:46` — `0 < x ∧ x < y → 0 < y - x`. -/
theorem th46 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : (∅ : TarskiSet.{u}) <ᵉ x) (hxy : x <ᵉ y) :
    (∅ : TarskiSet.{u}) <ᵉ y -ᵉ x := by
  have hxr : XREAL_0.isReal x := by
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · exact absurd (XXREAL_0.th4 hxy.1) (Ne.symm hxy.2)
    · exact absurd (XXREAL_0.th6 hx0.1) (real_ne_negInfty zero_isReal)
  have h := (th43 hx hy hxr hxy).2
  rwa [def4 x x, th7 hx] at h

/-- `XXREAL_3:47` — `0 ≤ x ∧ 0 ≤ z ∧ z + x < y → z < y - x`. -/
theorem th47 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z)
    (hlt : z +ᵉ x <ᵉ y) : z <ᵉ y -ᵉ x := by
  have hxr : XREAL_0.isReal x := by
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · have hzn : z ≠ XXREAL_0.negInfty := fun h => real_ne_negInfty zero_isReal (XXREAL_0.th6 (h ▸ hz0))
      rw [extAdd_posInfty_right hzn] at hlt
      exact absurd (XXREAL_0.th4 hlt.1) (Ne.symm hlt.2)
    · exact absurd (XXREAL_0.th6 hx0) (real_ne_negInfty zero_isReal)
  have h := (th43 extAdd_isExtReal hy hxr hlt).2
  rwa [(th22 hxr hz).2] at h

/-- `XXREAL_3:48` — `0 ≤ x ∧ 0 ≤ z ∧ z + x < y → z ≤ y`. -/
theorem th48 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (_hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z)
    (hlt : z +ᵉ x <ᵉ y) : z ≤ᵉ y :=
  XXREAL_0.th2 hz extAdd_isExtReal hy (th39 hz hx hx0) hlt.1

/-- `XXREAL_3:49` — `0 ≤ x ∧ x < z → ∃ y ∈ REAL, 0 < y ∧ x + y < z`. -/
theorem th49 {x z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxz : x <ᵉ z) :
    ∃ y : TarskiSet.{u}, XREAL_0.isReal y ∧ (∅ : TarskiSet.{u}) <ᵉ y ∧ x +ᵉ y <ᵉ z := by
  have hxr : XREAL_0.isReal x := by
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · exact absurd (XXREAL_0.th4 hxz.1) (Ne.symm hxz.2)
    · exact absurd (XXREAL_0.th6 hx0) (real_ne_negInfty zero_isReal)
  obtain ⟨w, hwr, hxw, hwz⟩ := th3 hx hz hxz
  refine ⟨w -ᶜ x, XREAL_0.sub_isReal hwr hxr, ?_, ?_⟩
  · have h := (th43 hx (XREAL_0.real_isExtReal hwr) hxr hxw).2
    rw [def4 x x, th7 hx, extSub_real hwr hxr] at h
    exact h
  · rw [extAdd_real hxr (XREAL_0.sub_isReal hwr hxr),
        XCMPLX_0.add_comm (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex (XREAL_0.sub_isReal hwr hxr)),
        (XCMPLX_1.th27 (XREAL_0.real_isComplex hwr) (XREAL_0.real_isComplex hxr)).symm]
    exact hwz

/-- `XXREAL_3:50` — `0 < x → ∃ y ∈ REAL, 0 < y ∧ y + y < x`. -/
theorem th50 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : (∅ : TarskiSet.{u}) <ᵉ x) :
    ∃ y : TarskiSet.{u}, XREAL_0.isReal y ∧ (∅ : TarskiSet.{u}) <ᵉ y ∧ y +ᵉ y <ᵉ x := by
  obtain ⟨w, hwr, h0w, hwx⟩ := th3 (XREAL_0.real_isExtReal zero_isReal) hx hx0
  have h2pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    have h1 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := zero_lt_one
    have h2 : FUNCT_3.one <ᵉ XCMPLX_1.two := by
      have heq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
        have hmul := XCMPLX_1.th11 (XREAL_0.real_isComplex one_isReal)
        have hm1 : XCMPLX_1.two *ᶜ FUNCT_3.one = XCMPLX_1.two := by
          rw [XCMPLX_0.mul_real two_isReal one_isReal]
          exact ARYTM_0.th19 two_isReal one_isReal rfl
        rw [hm1] at hmul; exact hmul
      rw [heq]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one
    exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal one_isReal)
             (XREAL_0.real_isExtReal two_isReal) h1.1 h2.1,
           fun heq => h1.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal one_isReal) h1.1 (heq ▸ h2.1))⟩
  have hyr : XREAL_0.isReal (w /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hwr two_isReal
  refine ⟨w /ᶜ XCMPLX_1.two, hyr, XREAL_1.th139 hwr two_isReal h0w h2pos, ?_⟩
  rw [extAdd_real hyr hyr, XCMPLX_1.th65 (XREAL_0.real_isComplex hwr)]
  exact hwx

/-- `XXREAL_3:51` — `x < y ∧ x < +∞ ∧ -∞ < y → 0 < y - x`. -/
theorem th51 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxy : x <ᵉ y) (_hxp : x <ᵉ XXREAL_0.posInfty) (hny : XXREAL_0.negInfty <ᵉ y) :
    (∅ : TarskiSet.{u}) <ᵉ y -ᵉ x := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · have h := (th43 hx hy hxr hxy).2
    rwa [def4 x x, th7 hx] at h
  · exact absurd rfl _hxp.2
  · rw [(th14 hy (Ne.symm hny.2)).2]; exact posInfty_isPositive

/-- `XXREAL_3:52` — `x + y < z` (not opposite infinities) implies `x ≠ +∞ ∧ y ≠ +∞ ∧ z ≠ -∞ ∧ x < z - y`. -/
theorem th52 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hno : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty ∨
              x = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty))
    (hlt : x +ᵉ y <ᵉ z) :
    x ≠ XXREAL_0.posInfty ∧ y ≠ XXREAL_0.posInfty ∧ z ≠ XXREAL_0.negInfty ∧ x <ᵉ z -ᵉ y := by
  have hxp : x ≠ XXREAL_0.posInfty := by
    rintro rfl
    have hyn : y ≠ XXREAL_0.negInfty := fun h => hno (Or.inl ⟨rfl, h⟩)
    rw [extAdd_posInfty_left hyn] at hlt
    exact hlt.2 (XXREAL_0.th4 hlt.1).symm
  have hyp : y ≠ XXREAL_0.posInfty := by
    rintro rfl
    have hxn : x ≠ XXREAL_0.negInfty := fun h => hno (Or.inr ⟨h, rfl⟩)
    rw [extAdd_posInfty_right hxn] at hlt
    exact hlt.2 (XXREAL_0.th4 hlt.1).symm
  have hzn : z ≠ XXREAL_0.negInfty := by
    rintro rfl; exact hlt.2 (XXREAL_0.th6 hlt.1)
  refine ⟨hxp, hyp, hzn, ?_⟩
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · have h := (th43 extAdd_isExtReal hz hyr hlt).2
    rwa [(th22 hyr hx).2] at h
  · exact absurd rfl hyp
  · rw [(th14 hz hzn).2]
    exact ⟨XXREAL_0.th3 x, hxp⟩

/-- `XXREAL_3:53` — `x < z - y` (not same infinities) implies `x ≠ +∞ ∧ y ≠ +∞ ∧ z ≠ -∞ ∧ x + y < z`. -/
theorem th53 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hno : ¬ (z = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty ∨
              z = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty))
    (hlt : x <ᵉ z -ᵉ y) :
    x ≠ XXREAL_0.posInfty ∧ y ≠ XXREAL_0.posInfty ∧ z ≠ XXREAL_0.negInfty ∧ x +ᵉ y <ᵉ z := by
  have hxp : x ≠ XXREAL_0.posInfty := by
    rintro rfl; exact hlt.2 (XXREAL_0.th4 hlt.1).symm
  have hyp : y ≠ XXREAL_0.posInfty := by
    rintro rfl
    have hzp : z ≠ XXREAL_0.posInfty := fun h => hno (Or.inl ⟨h, rfl⟩)
    rw [(th13 hz hzp).2] at hlt
    exact hlt.2 (XXREAL_0.th6 hlt.1)
  have hzn : z ≠ XXREAL_0.negInfty := by
    rintro rfl
    have hyn : y ≠ XXREAL_0.negInfty := fun h => hno (Or.inr ⟨rfl, h⟩)
    rw [(th14 hy hyn).1] at hlt
    exact hlt.2 (XXREAL_0.th6 hlt.1)
  refine ⟨hxp, hyp, hzn, ?_⟩
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · have h := (th43 hx extSub_isExtReal hyr hlt).1
    rwa [(th22 hyr hz).1] at h
  · exact absurd rfl hyp
  · rw [extAdd_negInfty_right hxp]
    exact ⟨XXREAL_0.th5 z, Ne.symm hzn⟩

/-- `XXREAL_3:54` — `x - y < z` (not same infinities) implies `x ≠ +∞ ∧ y ≠ -∞ ∧ z ≠ -∞ ∧ x < z + y`. -/
theorem th54 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hno : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty ∨
              x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty))
    (hlt : x -ᵉ y <ᵉ z) :
    x ≠ XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty ∧ z ≠ XXREAL_0.negInfty ∧ x <ᵉ z +ᵉ y := by
  have h := th52 hx extNeg_isExtReal hz
    (by rintro (⟨rfl, hny⟩ | ⟨rfl, hny⟩)
        · exact hno (Or.inl ⟨rfl, (th23 hy).1.mpr hny⟩)
        · exact hno (Or.inr ⟨rfl, (th23 hy).2.mpr hny⟩))
    hlt
  refine ⟨h.1, fun hy' => h.2.1 ((th23 hy).2.mp hy'), h.2.2.1, ?_⟩
  have hlt' := h.2.2.2
  rwa [def4 z (-ᵉ y), extNeg_involutive hy] at hlt'

/-- `XXREAL_3:55` — `x < z + y` (not opposite infinities) implies `x ≠ +∞ ∧ y ≠ -∞ ∧ z ≠ -∞ ∧ x - y < z`. -/
theorem th55 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hno : ¬ (z = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty ∨
              z = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty))
    (hlt : x <ᵉ z +ᵉ y) :
    x ≠ XXREAL_0.posInfty ∧ y ≠ XXREAL_0.negInfty ∧ z ≠ XXREAL_0.negInfty ∧ x -ᵉ y <ᵉ z := by
  have hlt' : x <ᵉ z -ᵉ (-ᵉ y) := by rwa [def4, extNeg_involutive hy]
  have h := th53 hx extNeg_isExtReal hz
    (by rintro (⟨rfl, hny⟩ | ⟨rfl, hny⟩)
        · exact hno (Or.inl ⟨rfl, (th23 hy).2.mpr hny⟩)
        · exact hno (Or.inr ⟨rfl, (th23 hy).1.mpr hny⟩))
    hlt'
  exact ⟨h.1, fun hy' => h.2.1 ((th23 hy).2.mp hy'), h.2.2.1, h.2.2.2⟩

/-- `XXREAL_3:56` — `x + y ≤ z` (with infinity guards) implies `y ≠ +∞ ∧ x ≤ z - y`. -/
theorem th56 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hno : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty ∨
              x = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty ∨
              y = XXREAL_0.posInfty ∧ z = XXREAL_0.posInfty ∨
              y = XXREAL_0.negInfty ∧ z = XXREAL_0.negInfty))
    (hle : x +ᵉ y ≤ᵉ z) : y ≠ XXREAL_0.posInfty ∧ x ≤ᵉ z -ᵉ y := by
  have hyp : y ≠ XXREAL_0.posInfty := by
    rintro rfl
    have hxn : x ≠ XXREAL_0.negInfty := fun h => hno (Or.inr (Or.inl ⟨h, rfl⟩))
    rw [extAdd_posInfty_right hxn] at hle
    exact hno (Or.inr (Or.inr (Or.inl ⟨rfl, XXREAL_0.th4 hle⟩)))
  refine ⟨hyp, ?_⟩
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · exact (th45 hyr hx hz).mp hle
  · exact absurd rfl hyp
  · have hzn : z ≠ XXREAL_0.negInfty := fun h => hno (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
    rw [(th14 hz hzn).2]; exact XXREAL_0.th3 x

/-- `XXREAL_3:57` — `x ≤ z - y` (with infinity guards) implies `y ≠ +∞ ∧ x + y ≤ z`. -/
theorem th57 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.negInfty))
    (h2 : ¬ (x = XXREAL_0.negInfty ∧ y = XXREAL_0.posInfty))
    (h3 : ¬ (y = XXREAL_0.posInfty ∧ z = XXREAL_0.posInfty))
    (hle : x ≤ᵉ z -ᵉ y) : y ≠ XXREAL_0.posInfty ∧ x +ᵉ y ≤ᵉ z := by
  have hyp : y ≠ XXREAL_0.posInfty := by
    rintro rfl
    have hzp : z ≠ XXREAL_0.posInfty := fun h => h3 ⟨rfl, h⟩
    rw [(th13 hz hzp).2] at hle
    exact h2 ⟨XXREAL_0.th6 hle, rfl⟩
  refine ⟨hyp, ?_⟩
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · exact (th45 hyr hx hz).mpr hle
  · exact absurd rfl hyp
  · have hxp : x ≠ XXREAL_0.posInfty := fun h => h1 ⟨h, rfl⟩
    rw [extAdd_negInfty_right hxp]; exact XXREAL_0.th5 z

/-- `XXREAL_3:58` — `x - y ≤ z` (with infinity guards) implies `y ≠ -∞`. -/
theorem th58 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (_hz : XXREAL_0.isExtReal z)
    (hno : ¬ (x = XXREAL_0.posInfty ∧ y = XXREAL_0.posInfty ∨
              x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty ∨
              y = XXREAL_0.posInfty ∧ z = XXREAL_0.negInfty ∨
              y = XXREAL_0.negInfty ∧ z = XXREAL_0.posInfty))
    (hle : x -ᵉ y ≤ᵉ z) : y ≠ XXREAL_0.negInfty := by
  rintro rfl
  have hxn : x ≠ XXREAL_0.negInfty := fun h => hno (Or.inr (Or.inl ⟨h, rfl⟩))
  rw [(th14 hx hxn).2] at hle
  exact hno (Or.inr (Or.inr (Or.inr ⟨rfl, XXREAL_0.th4 hle⟩)))

/-- `XXREAL_3:59` — `x ≤ z + y` (with infinity guards) implies `y ≠ -∞`. -/
theorem th59 {x y z : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y)
    (h1 : ¬ (x = XXREAL_0.negInfty ∧ y = XXREAL_0.negInfty))
    (h2 : ¬ (y = XXREAL_0.negInfty ∧ z = XXREAL_0.posInfty))
    (hle : x ≤ᵉ z +ᵉ y) : y ≠ XXREAL_0.negInfty := by
  rintro rfl
  have hzp : z ≠ XXREAL_0.posInfty := fun h => h2 ⟨rfl, h⟩
  rw [extAdd_negInfty_right hzp] at hle
  exact h1 ⟨XXREAL_0.th6 hle, rfl⟩

/-- `XXREAL_3:60` — `(x ≤ -y → y ≤ -x) ∧ (-x ≤ y → -y ≤ x)`. -/
theorem th60 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    (x ≤ᵉ -ᵉ y → y ≤ᵉ -ᵉ x) ∧ (-ᵉ x ≤ᵉ y → -ᵉ y ≤ᵉ x) := by
  constructor
  · intro h
    have h2 := lm15 hx extNeg_isExtReal h
    rwa [extNeg_involutive hy] at h2
  · intro h
    have h2 := lm15 extNeg_isExtReal hy h
    rwa [extNeg_involutive hx] at h2

/-- `XXREAL_3:61` — `(∀ e ∈ REAL, 0 < e → x < y + e) → x ≤ y`. -/
theorem th61 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : ∀ e : TarskiSet.{u}, XREAL_0.isReal e → (∅ : TarskiSet.{u}) <ᵉ e → x <ᵉ y +ᵉ e) :
    x ≤ᵉ y := by
  exact Classical.byContradiction fun hnot => by
    have hyx : y <ᵉ x := (ext_not_le hx hy).mp hnot
    rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · have hdif_r : XREAL_0.isReal (x -ᶜ y) := XREAL_0.sub_isReal hxr hyr
        have hdif_pos : (∅ : TarskiSet.{u}) <ᵉ x -ᶜ y := by
          have := (th43 hy hx hyr hyx).2
          rwa [def4 y y, th7 hy, extSub_real hxr hyr] at this
        have hlt := h (x -ᶜ y) hdif_r hdif_pos
        rw [extAdd_real hyr hdif_r,
            XCMPLX_0.add_comm (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hdif_r),
            (XCMPLX_1.th27 (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex hyr)).symm] at hlt
        exact hlt.2 rfl
      · have hlt := h FUNCT_3.one one_isReal zero_lt_one
        rw [extAdd_real hyr one_isReal] at hlt
        exact hlt.2 (XXREAL_0.th4 hlt.1).symm
      · exact absurd (XXREAL_0.th6 hyx.1) (real_ne_negInfty hyr)
    · exact hyx.2 (XXREAL_0.th4 hyx.1).symm
    · have hlt := h FUNCT_3.one one_isReal zero_lt_one
      rw [extAdd_negInfty_left (real_ne_posInfty one_isReal)] at hlt
      exact hlt.2 (XXREAL_0.th6 hlt.1)

/-- `XXREAL_3:62` — `t ≠ -∞ ∧ t ≠ +∞ ∧ x < y → x + t < y + t`. -/
theorem th62 {x y t : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (ht : XXREAL_0.isExtReal t)
    (htn : t ≠ XXREAL_0.negInfty) (htp : t ≠ XXREAL_0.posInfty) (hxy : x <ᵉ y) :
    x +ᵉ t <ᵉ y +ᵉ t := by
  have htr : XREAL_0.isReal t := by
    rcases XXREAL_0.th14 ht with hr | rfl | rfl
    · exact hr
    · exact absurd rfl htp
    · exact absurd rfl htn
  exact (th43 hx hy htr hxy).1

/-- `XXREAL_3:63` — `t ≠ -∞ ∧ t ≠ +∞ ∧ x < y → x - t < y - t`. -/
theorem th63 {x y t : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (ht : XXREAL_0.isExtReal t)
    (htn : t ≠ XXREAL_0.negInfty) (htp : t ≠ XXREAL_0.posInfty) (hxy : x <ᵉ y) :
    x -ᵉ t <ᵉ y -ᵉ t := by
  have htr : XREAL_0.isReal t := by
    rcases XXREAL_0.th14 ht with hr | rfl | rfl
    · exact hr
    · exact absurd rfl htp
    · exact absurd rfl htn
  exact (th43 hx hy htr hxy).2

/-- `XXREAL_3:64` — `x < y ∧ w < z → x + w < y + z`. -/
theorem th64 {x y w z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hw : XXREAL_0.isExtReal w) (hz : XXREAL_0.isExtReal z)
    (hxy : x <ᵉ y) (hwz : w <ᵉ z) : x +ᵉ w <ᵉ y +ᵉ z := by
  have hxp : x ≠ XXREAL_0.posInfty := by rintro rfl; exact hxy.2 (XXREAL_0.th4 hxy.1).symm
  have hwp : w ≠ XXREAL_0.posInfty := by rintro rfl; exact hwz.2 (XXREAL_0.th4 hwz.1).symm
  have hyn : y ≠ XXREAL_0.negInfty := by rintro rfl; exact hxy.2 (XXREAL_0.th6 hxy.1)
  have hzn : z ≠ XXREAL_0.negInfty := by rintro rfl; exact hwz.2 (XXREAL_0.th6 hwz.1)
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hw with hwr | rfl | rfl
    · have h1 := (th43 hx hy hwr hxy).1
      have h2 := lm12 hw hz hy hwz.1
      rw [extAdd_comm w y, extAdd_comm z y] at h2
      exact ⟨XXREAL_0.th2 extAdd_isExtReal extAdd_isExtReal extAdd_isExtReal h1.1 h2,
        fun heq => h1.2 (XXREAL_0.th1 extAdd_isExtReal extAdd_isExtReal h1.1 (heq ▸ h2))⟩
    · exact absurd rfl hwp
    · rw [extAdd_negInfty_right hxp]
      refine ⟨XXREAL_0.th5 _, fun heq => ?_⟩
      rcases lm9 hy hz heq.symm with rfl | rfl
      · exact hyn rfl
      · exact hzn rfl
  · exact absurd rfl hxp
  · rw [extAdd_negInfty_left hwp]
    refine ⟨XXREAL_0.th5 _, fun heq => ?_⟩
    rcases lm9 hy hz heq.symm with rfl | rfl
    · exact hyn rfl
    · exact hzn rfl

/-- `XXREAL_3:65` — `0 ≤ x ∧ z + x ≤ y → z ≤ y`. -/
theorem th65 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hle : z +ᵉ x ≤ᵉ y) : z ≤ᵉ y :=
  XXREAL_0.th2 hz extAdd_isExtReal hy (th39 hz hx hx0) hle


/-! ## `XXREAL_3:def 5`–`def 6`: Extended real multiplication, inversion, division -/

private theorem real_mul_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real hr zero_isReal]
  exact ARYTM_0.th12 hr zero_isReal rfl

private theorem real_zero_mul {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∅ *ᶜ r = ∅ := by
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hr)]
  exact real_mul_zero hr

private theorem real_mul_one {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r *ᶜ FUNCT_3.one = r := by
  rw [XCMPLX_0.mul_real hr one_isReal]
  exact ARYTM_0.th19 hr one_isReal rfl

private theorem real_one_mul {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    FUNCT_3.one *ᶜ r = r := by
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex hr)]
  exact real_mul_one hr

private theorem two_eq_one_add_one :
    (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h := XCMPLX_1.th11 (XREAL_0.real_isComplex one_isReal)
  rw [real_mul_one two_isReal] at h
  exact h

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]
  exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal one_isReal)
           (XREAL_0.real_isExtReal (XREAL_0.add_isReal one_isReal one_isReal))
           zero_lt_one.1 (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1,
         fun heq => zero_lt_one.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal)
           (XREAL_0.real_isExtReal one_isReal) zero_lt_one.1
           (heq ▸ (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1))⟩

private theorem ext_trichotomy {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    XXREAL_0.isPositive x ∨ x = ∅ ∨ XXREAL_0.isNegative x := by
  rcases ext_le_total (XREAL_0.real_isExtReal zero_isReal) hx with h0x | hx0
  · by_cases h : x = ∅
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨h0x, Ne.symm h⟩
  · by_cases h : x = ∅
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hx0, h⟩)

private theorem pos_isExtReal {y : TarskiSet.{u}} (hp : XXREAL_0.isPositive y) :
    XXREAL_0.isExtReal y := by
  have h := hp.1
  unfold XXREAL_0.le at h
  have h0P : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.1
  have h0N : (∅ : TarskiSet.{u}) ∉ ARYTM_0.negSet := XREAL_0.lm7
  open Classical in
  by_cases hyP : y ∈ ARYTM_2.REALplus
  · exact XREAL_0.real_isExtReal (ARYTM_0.th1 _ hyP)
  · rw [ite_eq_right (fun h1 => hyP h1.2), ite_eq_right (fun h1 => h0N h1.1)] at h
    rcases h with ⟨_, h0⟩ | h0 | rfl
    · exact absurd h0 h0N
    · exact absurd h0 (real_ne_negInfty zero_isReal)
    · exact XXREAL_0.posInfty_isExtReal

private theorem not_pos_and_neg {x : TarskiSet.{u}} (_hx : XXREAL_0.isExtReal x)
    (hp : XXREAL_0.isPositive x) (hn : XXREAL_0.isNegative x) : False :=
  hp.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal) (pos_isExtReal hp) hp.1 hn.1)

/-- `XXREAL_3:def 5` — Extended real multiplication `x * y`. -/
noncomputable def extMul (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if XREAL_0.isReal x ∧ XREAL_0.isReal y then x *ᶜ y
  else if (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
          ((XXREAL_0.isPositive x ∧ XXREAL_0.isPositive y) ∨
           (XXREAL_0.isNegative x ∧ XXREAL_0.isNegative y)) then XXREAL_0.posInfty
  else if (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
          ((XXREAL_0.isPositive x ∧ XXREAL_0.isNegative y) ∨
           (XXREAL_0.isNegative x ∧ XXREAL_0.isPositive y)) then XXREAL_0.negInfty
  else ∅

local infixl:70 " *ᵉ " => extMul

theorem extMul_isExtReal {x y : TarskiSet.{u}} : XXREAL_0.isExtReal (x *ᵉ y) := by
  unfold extMul
  open Classical in
  by_cases h1 : XREAL_0.isReal x ∧ XREAL_0.isReal y
  · rw [ite_eq_left h1]; exact XREAL_0.real_isExtReal (XREAL_0.mul_isReal h1.1 h1.2)
  · rw [ite_eq_right h1]
    by_cases h2 : (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
                  ((XXREAL_0.isPositive x ∧ XXREAL_0.isPositive y) ∨
                   (XXREAL_0.isNegative x ∧ XXREAL_0.isNegative y))
    · rw [ite_eq_left h2]; exact XXREAL_0.posInfty_isExtReal
    · rw [ite_eq_right h2]
      by_cases h3 : (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
                    ((XXREAL_0.isPositive x ∧ XXREAL_0.isNegative y) ∨
                     (XXREAL_0.isNegative x ∧ XXREAL_0.isPositive y))
      · rw [ite_eq_left h3]; exact XXREAL_0.negInfty_isExtReal
      · rw [ite_eq_right h3]; exact XREAL_0.real_isExtReal zero_isReal

theorem extMul_comm (x y : TarskiSet.{u}) : x *ᵉ y = y *ᵉ x := by
  unfold extMul
  open Classical in
  by_cases h1 : XREAL_0.isReal x ∧ XREAL_0.isReal y
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩]
    exact XCMPLX_0.mul_comm (XREAL_0.real_isComplex h1.1) (XREAL_0.real_isComplex h1.2)
  · have h1' : ¬ (XREAL_0.isReal y ∧ XREAL_0.isReal x) := fun h => h1 ⟨h.2, h.1⟩
    rw [ite_eq_right h1, ite_eq_right h1']
    have h2iff :
        ((¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
         ((XXREAL_0.isPositive x ∧ XXREAL_0.isPositive y) ∨
          (XXREAL_0.isNegative x ∧ XXREAL_0.isNegative y))) ↔
        ((¬ XREAL_0.isReal y ∨ ¬ XREAL_0.isReal x) ∧
         ((XXREAL_0.isPositive y ∧ XXREAL_0.isPositive x) ∨
          (XXREAL_0.isNegative y ∧ XXREAL_0.isNegative x))) :=
      ⟨fun ⟨a, b⟩ => ⟨a.symm, b.elim (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩)⟩,
       fun ⟨a, b⟩ => ⟨a.symm, b.elim (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩)⟩⟩
    have h3iff :
        ((¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
         ((XXREAL_0.isPositive x ∧ XXREAL_0.isNegative y) ∨
          (XXREAL_0.isNegative x ∧ XXREAL_0.isPositive y))) ↔
        ((¬ XREAL_0.isReal y ∨ ¬ XREAL_0.isReal x) ∧
         ((XXREAL_0.isPositive y ∧ XXREAL_0.isNegative x) ∨
          (XXREAL_0.isNegative y ∧ XXREAL_0.isPositive x))) :=
      ⟨fun ⟨a, b⟩ => ⟨a.symm, b.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩)⟩,
       fun ⟨a, b⟩ => ⟨a.symm, b.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩)⟩⟩
    by_cases h2 : (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
                  ((XXREAL_0.isPositive x ∧ XXREAL_0.isPositive y) ∨
                   (XXREAL_0.isNegative x ∧ XXREAL_0.isNegative y))
    · rw [ite_eq_left h2, ite_eq_left (h2iff.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt h2iff.mpr h2)]
      by_cases h3 : (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
                    ((XXREAL_0.isPositive x ∧ XXREAL_0.isNegative y) ∨
                     (XXREAL_0.isNegative x ∧ XXREAL_0.isPositive y))
      · rw [ite_eq_left h3, ite_eq_left (h3iff.mp h3)]
      · rw [ite_eq_right h3, ite_eq_right (mt h3iff.mpr h3)]

theorem extMul_real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    x *ᵉ y = x *ᶜ y := by
  unfold extMul; open Classical in rw [ite_eq_left ⟨hx, hy⟩]

theorem extMul_posInfty_pos {y : TarskiSet.{u}} (hy : XXREAL_0.isPositive y) :
    XXREAL_0.posInfty *ᵉ y = XXREAL_0.posInfty := by
  unfold extMul
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.posInfty_not_real h.1),
      ite_eq_left ⟨Or.inl XREAL_0.posInfty_not_real, Or.inl ⟨posInfty_isPositive, hy⟩⟩]

theorem extMul_posInfty_neg {y : TarskiSet.{u}} (hy : XXREAL_0.isNegative y) :
    XXREAL_0.posInfty *ᵉ y = XXREAL_0.negInfty := by
  unfold extMul
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.posInfty_not_real h.1)]
  rw [ite_eq_right (by
    rintro ⟨_, ⟨_, hp⟩ | ⟨hn, _⟩⟩
    · exact not_pos_and_neg (pos_isExtReal hp) hp hy
    · exact not_pos_and_neg XXREAL_0.posInfty_isExtReal posInfty_isPositive hn)]
  rw [ite_eq_left ⟨Or.inl XREAL_0.posInfty_not_real, Or.inl ⟨posInfty_isPositive, hy⟩⟩]

theorem extMul_negInfty_pos {y : TarskiSet.{u}} (hy : XXREAL_0.isPositive y) :
    XXREAL_0.negInfty *ᵉ y = XXREAL_0.negInfty := by
  unfold extMul
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.negInfty_not_real h.1)]
  rw [ite_eq_right (by
    rintro ⟨_, ⟨hp, _⟩ | ⟨_, hn⟩⟩
    · exact not_pos_and_neg XXREAL_0.negInfty_isExtReal hp negInfty_isNegative
    · exact not_pos_and_neg (pos_isExtReal hy) hy hn)]
  rw [ite_eq_left ⟨Or.inl XREAL_0.negInfty_not_real, Or.inr ⟨negInfty_isNegative, hy⟩⟩]

theorem extMul_negInfty_neg {y : TarskiSet.{u}} (hy : XXREAL_0.isNegative y) :
    XXREAL_0.negInfty *ᵉ y = XXREAL_0.posInfty := by
  unfold extMul
  open Classical in
  rw [ite_eq_right (fun h => XREAL_0.negInfty_not_real h.1),
      ite_eq_left ⟨Or.inl XREAL_0.negInfty_not_real, Or.inr ⟨negInfty_isNegative, hy⟩⟩]

/-- `XXREAL_3:Lm16` — `x * 0 = 0`. -/
theorem lm16 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x *ᵉ ∅ = ∅ := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extMul_real hxr zero_isReal, real_mul_zero hxr]
  · unfold extMul
    open Classical in
    rw [ite_eq_right (fun h => XREAL_0.posInfty_not_real h.1)]
    rw [ite_eq_right (by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩; exact h.2 rfl; exact h.2 rfl)]
    rw [ite_eq_right (by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩; exact h.2 rfl; exact h.2 rfl)]
  · unfold extMul
    open Classical in
    rw [ite_eq_right (fun h => XREAL_0.negInfty_not_real h.1)]
    rw [ite_eq_right (by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩; exact h.2 rfl; exact h.2 rfl)]
    rw [ite_eq_right (by rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩; exact h.2 rfl; exact h.2 rfl)]

theorem extMul_zero_left {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : ∅ *ᵉ x = ∅ := by
  rw [extMul_comm]; exact lm16 hx

/-- `XXREAL_3:def 5` characterization. -/
theorem def5 {x y z : TarskiSet.{u}} :
    z = x *ᵉ y ↔
      open Classical in
      if XREAL_0.isReal x ∧ XREAL_0.isReal y then
        ∃ a b : TarskiSet.{u}, XCMPLX_0.isComplex a ∧ XCMPLX_0.isComplex b ∧
          x = a ∧ y = b ∧ z = a *ᶜ b
      else if (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
              ((XXREAL_0.isPositive x ∧ XXREAL_0.isPositive y) ∨
               (XXREAL_0.isNegative x ∧ XXREAL_0.isNegative y)) then z = XXREAL_0.posInfty
      else if (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
              ((XXREAL_0.isPositive x ∧ XXREAL_0.isNegative y) ∨
               (XXREAL_0.isNegative x ∧ XXREAL_0.isPositive y)) then z = XXREAL_0.negInfty
      else z = ∅ := by
  unfold extMul
  open Classical in
  by_cases h1 : XREAL_0.isReal x ∧ XREAL_0.isReal y
  · rw [ite_eq_left h1, ite_eq_left h1]
    constructor
    · intro h; exact ⟨x, y, XREAL_0.real_isComplex h1.1, XREAL_0.real_isComplex h1.2, rfl, rfl, h⟩
    · rintro ⟨a, b, _, _, rfl, rfl, h⟩; exact h
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
                  ((XXREAL_0.isPositive x ∧ XXREAL_0.isPositive y) ∨
                   (XXREAL_0.isNegative x ∧ XXREAL_0.isNegative y))
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : (¬ XREAL_0.isReal x ∨ ¬ XREAL_0.isReal y) ∧
                    ((XXREAL_0.isPositive x ∧ XXREAL_0.isNegative y) ∨
                     (XXREAL_0.isNegative x ∧ XXREAL_0.isPositive y))
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]

/-- `XXREAL_3:def 6` — Extended real reciprocal `x"`. -/
noncomputable def extInv (x : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if XREAL_0.isReal x then XCMPLX_0.inv x else ∅

theorem extInv_isExtReal {x : TarskiSet.{u}} : XXREAL_0.isExtReal (extInv x) := by
  unfold extInv
  open Classical in
  by_cases h : XREAL_0.isReal x
  · rw [ite_eq_left h]; exact XREAL_0.real_isExtReal (XREAL_0.inv_isReal h)
  · rw [ite_eq_right h]; exact XREAL_0.real_isExtReal zero_isReal

theorem extInv_real {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : extInv x = XCMPLX_0.inv x := by
  unfold extInv; open Classical in rw [ite_eq_left hx]

theorem extInv_nonreal {x : TarskiSet.{u}} (hx : ¬ XREAL_0.isReal x) : extInv x = ∅ := by
  unfold extInv; open Classical in rw [ite_eq_right hx]

/-- `XXREAL_3:def 6` characterization. -/
theorem def6 {x z : TarskiSet.{u}} :
    z = extInv x ↔
      open Classical in
      if XREAL_0.isReal x then ∃ a : TarskiSet.{u}, XCMPLX_0.isComplex a ∧ x = a ∧ z = XCMPLX_0.inv a
      else z = ∅ := by
  unfold extInv
  open Classical in
  by_cases h : XREAL_0.isReal x
  · rw [ite_eq_left h, ite_eq_left h]
    constructor
    · intro hz; exact ⟨x, XREAL_0.real_isComplex h, rfl, hz⟩
    · rintro ⟨a, _, rfl, hz⟩; exact hz
  · rw [ite_eq_right h, ite_eq_right h]

/-- Extended real division `x / y = x * y"`. -/
noncomputable def extDiv (x y : TarskiSet.{u}) : TarskiSet.{u} := x *ᵉ extInv y

local infixl:70 " /ᵉ " => extDiv

theorem extDiv_def (x y : TarskiSet.{u}) : x /ᵉ y = x *ᵉ extInv y := rfl

theorem extDiv_isExtReal {x y : TarskiSet.{u}} : XXREAL_0.isExtReal (x /ᵉ y) := extMul_isExtReal

theorem extDiv_real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    x /ᵉ y = x /ᶜ y := by
  rw [extDiv_def, extInv_real hy, extMul_real hx (XREAL_0.inv_isReal hy)]
  rfl

/-! ## Multiplication/inversion/division registrations and `Lm17`–`Lm21` -/

theorem mul_pos_neg_neg {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hpx : XXREAL_0.isPositive x) (hny : XXREAL_0.isNegative y) :
    XXREAL_0.isNegative (x *ᵉ y) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extMul_real hxr hyr]; exact XREAL_1.th132 hxr hyr hpx hny
    · exact False.elim (not_pos_and_neg XXREAL_0.posInfty_isExtReal posInfty_isPositive hny)
    · rw [extMul_comm, extMul_negInfty_pos hpx]; exact negInfty_isNegative
  · rw [extMul_posInfty_neg hny]; exact negInfty_isNegative
  · exact False.elim (not_pos_and_neg XXREAL_0.negInfty_isExtReal hpx negInfty_isNegative)

theorem mul_pos_pos_pos {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hpx : XXREAL_0.isPositive x) (hpy : XXREAL_0.isPositive y) :
    XXREAL_0.isPositive (x *ᵉ y) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extMul_real hxr hyr]; exact XREAL_1.th129 hxr hyr hpx hpy
    · rw [extMul_comm, extMul_posInfty_pos hpx]; exact posInfty_isPositive
    · exact False.elim (not_pos_and_neg XXREAL_0.negInfty_isExtReal hpy negInfty_isNegative)
  · rw [extMul_posInfty_pos hpy]; exact posInfty_isPositive
  · exact False.elim (not_pos_and_neg XXREAL_0.negInfty_isExtReal hpx negInfty_isNegative)

theorem mul_neg_neg_pos {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hnx : XXREAL_0.isNegative x) (hny : XXREAL_0.isNegative y) :
    XXREAL_0.isPositive (x *ᵉ y) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extMul_real hxr hyr]; exact XREAL_1.th130 hxr hyr hnx hny
    · exact False.elim (not_pos_and_neg XXREAL_0.posInfty_isExtReal posInfty_isPositive hny)
    · rw [extMul_comm, extMul_negInfty_neg hnx]; exact posInfty_isPositive
  · exact False.elim (not_pos_and_neg XXREAL_0.posInfty_isExtReal posInfty_isPositive hnx)
  · rw [extMul_negInfty_neg hny]; exact posInfty_isPositive

theorem mul_nonneg_nonneg {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y) :
    (∅ : TarskiSet.{u}) ≤ᵉ x *ᵉ y := by
  by_cases hxz : x = ∅
  · rw [hxz, extMul_zero_left hy]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · by_cases hyz : y = ∅
    · rw [hyz, lm16 hx]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
    · exact (mul_pos_pos_pos hx hy ⟨hx0, Ne.symm hxz⟩ ⟨hy0, Ne.symm hyz⟩).1

theorem mul_nonpos_nonpos {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : x ≤ᵉ (∅ : TarskiSet.{u})) (hy0 : y ≤ᵉ (∅ : TarskiSet.{u})) :
    (∅ : TarskiSet.{u}) ≤ᵉ x *ᵉ y := by
  by_cases hxz : x = ∅
  · rw [hxz, extMul_zero_left hy]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · by_cases hyz : y = ∅
    · rw [hyz, lm16 hx]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
    · exact (mul_neg_neg_pos hx hy ⟨hx0, hxz⟩ ⟨hy0, hyz⟩).1

theorem mul_nonpos_nonneg {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : x ≤ᵉ (∅ : TarskiSet.{u})) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y) :
    x *ᵉ y ≤ᵉ (∅ : TarskiSet.{u}) := by
  by_cases hxz : x = ∅
  · rw [hxz, extMul_zero_left hy]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · by_cases hyz : y = ∅
    · rw [hyz, lm16 hx]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
    · rw [extMul_comm]; exact (mul_pos_neg_neg hy hx ⟨hy0, Ne.symm hyz⟩ ⟨hx0, hxz⟩).1

theorem inv_nonpos_nonpos {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : x ≤ᵉ (∅ : TarskiSet.{u})) :
    extInv x ≤ᵉ (∅ : TarskiSet.{u}) := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extInv_real hxr]
    by_cases h0 : x = ∅
    · rw [h0, XCMPLX_0.inv_zero]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
    · exact ((XREAL_1.th123 hxr).mp ⟨hx0, h0⟩).1
  · rw [extInv_nonreal XREAL_0.posInfty_not_real]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · rw [extInv_nonreal XREAL_0.negInfty_not_real]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)

theorem inv_nonneg_nonneg {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) :
    (∅ : TarskiSet.{u}) ≤ᵉ extInv x := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extInv_real hxr]
    by_cases h0 : x = ∅
    · rw [h0, XCMPLX_0.inv_zero]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
    · exact ((XREAL_1.th122 hxr).mp ⟨hx0, Ne.symm h0⟩).1
  · rw [extInv_nonreal XREAL_0.posInfty_not_real]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · rw [extInv_nonreal XREAL_0.negInfty_not_real]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)

/-- `XXREAL_3:Lm17` — `x is not real ∧ x * y = 0 → y = 0`. -/
theorem lm17 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hnx : ¬ XREAL_0.isReal x) (h : x *ᵉ y = ∅) : y = ∅ := by
  rcases ext_trichotomy hy with hpy | hy0 | hny
  · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · exact absurd hxr hnx
    · rw [extMul_posInfty_pos hpy] at h; exact absurd h (real_ne_posInfty zero_isReal).symm
    · rw [extMul_negInfty_pos hpy] at h; exact absurd h (real_ne_negInfty zero_isReal).symm
  · exact hy0
  · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
    · exact absurd hxr hnx
    · rw [extMul_posInfty_neg hny] at h; exact absurd h (real_ne_negInfty zero_isReal).symm
    · rw [extMul_negInfty_neg hny] at h; exact absurd h (real_ne_posInfty zero_isReal).symm

theorem mul_nonzero {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hx0 : x ≠ ∅) (hy0 : y ≠ ∅) : x *ᵉ y ≠ ∅ := by
  intro h
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · rw [extMul_real hxr hyr] at h
      rcases XCMPLX_1.th6 (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex hyr) h with h1 | h2
      · exact hx0 h1
      · exact hy0 h2
    · rw [extMul_comm] at h; exact hx0 (lm17 XXREAL_0.posInfty_isExtReal hx XREAL_0.posInfty_not_real h)
    · rw [extMul_comm] at h; exact hx0 (lm17 XXREAL_0.negInfty_isExtReal hx XREAL_0.negInfty_not_real h)
  · exact hy0 (lm17 XXREAL_0.posInfty_isExtReal hy XREAL_0.posInfty_not_real h)
  · exact hy0 (lm17 XXREAL_0.negInfty_isExtReal hy XREAL_0.negInfty_not_real h)

/-- `XXREAL_3:Lm18` — `x = 0 → x * (y * z) = (x * y) * z`. -/
theorem lm18 {x y z : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z) (hx : x = ∅) :
    x *ᵉ (y *ᵉ z) = (x *ᵉ y) *ᵉ z := by
  rw [hx, extMul_zero_left extMul_isExtReal, extMul_zero_left hy, extMul_zero_left hz]

/-- `XXREAL_3:Lm19` — `y = 0 → x * (y * z) = (x * y) * z`. -/
theorem lm19 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z) (hy : y = ∅) :
    x *ᵉ (y *ᵉ z) = (x *ᵉ y) *ᵉ z := by
  rw [hy, extMul_zero_left hz, lm16 hx, extMul_zero_left hz]

private theorem mul_nonreal_pos_neg {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h1 : ¬ XREAL_0.isReal a ∨ ¬ XREAL_0.isReal b)
    (hpa : XXREAL_0.isPositive a) (hpb : XXREAL_0.isPositive b) :
    a *ᵉ b = XXREAL_0.posInfty := by
  rcases h1 with hna | hnb
  · rw [th1 ha hna hpa, extMul_posInfty_pos hpb]
  · rw [th1 hb hnb hpb, extMul_comm, extMul_posInfty_pos hpa]

/-- `XXREAL_3:Lm20` — `y is not real → x * (y * z) = (x * y) * z`. -/
theorem lm20 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hny : ¬ XREAL_0.isReal y) : x *ᵉ (y *ᵉ z) = (x *ᵉ y) *ᵉ z := by
  rcases ext_trichotomy hx with hpx | rfl | hnx
  · rcases ext_trichotomy hz with hpz | rfl | hnz
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · exact absurd hyr hny
      · rw [extMul_posInfty_pos hpz, extMul_comm x XXREAL_0.posInfty,
            extMul_posInfty_pos hpx, extMul_posInfty_pos hpz]
      · rw [extMul_negInfty_pos hpz, extMul_comm x XXREAL_0.negInfty,
            extMul_negInfty_pos hpx, extMul_negInfty_pos hpz]
    · rw [lm16 hy, lm16 hx, lm16 extMul_isExtReal]
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · exact absurd hyr hny
      · rw [extMul_posInfty_neg hnz, extMul_comm x XXREAL_0.negInfty, extMul_negInfty_pos hpx,
            extMul_comm x XXREAL_0.posInfty, extMul_posInfty_pos hpx, extMul_posInfty_neg hnz]
      · rw [extMul_negInfty_neg hnz, extMul_comm x XXREAL_0.posInfty, extMul_posInfty_pos hpx,
            extMul_comm x XXREAL_0.negInfty, extMul_negInfty_pos hpx, extMul_negInfty_neg hnz]
  · exact lm18 hy hz rfl
  · rcases ext_trichotomy hz with hpz | rfl | hnz
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · exact absurd hyr hny
      · rw [extMul_posInfty_pos hpz, extMul_comm x XXREAL_0.posInfty, extMul_posInfty_neg hnx,
            extMul_negInfty_pos hpz]
      · rw [extMul_negInfty_pos hpz, extMul_comm x XXREAL_0.negInfty, extMul_negInfty_neg hnx,
            extMul_posInfty_pos hpz]
    · rw [lm16 hy, lm16 hx, lm16 extMul_isExtReal]
    · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
      · exact absurd hyr hny
      · rw [extMul_posInfty_neg hnz, extMul_comm x XXREAL_0.negInfty, extMul_negInfty_neg hnx,
            extMul_comm x XXREAL_0.posInfty, extMul_posInfty_neg hnx, extMul_negInfty_neg hnz]
      · rw [extMul_negInfty_neg hnz, extMul_comm x XXREAL_0.posInfty, extMul_posInfty_neg hnx,
            extMul_comm x XXREAL_0.negInfty, extMul_negInfty_neg hnx, extMul_posInfty_neg hnz]

/-- `XXREAL_3:Lm21` — `x is not real → x * (y * z) = (x * y) * z`. -/
theorem lm21 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hnx : ¬ XREAL_0.isReal x) : x *ᵉ (y *ᵉ z) = (x *ᵉ y) *ᵉ z := by
  rcases ext_trichotomy hy with hpy | rfl | hny
  · rcases ext_trichotomy hz with hpz | rfl | hnz
    · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · exact absurd hxr hnx
      · rw [extMul_posInfty_pos (mul_pos_pos_pos hy hz hpy hpz),
            extMul_posInfty_pos hpy, extMul_posInfty_pos hpz]
      · rw [extMul_negInfty_pos (mul_pos_pos_pos hy hz hpy hpz),
            extMul_negInfty_pos hpy, extMul_negInfty_pos hpz]
    · rw [lm16 hy, lm16 hx, lm16 extMul_isExtReal]
    · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · exact absurd hxr hnx
      · rw [extMul_posInfty_neg (mul_pos_neg_neg hy hz hpy hnz),
            extMul_posInfty_pos hpy, extMul_posInfty_neg hnz]
      · rw [extMul_negInfty_neg (mul_pos_neg_neg hy hz hpy hnz),
            extMul_negInfty_pos hpy, extMul_negInfty_neg hnz]
  · exact lm19 hx hz rfl
  · rcases ext_trichotomy hz with hpz | rfl | hnz
    · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · exact absurd hxr hnx
      · rw [extMul_posInfty_neg (by rw [extMul_comm]; exact mul_pos_neg_neg hz hy hpz hny),
            extMul_posInfty_neg hny, extMul_negInfty_pos hpz]
      · rw [extMul_negInfty_neg (by rw [extMul_comm]; exact mul_pos_neg_neg hz hy hpz hny),
            extMul_negInfty_neg hny, extMul_posInfty_pos hpz]
    · rw [lm16 hy, lm16 hx, lm16 extMul_isExtReal]
    · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · exact absurd hxr hnx
      · rw [extMul_posInfty_pos (mul_neg_neg_pos hy hz hny hnz),
            extMul_posInfty_neg hny, extMul_negInfty_neg hnz]
      · rw [extMul_negInfty_pos (mul_neg_neg_pos hy hz hny hnz),
            extMul_negInfty_neg hny, extMul_posInfty_neg hnz]

/-! ## `Th66`–`Th105` and `Lm22`–`Lm27` -/

/-- `XXREAL_3:66` — Associativity of extended real multiplication: `x * (y * z) = (x * y) * z`. -/
theorem th66 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z) :
    x *ᵉ (y *ᵉ z) = (x *ᵉ y) *ᵉ z := by
  by_cases hxr : XREAL_0.isReal x
  · by_cases hyr : XREAL_0.isReal y
    · by_cases hzr : XREAL_0.isReal z
      · rw [extMul_real hyr hzr, extMul_real hxr (XREAL_0.mul_isReal hyr hzr),
            extMul_real hxr hyr, extMul_real (XREAL_0.mul_isReal hxr hyr) hzr]
        exact XCMPLX_1.th4 (XREAL_0.real_isComplex hxr) (XREAL_0.real_isComplex hyr) (XREAL_0.real_isComplex hzr)
      · have h := lm21 hz hy hx hzr
        rw [extMul_comm z (y *ᵉ x), extMul_comm y x, extMul_comm z y, extMul_comm (y *ᵉ z) x] at h
        exact h.symm
    · exact lm20 hx hy hz hyr
  · exact lm21 hx hy hz hxr

/-- `XXREAL_3:67` — `(f * g)" = f" * g"`. -/
theorem th67 {f g : TarskiSet.{u}}
    (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g) :
    extInv (f *ᵉ g) = extInv f *ᵉ extInv g := by
  by_cases hfr : XREAL_0.isReal f
  · by_cases hgr : XREAL_0.isReal g
    · rw [extMul_real hfr hgr, extInv_real (XREAL_0.mul_isReal hfr hgr),
          extInv_real hfr, extInv_real hgr, extMul_real (XREAL_0.inv_isReal hfr) (XREAL_0.inv_isReal hgr)]
      exact (XCMPLX_1.th204 (XREAL_0.real_isComplex hfr) (XREAL_0.real_isComplex hgr)).symm
    · rw [extInv_nonreal hgr, lm16 extInv_isExtReal]
      by_cases hf0 : f = ∅
      · rw [hf0, extMul_zero_left hg, extInv_real zero_isReal, XCMPLX_0.inv_zero]
      · exact extInv_nonreal (by
          rcases XXREAL_0.th14 hg with hr | rfl | rfl
          · exact absurd hr hgr
          · rcases ext_trichotomy hf with hpf | h0 | hnf
            · rw [extMul_comm, extMul_posInfty_pos hpf]; exact XREAL_0.posInfty_not_real
            · exact absurd h0 hf0
            · rw [extMul_comm, extMul_posInfty_neg hnf]; exact XREAL_0.negInfty_not_real
          · rcases ext_trichotomy hf with hpf | h0 | hnf
            · rw [extMul_comm, extMul_negInfty_pos hpf]; exact XREAL_0.negInfty_not_real
            · exact absurd h0 hf0
            · rw [extMul_comm, extMul_negInfty_neg hnf]; exact XREAL_0.posInfty_not_real)
  · rw [extInv_nonreal hfr, extMul_zero_left extInv_isExtReal]
    by_cases hg0 : g = ∅
    · rw [hg0, lm16 hf, extInv_real zero_isReal, XCMPLX_0.inv_zero]
    · exact extInv_nonreal (by
        rcases XXREAL_0.th14 hf with hr | rfl | rfl
        · exact absurd hr hfr
        · rcases ext_trichotomy hg with hpg | h0 | hng
          · rw [extMul_posInfty_pos hpg]; exact XREAL_0.posInfty_not_real
          · exact absurd h0 hg0
          · rw [extMul_posInfty_neg hng]; exact XREAL_0.negInfty_not_real
        · rcases ext_trichotomy hg with hpg | h0 | hng
          · rw [extMul_negInfty_pos hpg]; exact XREAL_0.negInfty_not_real
          · exact absurd h0 hg0
          · rw [extMul_negInfty_neg hng]; exact XREAL_0.posInfty_not_real)

/-- `XXREAL_3:68` — For nonzero real `r`, `r * f = r * g → f = g`. -/
theorem th68 {r f g : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hf : XXREAL_0.isExtReal f) (hg : XXREAL_0.isExtReal g)
    (hr0 : r ≠ ∅) (h : r *ᵉ f = r *ᵉ g) : f = g := by
  have hre : XXREAL_0.isExtReal r := XREAL_0.real_isExtReal hr
  rcases ext_trichotomy hre with hpr | h0 | hnr
  · rcases XXREAL_0.th14 hf with hfr | rfl | rfl
    · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
      · rw [extMul_real hr hfr, extMul_real hr hgr] at h
        rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hfr),
            XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hgr)] at h
        exact XCMPLX_1.th5 (XREAL_0.real_isComplex hfr) (XREAL_0.real_isComplex hgr)
          (XREAL_0.real_isComplex hr) hr0 h
      · rw [extMul_real hr hfr, extMul_comm r XXREAL_0.posInfty, extMul_posInfty_pos hpr] at h
        exact absurd h (real_ne_posInfty (XREAL_0.mul_isReal hr hfr))
      · rw [extMul_real hr hfr, extMul_comm r XXREAL_0.negInfty, extMul_negInfty_pos hpr] at h
        exact absurd h (real_ne_negInfty (XREAL_0.mul_isReal hr hfr))
    · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
      · rw [extMul_real hr hgr, extMul_comm r XXREAL_0.posInfty, extMul_posInfty_pos hpr] at h
        exact absurd h.symm (real_ne_posInfty (XREAL_0.mul_isReal hr hgr))
      · rfl
      · rw [extMul_comm r XXREAL_0.posInfty, extMul_posInfty_pos hpr,
            extMul_comm r XXREAL_0.negInfty, extMul_negInfty_pos hpr] at h
        exact absurd h posInfty_ne_negInfty
    · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
      · rw [extMul_real hr hgr, extMul_comm r XXREAL_0.negInfty, extMul_negInfty_pos hpr] at h
        exact absurd h.symm (real_ne_negInfty (XREAL_0.mul_isReal hr hgr))
      · rw [extMul_comm r XXREAL_0.negInfty, extMul_negInfty_pos hpr,
            extMul_comm r XXREAL_0.posInfty, extMul_posInfty_pos hpr] at h
        exact absurd h negInfty_ne_posInfty
      · rfl
  · exact absurd h0 hr0
  · rcases XXREAL_0.th14 hf with hfr | rfl | rfl
    · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
      · rw [extMul_real hr hfr, extMul_real hr hgr] at h
        rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hfr),
            XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hgr)] at h
        exact XCMPLX_1.th5 (XREAL_0.real_isComplex hfr) (XREAL_0.real_isComplex hgr)
          (XREAL_0.real_isComplex hr) hr0 h
      · rw [extMul_real hr hfr, extMul_comm r XXREAL_0.posInfty, extMul_posInfty_neg hnr] at h
        exact absurd h (real_ne_negInfty (XREAL_0.mul_isReal hr hfr))
      · rw [extMul_real hr hfr, extMul_comm r XXREAL_0.negInfty, extMul_negInfty_neg hnr] at h
        exact absurd h (real_ne_posInfty (XREAL_0.mul_isReal hr hfr))
    · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
      · rw [extMul_real hr hgr, extMul_comm r XXREAL_0.posInfty, extMul_posInfty_neg hnr] at h
        exact absurd h.symm (real_ne_negInfty (XREAL_0.mul_isReal hr hgr))
      · rfl
      · rw [extMul_comm r XXREAL_0.posInfty, extMul_posInfty_neg hnr,
            extMul_comm r XXREAL_0.negInfty, extMul_negInfty_neg hnr] at h
        exact absurd h negInfty_ne_posInfty
    · rcases XXREAL_0.th14 hg with hgr | rfl | rfl
      · rw [extMul_real hr hgr, extMul_comm r XXREAL_0.negInfty, extMul_negInfty_neg hnr] at h
        exact absurd h.symm (real_ne_posInfty (XREAL_0.mul_isReal hr hgr))
      · rw [extMul_comm r XXREAL_0.negInfty, extMul_negInfty_neg hnr,
            extMul_comm r XXREAL_0.posInfty, extMul_posInfty_neg hnr] at h
        exact absurd h posInfty_ne_negInfty
      · rfl

/-- `XXREAL_3:69` — `x ≠ +∞ ∧ x ≠ -∞ ∧ x * y = +∞ → y = +∞ ∨ y = -∞`. -/
theorem th69 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxp : x ≠ XXREAL_0.posInfty) (hxn : x ≠ XXREAL_0.negInfty)
    (h : x *ᵉ y = XXREAL_0.posInfty) :
    y = XXREAL_0.posInfty ∨ y = XXREAL_0.negInfty := by
  have hxr : XREAL_0.isReal x := by
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hxp
    · exact absurd rfl hxn
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · rw [extMul_real hxr hyr] at h
    exact absurd h (real_ne_posInfty (XREAL_0.mul_isReal hxr hyr))
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `XXREAL_3:70` — `x ≠ +∞ ∧ x ≠ -∞ ∧ x * y = -∞ → y = +∞ ∨ y = -∞`. -/
theorem th70 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hxp : x ≠ XXREAL_0.posInfty) (hxn : x ≠ XXREAL_0.negInfty)
    (h : x *ᵉ y = XXREAL_0.negInfty) :
    y = XXREAL_0.posInfty ∨ y = XXREAL_0.negInfty := by
  have hxr : XREAL_0.isReal x := by
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hxp
    · exact absurd rfl hxn
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · rw [extMul_real hxr hyr] at h
    exact absurd h (real_ne_negInfty (XREAL_0.mul_isReal hxr hyr))
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `XXREAL_3:Lm22` — `x * y ∈ REAL → (x ∈ REAL ∧ y ∈ REAL) ∨ x * y = 0`. -/
theorem lm22 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : (x *ᵉ y) ∈ NUMBERS.REAL) :
    (x ∈ NUMBERS.REAL ∧ y ∈ NUMBERS.REAL) ∨ x *ᵉ y = ∅ := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · exact Or.inl ⟨hxr, hyr⟩
    · rcases ext_trichotomy hx with hpx | rfl | hnx
      · rw [extMul_comm, extMul_posInfty_pos hpx] at h; exact absurd h XREAL_0.posInfty_not_real
      · exact Or.inr (extMul_zero_left XXREAL_0.posInfty_isExtReal)
      · rw [extMul_comm, extMul_posInfty_neg hnx] at h; exact absurd h XREAL_0.negInfty_not_real
    · rcases ext_trichotomy hx with hpx | rfl | hnx
      · rw [extMul_comm, extMul_negInfty_pos hpx] at h; exact absurd h XREAL_0.negInfty_not_real
      · exact Or.inr (extMul_zero_left XXREAL_0.negInfty_isExtReal)
      · rw [extMul_comm, extMul_negInfty_neg hnx] at h; exact absurd h XREAL_0.posInfty_not_real
  · rcases ext_trichotomy hy with hpy | rfl | hny
    · rw [extMul_posInfty_pos hpy] at h; exact absurd h XREAL_0.posInfty_not_real
    · exact Or.inr (lm16 XXREAL_0.posInfty_isExtReal)
    · rw [extMul_posInfty_neg hny] at h; exact absurd h XREAL_0.negInfty_not_real
  · rcases ext_trichotomy hy with hpy | rfl | hny
    · rw [extMul_negInfty_pos hpy] at h; exact absurd h XREAL_0.negInfty_not_real
    · exact Or.inr (lm16 XXREAL_0.negInfty_isExtReal)
    · rw [extMul_negInfty_neg hny] at h; exact absurd h XREAL_0.posInfty_not_real

/-- `XXREAL_3:71` — `x ≤ y ∧ 0 ≤ z → x * z ≤ y * z`. -/
theorem th71 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x ≤ᵉ y) (hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z) : x *ᵉ z ≤ᵉ y *ᵉ z := by
  by_cases hz_eq : z = ∅
  · rw [hz_eq, lm16 hx, lm16 hy]; exact ext_le_refl (XREAL_0.real_isExtReal zero_isReal)
  · have hpz : XXREAL_0.isPositive z := ⟨hz0, Ne.symm hz_eq⟩
    rcases XXREAL_0.th14 hz with hzr | rfl | rfl
    · rcases XXREAL_0.th14 hx with hxr | rfl | rfl
      · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
        · rw [extMul_real hxr hzr, extMul_real hyr hzr]
          exact XREAL_1.th64 hxr hyr hzr hxy hz0
        · rw [extMul_posInfty_pos hpz]; exact XXREAL_0.th3 _
        · exact absurd (XXREAL_0.th6 hxy) (real_ne_negInfty hxr)
      · rw [XXREAL_0.th4 hxy]; exact ext_le_refl extMul_isExtReal
      · rw [extMul_negInfty_pos hpz]; exact XXREAL_0.th5 _
    · rcases ext_trichotomy hx with hpx | rfl | hnx
      · have hpy : XXREAL_0.isPositive y :=
          ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) hx hy hpx.1 hxy,
           fun heq => hpx.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal) hx hpx.1 (heq ▸ hxy))⟩
        rw [extMul_comm x XXREAL_0.posInfty, extMul_posInfty_pos hpx,
            extMul_comm y XXREAL_0.posInfty, extMul_posInfty_pos hpy]
        exact ext_le_refl XXREAL_0.posInfty_isExtReal
      · rw [extMul_zero_left XXREAL_0.posInfty_isExtReal]
        exact mul_nonneg_nonneg hy XXREAL_0.posInfty_isExtReal hxy posInfty_isPositive.1
      · rw [extMul_comm x XXREAL_0.posInfty, extMul_posInfty_neg hnx]; exact XXREAL_0.th5 _
    · exact absurd (XXREAL_0.th6 hz0) (real_ne_negInfty zero_isReal)

/-- `XXREAL_3:72` — `x < y ∧ 0 < z ∧ z ≠ +∞ → x * z < y * z`. -/
theorem th72 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x <ᵉ y) (hz0 : (∅ : TarskiSet.{u}) <ᵉ z) (hzp : z ≠ XXREAL_0.posInfty) :
    x *ᵉ z <ᵉ y *ᵉ z := by
  have hzr : XREAL_0.isReal z := by
    rcases XXREAL_0.th14 hz with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hzp
    · exact absurd (XXREAL_0.th6 hz0.1) (real_ne_negInfty zero_isReal)
  refine ⟨th71 hx hy hz hxy.1 hz0.1, fun heq => hxy.2 ?_⟩
  rw [extMul_comm x z, extMul_comm y z] at heq
  exact th68 hzr hx hy (Ne.symm hz0.2) heq

/-- `XXREAL_3:73` — `x * y ∈ REAL → (x ∈ REAL ∧ y ∈ REAL) ∨ x * y = 0`. -/
theorem th73 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h : (x *ᵉ y) ∈ NUMBERS.REAL) :
    (x ∈ NUMBERS.REAL ∧ y ∈ NUMBERS.REAL) ∨ x *ᵉ y = ∅ := lm22 hx hy h

/-- `XXREAL_3:74` — `(+∞)" = 0`. -/
theorem th74 : extInv (XXREAL_0.posInfty : TarskiSet.{u}) = ∅ :=
  extInv_nonreal XREAL_0.posInfty_not_real

/-- `XXREAL_3:75` — `(-∞)" = 0`. -/
theorem th75 : extInv (XXREAL_0.negInfty : TarskiSet.{u}) = ∅ :=
  extInv_nonreal XREAL_0.negInfty_not_real

/-- `XXREAL_3:76` — `x / +∞ = 0`. -/
theorem th76 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x /ᵉ XXREAL_0.posInfty = ∅ := by
  rw [extDiv_def, th74]; exact lm16 hx

/-- `XXREAL_3:77` — `x / -∞ = 0`. -/
theorem th77 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x /ᵉ XXREAL_0.negInfty = ∅ := by
  rw [extDiv_def, th75]; exact lm16 hx

/-- `XXREAL_3:78` — `x ≠ -∞ ∧ x ≠ +∞ ∧ x ≠ 0 → x / x = 1`. -/
theorem th78 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x)
    (hxn : x ≠ XXREAL_0.negInfty) (hxp : x ≠ XXREAL_0.posInfty) (hx0 : x ≠ ∅) :
    x /ᵉ x = FUNCT_3.one := by
  have hxr : XREAL_0.isReal x := by
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hxp
    · exact absurd rfl hxn
  rw [extDiv_real hxr hxr]
  exact (XCMPLX_0.def7 (XREAL_0.real_isComplex hxr)).1 hx0

/-- `XXREAL_3:79` — `x ≤ y ∧ 0 < z → x / z ≤ y / z`. -/
theorem th79 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x ≤ᵉ y) (hz0 : (∅ : TarskiSet.{u}) <ᵉ z) : x /ᵉ z ≤ᵉ y /ᵉ z :=
  th71 hx hy extInv_isExtReal hxy (inv_nonneg_nonneg hz hz0.1)

/-- `XXREAL_3:80` — `x < y ∧ 0 < z ∧ z ≠ +∞ → x / z < y / z`. -/
theorem th80 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x <ᵉ y) (hz0 : (∅ : TarskiSet.{u}) <ᵉ z) (hzp : z ≠ XXREAL_0.posInfty) :
    x /ᵉ z <ᵉ y /ᵉ z := by
  have hzr : XREAL_0.isReal z := by
    rcases XXREAL_0.th14 hz with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hzp
    · exact absurd (XXREAL_0.th6 hz0.1) (real_ne_negInfty zero_isReal)
  have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ extInv z := by
    rw [extInv_real hzr]; exact (XREAL_1.th122 hzr).mp hz0
  have hinv_np : extInv z ≠ XXREAL_0.posInfty := by
    rw [extInv_real hzr]; exact real_ne_posInfty (XREAL_0.inv_isReal hzr)
  exact th72 hx hy extInv_isExtReal hxy hinv_pos hinv_np

/-- `XXREAL_3:81` — `1 * x = x`. -/
theorem th81 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : FUNCT_3.one *ᵉ x = x := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extMul_real one_isReal hxr, real_one_mul hxr]
  · rw [extMul_comm, extMul_posInfty_pos zero_lt_one]
  · rw [extMul_comm, extMul_negInfty_pos zero_lt_one]

/-- `XXREAL_3:82` — `y" = 0 → y = +∞ ∨ y = -∞ ∨ y = 0`. -/
theorem th82 {y : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (h : extInv y = ∅) :
    y = XXREAL_0.posInfty ∨ y = XXREAL_0.negInfty ∨ y = ∅ := by
  rcases XXREAL_0.th14 hy with hyr | rfl | rfl
  · right; right
    rw [extInv_real hyr] at h
    have h2 := congrArg XCMPLX_0.inv h
    rwa [XCMPLX_0.inv_involutive (XREAL_0.real_isComplex hyr), XCMPLX_0.inv_zero] at h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- `XXREAL_3:83` — `0 < y ∧ y ≠ +∞ → +∞ / y = +∞`. -/
theorem th83 {y : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hy0 : (∅ : TarskiSet.{u}) <ᵉ y) (hyp : y ≠ XXREAL_0.posInfty) :
    XXREAL_0.posInfty /ᵉ y = XXREAL_0.posInfty := by
  have hyr : XREAL_0.isReal y := by
    rcases XXREAL_0.th14 hy with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hyp
    · exact absurd (XXREAL_0.th6 hy0.1) (real_ne_negInfty zero_isReal)
  rw [extDiv_def, extInv_real hyr]
  exact extMul_posInfty_pos ((XREAL_1.th122 hyr).mp hy0)

/-- `XXREAL_3:84` — `y < 0 ∧ -∞ ≠ y → -∞ / y = +∞`. -/
theorem th84 {y : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hy0 : y <ᵉ (∅ : TarskiSet.{u})) (hyn : XXREAL_0.negInfty ≠ y) :
    XXREAL_0.negInfty /ᵉ y = XXREAL_0.posInfty := by
  have hyr : XREAL_0.isReal y := by
    rcases XXREAL_0.th14 hy with hr | rfl | rfl
    · exact hr
    · exact absurd (XXREAL_0.th4 hy0.1) (real_ne_posInfty zero_isReal)
    · exact absurd rfl hyn
  rw [extDiv_def, extInv_real hyr]
  exact extMul_negInfty_neg ((XREAL_1.th123 hyr).mp hy0)

/-- `XXREAL_3:85` — `y < 0 ∧ -∞ ≠ y → +∞ / y = -∞`. -/
theorem th85 {y : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hy0 : y <ᵉ (∅ : TarskiSet.{u})) (hyn : XXREAL_0.negInfty ≠ y) :
    XXREAL_0.posInfty /ᵉ y = XXREAL_0.negInfty := by
  have hyr : XREAL_0.isReal y := by
    rcases XXREAL_0.th14 hy with hr | rfl | rfl
    · exact hr
    · exact absurd (XXREAL_0.th4 hy0.1) (real_ne_posInfty zero_isReal)
    · exact absurd rfl hyn
  rw [extDiv_def, extInv_real hyr]
  exact extMul_posInfty_neg ((XREAL_1.th123 hyr).mp hy0)

/-- `XXREAL_3:86` — `0 < y ∧ y ≠ +∞ → -∞ / y = -∞`. -/
theorem th86 {y : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hy0 : (∅ : TarskiSet.{u}) <ᵉ y) (hyp : y ≠ XXREAL_0.posInfty) :
    XXREAL_0.negInfty /ᵉ y = XXREAL_0.negInfty := by
  have hyr : XREAL_0.isReal y := by
    rcases XXREAL_0.th14 hy with hr | rfl | rfl
    · exact hr
    · exact absurd rfl hyp
    · exact absurd (XXREAL_0.th6 hy0.1) (real_ne_negInfty zero_isReal)
  rw [extDiv_def, extInv_real hyr]
  exact extMul_negInfty_pos ((XREAL_1.th122 hyr).mp hy0)

/-- `XXREAL_3:87` — `x ≠ +∞ ∧ x ≠ -∞ ∧ x ≠ 0 → x * (1 / x) = 1 ∧ (1 / x) * x = 1`. -/
theorem th87 {x : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x)
    (hxp : x ≠ XXREAL_0.posInfty) (hxn : x ≠ XXREAL_0.negInfty) (hx0 : x ≠ ∅) :
    x *ᵉ (FUNCT_3.one /ᵉ x) = FUNCT_3.one ∧ (FUNCT_3.one /ᵉ x) *ᵉ x = FUNCT_3.one := by
  have h1 : x *ᵉ (FUNCT_3.one /ᵉ x) = FUNCT_3.one := by
    rw [extDiv_def, th81 extInv_isExtReal, ← extDiv_def]
    exact th78 hx hxn hxp hx0
  exact ⟨h1, by rw [extMul_comm]; exact h1⟩

/-- `XXREAL_3:88` — `-∞ ≠ y ∧ y ≠ +∞ ∧ y ≠ 0 → x * y / y = x ∧ x * (y / y) = x`. -/
theorem th88 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hyn : XXREAL_0.negInfty ≠ y) (hyp : y ≠ XXREAL_0.posInfty) (hy0 : y ≠ ∅) :
    (x *ᵉ y) /ᵉ y = x ∧ x *ᵉ (y /ᵉ y) = x := by
  have h2 : x *ᵉ (y /ᵉ y) = x := by
    rw [th78 hy (Ne.symm hyn) hyp hy0, extMul_comm, th81 hx]
  exact ⟨by rw [extDiv_def, ← th66 hx hy extInv_isExtReal, ← extDiv_def]; exact h2, h2⟩

/-- `XXREAL_3:89` — `+∞ * y ≠ 1 ∧ -∞ * y ≠ 1`. -/
theorem th89 {y : TarskiSet.{u}} (hy : XXREAL_0.isExtReal y) :
    XXREAL_0.posInfty *ᵉ y ≠ FUNCT_3.one ∧ XXREAL_0.negInfty *ᵉ y ≠ FUNCT_3.one := by
  constructor
  · rcases ext_trichotomy hy with hpy | rfl | hny
    · rw [extMul_posInfty_pos hpy]; exact (real_ne_posInfty one_isReal).symm
    · rw [lm16 XXREAL_0.posInfty_isExtReal]; exact zero_ne_one
    · rw [extMul_posInfty_neg hny]; exact (real_ne_negInfty one_isReal).symm
  · rcases ext_trichotomy hy with hpy | rfl | hny
    · rw [extMul_negInfty_pos hpy]; exact (real_ne_negInfty one_isReal).symm
    · rw [lm16 XXREAL_0.negInfty_isExtReal]; exact zero_ne_one
    · rw [extMul_negInfty_neg hny]; exact (real_ne_posInfty one_isReal).symm

/-- `XXREAL_3:90` — `x * y ≠ +∞ ∧ x * y ≠ -∞ → x ∈ REAL ∨ y ∈ REAL`. -/
theorem th90 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (hp : x *ᵉ y ≠ XXREAL_0.posInfty) (hn : x *ᵉ y ≠ XXREAL_0.negInfty) :
    x ∈ NUMBERS.REAL ∨ y ∈ NUMBERS.REAL := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · exact Or.inl hxr
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · exact Or.inr hyr
    · exact absurd (extMul_posInfty_pos posInfty_isPositive) hp
    · exact absurd (extMul_posInfty_neg negInfty_isNegative) hn
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · exact Or.inr hyr
    · exact absurd (extMul_negInfty_pos posInfty_isPositive) hn
    · exact absurd (extMul_negInfty_neg negInfty_isNegative) hp

/-- `XXREAL_3:91` — `(-1) * x = -x`. -/
theorem th91 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    (-ᵉ FUNCT_3.one) *ᵉ x = -ᵉ x := by
  have hm1_neg : XXREAL_0.isNegative (-ᵉ FUNCT_3.one) :=
    neg_pos_neg (XREAL_0.real_isExtReal one_isReal) zero_lt_one
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extNeg_real one_isReal, extMul_real (XREAL_0.neg_isReal one_isReal) hxr,
        XCMPLX_1.th174 (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex hxr),
        real_one_mul hxr, extNeg_real hxr]
  · rw [extMul_comm, extMul_posInfty_neg hm1_neg, extNeg_posInfty]
  · rw [extMul_comm, extMul_negInfty_neg hm1_neg, extNeg_negInfty]

/-- `XXREAL_3:92` — `-(x * y) = (-x) * y`. -/
theorem th92 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    -ᵉ (x *ᵉ y) = (-ᵉ x) *ᵉ y := by
  rw [← th91 extMul_isExtReal, th66 extNeg_isExtReal hx hy, th91 hx]

/-- `XXREAL_3:93` — `y = -z → x * (y + z) = x * y + x * z`. -/
theorem th93 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z) (h : y = -ᵉ z) :
    x *ᵉ (y +ᵉ z) = x *ᵉ y +ᵉ x *ᵉ z := by
  rw [h, extAdd_comm (-ᵉ z) z, th7 hz, lm16 hx,
      extMul_comm x (-ᵉ z), ← th92 hz hx, extMul_comm z x, extAdd_comm (-ᵉ (x *ᵉ z)) (x *ᵉ z),
      th7 extMul_isExtReal]

/-- `XXREAL_3:94` — `2 * x = x + x`. -/
theorem th94 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    XCMPLX_1.two *ᵉ x = x +ᵉ x := by
  rcases XXREAL_0.th14 hx with hxr | rfl | rfl
  · rw [extMul_real two_isReal hxr, extAdd_real hxr hxr]
    exact XCMPLX_1.th11 (XREAL_0.real_isComplex hxr)
  · rw [extMul_comm, extMul_posInfty_pos zero_lt_two, lm1]
  · rw [extMul_comm, extMul_negInfty_pos zero_lt_two, lm2]

/-- `XXREAL_3:Lm23` — `x * (y + y) = x * y + x * y`. -/
theorem lm23 {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) :
    x *ᵉ (y +ᵉ y) = x *ᵉ y +ᵉ x *ᵉ y := by
  rw [← th94 hy, th66 hx (XREAL_0.real_isExtReal two_isReal) hy,
      extMul_comm x XCMPLX_1.two, ← th66 (XREAL_0.real_isExtReal two_isReal) hx hy,
      th94 extMul_isExtReal]

/-- `XXREAL_3:Lm24` — `x * (0 + z) = x * 0 + x * z`. -/
theorem lm24 {x z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z) :
    x *ᵉ (∅ +ᵉ z) = x *ᵉ ∅ +ᵉ x *ᵉ z := by
  rw [extAdd_comm ∅ z, th4 hz, lm16 hx, extAdd_comm ∅ (x *ᵉ z), th4 extMul_isExtReal]

/-- `XXREAL_3:Lm25` — `0 * (y + z) = 0 * y + 0 * z`. -/
theorem lm25 {y z : TarskiSet.{u}}
    (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z) :
    ∅ *ᵉ (y +ᵉ z) = ∅ *ᵉ y +ᵉ ∅ *ᵉ z := by
  rw [extMul_zero_left extAdd_isExtReal, extMul_zero_left hy, extMul_zero_left hz,
      th4 (XREAL_0.real_isExtReal zero_isReal)]

/-- `XXREAL_3:Lm26` — `x is real ∧ y is real → x * (y + z) = x * y + x * z`. -/
theorem lm26 {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hz : XXREAL_0.isExtReal z) :
    x *ᵉ (y +ᵉ z) = x *ᵉ y +ᵉ x *ᵉ z := by
  rcases XXREAL_0.th14 hz with hzr | rfl | rfl
  · rw [extAdd_real hy hzr, extMul_real hx (XREAL_0.add_isReal hy hzr),
        extMul_real hx hy, extMul_real hx hzr,
        extAdd_real (XREAL_0.mul_isReal hx hy) (XREAL_0.mul_isReal hx hzr)]
    exact XCMPLX_1.th8 (XREAL_0.real_isComplex hx) (XREAL_0.real_isComplex hy) (XREAL_0.real_isComplex hzr)
  · rw [extAdd_posInfty_right (real_ne_negInfty hy)]
    rcases ext_trichotomy (XREAL_0.real_isExtReal hx) with hpx | rfl | hnx
    · rw [extMul_comm x XXREAL_0.posInfty, extMul_posInfty_pos hpx,
          extMul_real hx hy, extAdd_posInfty_right (real_ne_negInfty (XREAL_0.mul_isReal hx hy))]
    · rw [extMul_zero_left XXREAL_0.posInfty_isExtReal, extMul_zero_left (XREAL_0.real_isExtReal hy),
          th4 (XREAL_0.real_isExtReal zero_isReal)]
    · rw [extMul_comm x XXREAL_0.posInfty, extMul_posInfty_neg hnx,
          extMul_real hx hy, extAdd_negInfty_right (real_ne_posInfty (XREAL_0.mul_isReal hx hy))]
  · rw [extAdd_negInfty_right (real_ne_posInfty hy)]
    rcases ext_trichotomy (XREAL_0.real_isExtReal hx) with hpx | rfl | hnx
    · rw [extMul_comm x XXREAL_0.negInfty, extMul_negInfty_pos hpx,
          extMul_real hx hy, extAdd_negInfty_right (real_ne_posInfty (XREAL_0.mul_isReal hx hy))]
    · rw [extMul_zero_left XXREAL_0.negInfty_isExtReal, extMul_zero_left (XREAL_0.real_isExtReal hy),
          th4 (XREAL_0.real_isExtReal zero_isReal)]
    · rw [extMul_comm x XXREAL_0.negInfty, extMul_negInfty_neg hnx,
          extMul_real hx hy, extAdd_posInfty_right (real_ne_negInfty (XREAL_0.mul_isReal hx hy))]

/-- `XXREAL_3:Lm27` — `x is real ∧ y is not real → x * (y + z) = x * y + x * z`. -/
theorem lm27 {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hny : ¬ XREAL_0.isReal y) : x *ᵉ (y +ᵉ z) = x *ᵉ y +ᵉ x *ᵉ z := by
  by_cases hzr : XREAL_0.isReal z
  · rw [extAdd_comm y z, extAdd_comm (x *ᵉ y) (x *ᵉ z)]
    exact lm26 hx hzr hy
  · rcases XXREAL_0.th14 hy with hyr | rfl | rfl
    · exact absurd hyr hny
    · rcases XXREAL_0.th14 hz with hzr' | rfl | rfl
      · exact absurd hzr' hzr
      · exact lm23 (XREAL_0.real_isExtReal hx) XXREAL_0.posInfty_isExtReal
      · exact th93 (XREAL_0.real_isExtReal hx) XXREAL_0.negInfty_isExtReal extNeg_negInfty.symm
    · rcases XXREAL_0.th14 hz with hzr' | rfl | rfl
      · exact absurd hzr' hzr
      · exact th93 (XREAL_0.real_isExtReal hx) XXREAL_0.posInfty_isExtReal extNeg_posInfty.symm
      · exact lm23 (XREAL_0.real_isExtReal hx) XXREAL_0.negInfty_isExtReal

/-- `XXREAL_3:95` — For real `x`, `x * (y + z) = x * y + x * z`. -/
theorem th95 {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z) :
    x *ᵉ (y +ᵉ z) = x *ᵉ y +ᵉ x *ᵉ z := by
  by_cases hyr : XREAL_0.isReal y
  · exact lm26 hx hyr hz
  · exact lm27 hx hy hz hyr

/-- `XXREAL_3:96` — For `y ≥ 0, z ≥ 0`, `x * (y + z) = x * y + x * z`. -/
theorem th96 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y) (hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z) :
    x *ᵉ (y +ᵉ z) = x *ᵉ y +ᵉ x *ᵉ z := by
  by_cases hxr : XREAL_0.isReal x
  · exact th95 hxr hy hz
  · by_cases hyz : y = ∅
    · rw [hyz]; exact lm24 hx hz
    · by_cases hzz : z = ∅
      · rw [hzz, th4 hy, lm16 hx, th4 extMul_isExtReal]
      · have hpy : XXREAL_0.isPositive y := ⟨hy0, Ne.symm hyz⟩
        have hpz : XXREAL_0.isPositive z := ⟨hz0, Ne.symm hzz⟩
        have hpyz : XXREAL_0.isPositive (y +ᵉ z) := lm13 hy hz hy0 hpz
        rcases XXREAL_0.th14 hx with hr | rfl | rfl
        · exact absurd hr hxr
        · rw [extMul_posInfty_pos hpyz, extMul_posInfty_pos hpy, extMul_posInfty_pos hpz, lm1]
        · rw [extMul_negInfty_pos hpyz, extMul_negInfty_pos hpy, extMul_negInfty_pos hpz, lm2]

/-- `XXREAL_3:97` — For `y ≤ 0, z ≤ 0`, `x * (y + z) = x * y + x * z`. -/
theorem th97 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hy0 : y ≤ᵉ (∅ : TarskiSet.{u})) (hz0 : z ≤ᵉ (∅ : TarskiSet.{u})) :
    x *ᵉ (y +ᵉ z) = x *ᵉ y +ᵉ x *ᵉ z := by
  have h := th96 hx extNeg_isExtReal extNeg_isExtReal (neg_nonpos_nonneg hy hy0) (neg_nonpos_nonneg hz hz0)
  rw [← th9 hy hz, extMul_comm x (-ᵉ (y +ᵉ z)), ← th92 extAdd_isExtReal hx, extMul_comm (y +ᵉ z) x,
      extMul_comm x (-ᵉ y), ← th92 hy hx, extMul_comm y x,
      extMul_comm x (-ᵉ z), ← th92 hz hx, extMul_comm z x,
      ← th9 extMul_isExtReal extMul_isExtReal] at h
  exact th10 extMul_isExtReal extAdd_isExtReal h

/-- `XXREAL_3:98` — `x * (0 + z) = x * 0 + x * z`. -/
theorem th98 {x z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hz : XXREAL_0.isExtReal z) :
    x *ᵉ (∅ +ᵉ z) = x *ᵉ ∅ +ᵉ x *ᵉ z := lm24 hx hz

/-- `XXREAL_3:99` — `(-f)" = -(f")`. -/
theorem th99 {f : TarskiSet.{u}} (hf : XXREAL_0.isExtReal f) :
    extInv (-ᵉ f) = -ᵉ (extInv f) := by
  rcases XXREAL_0.th14 hf with hfr | rfl | rfl
  · rw [extNeg_real hfr, extInv_real (XREAL_0.neg_isReal hfr), extInv_real hfr,
        extNeg_real (XREAL_0.inv_isReal hfr)]
    have h := XCMPLX_1.th204 (XREAL_0.real_isComplex (XREAL_0.neg_isReal one_isReal))
                (XREAL_0.real_isComplex hfr)
    have hm1 : (-ᶜ FUNCT_3.one) *ᶜ f = -ᶜ f := by
      rw [XCMPLX_1.th174 (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex hfr),
          real_one_mul hfr]
    have hinv_m1 : XCMPLX_0.inv (-ᶜ (FUNCT_3.one : TarskiSet.{u})) = -ᶜ FUNCT_3.one := by
      have hm1_ne : -ᶜ (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
        intro hz
        have := congrArg XCMPLX_0.neg hz
        rw [XCMPLX_0.neg_involutive (XREAL_0.real_isComplex one_isReal), neg_zero_real] at this
        exact zero_ne_one this.symm
      have hmul : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) *ᶜ (-ᶜ FUNCT_3.one) = FUNCT_3.one := by
        rw [XCMPLX_1.th174 (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex (XREAL_0.neg_isReal one_isReal)),
            real_one_mul (XREAL_0.neg_isReal one_isReal),
            XCMPLX_0.neg_involutive (XREAL_0.real_isComplex one_isReal)]
      exact XCMPLX_1.th5 (XREAL_0.real_isComplex (XREAL_0.inv_isReal (XREAL_0.neg_isReal one_isReal)))
        (XREAL_0.real_isComplex (XREAL_0.neg_isReal one_isReal))
        (XREAL_0.real_isComplex (XREAL_0.neg_isReal one_isReal)) hm1_ne (by
          rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (XREAL_0.inv_isReal (XREAL_0.neg_isReal one_isReal)))
                (XREAL_0.real_isComplex (XREAL_0.neg_isReal one_isReal)),
              (XCMPLX_0.def7 (XREAL_0.real_isComplex (XREAL_0.neg_isReal one_isReal))).1 hm1_ne, hmul])
    rw [hm1, hinv_m1, XCMPLX_1.th174 (XREAL_0.real_isComplex one_isReal)
          (XREAL_0.real_isComplex (XREAL_0.inv_isReal hfr)),
        real_one_mul (XREAL_0.inv_isReal hfr)] at h
    exact h.symm
  · rw [extNeg_posInfty, th75, th74, extNeg_real zero_isReal, neg_zero_real]
  · rw [extNeg_negInfty, th74, th75, extNeg_real zero_isReal, neg_zero_real]

/-- `XXREAL_3:100` — For real `x`, `x * (y - z) = x * y - x * z`. -/
theorem th100 {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z) :
    x *ᵉ (y -ᵉ z) = x *ᵉ y -ᵉ x *ᵉ z := by
  rw [def4 y z, th95 hx hy extNeg_isExtReal, def4, extMul_comm x (-ᵉ z),
      ← th92 hz (XREAL_0.real_isExtReal hx), extMul_comm z x]

/-- `XXREAL_3:101` — `x ≤ y ∧ z ≤ 0 → y * z ≤ x * z`. -/
theorem th101 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x ≤ᵉ y) (hz0 : z ≤ᵉ (∅ : TarskiSet.{u})) : y *ᵉ z ≤ᵉ x *ᵉ z := by
  have h := th71 hx hy extNeg_isExtReal hxy (neg_nonpos_nonneg hz hz0)
  rw [extMul_comm x (-ᵉ z), ← th92 hz hx, extMul_comm z x,
      extMul_comm y (-ᵉ z), ← th92 hz hy, extMul_comm z y] at h
  exact (th38 extMul_isExtReal extMul_isExtReal).mpr h

/-- `XXREAL_3:102` — `x < y ∧ z < 0 ∧ z ≠ -∞ → y * z < x * z`. -/
theorem th102 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x <ᵉ y) (hz0 : z <ᵉ (∅ : TarskiSet.{u})) (hzn : z ≠ XXREAL_0.negInfty) :
    y *ᵉ z <ᵉ x *ᵉ z := by
  have hzr : XREAL_0.isReal z := by
    rcases XXREAL_0.th14 hz with hr | rfl | rfl
    · exact hr
    · exact absurd (XXREAL_0.th4 hz0.1) (real_ne_posInfty zero_isReal)
    · exact absurd rfl hzn
  refine ⟨th101 hx hy hz hxy.1 hz0.1, fun heq => hxy.2 ?_⟩
  rw [extMul_comm y z, extMul_comm x z] at heq
  exact (th68 hzr hy hx hz0.2 heq).symm

/-- `XXREAL_3:103` — `x ≤ y ∧ z < 0 → y / z ≤ x / z`. -/
theorem th103 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x ≤ᵉ y) (hz0 : z <ᵉ (∅ : TarskiSet.{u})) : y /ᵉ z ≤ᵉ x /ᵉ z :=
  th101 hx hy extInv_isExtReal hxy (inv_nonpos_nonpos hz hz0.1)

/-- `XXREAL_3:104` — `x < y ∧ z < 0 ∧ z ≠ -∞ → y / z < x / z`. -/
theorem th104 {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x <ᵉ y) (hz0 : z <ᵉ (∅ : TarskiSet.{u})) (hzn : z ≠ XXREAL_0.negInfty) :
    y /ᵉ z <ᵉ x /ᵉ z := by
  have hzr : XREAL_0.isReal z := by
    rcases XXREAL_0.th14 hz with hr | rfl | rfl
    · exact hr
    · exact absurd (XXREAL_0.th4 hz0.1) (real_ne_posInfty zero_isReal)
    · exact absurd rfl hzn
  have hinv_neg : extInv z <ᵉ (∅ : TarskiSet.{u}) := by
    rw [extInv_real hzr]; exact (XREAL_1.th123 hzr).mp hz0
  have hinv_nn : extInv z ≠ XXREAL_0.negInfty := by
    rw [extInv_real hzr]; exact real_ne_negInfty (XREAL_0.inv_isReal hzr)
  exact th102 hx hy extInv_isExtReal hxy hinv_neg hinv_nn

/-- `XXREAL_3:105` — `x / 2 + x / 2 = x`. -/
theorem th105 {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    (x /ᵉ XCMPLX_1.two) +ᵉ (x /ᵉ XCMPLX_1.two) = x := by
  have h2ne0 : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := Ne.symm zero_lt_two.2
  have h2np : (XCMPLX_1.two : TarskiSet.{u}) ≠ XXREAL_0.posInfty := real_ne_posInfty two_isReal
  have h2nn : XXREAL_0.negInfty ≠ (XCMPLX_1.two : TarskiSet.{u}) := (real_ne_negInfty two_isReal).symm
  rw [← th94 extDiv_isExtReal, extDiv_def,
      th66 (XREAL_0.real_isExtReal two_isReal) hx extInv_isExtReal,
      extMul_comm XCMPLX_1.two x, ← extDiv_def]
  exact (th88 hx (XREAL_0.real_isExtReal two_isReal) h2nn h2np h2ne0).1

end XXREAL_3
