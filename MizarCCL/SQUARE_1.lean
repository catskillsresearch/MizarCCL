/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/square_1.miz`.
Authors: Andrzej Trybulec and Czesław Byliński (Mizar),
  Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.ARYTM_2
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.AXIOMS
public import MizarCCL.REAL_1

/-!
# Some Properties of Real Numbers. Operations: min, max, square, and square root

1–1 Lean rendering of Mizar article `SQUARE_1`
(`vendor/mml/square_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 55 in `mizarccl_translation_order.yaml`).

Covers:
- Scheme `sch_RealContinuity` (from `AXIOMS.th1`);
- Both definitions (`def1`: `sq x` `x^2`; `def2`: `sqrt a`);
- All 9 local lemmas (`lm1`–`lm9`);
- All 59 theorems (`th1`–`th59`, zero canceled slots);
- All cluster registrations and functor redefinitions (`min`, `max`, `sq`, `sqrt`).
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace SQUARE_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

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

private theorem three_mem_omega : (XCMPLX_1.three : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ARYTM_3.lm2))

private theorem three_isReal : XREAL_0.isReal (XCMPLX_1.three : TarskiSet.{u}) :=
  NUMBERS.NAT_sub_REAL XCMPLX_1.three three_mem_omega

private theorem four_mem_omega : (XCMPLX_1.four : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ARYTM_3.lm2)))

private theorem four_isReal : XREAL_0.isReal (XCMPLX_1.four : TarskiSet.{u}) :=
  NUMBERS.NAT_sub_REAL XCMPLX_1.four four_mem_omega

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XREAL_0.real_isExtReal ha

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem succ_eq_add_one {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnR : n ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL _ hn
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 _ hn
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real hnR one_isReal, ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n hn) (ARYTM_2.lm5 FUNCT_3.one one_mem_omega),
      ← ARYTM_2.lm45 hn one_mem_omega, NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal ((ORDINAL1.def12 _).mpr hn))
                    (ORDINAL1.natural_isOrdinal ORDINAL1.empty_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal ((ORDINAL1.def12 _).mpr hn))]

private theorem two_eq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  succ_eq_add_one one_mem_omega

private theorem three_eq : (XCMPLX_1.three : TarskiSet.{u}) = XCMPLX_1.two +ᶜ FUNCT_3.one :=
  succ_eq_add_one two_mem_omega

private theorem four_eq : (XCMPLX_1.four : TarskiSet.{u}) = XCMPLX_1.three +ᶜ FUNCT_3.one :=
  succ_eq_add_one three_mem_omega

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq]; exact XREAL_0.lm14 one_isReal one_isReal XREAL_0.lm8 zero_lt_one

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one

private theorem zero_lt_four : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.four := by
  have h03 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.three := by
    rw [three_eq]; exact XREAL_0.lm14 two_isReal one_isReal zero_lt_two.1 zero_lt_one
  rw [four_eq]; exact XREAL_0.lm14 three_isReal one_isReal h03.1 zero_lt_one

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  calc a +ᶜ ∅
      = ARYTM_0.mkComplex (XCMPLX_0.re a) (XCMPLX_0.im a) +ᶜ ARYTM_0.mkComplex ∅ ∅ := by
          rw [XCMPLX_0.mkComplex_re_im ha, ← XCMPLX_0.lm1]
    _ = ARYTM_0.mkComplex (ARYTM_0.add (XCMPLX_0.re a) ∅) (ARYTM_0.add (XCMPLX_0.im a) ∅) :=
          XCMPLX_0.add_mkComplex (XCMPLX_0.re_mem_REAL ha) (XCMPLX_0.im_mem_REAL ha) zero_isReal zero_isReal
    _ = ARYTM_0.mkComplex (XCMPLX_0.re a) (XCMPLX_0.im a) := by
          rw [ARYTM_0.th11 (XCMPLX_0.re_mem_REAL ha) zero_isReal rfl,
              ARYTM_0.th11 (XCMPLX_0.im_mem_REAL ha) zero_isReal rfl]
    _ = a := XCMPLX_0.mkComplex_re_im ha

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) ha, add_zero_c ha]

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  have hopp0 : ARYTM_0.opp (∅ : TarskiSet.{u}) = ∅ := by
    rw [← XCMPLX_0.neg_real zero_isReal]
    have h0 := XCMPLX_0.def6 (rC zero_isReal)
    rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h0; exact h0
  calc a *ᶜ FUNCT_3.one
      = ARYTM_0.mkComplex (XCMPLX_0.re a) (XCMPLX_0.im a) *ᶜ ARYTM_0.mkComplex FUNCT_3.one ∅ := by
          rw [XCMPLX_0.mkComplex_re_im ha, ← h1]
    _ = ARYTM_0.mkComplex (ARYTM_0.add (ARYTM_0.mul (XCMPLX_0.re a) FUNCT_3.one) (ARYTM_0.opp (ARYTM_0.mul (XCMPLX_0.im a) ∅)))
          (ARYTM_0.add (ARYTM_0.mul (XCMPLX_0.re a) ∅) (ARYTM_0.mul (XCMPLX_0.im a) FUNCT_3.one)) :=
          XCMPLX_0.mul_mkComplex (XCMPLX_0.re_mem_REAL ha) (XCMPLX_0.im_mem_REAL ha) one_isReal zero_isReal
    _ = ARYTM_0.mkComplex (XCMPLX_0.re a) (XCMPLX_0.im a) := by
          rw [ARYTM_0.th19 (XCMPLX_0.re_mem_REAL ha) one_isReal rfl,
              ARYTM_0.th19 (XCMPLX_0.im_mem_REAL ha) one_isReal rfl,
              ARYTM_0.th12 (XCMPLX_0.im_mem_REAL ha) zero_isReal rfl,
              ARYTM_0.th12 (XCMPLX_0.re_mem_REAL ha) zero_isReal rfl,
              hopp0, ARYTM_0.th11 (XCMPLX_0.re_mem_REAL ha) zero_isReal rfl,
              ARYTM_0.add_comm zero_isReal (XCMPLX_0.im_mem_REAL ha),
              ARYTM_0.th11 (XCMPLX_0.im_mem_REAL ha) zero_isReal rfl]
    _ = a := XCMPLX_0.mkComplex_re_im ha

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rC one_isReal) ha, mul_one_c ha]

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  have hopp0 : ARYTM_0.opp (∅ : TarskiSet.{u}) = ∅ := by
    rw [← XCMPLX_0.neg_real zero_isReal]
    have h0 := XCMPLX_0.def6 (rC zero_isReal)
    rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h0; exact h0
  calc a *ᶜ ∅
      = ARYTM_0.mkComplex (XCMPLX_0.re a) (XCMPLX_0.im a) *ᶜ ARYTM_0.mkComplex ∅ ∅ := by
          rw [XCMPLX_0.mkComplex_re_im ha, ← XCMPLX_0.lm1]
    _ = ARYTM_0.mkComplex (ARYTM_0.add (ARYTM_0.mul (XCMPLX_0.re a) ∅) (ARYTM_0.opp (ARYTM_0.mul (XCMPLX_0.im a) ∅)))
          (ARYTM_0.add (ARYTM_0.mul (XCMPLX_0.re a) ∅) (ARYTM_0.mul (XCMPLX_0.im a) ∅)) :=
          XCMPLX_0.mul_mkComplex (XCMPLX_0.re_mem_REAL ha) (XCMPLX_0.im_mem_REAL ha) zero_isReal zero_isReal
    _ = ARYTM_0.mkComplex ∅ ∅ := by
          rw [ARYTM_0.th12 (XCMPLX_0.re_mem_REAL ha) zero_isReal rfl,
              ARYTM_0.th12 (XCMPLX_0.im_mem_REAL ha) zero_isReal rfl,
              hopp0, ARYTM_0.th11 zero_isReal zero_isReal rfl]
    _ = ∅ := XCMPLX_0.lm1.symm

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rC zero_isReal) ha, mul_zero_c ha]

private theorem right_distrib_c {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a +ᶜ b) *ᶜ c = (a *ᶜ c) +ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex ha hb) hc, XCMPLX_1.th8 hc ha hb,
      XCMPLX_0.mul_comm hc ha, XCMPLX_0.mul_comm hc hb]

private theorem two_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    XCMPLX_1.two *ᶜ a = a +ᶜ a := by
  rw [two_eq, right_distrib_c (rC one_isReal) (rC one_isReal) ha, one_mul_c ha]

private theorem four_eq_two_mul_two :
    (XCMPLX_1.four : TarskiSet.{u}) = XCMPLX_1.two *ᶜ XCMPLX_1.two := by
  rw [four_eq, three_eq, ← XCMPLX_1.th1 (rC two_isReal) (rC one_isReal) (rC one_isReal),
      ← two_eq, ← two_mul_c (rC two_isReal)]

private theorem le_refl {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (rE ha)

private theorem le_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XREAL_0.lm6 ha hb hc hab hbc

private theorem le_antisymm {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XREAL_0.lm4 ha hb hab hba

private theorem le_total {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (rE ha) (rE hb)

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm hb hc hbc.1 (h ▸ hab))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc hab.1 hbc, fun h => hab.2 (le_antisymm ha hb hab.1 (h ▸ hbc))⟩

private theorem lt_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_le_of_lt ha hb hc hab.1 hbc

private theorem not_le_iff_lt {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : ¬ (a ≤ᵉ b) ↔ b <ᵉ a := by
  constructor
  · intro h
    rcases le_total ha hb with hab | hba
    · exact (h hab).elim
    · exact ⟨hba, fun heq => h (heq ▸ le_refl hb)⟩
  · intro hba hab
    exact hba.2 (le_antisymm hb ha hba.1 hab)

private theorem not_lt_iff_le {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : ¬ (a <ᵉ b) ↔ b ≤ᵉ a := by
  constructor
  · intro h
    rcases le_total ha hb with hab | hba
    · by_cases heq : a = b
      · rw [heq]; exact le_refl hb
      · exact (h ⟨hab, heq⟩).elim
    · exact hba
  · intro hba hab
    exact hab.2 (le_antisymm ha hb hab.1 hba)

private theorem min_eq_left {a b : TarskiSet.{u}} (h : a ≤ᵉ b) : XXREAL_0.min a b = a := by
  rw [XXREAL_0.def9, ite_eq_left h]

private theorem min_eq_right {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : b ≤ᵉ a) :
    XXREAL_0.min a b = b := by
  rw [XXREAL_0.def9]; split
  · exact le_antisymm ha hb ‹_› h
  · rfl

private theorem max_eq_left {a b : TarskiSet.{u}} (h : b ≤ᵉ a) : XXREAL_0.max a b = a := by
  rw [XXREAL_0.def10, ite_eq_left h]

private theorem max_eq_right {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : a ≤ᵉ b) :
    XXREAL_0.max a b = b := by
  rw [XXREAL_0.def10]; split
  · exact le_antisymm ha hb h ‹_›
  · rfl

private theorem min_le_right {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XXREAL_0.min a b ≤ᵉ b := by
  rw [XXREAL_0.min_comm (rE ha) (rE hb)]; exact XXREAL_0.th17 (rE hb) (rE ha)

/-! ## Scheme `RealContinuity` -/

/-- `SQUARE_1:sch RealContinuity` — Dedekind continuity scheme on `REAL`. -/
theorem sch_RealContinuity (P Q : TarskiSet.{u} → Prop)
    (h : ∀ x y : TarskiSet.{u}, XREAL_0.isReal x → XREAL_0.isReal y → P x → Q y → x ≤ᵉ y) :
    ∃ z : TarskiSet.{u}, XREAL_0.isReal z ∧
      ∀ x y : TarskiSet.{u}, XREAL_0.isReal x → XREAL_0.isReal y → P x → Q y → x ≤ᵉ z ∧ z ≤ᵉ y := by
  let X := AXIOMS.sep NUMBERS.REAL P
  let Y := AXIOMS.sep NUMBERS.REAL Q
  have hX : X ⊆ NUMBERS.REAL := fun x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hY : Y ⊆ NUMBERS.REAL := fun y hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hXY : ∀ x y, x ∈ X → y ∈ Y → x ≤ᵉ y := by
    intro x y hx hy
    have ⟨hxR, hxP⟩ := (AXIOMS.sep_iff _ _ _).mp hx
    have ⟨hyR, hyQ⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    exact h x y hxR hyR hxP hyQ
  obtain ⟨z, hzR, hz⟩ := AXIOMS.th1 hX hY hXY
  refine ⟨z, hzR, fun x y hx hy hxP hyQ =>
    hz x y ((AXIOMS.sep_iff _ _ _).mpr ⟨hx, hxP⟩) ((AXIOMS.sep_iff _ _ _).mpr ⟨hy, hyQ⟩)⟩

/-! ## `min` / `max` redefinitions and `Th1`–`Th2` -/

/-- `SQUARE_1` redefinition: `min(x, y) -> Element of REAL`. -/
theorem min_REAL {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    XXREAL_0.min x y ∈ NUMBERS.REAL :=
  XREAL_0.min_isReal hx hy

/-- `SQUARE_1` redefinition: `max(x, y) -> Element of REAL`. -/
theorem max_REAL {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    XXREAL_0.max x y ∈ NUMBERS.REAL :=
  XREAL_0.max_isReal hx hy

/-- `SQUARE_1:1` — `min(x, y) + max(x, y) = x + y`. -/
theorem th1 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    (XXREAL_0.min x y +ᶜ XXREAL_0.max x y) = (x +ᶜ y) := by
  rcases le_total hx hy with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hx hy hxy]
  · rw [min_eq_right hx hy hyx, max_eq_left hyx,
        XCMPLX_0.add_comm (rC hy) (rC hx)]

/-- `SQUARE_1:2` — `0 ≤ x ∧ 0 ≤ y → max(x, y) ≤ x + y`. -/
theorem th2 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y) :
    XXREAL_0.max x y ≤ᵉ (x +ᶜ y) := by
  rcases le_total hx hy with hxy | hyx
  · rw [max_eq_right hx hy hxy]; exact XREAL_1.th31 hx hy hx0
  · rw [max_eq_left hyx, XCMPLX_0.add_comm (rC hx) (rC hy)]
    exact XREAL_1.th31 hy hx hy0

/-! ## Definition `Def1` (`sq`), registrations, redefinitions, and `Th3`–`Th16` -/

/-- `SQUARE_1:def 1` — square `x^2 := x * x`. -/
noncomputable def sq (x : TarskiSet.{u}) : TarskiSet.{u} :=
  x *ᶜ x

/-- `SQUARE_1:def 1` — unfolding equation. -/
theorem def1 (x : TarskiSet.{u}) : sq x = x *ᶜ x := rfl

/-- `SQUARE_1` registration: `cluster x^2 -> complex`. -/
theorem sq_isComplex {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) :
    XCMPLX_0.isComplex (sq x) :=
  XCMPLX_0.mul_isComplex hx hx

/-- `SQUARE_1` registration: `cluster x^2 -> real`. -/
theorem sq_isReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XREAL_0.isReal (sq x) :=
  XREAL_0.mul_isReal hx hx

/-- `SQUARE_1` redefinition: `x^2 -> Element of COMPLEX`. -/
theorem sq_COMPLEX {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.COMPLEX) :
    sq x ∈ NUMBERS.COMPLEX :=
  sq_isComplex hx

/-- `SQUARE_1` redefinition: `x^2 -> Element of REAL`. -/
theorem sq_REAL {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    sq x ∈ NUMBERS.REAL :=
  sq_isReal hx

/-- `SQUARE_1:3` — `a^2 = (-a)^2`. -/
theorem th3 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    sq a = sq (-ᶜ a) :=
  (XCMPLX_1.th176 ha ha).symm

/-- `SQUARE_1:4` — `(a + b)^2 = a^2 + 2*a*b + b^2`. -/
theorem th4 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    sq (a +ᶜ b) = ((sq a +ᶜ ((XCMPLX_1.two *ᶜ a) *ᶜ b)) +ᶜ sq b) := by
  unfold sq
  rw [right_distrib_c ha hb (XCMPLX_0.add_isComplex ha hb),
      XCMPLX_1.th8 ha ha hb, XCMPLX_1.th8 hb ha hb,
      XCMPLX_0.mul_comm hb ha,
      XCMPLX_1.th1 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex ha ha) (XCMPLX_0.mul_isComplex ha hb)) (XCMPLX_0.mul_isComplex ha hb) (XCMPLX_0.mul_isComplex hb hb),
      ← XCMPLX_1.th1 (XCMPLX_0.mul_isComplex ha ha) (XCMPLX_0.mul_isComplex ha hb) (XCMPLX_0.mul_isComplex ha hb),
      ← two_mul_c (XCMPLX_0.mul_isComplex ha hb),
      XCMPLX_1.th4 (rC two_isReal) ha hb]

/-- `SQUARE_1:5` — `(a - b)^2 = a^2 - 2*a*b + b^2`. -/
theorem th5 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    sq (a -ᶜ b) = ((sq a -ᶜ ((XCMPLX_1.two *ᶜ a) *ᶜ b)) +ᶜ sq b) := by
  change sq (a +ᶜ (-ᶜ b)) = _
  rw [th4 ha (XCMPLX_0.neg_isComplex hb), ← th3 hb,
      ← XCMPLX_1.th175 (XCMPLX_0.mul_isComplex (rC two_isReal) ha) hb,
      XCMPLX_1.th174 (XCMPLX_0.mul_isComplex (rC two_isReal) ha) hb]
  rfl

/-- `SQUARE_1:6` — `(a + 1)^2 = a^2 + 2*a + 1`. -/
theorem th6 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    sq (a +ᶜ FUNCT_3.one) = ((sq a +ᶜ (XCMPLX_1.two *ᶜ a)) +ᶜ FUNCT_3.one) := by
  rw [th4 ha (rC one_isReal), mul_one_c (XCMPLX_0.mul_isComplex (rC two_isReal) ha)]
  unfold sq; rw [mul_one_c (rC one_isReal)]

/-- `SQUARE_1:7` — `(a - 1)^2 = a^2 - 2*a + 1`. -/
theorem th7 {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    sq (a -ᶜ FUNCT_3.one) = ((sq a -ᶜ (XCMPLX_1.two *ᶜ a)) +ᶜ FUNCT_3.one) := by
  rw [th5 ha (rC one_isReal), mul_one_c (XCMPLX_0.mul_isComplex (rC two_isReal) ha)]
  unfold sq; rw [mul_one_c (rC one_isReal)]

/-- `SQUARE_1:8` — `(a - b) * (a + b) = a^2 - b^2`. -/
theorem th8 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    ((a -ᶜ b) *ᶜ (a +ᶜ b)) = (sq a -ᶜ sq b) := by
  unfold sq
  rw [XCMPLX_1.th8 (XCMPLX_0.sub_isComplex ha hb) ha hb,
      XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ha hb) ha,
      XCMPLX_1.th40 ha ha hb,
      XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ha hb) hb,
      XCMPLX_1.th40 hb ha hb,
      XCMPLX_0.mul_comm hb ha]
  -- ((a*a - a*b) + (a*b - b*b)) = a*a - b*b
  have h1 := XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex ha ha) (XCMPLX_0.mul_isComplex ha hb))
    (XCMPLX_0.mul_isComplex ha hb) (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hb hb))
  change ((a *ᶜ a -ᶜ a *ᶜ b) +ᶜ (a *ᶜ b +ᶜ -ᶜ (b *ᶜ b))) = a *ᶜ a +ᶜ -ᶜ (b *ᶜ b)
  rw [h1, ← XCMPLX_1.th27 (XCMPLX_0.mul_isComplex ha ha) (XCMPLX_0.mul_isComplex ha hb)]

/-- `SQUARE_1:9` — `(a * b)^2 = a^2 * b^2`. -/
theorem th9 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    sq (a *ᶜ b) = (sq a *ᶜ sq b) := by
  unfold sq
  rw [← XCMPLX_1.th4 ha hb (XCMPLX_0.mul_isComplex ha hb),
      XCMPLX_1.th4 hb ha hb, XCMPLX_0.mul_comm hb ha,
      ← XCMPLX_1.th4 ha hb hb, XCMPLX_1.th4 ha ha (XCMPLX_0.mul_isComplex hb hb)]

/-- `SQUARE_1:10` — `a^2 - b^2 ≠ 0 → 1 / (a + b) = (a - b) / (a^2 - b^2)`. -/
theorem th10 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : (sq a -ᶜ sq b) ≠ ∅) :
    (FUNCT_3.one /ᶜ (a +ᶜ b)) = ((a -ᶜ b) /ᶜ (sq a -ᶜ sq b)) := by
  have hne : (a -ᶜ b) ≠ ∅ := by
    intro h0; apply h; rw [← th8 ha hb, h0, zero_mul_c (XCMPLX_0.add_isComplex ha hb)]
  rw [← th8 ha hb, XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.add_isComplex ha hb),
      XCMPLX_1.th91 (rC one_isReal) (XCMPLX_0.add_isComplex ha hb) (XCMPLX_0.sub_isComplex ha hb) hne,
      one_mul_c (XCMPLX_0.sub_isComplex ha hb)]

/-- `SQUARE_1:11` — `a^2 - b^2 ≠ 0 → 1 / (a - b) = (a + b) / (a^2 - b^2)`. -/
theorem th11 {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (h : (sq a -ᶜ sq b) ≠ ∅) :
    (FUNCT_3.one /ᶜ (a -ᶜ b)) = ((a +ᶜ b) /ᶜ (sq a -ᶜ sq b)) := by
  have hne : (a +ᶜ b) ≠ ∅ := by
    intro h0; apply h; rw [← th8 ha hb, h0, mul_zero_c (XCMPLX_0.sub_isComplex ha hb)]
  rw [← th8 ha hb,
      XCMPLX_1.th91 (rC one_isReal) (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.add_isComplex ha hb) hne,
      one_mul_c (XCMPLX_0.add_isComplex ha hb)]

/-- `SQUARE_1:12` — `0 ≠ a → 0 < a^2`. -/
theorem th12 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (h : (∅ : TarskiSet.{u}) ≠ a) :
    (∅ : TarskiSet.{u}) <ᵉ sq a :=
  ⟨XREAL_1.th63 ha, fun h0 => by
    rcases XCMPLX_1.th6 (rC ha) (rC ha) h0.symm with h' | h'
    · exact h h'.symm
    · exact h h'.symm⟩

/-- `SQUARE_1:13` — `0 < a ∧ a < 1 → a^2 < a`. -/
theorem th13 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) :
    sq a <ᵉ a :=
  XREAL_1.th157 ha ha ha0 ha1

/-- `SQUARE_1:14` — `1 < a → a < a^2`. -/
theorem th14 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha1 : FUNCT_3.one <ᵉ a) : a <ᵉ sq a :=
  XREAL_1.th155 ha ha (lt_trans zero_isReal one_isReal ha zero_lt_one ha1) ha1

/-- `SQUARE_1:Lm1` — `0 < a → ∃ x, 0 < x ∧ x^2 < a`. -/
theorem lm1 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    ∃ x : TarskiSet.{u}, XREAL_0.isReal x ∧ (∅ : TarskiSet.{u}) <ᵉ x ∧ sq x <ᵉ a := by
  rcases le_total ha one_isReal with ha1 | h1a
  · by_cases heq : a = FUNCT_3.one
    · refine ⟨FUNCT_3.one /ᶜ XCMPLX_1.two, XREAL_0.div_isReal one_isReal two_isReal,
        XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two, ?_⟩
      rw [heq]
      have hhalf_lt1 : (FUNCT_3.one /ᶜ XCMPLX_1.two) <ᵉ FUNCT_3.one := XREAL_1.th216 one_isReal zero_lt_one
      exact lt_trans (sq_isReal (XREAL_0.div_isReal one_isReal two_isReal))
        (XREAL_0.div_isReal one_isReal two_isReal) one_isReal
        (th13 (XREAL_0.div_isReal one_isReal two_isReal)
          (XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two) hhalf_lt1) hhalf_lt1
    · exact ⟨a, ha, ha0, th13 ha ha0 ⟨ha1, heq⟩⟩
  · refine ⟨FUNCT_3.one /ᶜ XCMPLX_1.two, XREAL_0.div_isReal one_isReal two_isReal,
      XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two, ?_⟩
    have hhalf_lt1 : (FUNCT_3.one /ᶜ XCMPLX_1.two) <ᵉ FUNCT_3.one := XREAL_1.th216 one_isReal zero_lt_one
    have hsq_lt1 : sq (FUNCT_3.one /ᶜ XCMPLX_1.two) <ᵉ FUNCT_3.one :=
      lt_trans (sq_isReal (XREAL_0.div_isReal one_isReal two_isReal))
        (XREAL_0.div_isReal one_isReal two_isReal) one_isReal
        (th13 (XREAL_0.div_isReal one_isReal two_isReal)
          (XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two) hhalf_lt1) hhalf_lt1
    exact lt_of_lt_of_le (sq_isReal (XREAL_0.div_isReal one_isReal two_isReal)) one_isReal ha hsq_lt1 h1a

/-- `SQUARE_1:15` — `0 ≤ x ∧ x ≤ y → x^2 ≤ y^2`. -/
theorem th15 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxy : x ≤ᵉ y) : sq x ≤ᵉ sq y :=
  XREAL_1.th66 hx hy hx hy hx0 hxy hx0 hxy

/-- `SQUARE_1:16` — `0 ≤ x ∧ x < y → x^2 < y^2`. -/
theorem th16 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxy : x <ᵉ y) : sq x <ᵉ sq y :=
  XREAL_1.th96 hx hy hx hy hx0 hx0 hxy hxy

/-- `SQUARE_1:Lm2` — `0 ≤ x ∧ 0 ≤ y ∧ x^2 = y^2 → x = y`. -/
theorem lm2 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y)
    (h : sq x = sq y) : x = y := by
  rcases le_total hx hy with hxy | hyx
  · by_cases heq : x = y
    · exact heq
    · exact ((th16 hx hy hx0 ⟨hxy, heq⟩).2 h).elim
  · by_cases heq : y = x
    · exact heq.symm
    · exact ((th16 hy hx hy0 ⟨hyx, heq⟩).2 h.symm).elim

/-! ## Definition `Def2` (`sqrt`) and `Th17`–`Th39` -/

theorem sqrt_exists {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    ∃ z : TarskiSet.{u}, XREAL_0.isReal z ∧ (∅ : TarskiSet.{u}) ≤ᵉ z ∧ sq z = a := by
  let P : TarskiSet.{u} → Prop := fun x => x ≤ᵉ ∅ ∨ sq x ≤ᵉ a
  let Q : TarskiSet.{u} → Prop := fun y => (∅ : TarskiSet.{u}) ≤ᵉ y ∧ a ≤ᵉ sq y
  have hPQ : ∀ x y, XREAL_0.isReal x → XREAL_0.isReal y → P x → Q y → x ≤ᵉ y := by
    intro x y hx hy hxP hyQ
    rcases hxP with hx0 | hxsq
    · exact le_trans hx zero_isReal hy hx0 hyQ.1
    · by_cases hle0 : x ≤ᵉ ∅
      · exact le_trans hx zero_isReal hy hle0 hyQ.1
      · have hxpos : (∅ : TarskiSet.{u}) <ᵉ x := (not_le_iff_lt hx zero_isReal).mp hle0
        rw [← not_lt_iff_le hy hx]
        intro hyx
        have hsqlt : sq y <ᵉ sq x := th16 hy hx hyQ.1 hyx
        exact hsqlt.2 (le_antisymm (sq_isReal hy) (sq_isReal hx) hsqlt.1 (le_trans (sq_isReal hx) ha (sq_isReal hy) hxsq hyQ.2))
  obtain ⟨z, hzR, hz⟩ := sch_RealContinuity P Q hPQ
  have hP0 : P ∅ := Or.inl (le_refl zero_isReal)
  have hQa1 : Q (a +ᶜ FUNCT_3.one) := by
    refine ⟨le_trans zero_isReal ha (XREAL_0.add_isReal ha one_isReal) ha0 (XREAL_1.th29 one_isReal ha zero_lt_one).1, ?_⟩
    rw [th6 (rC ha)]
    have h1 : a ≤ᵉ (a +ᶜ FUNCT_3.one) := (XREAL_1.th29 one_isReal ha zero_lt_one).1
    have h2 : a ≤ᵉ (XCMPLX_1.two *ᶜ a) := by
      rw [two_mul_c (rC ha)]; exact XREAL_1.th31 ha ha ha0
    have h3 : (∅ : TarskiSet.{u}) ≤ᵉ sq a := XREAL_1.th63 ha
    have h4 : a ≤ᵉ (sq a +ᶜ (XCMPLX_1.two *ᶜ a)) :=
      XREAL_1.th38 (sq_isReal ha) ha (XREAL_0.mul_isReal two_isReal ha) h3 h2
    exact le_trans ha (XREAL_0.add_isReal (sq_isReal ha) (XREAL_0.mul_isReal two_isReal ha))
      (XREAL_0.add_isReal (XREAL_0.add_isReal (sq_isReal ha) (XCMPLX_1.two *ᶜ a |> fun _ => XREAL_0.mul_isReal two_isReal ha)) one_isReal)
      h4 (XREAL_1.th29 one_isReal (XREAL_0.add_isReal (sq_isReal ha) (XREAL_0.mul_isReal two_isReal ha)) zero_lt_one).1
  have hz0 : (∅ : TarskiSet.{u}) ≤ᵉ z := (hz ∅ (a +ᶜ FUNCT_3.one) zero_isReal (XREAL_0.add_isReal ha one_isReal) hP0 hQa1).1
  refine ⟨z, hzR, hz0, Classical.byContradiction fun hne => ?_⟩
  rcases le_total (sq_isReal hzR) ha with hle | hge
  · have hlt : sq z <ᵉ a := ⟨hle, hne⟩
    by_cases hz_eq0 : z = ∅
    · rw [hz_eq0] at hlt
      have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a := by
        unfold sq at hlt; rw [zero_mul_c (rC zero_isReal)] at hlt; exact hlt
      obtain ⟨c, hcR, hc0, hcsq⟩ := lm1 ha ha_pos
      have hc_le_z := (hz c (a +ᶜ FUNCT_3.one) hcR (XREAL_0.add_isReal ha one_isReal) (Or.inr hcsq.1) hQa1).1
      rw [hz_eq0] at hc_le_z
      exact hc0.2 (le_antisymm zero_isReal hcR hc0.1 hc_le_z)
    · have hzpos : (∅ : TarskiSet.{u}) <ᵉ z := ⟨hz0, fun e => hz_eq0 e.symm⟩
      let b := a -ᶜ sq z
      have hbR : XREAL_0.isReal b := XREAL_0.sub_isReal ha (sq_isReal hzR)
      have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := XREAL_1.th50 (sq_isReal hzR) ha hlt
      have hb2_pos : (∅ : TarskiSet.{u}) <ᵉ (b /ᶜ XCMPLX_1.two) := XREAL_1.th215 hbR hb0
      obtain ⟨c, hcR, hc0, hcsq⟩ := lm1 (XREAL_0.div_isReal hbR two_isReal) hb2_pos
      have h4z_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.four *ᶜ z) := XREAL_1.th129 four_isReal hzR zero_lt_four hzpos
      have hb4z_pos : (∅ : TarskiSet.{u}) <ᵉ (b /ᶜ (XCMPLX_1.four *ᶜ z)) :=
        XREAL_1.th139 hbR (XREAL_0.mul_isReal four_isReal hzR) hb0 h4z_pos
      let eps := XXREAL_0.min c (b /ᶜ (XCMPLX_1.four *ᶜ z))
      have hepsR : XREAL_0.isReal eps := XREAL_0.min_isReal hcR (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal four_isReal hzR))
      have heps_pos : (∅ : TarskiSet.{u}) <ᵉ eps := by
        rcases le_total hcR (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal four_isReal hzR)) with h1 | h1
        · change (∅ : TarskiSet.{u}) <ᵉ XXREAL_0.min c (b /ᶜ (XCMPLX_1.four *ᶜ z))
          rw [min_eq_left h1]; exact hc0
        · change (∅ : TarskiSet.{u}) <ᵉ XXREAL_0.min c (b /ᶜ (XCMPLX_1.four *ᶜ z))
          rw [min_eq_right hcR (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal four_isReal hzR)) h1]
          exact hb4z_pos
      have heps_le_c : eps ≤ᵉ c := XXREAL_0.th17 (rE hcR) (rE (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal four_isReal hzR)))
      have heps_le_b4z : eps ≤ᵉ (b /ᶜ (XCMPLX_1.four *ᶜ z)) :=
        min_le_right hcR (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal four_isReal hzR))
      have h2z_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two *ᶜ z) := XREAL_1.th129 two_isReal hzR zero_lt_two hzpos
      have h16 : ((XCMPLX_1.two *ᶜ z) *ᶜ eps) ≤ᵉ (b /ᶜ XCMPLX_1.two) := by
        have hm := XREAL_1.th64 hepsR (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal four_isReal hzR))
          (XREAL_0.mul_isReal two_isReal hzR) heps_le_b4z h2z_pos.1
        rw [XCMPLX_0.mul_comm (rC hepsR) (rC (XREAL_0.mul_isReal two_isReal hzR))] at hm
        have h4eq : (b /ᶜ (XCMPLX_1.four *ᶜ z)) *ᶜ (XCMPLX_1.two *ᶜ z) = b /ᶜ XCMPLX_1.two := by
          rw [four_eq_two_mul_two, ← XCMPLX_1.th4 (rC two_isReal) (rC two_isReal) (rC hzR),
              XCMPLX_1.th78 (rC hbR) (rC two_isReal) (rC (XREAL_0.mul_isReal two_isReal hzR)),
              XCMPLX_1.th87 (rC (XREAL_0.div_isReal hbR two_isReal)) (rC (XREAL_0.mul_isReal two_isReal hzR)) (fun e => h2z_pos.2 e.symm)]
        rw [h4eq] at hm; exact hm
      have hsq_eps : sq eps ≤ᵉ (b /ᶜ XCMPLX_1.two) :=
        le_trans (sq_isReal hepsR) (sq_isReal hcR) (XREAL_0.div_isReal hbR two_isReal)
          (th15 hepsR hcR heps_pos.1 heps_le_c) hcsq.1
      have hsum : (((XCMPLX_1.two *ᶜ z) *ᶜ eps) +ᶜ sq eps) ≤ᵉ b := by
        have h := XREAL_1.th7 (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR)
          (XREAL_0.div_isReal hbR two_isReal) (sq_isReal hepsR) (XREAL_0.div_isReal hbR two_isReal) h16 hsq_eps
        have hhalf : (b /ᶜ XCMPLX_1.two) +ᶜ (b /ᶜ XCMPLX_1.two) = b := by
          rw [← two_mul_c (rC (XREAL_0.div_isReal hbR two_isReal)),
              XCMPLX_0.mul_comm (rC two_isReal) (rC (XREAL_0.div_isReal hbR two_isReal)),
              XCMPLX_1.th87 (rC hbR) (rC two_isReal) (fun e => zero_lt_two.2 e.symm)]
        rw [hhalf] at h; exact h
      have hsq_zeps : sq (z +ᶜ eps) ≤ᵉ a := by
        rw [th4 (rC hzR) (rC hepsR),
            ← XCMPLX_1.th1 (rC (sq_isReal hzR)) (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR)) (rC (sq_isReal hepsR))]
        have h := XREAL_1.th6 (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR) (sq_isReal hepsR))
          hbR (sq_isReal hzR) |>.mp hsum
        rw [XCMPLX_0.add_comm (rC (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR) (sq_isReal hepsR))) (rC (sq_isReal hzR)),
            ← XCMPLX_1.th27 (rC ha) (rC (sq_isReal hzR))] at h
        exact h
      have hzeps_le_z := (hz (z +ᶜ eps) (a +ᶜ FUNCT_3.one) (XREAL_0.add_isReal hzR hepsR)
        (XREAL_0.add_isReal ha one_isReal) (Or.inr hsq_zeps) hQa1).1
      have hz_lt_zeps := XREAL_1.th29 hepsR hzR heps_pos
      exact hz_lt_zeps.2 (le_antisymm hzR (XREAL_0.add_isReal hzR hepsR) hz_lt_zeps.1 hzeps_le_z)
  · have hlt : a <ᵉ sq z := ⟨hge, fun e => hne e.symm⟩
    have hzpos : (∅ : TarskiSet.{u}) <ᵉ z := by
      refine ⟨hz0, fun h0 => ?_⟩
      rw [← h0] at hlt; unfold sq at hlt; rw [zero_mul_c (rC zero_isReal)] at hlt
      exact hlt.2 (le_antisymm ha zero_isReal hlt.1 ha0)
    let b := sq z -ᶜ a
    have hbR : XREAL_0.isReal b := XREAL_0.sub_isReal (sq_isReal hzR) ha
    have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := XREAL_1.th50 ha (sq_isReal hzR) hlt
    have h2z_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two *ᶜ z) := XREAL_1.th129 two_isReal hzR zero_lt_two hzpos
    have hb2z_pos : (∅ : TarskiSet.{u}) <ᵉ (b /ᶜ (XCMPLX_1.two *ᶜ z)) :=
      XREAL_1.th139 hbR (XREAL_0.mul_isReal two_isReal hzR) hb0 h2z_pos
    let eps := XXREAL_0.min (b /ᶜ (XCMPLX_1.two *ᶜ z)) z
    have hepsR : XREAL_0.isReal eps := XREAL_0.min_isReal (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal two_isReal hzR)) hzR
    have heps_pos : (∅ : TarskiSet.{u}) <ᵉ eps := by
      rcases le_total (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal two_isReal hzR)) hzR with h1 | h1
      · change (∅ : TarskiSet.{u}) <ᵉ XXREAL_0.min (b /ᶜ (XCMPLX_1.two *ᶜ z)) z
        rw [min_eq_left h1]; exact hb2z_pos
      · change (∅ : TarskiSet.{u}) <ᵉ XXREAL_0.min (b /ᶜ (XCMPLX_1.two *ᶜ z)) z
        rw [min_eq_right (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal two_isReal hzR)) hzR h1]; exact hzpos
    have heps_le_b2z : eps ≤ᵉ (b /ᶜ (XCMPLX_1.two *ᶜ z)) :=
      XXREAL_0.th17 (rE (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal two_isReal hzR))) (rE hzR)
    have heps_le_z : eps ≤ᵉ z :=
      min_le_right (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal two_isReal hzR)) hzR
    have h2zeps_le_b : ((XCMPLX_1.two *ᶜ z) *ᶜ eps) ≤ᵉ b := by
      have hm := XREAL_1.th64 hepsR (XREAL_0.div_isReal hbR (XREAL_0.mul_isReal two_isReal hzR))
        (XREAL_0.mul_isReal two_isReal hzR) heps_le_b2z h2z_pos.1
      rw [XCMPLX_0.mul_comm (rC hepsR) (rC (XREAL_0.mul_isReal two_isReal hzR)),
          XCMPLX_1.th87 (rC hbR) (rC (XREAL_0.mul_isReal two_isReal hzR)) (fun e => h2z_pos.2 e.symm)] at hm
      exact hm
    have hdiff_le_b : (((XCMPLX_1.two *ᶜ z) *ᶜ eps) -ᶜ sq eps) ≤ᵉ b :=
      le_trans (XREAL_0.sub_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR) (sq_isReal hepsR))
        (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR) hbR
        (XREAL_1.th43 (sq_isReal hepsR) (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR) (XREAL_1.th63 hepsR))
        h2zeps_le_b
    have ha_le_sq : a ≤ᵉ sq (z -ᶜ eps) := by
      rw [th5 (rC hzR) (rC hepsR)]
      have heq : (sq z -ᶜ ((XCMPLX_1.two *ᶜ z) *ᶜ eps)) +ᶜ sq eps =
                 sq z -ᶜ (((XCMPLX_1.two *ᶜ z) *ᶜ eps) -ᶜ sq eps) := by
        rw [XCMPLX_1.th37 (rC (sq_isReal hzR)) (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR)) (rC (sq_isReal hepsR))]
      rw [heq]
      have ha_eq : a = sq z -ᶜ b := by
        rw [XCMPLX_1.th37 (rC (sq_isReal hzR)) (rC (sq_isReal hzR)) (rC ha),
            XCMPLX_1.th14 (rC (sq_isReal hzR)), zero_add_c (rC ha)]
      rw [ha_eq]
      exact (XREAL_1.th10 (XREAL_0.sub_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hzR) hepsR) (sq_isReal hepsR))
        hbR (sq_isReal hzR)).mp hdiff_le_b
    have hQzeps : Q (z -ᶜ eps) := ⟨XREAL_1.th48 hepsR hzR heps_le_z, ha_le_sq⟩
    have hz_le_zeps := (hz ∅ (z -ᶜ eps) zero_isReal (XREAL_0.sub_isReal hzR hepsR) hP0 hQzeps).2
    have hzeps_lt_z := XREAL_1.th44 hepsR hzR heps_pos
    exact hzeps_lt_z.2 (le_antisymm (XREAL_0.sub_isReal hzR hepsR) hzR hzeps_lt_z.1 hz_le_zeps)

/-- `SQUARE_1:def 2` — square root `sqrt a` for `0 ≤ a` (returns `0` otherwise). -/
noncomputable def sqrt (a : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : XREAL_0.isReal a ∧ (∅ : TarskiSet.{u}) ≤ᵉ a then
    Classical.choose (sqrt_exists h.1 h.2)
  else ∅

/-- `SQUARE_1` registration: `sqrt a` is real. -/
theorem sqrt_isReal (a : TarskiSet.{u}) : XREAL_0.isReal (sqrt a) := by
  unfold sqrt
  by_cases h : XREAL_0.isReal a ∧ (∅ : TarskiSet.{u}) ≤ᵉ a
  · rw [dite_eq_left h]; exact (Classical.choose_spec (sqrt_exists h.1 h.2)).1
  · rw [dite_eq_right h]; exact zero_isReal

/-- `SQUARE_1` redefinition: `sqrt a -> Element of REAL`. -/
theorem sqrt_REAL (a : TarskiSet.{u}) : sqrt a ∈ NUMBERS.REAL :=
  sqrt_isReal a

/-- `SQUARE_1:def 2` — characterizing property of `sqrt a`:
    for `0 ≤ a`, `0 ≤ sqrt a ∧ (sqrt a)^2 = a`. -/
theorem def2 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    (∅ : TarskiSet.{u}) ≤ᵉ sqrt a ∧ sq (sqrt a) = a := by
  unfold sqrt
  rw [dite_eq_left ⟨ha, ha0⟩]
  exact (Classical.choose_spec (sqrt_exists ha ha0)).2

/-- Uniqueness half of `SQUARE_1:def 2`: `0 ≤ a ∧ 0 ≤ x ∧ x^2 = a → sqrt a = x`. -/
theorem def2_uniq {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (h : sq x = a) :
    sqrt a = x :=
  lm2 (sqrt_isReal a) hx (def2 ha ha0).1 hx0 ((def2 ha ha0).2.trans h.symm)

/-- `SQUARE_1:17` — `sqrt 0 = 0`. -/
theorem th17 : sqrt (∅ : TarskiSet.{u}) = ∅ :=
  def2_uniq zero_isReal zero_isReal (le_refl zero_isReal) (le_refl zero_isReal) (zero_mul_c (rC zero_isReal))

/-- `SQUARE_1:18` — `sqrt 1 = 1`. -/
theorem th18 : sqrt (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one :=
  def2_uniq one_isReal one_isReal XREAL_0.lm8 XREAL_0.lm8 (one_mul_c (rC one_isReal))

/-- `SQUARE_1:Lm3` — `0 ≤ x ∧ x < y → sqrt x < sqrt y`. -/
theorem lm3 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxy : x <ᵉ y) : sqrt x <ᵉ sqrt y := by
  have hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y := le_trans zero_isReal hx hy hx0 hxy.1
  rw [← not_le_iff_lt (sqrt_isReal y) (sqrt_isReal x)]
  intro hle
  have hsq := th15 (sqrt_isReal y) (sqrt_isReal x) (def2 hy hy0).1 hle
  rw [(def2 hy hy0).2, (def2 hx hx0).2] at hsq
  exact hxy.2 (le_antisymm hx hy hxy.1 hsq)

/-- `SQUARE_1:19` — `1 < sqrt 2`. -/
theorem th19 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ sqrt XCMPLX_1.two := by
  rw [← th18]; exact lm3 one_isReal two_isReal XREAL_0.lm8 one_lt_two

/-- `SQUARE_1:Lm4` — `2^2 = 2 * 2`. -/
theorem lm4 : sq (XCMPLX_1.two : TarskiSet.{u}) = XCMPLX_1.two *ᶜ XCMPLX_1.two := rfl

/-- `SQUARE_1:20` — `sqrt 4 = 2`. -/
theorem th20 : sqrt (XCMPLX_1.four : TarskiSet.{u}) = XCMPLX_1.two :=
  def2_uniq four_isReal two_isReal zero_lt_four.1 zero_lt_two.1 four_eq_two_mul_two.symm

/-- `SQUARE_1:21` — `sqrt 2 < 2`. -/
theorem th21 : sqrt (XCMPLX_1.two : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  have h24 : (XCMPLX_1.two : TarskiSet.{u}) <ᵉ XCMPLX_1.four := by
    rw [four_eq, three_eq]
    exact lt_trans two_isReal (XREAL_0.add_isReal two_isReal one_isReal)
      (XREAL_0.add_isReal (XREAL_0.add_isReal two_isReal one_isReal) one_isReal)
      (XREAL_1.th29 one_isReal two_isReal zero_lt_one)
      (XREAL_1.th29 one_isReal (XREAL_0.add_isReal two_isReal one_isReal) zero_lt_one)
  have h := lm3 two_isReal four_isReal zero_lt_two.1 h24
  rw [th20] at h; exact h

/-- `SQUARE_1:22` — `0 ≤ a → sqrt (a^2) = a`. -/
theorem th22 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    sqrt (sq a) = a :=
  def2_uniq (sq_isReal ha) ha (XREAL_1.th63 ha) ha0 rfl

/-- `SQUARE_1:23` — `a ≤ 0 → sqrt (a^2) = -a`. -/
theorem th23 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : a ≤ᵉ ∅) :
    sqrt (sq a) = -ᶜ a := by
  have hna0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a) := by
    have := XREAL_1.th24 ha zero_isReal |>.mp ha0
    have hneg0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
      have h := XCMPLX_0.def6 (rC zero_isReal)
      rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h; exact h
    rw [hneg0] at this; exact this
  rw [th3 (rC ha)]; exact th22 (XREAL_0.neg_isReal ha) hna0

/-- `SQUARE_1:24` — `0 ≤ a ∧ sqrt a = 0 → a = 0`. -/
theorem th24 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (h : sqrt a = ∅) : a = ∅ := by
  have hsq := (def2 ha ha0).2
  rw [h] at hsq; unfold sq at hsq; rw [zero_mul_c (rC zero_isReal)] at hsq
  exact hsq.symm

/-- `SQUARE_1:25` — `0 < a → 0 < sqrt a`. -/
theorem th25 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    (∅ : TarskiSet.{u}) <ᵉ sqrt a :=
  ⟨(def2 ha ha0.1).1, fun h => ha0.2 (th24 ha ha0.1 h.symm).symm⟩

/-- `SQUARE_1:26` — `0 ≤ x ∧ x ≤ y → sqrt x ≤ sqrt y`. -/
theorem th26 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxy : x ≤ᵉ y) : sqrt x ≤ᵉ sqrt y := by
  by_cases heq : x = y
  · rw [heq]; exact le_refl (sqrt_isReal y)
  · exact (lm3 hx hy hx0 ⟨hxy, heq⟩).1

/-- `SQUARE_1:27` — `0 ≤ x ∧ x < y → sqrt x < sqrt y`. -/
theorem th27 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxy : x <ᵉ y) : sqrt x <ᵉ sqrt y :=
  lm3 hx hy hx0 hxy

/-- `SQUARE_1:28` — `0 ≤ x ∧ 0 ≤ y ∧ sqrt x = sqrt y → x = y`. -/
theorem th28 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y)
    (h : sqrt x = sqrt y) : x = y := by
  rw [← (def2 hx hx0).2, ← (def2 hy hy0).2, h]

/-- `SQUARE_1:29` — `0 ≤ a ∧ 0 ≤ b → sqrt (a * b) = sqrt a * sqrt b`. -/
theorem th29 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    sqrt (a *ᶜ b) = (sqrt a *ᶜ sqrt b) := by
  refine def2_uniq (XREAL_0.mul_isReal ha hb) (XREAL_0.mul_isReal (sqrt_isReal a) (sqrt_isReal b))
    (XREAL_1.th127 ha hb ha0 hb0)
    (XREAL_1.th127 (sqrt_isReal a) (sqrt_isReal b) (def2 ha ha0).1 (def2 hb hb0).1) ?_
  rw [th9 (rC (sqrt_isReal a)) (rC (sqrt_isReal b)), (def2 ha ha0).2, (def2 hb hb0).2]

/-- `SQUARE_1:30` — `0 ≤ a ∧ 0 ≤ b → sqrt (a / b) = sqrt a / sqrt b`. -/
theorem th30 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    sqrt (a /ᶜ b) = (sqrt a /ᶜ sqrt b) := by
  by_cases h0 : b = ∅
  · rw [h0, XCMPLX_1.th49 (rC ha), th17, XCMPLX_1.th49 (rC (sqrt_isReal a))]
  · have hsb_ne : sqrt b ≠ ∅ := fun h => h0 (th24 hb hb0 h)
    refine def2_uniq (XREAL_0.div_isReal ha hb) (XREAL_0.div_isReal (sqrt_isReal a) (sqrt_isReal b))
      (XREAL_1.th136 ha hb ha0 hb0)
      (XREAL_1.th136 (sqrt_isReal a) (sqrt_isReal b) (def2 ha ha0).1 (def2 hb hb0).1) ?_
    unfold sq
    rw [XCMPLX_1.th76 (rC (sqrt_isReal a)) (rC (sqrt_isReal b)) (rC (sqrt_isReal a)) (rC (sqrt_isReal b))]
    have ha' : sqrt a *ᶜ sqrt a = a := (def2 ha ha0).2
    have hb' : sqrt b *ᶜ sqrt b = b := (def2 hb hb0).2
    rw [ha', hb']

/-- `SQUARE_1:31` — `0 ≤ a ∧ 0 ≤ b → (sqrt (a + b) = 0 ↔ a = 0 ∧ b = 0)`. -/
theorem th31 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    sqrt (a +ᶜ b) = ∅ ↔ a = ∅ ∧ b = ∅ := by
  constructor
  · intro h
    have hab0 : a +ᶜ b = ∅ := th24 (XREAL_0.add_isReal ha hb) (XREAL_1.th33 ha hb ha0 hb0) h
    have ha_eq := XREAL_1.th27 ha hb ha0 hb0 hab0
    rw [ha_eq, zero_add_c (rC hb)] at hab0
    exact ⟨ha_eq, hab0⟩
  · rintro ⟨rfl, rfl⟩
    rw [add_zero_c (rC zero_isReal), th17]

/-- `SQUARE_1:32` — `0 < a → sqrt (1 / a) = 1 / sqrt a`. -/
theorem th32 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    sqrt (FUNCT_3.one /ᶜ a) = (FUNCT_3.one /ᶜ sqrt a) := by
  rw [th30 one_isReal ha XREAL_0.lm8 ha0.1, th18]

/-- `SQUARE_1:33` — `0 < a → sqrt a / a = 1 / sqrt a`. -/
theorem th33 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    (sqrt a /ᶜ a) = (FUNCT_3.one /ᶜ sqrt a) := by
  have hne : sqrt a ≠ ∅ := fun h => ha0.2 (th24 ha ha0.1 h).symm
  have hsq : sqrt a *ᶜ sqrt a = a := (def2 ha ha0.1).2
  rw [XCMPLX_1.th91 (rC one_isReal) (rC (sqrt_isReal a)) (rC (sqrt_isReal a)) hne,
      one_mul_c (rC (sqrt_isReal a)), hsq]

/-- `SQUARE_1:34` — `0 < a → a / sqrt a = sqrt a`. -/
theorem th34 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    (a /ᶜ sqrt a) = sqrt a := by
  have hne : sqrt a ≠ ∅ := fun h => ha0.2 (th24 ha ha0.1 h).symm
  have hsq : sqrt a *ᶜ sqrt a = a := (def2 ha ha0.1).2
  calc a /ᶜ sqrt a = (sqrt a *ᶜ sqrt a) /ᶜ sqrt a := by rw [hsq]
    _ = sqrt a := (XCMPLX_1.th89 (rC (sqrt_isReal a)) (rC (sqrt_isReal a)) hne).symm

/-- `SQUARE_1:35` — `0 ≤ a ∧ 0 ≤ b → (sqrt a - sqrt b) * (sqrt a + sqrt b) = a - b`. -/
theorem th35 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    ((sqrt a -ᶜ sqrt b) *ᶜ (sqrt a +ᶜ sqrt b)) = (a -ᶜ b) := by
  rw [th8 (rC (sqrt_isReal a)) (rC (sqrt_isReal b)), (def2 ha ha0).2, (def2 hb hb0).2]

/-- `SQUARE_1:Lm5` — `0 ≤ a ∧ 0 ≤ b ∧ a ≠ b → (sqrt a)^2 - (sqrt b)^2 ≠ 0`. -/
theorem lm5 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (hab : a ≠ b) :
    (sq (sqrt a) -ᶜ sq (sqrt b)) ≠ ∅ := by
  rw [(def2 ha ha0).2, (def2 hb hb0).2]
  intro h
  have h1 : (a -ᶜ b) +ᶜ b = (∅ : TarskiSet.{u}) +ᶜ b := congrArg (fun x => x +ᶜ b) h
  rw [← XCMPLX_1.th27 (rC ha) (rC hb), zero_add_c (rC hb)] at h1
  exact hab h1

/-- `SQUARE_1:36` — `0 ≤ a ∧ 0 ≤ b ∧ a ≠ b → 1 / (sqrt a + sqrt b) = (sqrt a - sqrt b) / (a - b)`. -/
theorem th36 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (hab : a ≠ b) :
    (FUNCT_3.one /ᶜ (sqrt a +ᶜ sqrt b)) = ((sqrt a -ᶜ sqrt b) /ᶜ (a -ᶜ b)) := by
  have h := th10 (rC (sqrt_isReal a)) (rC (sqrt_isReal b)) (lm5 ha hb ha0 hb0 hab)
  rw [(def2 ha ha0).2, (def2 hb hb0).2] at h
  exact h

/-- `SQUARE_1:37` — `0 ≤ b ∧ b < a → 1 / (sqrt a + sqrt b) = (sqrt a - sqrt b) / (a - b)`. -/
theorem th37 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (hba : b <ᵉ a) :
    (FUNCT_3.one /ᶜ (sqrt a +ᶜ sqrt b)) = ((sqrt a -ᶜ sqrt b) /ᶜ (a -ᶜ b)) :=
  th36 ha hb (le_trans zero_isReal hb ha hb0 hba.1) hb0 hba.2.symm

/-- `SQUARE_1:38` — `0 ≤ a ∧ 0 ≤ b → 1 / (sqrt a - sqrt b) = (sqrt a + sqrt b) / (a - b)`. -/
theorem th38 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (FUNCT_3.one /ᶜ (sqrt a -ᶜ sqrt b)) = ((sqrt a +ᶜ sqrt b) /ᶜ (a -ᶜ b)) := by
  by_cases hab : a = b
  · rw [hab, XCMPLX_1.th14 (rC (sqrt_isReal b)), XCMPLX_1.th14 (rC hb),
        XCMPLX_1.th49 (rC one_isReal), XCMPLX_1.th49 (rC (XREAL_0.add_isReal (sqrt_isReal b) (sqrt_isReal b)))]
  · have h := th11 (rC (sqrt_isReal a)) (rC (sqrt_isReal b)) (lm5 ha hb ha0 hb0 hab)
    rw [(def2 ha ha0).2, (def2 hb hb0).2] at h
    exact h

/-- `SQUARE_1:39` — `0 ≤ b ∧ b < a → 1 / (sqrt a - sqrt b) = (sqrt a + sqrt b) / (a - b)`. -/
theorem th39 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (hba : b <ᵉ a) :
    (FUNCT_3.one /ᶜ (sqrt a -ᶜ sqrt b)) = ((sqrt a +ᶜ sqrt b) /ᶜ (a -ᶜ b)) :=
  th38 ha hb (le_trans zero_isReal hb ha hb0 hba.1) hb0

/-! ## Theorems `Th40`–`Th59` and Local Lemmas `Lm6`–`Lm9` -/

/-- `SQUARE_1:40` — for complex `x, y`, `x^2 = y^2 → x = y ∨ x = -y`. -/
theorem th40 {x y : TarskiSet.{u}}
    (hx : XCMPLX_0.isComplex x) (hy : XCMPLX_0.isComplex y)
    (h : sq x = sq y) : x = y ∨ x = -ᶜ y := by
  have h0 : (x -ᶜ y) *ᶜ (x +ᶜ y) = ∅ := by
    rw [th8 hx hy, h, XCMPLX_1.th14 (sq_isComplex hy)]
  rcases XCMPLX_1.th6 (XCMPLX_0.sub_isComplex hx hy) (XCMPLX_0.add_isComplex hx hy) h0 with h1 | h2
  · left
    have heq : (x -ᶜ y) +ᶜ y = (∅ : TarskiSet.{u}) +ᶜ y := congrArg (fun z => z +ᶜ y) h1
    rw [← XCMPLX_1.th27 hx hy, zero_add_c hy] at heq
    exact heq
  · right
    have heq : (x +ᶜ y) -ᶜ y = (∅ : TarskiSet.{u}) -ᶜ y := congrArg (fun z => z -ᶜ y) h2
    rw [← XCMPLX_1.th26 hx hy] at heq
    change x = (∅ : TarskiSet.{u}) +ᶜ (-ᶜ y) at heq
    rw [zero_add_c (XCMPLX_0.neg_isComplex hy)] at heq
    exact heq

/-- `SQUARE_1:41` — for complex `x`, `x^2 = 1 → x = 1 ∨ x = -1`. -/
theorem th41 {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x)
    (h : sq x = FUNCT_3.one) : x = FUNCT_3.one ∨ x = -ᶜ FUNCT_3.one :=
  th40 hx (rC one_isReal) (by unfold sq; rw [one_mul_c (rC one_isReal)]; exact h)

/-- `SQUARE_1:42` — `0 ≤ x ∧ x ≤ 1 → x^2 ≤ x`. -/
theorem th42 {x : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hx1 : x ≤ᵉ FUNCT_3.one) : sq x ≤ᵉ x :=
  XREAL_1.th153 hx hx hx0 hx1

/-- `SQUARE_1:43` — `x^2 - 1 ≤ 0 → -1 ≤ x ∧ x ≤ 1`. -/
theorem th43 {x : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (h : (sq x -ᶜ FUNCT_3.one) ≤ᵉ ∅) : (-ᶜ FUNCT_3.one) ≤ᵉ x ∧ x ≤ᵉ FUNCT_3.one := by
  have h1 : ((x -ᶜ FUNCT_3.one) *ᶜ (x +ᶜ FUNCT_3.one)) ≤ᵉ ∅ := by
    rw [th8 (rC hx) (rC one_isReal)]; unfold sq; rw [one_mul_c (rC one_isReal)]; exact h
  exact XREAL_1.th93 one_isReal hx XREAL_0.lm8 h1

/-- `SQUARE_1:44` — `a ≤ 0 ∧ x < a → a^2 < x^2`. -/
theorem th44 {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : XREAL_0.isReal x)
    (ha0 : a ≤ᵉ ∅) (hxa : x <ᵉ a) : sq a <ᵉ sq x := by
  rw [th3 (rC ha), th3 (rC hx)]
  have hneg0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
    have h := XCMPLX_0.def6 (rC zero_isReal)
    rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h; exact h
  have hna0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a) := by
    have := (XREAL_1.th24 ha zero_isReal).mp ha0; rw [hneg0] at this; exact this
  have hlt : (-ᶜ a) <ᵉ (-ᶜ x) := ⟨(XREAL_1.th24 hx ha).mp hxa.1, fun heq => hxa.2 (by
    have := congrArg XCMPLX_0.neg heq
    rw [XCMPLX_0.neg_involutive (rC ha), XCMPLX_0.neg_involutive (rC hx)] at this; exact this.symm)⟩
  exact th16 (XREAL_0.neg_isReal ha) (XREAL_0.neg_isReal hx) hna0 hlt

/-- `SQUARE_1:45` — `a ≤ -1 → -a ≤ a^2`. -/
theorem th45 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a ≤ᵉ (-ᶜ FUNCT_3.one)) : (-ᶜ a) ≤ᵉ sq a := by
  rw [th3 (rC ha)]
  have h1na : FUNCT_3.one ≤ᵉ (-ᶜ a) := XREAL_1.th25 ha one_isReal h
  exact XREAL_1.th151 (XREAL_0.neg_isReal ha) (XREAL_0.neg_isReal ha)
    (le_trans zero_isReal one_isReal (XREAL_0.neg_isReal ha) XREAL_0.lm8 h1na) h1na

/-- `SQUARE_1:46` — `a < -1 → -a < a^2`. -/
theorem th46 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a <ᵉ (-ᶜ FUNCT_3.one)) : (-ᶜ a) <ᵉ sq a := by
  rw [th3 (rC ha)]
  have h1na : FUNCT_3.one <ᵉ (-ᶜ a) := ⟨XREAL_1.th25 ha one_isReal h.1, fun heq => h.2 (by
    have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC ha)] at this; exact this.symm)⟩
  exact th14 (XREAL_0.neg_isReal ha) h1na

/-- `SQUARE_1:47` — `b^2 ≤ a^2 ∧ 0 ≤ a → -a ≤ b ∧ b ≤ a`. -/
theorem th47 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : sq b ≤ᵉ sq a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    (-ᶜ a) ≤ᵉ b ∧ b ≤ᵉ a :=
  XREAL_1.th93 ha hb ha0 (by rw [th8 (rC hb) (rC ha)]; exact XREAL_1.th47 (sq_isReal hb) (sq_isReal ha) hba)

/-- `SQUARE_1:48` — `b^2 < a^2 ∧ 0 ≤ a → -a < b ∧ b < a`. -/
theorem th48 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : sq b <ᵉ sq a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    (-ᶜ a) <ᵉ b ∧ b <ᵉ a :=
  XREAL_1.th94 ha hb ha0 (by rw [th8 (rC hb) (rC ha)]; exact XREAL_1.th49 (sq_isReal hb) (sq_isReal ha) hba)

/-- `SQUARE_1:49` — `-a ≤ b ∧ b ≤ a → b^2 ≤ a^2`. -/
theorem th49 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : (-ᶜ a) ≤ᵉ b) (h2 : b ≤ᵉ a) : sq b ≤ᵉ sq a := by
  rcases le_total zero_isReal hb with hb0 | hb0
  · exact th15 hb ha hb0 h2
  · rw [th3 (rC hb)]
    have hneg0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
      have h := XCMPLX_0.def6 (rC zero_isReal)
      rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h; exact h
    have hnb0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ b) := by
      have := (XREAL_1.th24 hb zero_isReal).mp hb0; rw [hneg0] at this; exact this
    exact th15 (XREAL_0.neg_isReal hb) ha hnb0 (XREAL_1.th26 hb ha h1)

/-- `SQUARE_1:50` — `-a < b ∧ b < a → b^2 < a^2`. -/
theorem th50 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : (-ᶜ a) <ᵉ b) (h2 : b <ᵉ a) : sq b <ᵉ sq a := by
  rcases le_total zero_isReal hb with hb0 | hb0
  · exact th16 hb ha hb0 h2
  · rw [th3 (rC hb)]
    have hneg0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
      have h := XCMPLX_0.def6 (rC zero_isReal)
      rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h; exact h
    have hnb0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ b) := by
      have := (XREAL_1.th24 hb zero_isReal).mp hb0; rw [hneg0] at this; exact this
    have hnba : (-ᶜ b) <ᵉ a := ⟨XREAL_1.th26 hb ha h1.1, fun heq => h1.2 (by
      have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC hb)] at this; exact this.symm)⟩
    exact th16 (XREAL_0.neg_isReal hb) ha hnb0 hnba

/-- `SQUARE_1:51` — `a^2 ≤ 1 → -1 ≤ a ∧ a ≤ 1`. -/
theorem th51 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : sq a ≤ᵉ FUNCT_3.one) : (-ᶜ FUNCT_3.one) ≤ᵉ a ∧ a ≤ᵉ FUNCT_3.one :=
  th47 one_isReal ha (by unfold sq; rw [one_mul_c (rC one_isReal)]; exact h) XREAL_0.lm8

/-- `SQUARE_1:52` — `a^2 < 1 → -1 < a ∧ a < 1`. -/
theorem th52 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : sq a <ᵉ FUNCT_3.one) : (-ᶜ FUNCT_3.one) <ᵉ a ∧ a <ᵉ FUNCT_3.one :=
  th48 one_isReal ha (by unfold sq; rw [one_mul_c (rC one_isReal)]; exact h) XREAL_0.lm8

/-- `SQUARE_1:53` — `-1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 → a^2 * b^2 ≤ 1`. -/
theorem th53 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : (-ᶜ FUNCT_3.one) ≤ᵉ a) (ha2 : a ≤ᵉ FUNCT_3.one)
    (hb1 : (-ᶜ FUNCT_3.one) ≤ᵉ b) (hb2 : b ≤ᵉ FUNCT_3.one) :
    (sq a *ᶜ sq b) ≤ᵉ FUNCT_3.one := by
  have hsa : sq a ≤ᵉ FUNCT_3.one := by
    have := th49 one_isReal ha ha1 ha2; unfold sq at this; rw [one_mul_c (rC one_isReal)] at this; exact this
  have hsb : sq b ≤ᵉ FUNCT_3.one := by
    have := th49 one_isReal hb hb1 hb2; unfold sq at this; rw [one_mul_c (rC one_isReal)] at this; exact this
  exact XREAL_1.th160 (sq_isReal ha) (sq_isReal hb) (XREAL_1.th63 ha) hsa hsb

/-- `SQUARE_1:54` — `0 ≤ a ∧ 0 ≤ b → a * sqrt b = sqrt (a^2 * b)`. -/
theorem th54 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (a *ᶜ sqrt b) = sqrt (sq a *ᶜ b) := by
  rw [th29 (sq_isReal ha) hb (XREAL_1.th63 ha) hb0, th22 ha ha0]

/-- `SQUARE_1:Lm6` — `-1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 → (1 + a^2) * b^2 ≤ 1 + b^2`. -/
theorem lm6 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : (-ᶜ FUNCT_3.one) ≤ᵉ a) (ha2 : a ≤ᵉ FUNCT_3.one)
    (hb1 : (-ᶜ FUNCT_3.one) ≤ᵉ b) (hb2 : b ≤ᵉ FUNCT_3.one) :
    ((FUNCT_3.one +ᶜ sq a) *ᶜ sq b) ≤ᵉ (FUNCT_3.one +ᶜ sq b) := by
  rw [right_distrib_c (rC one_isReal) (rC (sq_isReal ha)) (rC (sq_isReal hb)),
      one_mul_c (rC (sq_isReal hb)),
      XCMPLX_0.add_comm (rC (sq_isReal hb)) (rC (XREAL_0.mul_isReal (sq_isReal ha) (sq_isReal hb)))]
  exact (XREAL_1.th6 (XREAL_0.mul_isReal (sq_isReal ha) (sq_isReal hb)) one_isReal (sq_isReal hb)).mp
    (th53 ha hb ha1 ha2 hb1 hb2)

/-- `SQUARE_1:55` — `-1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 → (-b) * sqrt (1 + a^2) ≤ sqrt (1 + b^2) ∧ -sqrt (1 + b^2) ≤ b * sqrt (1 + a^2)`. -/
theorem th55 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : (-ᶜ FUNCT_3.one) ≤ᵉ a) (ha2 : a ≤ᵉ FUNCT_3.one)
    (hb1 : (-ᶜ FUNCT_3.one) ≤ᵉ b) (hb2 : b ≤ᵉ FUNCT_3.one) :
    ((-ᶜ b) *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ sqrt (FUNCT_3.one +ᶜ sq b) ∧
    (-ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) ≤ᵉ (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) := by
  have h1a : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq a) :=
    XREAL_1.th33 one_isReal (sq_isReal ha) XREAL_0.lm8 (XREAL_1.th63 ha)
  have h1b : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq b) :=
    XREAL_1.th33 one_isReal (sq_isReal hb) XREAL_0.lm8 (XREAL_1.th63 hb)
  have hsq : sq (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ sq (sqrt (FUNCT_3.one +ᶜ sq b)) := by
    rw [th9 (rC hb) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq a))),
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal ha)) h1a).2,
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).2,
        XCMPLX_0.mul_comm (rC (sq_isReal hb)) (rC (XREAL_0.add_isReal one_isReal (sq_isReal ha)))]
    exact lm6 ha hb ha1 ha2 hb1 hb2
  have ⟨hlow, _⟩ := th47 (sqrt_isReal (FUNCT_3.one +ᶜ sq b))
    (XREAL_0.mul_isReal hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a))) hsq
    (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).1
  refine ⟨?_, hlow⟩
  rw [XCMPLX_1.th174 (rC hb) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))]
  exact XREAL_1.th26 (XREAL_0.mul_isReal hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))
    (sqrt_isReal (FUNCT_3.one +ᶜ sq b)) hlow

/-- `SQUARE_1:56` — `-1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 → b * sqrt (1 + a^2) ≤ sqrt (1 + b^2)`. -/
theorem th56 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : (-ᶜ FUNCT_3.one) ≤ᵉ a) (ha2 : a ≤ᵉ FUNCT_3.one)
    (hb1 : (-ᶜ FUNCT_3.one) ≤ᵉ b) (hb2 : b ≤ᵉ FUNCT_3.one) :
    (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ sqrt (FUNCT_3.one +ᶜ sq b) := by
  have h1a : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq a) :=
    XREAL_1.th33 one_isReal (sq_isReal ha) XREAL_0.lm8 (XREAL_1.th63 ha)
  have h1b : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq b) :=
    XREAL_1.th33 one_isReal (sq_isReal hb) XREAL_0.lm8 (XREAL_1.th63 hb)
  have hsq : sq (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ sq (sqrt (FUNCT_3.one +ᶜ sq b)) := by
    rw [th9 (rC hb) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq a))),
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal ha)) h1a).2,
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).2,
        XCMPLX_0.mul_comm (rC (sq_isReal hb)) (rC (XREAL_0.add_isReal one_isReal (sq_isReal ha)))]
    exact lm6 ha hb ha1 ha2 hb1 hb2
  exact (th47 (sqrt_isReal (FUNCT_3.one +ᶜ sq b))
    (XREAL_0.mul_isReal hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a))) hsq
    (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).1).2

/-- `SQUARE_1:Lm7` — `b ≤ 0 ∧ a ≤ b → a * sqrt (1 + b^2) ≤ b * sqrt (1 + a^2)`. -/
theorem lm7 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b ≤ᵉ ∅) (hab : a ≤ᵉ b) :
    (a *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) ≤ᵉ (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) := by
  have ha0 : a ≤ᵉ ∅ := le_trans ha hb zero_isReal hab hb0
  have h1a : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq a) :=
    XREAL_1.th33 one_isReal (sq_isReal ha) XREAL_0.lm8 (XREAL_1.th63 ha)
  have h1b : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq b) :=
    XREAL_1.th33 one_isReal (sq_isReal hb) XREAL_0.lm8 (XREAL_1.th63 hb)
  have hneg0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
    have h := XCMPLX_0.def6 (rC zero_isReal)
    rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h; exact h
  have hnb0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ b) := by
    have := (XREAL_1.th24 hb zero_isReal).mp hb0; rw [hneg0] at this; exact this
  have hna0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a) := by
    have := (XREAL_1.th24 ha zero_isReal).mp ha0; rw [hneg0] at this; exact this
  have hsq_ba : sq b ≤ᵉ sq a := by
    rw [th3 (rC hb), th3 (rC ha)]
    exact th15 (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal ha) hnb0 ((XREAL_1.th24 ha hb).mp hab)
  have hsq_le : sq ((-ᶜ b) *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ sq ((-ᶜ a) *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) := by
    rw [th9 (rC (XREAL_0.neg_isReal hb)) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq a))),
        th9 (rC (XREAL_0.neg_isReal ha)) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq b))),
        ← th3 (rC hb), ← th3 (rC ha),
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal ha)) h1a).2,
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).2,
        XCMPLX_1.th8 (rC (sq_isReal hb)) (rC one_isReal) (rC (sq_isReal ha)),
        XCMPLX_1.th8 (rC (sq_isReal ha)) (rC one_isReal) (rC (sq_isReal hb)),
        mul_one_c (rC (sq_isReal hb)), mul_one_c (rC (sq_isReal ha)),
        XCMPLX_0.mul_comm (rC (sq_isReal hb)) (rC (sq_isReal ha))]
    exact (XREAL_1.th6 (sq_isReal hb) (sq_isReal ha) (XREAL_0.mul_isReal (sq_isReal ha) (sq_isReal hb))).mp hsq_ba
  have hle_neg : ((-ᶜ b) *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ ((-ᶜ a) *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) := by
    have h := th26 (sq_isReal (XREAL_0.mul_isReal (XREAL_0.neg_isReal hb) (sqrt_isReal (FUNCT_3.one +ᶜ sq a))))
      (sq_isReal (XREAL_0.mul_isReal (XREAL_0.neg_isReal ha) (sqrt_isReal (FUNCT_3.one +ᶜ sq b))))
      (XREAL_1.th63 (XREAL_0.mul_isReal (XREAL_0.neg_isReal hb) (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))) hsq_le
    rw [th22 (XREAL_0.mul_isReal (XREAL_0.neg_isReal hb) (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))
          (XREAL_1.th127 (XREAL_0.neg_isReal hb) (sqrt_isReal (FUNCT_3.one +ᶜ sq a)) hnb0 (def2 (XREAL_0.add_isReal one_isReal (sq_isReal ha)) h1a).1),
        th22 (XREAL_0.mul_isReal (XREAL_0.neg_isReal ha) (sqrt_isReal (FUNCT_3.one +ᶜ sq b)))
          (XREAL_1.th127 (XREAL_0.neg_isReal ha) (sqrt_isReal (FUNCT_3.one +ᶜ sq b)) hna0 (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).1)] at h
    exact h
  rw [XCMPLX_1.th174 (rC hb) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq a))),
      XCMPLX_1.th174 (rC ha) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq b)))] at hle_neg
  exact (XREAL_1.th24 (XREAL_0.mul_isReal ha (sqrt_isReal (FUNCT_3.one +ᶜ sq b)))
    (XREAL_0.mul_isReal hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))).mpr hle_neg

/-- `SQUARE_1:Lm8` — `a ≤ 0 ∧ a ≤ b → a * sqrt (1 + b^2) ≤ b * sqrt (1 + a^2)`. -/
theorem lm8 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hab : a ≤ᵉ b) :
    (a *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) ≤ᵉ (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) := by
  rcases le_total hb zero_isReal with hb0 | hb0
  · exact lm7 ha hb hb0 hab
  · have h1a : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq a) :=
      XREAL_1.th33 one_isReal (sq_isReal ha) XREAL_0.lm8 (XREAL_1.th63 ha)
    have h1b : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ sq b) :=
      XREAL_1.th33 one_isReal (sq_isReal hb) XREAL_0.lm8 (XREAL_1.th63 hb)
    have hL : (a *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) ≤ᵉ ∅ := by
      have := XREAL_1.th131 (sqrt_isReal (FUNCT_3.one +ᶜ sq b)) ha
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal hb)) h1b).1 ha0
      rw [XCMPLX_0.mul_comm (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq b))) (rC ha)] at this; exact this
    have hR : (∅ : TarskiSet.{u}) ≤ᵉ (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) :=
      XREAL_1.th127 hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a)) hb0
        (def2 (XREAL_0.add_isReal one_isReal (sq_isReal ha)) h1a).1
    exact le_trans (XREAL_0.mul_isReal ha (sqrt_isReal (FUNCT_3.one +ᶜ sq b))) zero_isReal
      (XREAL_0.mul_isReal hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a))) hL hR

/-- `SQUARE_1:Lm9` — `0 ≤ a ∧ b ≤ a → b * sqrt (1 + a^2) ≤ a * sqrt (1 + b^2)`. -/
theorem lm9 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hba : b ≤ᵉ a) :
    (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ (a *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) := by
  have hneg0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
    have h := XCMPLX_0.def6 (rC zero_isReal)
    rw [zero_add_c (XCMPLX_0.neg_isComplex (rC zero_isReal))] at h; exact h
  have hna0 : (-ᶜ a) ≤ᵉ ∅ := by
    have := (XREAL_1.th24 zero_isReal ha).mp ha0; rw [hneg0] at this; exact this
  have h := lm8 (XREAL_0.neg_isReal ha) (XREAL_0.neg_isReal hb) hna0 ((XREAL_1.th24 hb ha).mp hba)
  rw [← th3 (rC hb), ← th3 (rC ha),
      XCMPLX_1.th174 (rC ha) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq b))),
      XCMPLX_1.th174 (rC hb) (rC (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))] at h
  exact (XREAL_1.th24 (XREAL_0.mul_isReal hb (sqrt_isReal (FUNCT_3.one +ᶜ sq a)))
    (XREAL_0.mul_isReal ha (sqrt_isReal (FUNCT_3.one +ᶜ sq b)))).mpr h

/-- `SQUARE_1:57` — `b ≤ a → b * sqrt (1 + a^2) ≤ a * sqrt (1 + b^2)`. -/
theorem th57 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : b ≤ᵉ a) :
    (b *ᶜ sqrt (FUNCT_3.one +ᶜ sq a)) ≤ᵉ (a *ᶜ sqrt (FUNCT_3.one +ᶜ sq b)) := by
  rcases le_total zero_isReal ha with ha0 | ha0
  · exact lm9 ha hb ha0 hba
  · exact lm8 hb ha (le_trans hb ha zero_isReal hba ha0) hba

/-- `SQUARE_1:58` — `0 ≤ a → b ≤ sqrt (a + b^2)`. -/
theorem th58 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : b ≤ᵉ sqrt (a +ᶜ sq b) := by
  have hab : (∅ : TarskiSet.{u}) ≤ᵉ (a +ᶜ sq b) :=
    XREAL_1.th33 ha (sq_isReal hb) ha0 (XREAL_1.th63 hb)
  rcases le_total zero_isReal hb with hb0 | hb0
  · have h := th26 (sq_isReal hb) (XREAL_0.add_isReal ha (sq_isReal hb)) (XREAL_1.th63 hb)
      (XREAL_1.th31 ha (sq_isReal hb) ha0)
    rw [th22 hb hb0] at h; exact h
  · exact le_trans hb zero_isReal (sqrt_isReal (a +ᶜ sq b)) hb0
      (def2 (XREAL_0.add_isReal ha (sq_isReal hb)) hab).1

/-- `SQUARE_1:59` — `0 ≤ a ∧ 0 ≤ b → sqrt (a + b) ≤ sqrt a + sqrt b`. -/
theorem th59 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    sqrt (a +ᶜ b) ≤ᵉ (sqrt a +ᶜ sqrt b) := by
  have hab : (∅ : TarskiSet.{u}) ≤ᵉ (a +ᶜ b) := XREAL_1.th33 ha hb ha0 hb0
  have hsum0 : (∅ : TarskiSet.{u}) ≤ᵉ (sqrt a +ᶜ sqrt b) :=
    XREAL_1.th33 (sqrt_isReal a) (sqrt_isReal b) (def2 ha ha0).1 (def2 hb hb0).1
  have hsq : (a +ᶜ b) ≤ᵉ sq (sqrt a +ᶜ sqrt b) := by
    rw [th4 (rC (sqrt_isReal a)) (rC (sqrt_isReal b)), (def2 ha ha0).2, (def2 hb hb0).2]
    have h2ab : (∅ : TarskiSet.{u}) ≤ᵉ ((XCMPLX_1.two *ᶜ sqrt a) *ᶜ sqrt b) :=
      XREAL_1.th127 (XREAL_0.mul_isReal two_isReal (sqrt_isReal a)) (sqrt_isReal b)
        (XREAL_1.th127 two_isReal (sqrt_isReal a) zero_lt_two.1 (def2 ha ha0).1) (def2 hb hb0).1
    have h1 := XREAL_1.th31 (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal (sqrt_isReal a)) (sqrt_isReal b))
      (XREAL_0.add_isReal ha hb) h2ab
    rw [XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal (sqrt_isReal a)) (sqrt_isReal b)))
          (rC (XREAL_0.add_isReal ha hb)),
        ← XCMPLX_1.th1 (rC ha) (rC hb) (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal (sqrt_isReal a)) (sqrt_isReal b))),
        XCMPLX_0.add_comm (rC hb) (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal (sqrt_isReal a)) (sqrt_isReal b))),
        XCMPLX_1.th1 (rC ha) (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal (sqrt_isReal a)) (sqrt_isReal b))) (rC hb)] at h1
    exact h1
  have h := th26 (XREAL_0.add_isReal ha hb) (sq_isReal (XREAL_0.add_isReal (sqrt_isReal a) (sqrt_isReal b))) hab hsq
  rw [th22 (XREAL_0.add_isReal (sqrt_isReal a) (sqrt_isReal b)) hsum0] at h
  exact h

end SQUARE_1
