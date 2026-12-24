/-
Copyright (c) 1991-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/quin_1.miz`.
Authors: Jan Popiołek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FUNCT_3
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_0
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.SQUARE_1

/-!
# Quadratic Inequalities

1–1 Lean rendering of Mizar article `QUIN_1`
(`vendor/mml/quin_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 72 in `mizarccl_translation_order.yaml`).

Covers:
- Definition `delta(a, b, c) = b^2 - 4 * a * c` (`def1`) and its cluster
  registrations (`delta_isComplex`, `delta_isReal`, `delta_REAL`);
- All 27 theorems (`th1`–`th27`, zero canceled slots) on quadratic
  completing the square, discriminants, roots, factorization, and quadratic
  inequalities over `XREAL_0.isReal` (and `XCMPLX_0.isComplex` for `th1`,
  `th14`, `th20`).
-/

@[expose] public section

universe u

namespace QUIN_1

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local arithmetic helpers -/

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XREAL_0.real_isExtReal ha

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

private theorem two_isComplex : XCMPLX_0.isComplex (XCMPLX_1.two : TarskiSet.{u}) :=
  rC two_isReal

private theorem four_isComplex : XCMPLX_0.isComplex (XCMPLX_1.four : TarskiSet.{u}) :=
  rC four_isReal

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

private theorem zero_lt_four : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.four := by
  have h03 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.three := by
    rw [three_eq]; exact XREAL_0.lm14 two_isReal one_isReal zero_lt_two.1 zero_lt_one
  rw [four_eq]; exact XREAL_0.lm14 three_isReal one_isReal h03.1 zero_lt_one

private theorem two_ne_zero : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ :=
  fun h => zero_lt_two.2 h.symm

private theorem four_ne_zero : (XCMPLX_1.four : TarskiSet.{u}) ≠ ∅ :=
  fun h => zero_lt_four.2 h.symm

private theorem four_eq_two_mul_two :
    (XCMPLX_1.four : TarskiSet.{u}) = XCMPLX_1.two *ᶜ XCMPLX_1.two := by
  have h := SQUARE_1.th20.{u}
  have hd := SQUARE_1.def2 four_isReal zero_lt_four.1
  rw [h] at hd
  exact hd.2.symm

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

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) ha, add_zero_c ha]

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  calc a *ᶜ ∅
      = ARYTM_0.mkComplex (XCMPLX_0.re a) (XCMPLX_0.im a) *ᶜ ARYTM_0.mkComplex ∅ ∅ := by
          rw [XCMPLX_0.mkComplex_re_im ha, ← XCMPLX_0.lm1]
    _ = ARYTM_0.mkComplex
          (ARYTM_0.add (ARYTM_0.mul (XCMPLX_0.re a) ∅) (ARYTM_0.opp (ARYTM_0.mul (XCMPLX_0.im a) ∅)))
          (ARYTM_0.add (ARYTM_0.mul (XCMPLX_0.re a) ∅) (ARYTM_0.mul (XCMPLX_0.im a) ∅)) :=
          XCMPLX_0.mul_mkComplex (XCMPLX_0.re_mem_REAL ha) (XCMPLX_0.im_mem_REAL ha) zero_isReal zero_isReal
    _ = ARYTM_0.mkComplex ∅ ∅ := by
          rw [ARYTM_0.th12 (XCMPLX_0.re_mem_REAL ha) zero_isReal rfl,
              ARYTM_0.th12 (XCMPLX_0.im_mem_REAL ha) zero_isReal rfl,
              ARYTM_0.opp_zero, ARYTM_0.th11 zero_isReal zero_isReal rfl]
    _ = ∅ := XCMPLX_0.lm1.symm

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rC zero_isReal) ha, mul_zero_c ha]

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = ∅ :=
  (XCMPLX_0.neg_uniq (rC zero_isReal) (rC zero_isReal) (add_zero_c (rC zero_isReal))).symm

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.def8, neg_zero_c, add_zero_c ha]

private theorem zero_sub_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) -ᶜ a = -ᶜ a := by
  rw [XCMPLX_0.def8, zero_add_c (XCMPLX_0.neg_isComplex ha)]

private theorem zero_div_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) /ᶜ a = ∅ := by
  rw [XCMPLX_0.def9, zero_mul_c (XCMPLX_0.inv_isComplex ha)]

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (rE ha) (rE hb) (rE hc) h1 h2

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2.1, fun heq => by
    rw [heq] at h1
    exact h2.2 (XXREAL_0.th1 (rE hc) (rE hb) h1.1 h2.1).symm⟩

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun heq => by
    rw [heq] at h1
    exact h2.2 (XXREAL_0.th1 (rE hc) (rE hb) h1 h2.1).symm⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun heq => by
    rw [← heq] at h2
    exact h1.2 (XXREAL_0.th1 (rE ha) (rE hb) h1.1 h2)⟩

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (rE ha)

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (rE ha) (rE hb) h1 h2

private theorem lt_irrefl_r {a : TarskiSet.{u}} (h : a <ᵉ a) : False :=
  h.2 rfl

private theorem neg_ge_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a ≤ᵉ ∅) : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a) := by
  have h1 := XREAL_1.th25 ha zero_isReal (by rw [neg_zero_c]; exact h)
  exact h1

private theorem neg_gt_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a <ᵉ ∅) : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ a) :=
  ⟨neg_ge_zero ha h.1, fun h0 => h.2 (by
    have h2 : a = -ᶜ (-ᶜ a) := (XCMPLX_0.neg_involutive (rC ha)).symm
    rw [h2, ← h0, neg_zero_c])⟩

private theorem le_zero_of_neg_ge_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a)) : a ≤ᵉ ∅ := by
  have h1 := XREAL_1.th25 zero_isReal ha h
  rw [neg_zero_c] at h1; exact h1

private theorem lt_zero_of_neg_gt_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ a)) : a <ᵉ ∅ :=
  ⟨le_zero_of_neg_ge_zero ha h.1, fun h0 => h.2 (by rw [h0, neg_zero_c])⟩

/-! ## `def1` — Discriminant `delta(a, b, c)` and registrations -/

/-- `QUIN_1:def 1` — Discriminant `delta(a, b, c) = b^2 - 4 * a * c`. -/
noncomputable def delta (a b c : TarskiSet.{u}) : TarskiSet.{u} :=
  SQUARE_1.sq b -ᶜ ((XCMPLX_1.four *ᶜ a) *ᶜ c)

/-- `QUIN_1:def 1` unfolding equation. -/
theorem def1 (a b c : TarskiSet.{u}) :
    delta a b c = SQUARE_1.sq b -ᶜ ((XCMPLX_1.four *ᶜ a) *ᶜ c) :=
  rfl

/-- Cluster registration: `delta(a, b, c)` is complex for complex `a, b, c`. -/
theorem delta_isComplex {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    XCMPLX_0.isComplex (delta a b c) :=
  XCMPLX_0.sub_isComplex (SQUARE_1.sq_isComplex hb)
    (XCMPLX_0.mul_isComplex (XCMPLX_0.mul_isComplex four_isComplex ha) hc)

/-- Cluster registration: `delta(a, b, c)` is real for real `a, b, c`. -/
theorem delta_isReal {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    XREAL_0.isReal (delta a b c) :=
  XREAL_0.sub_isReal (SQUARE_1.sq_isReal hb)
    (XREAL_0.mul_isReal (XREAL_0.mul_isReal four_isReal ha) hc)

/-- Redefinition: `delta(a, b, c) ∈ REAL` for `a, b, c ∈ REAL`. -/
theorem delta_REAL {a b c : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.REAL) (hb : b ∈ NUMBERS.REAL) (hc : c ∈ NUMBERS.REAL) :
    delta a b c ∈ NUMBERS.REAL :=
  delta_isReal ha hb hc

/-! ## Core algebraic identity: `4 * a * (a * x^2 + b * x + c) = (2 * a * x + b)^2 - delta(a, b, c)` -/

private theorem four_a_mul_quad {a b c x : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hx : XCMPLX_0.isComplex x) :
    ((XCMPLX_1.four *ᶜ a) *ᶜ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) =
      SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c := by
  have h2a := XCMPLX_0.mul_isComplex two_isComplex ha
  have h4a := XCMPLX_0.mul_isComplex four_isComplex ha
  have h2ax := XCMPLX_0.mul_isComplex h2a hx
  have hax2 := XCMPLX_0.mul_isComplex ha (SQUARE_1.sq_isComplex hx)
  have hbx := XCMPLX_0.mul_isComplex hb hx
  have hb2 := SQUARE_1.sq_isComplex hb
  have h4ac := XCMPLX_0.mul_isComplex h4a hc
  -- Expand RHS: (2ax + b)^2 - (b^2 - 4ac)
  have hrhs1 : SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) =
      (SQUARE_1.sq ((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ ((XCMPLX_1.two *ᶜ ((XCMPLX_1.two *ᶜ a) *ᶜ x)) *ᶜ b)) +ᶜ
      SQUARE_1.sq b := SQUARE_1.th4 h2ax hb
  -- First term: (2ax)^2 = (4a) * (a * x^2)
  have ht1 : SQUARE_1.sq ((XCMPLX_1.two *ᶜ a) *ᶜ x) = (XCMPLX_1.four *ᶜ a) *ᶜ (a *ᶜ SQUARE_1.sq x) := by
    rw [SQUARE_1.th9 h2a hx, SQUARE_1.th9 two_isComplex ha,
        show SQUARE_1.sq (XCMPLX_1.two : TarskiSet.{u}) = XCMPLX_1.four from four_eq_two_mul_two.symm,
        SQUARE_1.def1 a,
        XCMPLX_1.th4 four_isComplex ha ha,
        ← XCMPLX_1.th4 h4a ha (SQUARE_1.sq_isComplex hx)]
  -- Second term: 2 * (2ax) * b = (4a) * (b * x)
  have ht2 : ((XCMPLX_1.two *ᶜ ((XCMPLX_1.two *ᶜ a) *ᶜ x)) *ᶜ b) = (XCMPLX_1.four *ᶜ a) *ᶜ (b *ᶜ x) := by
    rw [XCMPLX_1.th4 two_isComplex h2a hx,
        XCMPLX_1.th4 two_isComplex two_isComplex ha,
        ← four_eq_two_mul_two,
        ← XCMPLX_1.th4 h4a hx hb,
        XCMPLX_0.mul_comm hx hb]
  -- Now simplify (A + b^2) - (b^2 - 4ac) = A + 4ac
  have hA := XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex h4a hax2) (XCMPLX_0.mul_isComplex h4a hbx)
  rw [hrhs1, ht1, ht2, def1]
  -- ((T1 + T2) + b^2) - (b^2 - 4ac) = (T1 + T2) + 4ac
  have hsub : (((XCMPLX_1.four *ᶜ a) *ᶜ (a *ᶜ SQUARE_1.sq x) +ᶜ (XCMPLX_1.four *ᶜ a) *ᶜ (b *ᶜ x)) +ᶜ
      SQUARE_1.sq b) -ᶜ (SQUARE_1.sq b -ᶜ ((XCMPLX_1.four *ᶜ a) *ᶜ c)) =
      (((XCMPLX_1.four *ᶜ a) *ᶜ (a *ᶜ SQUARE_1.sq x) +ᶜ (XCMPLX_1.four *ᶜ a) *ᶜ (b *ᶜ x)) +ᶜ
      ((XCMPLX_1.four *ᶜ a) *ᶜ c)) := by
    rw [XCMPLX_0.def8, XCMPLX_1.th142 hb2 h4ac, XCMPLX_0.def8,
        XCMPLX_1.th1 (XCMPLX_0.add_isComplex hA hb2) h4ac (XCMPLX_0.neg_isComplex hb2),
        XCMPLX_0.add_comm hA hb2,
        ← XCMPLX_1.th1 hb2 hA h4ac,
        ← XCMPLX_1.th1 hb2 (XCMPLX_0.add_isComplex hA h4ac) (XCMPLX_0.neg_isComplex hb2),
        XCMPLX_0.add_comm (XCMPLX_0.add_isComplex hA h4ac) (XCMPLX_0.neg_isComplex hb2),
        XCMPLX_1.th1 hb2 (XCMPLX_0.neg_isComplex hb2) (XCMPLX_0.add_isComplex hA h4ac),
        XCMPLX_0.def6 hb2, zero_add_c (XCMPLX_0.add_isComplex hA h4ac)]
  rw [hsub,
      XCMPLX_1.th8 h4a (XCMPLX_0.add_isComplex hax2 hbx) hc,
      XCMPLX_1.th8 h4a hax2 hbx]

private theorem two_a_mul_shift {a b x : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hx : XCMPLX_0.isComplex x)
    (ha0 : a ≠ ∅) :
    (XCMPLX_1.two *ᶜ a) *ᶜ (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) = ((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b := by
  have h2a := XCMPLX_0.mul_isComplex two_isComplex ha
  have h2a0 : (XCMPLX_1.two *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero two_isComplex ha two_ne_zero ha0
  rw [XCMPLX_1.th8 h2a hx (XCMPLX_0.div_isComplex hb h2a),
      XCMPLX_0.mul_comm h2a (XCMPLX_0.div_isComplex hb h2a),
      XCMPLX_1.th87 hb h2a h2a0]

/-! ## `Th1`–`Th5` — Completing the square and definite quadratics -/

/-- `QUIN_1:1` — Completing the square for complex `a, b, c, x` with `a ≠ 0`. -/
theorem th1 {a b c x : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hx : XCMPLX_0.isComplex x)
    (ha0 : a ≠ ∅) :
    (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) =
      (a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)))) -ᶜ
        (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a)) := by
  have h2a := XCMPLX_0.mul_isComplex two_isComplex ha
  have h4a := XCMPLX_0.mul_isComplex four_isComplex ha
  have h4a0 : (XCMPLX_1.four *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero four_isComplex ha four_ne_zero ha0
  have hq := XCMPLX_0.add_isComplex
    (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex ha (SQUARE_1.sq_isComplex hx)) (XCMPLX_0.mul_isComplex hb hx)) hc
  have hs := XCMPLX_0.add_isComplex hx (XCMPLX_0.div_isComplex hb h2a)
  have hsq_s := SQUARE_1.sq_isComplex hs
  have hdel := delta_isComplex ha hb hc
  -- Multiply both sides by 4a and divide back by 4a
  have hident := four_a_mul_quad ha hb hc hx
  rw [← two_a_mul_shift ha hb hx ha0, SQUARE_1.th9 h2a hs,
      SQUARE_1.th9 two_isComplex ha,
      show SQUARE_1.sq (XCMPLX_1.two : TarskiSet.{u}) = XCMPLX_1.four from four_eq_two_mul_two.symm,
      SQUARE_1.def1 a, XCMPLX_1.th4 four_isComplex ha ha,
      ← XCMPLX_1.th4 h4a ha hsq_s] at hident
  have hdiv : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) =
      (((XCMPLX_1.four *ᶜ a) *ᶜ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) /ᶜ (XCMPLX_1.four *ᶜ a)) := by
    rw [XCMPLX_0.mul_comm h4a hq]
    exact XCMPLX_1.th89 hq h4a h4a0
  rw [hdiv, hident,
      ← XCMPLX_1.th120 (XCMPLX_0.mul_isComplex h4a (XCMPLX_0.mul_isComplex ha hsq_s)) hdel h4a,
      XCMPLX_0.mul_comm h4a (XCMPLX_0.mul_isComplex ha hsq_s),
      ← XCMPLX_1.th89 (XCMPLX_0.mul_isComplex ha hsq_s) h4a h4a0]

/-- `QUIN_1:2` — `a > 0 ∧ delta(a, b, c) ≤ 0 → a * x^2 + b * x + c ≥ 0`. -/
theorem th2 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hd : delta a b c ≤ᵉ ∅) :
    (∅ : TarskiSet.{u}) ≤ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) := by
  have ha_ne : a ≠ ∅ := fun h => ha0.2 h.symm
  have hdel := delta_isReal ha hb hc
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.four *ᶜ a) :=
    XREAL_1.th129 four_isReal ha zero_lt_four ha0
  have hnd : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ delta a b c) := neg_ge_zero hdel hd
  have hnd_div : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a))) := by
    rw [XCMPLX_1.th187 (rC hdel) (rC h4a)]
    exact XREAL_1.th136 (XREAL_0.neg_isReal hdel) h4a hnd h4a_pos.1
  have hs := XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)
  have hsq : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) :=
    XREAL_1.th63 hs
  have hterm1 : (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)))) :=
    XREAL_1.th127 ha (SQUARE_1.sq_isReal hs) ha0.1 hsq
  rw [th1 (rC ha) (rC hb) (rC hc) (rC hx) ha_ne, XCMPLX_0.def8]
  have hsum := XREAL_1.th7 zero_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs))
    zero_isReal (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a)) hterm1 hnd_div
  rw [add_zero_c (rC zero_isReal)] at hsum
  exact hsum

/-- `QUIN_1:3` — `a > 0 ∧ delta(a, b, c) < 0 → a * x^2 + b * x + c > 0`. -/
theorem th3 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hd : delta a b c <ᵉ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) := by
  have ha_ne : a ≠ ∅ := fun h => ha0.2 h.symm
  have hdel := delta_isReal ha hb hc
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.four *ᶜ a) :=
    XREAL_1.th129 four_isReal ha zero_lt_four ha0
  have hnd : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ delta a b c) := neg_gt_zero hdel hd
  have hnd_div : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a))) := by
    rw [XCMPLX_1.th187 (rC hdel) (rC h4a)]
    exact XREAL_1.th139 (XREAL_0.neg_isReal hdel) h4a hnd h4a_pos
  have hs := XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)
  have hsq : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) :=
    XREAL_1.th63 hs
  have hterm1 : (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)))) :=
    XREAL_1.th127 ha (SQUARE_1.sq_isReal hs) ha0.1 hsq
  rw [th1 (rC ha) (rC hb) (rC hc) (rC hx) ha_ne, XCMPLX_0.def8]
  have h1 := XREAL_1.th29 (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a))
    (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs)) hnd_div
  exact lt_of_le_of_lt_r zero_isReal
    (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs))
    (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs))
      (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a)))
    hterm1 h1

/-- `QUIN_1:4` — `a < 0 ∧ delta(a, b, c) ≤ 0 → a * x^2 + b * x + c ≤ 0`. -/
theorem th4 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅) (hd : delta a b c ≤ᵉ ∅) :
    (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) ≤ᵉ ∅ := by
  have ha_ne : a ≠ ∅ := ha0.2
  have hdel := delta_isReal ha hb hc
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_neg : (XCMPLX_1.four *ᶜ a) <ᵉ ∅ :=
    XREAL_1.th132 four_isReal ha zero_lt_four ha0
  have hnd : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ delta a b c) := neg_ge_zero hdel hd
  have hdiv_ge : (∅ : TarskiSet.{u}) ≤ᵉ (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a)) := by
    have h1 := XREAL_1.th136 (XREAL_0.neg_isReal hdel) (XREAL_0.neg_isReal h4a)
      hnd (neg_ge_zero h4a h4a_neg.1)
    rw [← XCMPLX_1.th187 (rC hdel) (rC (XREAL_0.neg_isReal h4a)),
        XCMPLX_1.th188 (rC hdel) (rC h4a),
        XCMPLX_0.neg_involutive (rC (XREAL_0.div_isReal hdel h4a))] at h1
    exact h1
  have hnd_div : (-ᶜ (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a))) ≤ᵉ ∅ :=
    le_zero_of_neg_ge_zero (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a))
      (by rw [XCMPLX_0.neg_involutive (rC (XREAL_0.div_isReal hdel h4a))]; exact hdiv_ge)
  have hs := XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)
  have hsq : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) :=
    XREAL_1.th63 hs
  have hterm1 : (a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)))) ≤ᵉ ∅ := by
    rw [XCMPLX_0.mul_comm (rC ha) (rC (SQUARE_1.sq_isReal hs))]
    exact XREAL_1.th131 (SQUARE_1.sq_isReal hs) ha hsq ha0.1
  rw [th1 (rC ha) (rC hb) (rC hc) (rC hx) ha_ne, XCMPLX_0.def8]
  have hsum := XREAL_1.th7 (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs)) zero_isReal
    (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a)) zero_isReal hterm1 hnd_div
  rw [add_zero_c (rC zero_isReal)] at hsum
  exact hsum

/-- `QUIN_1:5` — `a < 0 ∧ delta(a, b, c) < 0 → a * x^2 + b * x + c < 0`. -/
theorem th5 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅) (hd : delta a b c <ᵉ ∅) :
    (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅ := by
  have ha_ne : a ≠ ∅ := ha0.2
  have hdel := delta_isReal ha hb hc
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_neg : (XCMPLX_1.four *ᶜ a) <ᵉ ∅ :=
    XREAL_1.th132 four_isReal ha zero_lt_four ha0
  have hdiv_pos : (∅ : TarskiSet.{u}) <ᵉ (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a)) :=
    XREAL_1.th140 hdel h4a hd h4a_neg
  have hnd_div : (-ᶜ (delta a b c /ᶜ (XCMPLX_1.four *ᶜ a))) <ᵉ ∅ :=
    lt_zero_of_neg_gt_zero (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a))
      (by rw [XCMPLX_0.neg_involutive (rC (XREAL_0.div_isReal hdel h4a))]; exact hdiv_pos)
  have hs := XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)
  have hsq : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) :=
    XREAL_1.th63 hs
  have hterm1 : (a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)))) ≤ᵉ ∅ := by
    rw [XCMPLX_0.mul_comm (rC ha) (rC (SQUARE_1.sq_isReal hs))]
    exact XREAL_1.th131 (SQUARE_1.sq_isReal hs) ha hsq ha0.1
  rw [th1 (rC ha) (rC hb) (rC hc) (rC hx) ha_ne, XCMPLX_0.def8]
  have hsum := XREAL_1.th8 (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a)) zero_isReal
    (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs)) zero_isReal hnd_div hterm1
  rw [add_zero_c (rC zero_isReal),
      XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal (XREAL_0.div_isReal hdel h4a)))
        (rC (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hs)))] at hsum
  exact hsum

/-! ## `Th6`–`Th13` — Discriminant bounds from quadratic inequalities -/

/-- `QUIN_1:6` — `a > 0 ∧ a * x^2 + b * x + c ≥ 0 → (2 * a * x + b)^2 - delta(a, b, c) ≥ 0`. -/
theorem th6 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (hq : (∅ : TarskiSet.{u}) ≤ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) :
    (∅ : TarskiSet.{u}) ≤ᵉ (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c) := by
  rw [← four_a_mul_quad (rC ha) (rC hb) (rC hc) (rC hx)]
  have h4a_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.four *ᶜ a) :=
    XREAL_1.th129 four_isReal ha zero_lt_four ha0
  exact XREAL_1.th127 (XREAL_0.mul_isReal four_isReal ha)
    (XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hx))
      (XREAL_0.mul_isReal hb hx)) hc) h4a_pos.1 hq

/-- `QUIN_1:7` — `a > 0 ∧ a * x^2 + b * x + c > 0 → (2 * a * x + b)^2 - delta(a, b, c) > 0`. -/
theorem th7 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (hq : (∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) :
    (∅ : TarskiSet.{u}) <ᵉ (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c) := by
  rw [← four_a_mul_quad (rC ha) (rC hb) (rC hc) (rC hx)]
  have h4a_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.four *ᶜ a) :=
    XREAL_1.th129 four_isReal ha zero_lt_four ha0
  exact XREAL_1.th129 (XREAL_0.mul_isReal four_isReal ha)
    (XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hx))
      (XREAL_0.mul_isReal hb hx)) hc) h4a_pos hq

/-- `QUIN_1:8` — `a < 0 ∧ a * x^2 + b * x + c ≤ 0 → (2 * a * x + b)^2 - delta(a, b, c) ≥ 0`. -/
theorem th8 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅)
    (hq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) ≤ᵉ ∅) :
    (∅ : TarskiSet.{u}) ≤ᵉ (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c) := by
  rw [← four_a_mul_quad (rC ha) (rC hb) (rC hc) (rC hx)]
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_neg : (XCMPLX_1.four *ᶜ a) <ᵉ ∅ := XREAL_1.th132 four_isReal ha zero_lt_four ha0
  have hqr := XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hx))
    (XREAL_0.mul_isReal hb hx)) hc
  have hprod := XREAL_1.th127 (XREAL_0.neg_isReal h4a) (XREAL_0.neg_isReal hqr)
    (neg_ge_zero h4a h4a_neg.1) (neg_ge_zero hqr hq)
  rw [XCMPLX_1.th176 (rC h4a) (rC hqr)] at hprod
  exact hprod

/-- `QUIN_1:9` — `a < 0 ∧ a * x^2 + b * x + c < 0 → (2 * a * x + b)^2 - delta(a, b, c) > 0`. -/
theorem th9 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅)
    (hq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c) := by
  rw [← four_a_mul_quad (rC ha) (rC hb) (rC hc) (rC hx)]
  have h4a_neg : (XCMPLX_1.four *ᶜ a) <ᵉ ∅ := XREAL_1.th132 four_isReal ha zero_lt_four ha0
  have hqr := XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hx))
    (XREAL_0.mul_isReal hb hx)) hc
  exact XREAL_1.th130 (XREAL_0.mul_isReal four_isReal ha) hqr h4a_neg hq

private theorem eval_vertex {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (ha0 : a ≠ ∅) :
    ((XCMPLX_1.two *ᶜ a) *ᶜ (-ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)))) +ᶜ b = ∅ := by
  have h2a := XCMPLX_0.mul_isComplex two_isComplex ha
  have h2a0 : (XCMPLX_1.two *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero two_isComplex ha two_ne_zero ha0
  rw [← XCMPLX_1.th175 h2a (XCMPLX_0.div_isComplex hb h2a),
      XCMPLX_1.th174 h2a (XCMPLX_0.div_isComplex hb h2a),
      XCMPLX_0.mul_comm h2a (XCMPLX_0.div_isComplex hb h2a),
      XCMPLX_1.th87 hb h2a h2a0,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hb) hb,
      XCMPLX_0.def6 hb]

/-- `QUIN_1:10` — `(∀ x, a * x^2 + b * x + c ≥ 0) ∧ a > 0 → delta(a, b, c) ≤ 0`. -/
theorem th10 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hall : ∀ x, XREAL_0.isReal x →
      (∅ : TarskiSet.{u}) ≤ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c))
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    delta a b c ≤ᵉ ∅ := by
  let x0 := -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))
  have hx0 : XREAL_0.isReal x0 :=
    XREAL_0.neg_isReal (XREAL_0.div_isReal hb (XREAL_0.mul_isReal two_isReal ha))
  have h := th6 ha hb hc hx0 ha0 (hall x0 hx0)
  rw [eval_vertex (rC ha) (rC hb) (fun h0 => ha0.2 h0.symm),
      SQUARE_1.def1, zero_mul_c (rC zero_isReal),
      zero_sub_c (rC (delta_isReal ha hb hc))] at h
  exact le_zero_of_neg_ge_zero (delta_isReal ha hb hc) h

/-- `QUIN_1:11` — `(∀ x, a * x^2 + b * x + c ≤ 0) ∧ a < 0 → delta(a, b, c) ≤ 0`. -/
theorem th11 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hall : ∀ x, XREAL_0.isReal x →
      (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) ≤ᵉ ∅)
    (ha0 : a <ᵉ ∅) :
    delta a b c ≤ᵉ ∅ := by
  let x0 := -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))
  have hx0 : XREAL_0.isReal x0 :=
    XREAL_0.neg_isReal (XREAL_0.div_isReal hb (XREAL_0.mul_isReal two_isReal ha))
  have h := th8 ha hb hc hx0 ha0 (hall x0 hx0)
  rw [eval_vertex (rC ha) (rC hb) ha0.2,
      SQUARE_1.def1, zero_mul_c (rC zero_isReal),
      zero_sub_c (rC (delta_isReal ha hb hc))] at h
  exact le_zero_of_neg_ge_zero (delta_isReal ha hb hc) h

/-- `QUIN_1:12` — `(∀ x, a * x^2 + b * x + c > 0) ∧ a > 0 → delta(a, b, c) < 0`. -/
theorem th12 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hall : ∀ x, XREAL_0.isReal x →
      (∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c))
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    delta a b c <ᵉ ∅ := by
  let x0 := -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))
  have hx0 : XREAL_0.isReal x0 :=
    XREAL_0.neg_isReal (XREAL_0.div_isReal hb (XREAL_0.mul_isReal two_isReal ha))
  have h := th7 ha hb hc hx0 ha0 (hall x0 hx0)
  rw [eval_vertex (rC ha) (rC hb) (fun h0 => ha0.2 h0.symm),
      SQUARE_1.def1, zero_mul_c (rC zero_isReal),
      zero_sub_c (rC (delta_isReal ha hb hc))] at h
  exact lt_zero_of_neg_gt_zero (delta_isReal ha hb hc) h

/-- `QUIN_1:13` — `(∀ x, a * x^2 + b * x + c < 0) ∧ a < 0 → delta(a, b, c) < 0`. -/
theorem th13 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hall : ∀ x, XREAL_0.isReal x →
      (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅)
    (ha0 : a <ᵉ ∅) :
    delta a b c <ᵉ ∅ := by
  let x0 := -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))
  have hx0 : XREAL_0.isReal x0 :=
    XREAL_0.neg_isReal (XREAL_0.div_isReal hb (XREAL_0.mul_isReal two_isReal ha))
  have h := th9 ha hb hc hx0 ha0 (hall x0 hx0)
  rw [eval_vertex (rC ha) (rC hb) ha0.2,
      SQUARE_1.def1, zero_mul_c (rC zero_isReal),
      zero_sub_c (rC (delta_isReal ha hb hc))] at h
  exact lt_zero_of_neg_gt_zero (delta_isReal ha hb hc) h

/-! ## `Th14`–`Th16` — Roots and factorization -/

/-- `QUIN_1:14` — For complex `a, b, c, x`, `a ≠ 0 ∧ a * x^2 + b * x + c = 0 → (2 * a * x + b)^2 - delta(a, b, c) = 0`. -/
theorem th14 {a b c x : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hx : XCMPLX_0.isComplex x)
    (_ha0 : a ≠ ∅)
    (hq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = ∅) :
    (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c) = ∅ := by
  rw [← four_a_mul_quad ha hb hc hx, hq, mul_zero_c (XCMPLX_0.mul_isComplex four_isComplex ha)]

/-- `QUIN_1:15` — Quadratic formula for real roots when `a ≠ 0` and `delta(a, b, c) ≥ 0`. -/
theorem th15 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a ≠ ∅) (hd : (∅ : TarskiSet.{u}) ≤ᵉ delta a b c)
    (hq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = ∅) :
    x = (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) ∨
    x = (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) := by
  have hdel := delta_isReal ha hb hc
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have hsq_sd : SQUARE_1.sq (SQUARE_1.sqrt (delta a b c)) = delta a b c :=
    (SQUARE_1.def2 hdel hd).2
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h2a0 : (XCMPLX_1.two *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero two_isComplex (rC ha) two_ne_zero ha0
  have h2axb := XREAL_0.add_isReal (XREAL_0.mul_isReal h2a hx) hb
  have h0 := th14 (rC ha) (rC hb) (rC hc) (rC hx) ha0 hq
  rw [← hsq_sd, ← SQUARE_1.th8 (rC h2axb) (rC hsd)] at h0
  rcases XCMPLX_1.th6 (XCMPLX_0.sub_isComplex (rC h2axb) (rC hsd))
      (XCMPLX_0.add_isComplex (rC h2axb) (rC hsd)) h0 with hm | hp
  · right
    -- (2ax + b) - sqrt(delta) = 0 => 2ax = -b + sqrt(delta)
    have heq1 : ((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b = SQUARE_1.sqrt (delta a b c) := by
      rw [XCMPLX_1.th27 (rC h2axb) (rC hsd), hm, zero_add_c (rC hsd)]
    have heq2 : (XCMPLX_1.two *ᶜ a) *ᶜ x = (-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c) := by
      rw [XCMPLX_1.th26 (rC (XREAL_0.mul_isReal h2a hx)) (rC hb), heq1,
          XCMPLX_0.def8, XCMPLX_0.add_comm (rC hsd) (XCMPLX_0.neg_isComplex (rC hb))]
    rw [XCMPLX_1.th89 (rC hx) (rC h2a) h2a0, XCMPLX_0.mul_comm (rC hx) (rC h2a), heq2]
  · left
    -- (2ax + b) + sqrt(delta) = 0 => 2ax = -b - sqrt(delta)
    have heq1 : ((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b = -ᶜ SQUARE_1.sqrt (delta a b c) :=
      XCMPLX_0.neg_uniq (rC hsd) (rC h2axb) (by rw [XCMPLX_0.add_comm (rC hsd) (rC h2axb)]; exact hp)
    have heq2 : (XCMPLX_1.two *ᶜ a) *ᶜ x = (-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c) := by
      rw [XCMPLX_1.th26 (rC (XREAL_0.mul_isReal h2a hx)) (rC hb), heq1,
          XCMPLX_0.def8, XCMPLX_0.def8,
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rC hsd)) (XCMPLX_0.neg_isComplex (rC hb))]
    rw [XCMPLX_1.th89 (rC hx) (rC h2a) h2a0, XCMPLX_0.mul_comm (rC hx) (rC h2a), heq2]

/-- `QUIN_1:16` — Factorization of a quadratic with `a ≠ 0` and `delta(a, b, c) ≥ 0`. -/
theorem th16 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a ≠ ∅) (hd : (∅ : TarskiSet.{u}) ≤ᵉ delta a b c) :
    (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) =
      ((a *ᶜ (x -ᶜ (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)))) *ᶜ
        (x -ᶜ (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)))) := by
  have hdel := delta_isReal ha hb hc
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have hsq_sd : SQUARE_1.sq (SQUARE_1.sqrt (delta a b c)) = delta a b c :=
    (SQUARE_1.def2 hdel hd).2
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have haC := rC ha; have hbC := rC hb; have hcC := rC hc; have hxC := rC hx
  have h2aC := rC h2a; have h4aC := rC h4a; have hsdC := rC hsd
  have h2a0 : (XCMPLX_1.two *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero two_isComplex haC two_ne_zero ha0
  have h4a0 : (XCMPLX_1.four *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero four_isComplex haC four_ne_zero ha0
  -- Rewrite the two factors as (x + b/(2a)) + sqrt(delta)/(2a) and (x + b/(2a)) - sqrt(delta)/(2a)
  have hf1 : x -ᶜ (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) =
      (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) +ᶜ (SQUARE_1.sqrt (delta a b c) /ᶜ (XCMPLX_1.two *ᶜ a)) := by
    rw [XCMPLX_0.def8, XCMPLX_1.th187 (XCMPLX_0.sub_isComplex (XCMPLX_0.neg_isComplex hbC) hsdC) h2aC,
        XCMPLX_1.th142 (XCMPLX_0.neg_isComplex hbC) hsdC,
        XCMPLX_0.def8, XCMPLX_0.neg_involutive hbC,
        XCMPLX_0.add_comm hsdC hbC,
        ← XCMPLX_1.th62 hbC hsdC h2aC,
        XCMPLX_1.th1 hxC (XCMPLX_0.div_isComplex hbC h2aC) (XCMPLX_0.div_isComplex hsdC h2aC)]
  have hf2 : x -ᶜ (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) =
      (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) -ᶜ (SQUARE_1.sqrt (delta a b c) /ᶜ (XCMPLX_1.two *ᶜ a)) := by
    rw [XCMPLX_0.def8, XCMPLX_1.th187 (XCMPLX_0.add_isComplex (XCMPLX_0.neg_isComplex hbC) hsdC) h2aC,
        XCMPLX_1.th139 (XCMPLX_0.neg_isComplex hbC) hsdC,
        XCMPLX_0.neg_involutive hbC,
        ← XCMPLX_0.def8,
        ← XCMPLX_1.th120 hbC hsdC h2aC,
        XCMPLX_0.def8, XCMPLX_0.def8,
        XCMPLX_1.th1 hxC (XCMPLX_0.div_isComplex hbC h2aC)
          (XCMPLX_0.neg_isComplex (XCMPLX_0.div_isComplex hsdC h2aC))]
  have hs := XCMPLX_0.add_isComplex hxC (XCMPLX_0.div_isComplex hbC h2aC)
  have ht := XCMPLX_0.div_isComplex hsdC h2aC
  rw [hf1, hf2, ← XCMPLX_1.th4 haC (XCMPLX_0.add_isComplex hs ht) (XCMPLX_0.sub_isComplex hs ht),
      XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hs ht) (XCMPLX_0.sub_isComplex hs ht),
      SQUARE_1.th8 hs ht,
      XCMPLX_1.th40 haC (SQUARE_1.sq_isComplex hs) (SQUARE_1.sq_isComplex ht),
      th1 haC hbC hcC hxC ha0]
  -- Show a * (sqrt(delta) / (2a))^2 = delta / (4a)
  congr 1
  rw [SQUARE_1.def1 (SQUARE_1.sqrt (delta a b c) /ᶜ (XCMPLX_1.two *ᶜ a)),
      XCMPLX_1.th76 hsdC h2aC hsdC h2aC,
      ← SQUARE_1.def1 (SQUARE_1.sqrt (delta a b c)), hsq_sd,
      ← SQUARE_1.def1 (XCMPLX_1.two *ᶜ a), SQUARE_1.th9 two_isComplex haC,
      show SQUARE_1.sq (XCMPLX_1.two : TarskiSet.{u}) = XCMPLX_1.four from four_eq_two_mul_two.symm,
      SQUARE_1.def1 a, XCMPLX_1.th4 four_isComplex haC haC,
      XCMPLX_1.th74 haC (rC hdel) (XCMPLX_0.mul_isComplex h4aC haC),
      XCMPLX_0.mul_comm haC (rC hdel),
      ← XCMPLX_1.th91 (rC hdel) h4aC haC ha0]

/-! ## `Th17`–`Th19` — Root ordering and quadratic inequalities for `a < 0, delta > 0` -/

/-- `QUIN_1:17` — `a < 0 ∧ delta(a, b, c) > 0 → (-b + sqrt delta)/(2a) < (-b - sqrt delta)/(2a)`. -/
theorem th17 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a <ᵉ ∅) (hd : (∅ : TarskiSet.{u}) <ᵉ delta a b c) :
    (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) <ᵉ
      (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) := by
  have hdel := delta_isReal ha hb hc
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have hsd_pos : (∅ : TarskiSet.{u}) <ᵉ SQUARE_1.sqrt (delta a b c) :=
    SQUARE_1.th25 hdel hd
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h2a_neg : (XCMPLX_1.two *ᶜ a) <ᵉ ∅ := XREAL_1.th132 two_isReal ha zero_lt_two ha0
  have hnb := XREAL_0.neg_isReal hb
  have hnsd_lt_sd : (-ᶜ SQUARE_1.sqrt (delta a b c)) <ᵉ SQUARE_1.sqrt (delta a b c) :=
    lt_trans_r (XREAL_0.neg_isReal hsd) zero_isReal hsd
      (lt_zero_of_neg_gt_zero (XREAL_0.neg_isReal hsd)
        (by rw [XCMPLX_0.neg_involutive (rC hsd)]; exact hsd_pos)) hsd_pos
  have hnum : ((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) <ᵉ ((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) := by
    rw [XCMPLX_0.def8, XCMPLX_0.add_comm (rC hnb) (rC (XREAL_0.neg_isReal hsd)),
        XCMPLX_0.add_comm (rC hnb) (rC hsd)]
    exact XREAL_1.th8 (XREAL_0.neg_isReal hsd) hsd hnb hnb hnsd_lt_sd (le_refl_r hnb)
  exact XREAL_1.th75 (XREAL_0.sub_isReal hnb hsd) (XREAL_0.add_isReal hnb hsd) h2a h2a_neg hnum

/-- `QUIN_1:18` — `a < 0 ∧ delta(a, b, c) > 0 → (a * x^2 + b * x + c > 0 ↔ r2 < x ∧ x < r1)`. -/
theorem th18 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅) (hd : (∅ : TarskiSet.{u}) <ᵉ delta a b c) :
    ((∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) ↔
      (((((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) <ᵉ x) ∧
       (x <ᵉ (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)))) := by
  let r1 := ((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  let r2 := ((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have hr1 : XREAL_0.isReal r1 := XREAL_0.div_isReal (XREAL_0.sub_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hr2 : XREAL_0.isReal r2 := XREAL_0.div_isReal (XREAL_0.add_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hxr1 := XREAL_0.sub_isReal hx hr1
  have hxr2 := XREAL_0.sub_isReal hx hr2
  have hfac : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = a *ᶜ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) := by
    rw [th16 ha hb hc hx ha0.2 hd.1, XCMPLX_1.th4 (rC ha) (rC hxr1) (rC hxr2)]
  have hr2_lt_r1 : r2 <ᵉ r1 := th17 ha hb hc ha0 hd
  constructor
  · intro hpos
    rw [hfac] at hpos
    have hprod_neg : ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) <ᵉ ∅ := by
      have h1 := XREAL_1.th84 (XREAL_0.mul_isReal hxr1 hxr2) ha zero_isReal ha0
        (by rw [XCMPLX_0.mul_comm (rC (XREAL_0.mul_isReal hxr1 hxr2)) (rC ha)]; exact hpos)
      rw [zero_div_c (rC ha)] at h1; exact h1
    rcases XREAL_1.th133 hxr1 hxr2 hprod_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- x - r1 > 0 and x - r2 < 0 => r1 < x < r2, contradicting r2 < r1
      have hr1_lt_x : r1 <ᵉ x := by
        have h := XREAL_1.th29 hxr1 hr1 h1
        rw [XCMPLX_0.add_comm (rC hr1) (rC hxr1), ← XCMPLX_1.th27 (rC hx) (rC hr1)] at h; exact h
      have hx_lt_r2 : x <ᵉ r2 := by
        have h := XREAL_1.th8 hxr2 zero_isReal hr2 hr2 h2 (le_refl_r hr2)
        rw [← XCMPLX_1.th27 (rC hx) (rC hr2), zero_add_c (rC hr2)] at h; exact h
      exact (lt_irrefl_r (lt_trans_r hr2 hr1 hr2 hr2_lt_r1 (lt_trans_r hr1 hx hr2 hr1_lt_x hx_lt_r2))).elim
    · constructor
      · have h := XREAL_1.th29 hxr2 hr2 h2
        rw [XCMPLX_0.add_comm (rC hr2) (rC hxr2), ← XCMPLX_1.th27 (rC hx) (rC hr2)] at h; exact h
      · have h := XREAL_1.th8 hxr1 zero_isReal hr1 hr1 h1 (le_refl_r hr1)
        rw [← XCMPLX_1.th27 (rC hx) (rC hr1), zero_add_c (rC hr1)] at h; exact h
  · rintro ⟨h2, h1⟩
    rw [hfac]
    have hxr1_neg : (x -ᶜ r1) <ᵉ ∅ := XREAL_1.th49 hx hr1 h1
    have hxr2_pos : (∅ : TarskiSet.{u}) <ᵉ (x -ᶜ r2) := XREAL_1.th50 hr2 hx h2
    have hprod_neg : ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) <ᵉ ∅ := by
      rw [XCMPLX_0.mul_comm (rC hxr1) (rC hxr2)]
      exact XREAL_1.th132 hxr2 hxr1 hxr2_pos hxr1_neg
    exact XREAL_1.th130 ha (XREAL_0.mul_isReal hxr1 hxr2) ha0 hprod_neg

/-- `QUIN_1:19` — `a < 0 ∧ delta(a, b, c) > 0 → (a * x^2 + b * x + c < 0 ↔ x < r2 ∨ x > r1)`. -/
theorem th19 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅) (hd : (∅ : TarskiSet.{u}) <ᵉ delta a b c) :
    ((((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅) ↔
      ((x <ᵉ (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a))) ∨
       (((((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) <ᵉ x))) := by
  let r1 := ((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  let r2 := ((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have hr1 : XREAL_0.isReal r1 := XREAL_0.div_isReal (XREAL_0.sub_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hr2 : XREAL_0.isReal r2 := XREAL_0.div_isReal (XREAL_0.add_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hxr1 := XREAL_0.sub_isReal hx hr1
  have hxr2 := XREAL_0.sub_isReal hx hr2
  have hfac : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = a *ᶜ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) := by
    rw [th16 ha hb hc hx ha0.2 hd.1, XCMPLX_1.th4 (rC ha) (rC hxr1) (rC hxr2)]
  have hr2_lt_r1 : r2 <ᵉ r1 := th17 ha hb hc ha0 hd
  constructor
  · intro hneg
    rw [hfac] at hneg
    have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) := by
      rcases XREAL_1.th133 ha (XREAL_0.mul_isReal hxr1 hxr2) hneg with ⟨hapos, _⟩ | ⟨_, hpos⟩
      · exact (lt_irrefl_r (lt_trans_r ha zero_isReal ha ha0 hapos)).elim
      · exact hpos
    rcases XREAL_1.th134 hxr1 hxr2 hprod_pos with ⟨h1, _⟩ | ⟨_, h2⟩
    · right
      have h := XREAL_1.th29 hxr1 hr1 h1
      rw [XCMPLX_0.add_comm (rC hr1) (rC hxr1), ← XCMPLX_1.th27 (rC hx) (rC hr1)] at h; exact h
    · left
      have h := XREAL_1.th8 hxr2 zero_isReal hr2 hr2 h2 (le_refl_r hr2)
      rw [← XCMPLX_1.th27 (rC hx) (rC hr2), zero_add_c (rC hr2)] at h; exact h
  · rintro (h2 | h1)
    · rw [hfac]
      have hxr2_neg : (x -ᶜ r2) <ᵉ ∅ := XREAL_1.th49 hx hr2 h2
      have hxr1_neg : (x -ᶜ r1) <ᵉ ∅ := XREAL_1.th49 hx hr1 (lt_trans_r hx hr2 hr1 h2 hr2_lt_r1)
      have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) :=
        XREAL_1.th130 hxr1 hxr2 hxr1_neg hxr2_neg
      rw [XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.mul_isReal hxr1 hxr2))]
      exact XREAL_1.th132 (XREAL_0.mul_isReal hxr1 hxr2) ha hprod_pos ha0
    · rw [hfac]
      have hxr1_pos : (∅ : TarskiSet.{u}) <ᵉ (x -ᶜ r1) := XREAL_1.th50 hr1 hx h1
      have hxr2_pos : (∅ : TarskiSet.{u}) <ᵉ (x -ᶜ r2) := XREAL_1.th50 hr2 hx (lt_trans_r hr2 hr1 hx hr2_lt_r1 h1)
      have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) :=
        XREAL_1.th129 hxr1 hxr2 hxr1_pos hxr2_pos
      rw [XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.mul_isReal hxr1 hxr2))]
      exact XREAL_1.th132 (XREAL_0.mul_isReal hxr1 hxr2) ha hprod_pos ha0

/-! ## `Th20`–`Th24` — Double root (`delta = 0`) and strict-sign converses -/

/-- `QUIN_1:20` — For complex `a, b, c, x`, `a ≠ 0 ∧ delta(a, b, c) = 0 ∧ a * x^2 + b * x + c = 0 → x = -(b / (2 * a))`. -/
theorem th20 {a b c x : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hx : XCMPLX_0.isComplex x)
    (ha0 : a ≠ ∅) (hd : delta a b c = ∅)
    (hq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = ∅) :
    x = -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a)) := by
  have h2a := XCMPLX_0.mul_isComplex two_isComplex ha
  have h2a0 : (XCMPLX_1.two *ᶜ a) ≠ ∅ := XCMPLX_0.mul_nonzero two_isComplex ha two_ne_zero ha0
  have h0 := th14 ha hb hc hx ha0 hq
  rw [hd, sub_zero_c (SQUARE_1.sq_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex h2a hx) hb)),
      SQUARE_1.def1] at h0
  have h2axb0 : ((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b = ∅ := by
    rcases XCMPLX_1.th6 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex h2a hx) hb)
      (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex h2a hx) hb) h0 with h | h <;> exact h
  have h2ax : (XCMPLX_1.two *ᶜ a) *ᶜ x = -ᶜ b :=
    XCMPLX_0.neg_uniq hb (XCMPLX_0.mul_isComplex h2a hx)
      (by rw [XCMPLX_0.add_comm hb (XCMPLX_0.mul_isComplex h2a hx)]; exact h2axb0)
  rw [XCMPLX_1.th89 hx h2a h2a0, XCMPLX_0.mul_comm hx h2a, h2ax, ← XCMPLX_1.th187 hb h2a]

/-- `QUIN_1:21` — `a > 0 ∧ (2 * a * x + b)^2 - delta(a, b, c) > 0 → a * x^2 + b * x + c > 0`. -/
theorem th21 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (h : (∅ : TarskiSet.{u}) <ᵉ (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c)) :
    (∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) := by
  rw [← four_a_mul_quad (rC ha) (rC hb) (rC hc) (rC hx)] at h
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.four *ᶜ a) :=
    XREAL_1.th129 four_isReal ha zero_lt_four ha0
  have hqr := XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hx))
    (XREAL_0.mul_isReal hb hx)) hc
  rcases XREAL_1.th134 h4a hqr h with ⟨_, hq⟩ | ⟨h4an, _⟩
  · exact hq
  · exact (lt_irrefl_r (lt_trans_r h4a zero_isReal h4a h4an h4a_pos)).elim

/-- `QUIN_1:22` — `a > 0 ∧ delta(a, b, c) = 0 → (a * x^2 + b * x + c > 0 ↔ x ≠ -(b / (2 * a)))`. -/
theorem th22 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hd : delta a b c = ∅) :
    ((∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) ↔
      (x ≠ -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) := by
  have ha_ne : a ≠ ∅ := fun h => ha0.2 h.symm
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have hq_eq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) =
      a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) := by
    rw [th1 (rC ha) (rC hb) (rC hc) (rC hx) ha_ne, hd, zero_div_c (rC h4a),
        sub_zero_c (rC (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal (XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)))))]
  have hs := XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)
  constructor
  · intro hpos heq
    rw [hq_eq, heq, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rC (XREAL_0.div_isReal hb h2a)))
          (rC (XREAL_0.div_isReal hb h2a)),
        XCMPLX_0.def6 (rC (XREAL_0.div_isReal hb h2a)),
        SQUARE_1.def1, zero_mul_c (rC zero_isReal), mul_zero_c (rC ha)] at hpos
    exact lt_irrefl_r hpos
  · intro hne
    rw [hq_eq]
    have hs_ne : (∅ : TarskiSet.{u}) ≠ (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) := by
      intro h0
      exact hne (XCMPLX_0.neg_uniq (rC (XREAL_0.div_isReal hb h2a)) (rC hx)
        (by rw [XCMPLX_0.add_comm (rC (XREAL_0.div_isReal hb h2a)) (rC hx)]; exact h0.symm))
    exact XREAL_1.th129 ha (SQUARE_1.sq_isReal hs) ha0 (SQUARE_1.th12 hs hs_ne)

/-- `QUIN_1:23` — `a < 0 ∧ (2 * a * x + b)^2 - delta(a, b, c) > 0 → a * x^2 + b * x + c < 0`. -/
theorem th23 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅)
    (h : (∅ : TarskiSet.{u}) <ᵉ (SQUARE_1.sq (((XCMPLX_1.two *ᶜ a) *ᶜ x) +ᶜ b) -ᶜ delta a b c)) :
    (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅ := by
  rw [← four_a_mul_quad (rC ha) (rC hb) (rC hc) (rC hx)] at h
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have h4a_neg : (XCMPLX_1.four *ᶜ a) <ᵉ ∅ := XREAL_1.th132 four_isReal ha zero_lt_four ha0
  have hqr := XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal hx))
    (XREAL_0.mul_isReal hb hx)) hc
  rcases XREAL_1.th134 h4a hqr h with ⟨h4ap, _⟩ | ⟨_, hq⟩
  · exact (lt_irrefl_r (lt_trans_r h4a zero_isReal h4a h4a_neg h4ap)).elim
  · exact hq

/-- `QUIN_1:24` — `a < 0 ∧ delta(a, b, c) = 0 → (a * x^2 + b * x + c < 0 ↔ x ≠ -(b / (2 * a)))`. -/
theorem th24 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : a <ᵉ ∅) (hd : delta a b c = ∅) :
    ((((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅) ↔
      (x ≠ -ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) := by
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h4a := XREAL_0.mul_isReal four_isReal ha
  have hq_eq : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) =
      a *ᶜ SQUARE_1.sq (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) := by
    rw [th1 (rC ha) (rC hb) (rC hc) (rC hx) ha0.2, hd, zero_div_c (rC h4a),
        sub_zero_c (rC (XREAL_0.mul_isReal ha (SQUARE_1.sq_isReal (XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)))))]
  have hs := XREAL_0.add_isReal hx (XREAL_0.div_isReal hb h2a)
  constructor
  · intro hneg heq
    rw [hq_eq, heq, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rC (XREAL_0.div_isReal hb h2a)))
          (rC (XREAL_0.div_isReal hb h2a)),
        XCMPLX_0.def6 (rC (XREAL_0.div_isReal hb h2a)),
        SQUARE_1.def1, zero_mul_c (rC zero_isReal), mul_zero_c (rC ha)] at hneg
    exact lt_irrefl_r hneg
  · intro hne
    rw [hq_eq]
    have hs_ne : (∅ : TarskiSet.{u}) ≠ (x +ᶜ (b /ᶜ (XCMPLX_1.two *ᶜ a))) := by
      intro h0
      exact hne (XCMPLX_0.neg_uniq (rC (XREAL_0.div_isReal hb h2a)) (rC hx)
        (by rw [XCMPLX_0.add_comm (rC (XREAL_0.div_isReal hb h2a)) (rC hx)]; exact h0.symm))
    rw [XCMPLX_0.mul_comm (rC ha) (rC (SQUARE_1.sq_isReal hs))]
    exact XREAL_1.th132 (SQUARE_1.sq_isReal hs) ha (SQUARE_1.th12 hs hs_ne) ha0

/-! ## `Th25`–`Th27` — Root ordering and quadratic inequalities for `a > 0, delta > 0` -/

/-- `QUIN_1:25` — `a > 0 ∧ delta(a, b, c) > 0 → (-b - sqrt delta)/(2a) < (-b + sqrt delta)/(2a)`. -/
theorem th25 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hd : (∅ : TarskiSet.{u}) <ᵉ delta a b c) :
    (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) <ᵉ
      (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) := by
  have hdel := delta_isReal ha hb hc
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have hsd_pos : (∅ : TarskiSet.{u}) <ᵉ SQUARE_1.sqrt (delta a b c) :=
    SQUARE_1.th25 hdel hd
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have h2a_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two *ᶜ a) :=
    XREAL_1.th129 two_isReal ha zero_lt_two ha0
  have hnb := XREAL_0.neg_isReal hb
  have hnsd_lt_sd : (-ᶜ SQUARE_1.sqrt (delta a b c)) <ᵉ SQUARE_1.sqrt (delta a b c) :=
    lt_trans_r (XREAL_0.neg_isReal hsd) zero_isReal hsd
      (lt_zero_of_neg_gt_zero (XREAL_0.neg_isReal hsd)
        (by rw [XCMPLX_0.neg_involutive (rC hsd)]; exact hsd_pos)) hsd_pos
  have hnum : ((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) <ᵉ ((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) := by
    rw [XCMPLX_0.def8, XCMPLX_0.add_comm (rC hnb) (rC (XREAL_0.neg_isReal hsd)),
        XCMPLX_0.add_comm (rC hnb) (rC hsd)]
    exact XREAL_1.th8 (XREAL_0.neg_isReal hsd) hsd hnb hnb hnsd_lt_sd (le_refl_r hnb)
  exact XREAL_1.th74 (XREAL_0.sub_isReal hnb hsd) (XREAL_0.add_isReal hnb hsd) h2a h2a_pos hnum

/-- `QUIN_1:26` — `a > 0 ∧ delta(a, b, c) > 0 → (a * x^2 + b * x + c < 0 ↔ r1 < x ∧ x < r2)`. -/
theorem th26 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hd : (∅ : TarskiSet.{u}) <ᵉ delta a b c) :
    ((((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) <ᵉ ∅) ↔
      (((((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) <ᵉ x) ∧
       (x <ᵉ (((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)))) := by
  let r1 := ((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  let r2 := ((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  have ha_ne : a ≠ ∅ := fun h => ha0.2 h.symm
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have hr1 : XREAL_0.isReal r1 := XREAL_0.div_isReal (XREAL_0.sub_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hr2 : XREAL_0.isReal r2 := XREAL_0.div_isReal (XREAL_0.add_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hxr1 := XREAL_0.sub_isReal hx hr1
  have hxr2 := XREAL_0.sub_isReal hx hr2
  have hfac : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = a *ᶜ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) := by
    rw [th16 ha hb hc hx ha_ne hd.1, XCMPLX_1.th4 (rC ha) (rC hxr1) (rC hxr2)]
  have hr1_lt_r2 : r1 <ᵉ r2 := th25 ha hb hc ha0 hd
  constructor
  · intro hneg
    rw [hfac] at hneg
    have hprod_neg : ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) <ᵉ ∅ := by
      rcases XREAL_1.th133 ha (XREAL_0.mul_isReal hxr1 hxr2) hneg with ⟨_, hqn⟩ | ⟨han, _⟩
      · exact hqn
      · exact (lt_irrefl_r (lt_trans_r ha zero_isReal ha han ha0)).elim
    rcases XREAL_1.th133 hxr1 hxr2 hprod_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · have h := XREAL_1.th29 hxr1 hr1 h1
        rw [XCMPLX_0.add_comm (rC hr1) (rC hxr1), ← XCMPLX_1.th27 (rC hx) (rC hr1)] at h; exact h
      · have h := XREAL_1.th8 hxr2 zero_isReal hr2 hr2 h2 (le_refl_r hr2)
        rw [← XCMPLX_1.th27 (rC hx) (rC hr2), zero_add_c (rC hr2)] at h; exact h
    · have hx_lt_r1 : x <ᵉ r1 := by
        have h := XREAL_1.th8 hxr1 zero_isReal hr1 hr1 h1 (le_refl_r hr1)
        rw [← XCMPLX_1.th27 (rC hx) (rC hr1), zero_add_c (rC hr1)] at h; exact h
      have hr2_lt_x : r2 <ᵉ x := by
        have h := XREAL_1.th29 hxr2 hr2 h2
        rw [XCMPLX_0.add_comm (rC hr2) (rC hxr2), ← XCMPLX_1.th27 (rC hx) (rC hr2)] at h; exact h
      exact (lt_irrefl_r (lt_trans_r hr1 hr2 hr1 hr1_lt_r2 (lt_trans_r hr2 hx hr1 hr2_lt_x hx_lt_r1))).elim
  · rintro ⟨h1, h2⟩
    rw [hfac]
    have hxr1_pos : (∅ : TarskiSet.{u}) <ᵉ (x -ᶜ r1) := XREAL_1.th50 hr1 hx h1
    have hxr2_neg : (x -ᶜ r2) <ᵉ ∅ := XREAL_1.th49 hx hr2 h2
    have hprod_neg : ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) <ᵉ ∅ :=
      XREAL_1.th132 hxr1 hxr2 hxr1_pos hxr2_neg
    exact XREAL_1.th132 ha (XREAL_0.mul_isReal hxr1 hxr2) ha0 hprod_neg

/-- `QUIN_1:27` — `a > 0 ∧ delta(a, b, c) > 0 → (a * x^2 + b * x + c > 0 ↔ x < r1 ∨ x > r2)`. -/
theorem th27 {a b c x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hd : (∅ : TarskiSet.{u}) <ᵉ delta a b c) :
    ((∅ : TarskiSet.{u}) <ᵉ (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c)) ↔
      ((x <ᵉ (((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a))) ∨
       (((((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)) <ᵉ x))) := by
  let r1 := ((-ᶜ b) -ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  let r2 := ((-ᶜ b) +ᶜ SQUARE_1.sqrt (delta a b c)) /ᶜ (XCMPLX_1.two *ᶜ a)
  have ha_ne : a ≠ ∅ := fun h => ha0.2 h.symm
  have hsd := SQUARE_1.sqrt_isReal (delta a b c)
  have h2a := XREAL_0.mul_isReal two_isReal ha
  have hr1 : XREAL_0.isReal r1 := XREAL_0.div_isReal (XREAL_0.sub_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hr2 : XREAL_0.isReal r2 := XREAL_0.div_isReal (XREAL_0.add_isReal (XREAL_0.neg_isReal hb) hsd) h2a
  have hxr1 := XREAL_0.sub_isReal hx hr1
  have hxr2 := XREAL_0.sub_isReal hx hr2
  have hfac : (((a *ᶜ SQUARE_1.sq x) +ᶜ (b *ᶜ x)) +ᶜ c) = a *ᶜ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) := by
    rw [th16 ha hb hc hx ha_ne hd.1, XCMPLX_1.th4 (rC ha) (rC hxr1) (rC hxr2)]
  have hr1_lt_r2 : r1 <ᵉ r2 := th25 ha hb hc ha0 hd
  constructor
  · intro hpos
    rw [hfac] at hpos
    have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) := by
      rcases XREAL_1.th134 ha (XREAL_0.mul_isReal hxr1 hxr2) hpos with ⟨_, hqp⟩ | ⟨han, _⟩
      · exact hqp
      · exact (lt_irrefl_r (lt_trans_r ha zero_isReal ha han ha0)).elim
    rcases XREAL_1.th134 hxr1 hxr2 hprod_pos with ⟨_, h2⟩ | ⟨h1, _⟩
    · right
      have h := XREAL_1.th29 hxr2 hr2 h2
      rw [XCMPLX_0.add_comm (rC hr2) (rC hxr2), ← XCMPLX_1.th27 (rC hx) (rC hr2)] at h; exact h
    · left
      have h := XREAL_1.th8 hxr1 zero_isReal hr1 hr1 h1 (le_refl_r hr1)
      rw [← XCMPLX_1.th27 (rC hx) (rC hr1), zero_add_c (rC hr1)] at h; exact h
  · rintro (h1 | h2)
    · rw [hfac]
      have hxr1_neg : (x -ᶜ r1) <ᵉ ∅ := XREAL_1.th49 hx hr1 h1
      have hxr2_neg : (x -ᶜ r2) <ᵉ ∅ := XREAL_1.th49 hx hr2 (lt_trans_r hx hr1 hr2 h1 hr1_lt_r2)
      have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) :=
        XREAL_1.th130 hxr1 hxr2 hxr1_neg hxr2_neg
      exact XREAL_1.th129 ha (XREAL_0.mul_isReal hxr1 hxr2) ha0 hprod_pos
    · rw [hfac]
      have hxr2_pos : (∅ : TarskiSet.{u}) <ᵉ (x -ᶜ r2) := XREAL_1.th50 hr2 hx h2
      have hxr1_pos : (∅ : TarskiSet.{u}) <ᵉ (x -ᶜ r1) := XREAL_1.th50 hr1 hx (lt_trans_r hr1 hr2 hx hr1_lt_r2 h2)
      have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ ((x -ᶜ r1) *ᶜ (x -ᶜ r2)) :=
        XREAL_1.th129 hxr1 hxr2 hxr1_pos hxr2_pos
      exact XREAL_1.th129 ha (XREAL_0.mul_isReal hxr1 hxr2) ha0 hprod_pos

end QUIN_1
