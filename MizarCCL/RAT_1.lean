/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/rat_1.miz`.
Authors: Andrzej Kondracki (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.REAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1

/-!
# Basic Properties of Rational Numbers

1–1 Lean rendering of Mizar article `RAT_1`
(`vendor/mml/rat_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 58 in `mizarccl_translation_order.yaml`).

Covers:
- All 42 theorems (`th1`–`th3`, `th7`–`th45`; 3 canceled slots `th4`–`th6`);
- All 4 definitions (`def1`: `RAT` characterization; `def2`: attribute `isRational`
  and mode `Rational`; `def3`: `denominator`; `def4`: `numerator`);
- All 7 local lemmas (`lm1`–`lm7`);
- All cluster registrations (closure of `RAT` under `+`, `-`, `*`, `/`, unary `-`, `"`).
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace RAT_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn

private theorem omega_isNatural {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)

private theorem int_isReal {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    XREAL_0.isReal i := INT_1.integer_isReal hi

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XREAL_0.real_isExtReal ha

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem add_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a +ᶜ b) := XREAL_0.add_isReal ha hb
private theorem sub_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a -ᶜ b) := XREAL_0.sub_isReal ha hb
private theorem mul_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a *ᶜ b) := XREAL_0.mul_isReal ha hb
private theorem div_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a /ᶜ b) := XREAL_0.div_isReal ha hb
private theorem neg_isReal {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XREAL_0.isReal (-ᶜ a) := XREAL_0.neg_isReal ha
private theorem inv_isReal {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XREAL_0.isReal (XCMPLX_0.inv a) := XREAL_0.inv_isReal ha

private theorem add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]
private theorem zero_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha), add_zero ha]
private theorem mul_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]
private theorem one_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rC one_isReal) (rC ha), mul_one ha]
private theorem mul_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]
private theorem zero_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rC zero_isReal) (rC ha), mul_zero ha]
private theorem neg_zero : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h1 := XCMPLX_0.def6 (rC zero_isReal)
  rwa [zero_add (neg_isReal zero_isReal)] at h1
private theorem neg_neg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : -ᶜ (-ᶜ a) = a :=
  XCMPLX_0.neg_involutive (rC ha)
private theorem div_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a /ᶜ FUNCT_3.one = a := by
  have h := XCMPLX_1.th89 (rC ha) (rC one_isReal) zero_ne_one.symm
  rw [mul_one ha] at h; exact h.symm
private theorem inv_one : XCMPLX_0.inv (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one := by
  rw [← XCMPLX_1.th215 (rC one_isReal), div_one one_isReal]
private theorem zero_div {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) /ᶜ a = ∅ := by
  rw [XCMPLX_0.def9, zero_mul (inv_isReal ha)]
private theorem sub_add_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a := by
  rw [XCMPLX_0.def8, ← XCMPLX_1.th1 (rC ha) (rC (neg_isReal hb)) (rC hb),
    XCMPLX_0.add_comm (rC (neg_isReal hb)) (rC hb), XCMPLX_0.def6 (rC hb), add_zero ha]

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (rE ha)
private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c := XREAL_0.lm6 ha hb hc h1 h2
private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b := XREAL_0.lm4 ha hb h1 h2
private theorem le_total_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (rE ha) (rE hb)
private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm_r hb hc hbc.1 (h ▸ hab))⟩
private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc, fun h => hab.2 (le_antisymm_r ha hb hab.1 (h ▸ hbc))⟩
private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_le_of_lt_r ha hb hc hab.1 hbc
private theorem lt_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a <ᵉ b) : (a +ᶜ c) <ᵉ (b +ᶜ c) :=
  ⟨(XREAL_1.th6 ha hb hc).mp h.1, fun heq => h.2 (XCMPLX_1.th2 (rC ha) (rC hb) (rC hc) heq)⟩

/-! ## Local lemmas `Lm1`–`Lm6`, `RAT` characterization (`Def1`), and `Rational` (`Def2`) -/

/-- `RAT_1:Lm1`: `omega ⊆ RAT+`. -/
theorem lm1 : (ORDINAL1.omega : TarskiSet.{u}) ⊆ ARYTM_3.RATplus :=
  ARYTM_3.lm5

/-- `RAT_1:Lm2`: For `i1, j1 ∈ NAT`, `ARYTM_3.quotient i1 j1 = i1 / j1`. -/
theorem lm2 {i1 j1 : TarskiSet.{u}} (hi1 : i1 ∈ NUMBERS.NAT) (hj1 : j1 ∈ NUMBERS.NAT) :
    ARYTM_3.quotient i1 j1 = i1 /ᶜ j1 := by
  have hi_r := nat_isReal (omega_isNatural hi1)
  have hj_r := nat_isReal (omega_isNatural hj1)
  by_cases hj0 : j1 = ∅
  · rw [hj0, XCMPLX_1.th49 (rC hi_r)]
    unfold ARYTM_3.quotient; rw [ite_eq_left rfl]
  · have hi_q : i1 ∈ ARYTM_3.RATplus := lm1 i1 hi1
    have hj_q : j1 ∈ ARYTM_3.RATplus := lm1 j1 hj1
    have hq_mem : ARYTM_3.quotient i1 j1 ∈ ARYTM_3.RATplus :=
      ARYTM_3.quotient_mem_RATplus (omega_isNatural hi1) (omega_isNatural hj1)
    have hq_rp : ARYTM_3.quotient i1 j1 ∈ ARYTM_2.REALplus := ARYTM_2.th1 _ hq_mem
    have hq_r : XREAL_0.isReal (ARYTM_3.quotient i1 j1) := ARYTM_0.th1 _ hq_rp
    have h1j_mem : ARYTM_3.quotient FUNCT_3.one j1 ∈ ARYTM_3.RATplus :=
      ARYTM_3.quotient_mem_RATplus one_isNatural (omega_isNatural hj1)
    have h1j_rp : ARYTM_3.quotient FUNCT_3.one j1 ∈ ARYTM_2.REALplus := ARYTM_2.th1 _ h1j_mem
    have h1j_r : XREAL_0.isReal (ARYTM_3.quotient FUNCT_3.one j1) := ARYTM_0.th1 _ h1j_rp
    have hj_inv_q : ARYTM_3.mul j1 (ARYTM_3.quotient FUNCT_3.one j1) = FUNCT_3.one := by
      have hjq : j1 = ARYTM_3.quotient j1 FUNCT_3.one := (ARYTM_3.th40 (omega_isNatural hj1) one_isNatural).2.symm
      have h1 := ARYTM_3.th49 (omega_isNatural hj1) one_isNatural one_isNatural (omega_isNatural hj1)
      rw [← hjq, (ORDINAL2.th39 (ORDINAL1.natural_isOrdinal (omega_isNatural hj1))).2,
        (ORDINAL2.th39 (ORDINAL1.natural_isOrdinal (omega_isNatural hj1))).1,
        ARYTM_3.th41 (omega_isNatural hj1) hj0] at h1
      exact h1
    have h1j_eq_inv : ARYTM_3.quotient FUNCT_3.one j1 = XCMPLX_0.inv j1 := by
      have hmul1 : j1 *ᶜ ARYTM_3.quotient FUNCT_3.one j1 = FUNCT_3.one := by
        rw [XCMPLX_0.mul_real hj_r h1j_r,
          ARYTM_0.mul_pos_pos (ARYTM_2.th1 _ hj_q) h1j_rp,
          ARYTM_2.th21 hj_q h1j_mem, hj_inv_q]
      have hmul2 : j1 *ᶜ XCMPLX_0.inv j1 = FUNCT_3.one := (XCMPLX_0.def7 (rC hj_r)).1 hj0
      have h3 := congrArg (fun z => XCMPLX_0.inv j1 *ᶜ z) (hmul1.trans hmul2.symm)
      rw [XCMPLX_1.th4 (rC (inv_isReal hj_r)) (rC hj_r) (rC h1j_r),
        XCMPLX_1.th4 (rC (inv_isReal hj_r)) (rC hj_r) (rC (inv_isReal hj_r)),
        XCMPLX_0.mul_comm (rC (inv_isReal hj_r)) (rC hj_r), hmul2,
        one_mul h1j_r, one_mul (inv_isReal hj_r)] at h3
      exact h3
    have hq_eq_mul : ARYTM_3.quotient i1 j1 = ARYTM_3.mul i1 (ARYTM_3.quotient FUNCT_3.one j1) := by
      have hiq : i1 = ARYTM_3.quotient i1 FUNCT_3.one := (ARYTM_3.th40 (omega_isNatural hi1) one_isNatural).2.symm
      have h1 := ARYTM_3.th49 (omega_isNatural hi1) one_isNatural one_isNatural (omega_isNatural hj1)
      rw [← hiq, (ORDINAL2.th39 (ORDINAL1.natural_isOrdinal (omega_isNatural hi1))).2,
        (ORDINAL2.th39 (ORDINAL1.natural_isOrdinal (omega_isNatural hj1))).1] at h1
      exact h1.symm
    rw [hq_eq_mul, ← ARYTM_2.th21 hi_q h1j_mem,
      ← ARYTM_0.mul_pos_pos (ARYTM_2.th1 _ hi_q) h1j_rp,
      ← XCMPLX_0.mul_real hi_r h1j_r, h1j_eq_inv]
    rfl


/-- `RAT_1:Lm3`: For `x' ∈ REAL+` with `x' = a`, `0 -ᴿ x' = -a`. -/
theorem lm3 {a x' : TarskiSet.{u}} (hx' : x' ∈ ARYTM_2.REALplus) (heq : x' = a) :
    ARYTM_1.sub ∅ x' = -ᶜ a := by
  have h0rp : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th2 ∅ NUMBERS.zero_mem_NAT
  have ha_r : XREAL_0.isReal a := heq ▸ ARYTM_0.th1 x' hx'
  rw [XCMPLX_0.neg_real ha_r, ← heq]
  by_cases hx0 : x' = ∅
  · rw [hx0, ARYTM_1.th18 h0rp, ARYTM_0.opp_zero]
  · rw [ARYTM_1.th19 h0rp hx' rfl hx0, ARYTM_0.opp_pos hx' hx0]

/-- `RAT_1:Lm4`: Every `x ∈ RAT` equals `m / n` for some integers `m, n`. -/
theorem lm4 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.RAT) :
    ∃ m n : TarskiSet.{u}, INT_1.isInteger m ∧ INT_1.isInteger n ∧ x = m /ᶜ n := by
  rw [NUMBERS.def3] at hx
  have h1 := ((XBOOLE_0.def5 _ _ x).mp hx).1
  have h2 := ((XBOOLE_0.def5 _ _ x).mp hx).2
  rcases (XBOOLE_0.def3 _ _ x).mp h1 with hpos | hneg
  · have hnum := ARYTM_3.numerator_isNatural hpos
    have hden := ARYTM_3.denominator_isNatural hpos
    refine ⟨ARYTM_3.numerator x, ARYTM_3.denominator x,
      INT_1.natural_isInteger hnum, INT_1.natural_isInteger hden, ?_⟩
    rw [← lm2 (nat_mem_omega hnum) (nat_mem_omega hden), ARYTM_3.th39 hpos]
  · rcases ZFMISC_1.th84 (fun _ h => h) hneg with ⟨x1, x2, hx1, hx2, hx12⟩
    have hx10 : x1 = ∅ := (TARSKI.def1 ∅ x1).mp hx1
    have hx2_rp : x2 ∈ ARYTM_2.REALplus := ARYTM_2.th1 x2 hx2
    have hx2_ne : x2 ≠ ∅ := by
      intro h0
      apply h2
      rw [hx12, hx10, h0]
      exact (TARSKI.def1 _ _).mpr rfl
    have hnum := ARYTM_3.numerator_isNatural hx2
    have hden := ARYTM_3.denominator_isNatural hx2
    have hx2_eq : x2 = ARYTM_3.numerator x2 /ᶜ ARYTM_3.denominator x2 := by
      rw [← lm2 (nat_mem_omega hnum) (nat_mem_omega hden), ARYTM_3.th39 hx2]
    refine ⟨-ᶜ ARYTM_3.numerator x2, ARYTM_3.denominator x2,
      INT_1.neg_isInteger (INT_1.natural_isInteger hnum), INT_1.natural_isInteger hden, ?_⟩
    have h0rp : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th2 ∅ NUMBERS.zero_mem_NAT
    have hneg_eq : x = -ᶜ x2 := by
      rw [hx12, hx10, ← ARYTM_1.th19 h0rp hx2_rp rfl hx2_ne, lm3 hx2_rp rfl]
    rw [hneg_eq, ← XCMPLX_1.th187 (rC (nat_isReal hnum)) (rC (nat_isReal hden))]
    exact congrArg XCMPLX_0.neg hx2_eq

/-- `RAT_1:Lm5`: If `x = m / l` with integer `m` and `l ∈ NAT`, then `x ∈ RAT`. -/
theorem lm5 {x m l : TarskiSet.{u}} (hm : INT_1.isInteger m) (hl : l ∈ NUMBERS.NAT)
    (hx : x = m /ᶜ l) : x ∈ NUMBERS.RAT := by
  have hm_r := int_isReal hm
  have hl_r := nat_isReal (omega_isNatural hl)
  have hx_r : XREAL_0.isReal x := hx ▸ div_isReal hm_r hl_r
  have hx_not_00 : x ∉ TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) ∅) := by
    have h := (XREAL_0.def1 x).mp hx_r
    rw [NUMBERS.def1] at h
    exact ((XBOOLE_0.def5 _ _ x).mp h).2
  by_cases hl0 : l = ∅
  · have hx0 : x = ∅ := by rw [hx, hl0, XCMPLX_1.th49 (rC hm_r)]
    rw [hx0, NUMBERS.def3]
    exact (XBOOLE_0.def5 _ _ ∅).mpr
      ⟨(XBOOLE_0.def3 _ _ ∅).mpr (Or.inl (lm1 ∅ NUMBERS.zero_mem_NAT)),
       hx0 ▸ hx_not_00⟩
  · rcases INT_1.th2 hm with ⟨k, hk, hmk | hmk⟩
    · have hxq : x = ARYTM_3.quotient k l := by rw [hx, hmk, lm2 hk hl]
      have hx_qp : x ∈ ARYTM_3.RATplus := hxq ▸ ARYTM_3.quotient_mem_RATplus (omega_isNatural hk) (omega_isNatural hl)
      rw [NUMBERS.def3]
      exact (XBOOLE_0.def5 _ _ x).mpr ⟨(XBOOLE_0.def3 _ _ x).mpr (Or.inl hx_qp), hx_not_00⟩
    · by_cases hk0 : k = ∅
      · have hx0 : x = ∅ := by rw [hx, hmk, hk0, neg_zero, zero_div hl_r]
        rw [hx0, NUMBERS.def3]
        exact (XBOOLE_0.def5 _ _ ∅).mpr
          ⟨(XBOOLE_0.def3 _ _ ∅).mpr (Or.inl (lm1 ∅ NUMBERS.zero_mem_NAT)),
           hx0 ▸ hx_not_00⟩
      · have hkr := nat_isReal (omega_isNatural hk)
        have hkl_qp : k /ᶜ l ∈ ARYTM_3.RATplus := by
          rw [← lm2 hk hl]
          exact ARYTM_3.quotient_mem_RATplus (omega_isNatural hk) (omega_isNatural hl)
        have hkl_rp : k /ᶜ l ∈ ARYTM_2.REALplus := ARYTM_2.th1 _ hkl_qp
        have hkl_ne : k /ᶜ l ≠ ∅ := XCMPLX_1.th50 (rC hkr) (rC hl_r) hk0 hl0
        have hx_eq : x = TARSKI.pair ∅ (k /ᶜ l) := by
          have h0rp : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th2 ∅ NUMBERS.zero_mem_NAT
          rw [hx, hmk, ← XCMPLX_1.th187 (rC hkr) (rC hl_r), ← lm3 hkl_rp rfl,
            ARYTM_1.th19 h0rp hkl_rp rfl hkl_ne]
        have hx_prod : x ∈ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_3.RATplus := by
          rw [hx_eq]
          exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 ∅ ∅).mpr rfl, hkl_qp⟩
        rw [NUMBERS.def3]
        exact (XBOOLE_0.def5 _ _ x).mpr ⟨(XBOOLE_0.def3 _ _ x).mpr (Or.inr hx_prod), hx_not_00⟩

/-- `RAT_1:Lm6`: If `x = m / n` with integers `m, n`, then `x ∈ RAT`. -/
theorem lm6 {x m n : TarskiSet.{u}} (hm : INT_1.isInteger m) (hn : INT_1.isInteger n)
    (hx : x = m /ᶜ n) : x ∈ NUMBERS.RAT := by
  rcases INT_1.th2 hn with ⟨k, hk, hnk | hnk⟩
  · exact lm5 hm hk (hnk ▸ hx)
  · have hkr := nat_isReal (omega_isNatural hk)
    have hmr := int_isReal hm
    have hx' : x = (-ᶜ m) /ᶜ k := by
      rw [hx, hnk, XCMPLX_1.th192 (rC hmr) (rC hkr)]
    exact lm5 (INT_1.neg_isInteger hm) hk hx'

/-- `RAT_1:def 1`: `x ∈ RAT ↔ ∃ m n, isInteger m ∧ isInteger n ∧ x = m / n`. -/
theorem def1 (x : TarskiSet.{u}) :
    x ∈ NUMBERS.RAT ↔ ∃ m n : TarskiSet.{u}, INT_1.isInteger m ∧ INT_1.isInteger n ∧ x = m /ᶜ n :=
  ⟨lm4, fun ⟨_, _, hm, hn, hx⟩ => lm6 hm hn hx⟩

/-- `RAT_1:def 2` (attribute `rational` and mode `Rational`): `r is rational ↔ r ∈ RAT`. -/
def isRational (r : TarskiSet.{u}) : Prop := r ∈ NUMBERS.RAT

/-- `RAT_1:def 2`: definitional equivalence for `isRational`. -/
theorem def2 (r : TarskiSet.{u}) : isRational r ↔ r ∈ NUMBERS.RAT := Iff.rfl

/-- Cluster registration: `0` is rational (`rational for Real` / `rational for number`). -/
theorem zero_isRational : isRational (∅ : TarskiSet.{u}) :=
  (def1 ∅).mpr ⟨∅, FUNCT_3.one, INT_1.zero_isInteger, INT_1.one_isInteger, (zero_div one_isReal).symm⟩

/-- Cluster registration: every `Element of RAT` is `rational`. -/
theorem elem_RAT_isRational {r : TarskiSet.{u}} (hr : r ∈ NUMBERS.RAT) : isRational r := hr

/-- `RAT_1:1`: Every `x ∈ RAT` equals `m / n` for integers `m, n` with `n ≠ 0`. -/
theorem th1 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.RAT) :
    ∃ m n : TarskiSet.{u}, INT_1.isInteger m ∧ INT_1.isInteger n ∧ n ≠ ∅ ∧ x = m /ᶜ n := by
  rcases (def1 x).mp hx with ⟨m, n, hm, hn, hmn⟩
  by_cases hn0 : n = ∅
  · refine ⟨∅, FUNCT_3.one, INT_1.zero_isInteger, INT_1.one_isInteger, zero_ne_one.symm, ?_⟩
    rw [hmn, hn0, XCMPLX_1.th49 (rC (int_isReal hm)), zero_div one_isReal]
  · exact ⟨m, n, hm, hn, hn0, hmn⟩

/-- `RAT_1:2`: Every rational `x` equals `m / n` for integers `m, n` with `n ≠ 0`. -/
theorem th2 {x : TarskiSet.{u}} (hx : isRational x) :
    ∃ m n : TarskiSet.{u}, INT_1.isInteger m ∧ INT_1.isInteger n ∧ n ≠ ∅ ∧ x = m /ᶜ n :=
  th1 hx

/-- Cluster registration: every rational number is real. -/
theorem rational_isReal {x : TarskiSet.{u}} (hx : isRational x) : XREAL_0.isReal x :=
  (XREAL_0.def1 x).mpr (NUMBERS.th12 x hx)

/-- `RAT_1:3`: For integers `m, n`, `m / n` is rational. -/
theorem th3 {m n : TarskiSet.{u}} (hm : INT_1.isInteger m) (hn : INT_1.isInteger n) :
    isRational (m /ᶜ n) :=
  (def1 _).mpr ⟨m, n, hm, hn, rfl⟩

/-- Cluster registration: every integer is rational. -/
theorem integer_isRational {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : isRational i :=
  NUMBERS.th14 i hi

/-- Cluster registration: `p * q` is rational. -/
theorem mul_isRational {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    isRational (p *ᶜ q) := by
  rcases th2 hp with ⟨m1, n1, hm1, hn1, _, rfl⟩
  rcases th2 hq with ⟨m2, n2, hm2, hn2, _, rfl⟩
  rw [XCMPLX_1.th76 (rC (int_isReal hm1)) (rC (int_isReal hn1)) (rC (int_isReal hm2)) (rC (int_isReal hn2))]
  exact th3 (INT_1.mul_isInteger hm1 hm2) (INT_1.mul_isInteger hn1 hn2)

/-- Cluster registration: `p + q` is rational. -/
theorem add_isRational {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    isRational (p +ᶜ q) := by
  rcases th2 hp with ⟨m1, n1, hm1, hn1, hn10, rfl⟩
  rcases th2 hq with ⟨m2, n2, hm2, hn2, hn20, rfl⟩
  rw [XCMPLX_1.th116 (rC (int_isReal hm1)) (rC (int_isReal hn1)) (rC (int_isReal hm2)) (rC (int_isReal hn2)) hn10 hn20]
  exact th3 (INT_1.add_isInteger (INT_1.mul_isInteger hm1 hn2) (INT_1.mul_isInteger hm2 hn1))
    (INT_1.mul_isInteger hn1 hn2)

/-- Cluster registration: `p - q` is rational. -/
theorem sub_isRational {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    isRational (p -ᶜ q) := by
  rcases th2 hp with ⟨m1, n1, hm1, hn1, hn10, rfl⟩
  rcases th2 hq with ⟨m2, n2, hm2, hn2, hn20, rfl⟩
  rw [XCMPLX_1.th130 (rC (int_isReal hm1)) (rC (int_isReal hn1)) (rC (int_isReal hm2)) (rC (int_isReal hn2)) hn10 hn20]
  exact th3 (INT_1.sub_isInteger (INT_1.mul_isInteger hm1 hn2) (INT_1.mul_isInteger hm2 hn1))
    (INT_1.mul_isInteger hn1 hn2)

/-- Cluster registration: `p / q` is rational. -/
theorem div_isRational {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    isRational (p /ᶜ q) := by
  rcases th2 hp with ⟨m1, n1, hm1, hn1, _, rfl⟩
  rcases th2 hq with ⟨m2, n2, hm2, hn2, _, rfl⟩
  rw [XCMPLX_1.th77 (rC (div_isReal (int_isReal hm1) (int_isReal hn1))) (rC (int_isReal hm2)) (rC (int_isReal hn2))]
  have heq : ((m1 /ᶜ n1) *ᶜ n2) /ᶜ m2 = (m1 *ᶜ n2) /ᶜ (n1 *ᶜ m2) := by
    rw [XCMPLX_0.def9 ((m1 /ᶜ n1) *ᶜ n2) m2,
      XCMPLX_0.def9 m1 n1,
      ← XCMPLX_1.th4 (rC (int_isReal hm1)) (rC (inv_isReal (int_isReal hn1))) (rC (int_isReal hn2)),
      XCMPLX_0.mul_comm (rC (inv_isReal (int_isReal hn1))) (rC (int_isReal hn2)),
      XCMPLX_1.th4 (rC (int_isReal hm1)) (rC (int_isReal hn2)) (rC (inv_isReal (int_isReal hn1))),
      ← XCMPLX_1.th4 (rC (mul_isReal (int_isReal hm1) (int_isReal hn2)))
        (rC (inv_isReal (int_isReal hn1))) (rC (inv_isReal (int_isReal hm2))),
      XCMPLX_1.th204 (rC (int_isReal hn1)) (rC (int_isReal hm2)),
      ← XCMPLX_0.def9]
  rw [heq]
  exact th3 (INT_1.mul_isInteger hm1 hn2) (INT_1.mul_isInteger hn1 hm2)

/-- Cluster registration: `-p` is rational. -/
theorem neg_isRational {p : TarskiSet.{u}} (hp : isRational p) : isRational (-ᶜ p) := by
  rcases th2 hp with ⟨m, n, hm, hn, _, rfl⟩
  rw [XCMPLX_1.th187 (rC (int_isReal hm)) (rC (int_isReal hn))]
  exact th3 (INT_1.neg_isInteger hm) hn

/-- Cluster registration: `p"` is rational. -/
theorem inv_isRational {p : TarskiSet.{u}} (hp : isRational p) : isRational (XCMPLX_0.inv p) := by
  rw [← XCMPLX_1.th215 (rC (rational_isReal hp))]
  exact div_isRational (integer_isRational INT_1.one_isInteger) hp

-- `RAT_1:4`, `RAT_1:5`, and `RAT_1:6` are canceled in Mizar (`canceled 3;`).

/-! ## Density of `RAT` and canonical representation (`Th7`–`Th25`, `Def3`–`Def4`) -/

/-- `RAT_1:7`: Density of `RAT` in `REAL`: if `a < b`, there exists rational `p` with `a < p < b`. -/
theorem th7 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a <ᵉ b) : ∃ p : TarskiSet.{u}, isRational p ∧ a <ᵉ p ∧ p <ᵉ b := by
  have hba_pos : (∅ : TarskiSet.{u}) <ᵉ b -ᶜ a := by
    have h := lt_add_right ha hb (neg_isReal ha) hab
    rwa [XCMPLX_0.def6 (rC ha)] at h
  have hinv_r := inv_isReal (sub_isReal hb ha)
  rcases INT_1.lm8 hinv_r with ⟨n, hn, hinv_lt_n⟩
  have hnr := nat_isReal (omega_isNatural hn)
  have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv (b -ᶜ a) :=
    XREAL_0.inv_positive (sub_isReal hb ha) hba_pos
  have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := lt_trans_r zero_isReal hinv_r hnr hinv_pos hinv_lt_n
  have h1lt : FUNCT_3.one <ᵉ n *ᶜ (b -ᶜ a) := by
    have h := XREAL_1.th68 hinv_r hnr (sub_isReal hb ha) hba_pos hinv_lt_n
    rw [XCMPLX_0.mul_comm (rC hinv_r) (rC (sub_isReal hb ha)),
      (XCMPLX_0.def7 (rC (sub_isReal hb ha))).1 hba_pos.2.symm] at h
    exact h
  have hna_r := mul_isReal hnr ha
  have hnb_r := mul_isReal hnr hb
  have hm_int := INT_1.add_isInteger (INT_1.floor_isInteger (n *ᶜ a)) INT_1.one_isInteger
  have hm_r := int_isReal hm_int
  have hna_lt_m : n *ᶜ a <ᵉ INT_1.floor (n *ᶜ a) +ᶜ FUNCT_3.one := INT_1.th29 hna_r
  have hm_lt_nb : INT_1.floor (n *ᶜ a) +ᶜ FUNCT_3.one <ᵉ n *ᶜ b := by
    have h1 : INT_1.floor (n *ᶜ a) +ᶜ FUNCT_3.one ≤ᵉ (n *ᶜ a) +ᶜ FUNCT_3.one :=
      (XREAL_1.th6 (int_isReal (INT_1.floor_isInteger (n *ᶜ a))) hna_r one_isReal).mp
        (INT_1.def6_spec hna_r).1
    have h2 : (n *ᶜ a) +ᶜ FUNCT_3.one <ᵉ (n *ᶜ a) +ᶜ (n *ᶜ (b -ᶜ a)) := by
      have h := lt_add_right one_isReal (mul_isReal hnr (sub_isReal hb ha)) hna_r h1lt
      rwa [XCMPLX_0.add_comm (rC one_isReal) (rC hna_r),
        XCMPLX_0.add_comm (rC (mul_isReal hnr (sub_isReal hb ha))) (rC hna_r)] at h
    have heq : (n *ᶜ a) +ᶜ (n *ᶜ (b -ᶜ a)) = n *ᶜ b := by
      rw [← XCMPLX_1.th8 (rC hnr) (rC ha) (rC (sub_isReal hb ha)),
        XCMPLX_0.add_comm (rC ha) (rC (sub_isReal hb ha)), sub_add_cancel hb ha]
    rw [heq] at h2
    exact lt_of_le_of_lt_r hm_r (add_isReal hna_r one_isReal) hnb_r h1 h2
  let m := INT_1.floor (n *ᶜ a) +ᶜ FUNCT_3.one
  have hm_def : m = INT_1.floor (n *ᶜ a) +ᶜ FUNCT_3.one := rfl
  refine ⟨m /ᶜ n, th3 hm_int (INT_1.natural_isInteger (omega_isNatural hn)), ?_, ?_⟩
  · have h := XREAL_1.th68 hna_r hm_r (inv_isReal hnr) (XREAL_0.inv_positive hnr hn_pos) hna_lt_m
    rw [← hm_def, ← XCMPLX_0.def9, ← XCMPLX_0.def9, XCMPLX_0.mul_comm (rC hnr) (rC ha),
      ← XCMPLX_1.th89 (rC ha) (rC hnr) hn_pos.2.symm] at h
    exact h
  · have h := XREAL_1.th68 hm_r hnb_r (inv_isReal hnr) (XREAL_0.inv_positive hnr hn_pos) hm_lt_nb
    rw [← hm_def, ← XCMPLX_0.def9, ← XCMPLX_0.def9, XCMPLX_0.mul_comm (rC hnr) (rC hb),
      ← XCMPLX_1.th89 (rC hb) (rC hnr) hn_pos.2.symm] at h
    exact h

/-- `RAT_1:8`: Every rational `p` equals `m / k` for some integer `m` and `k ∈ NAT` with `k ≠ 0`. -/
theorem th8 {p : TarskiSet.{u}} (hp : isRational p) :
    ∃ m k : TarskiSet.{u}, INT_1.isInteger m ∧ k ∈ NUMBERS.NAT ∧ k ≠ ∅ ∧ p = m /ᶜ k := by
  rcases th2 hp with ⟨m, n, hm, hn, hn0, rfl⟩
  rcases INT_1.th2 hn with ⟨k, hk, hnk | hnk⟩
  · rw [hnk] at hn0 ⊢; exact ⟨m, k, hm, hk, hn0, rfl⟩
  · rw [hnk] at hn0 ⊢
    have hk0 : k ≠ ∅ := by intro h0; rw [h0, neg_zero] at hn0; exact hn0 rfl
    refine ⟨-ᶜ m, k, INT_1.neg_isInteger hm, hk, hk0, ?_⟩
    exact (XCMPLX_1.th192 (rC (int_isReal hm)) (rC (nat_isReal (omega_isNatural hk)))).symm

/-- `RAT_1:9`: Every rational `p` has a representation `p = m / k` with `k ∈ NAT`, `k ≠ 0`,
and `k` minimal among all such representations. -/
theorem th9 {p : TarskiSet.{u}} (hp : isRational p) :
    ∃ m k : TarskiSet.{u}, INT_1.isInteger m ∧ k ∈ NUMBERS.NAT ∧ k ≠ ∅ ∧ p = m /ᶜ k ∧
      ∀ n l : TarskiSet.{u}, INT_1.isInteger n → l ∈ NUMBERS.NAT → l ≠ ∅ → p = n /ᶜ l → k ≤ᵉ l := by
  let P : TarskiSet.{u} → Prop := fun k => k ≠ ∅ ∧ ∃ m : TarskiSet.{u}, INT_1.isInteger m ∧ p = m /ᶜ k
  rcases th8 hp with ⟨m0, k0, hm0, hk0, hk0ne, hp0⟩
  have hEx : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ P k :=
    ⟨k0, omega_isNatural hk0, hk0ne, m0, hm0, hp0⟩
  rcases NAT_1.sch_Min P hEx with ⟨k, hk, ⟨hkne, m, hm, hpmk⟩, hMin⟩
  refine ⟨m, k, hm, nat_mem_omega hk, hkne, hpmk, ?_⟩
  intro n l hn hl hlne hpnl
  exact hMin l (omega_isNatural hl) ⟨hlne, n, hn, hpnl⟩

/-- Existence of `denominator p` for rational `p`. -/
theorem denominator_exists {p : TarskiSet.{u}} (hp : isRational p) :
    ∃ k : TarskiSet.{u}, k ∈ NUMBERS.NAT ∧ k ≠ ∅ ∧
      (∃ m : TarskiSet.{u}, INT_1.isInteger m ∧ p = m /ᶜ k) ∧
      (∀ n l : TarskiSet.{u}, INT_1.isInteger n → l ∈ NUMBERS.NAT → l ≠ ∅ → p = n /ᶜ l → k ≤ᵉ l) := by
  rcases th9 hp with ⟨m, k, hm, hk, hkne, hpmk, hMin⟩
  exact ⟨k, hk, hkne, ⟨m, hm, hpmk⟩, hMin⟩

/-- `RAT_1:def 3`: Canonical denominator `denominator p` of a rational `p` (returns `∅` outside `RAT`). -/
noncomputable def denominator (p : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isRational p then Classical.choose (denominator_exists h) else ∅

/-- `RAT_1:def 3` (type): `denominator p ∈ NAT`. -/
theorem denominator_mem_NAT (p : TarskiSet.{u}) : denominator p ∈ NUMBERS.NAT := by
  unfold denominator
  by_cases h : isRational p
  · rw [dite_eq_left h]; exact (Classical.choose_spec (denominator_exists h)).1
  · rw [dite_eq_right h]; exact NUMBERS.zero_mem_NAT

/-- `RAT_1:def 3` (spec): characterizing properties of `denominator p` for rational `p`. -/
theorem def3_spec {p : TarskiSet.{u}} (hp : isRational p) :
    denominator p ≠ ∅ ∧
      (∃ m : TarskiSet.{u}, INT_1.isInteger m ∧ p = m /ᶜ denominator p) ∧
      (∀ n k : TarskiSet.{u}, INT_1.isInteger n → k ∈ NUMBERS.NAT → k ≠ ∅ →
        p = n /ᶜ k → denominator p ≤ᵉ k) := by
  unfold denominator
  rw [dite_eq_left hp]
  exact (Classical.choose_spec (denominator_exists hp)).2

/-- `RAT_1:def 3` (uniqueness/characterization): `k = denominator p` iff `k` satisfies the spec. -/
theorem def3 {p k : TarskiSet.{u}} (hp : isRational p) (hk : k ∈ NUMBERS.NAT) :
    k = denominator p ↔
      k ≠ ∅ ∧ (∃ m : TarskiSet.{u}, INT_1.isInteger m ∧ p = m /ᶜ k) ∧
      (∀ n l : TarskiSet.{u}, INT_1.isInteger n → l ∈ NUMBERS.NAT → l ≠ ∅ → p = n /ᶜ l → k ≤ᵉ l) := by
  constructor
  · intro heq; rw [heq]; exact def3_spec hp
  · rintro ⟨hkne, ⟨m, hm, hpmk⟩, hMin⟩
    have hs := def3_spec hp
    rcases hs.2.1 with ⟨m', hm', hpm'⟩
    exact le_antisymm_r (nat_isReal (omega_isNatural hk))
      (nat_isReal (omega_isNatural (denominator_mem_NAT p)))
      (hMin m' (denominator p) hm' (denominator_mem_NAT p) hs.1 hpm')
      (hs.2.2 m k hm hk hkne hpmk)

/-- `RAT_1:def 4`: Canonical numerator `numerator p = denominator p * p`. -/
noncomputable def numerator (p : TarskiSet.{u}) : TarskiSet.{u} :=
  denominator p *ᶜ p

/-- `RAT_1:def 4`: definitional equality for `numerator`. -/
theorem def4 (p : TarskiSet.{u}) : numerator p = denominator p *ᶜ p := rfl

/-- `RAT_1:def 4` (type): `numerator p` is an integer for rational `p`. -/
theorem numerator_isInteger {p : TarskiSet.{u}} (hp : isRational p) :
    INT_1.isInteger (numerator p) := by
  have hs := def3_spec hp
  rcases hs.2.1 with ⟨m, hm, hpm⟩
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have heq : numerator p = m := by
    unfold numerator
    have h1 := congrArg (fun z => denominator p *ᶜ z) hpm
    rw [h1, XCMPLX_0.mul_comm (rC hden_r) (rC (div_isReal (int_isReal hm) hden_r)),
      XCMPLX_1.th87 (rC (int_isReal hm)) (rC hden_r) hs.1]
  rw [heq]; exact hm

/-- `RAT_1:10`: `0 < denominator p`. -/
theorem th10 {p : TarskiSet.{u}} (hp : isRational p) :
    (∅ : TarskiSet.{u}) <ᵉ denominator p :=
  ⟨NAT_1.th2 (omega_isNatural (denominator_mem_NAT p)), (def3_spec hp).1.symm⟩

/-- `RAT_1:11`: `1 ≤ denominator p`. -/
theorem th11 {p : TarskiSet.{u}} (hp : isRational p) :
    FUNCT_3.one ≤ᵉ denominator p :=
  INT_1.lm5 (INT_1.natural_isInteger (omega_isNatural (denominator_mem_NAT p))) (th10 hp)

/-- `RAT_1:12`: `0 < (denominator p)"`. -/
theorem th12 {p : TarskiSet.{u}} (hp : isRational p) :
    (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv (denominator p) :=
  XREAL_0.inv_positive (nat_isReal (omega_isNatural (denominator_mem_NAT p))) (th10 hp)

/-- `RAT_1:13`: `(denominator p)" ≤ 1`. -/
theorem th13 {p : TarskiSet.{u}} (hp : isRational p) :
    XCMPLX_0.inv (denominator p) ≤ᵉ FUNCT_3.one := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have h := XREAL_1.th64 one_isReal hden_r (inv_isReal hden_r) (th11 hp) (th12 hp).1
  rw [one_mul (inv_isReal hden_r), (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1] at h
  exact h

/-- `RAT_1:14`: `numerator p = 0 ↔ p = 0`. -/
theorem th14 {p : TarskiSet.{u}} (hp : isRational p) :
    numerator p = ∅ ↔ p = ∅ := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hp_r := rational_isReal hp
  unfold numerator
  constructor
  · intro h0
    rcases XCMPLX_1.th6 (rC hden_r) (rC hp_r) h0 with hd0 | hp0
    · exact absurd hd0 (def3_spec hp).1
    · exact hp0
  · intro hp0
    have h1 := congrArg (fun z => denominator p *ᶜ z) hp0
    rw [h1, mul_zero hden_r]

/-- `RAT_1:15`: `p = numerator p / denominator p ∧ p = numerator p * (denominator p)" ∧ p = (denominator p)" * numerator p`. -/
theorem th15 {p : TarskiSet.{u}} (hp : isRational p) :
    p = numerator p /ᶜ denominator p ∧
      p = numerator p *ᶜ XCMPLX_0.inv (denominator p) ∧
      p = XCMPLX_0.inv (denominator p) *ᶜ numerator p := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hp_r := rational_isReal hp
  have h1 : p = numerator p /ᶜ denominator p := by
    unfold numerator
    rw [XCMPLX_0.mul_comm (rC hden_r) (rC hp_r)]
    exact XCMPLX_1.th89 (rC hp_r) (rC hden_r) (def3_spec hp).1
  refine ⟨h1, ?_, ?_⟩
  · exact h1
  · rw [XCMPLX_0.mul_comm (rC (inv_isReal hden_r)) (rC (int_isReal (numerator_isInteger hp)))]
    exact h1

/-- `RAT_1:16`: If `p ≠ 0`, then `denominator p = numerator p / p`. -/
theorem th16 {p : TarskiSet.{u}} (hp : isRational p) (hp0 : p ≠ ∅) :
    denominator p = numerator p /ᶜ p := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  unfold numerator
  exact XCMPLX_1.th89 (rC hden_r) (rC (rational_isReal hp)) hp0

/-- `RAT_1:17`: If `p` is an integer, then `denominator p = 1 ∧ numerator p = p`. -/
theorem th17 {p : TarskiSet.{u}} (hp : INT_1.isInteger p) :
    denominator p = FUNCT_3.one ∧ numerator p = p := by
  have hpr := integer_isRational hp
  have hle : denominator p ≤ᵉ FUNCT_3.one :=
    (def3_spec hpr).2.2 p FUNCT_3.one hp (nat_mem_omega one_isNatural) zero_ne_one.symm
      (div_one (int_isReal hp)).symm
  have hden1 : denominator p = FUNCT_3.one :=
    le_antisymm_r (nat_isReal (omega_isNatural (denominator_mem_NAT p))) one_isReal hle (th11 hpr)
  refine ⟨hden1, ?_⟩
  unfold numerator; rw [hden1, one_mul (int_isReal hp)]

/-- `RAT_1:18`: If `numerator p = p` or `denominator p = 1`, then `p` is an integer. -/
theorem th18 {p : TarskiSet.{u}} (hp : isRational p)
    (h : numerator p = p ∨ denominator p = FUNCT_3.one) : INT_1.isInteger p := by
  rcases h with hnum | hden
  · rw [← hnum]; exact numerator_isInteger hp
  · have h1 := (th15 hp).1
    rw [hden, div_one (int_isReal (numerator_isInteger hp))] at h1
    rw [h1]; exact numerator_isInteger hp

/-- `RAT_1:19`: `numerator p = p ↔ denominator p = 1`. -/
theorem th19 {p : TarskiSet.{u}} (hp : isRational p) :
    numerator p = p ↔ denominator p = FUNCT_3.one :=
  ⟨fun h => (th17 (th18 hp (Or.inl h))).1, fun h => (th17 (th18 hp (Or.inr h))).2⟩

/-- `RAT_1:20`: If `(numerator p = p ∨ denominator p = 1) ∧ 0 ≤ p`, then `p ∈ NAT`. -/
theorem th20 {p : TarskiSet.{u}} (hp : isRational p)
    (h : numerator p = p ∨ denominator p = FUNCT_3.one) (hge : (∅ : TarskiSet.{u}) ≤ᵉ p) :
    p ∈ NUMBERS.NAT :=
  INT_1.th3 (th18 hp h) hge

/-- `RAT_1:21`: `1 < denominator p ↔ ¬ INT_1.isInteger p`. -/
theorem th21 {p : TarskiSet.{u}} (hp : isRational p) :
    FUNCT_3.one <ᵉ denominator p ↔ ¬ INT_1.isInteger p := by
  constructor
  · intro hlt hi; exact hlt.2 (th17 hi).1.symm
  · intro hni
    exact ⟨th11 hp, fun heq => hni (th18 hp (Or.inr heq.symm))⟩

/-- `RAT_1:Lm7`: `1" = 1`. -/
theorem lm7 : XCMPLX_0.inv (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one := inv_one

/-- `RAT_1:22`: `(denominator p)" < 1 ↔ ¬ INT_1.isInteger p`. -/
theorem th22 {p : TarskiSet.{u}} (hp : isRational p) :
    XCMPLX_0.inv (denominator p) <ᵉ FUNCT_3.one ↔ ¬ INT_1.isInteger p := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  constructor
  · intro hlt hi
    rw [(th17 hi).1, inv_one] at hlt
    exact hlt.2 rfl
  · intro hni
    have hgt : FUNCT_3.one <ᵉ denominator p := (th21 hp).mpr hni
    have h := XREAL_1.th68 one_isReal hden_r (inv_isReal hden_r) (th12 hp) hgt
    rw [one_mul (inv_isReal hden_r), (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1] at h
    exact h

/-- `RAT_1:23`: `numerator p = denominator p ↔ p = 1`. -/
theorem th23 {p : TarskiSet.{u}} (hp : isRational p) :
    numerator p = denominator p ↔ p = FUNCT_3.one := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  constructor
  · intro heq
    rw [(th15 hp).1, heq, XCMPLX_1.th60 (rC hden_r) (def3_spec hp).1]
  · intro rfl
    unfold numerator; exact mul_one hden_r

/-- `RAT_1:24`: `numerator p = -denominator p ↔ p = -1`. -/
theorem th24 {p : TarskiSet.{u}} (hp : isRational p) :
    numerator p = -ᶜ denominator p ↔ p = -ᶜ FUNCT_3.one := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  constructor
  · intro heq
    rw [(th15 hp).1, heq, ← XCMPLX_1.th187 (rC hden_r) (rC hden_r),
      XCMPLX_1.th60 (rC hden_r) (def3_spec hp).1]
  · intro rfl
    unfold numerator
    rw [← XCMPLX_1.th175 (rC hden_r) (rC one_isReal), XCMPLX_1.th174 (rC hden_r) (rC one_isReal),
      mul_one hden_r]

/-- `RAT_1:25`: `-numerator p = denominator p ↔ p = -1`. -/
theorem th25 {p : TarskiSet.{u}} (hp : isRational p) :
    -ᶜ numerator p = denominator p ↔ p = -ᶜ FUNCT_3.one := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  rw [← th24 hp]
  constructor
  · intro h; rw [← h, neg_neg hnum_r]
  · intro h; rw [h, neg_neg hden_r]

/-! ## Divisibility of representations, order, negation, and reciprocal (`Th26`–`Th45`) -/

/-- `RAT_1:26`: If `m ≠ 0`, then `p = (numerator p * m) / (denominator p * m)`. -/
theorem th26 {p m : TarskiSet.{u}} (hp : isRational p) (hm : INT_1.isInteger m) (hm0 : m ≠ ∅) :
    p = (numerator p *ᶜ m) /ᶜ (denominator p *ᶜ m) := by
  have hnum_r := int_isReal (numerator_isInteger hp)
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hm_r := int_isReal hm
  rw [← XCMPLX_1.th91 (rC hnum_r) (rC hden_r) (rC hm_r) hm0]
  exact (th15 hp).1

/-- `RAT_1:27`: If `k ∈ NAT`, `k ≠ 0`, and `p = m / k`, then there exists `l ∈ NAT`
with `m = numerator p * l ∧ k = denominator p * l`. -/
theorem th27 {p m k : TarskiSet.{u}} (hp : isRational p) (hm : INT_1.isInteger m)
    (hk : k ∈ NUMBERS.NAT) (hk0 : k ≠ ∅) (hpmk : p = m /ᶜ k) :
    ∃ l : TarskiSet.{u}, l ∈ NUMBERS.NAT ∧ m = numerator p *ᶜ l ∧ k = denominator p *ᶜ l := by
  have hnum_i := numerator_isInteger hp
  have hden_n := denominator_mem_NAT p
  have hden_i := INT_1.natural_isInteger (omega_isNatural hden_n)
  have hnum_r := int_isReal hnum_i
  have hden_r := nat_isReal (omega_isNatural hden_n)
  have hm_r := int_isReal hm
  have hk_r := nat_isReal (omega_isNatural hk)
  have hk_i := INT_1.natural_isInteger (omega_isNatural hk)
  have hden_pos : (∅ : TarskiSet.{u}) <ᵉ denominator p := th10 hp
  have hq_i := INT_1.intDiv_isInteger k (denominator p)
  have hr_i := INT_1.intMod_isInteger hk_i hden_i
  have hq_r := int_isReal hq_i
  have hr_r := int_isReal hr_i
  have hdiv_eq : k = (INT_1.intDiv k (denominator p) *ᶜ denominator p) +ᶜ INT_1.intMod k (denominator p) :=
    INT_1.th59 hk_i hden_i (def3_spec hp).1
  have hr_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod k (denominator p) :=
    INT_1.th57 hk_i hden_i hden_pos.1
  have hr_lt : INT_1.intMod k (denominator p) <ᵉ denominator p :=
    INT_1.th58 hk_i hden_i hden_pos
  have hr_zero : INT_1.intMod k (denominator p) = ∅ := by
    apply Classical.byContradiction
    intro hr_ne
    have hrem_nat : INT_1.intMod k (denominator p) ∈ NUMBERS.NAT := INT_1.th3 hr_i hr_ge0
    have hcross : m *ᶜ denominator p = numerator p *ᶜ k := by
      have h1 : p *ᶜ k = m := by
        rw [hpmk]; exact XCMPLX_1.th87 (rC hm_r) (rC hk_r) hk0
      have h2 : p *ᶜ denominator p = numerator p := by
        unfold numerator; exact XCMPLX_0.mul_comm (rC (rational_isReal hp)) (rC hden_r)
      rw [← h1, ← h2,
        ← XCMPLX_1.th4 (rC (rational_isReal hp)) (rC hk_r) (rC hden_r),
        XCMPLX_0.mul_comm (rC hk_r) (rC hden_r),
        XCMPLX_1.th4 (rC (rational_isReal hp)) (rC hden_r) (rC hk_r)]
    have hrem_num : (m -ᶜ (INT_1.intDiv k (denominator p) *ᶜ numerator p)) =
        p *ᶜ INT_1.intMod k (denominator p) := by
      have h1 : p *ᶜ k = m := by rw [hpmk]; exact XCMPLX_1.th87 (rC hm_r) (rC hk_r) hk0
      have h2 : p *ᶜ ((INT_1.intDiv k (denominator p) *ᶜ denominator p) +ᶜ INT_1.intMod k (denominator p)) = m := by
        rw [← hdiv_eq]; exact h1
      rw [XCMPLX_1.th8 (rC (rational_isReal hp)) (rC (mul_isReal hq_r hden_r)) (rC hr_r)] at h2
      have h3 : p *ᶜ (INT_1.intDiv k (denominator p) *ᶜ denominator p) =
          INT_1.intDiv k (denominator p) *ᶜ numerator p := by
        unfold numerator
        rw [XCMPLX_0.mul_comm (rC (rational_isReal hp)) (rC (mul_isReal hq_r hden_r)),
          ← XCMPLX_1.th4 (rC hq_r) (rC hden_r) (rC (rational_isReal hp))]
      rw [h3] at h2
      have h4 : (m -ᶜ (INT_1.intDiv k (denominator p) *ᶜ numerator p)) +ᶜ
          (INT_1.intDiv k (denominator p) *ᶜ numerator p) =
          (p *ᶜ INT_1.intMod k (denominator p)) +ᶜ (INT_1.intDiv k (denominator p) *ᶜ numerator p) := by
        rw [sub_add_cancel hm_r (mul_isReal hq_r hnum_r),
          XCMPLX_0.add_comm (rC (mul_isReal (rational_isReal hp) hr_r)) (rC (mul_isReal hq_r hnum_r)),
          h2]
      exact XCMPLX_1.th2 (rC (sub_isReal hm_r (mul_isReal hq_r hnum_r)))
        (rC (mul_isReal (rational_isReal hp) hr_r)) (rC (mul_isReal hq_r hnum_r)) h4
    have hp_rem : p = (m -ᶜ (INT_1.intDiv k (denominator p) *ᶜ numerator p)) /ᶜ INT_1.intMod k (denominator p) := by
      rw [hrem_num]
      exact XCMPLX_1.th89 (rC (rational_isReal hp)) (rC hr_r) hr_ne
    have hmin := (def3_spec hp).2.2
      (m -ᶜ (INT_1.intDiv k (denominator p) *ᶜ numerator p))
      (INT_1.intMod k (denominator p))
      (INT_1.sub_isInteger hm (INT_1.mul_isInteger hq_i hnum_i))
      hrem_nat hr_ne hp_rem
    exact hr_lt.2 (le_antisymm_r hr_r hden_r hr_lt.1 hmin)
  have hq_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intDiv k (denominator p) :=
    INT_1.th55 (omega_isNatural hk) (omega_isNatural hden_n)
  have hq_nat : INT_1.intDiv k (denominator p) ∈ NUMBERS.NAT := INT_1.th3 hq_i hq_ge0
  let q := INT_1.intDiv k (denominator p)
  have hq_def : q = INT_1.intDiv k (denominator p) := rfl
  have hk_eq : k = denominator p *ᶜ q := by
    have h1 := hdiv_eq
    rw [hr_zero, add_zero (mul_isReal hq_r hden_r), XCMPLX_0.mul_comm (rC hq_r) (rC hden_r)] at h1
    exact h1
  have hm_eq : m = numerator p *ᶜ q := by
    have h1 : m = p *ᶜ k := by rw [hpmk, XCMPLX_1.th87 (rC hm_r) (rC hk_r) hk0]
    have h2 : p *ᶜ k = p *ᶜ (denominator p *ᶜ q) := congrArg (fun z => p *ᶜ z) hk_eq
    rw [h1, h2, XCMPLX_1.th4 (rC (rational_isReal hp)) (rC hden_r) (rC hq_r)]
    unfold numerator
    rw [XCMPLX_0.mul_comm (rC (rational_isReal hp)) (rC hden_r)]
  exact ⟨INT_1.intDiv k (denominator p), hq_nat, hm_eq, hk_eq⟩

/-- `RAT_1:28`: If `p = m / n` with integers `m, n` and `n ≠ 0`, then there exists an
integer `m1` with `m = numerator p * m1 ∧ n = denominator p * m1`. -/
theorem th28 {p m n : TarskiSet.{u}} (hp : isRational p) (hm : INT_1.isInteger m)
    (hn : INT_1.isInteger n) (hn0 : n ≠ ∅) (hpmn : p = m /ᶜ n) :
    ∃ m1 : TarskiSet.{u}, INT_1.isInteger m1 ∧ m = numerator p *ᶜ m1 ∧ n = denominator p *ᶜ m1 := by
  have hnum_r := int_isReal (numerator_isInteger hp)
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  rcases INT_1.th2 hn with ⟨k, hk, hnk | hnk⟩
  · rw [hnk] at hn0 hpmn ⊢
    rcases th27 hp hm hk hn0 hpmn with ⟨l, hl, hm_eq, hk_eq⟩
    exact ⟨l, INT_1.natural_isInteger (omega_isNatural hl), hm_eq, hk_eq⟩
  · rw [hnk] at hn0 hpmn ⊢
    have hk0 : k ≠ ∅ := by intro h0; rw [h0, neg_zero] at hn0; exact hn0 rfl
    have hkr := nat_isReal (omega_isNatural hk)
    have hpmk : p = (-ᶜ m) /ᶜ k := by
      rw [hpmn, XCMPLX_1.th192 (rC (int_isReal hm)) (rC hkr)]
    rcases th27 hp (INT_1.neg_isInteger hm) hk hk0 hpmk with ⟨l, hl, hnm_eq, hk_eq⟩
    have hlr := nat_isReal (omega_isNatural hl)
    refine ⟨-ᶜ l, INT_1.neg_isInteger (INT_1.natural_isInteger (omega_isNatural hl)), ?_, ?_⟩
    · rw [← XCMPLX_1.th175 (rC hnum_r) (rC hlr), XCMPLX_1.th174 (rC hnum_r) (rC hlr),
        ← hnm_eq, neg_neg (int_isReal hm)]
    · rw [← XCMPLX_1.th175 (rC hden_r) (rC hlr), XCMPLX_1.th174 (rC hden_r) (rC hlr), ← hk_eq]

/-- `RAT_1:29`: `numerator p` and `denominator p` have no common factor `l > 1`. -/
theorem th29 {p : TarskiSet.{u}} (hp : isRational p) :
    ¬ ∃ l : TarskiSet.{u}, l ∈ NUMBERS.NAT ∧ FUNCT_3.one <ᵉ l ∧
      ∃ m k : TarskiSet.{u}, INT_1.isInteger m ∧ k ∈ NUMBERS.NAT ∧
        numerator p = m *ᶜ l ∧ denominator p = k *ᶜ l := by
  rintro ⟨l, hl, hl1, m, k, hm, hk, hnum_eq, hden_eq⟩
  have hlr := nat_isReal (omega_isNatural hl)
  have hkr := nat_isReal (omega_isNatural hk)
  have hmr := int_isReal hm
  have hl_pos : (∅ : TarskiSet.{u}) <ᵉ l := lt_trans_r zero_isReal one_isReal hlr zero_lt_one hl1
  have hk0 : k ≠ ∅ := by
    intro h0; rw [h0, zero_mul hlr] at hden_eq; exact (def3_spec hp).1 hden_eq
  have hk_pos : (∅ : TarskiSet.{u}) <ᵉ k := ⟨NAT_1.th2 (omega_isNatural hk), hk0.symm⟩
  have hpmk : p = m /ᶜ k := by
    have h1 := (th15 hp).1
    rw [hnum_eq, hden_eq, ← XCMPLX_1.th91 (rC hmr) (rC hkr) (rC hlr) hl_pos.2.symm] at h1
    exact h1
  have hden_le_k : denominator p ≤ᵉ k := (def3_spec hp).2.2 m k hm hk hk0 hpmk
  have hk_lt_den : k <ᵉ denominator p := by
    have h := XREAL_1.th68 one_isReal hlr hkr hk_pos hl1
    rw [one_mul hkr, XCMPLX_0.mul_comm (rC hlr) (rC hkr), ← hden_eq] at h
    exact h
  exact hk_lt_den.2 (le_antisymm_r hkr (nat_isReal (omega_isNatural (denominator_mem_NAT p))) hk_lt_den.1 hden_le_k)

/-- `RAT_1:30`: If `p = m / k` with `k ∈ NAT`, `k ≠ 0`, and `m, k` share no common factor `l > 1`,
then `k = denominator p ∧ m = numerator p`. -/
theorem th30 {p m k : TarskiSet.{u}} (hp : isRational p) (hm : INT_1.isInteger m)
    (hk : k ∈ NUMBERS.NAT) (hk0 : k ≠ ∅) (hpmk : p = m /ᶜ k)
    (hcop : ¬ ∃ l : TarskiSet.{u}, l ∈ NUMBERS.NAT ∧ FUNCT_3.one <ᵉ l ∧
      ∃ m1 k1 : TarskiSet.{u}, INT_1.isInteger m1 ∧ k1 ∈ NUMBERS.NAT ∧
        m = m1 *ᶜ l ∧ k = k1 *ᶜ l) :
    k = denominator p ∧ m = numerator p := by
  rcases th27 hp hm hk hk0 hpmk with ⟨l, hl, hm_eq, hk_eq⟩
  have hlr := nat_isReal (omega_isNatural hl)
  have hl0 : l ≠ ∅ := by
    intro h0; rw [h0, mul_zero (nat_isReal (omega_isNatural (denominator_mem_NAT p)))] at hk_eq
    exact hk0 hk_eq
  have hl_ge1 : FUNCT_3.one ≤ᵉ l :=
    INT_1.lm5 (INT_1.natural_isInteger (omega_isNatural hl)) ⟨NAT_1.th2 (omega_isNatural hl), hl0.symm⟩
  have hl_eq1 : l = FUNCT_3.one := by
    apply Classical.byContradiction
    intro hne
    exact hcop ⟨l, hl, ⟨hl_ge1, fun h => hne h.symm⟩, numerator p, denominator p,
      numerator_isInteger hp, denominator_mem_NAT p, hm_eq, hk_eq⟩
  rw [hl_eq1, mul_one (nat_isReal (omega_isNatural (denominator_mem_NAT p)))] at hk_eq
  rw [hl_eq1, mul_one (int_isReal (numerator_isInteger hp))] at hm_eq
  exact ⟨hk_eq, hm_eq⟩

/-- `RAT_1:31`: `p < -1 ↔ numerator p < -denominator p`. -/
theorem th31 {p : TarskiSet.{u}} (hp : isRational p) :
    p <ᵉ -ᶜ FUNCT_3.one ↔ numerator p <ᵉ -ᶜ denominator p := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  have hden_pos := th10 hp
  have hinv_pos := th12 hp
  constructor
  · intro hlt
    have h := XREAL_1.th68 hpr (neg_isReal one_isReal) hden_r hden_pos hlt
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r),
      XCMPLX_1.th174 (rC one_isReal) (rC hden_r), one_mul hden_r] at h
    exact h
  · intro hlt
    have h := XREAL_1.th68 hnum_r (neg_isReal hden_r) (inv_isReal hden_r) hinv_pos hlt
    rw [← (th15 hp).2.1, XCMPLX_1.th174 (rC hden_r) (rC (inv_isReal hden_r)),
      (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1] at h
    exact h

/-- `RAT_1:32`: `p ≤ -1 ↔ numerator p ≤ -denominator p`. -/
theorem th32 {p : TarskiSet.{u}} (hp : isRational p) :
    p ≤ᵉ -ᶜ FUNCT_3.one ↔ numerator p ≤ᵉ -ᶜ denominator p := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hle
    have h := XREAL_1.th64 hpr (neg_isReal one_isReal) hden_r hle (th10 hp).1
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r),
      XCMPLX_1.th174 (rC one_isReal) (rC hden_r), one_mul hden_r] at h
    exact h
  · intro hle
    have h := XREAL_1.th64 hnum_r (neg_isReal hden_r) (inv_isReal hden_r) hle (th12 hp).1
    rw [← (th15 hp).2.1, XCMPLX_1.th174 (rC hden_r) (rC (inv_isReal hden_r)),
      (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1] at h
    exact h

/-- `RAT_1:33`: `p < -1 ↔ denominator p < -numerator p`. -/
theorem th33 {p : TarskiSet.{u}} (hp : isRational p) :
    p <ᵉ -ᶜ FUNCT_3.one ↔ denominator p <ᵉ -ᶜ numerator p := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  rw [th31 hp]
  constructor
  · intro hlt
    have hle := (XREAL_1.th24 hnum_r (neg_isReal hden_r)).mp hlt.1
    rw [neg_neg hden_r] at hle
    exact ⟨hle, fun heq => hlt.2 (by rw [heq, neg_neg hnum_r])⟩
  · intro hlt
    have hle := (XREAL_1.th24 hden_r (neg_isReal hnum_r)).mp hlt.1
    rw [neg_neg hnum_r] at hle
    exact ⟨hle, fun heq => hlt.2 (by rw [heq, neg_neg hden_r])⟩

/-- `RAT_1:34`: `p ≤ -1 ↔ denominator p ≤ -numerator p`. -/
theorem th34 {p : TarskiSet.{u}} (hp : isRational p) :
    p ≤ᵉ -ᶜ FUNCT_3.one ↔ denominator p ≤ᵉ -ᶜ numerator p := by
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  rw [th32 hp]
  have h := XREAL_1.th24 hnum_r (neg_isReal hden_r)
  rwa [neg_neg hden_r] at h

/-- `RAT_1:35`: `p < 1 ↔ numerator p < denominator p`. -/
theorem th35 {p : TarskiSet.{u}} (hp : isRational p) :
    p <ᵉ FUNCT_3.one ↔ numerator p <ᵉ denominator p := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hlt
    have h := XREAL_1.th68 hpr one_isReal hden_r (th10 hp) hlt
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r), one_mul hden_r] at h
    exact h
  · intro hlt
    have h := XREAL_1.th68 hnum_r hden_r (inv_isReal hden_r) (th12 hp) hlt
    rw [← (th15 hp).2.1, (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1] at h
    exact h

/-- `RAT_1:36`: `p ≤ 1 ↔ numerator p ≤ denominator p`. -/
theorem th36 {p : TarskiSet.{u}} (hp : isRational p) :
    p ≤ᵉ FUNCT_3.one ↔ numerator p ≤ᵉ denominator p := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hle
    have h := XREAL_1.th64 hpr one_isReal hden_r hle (th10 hp).1
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r), one_mul hden_r] at h
    exact h
  · intro hle
    have h := XREAL_1.th64 hnum_r hden_r (inv_isReal hden_r) hle (th12 hp).1
    rw [← (th15 hp).2.1, (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1] at h
    exact h

/-- `RAT_1:37`: `p < 0 ↔ numerator p < 0`. -/
theorem th37 {p : TarskiSet.{u}} (hp : isRational p) :
    p <ᵉ ∅ ↔ numerator p <ᵉ ∅ := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hlt
    have h := XREAL_1.th68 hpr zero_isReal hden_r (th10 hp) hlt
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r), zero_mul hden_r] at h
    exact h
  · intro hlt
    have h := XREAL_1.th68 hnum_r zero_isReal (inv_isReal hden_r) (th12 hp) hlt
    rw [← (th15 hp).2.1, zero_mul (inv_isReal hden_r)] at h
    exact h

/-- `RAT_1:38`: `p ≤ 0 ↔ numerator p ≤ 0`. -/
theorem th38 {p : TarskiSet.{u}} (hp : isRational p) :
    p ≤ᵉ ∅ ↔ numerator p ≤ᵉ ∅ := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hle
    have h := XREAL_1.th64 hpr zero_isReal hden_r hle (th10 hp).1
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r), zero_mul hden_r] at h
    exact h
  · intro hle
    have h := XREAL_1.th64 hnum_r zero_isReal (inv_isReal hden_r) hle (th12 hp).1
    rw [← (th15 hp).2.1, zero_mul (inv_isReal hden_r)] at h
    exact h

/-- `RAT_1:39`: For real `a` and rational `p`, `a < p ↔ a * denominator p < numerator p`. -/
theorem th39 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : isRational p) :
    a <ᵉ p ↔ a *ᶜ denominator p <ᵉ numerator p := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hlt
    have h := XREAL_1.th68 ha hpr hden_r (th10 hp) hlt
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r)] at h
    exact h
  · intro hlt
    have h := XREAL_1.th68 (mul_isReal ha hden_r) hnum_r (inv_isReal hden_r) (th12 hp) hlt
    rw [← (th15 hp).2.1, ← XCMPLX_1.th4 (rC ha) (rC hden_r) (rC (inv_isReal hden_r)),
      (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1, mul_one ha] at h
    exact h

/-- `RAT_1:40`: For real `a` and rational `p`, `a ≤ p ↔ a * denominator p ≤ numerator p`. -/
theorem th40 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : isRational p) :
    a ≤ᵉ p ↔ a *ᶜ denominator p ≤ᵉ numerator p := by
  have hpr := rational_isReal hp
  have hden_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hnum_r := int_isReal (numerator_isInteger hp)
  constructor
  · intro hle
    have h := XREAL_1.th64 ha hpr hden_r hle (th10 hp).1
    rw [XCMPLX_0.mul_comm (rC hpr) (rC hden_r)] at h
    exact h
  · intro hle
    have h := XREAL_1.th64 (mul_isReal ha hden_r) hnum_r (inv_isReal hden_r) hle (th12 hp).1
    rw [← (th15 hp).2.1, ← XCMPLX_1.th4 (rC ha) (rC hden_r) (rC (inv_isReal hden_r)),
      (XCMPLX_0.def7 (rC hden_r)).1 (def3_spec hp).1, mul_one ha] at h
    exact h

/-- `RAT_1:41`: If `denominator p = denominator q` and `numerator p = numerator q`, then `p = q`. -/
theorem th41 {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q)
    (hden : denominator p = denominator q) (hnum : numerator p = numerator q) : p = q := by
  rw [(th15 hp).1, (th15 hq).1, hden, hnum]

/-- `RAT_1:42`: `p < q ↔ numerator p * denominator q < numerator q * denominator p`. -/
theorem th42 {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    p <ᵉ q ↔ numerator p *ᶜ denominator q <ᵉ numerator q *ᶜ denominator p := by
  have hpr := rational_isReal hp
  have hdenp_r := nat_isReal (omega_isNatural (denominator_mem_NAT p))
  have hdenq_r := nat_isReal (omega_isNatural (denominator_mem_NAT q))
  have hnump_r := int_isReal (numerator_isInteger hp)
  have hnumq_r := int_isReal (numerator_isInteger hq)
  rw [th39 hpr hq]
  constructor
  · intro hlt
    have h := XREAL_1.th68 (mul_isReal hpr hdenq_r) hnumq_r hdenp_r (th10 hp) hlt
    have heq : (p *ᶜ denominator q) *ᶜ denominator p = numerator p *ᶜ denominator q := by
      unfold numerator
      rw [← XCMPLX_1.th4 (rC hpr) (rC hdenq_r) (rC hdenp_r),
        XCMPLX_0.mul_comm (rC hdenq_r) (rC hdenp_r),
        XCMPLX_1.th4 (rC hpr) (rC hdenp_r) (rC hdenq_r),
        XCMPLX_0.mul_comm (rC hpr) (rC hdenp_r)]
    rwa [heq] at h
  · intro hlt
    have h := XREAL_1.th68 (mul_isReal hnump_r hdenq_r) (mul_isReal hnumq_r hdenp_r)
      (inv_isReal hdenp_r) (th12 hp) hlt
    have heq1 : (numerator p *ᶜ denominator q) *ᶜ XCMPLX_0.inv (denominator p) = p *ᶜ denominator q := by
      rw [← XCMPLX_1.th4 (rC hnump_r) (rC hdenq_r) (rC (inv_isReal hdenp_r)),
        XCMPLX_0.mul_comm (rC hdenq_r) (rC (inv_isReal hdenp_r)),
        XCMPLX_1.th4 (rC hnump_r) (rC (inv_isReal hdenp_r)) (rC hdenq_r),
        ← (th15 hp).2.1]
    have heq2 : (numerator q *ᶜ denominator p) *ᶜ XCMPLX_0.inv (denominator p) = numerator q := by
      rw [← XCMPLX_1.th4 (rC hnumq_r) (rC hdenp_r) (rC (inv_isReal hdenp_r)),
        (XCMPLX_0.def7 (rC hdenp_r)).1 (def3_spec hp).1, mul_one hnumq_r]
    rwa [heq1, heq2] at h

/-- `RAT_1:43`: `denominator (-p) = denominator p ∧ numerator (-p) = -numerator p`. -/
theorem th43 {p : TarskiSet.{u}} (hp : isRational p) :
    denominator (-ᶜ p) = denominator p ∧ numerator (-ᶜ p) = -ᶜ numerator p := by
  have hnp := neg_isRational hp
  have hnum_i := numerator_isInteger hp
  have hden_n := denominator_mem_NAT p
  have hnum_r := int_isReal hnum_i
  have hden_r := nat_isReal (omega_isNatural hden_n)
  have hnp_eq : -ᶜ p = (-ᶜ numerator p) /ᶜ denominator p := by
    rw [← XCMPLX_1.th187 (rC hnum_r) (rC hden_r), ← (th15 hp).1]
  have hcop : ¬ ∃ l : TarskiSet.{u}, l ∈ NUMBERS.NAT ∧ FUNCT_3.one <ᵉ l ∧
      ∃ m1 k1 : TarskiSet.{u}, INT_1.isInteger m1 ∧ k1 ∈ NUMBERS.NAT ∧
        (-ᶜ numerator p) = m1 *ᶜ l ∧ denominator p = k1 *ᶜ l := by
    rintro ⟨l, hl, hl1, m1, k1, hm1, hk1, hnm1, hdk1⟩
    have hm1_r := int_isReal hm1
    have hlr := nat_isReal (omega_isNatural hl)
    have hnum_eq : numerator p = (-ᶜ m1) *ᶜ l := by
      rw [XCMPLX_1.th174 (rC hm1_r) (rC hlr), ← hnm1, neg_neg hnum_r]
    exact th29 hp ⟨l, hl, hl1, -ᶜ m1, k1, INT_1.neg_isInteger hm1, hk1, hnum_eq, hdk1⟩
  have ⟨hd, hn⟩ := th30 hnp (INT_1.neg_isInteger hnum_i) hden_n (def3_spec hp).1 hnp_eq hcop
  exact ⟨hd.symm, hn.symm⟩

/-- `RAT_1:44`: `0 < p ∧ q = 1 / p ↔ numerator q = denominator p ∧ denominator q = numerator p`. -/
theorem th44 {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    ((∅ : TarskiSet.{u}) <ᵉ p ∧ q = FUNCT_3.one /ᶜ p) ↔
      (numerator q = denominator p ∧ denominator q = numerator p) := by
  have hnump_i := numerator_isInteger hp
  have hdenp_n := denominator_mem_NAT p
  have hnump_r := int_isReal hnump_i
  have hdenp_r := nat_isReal (omega_isNatural hdenp_n)
  constructor
  · rintro ⟨hp_pos, hq_eq⟩
    have hnump_pos : (∅ : TarskiSet.{u}) <ᵉ numerator p := by
      have h := (th39 zero_isReal hp).mp hp_pos
      rwa [zero_mul hdenp_r] at h
    have hnump_nat : numerator p ∈ NUMBERS.NAT := INT_1.th3 hnump_i hnump_pos.1
    have hq_frac : q = denominator p /ᶜ numerator p := by
      have h1 := congrArg (fun z => FUNCT_3.one /ᶜ z) (th15 hp).1
      rw [hq_eq, h1, XCMPLX_1.th77 (rC one_isReal) (rC hnump_r) (rC hdenp_r), one_mul hdenp_r]
    have hcop : ¬ ∃ l : TarskiSet.{u}, l ∈ NUMBERS.NAT ∧ FUNCT_3.one <ᵉ l ∧
        ∃ m1 k1 : TarskiSet.{u}, INT_1.isInteger m1 ∧ k1 ∈ NUMBERS.NAT ∧
          denominator p = m1 *ᶜ l ∧ numerator p = k1 *ᶜ l := by
      rintro ⟨l, hl, hl1, m1, k1, hm1, hk1, hdm1, hnk1⟩
      have hlr := nat_isReal (omega_isNatural hl)
      have hm1_r := int_isReal hm1
      have hl_pos : (∅ : TarskiSet.{u}) <ᵉ l := lt_trans_r zero_isReal one_isReal hlr zero_lt_one hl1
      have hm1_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ m1 := by
        apply Classical.byContradiction
        intro hnot
        rcases le_total_r zero_isReal hm1_r with hle | hge
        · exact hnot hle
        · have hm1_lt : m1 <ᵉ ∅ := ⟨hge, fun h0 => hnot (h0.symm ▸ le_refl_r zero_isReal)⟩
          have hprod : m1 *ᶜ l <ᵉ ∅ := by
            rw [XCMPLX_0.mul_comm (rC hm1_r) (rC hlr)]
            exact XREAL_1.th132 hlr hm1_r hl_pos hm1_lt
          rw [← hdm1] at hprod
          exact (lt_trans_r zero_isReal hdenp_r zero_isReal (th10 hp) hprod).2 rfl
      exact th29 hp ⟨l, hl, hl1, k1, m1, INT_1.natural_isInteger (omega_isNatural hk1),
        INT_1.th3 hm1 hm1_ge0, hnk1, hdm1⟩
    have ⟨hd, hn⟩ := th30 hq (INT_1.natural_isInteger (omega_isNatural hdenp_n)) hnump_nat
      hnump_pos.2.symm hq_frac hcop
    exact ⟨hn.symm, hd.symm⟩
  · rintro ⟨hnumq, hdenq⟩
    have hnump_pos : (∅ : TarskiSet.{u}) <ᵉ numerator p := hdenq ▸ th10 hq
    have hp_pos : (∅ : TarskiSet.{u}) <ᵉ p := by
      have h := (th39 zero_isReal hp).mpr (by rw [zero_mul hdenp_r]; exact hnump_pos)
      exact h
    refine ⟨hp_pos, ?_⟩
    rw [(th15 hq).1, hnumq, hdenq, ← one_mul hdenp_r,
      ← XCMPLX_1.th77 (rC one_isReal) (rC hnump_r) (rC hdenp_r), ← (th15 hp).1]

/-- `RAT_1:45`: `p < 0 ∧ q = 1 / p ↔ numerator q = -denominator p ∧ denominator q = -numerator p`. -/
theorem th45 {p q : TarskiSet.{u}} (hp : isRational p) (hq : isRational q) :
    (p <ᵉ ∅ ∧ q = FUNCT_3.one /ᶜ p) ↔
      (numerator q = -ᶜ denominator p ∧ denominator q = -ᶜ numerator p) := by
  have hpr := rational_isReal hp
  have hqr := rational_isReal hq
  have hnp := neg_isRational hp
  have hnq := neg_isRational hq
  have h1 := th44 hnp hnq
  have ⟨hd_np, hn_np⟩ := th43 hp
  have ⟨hd_nq, hn_nq⟩ := th43 hq
  rw [hd_np, hn_np, hd_nq, hn_nq] at h1
  have hlhs : (p <ᵉ ∅ ∧ q = FUNCT_3.one /ᶜ p) ↔ ((∅ : TarskiSet.{u}) <ᵉ -ᶜ p ∧ -ᶜ q = FUNCT_3.one /ᶜ (-ᶜ p)) := by
    rw [XREAL_1.th58 hpr, XCMPLX_1.th188 (rC one_isReal) (rC hpr)]
    constructor
    · rintro ⟨h, hqeq⟩; exact ⟨h, congrArg XCMPLX_0.neg hqeq⟩
    · rintro ⟨h, hnqeq⟩
      refine ⟨h, ?_⟩
      have h2 := congrArg XCMPLX_0.neg hnqeq
      rwa [neg_neg hqr, neg_neg (div_isReal one_isReal hpr)] at h2
  have hrhs : (-ᶜ numerator q = denominator p ∧ denominator q = -ᶜ numerator p) ↔
      (numerator q = -ᶜ denominator p ∧ denominator q = -ᶜ numerator p) := by
    constructor
    · rintro ⟨a, b⟩; exact ⟨by rw [← a, neg_neg (int_isReal (numerator_isInteger hq))], b⟩
    · rintro ⟨a, b⟩; exact ⟨by rw [a, neg_neg (nat_isReal (omega_isNatural (denominator_mem_NAT p)))], b⟩
  exact hlhs.trans (h1.trans hrhs)

end RAT_1
