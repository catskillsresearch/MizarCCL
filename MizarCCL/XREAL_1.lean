/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/xreal_1.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FUNCT_4
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1

/-!
# Real Numbers - Basic Theorems

1–1 Lean rendering of Mizar article `XREAL_1`
(`vendor/mml/xreal_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 52 in `mizarccl_translation_order.yaml`).

Covers:
- All 38 local lemmas (`lm1`–`lm38`);
- All 237 theorems (`th1`–`th237`, zero canceled slots) establishing the
  ordered-field inequality calculus on `NUMBERS.REAL`, density and
  limit-bound theorems on `NUMBERS.ExtREAL` (`th227`–`th229`), and
  basic identities/inequalities for truncated real difference `-'`
  (`th232`–`th237`);
- The registration `cluster -> ext-real for Element of REAL`.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace XREAL_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infix:50 " ≤ᵖ " => ARYTM_2.le
local infixl:65 " -' " => XREAL_0.subPlus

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

private theorem zero_lt_three : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.three := by
  rw [three_eq]; exact XREAL_0.lm14 two_isReal one_isReal zero_lt_two.1 zero_lt_one

private theorem zero_lt_four : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.four := by
  rw [four_eq]; exact XREAL_0.lm14 three_isReal one_isReal zero_lt_three.1 zero_lt_one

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

private theorem lt_asymm {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : ¬ (b <ᵉ a) := fun h' =>
  h.2 (le_antisymm ha hb h.1 h'.1)

private theorem lt_irrefl {a : TarskiSet.{u}} (h : a <ᵉ a) : False := h.2 rfl

private theorem ext_not_le_iff_lt {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : ¬ (a ≤ᵉ b) ↔ b <ᵉ a := by
  constructor
  · intro h
    rcases XXREAL_0.le_connected ha hb with hab | hba
    · exact (h hab).elim
    · exact ⟨hba, fun heq => h (heq ▸ XXREAL_0.le_refl hb)⟩
  · intro hba hab
    exact hba.2 (XXREAL_0.th1 hb ha hba.1 hab)

private theorem ext_not_lt_iff_le {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) : ¬ (a <ᵉ b) ↔ b ≤ᵉ a := by
  constructor
  · intro h
    rcases XXREAL_0.le_connected ha hb with hab | hba
    · by_cases heq : a = b
      · rw [heq]; exact XXREAL_0.le_refl hb
      · exact (h ⟨hab, heq⟩).elim
    · exact hba
  · intro hba hab
    exact hab.2 (XXREAL_0.th1 ha hb hab.1 hba)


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
  have h := XCMPLX_0.def6 (rC zero_isReal)
  rw [zero_add (XREAL_0.neg_isReal zero_isReal)] at h
  exact h

private theorem zero_sub {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) -ᶜ a = -ᶜ a :=
  zero_add (XREAL_0.neg_isReal ha)

private theorem sub_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ ∅ = a := by
  change a +ᶜ (-ᶜ ∅) = a
  rw [neg_zero, add_zero ha]

private theorem zero_div {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) /ᶜ a = ∅ :=
  zero_mul (XREAL_0.inv_isReal ha)

private theorem inv_one : XCMPLX_0.inv (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one := by
  have h := (XCMPLX_0.def7 (rC one_isReal)).1 zero_ne_one.symm
  rw [one_mul (XREAL_0.inv_isReal one_isReal)] at h
  exact h

private theorem inv_neg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.inv (-ᶜ a) = -ᶜ (XCMPLX_0.inv a) := by
  rw [← XCMPLX_1.th215 (rC (XREAL_0.neg_isReal ha)), XCMPLX_1.th188 (rC one_isReal) (rC ha),
      XCMPLX_1.th215 (rC ha)]

private theorem add_sub_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a :=
  (XCMPLX_1.th26 (rC ha) (rC hb)).symm

private theorem sub_add_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 (rC ha) (rC hb)).symm

private theorem mul_div_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b ≠ ∅) : (a *ᶜ b) /ᶜ b = a :=
  (XCMPLX_1.th89 (rC ha) (rC hb) hb0).symm

private theorem mul_neg_eq {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a *ᶜ (-ᶜ b) = -ᶜ (a *ᶜ b) := by
  rw [← XCMPLX_1.th175 (rC ha) (rC hb), XCMPLX_1.th174 (rC ha) (rC hb)]

private theorem div_mul_cancel_left {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≠ ∅) : a /ᶜ (a *ᶜ b) = XCMPLX_0.inv b := by
  rw [← XCMPLX_1.th215 (rC hb), XCMPLX_1.th91 (rC one_isReal) (rC hb) (rC ha) ha0,
      one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)]

private theorem sub_eq_zero_imp {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a -ᶜ b = ∅) : a = b := by
  have h1 : (a -ᶜ b) +ᶜ b = (∅ : TarskiSet.{u}) +ᶜ b := congrArg (fun x => x +ᶜ b) h
  rw [sub_add_cancel ha hb, zero_add hb] at h1
  exact h1

private theorem right_distrib {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a +ᶜ b) *ᶜ c = (a *ᶜ c) +ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.add_isReal ha hb)) (rC hc),
      XCMPLX_1.th8 (rC hc) (rC ha) (rC hb),
      XCMPLX_0.mul_comm (rC hc) (rC ha), XCMPLX_0.mul_comm (rC hc) (rC hb)]

/-! ## Local Lemmas `Lm1`–`Lm38` -/

/-- `XREAL_1:Lm1` — case-wise sufficient condition for `r ≤ s`. -/
theorem lm1 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (h : (r ∈ ARYTM_2.REALplus ∧ s ∈ ARYTM_2.REALplus ∧
            ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧ r = x' ∧ s = y' ∧ x' ≤ᵖ y') ∨
         (r ∈ ARYTM_0.negSet ∧ s ∈ ARYTM_0.negSet ∧
            ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
              r = TARSKI.pair ∅ x' ∧ s = TARSKI.pair ∅ y' ∧ y' ≤ᵖ x') ∨
         (s ∈ ARYTM_2.REALplus ∧ r ∈ ARYTM_0.negSet)) :
    r ≤ᵉ s := by
  rcases h with ⟨hrP, hsP, x', y', hx', hy', rfl, rfl, hxy⟩ | ⟨hrN, hsN, h⟩ | ⟨hsP, hrN⟩
  · exact XREAL_0.lm2 hr hs (Or.inl ⟨hrP, hsP, hxy⟩)
  · exact XREAL_0.lm2 hr hs (Or.inr (Or.inl ⟨hrN, hsN, h⟩))
  · exact XREAL_0.lm2 hr hs (Or.inr (Or.inr ⟨hsP, hrN⟩))

/-- `XREAL_1:Lm2` — if `a` is real and `a = [*x1, x2*]`, then `x2 = 0 ∧ a = x1`. -/
theorem lm2 {a x1 x2 : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (h : a = ARYTM_0.mkComplex x1 x2) : x2 = ∅ ∧ a = x1 :=
  XREAL_0.lm1 ha hx1 hx2 h

/-- `XREAL_1:Lm3` — `+(a', b') = a + b` on `REAL`. -/
theorem lm3 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ARYTM_0.add a b = a +ᶜ b :=
  (XCMPLX_0.add_real ha hb).symm

/-- `XREAL_1:Lm4` — `{} ∈ {{}}`. -/
theorem lm4 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  XREAL_0.lm3

/-- `XREAL_1:Lm5` — `a ≤ b → a + c ≤ b + c`. -/
theorem lm5 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) : (a +ᶜ c) ≤ᵉ (b +ᶜ c) :=
  XREAL_0.lm5 ha hb hc hab

/-- `XREAL_1:Lm6` — `a ≤ b ∧ c ≤ d → a + c ≤ b + d`. -/
theorem lm6 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a ≤ᵉ b) (hcd : c ≤ᵉ d) : (a +ᶜ c) ≤ᵉ (b +ᶜ d) := by
  have h1 : a +ᶜ c ≤ᵉ b +ᶜ c := lm5 ha hb hc hab
  have h2 : c +ᶜ b ≤ᵉ d +ᶜ b := lm5 hc hd hb hcd
  rw [XCMPLX_0.add_comm (rC hc) (rC hb), XCMPLX_0.add_comm (rC hd) (rC hb)] at h2
  exact le_trans (XREAL_0.add_isReal ha hc) (XREAL_0.add_isReal hb hc) (XREAL_0.add_isReal hb hd) h1 h2

/-- `XREAL_1:Lm7` — `a ≤ b → a - c ≤ b - c`. -/
theorem lm7 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) : (a -ᶜ c) ≤ᵉ (b -ᶜ c) :=
  lm5 ha hb (XREAL_0.neg_isReal hc) hab

/-- `XREAL_1:Lm8` — `a < b ∧ c ≤ d → a + c < b + d`. -/
theorem lm8 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a <ᵉ b) (hcd : c ≤ᵉ d) : (a +ᶜ c) <ᵉ (b +ᶜ d) := by
  have hle : a +ᶜ c ≤ᵉ b +ᶜ d := lm6 ha hb hc hd hab.1 hcd
  refine ⟨hle, fun heq => ?_⟩
  have hbc : b +ᶜ c ≤ᵉ b +ᶜ d := by
    rw [XCMPLX_0.add_comm (rC hb) (rC hc), XCMPLX_0.add_comm (rC hb) (rC hd)]
    exact lm5 hc hd hb hcd
  rw [← heq] at hbc
  have hba : b ≤ᵉ a := by
    have h1 := lm7 (XREAL_0.add_isReal hb hc) (XREAL_0.add_isReal ha hc) hc hbc
    rw [← XCMPLX_1.th26 (rC hb) (rC hc), ← XCMPLX_1.th26 (rC ha) (rC hc)] at h1
    exact h1
  exact hab.2 (le_antisymm ha hb hab.1 hba)

/-- `XREAL_1:Lm9` — `0 < a → b < b + a`. -/
theorem lm9 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) <ᵉ a) : b <ᵉ (b +ᶜ a) := by
  have h1 := lm8 zero_isReal ha hb hb h (le_refl hb)
  rw [zero_add hb, XCMPLX_0.add_comm (rC ha) (rC hb)] at h1
  exact h1

/-- `XREAL_1:Lm10` — `a + c ≤ b + c → a ≤ b`. -/
theorem lm10 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : (a +ᶜ c) ≤ᵉ (b +ᶜ c)) : a ≤ᵉ b := by
  have h1 := lm7 (XREAL_0.add_isReal ha hc) (XREAL_0.add_isReal hb hc) hc h
  rw [← XCMPLX_1.th26 (rC ha) (rC hc), ← XCMPLX_1.th26 (rC hb) (rC hc)] at h1
  exact h1

/-- `XREAL_1:Lm11` — `*(a', b') = a * b` on `REAL`. -/
theorem lm11 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ARYTM_0.mul a b = a *ᶜ b :=
  (XCMPLX_0.mul_real ha hb).symm

/-- `XREAL_1:Lm12` — `a ≤ b ∧ 0 ≤ c → a * c ≤ b * c`. -/
theorem lm12 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) : (a *ᶜ c) ≤ᵉ (b *ᶜ c) :=
  XREAL_0.lm16 ha hb hc hab hc0

/-- `XREAL_1:Lm13` — `0 < c ∧ a < b → a * c < b * c`. -/
theorem lm13 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hab : a <ᵉ b) : (a *ᶜ c) <ᵉ (b *ᶜ c) := by
  refine ⟨lm12 ha hb hc hab.1 hc0.1, fun heq => ?_⟩
  exact hab.2 (XCMPLX_1.th5 (rC ha) (rC hb) (rC hc) (fun h => hc0.2 h.symm) heq)

/-- `XREAL_1:Lm14` — `a ≤ b → -b ≤ -a`. -/
theorem lm14 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) : (-ᶜ b) ≤ᵉ (-ᶜ a) :=
  XREAL_0.lm19 ha hb hab

/-- `XREAL_1:Lm15` — `-b ≤ -a → a ≤ b`. -/
theorem lm15 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (-ᶜ b) ≤ᵉ (-ᶜ a)) : a ≤ᵉ b := by
  have h1 := lm14 (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal ha) h
  rw [XCMPLX_0.neg_involutive (rC ha), XCMPLX_0.neg_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:Lm16` — `a + b ≤ c → a ≤ c - b`. -/
theorem lm16 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : (a +ᶜ b) ≤ᵉ c) : a ≤ᵉ (c -ᶜ b) := by
  have h1 := lm7 (XREAL_0.add_isReal ha hb) hc hb h
  rw [← XCMPLX_1.th26 (rC ha) (rC hb)] at h1
  exact h1

/-- `XREAL_1:Lm17` — `a ≤ b - c → a + c ≤ b`. -/
theorem lm17 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a ≤ᵉ (b -ᶜ c)) : (a +ᶜ c) ≤ᵉ b := by
  have h1 := lm5 ha (XREAL_0.sub_isReal hb hc) hc h
  rw [← XCMPLX_1.th27 (rC hb) (rC hc)] at h1
  exact h1

/-- `XREAL_1:Lm18` — `a ≤ b + c → a - b ≤ c`. -/
theorem lm18 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a ≤ᵉ (b +ᶜ c)) : (a -ᶜ b) ≤ᵉ c := by
  have h1 := lm7 ha (XREAL_0.add_isReal hb hc) hb h
  rw [XCMPLX_0.add_comm (rC hb) (rC hc), ← XCMPLX_1.th26 (rC hc) (rC hb)] at h1
  exact h1

/-- `XREAL_1:Lm19` — `a - b ≤ c → a ≤ b + c`. -/
theorem lm19 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : (a -ᶜ b) ≤ᵉ c) : a ≤ᵉ (b +ᶜ c) := by
  have h1 := lm5 (XREAL_0.sub_isReal ha hb) hc hb h
  rw [← XCMPLX_1.th27 (rC ha) (rC hb), XCMPLX_0.add_comm (rC hc) (rC hb)] at h1
  exact h1

/-- `XREAL_1:Lm20` — `a + b ≤ c + d → a - c ≤ d - b`. -/
theorem lm20 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h : (a +ᶜ b) ≤ᵉ (c +ᶜ d)) : (a -ᶜ c) ≤ᵉ (d -ᶜ b) := by
  have h1 := lm16 ha hb (XREAL_0.add_isReal hc hd) h
  rw [show (c +ᶜ d) -ᶜ b = c +ᶜ (d -ᶜ b) from by
        change (c +ᶜ d) +ᶜ (-ᶜ b) = c +ᶜ (d +ᶜ (-ᶜ b))
        exact (XCMPLX_1.th1 (rC hc) (rC hd) (rC (XREAL_0.neg_isReal hb))).symm] at h1
  exact lm18 ha hc (XREAL_0.sub_isReal hd hb) h1

/-- `XREAL_1:Lm21` — `a < b → 0 < b - a`. -/
theorem lm21 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : (∅ : TarskiSet.{u}) <ᵉ (b -ᶜ a) := by
  have h1 := lm8 ha hb (XREAL_0.neg_isReal ha) (XREAL_0.neg_isReal ha) h (le_refl (XREAL_0.neg_isReal ha))
  rw [XCMPLX_0.def6 (rC ha)] at h1
  exact h1

/-- `XREAL_1:Lm22` — `a ≤ b → 0 ≤ b - a`. -/
theorem lm22 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ b) : (∅ : TarskiSet.{u}) ≤ᵉ (b -ᶜ a) := by
  have h1 := lm7 ha hb ha h
  rw [XCMPLX_1.th14 (rC ha)] at h1
  exact h1

/-- `XREAL_1:Lm23` — `a < b → a - b < 0`. -/
theorem lm23 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : (a -ᶜ b) <ᵉ ∅ := by
  have h1 := lm8 ha hb (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal hb) h (le_refl (XREAL_0.neg_isReal hb))
  rw [XCMPLX_0.def6 (rC hb)] at h1
  exact h1

/-- `XREAL_1:Lm24` — `c < 0 ∧ a < b → b * c < a * c`. -/
theorem lm24 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c <ᵉ ∅) (hab : a <ᵉ b) : (b *ᶜ c) <ᵉ (a *ᶜ c) := by
  have hnc : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ c) := by
    have := lm21 hc zero_isReal hc0
    rw [zero_sub hc] at this; exact this
  have h1 := lm13 ha hb (XREAL_0.neg_isReal hc) hnc hab
  rw [mul_neg_eq ha hc, mul_neg_eq hb hc] at h1
  refine ⟨lm15 (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal ha hc) h1.1, fun heq => h1.2 ?_⟩
  rw [heq]

/-- `XREAL_1:Lm25` — `0 ≤ c ∧ b ≤ a → b / c ≤ a / c`. -/
theorem lm25 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hba : b ≤ᵉ a) : (b /ᶜ c) ≤ᵉ (a /ᶜ c) := by
  have hci : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_0.inv c :=
    (not_lt_iff_le (XREAL_0.inv_isReal hc) zero_isReal).mp
      (XREAL_0.inv_nonneg hc ((not_lt_iff_le hc zero_isReal).mpr hc0))
  exact lm12 hb ha (XREAL_0.inv_isReal hc) hba hci

/-- `XREAL_1:Lm26` — `0 < c ∧ a < b → a / c < b / c`. -/
theorem lm26 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hab : a <ᵉ b) : (a /ᶜ c) <ᵉ (b /ᶜ c) := by
  have hci : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv c := XREAL_0.inv_positive hc hc0
  exact lm13 ha hb (XREAL_0.inv_isReal hc) hci hab

/-- `XREAL_1:Lm27` — `0 < a → a / 2 < a`. -/
theorem lm27 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (a /ᶜ XCMPLX_1.two) <ᵉ a := by
  have h1 : a <ᵉ (a +ᶜ a) := lm9 ha ha ha0
  have h2 : a +ᶜ a = XCMPLX_1.two *ᶜ a := by
    rw [two_eq, right_distrib one_isReal one_isReal ha, one_mul ha]
  rw [h2] at h1
  have h3 := lm26 ha (XREAL_0.mul_isReal two_isReal ha) two_isReal zero_lt_two h1
  rw [XCMPLX_0.mul_comm (rC two_isReal) (rC ha),
      ← XCMPLX_1.th89 (rC ha) (rC two_isReal) (fun h => zero_lt_two.2 h.symm)] at h3
  exact h3

/-- `XREAL_1:Lm28` — `a ≤ b ∧ c ≤ 0 → b * c ≤ a * c`. -/
theorem lm28 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hc0 : c ≤ᵉ ∅) : (b *ᶜ c) ≤ᵉ (a *ᶜ c) := by
  have hnc : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ c) := by
    have := lm22 hc zero_isReal hc0
    rw [zero_sub hc] at this; exact this
  have h1 := lm12 ha hb (XREAL_0.neg_isReal hc) hab hnc
  rw [mul_neg_eq ha hc, mul_neg_eq hb hc] at h1
  exact lm15 (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal ha hc) h1

/-- `XREAL_1:Lm29` — `c < 0 ∧ a < b → b / c < a / c`. -/
theorem lm29 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c <ᵉ ∅) (hab : a <ᵉ b) : (b /ᶜ c) <ᵉ (a /ᶜ c) := by
  have hci : XCMPLX_0.inv c <ᵉ ∅ := XREAL_0.inv_negative hc hc0
  exact lm24 ha hb (XREAL_0.inv_isReal hc) hci hab

/-- `XREAL_1:Lm30` — `c ≤ 0 ∧ b / c < a / c → a < b`. -/
theorem lm30 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c ≤ᵉ ∅) (h : (b /ᶜ c) <ᵉ (a /ᶜ c)) : a <ᵉ b := by
  have hcne : c ≠ ∅ := by
    intro h0; rw [h0, XCMPLX_1.th49 (rC hb), XCMPLX_1.th49 (rC ha)] at h
    exact lt_irrefl h
  have hclt : c <ᵉ ∅ := ⟨hc0, hcne⟩
  have h1 := lm24 (XREAL_0.div_isReal hb hc) (XREAL_0.div_isReal ha hc) hc hclt h
  rw [XCMPLX_1.th87 (rC ha) (rC hc) hcne, XCMPLX_1.th87 (rC hb) (rC hc) hcne] at h1
  exact h1

/-- `XREAL_1:Lm31` — `b < 0 ∧ a < b → b⁻¹ < a⁻¹`. -/
theorem lm31 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (hab : a <ᵉ b) : XCMPLX_0.inv b <ᵉ XCMPLX_0.inv a := by
  have ha0 : a <ᵉ ∅ := lt_trans ha hb zero_isReal hab hb0
  have habp : (∅ : TarskiSet.{u}) <ᵉ (a *ᶜ b) := by
    have := lm24 ha zero_isReal hb hb0 ha0
    rw [zero_mul hb] at this; exact this
  have h1 := lm26 ha hb (XREAL_0.mul_isReal ha hb) habp hab
  have hane : a ≠ ∅ := ha0.2
  have hbne : b ≠ ∅ := hb0.2
  rw [show a /ᶜ (a *ᶜ b) = XCMPLX_0.inv b from by
        rw [div_mul_cancel_left ha hb hane],
      show b /ᶜ (a *ᶜ b) = XCMPLX_0.inv a from by
        rw [XCMPLX_0.mul_comm (rC ha) (rC hb),
            div_mul_cancel_left hb ha hbne]] at h1
  exact h1

/-- `XREAL_1:Lm32` — `0 < a ∧ a ≤ b → b⁻¹ ≤ a⁻¹`. -/
theorem lm32 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a ≤ᵉ b) : XCMPLX_0.inv b ≤ᵉ XCMPLX_0.inv a := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_of_lt_of_le zero_isReal ha hb ha0 hab
  have habp : (∅ : TarskiSet.{u}) <ᵉ (a *ᶜ b) := XREAL_0.lm17 ha hb ha0 hb0
  have h1 := lm25 hb ha (XREAL_0.mul_isReal ha hb) habp.1 hab
  have hane : a ≠ ∅ := fun h => ha0.2 h.symm
  have hbne : b ≠ ∅ := fun h => hb0.2 h.symm
  rw [show a /ᶜ (a *ᶜ b) = XCMPLX_0.inv b from by
        rw [div_mul_cancel_left ha hb hane],
      show b /ᶜ (a *ᶜ b) = XCMPLX_0.inv a from by
        rw [XCMPLX_0.mul_comm (rC ha) (rC hb),
            div_mul_cancel_left hb ha hbne]] at h1
  exact h1

/-- `XREAL_1:Lm33` — `b < 0 ∧ a ≤ b → b⁻¹ ≤ a⁻¹`. -/
theorem lm33 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (hab : a ≤ᵉ b) : XCMPLX_0.inv b ≤ᵉ XCMPLX_0.inv a := by
  by_cases heq : a = b
  · rw [heq]; exact le_refl (XREAL_0.inv_isReal hb)
  · exact (lm31 ha hb hb0 ⟨hab, heq⟩).1

/-- `XREAL_1:Lm34` — `0 < a ∧ a < b → b⁻¹ < a⁻¹`. -/
theorem lm34 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) : XCMPLX_0.inv b <ᵉ XCMPLX_0.inv a := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_trans zero_isReal ha hb ha0 hab
  have habp : (∅ : TarskiSet.{u}) <ᵉ (a *ᶜ b) := XREAL_0.lm17 ha hb ha0 hb0
  have h1 := lm26 ha hb (XREAL_0.mul_isReal ha hb) habp hab
  have hane : a ≠ ∅ := fun h => ha0.2 h.symm
  have hbne : b ≠ ∅ := fun h => hb0.2 h.symm
  rw [show a /ᶜ (a *ᶜ b) = XCMPLX_0.inv b from by
        rw [div_mul_cancel_left ha hb hane],
      show b /ᶜ (a *ᶜ b) = XCMPLX_0.inv a from by
        rw [XCMPLX_0.mul_comm (rC ha) (rC hb),
            div_mul_cancel_left hb ha hbne]] at h1
  exact h1

/-- `XREAL_1:Lm35` — if `a` is non-negative and non-positive, `0 = a * b`. -/
theorem lm35 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hle : a ≤ᵉ ∅) (hge : (∅ : TarskiSet.{u}) ≤ᵉ a) : (∅ : TarskiSet.{u}) = a *ᶜ b := by
  have h0 : a = ∅ := le_antisymm ha zero_isReal hle hge
  rw [h0, zero_mul hb]

/-- `XREAL_1:Lm36` — `1 < a → a⁻¹ < 1`. -/
theorem lm36 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (FUNCT_3.one : TarskiSet.{u}) <ᵉ a) : XCMPLX_0.inv a <ᵉ FUNCT_3.one := by
  have h1 := lm34 one_isReal ha zero_lt_one h
  rw [inv_one] at h1
  exact h1

/-- `XREAL_1:Lm37` — `a ≤ b ∧ 0 ≤ a → a / b ≤ 1`. -/
theorem lm37 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : (a /ᶜ b) ≤ᵉ FUNCT_3.one := by
  by_cases hb0 : b = ∅
  · rw [hb0, XCMPLX_1.th49 (rC ha)]; exact XREAL_0.lm8
  · have hbp : (∅ : TarskiSet.{u}) ≤ᵉ b := le_trans zero_isReal ha hb ha0 hab
    have h1 := lm25 hb ha hb hbp hab
    rw [XCMPLX_1.th60 (rC hb) hb0] at h1
    exact h1

/-- `XREAL_1:Lm38` — `b ≤ a ∧ 0 ≤ a → b / a ≤ 1`. -/
theorem lm38 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : b ≤ᵉ a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : (b /ᶜ a) ≤ᵉ FUNCT_3.one := by
  by_cases h0 : a = ∅
  · rw [h0, XCMPLX_1.th49 (rC hb)]; exact XREAL_0.lm8
  · have h1 := lm25 ha hb ha ha0 hba
    rw [XCMPLX_1.th60 (rC ha) h0] at h1
    exact h1

/-! ## Registration -/

/-- `XREAL_1` registration: `cluster -> ext-real for Element of REAL`. -/
theorem real_mem_isExtReal {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) :
    XXREAL_0.isExtReal a :=
  XREAL_0.real_isExtReal ha

/-! ## Theorems `Th1`–`Th125` -/

/-- `XREAL_1:1` — `∃ b, a < b`. -/
theorem th1 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    ∃ b : TarskiSet.{u}, XREAL_0.isReal b ∧ a <ᵉ b :=
  ⟨a +ᶜ FUNCT_3.one, XREAL_0.add_isReal ha one_isReal, lm9 one_isReal ha zero_lt_one⟩

/-- `XREAL_1:2` — `∃ b, b < a`. -/
theorem th2 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    ∃ b : TarskiSet.{u}, XREAL_0.isReal b ∧ b <ᵉ a := by
  refine ⟨a -ᶜ FUNCT_3.one, XREAL_0.sub_isReal ha one_isReal, ?_⟩
  have h1 := lm9 one_isReal (XREAL_0.sub_isReal ha one_isReal) zero_lt_one
  rw [← XCMPLX_1.th27 (rC ha) (rC one_isReal)] at h1
  exact h1

/-- `XREAL_1:3` — `∃ c, a < c ∧ b < c`. -/
theorem th3 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ∃ c : TarskiSet.{u}, XREAL_0.isReal c ∧ a <ᵉ c ∧ b <ᵉ c := by
  rcases le_total ha hb with hab | hba
  · obtain ⟨c, hc, hbc⟩ := th1 hb
    exact ⟨c, hc, lt_of_le_of_lt ha hb hc hab hbc, hbc⟩
  · obtain ⟨c, hc, hac⟩ := th1 ha
    exact ⟨c, hc, hac, lt_of_le_of_lt hb ha hc hba hac⟩

/-- `XREAL_1:4` — `∃ c, c < a ∧ c < b`. -/
theorem th4 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ∃ c : TarskiSet.{u}, XREAL_0.isReal c ∧ c <ᵉ a ∧ c <ᵉ b := by
  rcases le_total ha hb with hab | hba
  · obtain ⟨c, hc, hca⟩ := th2 ha
    exact ⟨c, hc, hca, lt_of_lt_of_le hc ha hb hca hab⟩
  · obtain ⟨c, hc, hcb⟩ := th2 hb
    exact ⟨c, hc, lt_of_lt_of_le hc hb ha hcb hba, hcb⟩

/-- `XREAL_1:5` — `a < b → ∃ c, a < c ∧ c < b`. -/
theorem th5 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a <ᵉ b) : ∃ c : TarskiSet.{u}, XREAL_0.isReal c ∧ a <ᵉ c ∧ c <ᵉ b := by
  refine ⟨(a +ᶜ b) /ᶜ XCMPLX_1.two,
    XREAL_0.div_isReal (XREAL_0.add_isReal ha hb) two_isReal, ?_, ?_⟩
  · have h1 := lm8 ha hb ha ha hab (le_refl ha)
    rw [XCMPLX_0.add_comm (rC ha) (rC ha), XCMPLX_0.add_comm (rC hb) (rC ha)] at h1
    have h2 : a +ᶜ a = a *ᶜ XCMPLX_1.two := by
      rw [XCMPLX_0.mul_comm (rC ha) (rC two_isReal), two_eq, right_distrib one_isReal one_isReal ha, one_mul ha]
    rw [h2] at h1
    have h3 := lm26 (XREAL_0.mul_isReal ha two_isReal) (XREAL_0.add_isReal ha hb) two_isReal zero_lt_two h1
    rw [← XCMPLX_1.th89 (rC ha) (rC two_isReal) (fun h => zero_lt_two.2 h.symm)] at h3
    exact h3
  · have h1 := lm8 ha hb hb hb hab (le_refl hb)
    have h2 : b +ᶜ b = b *ᶜ XCMPLX_1.two := by
      rw [XCMPLX_0.mul_comm (rC hb) (rC two_isReal), two_eq, right_distrib one_isReal one_isReal hb, one_mul hb]
    rw [h2] at h1
    have h3 := lm26 (XREAL_0.add_isReal ha hb) (XREAL_0.mul_isReal hb two_isReal) two_isReal zero_lt_two h1
    rw [← XCMPLX_1.th89 (rC hb) (rC two_isReal) (fun h => zero_lt_two.2 h.symm)] at h3
    exact h3

/-- `XREAL_1:6` — `a ≤ b ↔ a + c ≤ b + c`. -/
theorem th6 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    a ≤ᵉ b ↔ (a +ᶜ c) ≤ᵉ (b +ᶜ c) :=
  ⟨lm5 ha hb hc, lm10 ha hb hc⟩

/-- `XREAL_1:7` — `a ≤ b ∧ c ≤ d → a + c ≤ b + d`. -/
theorem th7 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a ≤ᵉ b) (hcd : c ≤ᵉ d) : (a +ᶜ c) ≤ᵉ (b +ᶜ d) :=
  lm6 ha hb hc hd hab hcd

/-- `XREAL_1:8` — `a < b ∧ c ≤ d → a + c < b + d`. -/
theorem th8 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a <ᵉ b) (hcd : c ≤ᵉ d) : (a +ᶜ c) <ᵉ (b +ᶜ d) :=
  lm8 ha hb hc hd hab hcd

/-- `XREAL_1:9` — `a ≤ b ↔ a - c ≤ b - c`. -/
theorem th9 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    a ≤ᵉ b ↔ (a -ᶜ c) ≤ᵉ (b -ᶜ c) :=
  th6 ha hb (XREAL_0.neg_isReal hc)

/-- `XREAL_1:10` — `a ≤ b ↔ c - b ≤ c - a`. -/
theorem th10 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    a ≤ᵉ b ↔ (c -ᶜ b) ≤ᵉ (c -ᶜ a) := by
  constructor
  · intro h
    have h1 := lm5 (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal ha) hc (lm14 ha hb h)
    rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hb)) (rC hc),
        XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal ha)) (rC hc)] at h1
    exact h1
  · intro h
    change (c +ᶜ (-ᶜ b)) ≤ᵉ (c +ᶜ (-ᶜ a)) at h
    rw [XCMPLX_0.add_comm (rC hc) (rC (XREAL_0.neg_isReal hb)),
        XCMPLX_0.add_comm (rC hc) (rC (XREAL_0.neg_isReal ha))] at h
    exact lm15 ha hb (lm10 (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal ha) hc h)

/-- `XREAL_1:11` — `a ≤ b - c → c ≤ b - a`. -/
theorem th11 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a ≤ᵉ (b -ᶜ c)) : c ≤ᵉ (b -ᶜ a) := by
  have h1 := lm17 ha hb hc h
  rw [XCMPLX_0.add_comm (rC ha) (rC hc)] at h1
  exact lm16 hc ha hb h1

/-- `XREAL_1:12` — `a - b ≤ c → a - c ≤ b`. -/
theorem th12 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : (a -ᶜ b) ≤ᵉ c) : (a -ᶜ c) ≤ᵉ b := by
  have h1 := lm19 ha hb hc h
  rw [XCMPLX_0.add_comm (rC hb) (rC hc)] at h1
  exact lm18 ha hc hb h1

/-- `XREAL_1:13` — `a ≤ b ∧ c ≤ d → a - d ≤ b - c`. -/
theorem th13 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a ≤ᵉ b) (hcd : c ≤ᵉ d) : (a -ᶜ d) ≤ᵉ (b -ᶜ c) :=
  lm6 ha hb (XREAL_0.neg_isReal hd) (XREAL_0.neg_isReal hc) hab (lm14 hc hd hcd)

/-- `XREAL_1:14` — `a < b ∧ c ≤ d → a - d < b - c`. -/
theorem th14 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a <ᵉ b) (hcd : c ≤ᵉ d) : (a -ᶜ d) <ᵉ (b -ᶜ c) :=
  lm8 ha hb (XREAL_0.neg_isReal hd) (XREAL_0.neg_isReal hc) hab (lm14 hc hd hcd)

/-- `XREAL_1:15` — `a ≤ b ∧ c < d → a - d < b - c`. -/
theorem th15 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hab : a ≤ᵉ b) (hcd : c <ᵉ d) : (a -ᶜ d) <ᵉ (b -ᶜ c) := by
  have hnd : (-ᶜ d) <ᵉ (-ᶜ c) := ⟨lm14 hc hd hcd.1, fun h => hcd.2 (by
    have := congrArg XCMPLX_0.neg h
    rw [XCMPLX_0.neg_involutive (rC hd), XCMPLX_0.neg_involutive (rC hc)] at this; exact this.symm)⟩
  have h1 := lm8 (XREAL_0.neg_isReal hd) (XREAL_0.neg_isReal hc) ha hb hnd hab
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hd)) (rC ha),
      XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hc)) (rC hb)] at h1
  exact h1

/-- `XREAL_1:16` — `a - b ≤ c - d → a - c ≤ b - d`. -/
theorem th16 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h : (a -ᶜ b) ≤ᵉ (c -ᶜ d)) : (a -ᶜ c) ≤ᵉ (b -ᶜ d) := by
  have h1 := lm20 ha (XREAL_0.neg_isReal hb) hc (XREAL_0.neg_isReal hd) h
  rw [show (-ᶜ d) -ᶜ (-ᶜ b) = b -ᶜ d from by
        change (-ᶜ d) +ᶜ (-ᶜ (-ᶜ b)) = b +ᶜ (-ᶜ d)
        rw [XCMPLX_0.neg_involutive (rC hb), XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hd)) (rC hb)]] at h1
  exact h1

/-- `XREAL_1:17` — `a - b ≤ c - d → d - b ≤ c - a`. -/
theorem th17 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h : (a -ᶜ b) ≤ᵉ (c -ᶜ d)) : (d -ᶜ b) ≤ᵉ (c -ᶜ a) := by
  have h1 := lm19 ha hb (XREAL_0.sub_isReal hc hd) h
  rw [show b +ᶜ (c -ᶜ d) = (b +ᶜ c) -ᶜ d from by
        change b +ᶜ (c +ᶜ (-ᶜ d)) = (b +ᶜ c) +ᶜ (-ᶜ d)
        exact XCMPLX_1.th1 (rC hb) (rC hc) (rC (XREAL_0.neg_isReal hd))] at h1
  have h2 := lm17 ha (XREAL_0.add_isReal hb hc) hd h1
  rw [XCMPLX_0.add_comm (rC ha) (rC hd)] at h2
  exact lm20 hd ha hb hc h2

/-- `XREAL_1:18` — `a - b ≤ c - d → d - c ≤ b - a`. -/
theorem th18 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h : (a -ᶜ b) ≤ᵉ (c -ᶜ d)) : (d -ᶜ c) ≤ᵉ (b -ᶜ a) := by
  have h1 := lm14 (XREAL_0.sub_isReal ha hb) (XREAL_0.sub_isReal hc hd) h
  rw [XCMPLX_1.th142 (rC hc) (rC hd), XCMPLX_1.th142 (rC ha) (rC hb)] at h1
  exact h1

/-- `XREAL_1:19` — `a + b ≤ c ↔ a ≤ c - b`. -/
theorem th19 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a +ᶜ b) ≤ᵉ c ↔ a ≤ᵉ (c -ᶜ b) :=
  ⟨lm16 ha hb hc, lm17 ha hc hb⟩

/-- `XREAL_1:20` — `a ≤ b + c ↔ a - b ≤ c`. -/
theorem th20 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    a ≤ᵉ (b +ᶜ c) ↔ (a -ᶜ b) ≤ᵉ c :=
  ⟨lm18 ha hb hc, lm19 ha hb hc⟩

/-- `XREAL_1:21` — `a + b ≤ c + d ↔ a - c ≤ d - b`. -/
theorem th21 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d) :
    (a +ᶜ b) ≤ᵉ (c +ᶜ d) ↔ (a -ᶜ c) ≤ᵉ (d -ᶜ b) := by
  constructor
  · exact lm20 ha hb hc hd
  · intro h
    have h1 := lm19 ha hc (XREAL_0.sub_isReal hd hb) h
    rw [show c +ᶜ (d -ᶜ b) = (c +ᶜ d) -ᶜ b from by
          change c +ᶜ (d +ᶜ (-ᶜ b)) = (c +ᶜ d) +ᶜ (-ᶜ b)
          exact XCMPLX_1.th1 (rC hc) (rC hd) (rC (XREAL_0.neg_isReal hb))] at h1
    exact lm17 ha (XREAL_0.add_isReal hc hd) hb h1

/-- `XREAL_1:22` — `a + b ≤ c - d → a + d ≤ c - b`. -/
theorem th22 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h : (a +ᶜ b) ≤ᵉ (c -ᶜ d)) : (a +ᶜ d) ≤ᵉ (c -ᶜ b) := by
  have h1 := lm17 (XREAL_0.add_isReal ha hb) hc hd h
  rw [← XCMPLX_1.th1 (rC ha) (rC hb) (rC hd), XCMPLX_0.add_comm (rC hb) (rC hd),
      XCMPLX_1.th1 (rC ha) (rC hd) (rC hb)] at h1
  exact lm16 (XREAL_0.add_isReal ha hd) hb hc h1

/-- `XREAL_1:23` — `a - b ≤ c + d → a - d ≤ c + b`. -/
theorem th23 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (h : (a -ᶜ b) ≤ᵉ (c +ᶜ d)) : (a -ᶜ d) ≤ᵉ (c +ᶜ b) := by
  have h1 := lm19 ha hb (XREAL_0.add_isReal hc hd) h
  rw [XCMPLX_0.add_comm (rC hc) (rC hd), XCMPLX_1.th1 (rC hb) (rC hd) (rC hc),
      XCMPLX_0.add_comm (rC hb) (rC hd), ← XCMPLX_1.th1 (rC hd) (rC hb) (rC hc),
      XCMPLX_0.add_comm (rC hb) (rC hc)] at h1
  exact lm18 ha hd (XREAL_0.add_isReal hc hb) h1

/-- `XREAL_1:24` — `a ≤ b ↔ -b ≤ -a`. -/
theorem th24 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a ≤ᵉ b ↔ (-ᶜ b) ≤ᵉ (-ᶜ a) :=
  ⟨lm14 ha hb, lm15 ha hb⟩

/-- `XREAL_1:25` — `a ≤ -b → b ≤ -a`. -/
theorem th25 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ (-ᶜ b)) : b ≤ᵉ (-ᶜ a) := by
  have h1 := lm14 ha (XREAL_0.neg_isReal hb) h
  rw [XCMPLX_0.neg_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:26` — `-b ≤ a → -a ≤ b`. -/
theorem th26 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (-ᶜ b) ≤ᵉ a) : (-ᶜ a) ≤ᵉ b := by
  have h1 := lm14 (XREAL_0.neg_isReal hb) ha h
  rw [XCMPLX_0.neg_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:27` — `0 ≤ a ∧ 0 ≤ b ∧ a + b = 0 → a = 0`. -/
theorem th27 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (hab : a +ᶜ b = ∅) : a = ∅ := by
  have h1 := lm5 zero_isReal hb ha hb0
  rw [zero_add ha, XCMPLX_0.add_comm (rC hb) (rC ha), hab] at h1
  exact le_antisymm ha zero_isReal h1 ha0

/-- `XREAL_1:28` — `a ≤ 0 ∧ b ≤ 0 ∧ a + b = 0 → a = 0`. -/
theorem th28 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hb0 : b ≤ᵉ ∅) (hab : a +ᶜ b = ∅) : a = ∅ := by
  have h1 := lm5 hb zero_isReal ha hb0
  rw [zero_add ha, XCMPLX_0.add_comm (rC hb) (rC ha), hab] at h1
  exact le_antisymm ha zero_isReal ha0 h1

/-- `XREAL_1:29` — `0 < a → b < b + a`. -/
theorem th29 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) <ᵉ a) : b <ᵉ (b +ᶜ a) :=
  lm9 ha hb h

/-- `XREAL_1:30` — `a < 0 → a + b < b`. -/
theorem th30 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ ∅) : (a +ᶜ b) <ᵉ b := by
  have h1 := lm8 ha zero_isReal hb hb h (le_refl hb)
  rw [zero_add hb] at h1
  exact h1

/-- `XREAL_1:31` — `0 ≤ a → b ≤ a + b`. -/
theorem th31 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ a) : b ≤ᵉ (a +ᶜ b) := by
  have h1 := lm5 zero_isReal ha hb h
  rw [zero_add hb] at h1
  exact h1

/-- `XREAL_1:32` — `a ≤ 0 → a + b ≤ b`. -/
theorem th32 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ ∅) : (a +ᶜ b) ≤ᵉ b := by
  have h1 := lm5 ha zero_isReal hb h
  rw [zero_add hb] at h1
  exact h1

/-- `XREAL_1:33` — `0 ≤ a ∧ 0 ≤ b → 0 ≤ a + b`. -/
theorem th33 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a +ᶜ b) := by
  have h1 := lm6 zero_isReal ha zero_isReal hb ha0 hb0
  rw [add_zero zero_isReal] at h1
  exact h1

/-- `XREAL_1:34` — `0 ≤ a ∧ 0 < b → 0 < a + b`. -/
theorem th34 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    (∅ : TarskiSet.{u}) <ᵉ (a +ᶜ b) :=
  XREAL_0.lm14 ha hb ha0 hb0

/-- `XREAL_1:35` — `a ≤ 0 ∧ c ≤ b → c + a ≤ b`. -/
theorem th35 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a ≤ᵉ ∅) (hcb : c ≤ᵉ b) : (c +ᶜ a) ≤ᵉ b := by
  have h1 := lm6 hc hb ha zero_isReal hcb ha0
  rw [add_zero hb] at h1
  exact h1

/-- `XREAL_1:36` — `a ≤ 0 ∧ c < b → c + a < b`. -/
theorem th36 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a ≤ᵉ ∅) (hcb : c <ᵉ b) : (c +ᶜ a) <ᵉ b := by
  have h1 := lm8 hc hb ha zero_isReal hcb ha0
  rw [add_zero hb] at h1
  exact h1

/-- `XREAL_1:37` — `a < 0 ∧ c <= b → c + a < b`. -/
theorem th37 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a <ᵉ ∅) (hcb : c ≤ᵉ b) : (c +ᶜ a) <ᵉ b := by
  have h1 := lm8 ha zero_isReal hc hb ha0 hcb
  rw [zero_add hb, XCMPLX_0.add_comm (rC ha) (rC hc)] at h1
  exact h1

/-- `XREAL_1:38` — `0 ≤ a ∧ b ≤ c → b ≤ a + c`. -/
theorem th38 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hbc : b ≤ᵉ c) : b ≤ᵉ (a +ᶜ c) := by
  have h1 := lm6 zero_isReal ha hb hc ha0 hbc
  rw [zero_add hb] at h1
  exact h1

/-- `XREAL_1:39` — `0 < a ∧ b ≤ c → b < a + c`. -/
theorem th39 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hbc : b ≤ᵉ c) : b <ᵉ (a +ᶜ c) := by
  have h1 := lm8 zero_isReal ha hb hc ha0 hbc
  rw [zero_add hb] at h1
  exact h1

/-- `XREAL_1:40` — `0 ≤ a ∧ b < c → b < a + c`. -/
theorem th40 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hbc : b <ᵉ c) : b <ᵉ (a +ᶜ c) := by
  have h1 := lm8 hb hc zero_isReal ha hbc ha0
  rw [add_zero hb, XCMPLX_0.add_comm (rC hc) (rC ha)] at h1
  exact h1

/-- `XREAL_1:41` — `(∀ a > 0, c ≤ b + a) → c ≤ b`. -/
theorem th41 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → (∅ : TarskiSet.{u}) <ᵉ a → c ≤ᵉ (b +ᶜ a)) :
    c ≤ᵉ b := by
  rw [← not_lt_iff_le hb hc]
  intro hbc
  have hd : (∅ : TarskiSet.{u}) <ᵉ (c -ᶜ b) := lm21 hb hc hbc
  have hd2 : (∅ : TarskiSet.{u}) <ᵉ ((c -ᶜ b) /ᶜ XCMPLX_1.two) := by
    have := lm26 zero_isReal (XREAL_0.sub_isReal hc hb) two_isReal zero_lt_two hd
    rw [zero_div two_isReal] at this
    exact this
  have hle := h ((c -ᶜ b) /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal (XREAL_0.sub_isReal hc hb) two_isReal) hd2
  have hlt : (c -ᶜ b) /ᶜ XCMPLX_1.two <ᵉ (c -ᶜ b) := lm27 (XREAL_0.sub_isReal hc hb) hd
  have hlt2 := lm8 (XREAL_0.div_isReal (XREAL_0.sub_isReal hc hb) two_isReal) (XREAL_0.sub_isReal hc hb) hb hb hlt (le_refl hb)
  rw [XCMPLX_0.add_comm (rC (XREAL_0.div_isReal (XREAL_0.sub_isReal hc hb) two_isReal)) (rC hb),
      sub_add_cancel hc hb] at hlt2
  exact lt_irrefl (lt_of_le_of_lt hc (XREAL_0.add_isReal hb (XREAL_0.div_isReal (XREAL_0.sub_isReal hc hb) two_isReal)) hc hle hlt2)

/-- `XREAL_1:42` — `(∀ a < 0, b + a ≤ c) → b ≤ c`. -/
theorem th42 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → a <ᵉ ∅ → (b +ᶜ a) ≤ᵉ c) :
    b ≤ᵉ c := by
  have h' : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → (∅ : TarskiSet.{u}) <ᵉ a → (-ᶜ c) ≤ᵉ ((-ᶜ b) +ᶜ a) := by
    intro a ha ha0
    have hna : (-ᶜ a) <ᵉ ∅ := by
      have := lm23 zero_isReal ha ha0
      rw [zero_sub ha] at this; exact this
    have h1 := lm14 (XREAL_0.add_isReal hb (XREAL_0.neg_isReal ha)) hc (h (-ᶜ a) (XREAL_0.neg_isReal ha) hna)
    rw [XCMPLX_1.th160 (rC hb) (rC (XREAL_0.neg_isReal ha)), XCMPLX_0.neg_involutive (rC ha)] at h1
    change (-ᶜ c) ≤ᵉ (a +ᶜ (-ᶜ b)) at h1
    rw [XCMPLX_0.add_comm (rC ha) (rC (XREAL_0.neg_isReal hb))] at h1
    exact h1
  exact lm15 hb hc (th41 (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal hc) h')

/-- `XREAL_1:43` — `0 ≤ a → b - a ≤ b`. -/
theorem th43 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ a) : (b -ᶜ a) ≤ᵉ b := by
  have h1 := lm14 zero_isReal ha h
  rw [neg_zero] at h1
  have h2 := th32 (XREAL_0.neg_isReal ha) hb h1
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal ha)) (rC hb)] at h2
  exact h2

/-- `XREAL_1:44` — `0 < a → b - a < b`. -/
theorem th44 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) <ᵉ a) : (b -ᶜ a) <ᵉ b := by
  have h1 := lm23 zero_isReal ha h
  rw [zero_sub ha] at h1
  have h2 := th30 (XREAL_0.neg_isReal ha) hb h1
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal ha)) (rC hb)] at h2
  exact h2

/-- `XREAL_1:45` — `a ≤ 0 → b ≤ b - a`. -/
theorem th45 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ ∅) : b ≤ᵉ (b -ᶜ a) := by
  have h1 := lm14 ha zero_isReal h
  rw [neg_zero] at h1
  have h2 := th31 (XREAL_0.neg_isReal ha) hb h1
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal ha)) (rC hb)] at h2
  exact h2

/-- `XREAL_1:46` — `a < 0 → b < b - a`. -/
theorem th46 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ ∅) : b <ᵉ (b -ᶜ a) := by
  have h1 := lm21 ha zero_isReal h
  rw [zero_sub ha] at h1
  exact lm9 (XREAL_0.neg_isReal ha) hb h1

/-- `XREAL_1:47` — `a ≤ b → a - b ≤ 0`. -/
theorem th47 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ b) : (a -ᶜ b) ≤ᵉ ∅ := by
  have h1 := lm7 ha hb hb h
  rw [XCMPLX_1.th14 (rC hb)] at h1
  exact h1

/-- `XREAL_1:48` — `a ≤ b → 0 ≤ b - a`. -/
theorem th48 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ b) : (∅ : TarskiSet.{u}) ≤ᵉ (b -ᶜ a) :=
  lm22 ha hb h

/-- `XREAL_1:49` — `a < b → a - b < 0`. -/
theorem th49 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : (a -ᶜ b) <ᵉ ∅ :=
  lm23 ha hb h

/-- `XREAL_1:50` — `a < b → 0 < b - a`. -/
theorem th50 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : (∅ : TarskiSet.{u}) <ᵉ (b -ᶜ a) :=
  lm21 ha hb h

/-- `XREAL_1:51` — `0 ≤ a ∧ b < c → b - a < c`. -/
theorem th51 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hbc : b <ᵉ c) : (b -ᶜ a) <ᵉ c :=
  lt_of_le_of_lt (XREAL_0.sub_isReal hb ha) hb hc (th43 ha hb ha0) hbc

/-- `XREAL_1:52` — `a ≤ 0 ∧ b ≤ c → b ≤ c - a`. -/
theorem th52 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a ≤ᵉ ∅) (hbc : b ≤ᵉ c) : b ≤ᵉ (c -ᶜ a) :=
  le_trans hb hc (XREAL_0.sub_isReal hc ha) hbc (th45 ha hc ha0)

/-- `XREAL_1:53` — `a ≤ 0 ∧ b < c → b < c - a`. -/
theorem th53 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a ≤ᵉ ∅) (hbc : b <ᵉ c) : b <ᵉ (c -ᶜ a) :=
  lt_of_lt_of_le hb hc (XREAL_0.sub_isReal hc ha) hbc (th45 ha hc ha0)

/-- `XREAL_1:54` — `a < 0 ∧ b ≤ c → b < c - a`. -/
theorem th54 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : a <ᵉ ∅) (hbc : b ≤ᵉ c) : b <ᵉ (c -ᶜ a) :=
  lt_of_le_of_lt hb hc (XREAL_0.sub_isReal hc ha) hbc (th46 ha hc ha0)

/-- `XREAL_1:55` — `a ≠ b → 0 < a - b ∨ 0 < b - a`. -/
theorem th55 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≠ b) : (∅ : TarskiSet.{u}) <ᵉ (a -ᶜ b) ∨ (∅ : TarskiSet.{u}) <ᵉ (b -ᶜ a) := by
  rcases le_total ha hb with hab | hba
  · exact Or.inr (lm21 ha hb ⟨hab, h⟩)
  · exact Or.inl (lm21 hb ha ⟨hba, h.symm⟩)

/-- `XREAL_1:56` — `(∀ a < 0, c ≤ b - a) → c ≤ b`. -/
theorem th56 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → a <ᵉ ∅ → c ≤ᵉ (b -ᶜ a)) :
    c ≤ᵉ b := by
  apply th41 hb hc
  intro a ha ha0
  have hna : (-ᶜ a) <ᵉ ∅ := by
    have := lm23 zero_isReal ha ha0
    rw [zero_sub ha] at this; exact this
  have h1 := h (-ᶜ a) (XREAL_0.neg_isReal ha) hna
  change c ≤ᵉ (b +ᶜ (-ᶜ (-ᶜ a))) at h1
  rw [XCMPLX_0.neg_involutive (rC ha)] at h1
  exact h1

/-- `XREAL_1:57` — `(∀ a > 0, b - a ≤ c) → b ≤ c`. -/
theorem th57 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → (∅ : TarskiSet.{u}) <ᵉ a → (b -ᶜ a) ≤ᵉ c) :
    b ≤ᵉ c := by
  apply th42 hb hc
  intro a ha ha0
  have hna : (∅ : TarskiSet.{u}) <ᵉ (-ᶜ a) := by
    have := lm21 ha zero_isReal ha0
    rw [zero_sub ha] at this; exact this
  have h1 := h (-ᶜ a) (XREAL_0.neg_isReal ha) hna
  change (b +ᶜ (-ᶜ (-ᶜ a))) ≤ᵉ c at h1
  rw [XCMPLX_0.neg_involutive (rC ha)] at h1
  exact h1

/-- `XREAL_1:58` — `a < 0 ↔ 0 < -a`. -/
theorem th58 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a <ᵉ ∅ ↔ (∅ : TarskiSet.{u}) <ᵉ (-ᶜ a) := by
  constructor
  · intro h
    have := lm21 ha zero_isReal h
    rw [zero_sub ha] at this; exact this
  · intro h
    have := lm23 zero_isReal (XREAL_0.neg_isReal ha) h
    rw [zero_sub (XREAL_0.neg_isReal ha), XCMPLX_0.neg_involutive (rC ha)] at this
    exact this

/-- `XREAL_1:59` — `a ≤ -b → a + b ≤ 0`. -/
theorem th59 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ (-ᶜ b)) : (a +ᶜ b) ≤ᵉ ∅ := by
  have h1 := lm5 ha (XREAL_0.neg_isReal hb) hb h
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hb)) (rC hb), XCMPLX_0.def6 (rC hb)] at h1
  exact h1

/-- `XREAL_1:60` — `-a ≤ b → 0 ≤ a + b`. -/
theorem th60 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (-ᶜ a) ≤ᵉ b) : (∅ : TarskiSet.{u}) ≤ᵉ (a +ᶜ b) := by
  have h1 := lm5 (XREAL_0.neg_isReal ha) hb ha h
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal ha)) (rC ha), XCMPLX_0.def6 (rC ha),
      XCMPLX_0.add_comm (rC hb) (rC ha)] at h1
  exact h1

/-- `XREAL_1:61` — `a < -b → a + b < 0`. -/
theorem th61 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ (-ᶜ b)) : (a +ᶜ b) <ᵉ ∅ := by
  have h1 := lm8 ha (XREAL_0.neg_isReal hb) hb hb h (le_refl hb)
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hb)) (rC hb), XCMPLX_0.def6 (rC hb)] at h1
  exact h1

/-- `XREAL_1:62` — `-b < a → 0 < a + b`. -/
theorem th62 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (-ᶜ b) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ (a +ᶜ b) := by
  have h1 := lm8 (XREAL_0.neg_isReal hb) ha hb hb h (le_refl hb)
  rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hb)) (rC hb), XCMPLX_0.def6 (rC hb)] at h1
  exact h1

/-- `XREAL_1:63` — `0 ≤ a * a`. -/
theorem th63 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ a) := by
  rcases le_total zero_isReal ha with ha0 | ha0
  · have h1 := lm12 zero_isReal ha ha ha0 ha0
    rw [zero_mul ha] at h1; exact h1
  · have h1 := lm28 ha zero_isReal ha ha0 ha0
    rw [zero_mul ha] at h1; exact h1

/-- `XREAL_1:64` — `a ≤ b ∧ 0 ≤ c → a * c ≤ b * c`. -/
theorem th64 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) : (a *ᶜ c) ≤ᵉ (b *ᶜ c) :=
  lm12 ha hb hc hab hc0

/-- `XREAL_1:65` — `a ≤ b ∧ c ≤ 0 → b * c ≤ a * c`. -/
theorem th65 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hc0 : c ≤ᵉ ∅) : (b *ᶜ c) ≤ᵉ (a *ᶜ c) :=
  lm28 ha hb hc hab hc0

/-- `XREAL_1:66` — `0 ≤ a ∧ a ≤ b ∧ 0 ≤ c ∧ c ≤ d → a * c ≤ b * d`. -/
theorem th66 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a ≤ᵉ b)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hcd : c ≤ᵉ d) : (a *ᶜ c) ≤ᵉ (b *ᶜ d) := by
  have hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b := le_trans zero_isReal ha hb ha0 hab
  have h1 := lm12 ha hb hc hab hc0
  have h2 := lm12 hc hd hb hcd hb0
  rw [XCMPLX_0.mul_comm (rC hc) (rC hb), XCMPLX_0.mul_comm (rC hd) (rC hb)] at h2
  exact le_trans (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal hb hd) h1 h2

/-- `XREAL_1:67` — `a ≤ 0 ∧ b ≤ a ∧ c ≤ 0 ∧ d ≤ c → a * c ≤ b * d`. -/
theorem th67 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : a ≤ᵉ ∅) (hba : b ≤ᵉ a) (hc0 : c ≤ᵉ ∅) (hdc : d ≤ᵉ c) :
    (a *ᶜ c) ≤ᵉ (b *ᶜ d) := by
  have hb0 : b ≤ᵉ ∅ := le_trans hb ha zero_isReal hba ha0
  have h1 := lm28 hb ha hc hba hc0
  have h2 := lm28 hd hc hb hdc hb0
  rw [XCMPLX_0.mul_comm (rC hc) (rC hb), XCMPLX_0.mul_comm (rC hd) (rC hb)] at h2
  exact le_trans (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal hb hd) h1 h2

/-- `XREAL_1:68` — `0 < c ∧ a < b → a * c < b * c`. -/
theorem th68 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hab : a <ᵉ b) : (a *ᶜ c) <ᵉ (b *ᶜ c) :=
  lm13 ha hb hc hc0 hab

/-- `XREAL_1:69` — `c < 0 ∧ a < b → b * c < a * c`. -/
theorem th69 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c <ᵉ ∅) (hab : a <ᵉ b) : (b *ᶜ c) <ᵉ (a *ᶜ c) :=
  lm24 ha hb hc hc0 hab

/-- `XREAL_1:70` — `a < 0 ∧ b ≤ a ∧ c < 0 ∧ d < c → a * c < b * d`. -/
theorem th70 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : a <ᵉ ∅) (hba : b ≤ᵉ a) (hc0 : c <ᵉ ∅) (hdc : d <ᵉ c) :
    (a *ᶜ c) <ᵉ (b *ᶜ d) := by
  have hb0 : b <ᵉ ∅ := lt_of_le_of_lt hb ha zero_isReal hba ha0
  have h1 := lm28 hb ha hc hba hc0.1
  have h2 := lm24 hd hc hb hb0 hdc
  rw [XCMPLX_0.mul_comm (rC hc) (rC hb), XCMPLX_0.mul_comm (rC hd) (rC hb)] at h2
  exact lt_of_le_of_lt (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal hb hd) h1 h2

/-- `XREAL_1:71` — `0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a * c + b * d = 0 → a = 0 ∨ c = 0`. -/
theorem th71 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d)
    (h : (a *ᶜ c) +ᶜ (b *ᶜ d) = ∅) : a = ∅ ∨ c = ∅ := by
  have hac : (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ c) := by
    have := lm12 zero_isReal ha hc ha0 hc0
    rw [zero_mul hc] at this; exact this
  have hbd : (∅ : TarskiSet.{u}) ≤ᵉ (b *ᶜ d) := by
    have := lm12 zero_isReal hb hd hb0 hd0
    rw [zero_mul hd] at this; exact this
  have h0 : a *ᶜ c = ∅ := th27 (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hd) hac hbd h
  exact XCMPLX_1.th6 (rC ha) (rC hc) h0

/-- `XREAL_1:72` — `0 ≤ c ∧ b ≤ a → b / c ≤ a / c`. -/
theorem th72 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hba : b ≤ᵉ a) : (b /ᶜ c) ≤ᵉ (a /ᶜ c) :=
  lm25 ha hb hc hc0 hba

/-- `XREAL_1:73` — `c ≤ 0 ∧ a ≤ b → b / c ≤ a / c`. -/
theorem th73 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c ≤ᵉ ∅) (hab : a ≤ᵉ b) : (b /ᶜ c) ≤ᵉ (a /ᶜ c) := by
  rw [← not_lt_iff_le (XREAL_0.div_isReal ha hc) (XREAL_0.div_isReal hb hc)]
  intro h
  have hba := lm30 hb ha hc hc0 h
  exact hba.2 (le_antisymm hb ha hba.1 hab)

/-- `XREAL_1:74` — `0 < c ∧ a < b → a / c < b / c`. -/
theorem th74 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hab : a <ᵉ b) : (a /ᶜ c) <ᵉ (b /ᶜ c) :=
  lm26 ha hb hc hc0 hab

/-- `XREAL_1:75` — `c < 0 ∧ a < b → b / c < a / c`. -/
theorem th75 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c <ᵉ ∅) (hab : a <ᵉ b) : (b /ᶜ c) <ᵉ (a /ᶜ c) :=
  lm29 ha hb hc hc0 hab

/-- `XREAL_1:76` — `0 < c ∧ 0 < a ∧ a < b → c / b < c / a`. -/
theorem th76 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) :
    (c /ᶜ b) <ᵉ (c /ᶜ a) := by
  have h1 := lm13 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc hc0 (lm34 ha hb ha0 hab)
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:77` — `0 < b ∧ a * b ≤ c → a ≤ c / b`. -/
theorem th77 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : (a *ᶜ b) ≤ᵉ c) : a ≤ᵉ (c /ᶜ b) := by
  have h1 := lm25 hc (XREAL_0.mul_isReal ha hb) hb hb0.1 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) (fun h0 => hb0.2 h0.symm)] at h1
  exact h1

/-- `XREAL_1:78` — `b < 0 ∧ a * b ≤ c → c / b ≤ a`. -/
theorem th78 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : b <ᵉ ∅) (h : (a *ᶜ b) ≤ᵉ c) : (c /ᶜ b) ≤ᵉ a := by
  have h1 := th73 (XREAL_0.mul_isReal ha hb) hc hb hb0.1 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) hb0.2] at h1
  exact h1

/-- `XREAL_1:79` — `0 < b ∧ c ≤ a * b → c / b ≤ a`. -/
theorem th79 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : c ≤ᵉ (a *ᶜ b)) : (c /ᶜ b) ≤ᵉ a := by
  have h1 := lm25 (XREAL_0.mul_isReal ha hb) hc hb hb0.1 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) (fun h0 => hb0.2 h0.symm)] at h1
  exact h1

/-- `XREAL_1:80` — `b < 0 ∧ c ≤ a * b → a ≤ c / b`. -/
theorem th80 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : b <ᵉ ∅) (h : c ≤ᵉ (a *ᶜ b)) : a ≤ᵉ (c /ᶜ b) := by
  have h1 := th73 hc (XREAL_0.mul_isReal ha hb) hb hb0.1 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) hb0.2] at h1
  exact h1

/-- `XREAL_1:81` — `0 < b ∧ a * b < c → a < c / b`. -/
theorem th81 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : (a *ᶜ b) <ᵉ c) : a <ᵉ (c /ᶜ b) := by
  have h1 := lm26 (XREAL_0.mul_isReal ha hb) hc hb hb0 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) (fun h0 => hb0.2 h0.symm)] at h1
  exact h1

/-- `XREAL_1:82` — `b < 0 ∧ a * b < c → c / b < a`. -/
theorem th82 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : b <ᵉ ∅) (h : (a *ᶜ b) <ᵉ c) : (c /ᶜ b) <ᵉ a := by
  have h1 := lm29 (XREAL_0.mul_isReal ha hb) hc hb hb0 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) hb0.2] at h1
  exact h1

/-- `XREAL_1:83` — `0 < b ∧ c < a * b → c / b < a`. -/
theorem th83 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : c <ᵉ (a *ᶜ b)) : (c /ᶜ b) <ᵉ a := by
  have h1 := lm26 hc (XREAL_0.mul_isReal ha hb) hb hb0 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) (fun h0 => hb0.2 h0.symm)] at h1
  exact h1

/-- `XREAL_1:84` — `b < 0 ∧ c < a * b → a < c / b`. -/
theorem th84 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hb0 : b <ᵉ ∅) (h : c <ᵉ (a *ᶜ b)) : a <ᵉ (c /ᶜ b) := by
  have h1 := lm29 hc (XREAL_0.mul_isReal ha hb) hb hb0 h
  rw [← XCMPLX_1.th89 (rC ha) (rC hb) hb0.2] at h1
  exact h1

/-- `XREAL_1:85` — `0 < a ∧ a ≤ b → b⁻¹ ≤ a⁻¹`. -/
theorem th85 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a ≤ᵉ b) : XCMPLX_0.inv b ≤ᵉ XCMPLX_0.inv a :=
  lm32 ha hb ha0 hab

/-- `XREAL_1:86` — `b < 0 ∧ a ≤ b → b⁻¹ ≤ a⁻¹`. -/
theorem th86 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (hab : a ≤ᵉ b) : XCMPLX_0.inv b ≤ᵉ XCMPLX_0.inv a :=
  lm33 ha hb hb0 hab

/-- `XREAL_1:87` — `b < 0 ∧ a < b → b⁻¹ < a⁻¹`. -/
theorem th87 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (hab : a <ᵉ b) : XCMPLX_0.inv b <ᵉ XCMPLX_0.inv a :=
  lm31 ha hb hb0 hab

/-- `XREAL_1:88` — `0 < a ∧ a < b → b⁻¹ < a⁻¹`. -/
theorem th88 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) : XCMPLX_0.inv b <ᵉ XCMPLX_0.inv a :=
  lm34 ha hb ha0 hab

/-- `XREAL_1:89` — `0 < b⁻¹ ∧ b⁻¹ ≤ a⁻¹ → a ≤ b`. -/
theorem th89 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv b) (h : XCMPLX_0.inv b ≤ᵉ XCMPLX_0.inv a) :
    a ≤ᵉ b := by
  have h1 := lm32 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hb0 h
  rw [XCMPLX_0.inv_involutive (rC ha), XCMPLX_0.inv_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:90` — `a⁻¹ < 0 ∧ b⁻¹ ≤ a⁻¹ → a ≤ b`. -/
theorem th90 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : XCMPLX_0.inv a <ᵉ ∅) (h : XCMPLX_0.inv b ≤ᵉ XCMPLX_0.inv a) :
    a ≤ᵉ b := by
  have h1 := lm33 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) ha0 h
  rw [XCMPLX_0.inv_involutive (rC ha), XCMPLX_0.inv_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:91` — `0 < b⁻¹ ∧ b⁻¹ < a⁻¹ → a < b`. -/
theorem th91 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv b) (h : XCMPLX_0.inv b <ᵉ XCMPLX_0.inv a) :
    a <ᵉ b := by
  have h1 := lm34 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hb0 h
  rw [XCMPLX_0.inv_involutive (rC ha), XCMPLX_0.inv_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:92` — `a⁻¹ < 0 ∧ b⁻¹ < a⁻¹ → a < b`. -/
theorem th92 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : XCMPLX_0.inv a <ᵉ ∅) (h : XCMPLX_0.inv b <ᵉ XCMPLX_0.inv a) :
    a <ᵉ b := by
  have h1 := lm31 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) ha0 h
  rw [XCMPLX_0.inv_involutive (rC ha), XCMPLX_0.inv_involutive (rC hb)] at h1
  exact h1

/-- `XREAL_1:93` — `0 ≤ a ∧ (b - a) * (b + a) ≤ 0 → -a ≤ b ∧ b ≤ a`. -/
theorem th93 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (h : ((b -ᶜ a) *ᶜ (b +ᶜ a)) ≤ᵉ ∅) :
    (-ᶜ a) ≤ᵉ b ∧ b ≤ᵉ a := by
  constructor
  · rw [← not_lt_iff_le hb (XREAL_0.neg_isReal ha)]
    intro hlt
    have h1 : (b +ᶜ a) <ᵉ ∅ := th61 hb ha hlt
    have h2 : (b -ᶜ a) <ᵉ ∅ := by
      have hba : b <ᵉ a := lt_of_lt_of_le hb (XREAL_0.neg_isReal ha) ha hlt (by
        have := lm14 zero_isReal ha ha0; rw [neg_zero] at this
        exact le_trans (XREAL_0.neg_isReal ha) zero_isReal ha this ha0)
      exact lm23 hb ha hba
    have hp : (∅ : TarskiSet.{u}) <ᵉ ((b -ᶜ a) *ᶜ (b +ᶜ a)) := by
      have := lm24 (XREAL_0.sub_isReal hb ha) zero_isReal (XREAL_0.add_isReal hb ha) h1 h2
      rw [zero_mul (XREAL_0.add_isReal hb ha)] at this; exact this
    exact hp.2 (le_antisymm zero_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal hb ha) (XREAL_0.add_isReal hb ha)) hp.1 h)
  · rw [← not_lt_iff_le ha hb]
    intro hlt
    have h1 : (∅ : TarskiSet.{u}) <ᵉ (b -ᶜ a) := lm21 ha hb hlt
    have h2 : (∅ : TarskiSet.{u}) <ᵉ (b +ᶜ a) := th34 ha (XREAL_0.sub_isReal hb zero_isReal) ha0 (by
      rw [sub_zero hb]; exact lt_of_le_of_lt zero_isReal ha hb ha0 hlt) |> fun x => by
      rw [sub_zero hb, XCMPLX_0.add_comm (rC ha) (rC hb)] at x; exact x
    have hp : (∅ : TarskiSet.{u}) <ᵉ ((b -ᶜ a) *ᶜ (b +ᶜ a)) :=
      XREAL_0.lm17 (XREAL_0.sub_isReal hb ha) (XREAL_0.add_isReal hb ha) h1 h2
    exact hp.2 (le_antisymm zero_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal hb ha) (XREAL_0.add_isReal hb ha)) hp.1 h)

/-- `XREAL_1:94` — `0 ≤ a ∧ (b - a) * (b + a) < 0 → -a < b ∧ b < a`. -/
theorem th94 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (h : ((b -ᶜ a) *ᶜ (b +ᶜ a)) <ᵉ ∅) :
    (-ᶜ a) <ᵉ b ∧ b <ᵉ a := by
  have ⟨h1, h2⟩ := th93 ha hb ha0 h.1
  refine ⟨⟨h1, fun heq => h.2 ?_⟩, ⟨h2, fun heq => h.2 ?_⟩⟩
  · rw [← heq, XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal ha)) (rC ha), XCMPLX_0.def6 (rC ha),
        mul_zero (XREAL_0.sub_isReal (XREAL_0.neg_isReal ha) ha)]
  · rw [heq, XCMPLX_1.th14 (rC ha), zero_mul (XREAL_0.add_isReal ha ha)]

/-- `XREAL_1:95` — `0 ≤ (b - a) * (b + a) → b ≤ -a ∨ a ≤ b`. -/
theorem th95 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ ((b -ᶜ a) *ᶜ (b +ᶜ a))) :
    b ≤ᵉ (-ᶜ a) ∨ a ≤ᵉ b := by
  by_cases h1 : a ≤ᵉ b
  · exact Or.inr h1
  · left
    have hba : b <ᵉ a := (not_le_iff_lt ha hb).mp h1
    rw [← not_lt_iff_le (XREAL_0.neg_isReal ha) hb]
    intro hlt
    have hpos : (∅ : TarskiSet.{u}) <ᵉ (b +ᶜ a) := th62 hb ha hlt
    have hneg : (b -ᶜ a) <ᵉ ∅ := lm23 hb ha hba
    have hp : ((b -ᶜ a) *ᶜ (b +ᶜ a)) <ᵉ ∅ := by
      have := XREAL_0.lm18 (XREAL_0.add_isReal hb ha) (XREAL_0.sub_isReal hb ha) hpos hneg
      rw [XCMPLX_0.mul_comm (rC (XREAL_0.add_isReal hb ha)) (rC (XREAL_0.sub_isReal hb ha))] at this
      exact this
    exact hp.2 (le_antisymm (XREAL_0.mul_isReal (XREAL_0.sub_isReal hb ha) (XREAL_0.add_isReal hb ha)) zero_isReal hp.1 h)

/-- `XREAL_1:96` — `0 ≤ a ∧ 0 ≤ c ∧ a < b ∧ c < d → a * c < b * d`. -/
theorem th96 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c)
    (hab : a <ᵉ b) (hcd : c <ᵉ d) : (a *ᶜ c) <ᵉ (b *ᶜ d) := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_of_le_of_lt zero_isReal ha hb ha0 hab
  have h1 := lm12 ha hb hc hab.1 hc0
  have h2 := lm13 hc hd hb hb0 hcd
  rw [XCMPLX_0.mul_comm (rC hc) (rC hb), XCMPLX_0.mul_comm (rC hd) (rC hb)] at h2
  exact lt_of_le_of_lt (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal hb hd) h1 h2

/-- `XREAL_1:97` — `0 ≤ a ∧ 0 < c ∧ a < b ∧ c ≤ d → a * c < b * d`. -/
theorem th97 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c)
    (hab : a <ᵉ b) (hcd : c ≤ᵉ d) : (a *ᶜ c) <ᵉ (b *ᶜ d) := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_of_le_of_lt zero_isReal ha hb ha0 hab
  have h1 := lm13 ha hb hc hc0 hab
  have h2 := lm12 hc hd hb hcd hb0.1
  rw [XCMPLX_0.mul_comm (rC hc) (rC hb), XCMPLX_0.mul_comm (rC hd) (rC hb)] at h2
  exact lt_of_lt_of_le (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal hb hd) h1 h2

/-- `XREAL_1:98` — `0 < a ∧ 0 < c ∧ a ≤ b ∧ c < d → a * c < b * d`. -/
theorem th98 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c)
    (hab : a ≤ᵉ b) (hcd : c <ᵉ d) : (a *ᶜ c) <ᵉ (b *ᶜ d) := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_of_lt_of_le zero_isReal ha hb ha0 hab
  have h1 := lm12 ha hb hc hab hc0.1
  have h2 := lm13 hc hd hb hb0 hcd
  rw [XCMPLX_0.mul_comm (rC hc) (rC hb), XCMPLX_0.mul_comm (rC hd) (rC hb)] at h2
  exact lt_of_le_of_lt (XREAL_0.mul_isReal ha hc) (XREAL_0.mul_isReal hb hc) (XREAL_0.mul_isReal hb hd) h1 h2

/-- `XREAL_1:99` — `0 < c ∧ b < 0 ∧ a < b → c / b < c / a`. -/
theorem th99 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hb0 : b <ᵉ ∅) (hab : a <ᵉ b) :
    (c /ᶜ b) <ᵉ (c /ᶜ a) := by
  have h1 := lm13 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc hc0 (lm31 ha hb hb0 hab)
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:100` — `c < 0 ∧ 0 < a ∧ a < b → c / a < c / b`. -/
theorem th100 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c <ᵉ ∅) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) :
    (c /ᶜ a) <ᵉ (c /ᶜ b) := by
  have h1 := lm24 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc hc0 (lm34 ha hb ha0 hab)
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:101` — `c < 0 ∧ b < 0 ∧ a < b → c / a < c / b`. -/
theorem th101 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c <ᵉ ∅) (hb0 : b <ᵉ ∅) (hab : a <ᵉ b) :
    (c /ᶜ a) <ᵉ (c /ᶜ b) := by
  have h1 := lm24 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc hc0 (lm31 ha hb hb0 hab)
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:102` — `0 < b ∧ 0 < d ∧ a * d ≤ c * b → a / b ≤ c / d`. -/
theorem th102 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (a *ᶜ d) ≤ᵉ (c *ᶜ b)) : (a /ᶜ b) ≤ᵉ (c /ᶜ d) := by
  have hbd : (∅ : TarskiSet.{u}) <ᵉ (b *ᶜ d) := XREAL_0.lm17 hb hd hb0 hd0
  have h2 := lm25 (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hb hd) hbd.1 h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) (fun h0 => hd0.2 h0.symm),
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) (fun h0 => hb0.2 h0.symm)] at h2
  exact h2

/-- `XREAL_1:103` — `b < 0 ∧ d < 0 ∧ a * d ≤ c * b → a / b ≤ c / d`. -/
theorem th103 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : d <ᵉ ∅)
    (h : (a *ᶜ d) ≤ᵉ (c *ᶜ b)) : (a /ᶜ b) ≤ᵉ (c /ᶜ d) := by
  have hbd : (∅ : TarskiSet.{u}) <ᵉ (b *ᶜ d) := by
    have := lm24 hb zero_isReal hd hd0 hb0
    rw [zero_mul hd] at this; exact this
  have h2 := lm25 (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hb hd) hbd.1 h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) hd0.2,
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) hb0.2] at h2
  exact h2

/-- `XREAL_1:104` — `0 < b ∧ d < 0 ∧ a * d ≤ c * b → c / d ≤ a / b`. -/
theorem th104 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : d <ᵉ ∅)
    (h : (a *ᶜ d) ≤ᵉ (c *ᶜ b)) : (c /ᶜ d) ≤ᵉ (a /ᶜ b) := by
  have hbd : (b *ᶜ d) <ᵉ ∅ := XREAL_0.lm18 hb hd hb0 hd0
  have h2 := th73 (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal hb hd) hbd.1 h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) hd0.2,
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) (fun h0 => hb0.2 h0.symm)] at h2
  exact h2

/-- `XREAL_1:105` — `b < 0 ∧ 0 < d ∧ a * d ≤ c * b → c / d ≤ a / b`. -/
theorem th105 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (a *ᶜ d) ≤ᵉ (c *ᶜ b)) : (c /ᶜ d) ≤ᵉ (a /ᶜ b) := by
  have hbd : (b *ᶜ d) <ᵉ ∅ := by
    rw [XCMPLX_0.mul_comm (rC hb) (rC hd)]; exact XREAL_0.lm18 hd hb hd0 hb0
  have h2 := th73 (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal hb hd) hbd.1 h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) (fun h0 => hd0.2 h0.symm),
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) hb0.2] at h2
  exact h2

/-- `XREAL_1:106` — `0 < b ∧ 0 < d ∧ a * d < c * b → a / b < c / d`. -/
theorem th106 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (a *ᶜ d) <ᵉ (c *ᶜ b)) : (a /ᶜ b) <ᵉ (c /ᶜ d) := by
  have hbd : (∅ : TarskiSet.{u}) <ᵉ (b *ᶜ d) := XREAL_0.lm17 hb hd hb0 hd0
  have h2 := lm26 (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal hb hd) hbd h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) (fun h0 => hd0.2 h0.symm),
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) (fun h0 => hb0.2 h0.symm)] at h2
  exact h2

/-- `XREAL_1:107` — `b < 0 ∧ d < 0 ∧ a * d < c * b → a / b < c / d`. -/
theorem th107 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : d <ᵉ ∅)
    (h : (a *ᶜ d) <ᵉ (c *ᶜ b)) : (a /ᶜ b) <ᵉ (c /ᶜ d) := by
  have hbd : (∅ : TarskiSet.{u}) <ᵉ (b *ᶜ d) := by
    have := lm24 hb zero_isReal hd hd0 hb0
    rw [zero_mul hd] at this; exact this
  have h2 := lm26 (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal hb hd) hbd h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) hd0.2,
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) hb0.2] at h2
  exact h2

/-- `XREAL_1:108` — `0 < b ∧ d < 0 ∧ a * d < c * b → c / d < a / b`. -/
theorem th108 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : d <ᵉ ∅)
    (h : (a *ᶜ d) <ᵉ (c *ᶜ b)) : (c /ᶜ d) <ᵉ (a /ᶜ b) := by
  have hbd : (b *ᶜ d) <ᵉ ∅ := XREAL_0.lm18 hb hd hb0 hd0
  have h2 := lm29 (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal hb hd) hbd h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) hd0.2,
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) (fun h0 => hb0.2 h0.symm)] at h2
  exact h2

/-- `XREAL_1:109` — `b < 0 ∧ 0 < d ∧ a * d < c * b → c / d < a / b`. -/
theorem th109 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (a *ᶜ d) <ᵉ (c *ᶜ b)) : (c /ᶜ d) <ᵉ (a /ᶜ b) := by
  have hbd : (b *ᶜ d) <ᵉ ∅ := by
    rw [XCMPLX_0.mul_comm (rC hb) (rC hd)]; exact XREAL_0.lm18 hd hb hd0 hb0
  have h2 := lm29 (XREAL_0.mul_isReal ha hd) (XREAL_0.mul_isReal hc hb) (XREAL_0.mul_isReal hb hd) hbd h
  rw [← XCMPLX_1.th91 (rC ha) (rC hb) (rC hd) (fun h0 => hd0.2 h0.symm),
      XCMPLX_0.mul_comm (rC hb) (rC hd),
      ← XCMPLX_1.th91 (rC hc) (rC hd) (rC hb) hb0.2] at h2
  exact h2

/-- `XREAL_1:110` — `b < 0 ∧ d < 0 ∧ a * b < c / d → a * d < c / b`. -/
theorem th110 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : d <ᵉ ∅)
    (h : (a *ᶜ b) <ᵉ (c /ᶜ d)) : (a *ᶜ d) <ᵉ (c /ᶜ b) := by
  have h1 := lm24 (XREAL_0.mul_isReal ha hb) (XREAL_0.div_isReal hc hd) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) hd0.2,
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th84 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:111` — `0 < b ∧ 0 < d ∧ a * b < c / d → a * d < c / b`. -/
theorem th111 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (a *ᶜ b) <ᵉ (c /ᶜ d)) : (a *ᶜ d) <ᵉ (c /ᶜ b) := by
  have h1 := lm13 (XREAL_0.mul_isReal ha hb) (XREAL_0.div_isReal hc hd) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) (fun h0 => hd0.2 h0.symm),
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th81 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:112` — `b < 0 ∧ d < 0 ∧ c / d < a * b → c / b < a * d`. -/
theorem th112 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : d <ᵉ ∅)
    (h : (c /ᶜ d) <ᵉ (a *ᶜ b)) : (c /ᶜ b) <ᵉ (a *ᶜ d) := by
  have h1 := lm24 (XREAL_0.div_isReal hc hd) (XREAL_0.mul_isReal ha hb) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) hd0.2,
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th82 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:113` — `0 < b ∧ 0 < d ∧ c / d < a * b → c / b < a * d`. -/
theorem th113 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (c /ᶜ d) <ᵉ (a *ᶜ b)) : (c /ᶜ b) <ᵉ (a *ᶜ d) := by
  have h1 := lm13 (XREAL_0.div_isReal hc hd) (XREAL_0.mul_isReal ha hb) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) (fun h0 => hd0.2 h0.symm),
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th83 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:114` — `b < 0 ∧ 0 < d ∧ a * b < c / d → c / b < a * d`. -/
theorem th114 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (a *ᶜ b) <ᵉ (c /ᶜ d)) : (c /ᶜ b) <ᵉ (a *ᶜ d) := by
  have h1 := lm13 (XREAL_0.mul_isReal ha hb) (XREAL_0.div_isReal hc hd) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) (fun h0 => hd0.2 h0.symm),
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th82 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:115` — `0 < b ∧ d < 0 ∧ a * b < c / d → c / b < a * d`. -/
theorem th115 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : d <ᵉ ∅)
    (h : (a *ᶜ b) <ᵉ (c /ᶜ d)) : (c /ᶜ b) <ᵉ (a *ᶜ d) := by
  have h1 := lm24 (XREAL_0.mul_isReal ha hb) (XREAL_0.div_isReal hc hd) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) hd0.2,
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th83 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:116` — `b < 0 ∧ 0 < d ∧ c / d < a * b → a * d < c / b`. -/
theorem th116 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : b <ᵉ ∅) (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (h : (c /ᶜ d) <ᵉ (a *ᶜ b)) : (a *ᶜ d) <ᵉ (c /ᶜ b) := by
  have h1 := lm13 (XREAL_0.div_isReal hc hd) (XREAL_0.mul_isReal ha hb) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) (fun h0 => hd0.2 h0.symm),
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th84 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:117` — `0 < b ∧ d < 0 ∧ c / d < a * b → a * d < c / b`. -/
theorem th117 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd0 : d <ᵉ ∅)
    (h : (c /ᶜ d) <ᵉ (a *ᶜ b)) : (a *ᶜ d) <ᵉ (c /ᶜ b) := by
  have h1 := lm24 (XREAL_0.div_isReal hc hd) (XREAL_0.mul_isReal ha hb) hd hd0 h
  rw [XCMPLX_1.th87 (rC hc) (rC hd) hd0.2,
      ← XCMPLX_1.th4 (rC ha) (rC hb) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd),
      XCMPLX_1.th4 (rC ha) (rC hd) (rC hb)] at h1
  exact th81 (XREAL_0.mul_isReal ha hd) hb hc hb0 h1

/-- `XREAL_1:118` — `0 < a ∧ 0 ≤ c ∧ a ≤ b → c / b ≤ c / a`. -/
theorem th118 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hab : a ≤ᵉ b) :
    (c /ᶜ b) ≤ᵉ (c /ᶜ a) := by
  have h1 := lm12 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc (lm32 ha hb ha0 hab) hc0
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:119` — `0 ≤ c ∧ b < 0 ∧ a ≤ b → c / b ≤ c / a`. -/
theorem th119 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hb0 : b <ᵉ ∅) (hab : a ≤ᵉ b) :
    (c /ᶜ b) ≤ᵉ (c /ᶜ a) := by
  have h1 := lm12 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc (lm33 ha hb hb0 hab) hc0
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:120` — `c ≤ 0 ∧ 0 < a ∧ a ≤ b → c / a ≤ c / b`. -/
theorem th120 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c ≤ᵉ ∅) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a ≤ᵉ b) :
    (c /ᶜ a) ≤ᵉ (c /ᶜ b) := by
  have h1 := lm28 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc (lm32 ha hb ha0 hab) hc0
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:121` — `c ≤ 0 ∧ b < 0 ∧ a ≤ b → c / a ≤ c / b`. -/
theorem th121 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hc0 : c ≤ᵉ ∅) (hb0 : b <ᵉ ∅) (hab : a ≤ᵉ b) :
    (c /ᶜ a) ≤ᵉ (c /ᶜ b) := by
  have h1 := lm28 (XREAL_0.inv_isReal hb) (XREAL_0.inv_isReal ha) hc (lm33 ha hb hb0 hab) hc0
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC hc),
      XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal ha)) (rC hc)] at h1
  exact h1

/-- `XREAL_1:122` — `0 < a ↔ 0 < a⁻¹`. -/
theorem th122 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) <ᵉ a ↔ (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv a := by
  constructor
  · exact XREAL_0.inv_positive ha
  · intro h
    have h1 := XREAL_0.inv_positive (XREAL_0.inv_isReal ha) h
    rw [XCMPLX_0.inv_involutive (rC ha)] at h1; exact h1

/-- `XREAL_1:123` — `a < 0 ↔ a⁻¹ < 0`. -/
theorem th123 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a <ᵉ ∅ ↔ XCMPLX_0.inv a <ᵉ ∅ := by
  constructor
  · exact XREAL_0.inv_negative ha
  · intro h
    have h1 := XREAL_0.inv_negative (XREAL_0.inv_isReal ha) h
    rw [XCMPLX_0.inv_involutive (rC ha)] at h1; exact h1

/-- `XREAL_1:124` — `a < 0 ∧ 0 < b → a⁻¹ < b⁻¹`. -/
theorem th124 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    XCMPLX_0.inv a <ᵉ XCMPLX_0.inv b :=
  lt_trans (XREAL_0.inv_isReal ha) zero_isReal (XREAL_0.inv_isReal hb)
    (XREAL_0.inv_negative ha ha0) (XREAL_0.inv_positive hb hb0)

/-- `XREAL_1:125` — `a⁻¹ < 0 ∧ 0 < b⁻¹ → a < b`. -/
theorem th125 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : XCMPLX_0.inv a <ᵉ ∅) (hb0 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv b) :
    a <ᵉ b :=
  lt_trans ha zero_isReal hb ((th123 ha).mpr ha0) ((th122 hb).mpr hb0)

/-! ## Theorems `Th126`–`Th237` -/

/-- `XREAL_1:126` — `a ≤ 0 ∧ 0 ≤ a → 0 = a * b`. -/
theorem th126 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hle : a ≤ᵉ ∅) (hge : (∅ : TarskiSet.{u}) ≤ᵉ a) : (∅ : TarskiSet.{u}) = a *ᶜ b :=
  lm35 ha hb hle hge

/-- `XREAL_1:127` — `0 ≤ a ∧ 0 ≤ b → 0 ≤ a * b`. -/
theorem th127 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ b) := by
  have h1 := lm12 zero_isReal ha hb ha0 hb0
  rw [zero_mul hb] at h1; exact h1

/-- `XREAL_1:128` — `a ≤ 0 ∧ b ≤ 0 → 0 ≤ a * b`. -/
theorem th128 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hb0 : b ≤ᵉ ∅) : (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ b) := by
  have h1 := lm28 ha zero_isReal hb ha0 hb0
  rw [zero_mul hb] at h1; exact h1

/-- `XREAL_1:129` — `0 < a ∧ 0 < b → 0 < a * b`. -/
theorem th129 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    (∅ : TarskiSet.{u}) <ᵉ (a *ᶜ b) :=
  XREAL_0.lm17 ha hb ha0 hb0

/-- `XREAL_1:130` — `a < 0 ∧ b < 0 → 0 < a * b`. -/
theorem th130 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb0 : b <ᵉ ∅) : (∅ : TarskiSet.{u}) <ᵉ (a *ᶜ b) := by
  have h1 := lm24 ha zero_isReal hb hb0 ha0
  rw [zero_mul hb] at h1; exact h1

/-- `XREAL_1:131` — `0 ≤ a ∧ b ≤ 0 → a * b ≤ 0`. -/
theorem th131 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : b ≤ᵉ ∅) : (a *ᶜ b) ≤ᵉ ∅ := by
  have h1 := lm28 zero_isReal ha hb ha0 hb0
  rw [zero_mul hb] at h1; exact h1

/-- `XREAL_1:132` — `0 < a ∧ b < 0 → a * b < 0`. -/
theorem th132 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : b <ᵉ ∅) : (a *ᶜ b) <ᵉ ∅ :=
  XREAL_0.lm18 ha hb ha0 hb0

/-- `XREAL_1:133` — `a * b < 0 → (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)`. -/
theorem th133 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (a *ᶜ b) <ᵉ ∅) :
    ((∅ : TarskiSet.{u}) <ᵉ a ∧ b <ᵉ ∅) ∨ (a <ᵉ ∅ ∧ (∅ : TarskiSet.{u}) <ᵉ b) := by
  have hane : a ≠ ∅ := fun h0 => by rw [h0, zero_mul hb] at h; exact lt_irrefl h
  have hbne : b ≠ ∅ := fun h0 => by rw [h0, mul_zero ha] at h; exact lt_irrefl h
  rcases le_total zero_isReal ha with ha0 | ha0
  · have hap : (∅ : TarskiSet.{u}) <ᵉ a := ⟨ha0, hane.symm⟩
    rcases le_total zero_isReal hb with hb0 | hb0
    · exact (h.2 (le_antisymm (XREAL_0.mul_isReal ha hb) zero_isReal h.1 (th127 ha hb ha0 hb0))).elim
    · exact Or.inl ⟨hap, ⟨hb0, hbne⟩⟩
  · have han : a <ᵉ ∅ := ⟨ha0, hane⟩
    rcases le_total zero_isReal hb with hb0 | hb0
    · exact Or.inr ⟨han, ⟨hb0, hbne.symm⟩⟩
    · exact (h.2 (le_antisymm (XREAL_0.mul_isReal ha hb) zero_isReal h.1 (th128 ha hb ha0 hb0))).elim

/-- `XREAL_1:134` — `0 < a * b → (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)`. -/
theorem th134 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) <ᵉ (a *ᶜ b)) :
    ((∅ : TarskiSet.{u}) <ᵉ a ∧ (∅ : TarskiSet.{u}) <ᵉ b) ∨ (a <ᵉ ∅ ∧ b <ᵉ ∅) := by
  have hane : a ≠ ∅ := fun h0 => by rw [h0, zero_mul hb] at h; exact lt_irrefl h
  have hbne : b ≠ ∅ := fun h0 => by rw [h0, mul_zero ha] at h; exact lt_irrefl h
  rcases le_total zero_isReal ha with ha0 | ha0
  · have hap : (∅ : TarskiSet.{u}) <ᵉ a := ⟨ha0, hane.symm⟩
    rcases le_total zero_isReal hb with hb0 | hb0
    · exact Or.inl ⟨hap, ⟨hb0, hbne.symm⟩⟩
    · exact (h.2 (le_antisymm zero_isReal (XREAL_0.mul_isReal ha hb) h.1 (th131 ha hb ha0 hb0))).elim
  · have han : a <ᵉ ∅ := ⟨ha0, hane⟩
    rcases le_total zero_isReal hb with hb0 | hb0
    · have h1 := th131 hb ha hb0 ha0
      rw [XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1
      exact (h.2 (le_antisymm zero_isReal (XREAL_0.mul_isReal ha hb) h.1 h1)).elim
    · exact Or.inr ⟨han, ⟨hb0, hbne⟩⟩

/-- `XREAL_1:135` — `a ≤ 0 ∧ b ≤ 0 → 0 ≤ a / b`. -/
theorem th135 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hb0 : b ≤ᵉ ∅) : (∅ : TarskiSet.{u}) ≤ᵉ (a /ᶜ b) := by
  have hbi : XCMPLX_0.inv b ≤ᵉ ∅ :=
    (not_lt_iff_le zero_isReal (XREAL_0.inv_isReal hb)).mp
      (XREAL_0.inv_nonpos hb ((not_lt_iff_le zero_isReal hb).mpr hb0))
  exact th128 ha (XREAL_0.inv_isReal hb) ha0 hbi

/-- `XREAL_1:136` — `0 ≤ a ∧ 0 ≤ b → 0 ≤ a / b`. -/
theorem th136 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a /ᶜ b) := by
  have hbi : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_0.inv b :=
    (not_lt_iff_le (XREAL_0.inv_isReal hb) zero_isReal).mp
      (XREAL_0.inv_nonneg hb ((not_lt_iff_le hb zero_isReal).mpr hb0))
  exact th127 ha (XREAL_0.inv_isReal hb) ha0 hbi

/-- `XREAL_1:137` — `0 ≤ a ∧ b ≤ 0 → a / b ≤ 0`. -/
theorem th137 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : b ≤ᵉ ∅) : (a /ᶜ b) ≤ᵉ ∅ := by
  have hbi : XCMPLX_0.inv b ≤ᵉ ∅ :=
    (not_lt_iff_le zero_isReal (XREAL_0.inv_isReal hb)).mp
      (XREAL_0.inv_nonpos hb ((not_lt_iff_le zero_isReal hb).mpr hb0))
  exact th131 ha (XREAL_0.inv_isReal hb) ha0 hbi

/-- `XREAL_1:138` — `a ≤ 0 ∧ 0 ≤ b → a / b ≤ 0`. -/
theorem th138 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) : (a /ᶜ b) ≤ᵉ ∅ := by
  have hbi : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_0.inv b :=
    (not_lt_iff_le (XREAL_0.inv_isReal hb) zero_isReal).mp
      (XREAL_0.inv_nonneg hb ((not_lt_iff_le hb zero_isReal).mpr hb0))
  have h1 := th131 (XREAL_0.inv_isReal hb) ha hbi ha0
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC ha)] at h1; exact h1

/-- `XREAL_1:139` — `0 < a ∧ 0 < b → 0 < a / b`. -/
theorem th139 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    (∅ : TarskiSet.{u}) <ᵉ (a /ᶜ b) :=
  th129 ha (XREAL_0.inv_isReal hb) ha0 (XREAL_0.inv_positive hb hb0)

/-- `XREAL_1:140` — `a < 0 ∧ b < 0 → 0 < a / b`. -/
theorem th140 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb0 : b <ᵉ ∅) : (∅ : TarskiSet.{u}) <ᵉ (a /ᶜ b) :=
  th130 ha (XREAL_0.inv_isReal hb) ha0 (XREAL_0.inv_negative hb hb0)

/-- `XREAL_1:141` — `a < 0 ∧ 0 < b → a / b < 0`. -/
theorem th141 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) : (a /ᶜ b) <ᵉ ∅ := by
  have h1 := th132 (XREAL_0.inv_isReal hb) ha (XREAL_0.inv_positive hb hb0) ha0
  rw [XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal hb)) (rC ha)] at h1; exact h1

/-- `XREAL_1:142` — `a < 0 ∧ 0 < b → b / a < 0`. -/
theorem th142 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) : (b /ᶜ a) <ᵉ ∅ :=
  th132 hb (XREAL_0.inv_isReal ha) hb0 (XREAL_0.inv_negative ha ha0)

/-- `XREAL_1:143` — `a / b < 0 → (b < 0 ∧ 0 < a) ∨ (0 < b ∧ a < 0)`. -/
theorem th143 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (a /ᶜ b) <ᵉ ∅) :
    (b <ᵉ ∅ ∧ (∅ : TarskiSet.{u}) <ᵉ a) ∨ ((∅ : TarskiSet.{u}) <ᵉ b ∧ a <ᵉ ∅) := by
  rcases th133 ha (XREAL_0.inv_isReal hb) h with ⟨ha0, hbi⟩ | ⟨ha0, hbi⟩
  · exact Or.inl ⟨(th123 hb).mpr hbi, ha0⟩
  · exact Or.inr ⟨(th122 hb).mpr hbi, ha0⟩

/-- `XREAL_1:144` — `0 < a / b → (0 < b ∧ 0 < a) ∨ (b < 0 ∧ a < 0)`. -/
theorem th144 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (∅ : TarskiSet.{u}) <ᵉ (a /ᶜ b)) :
    ((∅ : TarskiSet.{u}) <ᵉ b ∧ (∅ : TarskiSet.{u}) <ᵉ a) ∨ (b <ᵉ ∅ ∧ a <ᵉ ∅) := by
  rcases th134 ha (XREAL_0.inv_isReal hb) h with ⟨ha0, hbi⟩ | ⟨ha0, hbi⟩
  · exact Or.inl ⟨(th122 hb).mpr hbi, ha0⟩
  · exact Or.inr ⟨(th123 hb).mpr hbi, ha0⟩

/-- `XREAL_1:145` — `a ≤ b → a < b + 1`. -/
theorem th145 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ b) : a <ᵉ (b +ᶜ FUNCT_3.one) :=
  lt_of_le_of_lt ha hb (XREAL_0.add_isReal hb one_isReal) h (lm9 one_isReal hb zero_lt_one)

/-- `XREAL_1:146` — `a - 1 < a`. -/
theorem th146 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (a -ᶜ FUNCT_3.one) <ᵉ a :=
  th44 one_isReal ha zero_lt_one

/-- `XREAL_1:147` — `a ≤ b → a - 1 < b`. -/
theorem th147 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ b) : (a -ᶜ FUNCT_3.one) <ᵉ b :=
  lt_of_lt_of_le (XREAL_0.sub_isReal ha one_isReal) ha hb (th146 ha) h

/-- `XREAL_1:148` — `-1 < a → 0 < 1 + a`. -/
theorem th148 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) <ᵉ a) :
    (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ a) := by
  have h1 := th62 ha one_isReal h
  rw [XCMPLX_0.add_comm (rC ha) (rC one_isReal)] at h1; exact h1

/-- `XREAL_1:149` — `a < 1 → 0 < 1 - a`. -/
theorem th149 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a <ᵉ FUNCT_3.one) : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one -ᶜ a) :=
  lm21 ha one_isReal h

/-- `XREAL_1:150` — `a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a * b = 1 → a = 1`. -/
theorem th150 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : a ≤ᵉ FUNCT_3.one) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (hb1 : b ≤ᵉ FUNCT_3.one)
    (hab : a *ᶜ b = FUNCT_3.one) : a = FUNCT_3.one := by
  have h1 := lm12 ha one_isReal hb ha1 hb0
  rw [hab, one_mul hb] at h1
  have hb_eq : b = FUNCT_3.one := le_antisymm hb one_isReal hb1 h1
  rw [hb_eq, mul_one ha] at hab
  exact hab

/-- `XREAL_1:151` — `0 ≤ a ∧ 1 ≤ b → a ≤ a * b`. -/
theorem th151 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb1 : FUNCT_3.one ≤ᵉ b) : a ≤ᵉ (a *ᶜ b) := by
  have h1 := lm12 one_isReal hb ha hb1 ha0
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:152` — `a ≤ 0 ∧ b ≤ 1 → a ≤ a * b`. -/
theorem th152 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hb1 : b ≤ᵉ FUNCT_3.one) : a ≤ᵉ (a *ᶜ b) := by
  have h1 := lm28 hb one_isReal ha hb1 ha0
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:153` — `0 ≤ a ∧ b ≤ 1 → a * b ≤ a`. -/
theorem th153 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb1 : b ≤ᵉ FUNCT_3.one) : (a *ᶜ b) ≤ᵉ a := by
  have h1 := lm12 hb one_isReal ha hb1 ha0
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:154` — `a ≤ 0 ∧ 1 ≤ b → a * b ≤ a`. -/
theorem th154 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hb1 : FUNCT_3.one ≤ᵉ b) : (a *ᶜ b) ≤ᵉ a := by
  have h1 := lm28 one_isReal hb ha hb1 ha0
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:155` — `0 < a ∧ 1 < b → a < a * b`. -/
theorem th155 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb1 : FUNCT_3.one <ᵉ b) : a <ᵉ (a *ᶜ b) := by
  have h1 := lm13 one_isReal hb ha ha0 hb1
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:156` — `a < 0 ∧ b < 1 → a < a * b`. -/
theorem th156 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb1 : b <ᵉ FUNCT_3.one) : a <ᵉ (a *ᶜ b) := by
  have h1 := lm24 hb one_isReal ha ha0 hb1
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:157` — `0 < a ∧ b < 1 → a * b < a`. -/
theorem th157 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb1 : b <ᵉ FUNCT_3.one) : (a *ᶜ b) <ᵉ a := by
  have h1 := lm13 hb one_isReal ha ha0 hb1
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:158` — `a < 0 ∧ 1 < b → a * b < a`. -/
theorem th158 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hb1 : FUNCT_3.one <ᵉ b) : (a *ᶜ b) <ᵉ a := by
  have h1 := lm24 one_isReal hb ha ha0 hb1
  rw [one_mul ha, XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1; exact h1

/-- `XREAL_1:159` — `1 ≤ a ∧ 1 ≤ b → 1 ≤ a * b`. -/
theorem th159 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hb1 : FUNCT_3.one ≤ᵉ b) : FUNCT_3.one ≤ᵉ (a *ᶜ b) :=
  le_trans one_isReal ha (XREAL_0.mul_isReal ha hb) ha1
    (th151 ha hb (le_trans zero_isReal one_isReal ha XREAL_0.lm8 ha1) hb1)

/-- `XREAL_1:160` — `0 ≤ a ∧ a ≤ 1 ∧ b ≤ 1 → a * b ≤ 1`. -/
theorem th160 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (ha1 : a ≤ᵉ FUNCT_3.one) (hb1 : b ≤ᵉ FUNCT_3.one) :
    (a *ᶜ b) ≤ᵉ FUNCT_3.one :=
  le_trans (XREAL_0.mul_isReal ha hb) ha one_isReal (th153 ha hb ha0 hb1) ha1

/-- `XREAL_1:161` — `1 < a ∧ 1 ≤ b → 1 < a * b`. -/
theorem th161 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one <ᵉ a) (hb1 : FUNCT_3.one ≤ᵉ b) : FUNCT_3.one <ᵉ (a *ᶜ b) :=
  lt_of_lt_of_le one_isReal ha (XREAL_0.mul_isReal ha hb) ha1
    (th151 ha hb (le_trans zero_isReal one_isReal ha XREAL_0.lm8 ha1.1) hb1)

/-- `XREAL_1:162` — `0 ≤ a ∧ a < 1 ∧ b ≤ 1 → a * b < 1`. -/
theorem th162 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) (hb1 : b ≤ᵉ FUNCT_3.one) :
    (a *ᶜ b) <ᵉ FUNCT_3.one :=
  lt_of_le_of_lt (XREAL_0.mul_isReal ha hb) ha one_isReal (th153 ha hb ha0 hb1) ha1

/-- `XREAL_1:163` — `a ≤ -1 ∧ b ≤ -1 → 1 ≤ a * b`. -/
theorem th163 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : a ≤ᵉ (-ᶜ FUNCT_3.one)) (hb1 : b ≤ᵉ (-ᶜ FUNCT_3.one)) :
    FUNCT_3.one ≤ᵉ (a *ᶜ b) := by
  have h1 := th67 (XREAL_0.neg_isReal one_isReal) ha (XREAL_0.neg_isReal one_isReal) hb
    XREAL_0.lm13.1 ha1 XREAL_0.lm13.1 hb1
  rw [XCMPLX_1.th176 (rC one_isReal) (rC one_isReal), one_mul one_isReal] at h1
  exact h1

/-- `XREAL_1:164` — `a < -1 ∧ b ≤ -1 → 1 < a * b`. -/
theorem th164 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : a <ᵉ (-ᶜ FUNCT_3.one)) (hb1 : b ≤ᵉ (-ᶜ FUNCT_3.one)) :
    FUNCT_3.one <ᵉ (a *ᶜ b) := by
  have h1 := th70 (XREAL_0.neg_isReal one_isReal) hb (XREAL_0.neg_isReal one_isReal) ha
    XREAL_0.lm13 hb1 XREAL_0.lm13 ha1
  rw [XCMPLX_1.th176 (rC one_isReal) (rC one_isReal), one_mul one_isReal,
      XCMPLX_0.mul_comm (rC hb) (rC ha)] at h1
  exact h1

/-- `XREAL_1:165` — `a ≤ 0 ∧ -1 ≤ a ∧ -1 ≤ b → a * b ≤ 1`. -/
theorem th165 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (ha1 : (-ᶜ FUNCT_3.one) ≤ᵉ a) (hb1 : (-ᶜ FUNCT_3.one) ≤ᵉ b) :
    (a *ᶜ b) ≤ᵉ FUNCT_3.one := by
  have h1 := lm28 (XREAL_0.neg_isReal one_isReal) hb ha hb1 ha0
  rw [XCMPLX_0.mul_comm (rC hb) (rC ha), XCMPLX_1.th174 (rC one_isReal) (rC ha),
      one_mul ha] at h1
  have h2 := th26 ha one_isReal ha1
  exact le_trans (XREAL_0.mul_isReal ha hb) (XREAL_0.neg_isReal ha) one_isReal h1 h2

/-- `XREAL_1:166` — `a ≤ 0 ∧ -1 < a ∧ -1 ≤ b → a * b < 1`. -/
theorem th166 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (ha1 : (-ᶜ FUNCT_3.one) <ᵉ a) (hb1 : (-ᶜ FUNCT_3.one) ≤ᵉ b) :
    (a *ᶜ b) <ᵉ FUNCT_3.one := by
  have h1 := lm28 (XREAL_0.neg_isReal one_isReal) hb ha hb1 ha0
  rw [XCMPLX_0.mul_comm (rC hb) (rC ha), XCMPLX_1.th174 (rC one_isReal) (rC ha),
      one_mul ha] at h1
  have h2 : (-ᶜ a) <ᵉ FUNCT_3.one := ⟨th26 ha one_isReal ha1.1, fun heq => ha1.2 (by
    have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC ha)] at this; exact this.symm)⟩
  exact lt_of_le_of_lt (XREAL_0.mul_isReal ha hb) (XREAL_0.neg_isReal ha) one_isReal h1 h2

/-- `XREAL_1:167` — `(∀ a, 1 < a → c ≤ b * a) → c ≤ b`. -/
theorem th167 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → FUNCT_3.one <ᵉ a → c ≤ᵉ (b *ᶜ a)) :
    c ≤ᵉ b := by
  have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    rw [two_eq]; exact lm9 one_isReal one_isReal zero_lt_one
  rcases le_total hb zero_isReal with hb0 | hb0
  · by_cases heq : b = ∅
    · have h2 := h XCMPLX_1.two two_isReal h12
      rw [heq, zero_mul two_isReal] at h2; rw [heq]; exact h2
    · have hblt : b <ᵉ ∅ := ⟨hb0, heq⟩
      exact le_trans hc (XREAL_0.mul_isReal hb two_isReal) hb (h XCMPLX_1.two two_isReal h12)
        (th158 hb two_isReal hblt h12).1
  · by_cases heq : b = ∅
    · have h2 := h XCMPLX_1.two two_isReal h12
      rw [heq, zero_mul two_isReal] at h2; rw [heq]; exact h2
    · have hbpos : (∅ : TarskiSet.{u}) <ᵉ b := ⟨hb0, fun h0 => heq h0.symm⟩
      rw [← not_lt_iff_le hb hc]
      intro hbc
      obtain ⟨d, hd, hbd, hdc⟩ := th5 hb hc hbc
      have h1d : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (d /ᶜ b) := by
        have := th81 one_isReal hb hd hbpos (by rw [one_mul hb]; exact hbd)
        exact this
      have hle := h (d /ᶜ b) (XREAL_0.div_isReal hd hb) h1d
      rw [XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.div_isReal hd hb)),
          XCMPLX_1.th87 (rC hd) (rC hb) heq] at hle
      exact hdc.2 (le_antisymm hd hc hdc.1 hle)

/-- `XREAL_1:168` — `(∀ a, 0 < a ∧ a < 1 → b * a ≤ c) → b ≤ c`. -/
theorem th168 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → (∅ : TarskiSet.{u}) <ᵉ a → a <ᵉ FUNCT_3.one → (b *ᶜ a) ≤ᵉ c) :
    b ≤ᵉ c := by
  have hhalf_pos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ XCMPLX_1.two) :=
    th139 one_isReal two_isReal zero_lt_one zero_lt_two
  have hhalf_lt1 : (FUNCT_3.one /ᶜ XCMPLX_1.two) <ᵉ FUNCT_3.one := lm27 one_isReal zero_lt_one
  rcases le_total hb zero_isReal with hb0 | hb0
  · by_cases heq : b = ∅
    · have h2 := h (FUNCT_3.one /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal one_isReal two_isReal) hhalf_pos hhalf_lt1
      rw [heq, zero_mul (XREAL_0.div_isReal one_isReal two_isReal)] at h2
      rw [heq]; exact h2
    · have hblt : b <ᵉ ∅ := ⟨hb0, heq⟩
      exact le_trans hb (XREAL_0.mul_isReal hb (XREAL_0.div_isReal one_isReal two_isReal)) hc
        (th156 hb (XREAL_0.div_isReal one_isReal two_isReal) hblt hhalf_lt1).1
        (h (FUNCT_3.one /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal one_isReal two_isReal) hhalf_pos hhalf_lt1)
  · by_cases heq : b = ∅
    · have h2 := h (FUNCT_3.one /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal one_isReal two_isReal) hhalf_pos hhalf_lt1
      rw [heq, zero_mul (XREAL_0.div_isReal one_isReal two_isReal)] at h2
      rw [heq]; exact h2
    · have hbpos : (∅ : TarskiSet.{u}) <ᵉ b := ⟨hb0, fun h0 => heq h0.symm⟩
      rw [← not_lt_iff_le hc hb]
      intro hcb
      rcases le_total hc zero_isReal with hc0 | hc0
      · have h1 := h (FUNCT_3.one /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal one_isReal two_isReal) hhalf_pos hhalf_lt1
        have hpos := th129 hb (XREAL_0.div_isReal one_isReal two_isReal) hbpos hhalf_pos
        exact hpos.2 (le_antisymm zero_isReal (XREAL_0.mul_isReal hb (XREAL_0.div_isReal one_isReal two_isReal))
          hpos.1 (le_trans (XREAL_0.mul_isReal hb (XREAL_0.div_isReal one_isReal two_isReal)) hc zero_isReal h1 hc0))
      · obtain ⟨d, hd, hcd, hdb⟩ := th5 hc hb hcb
        have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := lt_of_le_of_lt zero_isReal hc hd hc0 hcd
        have hd0 : (∅ : TarskiSet.{u}) <ᵉ (d /ᶜ b) := th139 hd hb hdpos hbpos
        have hd1 : (d /ᶜ b) <ᵉ FUNCT_3.one := by
          have := th83 one_isReal hb hd hbpos (by rw [one_mul hb]; exact hdb)
          exact this
        have hle := h (d /ᶜ b) (XREAL_0.div_isReal hd hb) hd0 hd1
        rw [XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.div_isReal hd hb)),
            XCMPLX_1.th87 (rC hd) (rC hb) heq] at hle
        exact hcd.2 (le_antisymm hc hd hcd.1 hle)

/-- `XREAL_1:169` — `(∀ a, 0 < a ∧ a < 1 → b ≤ a * c) → b ≤ 0`. -/
theorem th169 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → (∅ : TarskiSet.{u}) <ᵉ a → a <ᵉ FUNCT_3.one → b ≤ᵉ (a *ᶜ c)) :
    b ≤ᵉ ∅ := by
  have hhalf_pos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ XCMPLX_1.two) :=
    th139 one_isReal two_isReal zero_lt_one zero_lt_two
  have hhalf_lt1 : (FUNCT_3.one /ᶜ XCMPLX_1.two) <ᵉ FUNCT_3.one := lm27 one_isReal zero_lt_one
  rcases le_total hc zero_isReal with hc0 | hc0
  · have h1 := h (FUNCT_3.one /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal one_isReal two_isReal) hhalf_pos hhalf_lt1
    have h2 := th131 (XREAL_0.div_isReal one_isReal two_isReal) hc hhalf_pos.1 hc0
    exact le_trans hb (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal two_isReal) hc) zero_isReal h1 h2
  · by_cases hc_eq : c = ∅
    · have h1 := h (FUNCT_3.one /ᶜ XCMPLX_1.two) (XREAL_0.div_isReal one_isReal two_isReal) hhalf_pos hhalf_lt1
      rw [hc_eq, mul_zero (XREAL_0.div_isReal one_isReal two_isReal)] at h1; exact h1
    · have hcpos : (∅ : TarskiSet.{u}) <ᵉ c := ⟨hc0, fun h0 => hc_eq h0.symm⟩
      rw [← not_lt_iff_le zero_isReal hb]
      intro hbpos
      -- pick a = (min b c) / (2 * c)
      -- or simply: pick a = b / (2 * (b + c)), so 0 < a < 1 and a * c < b!
      have hbc_pos : (∅ : TarskiSet.{u}) <ᵉ (b +ᶜ c) := th34 hb hc hbpos.1 hcpos
      have hden_pos : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two *ᶜ (b +ᶜ c)) :=
        th129 two_isReal (XREAL_0.add_isReal hb hc) zero_lt_two hbc_pos
      let a := b /ᶜ (XCMPLX_1.two *ᶜ (b +ᶜ c))
      have haR : XREAL_0.isReal a :=
        XREAL_0.div_isReal hb (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc))
      have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a := th139 hb (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc)) hbpos hden_pos
      have hb_lt_bc : b <ᵉ (b +ᶜ c) := lm9 hc hb hcpos
      have hbc_lt_den : (b +ᶜ c) <ᵉ (XCMPLX_1.two *ᶜ (b +ᶜ c)) := by
        rw [XCMPLX_0.mul_comm (rC two_isReal) (rC (XREAL_0.add_isReal hb hc))]
        exact th155 (XREAL_0.add_isReal hb hc) two_isReal hbc_pos (by rw [two_eq]; exact lm9 one_isReal one_isReal zero_lt_one)
      have hb_lt_den : b <ᵉ (XCMPLX_1.two *ᶜ (b +ᶜ c)) :=
        lt_trans hb (XREAL_0.add_isReal hb hc) (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc)) hb_lt_bc hbc_lt_den
      have ha_lt1 : a <ᵉ FUNCT_3.one := by
        exact th83 one_isReal (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc)) hb hden_pos
          (by rw [one_mul (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc))]; exact hb_lt_den)
      have hle := h a haR ha_pos ha_lt1
      -- Show a * c < b: since c < 2 * (b + c), c / (2 * (b + c)) < 1, so b * (c / (2 * (b + c))) < b
      have hc_lt_den : c <ᵉ (XCMPLX_1.two *ᶜ (b +ᶜ c)) :=
        lt_trans hc (XREAL_0.add_isReal hb hc) (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc))
          (by rw [XCMPLX_0.add_comm (rC hb) (rC hc)]; exact lm9 hb hc hbpos) hbc_lt_den
      have hcden_lt1 : (c /ᶜ (XCMPLX_1.two *ᶜ (b +ᶜ c))) <ᵉ FUNCT_3.one :=
        th83 one_isReal (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc)) hc hden_pos
          (by rw [one_mul (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc))]; exact hc_lt_den)
      have hac_lt_b : (a *ᶜ c) <ᵉ b := by
        have hmul := th157 hb (XREAL_0.div_isReal hc (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc))) hbpos hcden_lt1
        have heq : a *ᶜ c = b *ᶜ (c /ᶜ (XCMPLX_1.two *ᶜ (b +ᶜ c))) := by
          change (b *ᶜ XCMPLX_0.inv (XCMPLX_1.two *ᶜ (b +ᶜ c))) *ᶜ c =
                 b *ᶜ (c *ᶜ XCMPLX_0.inv (XCMPLX_1.two *ᶜ (b +ᶜ c)))
          rw [← XCMPLX_1.th4 (rC hb) (rC (XREAL_0.inv_isReal (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc)))) (rC hc),
              XCMPLX_0.mul_comm (rC (XREAL_0.inv_isReal (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hb hc)))) (rC hc)]
        rw [heq]; exact hmul
      exact hac_lt_b.2 (le_antisymm (XREAL_0.mul_isReal haR hc) hb hac_lt_b.1 hle)

/-- `XREAL_1:170` — `0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ d * a + (1 - d) * b = 0 → (d = 0 ∧ b = 0) ∨ (d = 1 ∧ a = 0) ∨ (a = 0 ∧ b = 0)`. -/
theorem th170 {a b d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (h : (d *ᶜ a) +ᶜ ((FUNCT_3.one -ᶜ d) *ᶜ b) = ∅) :
    (d = ∅ ∧ b = ∅) ∨ (d = FUNCT_3.one ∧ a = ∅) ∨ (a = ∅ ∧ b = ∅) := by
  have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1
  have hda : d = ∅ ∨ a = ∅ :=
    th71 hd (XREAL_0.sub_isReal one_isReal hd) ha hb hd0 h1d0 ha0 hb0 h
  have h1db : (FUNCT_3.one -ᶜ d) = ∅ ∨ b = ∅ := by
    rw [XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd ha)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb))] at h
    exact th71 (XREAL_0.sub_isReal one_isReal hd) hd hb ha h1d0 hd0 hb0 ha0 h
  rcases hda with rfl | rfl
  · rcases h1db with h10 | rfl
    · rw [sub_zero one_isReal] at h10
      exact (zero_ne_one h10.symm).elim
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases h1db with h10 | rfl
    · have hd_eq : d = FUNCT_3.one := (sub_eq_zero_imp one_isReal hd h10).symm
      exact Or.inr (Or.inl ⟨hd_eq, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- `XREAL_1:171` — `0 ≤ d ∧ a ≤ b → a ≤ (1 - d) * a + d * b`. -/
theorem th171 {a b d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hab : a ≤ᵉ b) :
    a ≤ᵉ (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b)) := by
  have h1 := lm12 ha hb hd hab hd0
  rw [XCMPLX_0.mul_comm (rC ha) (rC hd), XCMPLX_0.mul_comm (rC hb) (rC hd)] at h1
  have h2 := lm5 (XREAL_0.mul_isReal hd ha) (XREAL_0.mul_isReal hd hb)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha) h1
  rw [XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd ha)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)),
      XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd hb)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)),
      ← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
      ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h2
  exact h2

/-- `XREAL_1:172` — `d ≤ 1 ∧ a ≤ b → (1 - d) * a + d * b ≤ b`. -/
theorem th172 {a b d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hd : XREAL_0.isReal d)
    (hd1 : d ≤ᵉ FUNCT_3.one) (hab : a ≤ᵉ b) :
    (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b)) ≤ᵉ b := by
  have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1
  have h1 := lm12 ha hb (XREAL_0.sub_isReal one_isReal hd) hab h1d0
  rw [XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd)),
      XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
  have h2 := lm5 (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)
    (XREAL_0.mul_isReal hd hb) h1
  rw [← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd hb,
      ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul hb] at h2
  exact h2

/-- `XREAL_1:173` — `0 ≤ d ∧ d ≤ 1 ∧ a ≤ b ∧ a ≤ c → a ≤ (1 - d) * b + d * c`. -/
theorem th173 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (hab : a ≤ᵉ b) (hac : a ≤ᵉ c) :
    a ≤ᵉ (((FUNCT_3.one -ᶜ d) *ᶜ b) +ᶜ (d *ᶜ c)) := by
  have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1
  have h1 := lm12 ha hb (XREAL_0.sub_isReal one_isReal hd) hab h1d0
  have h2 := lm12 ha hc hd hac hd0
  rw [XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd)),
      XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
  rw [XCMPLX_0.mul_comm (rC ha) (rC hd), XCMPLX_0.mul_comm (rC hc) (rC hd)] at h2
  have h3 := lm6 (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)
    (XREAL_0.mul_isReal hd ha) (XREAL_0.mul_isReal hd hc) h1 h2
  rw [← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
      ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h3
  exact h3

/-- `XREAL_1:174` — `0 ≤ d ∧ d ≤ 1 ∧ b ≤ a ∧ c ≤ a → (1 - d) * b + d * c ≤ a`. -/
theorem th174 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (hba : b ≤ᵉ a) (hca : c ≤ᵉ a) :
    (((FUNCT_3.one -ᶜ d) *ᶜ b) +ᶜ (d *ᶜ c)) ≤ᵉ a := by
  have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1
  have h1 := lm12 hb ha (XREAL_0.sub_isReal one_isReal hd) hba h1d0
  have h2 := lm12 hc ha hd hca hd0
  rw [XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd)),
      XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
  rw [XCMPLX_0.mul_comm (rC hc) (rC hd), XCMPLX_0.mul_comm (rC ha) (rC hd)] at h2
  have h3 := lm6 (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)
    (XREAL_0.mul_isReal hd hc) (XREAL_0.mul_isReal hd ha) h1 h2
  rw [← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
      ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h3
  exact h3

/-- `XREAL_1:175` — `0 ≤ d ∧ d ≤ 1 ∧ a < b ∧ a < c → a < (1 - d) * b + d * c`. -/
theorem th175 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (hab : a <ᵉ b) (hac : a <ᵉ c) :
    a <ᵉ (((FUNCT_3.one -ᶜ d) *ᶜ b) +ᶜ (d *ᶜ c)) := by
  by_cases hd_eq : d = ∅
  · rw [hd_eq, sub_zero one_isReal, one_mul hb,
        zero_mul hc, add_zero hb]
    exact hab
  · have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := ⟨hd0, fun h => hd_eq h.symm⟩
    have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1
    have h1 := lm12 ha hb (XREAL_0.sub_isReal one_isReal hd) hab.1 h1d0
    have h2 := lm13 ha hc hd hdpos hac
    rw [XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd)),
        XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
    rw [XCMPLX_0.mul_comm (rC ha) (rC hd), XCMPLX_0.mul_comm (rC hc) (rC hd)] at h2
    have h3 := lm8 (XREAL_0.mul_isReal hd ha) (XREAL_0.mul_isReal hd hc)
      (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)
      (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb) h2 h1
    rw [XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd ha)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)),
        XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd hc)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)),
        ← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
        ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h3
    exact h3

/-- `XREAL_1:176` — `0 ≤ d ∧ d ≤ 1 ∧ b < a ∧ c < a → (1 - d) * b + d * c < a`. -/
theorem th176 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (hba : b <ᵉ a) (hca : c <ᵉ a) :
    (((FUNCT_3.one -ᶜ d) *ᶜ b) +ᶜ (d *ᶜ c)) <ᵉ a := by
  by_cases hd_eq : d = ∅
  · rw [hd_eq, sub_zero one_isReal, one_mul hb,
        zero_mul hc, add_zero hb]
    exact hba
  · have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := ⟨hd0, fun h => hd_eq h.symm⟩
    have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1
    have h1 := lm12 hb ha (XREAL_0.sub_isReal one_isReal hd) hba.1 h1d0
    have h2 := lm13 hc ha hd hdpos hca
    rw [XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd)),
        XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
    rw [XCMPLX_0.mul_comm (rC hc) (rC hd), XCMPLX_0.mul_comm (rC ha) (rC hd)] at h2
    have h3 := lm8 (XREAL_0.mul_isReal hd hc) (XREAL_0.mul_isReal hd ha)
      (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)
      (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha) h2 h1
    rw [XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd hc)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)),
        XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd ha)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)),
        ← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
        ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h3
    exact h3

/-- `XREAL_1:177` — `0 < d ∧ d < 1 ∧ a ≤ b ∧ a < c → a < (1 - d) * b + d * c`. -/
theorem th177 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) <ᵉ d) (hd1 : d <ᵉ FUNCT_3.one)
    (hab : a ≤ᵉ b) (hac : a <ᵉ c) :
    a <ᵉ (((FUNCT_3.one -ᶜ d) *ᶜ b) +ᶜ (d *ᶜ c)) := by
  have h1d0 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ d) := lm22 hd one_isReal hd1.1
  have h1 := lm12 ha hb (XREAL_0.sub_isReal one_isReal hd) hab h1d0
  have h2 := lm13 ha hc hd hd0 hac
  rw [XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd)),
      XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
  rw [XCMPLX_0.mul_comm (rC ha) (rC hd), XCMPLX_0.mul_comm (rC hc) (rC hd)] at h2
  have h3 := lm8 (XREAL_0.mul_isReal hd ha) (XREAL_0.mul_isReal hd hc)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb) h2 h1
  rw [XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd ha)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)),
      XCMPLX_0.add_comm (rC (XREAL_0.mul_isReal hd hc)) (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)),
      ← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
      ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h3
  exact h3

/-- `XREAL_1:178` — `0 < d ∧ d < 1 ∧ b < a ∧ c ≤ a → (1 - d) * b + d * c < a`. -/
theorem th178 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) <ᵉ d) (hd1 : d <ᵉ FUNCT_3.one)
    (hba : b <ᵉ a) (hca : c ≤ᵉ a) :
    (((FUNCT_3.one -ᶜ d) *ᶜ b) +ᶜ (d *ᶜ c)) <ᵉ a := by
  have h1d0 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one -ᶜ d) := lm21 hd one_isReal hd1
  have h1 := lm13 hb ha (XREAL_0.sub_isReal one_isReal hd) h1d0 hba
  have h2 := lm12 hc ha hd hca hd0.1
  rw [XCMPLX_0.mul_comm (rC hb) (rC (XREAL_0.sub_isReal one_isReal hd)),
      XCMPLX_0.mul_comm (rC ha) (rC (XREAL_0.sub_isReal one_isReal hd))] at h1
  rw [XCMPLX_0.mul_comm (rC hc) (rC hd), XCMPLX_0.mul_comm (rC ha) (rC hd)] at h2
  have h3 := lm8 (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) hb)
    (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)
    (XREAL_0.mul_isReal hd hc) (XREAL_0.mul_isReal hd ha) h1 h2
  rw [← right_distrib (XREAL_0.sub_isReal one_isReal hd) hd ha,
      ← XCMPLX_1.th27 (rC one_isReal) (rC hd), one_mul ha] at h3
  exact h3

/-- `XREAL_1:179` — `0 ≤ d ∧ d ≤ 1 ∧ a ≤ (1 - d) * a + d * b ∧ b < (1 - d) * a + d * b → d = 0`. -/
theorem th179 {a b d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (h1 : a ≤ᵉ (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b)))
    (h2 : b <ᵉ (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b))) : d = ∅ := by
  refine Classical.byContradiction fun hne => ?_
  have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := ⟨hd0, fun h => hne h.symm⟩
  -- Rewrite (1 - d) * a + d * b = a + d * (b - a)
  have hrew : ((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b) = a +ᶜ (d *ᶜ (b -ᶜ a)) := by
    rw [XCMPLX_0.mul_comm (rC (XREAL_0.sub_isReal one_isReal hd)) (rC ha),
        XCMPLX_1.th40 (rC ha) (rC one_isReal) (rC hd), mul_one ha,
        XCMPLX_0.mul_comm (rC ha) (rC hd),
        XCMPLX_1.th40 (rC hd) (rC hb) (rC ha)]
    change (a +ᶜ (-ᶜ (d *ᶜ a))) +ᶜ (d *ᶜ b) = a +ᶜ ((d *ᶜ b) +ᶜ (-ᶜ (d *ᶜ a)))
    rw [← XCMPLX_1.th1 (rC ha) (rC (XREAL_0.neg_isReal (XREAL_0.mul_isReal hd ha))) (rC (XREAL_0.mul_isReal hd hb)),
        XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal (XREAL_0.mul_isReal hd ha))) (rC (XREAL_0.mul_isReal hd hb))]
  rw [hrew] at h1
  have hda : (∅ : TarskiSet.{u}) ≤ᵉ (d *ᶜ (b -ᶜ a)) := by
    have := lm22 ha (XREAL_0.add_isReal ha (XREAL_0.mul_isReal hd (XREAL_0.sub_isReal hb ha))) h1
    rw [XCMPLX_0.add_comm (rC ha) (rC (XREAL_0.mul_isReal hd (XREAL_0.sub_isReal hb ha))),
        ← XCMPLX_1.th26 (rC (XREAL_0.mul_isReal hd (XREAL_0.sub_isReal hb ha))) (rC ha)] at this
    exact this
  have hab : a ≤ᵉ b := by
    rw [← not_lt_iff_le hb ha]
    intro hba
    have hneg := XREAL_0.lm18 hd (XREAL_0.sub_isReal hb ha) hdpos (lm23 hb ha hba)
    exact hneg.2 (le_antisymm (XREAL_0.mul_isReal hd (XREAL_0.sub_isReal hb ha)) zero_isReal hneg.1 hda)
  have hle_b := th172 ha hb hd hd1 hab
  exact h2.2 (le_antisymm hb (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha) (XREAL_0.mul_isReal hd hb)) h2.1 hle_b)

/-- `XREAL_1:180` — `0 ≤ d ∧ d ≤ 1 ∧ (1 - d) * a + d * b ≤ a ∧ (1 - d) * a + d * b < b → d = 0`. -/
theorem th180 {a b d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hd : XREAL_0.isReal d)
    (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) (hd1 : d ≤ᵉ FUNCT_3.one)
    (h1 : (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b)) ≤ᵉ a)
    (h2 : (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b)) <ᵉ b) : d = ∅ := by
  have h1' := lm14 (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha) (XREAL_0.mul_isReal hd hb)) ha h1
  have h2' : (-ᶜ b) <ᵉ (-ᶜ (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b))) :=
    ⟨lm14 (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha) (XREAL_0.mul_isReal hd hb)) hb h2.1,
     fun heq => h2.2 (by
       have := congrArg XCMPLX_0.neg heq
       rw [XCMPLX_0.neg_involutive (rC hb),
           XCMPLX_0.neg_involutive (rC (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha) (XREAL_0.mul_isReal hd hb)))] at this
       exact this.symm)⟩
  have hneg_eq : (-ᶜ (((FUNCT_3.one -ᶜ d) *ᶜ a) +ᶜ (d *ᶜ b))) =
      ((FUNCT_3.one -ᶜ d) *ᶜ (-ᶜ a)) +ᶜ (d *ᶜ (-ᶜ b)) := by
    rw [XCMPLX_1.th160 (rC (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha)) (rC (XREAL_0.mul_isReal hd hb))]
    change (-ᶜ (d *ᶜ b)) +ᶜ (-ᶜ ((FUNCT_3.one -ᶜ d) *ᶜ a)) = _
    rw [XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal (XREAL_0.mul_isReal hd hb)))
          (rC (XREAL_0.neg_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal one_isReal hd) ha))),
        ← mul_neg_eq (XREAL_0.sub_isReal one_isReal hd) ha,
        ← mul_neg_eq hd hb]
  rw [hneg_eq] at h1' h2'
  exact th179 (XREAL_0.neg_isReal ha) (XREAL_0.neg_isReal hb) hd hd0 hd1 h1' h2'

/-- `XREAL_1:181` — `0 < a ∧ a ≤ b → 1 ≤ b / a`. -/
theorem th181 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a ≤ᵉ b) : FUNCT_3.one ≤ᵉ (b /ᶜ a) :=
  th77 one_isReal ha hb ha0 (by rw [one_mul ha]; exact hab)

/-- `XREAL_1:182` — `a < 0 ∧ b ≤ a → 1 ≤ b / a`. -/
theorem th182 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hba : b ≤ᵉ a) : FUNCT_3.one ≤ᵉ (b /ᶜ a) :=
  th80 one_isReal ha hb ha0 (by rw [one_mul ha]; exact hba)

/-- `XREAL_1:183` — `0 ≤ a ∧ a ≤ b → a / b ≤ 1`. -/
theorem th183 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a ≤ᵉ b) : (a /ᶜ b) ≤ᵉ FUNCT_3.one :=
  lm37 ha hb hab ha0

/-- `XREAL_1:184` — `b ≤ a ∧ a ≤ 0 → a / b ≤ 1`. -/
theorem th184 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : b ≤ᵉ a) (ha0 : a ≤ᵉ ∅) : (a /ᶜ b) ≤ᵉ FUNCT_3.one := by
  by_cases hb0 : b = ∅
  · rw [hb0, XCMPLX_1.th49 (rC ha)]; exact XREAL_0.lm8
  · have hblt : b <ᵉ ∅ := ⟨le_trans hb ha zero_isReal hba ha0, hb0⟩
    exact th78 one_isReal hb ha hblt (by rw [one_mul hb]; exact hba)

/-- `XREAL_1:185` — `0 ≤ a ∧ b ≤ a → b / a ≤ 1`. -/
theorem th185 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hba : b ≤ᵉ a) : (b /ᶜ a) ≤ᵉ FUNCT_3.one :=
  lm38 ha hb hba ha0

/-- `XREAL_1:186` — `a ≤ 0 ∧ a ≤ b → b / a ≤ 1`. -/
theorem th186 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hab : a ≤ᵉ b) : (b /ᶜ a) ≤ᵉ FUNCT_3.one := by
  by_cases h0 : a = ∅
  · rw [h0, XCMPLX_1.th49 (rC hb)]; exact XREAL_0.lm8
  · exact th78 one_isReal ha hb ⟨ha0, h0⟩ (by rw [one_mul ha]; exact hab)

/-- `XREAL_1:187` — `0 < a ∧ a < b → 1 < b / a`. -/
theorem th187 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) : FUNCT_3.one <ᵉ (b /ᶜ a) :=
  th81 one_isReal ha hb ha0 (by rw [one_mul ha]; exact hab)

/-- `XREAL_1:188` — `a < 0 ∧ b < a → 1 < b / a`. -/
theorem th188 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hba : b <ᵉ a) : FUNCT_3.one <ᵉ (b /ᶜ a) :=
  th84 one_isReal ha hb ha0 (by rw [one_mul ha]; exact hba)

/-- `XREAL_1:189` — `0 ≤ a ∧ a < b → a / b < 1`. -/
theorem th189 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a <ᵉ b) : (a /ᶜ b) <ᵉ FUNCT_3.one :=
  th83 one_isReal hb ha (lt_of_le_of_lt zero_isReal ha hb ha0 hab) (by rw [one_mul hb]; exact hab)

/-- `XREAL_1:190` — `a ≤ 0 ∧ b < a → a / b < 1`. -/
theorem th190 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a ≤ᵉ ∅) (hba : b <ᵉ a) : (a /ᶜ b) <ᵉ FUNCT_3.one :=
  th82 one_isReal hb ha (lt_of_lt_of_le hb ha zero_isReal hba ha0) (by rw [one_mul hb]; exact hba)

/-- `XREAL_1:191` — `0 < a ∧ b < a → b / a < 1`. -/
theorem th191 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hba : b <ᵉ a) : (b /ᶜ a) <ᵉ FUNCT_3.one :=
  th83 one_isReal ha hb ha0 (by rw [one_mul ha]; exact hba)

/-- `XREAL_1:192` — `a < 0 ∧ a < b → b / a < 1`. -/
theorem th192 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : a <ᵉ ∅) (hab : a <ᵉ b) : (b /ᶜ a) <ᵉ FUNCT_3.one :=
  th82 one_isReal ha hb ha0 (by rw [one_mul ha]; exact hab)

/-- `XREAL_1:193` — `0 ≤ b ∧ -b ≤ a → -1 ≤ a / b`. -/
theorem th193 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (h : (-ᶜ b) ≤ᵉ a) : (-ᶜ FUNCT_3.one) ≤ᵉ (a /ᶜ b) := by
  by_cases h0 : b = ∅
  · rw [h0, XCMPLX_1.th49 (rC ha)]; exact XREAL_0.lm13.1
  · exact th77 (XREAL_0.neg_isReal one_isReal) hb ha ⟨hb0, fun e => h0 e.symm⟩
      (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:194` — `0 ≤ b ∧ -a ≤ b → -1 ≤ a / b`. -/
theorem th194 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) (h : (-ᶜ a) ≤ᵉ b) : (-ᶜ FUNCT_3.one) ≤ᵉ (a /ᶜ b) :=
  th193 ha hb hb0 (th26 hb ha h)

/-- `XREAL_1:195` — `b ≤ 0 ∧ a ≤ -b → -1 ≤ a / b`. -/
theorem th195 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b ≤ᵉ ∅) (h : a ≤ᵉ (-ᶜ b)) : (-ᶜ FUNCT_3.one) ≤ᵉ (a /ᶜ b) := by
  by_cases h0 : b = ∅
  · rw [h0, XCMPLX_1.th49 (rC ha)]; exact XREAL_0.lm13.1
  · exact th80 (XREAL_0.neg_isReal one_isReal) hb ha ⟨hb0, h0⟩
      (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:196` — `b ≤ 0 ∧ b ≤ -a → -1 ≤ a / b`. -/
theorem th196 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b ≤ᵉ ∅) (h : b ≤ᵉ (-ᶜ a)) : (-ᶜ FUNCT_3.one) ≤ᵉ (a /ᶜ b) :=
  th195 ha hb hb0 (th25 hb ha h)

/-- `XREAL_1:197` — `0 < b ∧ -b < a → -1 < a / b`. -/
theorem th197 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : (-ᶜ b) <ᵉ a) : (-ᶜ FUNCT_3.one) <ᵉ (a /ᶜ b) :=
  th81 (XREAL_0.neg_isReal one_isReal) hb ha hb0
    (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:198` — `0 < b ∧ -a < b → -1 < a / b`. -/
theorem th198 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : (-ᶜ a) <ᵉ b) : (-ᶜ FUNCT_3.one) <ᵉ (a /ᶜ b) :=
  th197 ha hb hb0 ⟨th26 hb ha h.1, fun heq => h.2 (by
    have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC hb)] at this; exact this.symm)⟩

/-- `XREAL_1:199` — `b < 0 ∧ a < -b → -1 < a / b`. -/
theorem th199 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (h : a <ᵉ (-ᶜ b)) : (-ᶜ FUNCT_3.one) <ᵉ (a /ᶜ b) :=
  th84 (XREAL_0.neg_isReal one_isReal) hb ha hb0
    (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:200` — `b < 0 ∧ b < -a → -1 < a / b`. -/
theorem th200 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (h : b <ᵉ (-ᶜ a)) : (-ᶜ FUNCT_3.one) <ᵉ (a /ᶜ b) :=
  th199 ha hb hb0 ⟨th25 hb ha h.1, fun heq => h.2 (by
    have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC hb)] at this; exact this.symm)⟩

/-- `XREAL_1:201` — `0 < b ∧ a ≤ -b → a / b ≤ -1`. -/
theorem th201 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : a ≤ᵉ (-ᶜ b)) : (a /ᶜ b) ≤ᵉ (-ᶜ FUNCT_3.one) :=
  th79 (XREAL_0.neg_isReal one_isReal) hb ha hb0
    (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:202` — `0 < b ∧ b ≤ -a → a / b ≤ -1`. -/
theorem th202 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : b ≤ᵉ (-ᶜ a)) : (a /ᶜ b) ≤ᵉ (-ᶜ FUNCT_3.one) :=
  th201 ha hb hb0 (th25 hb ha h)

/-- `XREAL_1:203` — `b < 0 ∧ -b ≤ a → a / b ≤ -1`. -/
theorem th203 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (h : (-ᶜ b) ≤ᵉ a) : (a /ᶜ b) ≤ᵉ (-ᶜ FUNCT_3.one) :=
  th78 (XREAL_0.neg_isReal one_isReal) hb ha hb0
    (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:204` — `b < 0 ∧ -a ≤ b → a / b ≤ -1`. -/
theorem th204 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (h : (-ᶜ a) ≤ᵉ b) : (a /ᶜ b) ≤ᵉ (-ᶜ FUNCT_3.one) :=
  th203 ha hb hb0 (th26 hb ha h)

/-- `XREAL_1:205` — `0 < b ∧ a < -b → a / b < -1`. -/
theorem th205 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : a <ᵉ (-ᶜ b)) : (a /ᶜ b) <ᵉ (-ᶜ FUNCT_3.one) :=
  th83 (XREAL_0.neg_isReal one_isReal) hb ha hb0
    (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:206` — `0 < b ∧ b < -a → a / b < -1`. -/
theorem th206 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (h : b <ᵉ (-ᶜ a)) : (a /ᶜ b) <ᵉ (-ᶜ FUNCT_3.one) :=
  th205 ha hb hb0 ⟨th25 hb ha h.1, fun heq => h.2 (by
    have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC hb)] at this; exact this.symm)⟩

/-- `XREAL_1:207` — `b < 0 ∧ -b < a → a / b < -1`. -/
theorem th207 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (h : (-ᶜ b) <ᵉ a) : (a /ᶜ b) <ᵉ (-ᶜ FUNCT_3.one) :=
  th82 (XREAL_0.neg_isReal one_isReal) hb ha hb0
    (by rw [XCMPLX_1.th174 (rC one_isReal) (rC hb), one_mul hb]; exact h)

/-- `XREAL_1:208` — `b < 0 ∧ -a < b → a / b < -1`. -/
theorem th208 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b <ᵉ ∅) (h : (-ᶜ a) <ᵉ b) : (a /ᶜ b) <ᵉ (-ᶜ FUNCT_3.one) :=
  th207 ha hb hb0 ⟨th26 hb ha h.1, fun heq => h.2 (by
    have := congrArg XCMPLX_0.neg heq; rw [XCMPLX_0.neg_involutive (rC hb)] at this; exact this.symm)⟩

/-- `XREAL_1:209` — `(∀ a, 0 < a ∧ a < 1 → c ≤ b / a) → c ≤ b`. -/
theorem th209 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → (∅ : TarskiSet.{u}) <ᵉ a → a <ᵉ FUNCT_3.one → c ≤ᵉ (b /ᶜ a)) :
    c ≤ᵉ b := by
  apply th167 hb hc
  intro a ha ha1
  have h0ai : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv a :=
    XREAL_0.inv_positive ha (lt_trans zero_isReal one_isReal ha zero_lt_one ha1)
  have hai1 : XCMPLX_0.inv a <ᵉ FUNCT_3.one := lm36 ha ha1
  have h1 := h (XCMPLX_0.inv a) (XREAL_0.inv_isReal ha) h0ai hai1
  change c ≤ᵉ (b *ᶜ XCMPLX_0.inv (XCMPLX_0.inv a)) at h1
  rw [XCMPLX_0.inv_involutive (rC ha)] at h1
  exact h1

/-- `XREAL_1:210` — `(∀ a, 1 < a → b / a ≤ c) → b ≤ c`. -/
theorem th210 {b c : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : ∀ a : TarskiSet.{u}, XREAL_0.isReal a → FUNCT_3.one <ᵉ a → (b /ᶜ a) ≤ᵉ c) :
    b ≤ᵉ c := by
  apply th168 hb hc
  intro a ha ha0 ha1
  have h1ai : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_0.inv a := by
    have := lm34 ha one_isReal ha0 ha1
    rw [inv_one] at this; exact this
  have h1 := h (XCMPLX_0.inv a) (XREAL_0.inv_isReal ha) h1ai
  change (b *ᶜ XCMPLX_0.inv (XCMPLX_0.inv a)) ≤ᵉ c at h1
  rw [XCMPLX_0.inv_involutive (rC ha)] at h1
  exact h1

/-- `XREAL_1:211` — `1 ≤ a → a⁻¹ ≤ 1`. -/
theorem th211 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ a) : XCMPLX_0.inv a ≤ᵉ FUNCT_3.one := by
  have h1 := lm32 one_isReal ha zero_lt_one h
  rw [inv_one] at h1; exact h1

/-- `XREAL_1:212` — `1 < a → a⁻¹ < 1`. -/
theorem th212 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (FUNCT_3.one : TarskiSet.{u}) <ᵉ a) : XCMPLX_0.inv a <ᵉ FUNCT_3.one :=
  lm36 ha h

/-- `XREAL_1:213` — `a ≤ -1 → -1 ≤ a⁻¹`. -/
theorem th213 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a ≤ᵉ (-ᶜ FUNCT_3.one)) : (-ᶜ FUNCT_3.one) ≤ᵉ XCMPLX_0.inv a := by
  have h1 := lm33 ha (XREAL_0.neg_isReal one_isReal) XREAL_0.lm13 h
  rw [inv_neg one_isReal, inv_one] at h1; exact h1

/-- `XREAL_1:214` — `a < -1 → -1 < a⁻¹`. -/
theorem th214 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a <ᵉ (-ᶜ FUNCT_3.one)) : (-ᶜ FUNCT_3.one) <ᵉ XCMPLX_0.inv a := by
  have h1 := lm31 ha (XREAL_0.neg_isReal one_isReal) XREAL_0.lm13 h
  rw [inv_neg one_isReal, inv_one] at h1; exact h1

/-- `XREAL_1:215` — `0 < a → 0 < a / 2`. -/
theorem th215 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ (a /ᶜ XCMPLX_1.two) :=
  th139 ha two_isReal ha0 zero_lt_two

/-- `XREAL_1:216` — `0 < a → a / 2 < a`. -/
theorem th216 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (a /ᶜ XCMPLX_1.two) <ᵉ a :=
  lm27 ha ha0

/-- `XREAL_1:217` — `a ≤ 1 / 2 → 2 * a - 1 ≤ 0`. -/
theorem th217 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a ≤ᵉ (FUNCT_3.one /ᶜ XCMPLX_1.two)) : ((XCMPLX_1.two *ᶜ a) -ᶜ FUNCT_3.one) ≤ᵉ ∅ := by
  have h1 := lm12 ha (XREAL_0.div_isReal one_isReal two_isReal) two_isReal h zero_lt_two.1
  rw [XCMPLX_0.mul_comm (rC ha) (rC two_isReal),
      XCMPLX_1.th87 (rC one_isReal) (rC two_isReal) (fun e => zero_lt_two.2 e.symm)] at h1
  exact th47 (XREAL_0.mul_isReal two_isReal ha) one_isReal h1

/-- `XREAL_1:218` — `a ≤ 1 / 2 → 0 ≤ 1 - 2 * a`. -/
theorem th218 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : a ≤ᵉ (FUNCT_3.one /ᶜ XCMPLX_1.two)) : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ (XCMPLX_1.two *ᶜ a)) := by
  have h1 := lm12 ha (XREAL_0.div_isReal one_isReal two_isReal) two_isReal h zero_lt_two.1
  rw [XCMPLX_0.mul_comm (rC ha) (rC two_isReal),
      XCMPLX_1.th87 (rC one_isReal) (rC two_isReal) (fun e => zero_lt_two.2 e.symm)] at h1
  exact lm22 (XREAL_0.mul_isReal two_isReal ha) one_isReal h1

/-- `XREAL_1:219` — `1 / 2 ≤ a → 0 ≤ 2 * a - 1`. -/
theorem th219 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (FUNCT_3.one /ᶜ XCMPLX_1.two) ≤ᵉ a) : (∅ : TarskiSet.{u}) ≤ᵉ ((XCMPLX_1.two *ᶜ a) -ᶜ FUNCT_3.one) := by
  have h1 := lm12 (XREAL_0.div_isReal one_isReal two_isReal) ha two_isReal h zero_lt_two.1
  rw [XCMPLX_0.mul_comm (rC ha) (rC two_isReal),
      XCMPLX_1.th87 (rC one_isReal) (rC two_isReal) (fun e => zero_lt_two.2 e.symm)] at h1
  exact lm22 one_isReal (XREAL_0.mul_isReal two_isReal ha) h1

/-- `XREAL_1:220` — `1 / 2 ≤ a → 1 - 2 * a ≤ 0`. -/
theorem th220 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (FUNCT_3.one /ᶜ XCMPLX_1.two) ≤ᵉ a) : (FUNCT_3.one -ᶜ (XCMPLX_1.two *ᶜ a)) ≤ᵉ ∅ := by
  have h1 := lm12 (XREAL_0.div_isReal one_isReal two_isReal) ha two_isReal h zero_lt_two.1
  rw [XCMPLX_0.mul_comm (rC ha) (rC two_isReal),
      XCMPLX_1.th87 (rC one_isReal) (rC two_isReal) (fun e => zero_lt_two.2 e.symm)] at h1
  exact th47 one_isReal (XREAL_0.mul_isReal two_isReal ha) h1

/-- `XREAL_1:221` — `0 < a → a / 3 < a`. -/
theorem th221 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (a /ᶜ XCMPLX_1.three) <ᵉ a := by
  have h13 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.three := by
    rw [three_eq]; exact lt_trans one_isReal two_isReal (XREAL_0.add_isReal two_isReal one_isReal)
      (by rw [two_eq]; exact lm9 one_isReal one_isReal zero_lt_one) (lm9 one_isReal two_isReal zero_lt_one)
  exact th83 ha three_isReal ha zero_lt_three (th155 ha three_isReal ha0 h13)

/-- `XREAL_1:222` — `0 < a → 0 < a / 3`. -/
theorem th222 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ (a /ᶜ XCMPLX_1.three) :=
  th139 ha three_isReal ha0 zero_lt_three

/-- `XREAL_1:223` — `0 < a → a / 4 < a`. -/
theorem th223 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (a /ᶜ XCMPLX_1.four) <ᵉ a := by
  have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    rw [two_eq]; exact lm9 one_isReal one_isReal zero_lt_one
  have h13 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.three := by
    rw [three_eq]; exact lt_trans one_isReal two_isReal (XREAL_0.add_isReal two_isReal one_isReal) h12 (lm9 one_isReal two_isReal zero_lt_one)
  have h14 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.four := by
    rw [four_eq]; exact lt_trans one_isReal three_isReal (XREAL_0.add_isReal three_isReal one_isReal) h13 (lm9 one_isReal three_isReal zero_lt_one)
  exact th83 ha four_isReal ha zero_lt_four (th155 ha four_isReal ha0 h14)

/-- `XREAL_1:224` — `0 < a → 0 < a / 4`. -/
theorem th224 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ (a /ᶜ XCMPLX_1.four) :=
  th139 ha four_isReal ha0 zero_lt_four

/-- `XREAL_1:225` — `b ≠ 0 → ∃ c, a = b / c`. -/
theorem th225 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : b ≠ ∅) : ∃ c : TarskiSet.{u}, XREAL_0.isReal c ∧ a = b /ᶜ c := by
  by_cases ha0 : a = ∅
  · refine ⟨∅, zero_isReal, ?_⟩
    rw [ha0, XCMPLX_1.th49 (rC hb)]
  · refine ⟨b /ᶜ a, XREAL_0.div_isReal hb ha, ?_⟩
    exact XCMPLX_1.th54 (rC hb) (rC ha) (XCMPLX_0.div_nonzero (rC hb) (rC ha) hb0 ha0)

/-- `XREAL_1:226` — `r < s → r < (r + s) / 2 ∧ (r + s) / 2 < s`. -/
theorem th226 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (hrs : r <ᵉ s) : r <ᵉ ((r +ᶜ s) /ᶜ XCMPLX_1.two) ∧ ((r +ᶜ s) /ᶜ XCMPLX_1.two) <ᵉ s := by
  constructor
  · have h1 := lm8 hr hs hr hr hrs (le_refl hr)
    rw [XCMPLX_0.add_comm (rC hs) (rC hr)] at h1
    have h2 : r +ᶜ r = r *ᶜ XCMPLX_1.two := by
      rw [XCMPLX_0.mul_comm (rC hr) (rC two_isReal), two_eq, right_distrib one_isReal one_isReal hr, one_mul hr]
    rw [h2] at h1
    have h3 := lm26 (XREAL_0.mul_isReal hr two_isReal) (XREAL_0.add_isReal hr hs) two_isReal zero_lt_two h1
    rw [← XCMPLX_1.th89 (rC hr) (rC two_isReal) (fun h => zero_lt_two.2 h.symm)] at h3
    exact h3
  · have h1 := lm8 hr hs hs hs hrs (le_refl hs)
    have h2 : s +ᶜ s = s *ᶜ XCMPLX_1.two := by
      rw [XCMPLX_0.mul_comm (rC hs) (rC two_isReal), two_eq, right_distrib one_isReal one_isReal hs, one_mul hs]
    rw [h2] at h1
    have h3 := lm26 (XREAL_0.add_isReal hr hs) (XREAL_0.mul_isReal hs two_isReal) two_isReal zero_lt_two h1
    rw [← XCMPLX_1.th89 (rC hs) (rC two_isReal) (fun h => zero_lt_two.2 h.symm)] at h3
    exact h3

/-- `XREAL_1:227` — for ext-real `r, t`, `r < t → ∃ s, isExtReal s ∧ r < s ∧ s < t`. -/
theorem th227 {r t : TarskiSet.{u}}
    (hr : XXREAL_0.isExtReal r) (ht : XXREAL_0.isExtReal t)
    (hrt : r <ᵉ t) : ∃ s : TarskiSet.{u}, XXREAL_0.isExtReal s ∧ r <ᵉ s ∧ s <ᵉ t := by
  by_cases hrR : XREAL_0.isReal r
  · by_cases htR : XREAL_0.isReal t
    · obtain ⟨s, hs, hrs, hst⟩ := th5 hrR htR hrt
      exact ⟨s, rE hs, hrs, hst⟩
    · have ht_pos : t = XXREAL_0.posInfty := by
        rcases XXREAL_0.lm9 ht with h | h | h
        · exact (htR h).elim
        · exact h
        · exfalso; rw [h] at hrt
          exact hrt.2 (XXREAL_0.th1 (rE hrR) XXREAL_0.negInfty_isExtReal hrt.1 (XXREAL_0.th5 r))
      obtain ⟨s, hs, hrs⟩ := th1 hrR
      exact ⟨s, rE hs, hrs, ht_pos ▸ XXREAL_0.th9 hs⟩
  · have hr_neg : r = XXREAL_0.negInfty := by
      rcases XXREAL_0.lm9 hr with h | h | h
      · exact (hrR h).elim
      · exfalso; rw [h] at hrt
        exact hrt.2 (XXREAL_0.th1 XXREAL_0.posInfty_isExtReal ht hrt.1 (XXREAL_0.th3 t))
      · exact h
    by_cases htR : XREAL_0.isReal t
    · obtain ⟨s, hs, hst⟩ := th2 htR
      exact ⟨s, rE hs, hr_neg ▸ XXREAL_0.th12 hs, hst⟩
    · have ht_pos : t = XXREAL_0.posInfty := by
        rcases XXREAL_0.lm9 ht with h | h | h
        · exact (htR h).elim
        · exact h
        · exfalso; rw [hr_neg, h] at hrt; exact hrt.2 rfl
      exact ⟨∅, rE zero_isReal, hr_neg ▸ XXREAL_0.th12 zero_isReal, ht_pos ▸ XXREAL_0.th9 zero_isReal⟩

/-- `XREAL_1:228` — for ext-real `r, s, t`, `r < s ∧ (∀ q, r < q ∧ q < s → t ≤ q) → t ≤ r`. -/
theorem th228 {r s t : TarskiSet.{u}}
    (hr : XXREAL_0.isExtReal r) (hs : XXREAL_0.isExtReal s) (ht : XXREAL_0.isExtReal t)
    (hrs : r <ᵉ s)
    (h : ∀ q : TarskiSet.{u}, XXREAL_0.isExtReal q → r <ᵉ q → q <ᵉ s → t ≤ᵉ q) :
    t ≤ᵉ r := by
  rw [← ext_not_lt_iff_le hr ht]
  intro hrt
  rcases XXREAL_0.le_connected ht hs with hts | hst
  · obtain ⟨q, hq, hrq, hqt⟩ := th227 hr ht hrt
    have hqs : q <ᵉ s := ⟨XXREAL_0.th2 hq ht hs hqt.1 hts,
      fun heq => hqt.2 (XXREAL_0.th1 hq ht hqt.1 (heq ▸ hts))⟩
    exact hqt.2 (XXREAL_0.th1 hq ht hqt.1 (h q hq hrq hqs))
  · obtain ⟨q, hq, hrq, hqs⟩ := th227 hr hs hrs
    have hqt : q <ᵉ t := ⟨XXREAL_0.th2 hq hs ht hqs.1 hst,
      fun heq => hqs.2 (XXREAL_0.th1 hq hs hqs.1 (heq ▸ hst))⟩
    exact hqt.2 (XXREAL_0.th1 hq ht hqt.1 (h q hq hrq hqs))

/-- `XREAL_1:229` — for ext-real `r, s, t`, `r < s ∧ (∀ q, r < q ∧ q < s → q ≤ t) → s ≤ t`. -/
theorem th229 {r s t : TarskiSet.{u}}
    (hr : XXREAL_0.isExtReal r) (hs : XXREAL_0.isExtReal s) (ht : XXREAL_0.isExtReal t)
    (hrs : r <ᵉ s)
    (h : ∀ q : TarskiSet.{u}, XXREAL_0.isExtReal q → r <ᵉ q → q <ᵉ s → q ≤ᵉ t) :
    s ≤ᵉ t := by
  rw [← ext_not_lt_iff_le ht hs]
  intro hts
  rcases XXREAL_0.le_connected hr ht with hrt | htr
  · obtain ⟨q, hq, htq, hqs⟩ := th227 ht hs hts
    have hrq : r <ᵉ q := ⟨XXREAL_0.th2 hr ht hq hrt htq.1,
      fun heq => htq.2 (XXREAL_0.th1 ht hq htq.1 (heq ▸ hrt))⟩
    exact htq.2 (XXREAL_0.th1 ht hq htq.1 (h q hq hrq hqs))
  · obtain ⟨q, hq, hrq, hqs⟩ := th227 hr hs hrs
    have htq : t <ᵉ q := ⟨XXREAL_0.th2 ht hr hq htr hrq.1,
      fun heq => hrq.2 (XXREAL_0.th1 hr hq hrq.1 (heq ▸ htr))⟩
    exact htq.2 (XXREAL_0.th1 ht hq htq.1 (h q hq hrq hqs))

/-- `XREAL_1:230` — `0 ≤ a ∧ b ≤ c → b - a ≤ c`. -/
theorem th230 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hbc : b ≤ᵉ c) : (b -ᶜ a) ≤ᵉ c :=
  le_trans (XREAL_0.sub_isReal hb ha) hb hc (th43 ha hb ha0) hbc

/-- `XREAL_1:231` — `0 < a ∧ b ≤ c → b - a < c`. -/
theorem th231 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hbc : b ≤ᵉ c) : (b -ᶜ a) <ᵉ c :=
  lt_of_lt_of_le (XREAL_0.sub_isReal hb ha) hb hc (th44 ha hb ha0) hbc

/-- `XREAL_1:232` — `a -' a = 0`. -/
theorem th232 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (a -' a) = ∅ := by
  have h0 : (∅ : TarskiSet.{u}) ≤ᵉ (a -ᶜ a) := by rw [XCMPLX_1.th14 (rC ha)]; exact le_refl zero_isReal
  rw [XREAL_0.def2 a a, ite_eq_left h0, XCMPLX_1.th14 (rC ha)]

/-- `XREAL_1:233` — `b ≤ a → a -' b = a - b`. -/
theorem th233 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : b ≤ᵉ a) : (a -' b) = (a -ᶜ b) :=
  by rw [XREAL_0.def2 a b, ite_eq_left (lm22 hb ha hba)]

/-- `XREAL_1:234` — `c ≤ a ∧ c ≤ b ∧ a -' c = b -' c → a = b`. -/
theorem th234 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hca : c ≤ᵉ a) (hcb : c ≤ᵉ b) (h : (a -' c) = (b -' c)) : a = b := by
  rw [th233 ha hc hca, th233 hb hc hcb] at h
  exact XCMPLX_1.th19 (rC ha) (rC hb) (rC hc) h

/-- `XREAL_1:235` — `b ≤ a → (a -' b) + b = a`. -/
theorem th235 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hba : b ≤ᵉ a) : ((a -' b) +ᶜ b) = a := by
  rw [th233 ha hb hba, ← XCMPLX_1.th27 (rC ha) (rC hb)]

/-- `XREAL_1:236` — `a ≤ b ∧ c < a → b -' a < b -' c`. -/
theorem th236 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hca : c <ᵉ a) : (b -' a) <ᵉ (b -' c) := by
  rw [th233 hb ha hab, th233 hb hc (le_trans hc ha hb hca.1 hab)]
  exact th15 hb hb hc ha (le_refl hb) hca

/-- `XREAL_1:237` — `1 ≤ a → a -' 1 < a`. -/
theorem th237 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ a) : (a -' FUNCT_3.one) <ᵉ a := by
  rw [th233 ha one_isReal h]
  exact th146 ha

end XREAL_1
