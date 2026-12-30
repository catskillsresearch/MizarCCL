/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/int_1.miz`.
Authors: Michał J. Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_4
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.AXIOMS
public import MizarCCL.REAL_1
public import MizarCCL.NAT_1

/-!
# Integers

1–1 Lean rendering of Mizar article `INT_1`
(`vendor/mml/int_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 57 in `mizarccl_translation_order.yaml`).

Covers:
- All 70 theorems (`th1`–`th37`, `th40`–`th72`; 2 canceled slots `th38`, `th39`);
- All definitions (`def1`: `INT` characterization; `def2`: attribute `isInteger`
  and mode `Integer`; `def3`: `divides`; `def4`/`def5`: `are_congruent_mod`;
  `def6`: floor `floor`; `def7`: ceiling `ceil`; `def8`: fractional part `frac`;
  `def9`: integer division `intDiv`; `def10`: integer remainder `intMod`);
- All 8 local lemmas (`lm1`–`lm8`);
- All 8 schemes (`sch_SepInt`, `sch_IntIndUp`, `sch_IntIndDown`, `sch_IntIndFull`,
  `sch_IntMin`, `sch_IntMax`, `sch_FinInd`, `sch_FinInd2`);
- All cluster registrations and functor redefinitions.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace INT_1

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

private theorem neg_isReal {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XREAL_0.isReal (-ᶜ a) := XREAL_0.neg_isReal ha

private theorem add_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a +ᶜ b) := XREAL_0.add_isReal ha hb

private theorem sub_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a -ᶜ b) := XREAL_0.sub_isReal ha hb

private theorem mul_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a *ᶜ b) := XREAL_0.mul_isReal ha hb

private theorem div_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XREAL_0.isReal (a /ᶜ b) := XREAL_0.div_isReal ha hb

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
  have h1 : (∅ : TarskiSet.{u}) +ᶜ (-ᶜ ∅) = ∅ := XCMPLX_0.def6 (rC zero_isReal)
  rw [zero_add (neg_isReal zero_isReal)] at h1
  exact h1

private theorem neg_neg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : -ᶜ (-ᶜ a) = a :=
  XCMPLX_0.neg_involutive (rC ha)

private theorem sub_add_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a := by
  rw [XCMPLX_0.def8, ← XCMPLX_1.th1 (rC ha) (rC (neg_isReal hb)) (rC hb),
    XCMPLX_0.add_comm (rC (neg_isReal hb)) (rC hb), XCMPLX_0.def6 (rC hb), add_zero ha]

private theorem add_sub_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a := by
  rw [XCMPLX_0.def8, ← XCMPLX_1.th1 (rC ha) (rC hb) (rC (neg_isReal hb)),
    XCMPLX_0.def6 (rC hb), add_zero ha]

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (rE ha)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XREAL_0.lm6 ha hb hc h1 h2

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XREAL_0.lm4 ha hb h1 h2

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

private theorem lt_sub_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a <ᵉ b) : (a -ᶜ c) <ᵉ (b -ᶜ c) :=
  lt_add_right ha hb (neg_isReal hc) h

/-! ## Local lemmas `Lm1`–`Lm2`, redefinition of `INT`, and `Integer` -/

/-- `INT_1:Lm1`: Every element of `[:{0}, NAT:] \ {[0, 0]}` is `-k` for some `k ∈ NAT`. -/
theorem lm1 {z : TarskiSet.{u}}
    (hz : z ∈ ZFMISC_1.product (TARSKI.singleton ∅) NUMBERS.NAT \ TARSKI.singleton (TARSKI.pair ∅ ∅)) :
    ∃ k : TarskiSet.{u}, k ∈ NUMBERS.NAT ∧ z = -ᶜ k := by
  have hz_prod : z ∈ ZFMISC_1.product (TARSKI.singleton ∅) NUMBERS.NAT :=
    ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hz_ne : z ∉ TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) ∅) :=
    ((XBOOLE_0.def5 _ _ z).mp hz).2
  have hz_int : z ∈ NUMBERS.INT := by
    rw [NUMBERS.def4]
    exact (XBOOLE_0.def5 _ _ z).mpr ⟨(XBOOLE_0.def3 _ _ z).mpr (Or.inr hz_prod), hz_ne⟩
  have hz_real : XREAL_0.isReal z := NUMBERS.th15 z hz_int
  rcases ZFMISC_1.th84 (fun _ h => h) hz_prod with ⟨x, y, hx, hy, hxy⟩
  have hx0 : x = ∅ := (TARSKI.def1 ∅ x).mp hx
  have hy_rp : y ∈ ARYTM_2.REALplus := ARYTM_2.th2 y hy
  have hy_real : XREAL_0.isReal y := NUMBERS.NAT_sub_REAL y hy
  have hz_add : z +ᶜ y = ∅ := by
    rw [XCMPLX_0.add_real hz_real hy_real]
    rw [hx0] at hxy
    rw [hxy, ARYTM_0.add_neg_pos hy_rp hy_rp, ARYTM_1.th18 hy_rp]
  refine ⟨y, hy, ?_⟩
  have hneg : y +ᶜ (-ᶜ y) = ∅ := XCMPLX_0.def6 (rC hy_real)
  have hsum : z +ᶜ y = (-ᶜ y) +ᶜ y := by
    rw [hz_add, XCMPLX_0.add_comm (rC (neg_isReal hy_real)) (rC hy_real), hneg]
  exact XCMPLX_1.th2 (rC hz_real) (rC (neg_isReal hy_real)) (rC hy_real) hsum

/-- `INT_1:Lm2`: If `x = -k` with `k ∈ NAT` and `k ≠ x`, then
`x ∈ [:{0}, NAT:] \ {[0, 0]}`. -/
theorem lm2 {x k : TarskiSet.{u}} (hk : k ∈ NUMBERS.NAT)
    (hx : x = -ᶜ k) (hne : k ≠ x) :
    x ∈ ZFMISC_1.product (TARSKI.singleton ∅) NUMBERS.NAT \ TARSKI.singleton (TARSKI.pair ∅ ∅) := by
  have hk_real : XREAL_0.isReal k := NUMBERS.NAT_sub_REAL k hk
  have hx_real : XREAL_0.isReal x := hx ▸ neg_isReal hk_real
  have hxk_zero : x +ᶜ k = ∅ := by
    rw [hx, XCMPLX_0.add_comm (rC (neg_isReal hk_real)) (rC hk_real)]
    exact XCMPLX_0.def6 (rC hk_real)
  have hary : ARYTM_0.add x k = ∅ := (XCMPLX_0.add_real hx_real hk_real).symm.trans hxk_zero
  have hk_rp : k ∈ ARYTM_2.REALplus := ARYTM_2.th2 k hk
  have hx_not_rp : x ∉ ARYTM_2.REALplus := by
    intro hx_rp
    rw [ARYTM_0.add_pos_pos hx_rp hk_rp] at hary
    have hx0 : x = ∅ := ARYTM_2.th5 hx_rp hk_rp hary
    have hk0 : k = ∅ := ARYTM_2.th5 hk_rp hx_rp (ARYTM_2.add_comm x k ▸ hary)
    exact hne (hk0.trans hx0.symm)
  have hx_in_real : x ∈ NUMBERS.REAL := (XREAL_0.def1 x).mp hx_real
  rw [NUMBERS.def1] at hx_in_real
  have hx_in_union : x ∈ ARYTM_2.REALplus ∪ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_2.REALplus :=
    ((XBOOLE_0.def5 _ _ x).mp hx_in_real).1
  have hx_not_00 : x ∉ TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) ∅) :=
    ((XBOOLE_0.def5 _ _ x).mp hx_in_real).2
  have hx_in_neg_rp : x ∈ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_2.REALplus :=
    ((XBOOLE_0.def3 _ _ x).mp hx_in_union).resolve_left hx_not_rp
  rcases ZFMISC_1.th84 (fun _ h => h) hx_in_neg_rp with ⟨a, x', ha, hx', hax'⟩
  have ha0 : a = ∅ := (TARSKI.def1 ∅ a).mp ha
  rw [ha0] at hax'
  rw [hax', ARYTM_0.add_neg_pos hx' hk_rp] at hary
  have hx'k : x' = k := (ARYTM_0.th6 hk_rp hx' hary).symm
  have hx_prod : x ∈ ZFMISC_1.product (TARSKI.singleton ∅) NUMBERS.NAT := by
    rw [hax', hx'k]
    exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 ∅ ∅).mpr rfl, hk⟩
  exact (XBOOLE_0.def5 _ _ x).mpr ⟨hx_prod, hx_not_00⟩

/-- `INT_1:def 1`: `x ∈ INT ↔ ∃ k ∈ NAT, x = k ∨ x = -k`. -/
theorem def1 (x : TarskiSet.{u}) :
    x ∈ NUMBERS.INT ↔ ∃ k : TarskiSet.{u}, k ∈ NUMBERS.NAT ∧ (x = k ∨ x = -ᶜ k) := by
  constructor
  · intro hx
    rw [NUMBERS.def4] at hx
    have h1 := ((XBOOLE_0.def5 _ _ x).mp hx).1
    have h2 := ((XBOOLE_0.def5 _ _ x).mp hx).2
    rcases (XBOOLE_0.def3 _ _ x).mp h1 with hnat | hneg
    · exact ⟨x, hnat, Or.inl rfl⟩
    · rcases lm1 ((XBOOLE_0.def5 _ _ x).mpr ⟨hneg, h2⟩) with ⟨k, hk, hxk⟩
      exact ⟨k, hk, Or.inr hxk⟩
  · rintro ⟨k, hk, hxk | hxk⟩
    · rw [hxk]; exact NUMBERS.th17 k hk
    · by_cases hkeq : k = x
      · rw [← hkeq]; exact NUMBERS.th17 k hk
      · have h := lm2 hk hxk hkeq
        have h1 := ((XBOOLE_0.def5 _ _ x).mp h).1
        have h2 := ((XBOOLE_0.def5 _ _ x).mp h).2
        rw [NUMBERS.def4]
        exact (XBOOLE_0.def5 _ _ x).mpr ⟨(XBOOLE_0.def3 _ _ x).mpr (Or.inr h1), h2⟩

/-- `INT_1:def 2` (attribute `integer` and mode `Integer`): `i is integer ↔ i ∈ INT`. -/
def isInteger (i : TarskiSet.{u}) : Prop := i ∈ NUMBERS.INT

/-- `INT_1:def 2`: definitional equivalence for `isInteger`. -/
theorem def2 (i : TarskiSet.{u}) : isInteger i ↔ i ∈ NUMBERS.INT := Iff.rfl

/-- Cluster registration: `0` is an integer (`integer for Real` / `integer for number`). -/
theorem zero_isInteger : isInteger (∅ : TarskiSet.{u}) :=
  (def1 ∅).mpr ⟨∅, NUMBERS.zero_mem_NAT, Or.inl rfl⟩

/-- Cluster registration: every `Element of INT` is `integer`. -/
theorem elem_INT_isInteger {i : TarskiSet.{u}} (hi : i ∈ NUMBERS.INT) : isInteger i := hi

/-- `INT_1:1`: For any natural number `k`, if `r = k` or `r = -k`, then `r` is an integer. -/
theorem th1 {r k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h : r = k ∨ r = -ᶜ k) : isInteger r :=
  (def1 r).mpr ⟨k, nat_mem_omega hk, h⟩

/-- `INT_1:2`: Every integer `r` equals `k` or `-k` for some `k ∈ NAT`. -/
theorem th2 {r : TarskiSet.{u}} (hr : isInteger r) :
    ∃ k : TarskiSet.{u}, k ∈ NUMBERS.NAT ∧ (r = k ∨ r = -ᶜ k) :=
  (def1 r).mp hr

/-- Cluster registration: every natural number is an integer. -/
theorem natural_isInteger {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : isInteger k :=
  th1 hk (Or.inl rfl)

/-- `INT_1:Lm3`: `x ∈ INT → x ∈ REAL`. -/
theorem lm3 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.INT) : x ∈ NUMBERS.REAL :=
  NUMBERS.th15 x hx

/-- Cluster registration: every integer is real. -/
theorem integer_isReal {n : TarskiSet.{u}} (hn : isInteger n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (lm3 hn)

theorem one_isInteger : isInteger (FUNCT_3.one : TarskiSet.{u}) :=
  natural_isInteger one_isNatural

/-- Cluster registration: `-i` is an integer. -/
theorem neg_isInteger {i : TarskiSet.{u}} (hi : isInteger i) : isInteger (-ᶜ i) := by
  rcases th2 hi with ⟨k, hk, hik | hik⟩
  · exact th1 (omega_isNatural hk) (Or.inr (by rw [hik]))
  · rw [hik, neg_neg (nat_isReal (omega_isNatural hk))]
    exact natural_isInteger (omega_isNatural hk)

/-- Cluster registration: `i1 + i2` is an integer. -/
theorem add_isInteger {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    isInteger (i1 +ᶜ i2) := by
  rcases th2 hi1 with ⟨k, hk, h1 | h1⟩ <;> rcases th2 hi2 with ⟨l, hl, h2 | h2⟩
  · rw [h1, h2]
    exact natural_isInteger (NAT_1.add_isNatural (omega_isNatural hk) (omega_isNatural hl))
  · have hkn := omega_isNatural hk
    have hln := omega_isNatural hl
    have hkr := nat_isReal hkn
    have hlr := nat_isReal hln
    rw [h1, h2]
    change isInteger (k -ᶜ l)
    rcases le_total_r hkr hlr with hle | hge
    · rcases NAT_1.th10 hkn hln hle with ⟨z, hz, hlz⟩
      have heq : k -ᶜ l = -ᶜ z := by
        have hzr := nat_isReal hz
        have hsum : (k -ᶜ l) +ᶜ l = (-ᶜ z) +ᶜ l := by
          rw [sub_add_cancel hkr hlr, hlz,
            XCMPLX_0.add_comm (rC (neg_isReal hzr)) (rC (add_isReal hkr hzr)),
            ← XCMPLX_1.th1 (rC hkr) (rC hzr) (rC (neg_isReal hzr)),
            XCMPLX_0.def6 (rC hzr), add_zero hkr]
        exact XCMPLX_1.th2 (rC (sub_isReal hkr hlr)) (rC (neg_isReal hzr)) (rC hlr) hsum
      exact th1 hz (Or.inr heq)
    · rcases NAT_1.th10 hln hkn hge with ⟨z, hz, hkz⟩
      have heq : k -ᶜ l = z := by
        have hzr := nat_isReal hz
        have hsum : (k -ᶜ l) +ᶜ l = z +ᶜ l := by
          rw [sub_add_cancel hkr hlr, hkz, XCMPLX_0.add_comm (rC hlr) (rC hzr)]
        exact XCMPLX_1.th2 (rC (sub_isReal hkr hlr)) (rC hzr) (rC hlr) hsum
      exact th1 hz (Or.inl heq)
  · have hkn := omega_isNatural hk
    have hln := omega_isNatural hl
    have hkr := nat_isReal hkn
    have hlr := nat_isReal hln
    rw [h1, h2, XCMPLX_0.add_comm (rC (neg_isReal hkr)) (rC hlr)]
    change isInteger (l -ᶜ k)
    rcases le_total_r hlr hkr with hle | hge
    · rcases NAT_1.th10 hln hkn hle with ⟨z, hz, hkz⟩
      have heq : l -ᶜ k = -ᶜ z := by
        have hzr := nat_isReal hz
        have hsum : (l -ᶜ k) +ᶜ k = (-ᶜ z) +ᶜ k := by
          rw [sub_add_cancel hlr hkr, hkz,
            XCMPLX_0.add_comm (rC (neg_isReal hzr)) (rC (add_isReal hlr hzr)),
            ← XCMPLX_1.th1 (rC hlr) (rC hzr) (rC (neg_isReal hzr)),
            XCMPLX_0.def6 (rC hzr), add_zero hlr]
        exact XCMPLX_1.th2 (rC (sub_isReal hlr hkr)) (rC (neg_isReal hzr)) (rC hkr) hsum
      exact th1 hz (Or.inr heq)
    · rcases NAT_1.th10 hkn hln hge with ⟨z, hz, hlz⟩
      have heq : l -ᶜ k = z := by
        have hzr := nat_isReal hz
        have hsum : (l -ᶜ k) +ᶜ k = z +ᶜ k := by
          rw [sub_add_cancel hlr hkr, hlz, XCMPLX_0.add_comm (rC hkr) (rC hzr)]
        exact XCMPLX_1.th2 (rC (sub_isReal hlr hkr)) (rC hzr) (rC hkr) hsum
      exact th1 hz (Or.inl heq)
  · have hkn := omega_isNatural hk
    have hln := omega_isNatural hl
    have hkr := nat_isReal hkn
    have hlr := nat_isReal hln
    rw [h1, h2]
    have heq : (-ᶜ k) +ᶜ (-ᶜ l) = -ᶜ (k +ᶜ l) := by
      have h1' : (k +ᶜ l) +ᶜ ((-ᶜ k) +ᶜ (-ᶜ l)) = ∅ := by
        rw [XCMPLX_1.th1 (rC (add_isReal hkr hlr)) (rC (neg_isReal hkr)) (rC (neg_isReal hlr)),
          ← XCMPLX_1.th1 (rC hkr) (rC hlr) (rC (neg_isReal hkr)),
          XCMPLX_0.add_comm (rC hlr) (rC (neg_isReal hkr)),
          XCMPLX_1.th1 (rC hkr) (rC (neg_isReal hkr)) (rC hlr),
          XCMPLX_0.def6 (rC hkr), zero_add hlr, XCMPLX_0.def6 (rC hlr)]
      exact XCMPLX_0.neg_uniq (rC (add_isReal hkr hlr))
        (rC (add_isReal (neg_isReal hkr) (neg_isReal hlr))) h1'
    exact th1 (NAT_1.add_isNatural hkn hln) (Or.inr heq)

/-- Cluster registration: `i1 - i2` is an integer. -/
theorem sub_isInteger {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    isInteger (i1 -ᶜ i2) :=
  add_isInteger hi1 (neg_isInteger hi2)

/-- Cluster registration: `i1 * i2` is an integer. -/
theorem mul_isInteger {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    isInteger (i1 *ᶜ i2) := by
  rcases th2 hi1 with ⟨k, hk, h1 | h1⟩ <;> rcases th2 hi2 with ⟨l, hl, h2 | h2⟩
  · rw [h1, h2]
    exact natural_isInteger (NAT_1.mul_isNatural (omega_isNatural hk) (omega_isNatural hl))
  · have hkr := nat_isReal (omega_isNatural hk)
    have hlr := nat_isReal (omega_isNatural hl)
    rw [h1, h2, ← XCMPLX_1.th175 (rC hkr) (rC hlr), XCMPLX_1.th174 (rC hkr) (rC hlr)]
    exact th1 (NAT_1.mul_isNatural (omega_isNatural hk) (omega_isNatural hl)) (Or.inr rfl)
  · have hkr := nat_isReal (omega_isNatural hk)
    have hlr := nat_isReal (omega_isNatural hl)
    rw [h1, h2, XCMPLX_1.th174 (rC hkr) (rC hlr)]
    exact th1 (NAT_1.mul_isNatural (omega_isNatural hk) (omega_isNatural hl)) (Or.inr rfl)
  · have hkr := nat_isReal (omega_isNatural hk)
    have hlr := nat_isReal (omega_isNatural hl)
    rw [h1, h2, XCMPLX_1.th176 (rC hkr) (rC hlr)]
    exact natural_isInteger (NAT_1.mul_isNatural (omega_isNatural hk) (omega_isNatural hl))

/-! ## Basic theorems about integers (`Th3`–`Th10`, `Lm4`–`Lm7`) -/

/-- `INT_1:3`: A nonnegative integer is in `NAT`. -/
theorem th3 {i0 : TarskiSet.{u}} (hi0 : isInteger i0) (hge : (∅ : TarskiSet.{u}) ≤ᵉ i0) :
    i0 ∈ NUMBERS.NAT := by
  rcases th2 hi0 with ⟨k, hk, h | h⟩
  · rw [h]; exact hk
  · have hkn := omega_isNatural hk
    have hkr := nat_isReal hkn
    have h0k : (∅ : TarskiSet.{u}) ≤ᵉ k := NAT_1.th2 hkn
    have hnegk : -ᶜ k ≤ᵉ ∅ := by
      have := (XREAL_1.th24 zero_isReal hkr).mp h0k
      rwa [neg_zero] at this
    rw [h] at hge
    have h0 : -ᶜ k = ∅ := le_antisymm_r (neg_isReal hkr) zero_isReal hnegk hge
    rw [h, h0]
    exact NUMBERS.zero_mem_NAT

/-- `INT_1:4`: If `r` is an integer, then `r + 1` and `r - 1` are integers. -/
theorem th4 {r : TarskiSet.{u}} (hr : isInteger r) :
    isInteger (r +ᶜ FUNCT_3.one) ∧ isInteger (r -ᶜ FUNCT_3.one) :=
  ⟨add_isInteger hr one_isInteger, sub_isInteger hr one_isInteger⟩

/-- `INT_1:5`: If `i2 ≤ i1` for integers, then `i1 - i2 ∈ NAT`. -/
theorem th5 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2)
    (hle : i2 ≤ᵉ i1) : i1 -ᶜ i2 ∈ NUMBERS.NAT := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hsub := (XREAL_1.th9 hr2 hr1 hr2).mp hle
  rw [XCMPLX_1.th14 (rC hr2)] at hsub
  exact th3 (sub_isInteger hi1 hi2) hsub

/-- `INT_1:6`: If `i1 + k = i2` with `k ∈ NAT`, then `i1 ≤ i2`. -/
theorem th6 {i1 i2 k : TarskiSet.{u}} (hi1 : isInteger i1) (_hi2 : isInteger i2)
    (hk : k ∈ NUMBERS.NAT) (heq : i1 +ᶜ k = i2) : i1 ≤ᵉ i2 := by
  have hr1 := integer_isReal hi1
  have hkr := nat_isReal (omega_isNatural hk)
  have h0k : (∅ : TarskiSet.{u}) ≤ᵉ k := NAT_1.th2 (omega_isNatural hk)
  have h := (XREAL_1.th6 zero_isReal hkr hr1).mp h0k
  rw [zero_add hr1, XCMPLX_0.add_comm (rC hkr) (rC hr1), heq] at h
  exact h

/-- `INT_1:Lm4`: Every natural number `j < 1` equals `0`. -/
theorem lm4 {j : TarskiSet.{u}} (hj : j ∈ NUMBERS.NAT) (hlt : j <ᵉ FUNCT_3.one) : j = ∅ := by
  have hjn := omega_isNatural hj
  have hlt' : j <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
    rwa [zero_add one_isReal]
  have hle : j ≤ᵉ ∅ := (NAT_1.th13 hjn zero_isNatural).mp hlt'
  exact le_antisymm_r (nat_isReal hjn) zero_isReal hle (NAT_1.th2 hjn)

/-- `INT_1:Lm5`: Every positive integer `i1 > 0` satisfies `1 ≤ i1`. -/
theorem lm5 {i1 : TarskiSet.{u}} (hi1 : isInteger i1) (hpos : (∅ : TarskiSet.{u}) <ᵉ i1) :
    FUNCT_3.one ≤ᵉ i1 := by
  have hr1 := integer_isReal hi1
  have hnat : i1 ∈ NUMBERS.NAT := th3 hi1 hpos.1
  rcases le_total_r one_isReal hr1 with hle | hge
  · exact hle
  · by_cases heq : i1 = FUNCT_3.one
    · rw [heq]; exact le_refl_r one_isReal
    · have h0 := lm4 hnat ⟨hge, heq⟩
      exact absurd h0.symm hpos.2

/-- `INT_1:7`: If `i0 < i1` for integers, then `i0 + 1 ≤ i1`. -/
theorem th7 {i0 i1 : TarskiSet.{u}} (hi0 : isInteger i0) (hi1 : isInteger i1)
    (hlt : i0 <ᵉ i1) : i0 +ᶜ FUNCT_3.one ≤ᵉ i1 := by
  have hr0 := integer_isReal hi0
  have hr1 := integer_isReal hi1
  have hpos : (∅ : TarskiSet.{u}) <ᵉ i1 -ᶜ i0 := by
    have h := lt_add_right hr0 hr1 (neg_isReal hr0) hlt
    rw [XCMPLX_0.def6 (rC hr0)] at h
    exact h
  have h1le : FUNCT_3.one ≤ᵉ i1 -ᶜ i0 := lm5 (sub_isInteger hi1 hi0) hpos
  have h2 := (XREAL_1.th6 one_isReal (sub_isReal hr1 hr0) hr0).mp h1le
  rw [sub_add_cancel hr1 hr0, XCMPLX_0.add_comm (rC one_isReal) (rC hr0)] at h2
  exact h2

/-- `INT_1:8`: If `i1 < 0` for an integer, then `i1 ≤ -1`. -/
theorem th8 {i1 : TarskiSet.{u}} (hi1 : isInteger i1) (hneg : i1 <ᵉ ∅) :
    i1 ≤ᵉ -ᶜ FUNCT_3.one := by
  have hr1 := integer_isReal hi1
  have hpos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ i1 := (XREAL_1.th58 hr1).mp hneg
  have h1le : FUNCT_3.one ≤ᵉ -ᶜ i1 := lm5 (neg_isInteger hi1) hpos
  have h := (XREAL_1.th24 one_isReal (neg_isReal hr1)).mp h1le
  rwa [neg_neg hr1] at h

/-- `INT_1:9`: `i1 * i2 = 1 ↔ (i1 = 1 ∧ i2 = 1) ∨ (i1 = -1 ∧ i2 = -1)`. -/
theorem th9 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    i1 *ᶜ i2 = FUNCT_3.one ↔
      (i1 = FUNCT_3.one ∧ i2 = FUNCT_3.one) ∨ (i1 = -ᶜ FUNCT_3.one ∧ i2 = -ᶜ FUNCT_3.one) := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  constructor
  · intro hmul
    have h1ne : i1 ≠ ∅ := by
      intro h0; rw [h0, zero_mul hr2] at hmul; exact zero_ne_one hmul
    have h2ne : i2 ≠ ∅ := by
      intro h0; rw [h0, mul_zero hr1] at hmul; exact zero_ne_one hmul
    rcases le_total_r zero_isReal hr1 with h1pos | h1neg
    · have h1gt : (∅ : TarskiSet.{u}) <ᵉ i1 := ⟨h1pos, h1ne.symm⟩
      have h2gt : (∅ : TarskiSet.{u}) <ᵉ i2 := by
        rcases le_total_r zero_isReal hr2 with h2pos | h2neg
        · exact ⟨h2pos, h2ne.symm⟩
        · have h2lt : i2 <ᵉ ∅ := ⟨h2neg, h2ne⟩
          have hmul_neg : i1 *ᶜ i2 <ᵉ ∅ := XREAL_1.th132 hr1 hr2 h1gt h2lt
          rw [hmul] at hmul_neg
          exact absurd (lt_trans_r zero_isReal one_isReal zero_isReal zero_lt_one hmul_neg)
            (fun h => h.2 rfl)
      have hn1 := omega_isNatural (th3 hi1 h1gt.1)
      have hn2 := omega_isNatural (th3 hi2 h2gt.1)
      have h1eq : i1 = FUNCT_3.one := NAT_1.th15 hn1 hn2 hmul
      have h2eq : i2 = FUNCT_3.one := NAT_1.th15 hn2 hn1 (by rw [XCMPLX_0.mul_comm (rC hr2) (rC hr1)]; exact hmul)
      exact Or.inl ⟨h1eq, h2eq⟩
    · have h1lt : i1 <ᵉ ∅ := ⟨h1neg, h1ne⟩
      have h2lt : i2 <ᵉ ∅ := by
        rcases le_total_r zero_isReal hr2 with h2pos | h2neg
        · have h2gt : (∅ : TarskiSet.{u}) <ᵉ i2 := ⟨h2pos, h2ne.symm⟩
          have hmul_neg : i1 *ᶜ i2 <ᵉ ∅ := by
            rw [XCMPLX_0.mul_comm (rC hr1) (rC hr2)]
            exact XREAL_1.th132 hr2 hr1 h2gt h1lt
          rw [hmul] at hmul_neg
          exact absurd (lt_trans_r zero_isReal one_isReal zero_isReal zero_lt_one hmul_neg)
            (fun h => h.2 rfl)
        · exact ⟨h2neg, h2ne⟩
      have hn1 := omega_isNatural (th3 (neg_isInteger hi1) ((XREAL_1.th58 hr1).mp h1lt).1)
      have hn2 := omega_isNatural (th3 (neg_isInteger hi2) ((XREAL_1.th58 hr2).mp h2lt).1)
      have hnegmul : (-ᶜ i1) *ᶜ (-ᶜ i2) = FUNCT_3.one := by
        rw [XCMPLX_1.th176 (rC hr1) (rC hr2)]; exact hmul
      have h1eq : -ᶜ i1 = FUNCT_3.one := NAT_1.th15 hn1 hn2 hnegmul
      have h2eq : -ᶜ i2 = FUNCT_3.one := NAT_1.th15 hn2 hn1 (by rw [XCMPLX_0.mul_comm (rC (neg_isReal hr2)) (rC (neg_isReal hr1))]; exact hnegmul)
      exact Or.inr ⟨by rw [← neg_neg hr1, h1eq], by rw [← neg_neg hr2, h2eq]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact mul_one one_isReal
    · rw [XCMPLX_1.th176 (rC one_isReal) (rC one_isReal)]
      exact mul_one one_isReal

/-- `INT_1:10`: `i1 * i2 = -1 ↔ (i1 = -1 ∧ i2 = 1) ∨ (i1 = 1 ∧ i2 = -1)`. -/
theorem th10 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    i1 *ᶜ i2 = -ᶜ FUNCT_3.one ↔
      (i1 = -ᶜ FUNCT_3.one ∧ i2 = FUNCT_3.one) ∨ (i1 = FUNCT_3.one ∧ i2 = -ᶜ FUNCT_3.one) := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  constructor
  · intro hmul
    have hneg : (-ᶜ i1) *ᶜ i2 = FUNCT_3.one := by
      rw [XCMPLX_1.th174 (rC hr1) (rC hr2), hmul, neg_neg one_isReal]
    rcases (th9 (neg_isInteger hi1) hi2).mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [← neg_neg hr1, h1], h2⟩
    · exact Or.inr ⟨by rw [← neg_neg hr1, h1, neg_neg one_isReal], h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [XCMPLX_1.th174 (rC one_isReal) (rC one_isReal), mul_one one_isReal]
    · rw [← XCMPLX_1.th175 (rC one_isReal) (rC one_isReal), XCMPLX_1.th174 (rC one_isReal) (rC one_isReal), mul_one one_isReal]

/-- `INT_1:Lm6`: If `i0 ≤ i1` for integers, then `∃ k ∈ NAT, i0 + k = i1`. -/
theorem lm6 {i0 i1 : TarskiSet.{u}} (hi0 : isInteger i0) (hi1 : isInteger i1)
    (hle : i0 ≤ᵉ i1) : ∃ k : TarskiSet.{u}, k ∈ NUMBERS.NAT ∧ i0 +ᶜ k = i1 := by
  have hr0 := integer_isReal hi0
  have hr1 := integer_isReal hi1
  refine ⟨i1 -ᶜ i0, th5 hi1 hi0 hle, ?_⟩
  rw [XCMPLX_0.add_comm (rC hr0) (rC (sub_isReal hr1 hr0))]
  exact sub_add_cancel hr1 hr0

/-- `INT_1:Lm7`: If `i0 ≤ i1` for integers, then `∃ k ∈ NAT, i1 - k = i0`. -/
theorem lm7 {i0 i1 : TarskiSet.{u}} (hi0 : isInteger i0) (hi1 : isInteger i1)
    (hle : i0 ≤ᵉ i1) : ∃ k : TarskiSet.{u}, k ∈ NUMBERS.NAT ∧ i1 -ᶜ k = i0 := by
  have hr0 := integer_isReal hi0
  have hr1 := integer_isReal hi1
  refine ⟨i1 -ᶜ i0, th5 hi1 hi0 hle, ?_⟩
  have hsum : (i1 -ᶜ (i1 -ᶜ i0)) +ᶜ (i1 -ᶜ i0) = i0 +ᶜ (i1 -ᶜ i0) := by
    rw [sub_add_cancel hr1 (sub_isReal hr1 hr0),
      XCMPLX_0.add_comm (rC hr0) (rC (sub_isReal hr1 hr0)),
      sub_add_cancel hr1 hr0]
  exact XCMPLX_1.th2 (rC (sub_isReal hr1 (sub_isReal hr1 hr0))) (rC hr0) (rC (sub_isReal hr1 hr0)) hsum

/-! ## Integer separation, induction, and extremum schemes -/

/-- `INT_1:sch 1` (`SepInt`): Separation scheme for subsets of `INT`. -/
theorem sch_SepInt (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, X ⊆ NUMBERS.INT ∧
      ∀ x : TarskiSet.{u}, isInteger x → (x ∈ X ↔ P x) := by
  refine ⟨AXIOMS.sep NUMBERS.INT P, ?_, ?_⟩
  · intro y hy; exact ((AXIOMS.sep_iff NUMBERS.INT P y).mp hy).1
  · intro x hx
    rw [AXIOMS.sep_iff NUMBERS.INT P x]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- `INT_1:sch 2` (`IntIndUp`): Upward induction on integers from `F`. -/
theorem sch_IntIndUp {F : TarskiSet.{u}} (hF : isInteger F) (P : TarskiSet.{u} → Prop)
    (hBase : P F)
    (hStep : ∀ i2 : TarskiSet.{u}, isInteger i2 → F ≤ᵉ i2 → P i2 → P (i2 +ᶜ FUNCT_3.one)) :
    ∀ i0 : TarskiSet.{u}, isInteger i0 → F ≤ᵉ i0 → P i0 := by
  have hFr := integer_isReal hF
  let Q : TarskiSet.{u} → Prop := fun k => ∀ i2 : TarskiSet.{u}, isInteger i2 → k = i2 -ᶜ F → P i2
  have hQ0 : Q ∅ := by
    intro i2 hi2 h0
    have hr2 := integer_isReal hi2
    have heq : i2 = F := by
      have := sub_add_cancel hr2 hFr
      rw [← h0, zero_add hFr] at this
      exact this.symm
    rw [heq]; exact hBase
  have hQstep : ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → Q k → Q (k +ᶜ FUNCT_3.one) := by
    intro k hk hQk i2 hi2 hk1
    have hr2 := integer_isReal hi2
    have hkr := nat_isReal hk
    have hi2m1_int : isInteger (i2 -ᶜ FUNCT_3.one) := sub_isInteger hi2 one_isInteger
    have hi2m1_r := integer_isReal hi2m1_int
    have hkeq : k = (i2 -ᶜ FUNCT_3.one) -ᶜ F := by
      have hsum : (k +ᶜ FUNCT_3.one) +ᶜ F = i2 := by
        rw [hk1]; exact sub_add_cancel hr2 hFr
      have h1 : k +ᶜ F = i2 -ᶜ FUNCT_3.one := by
        have hs : (k +ᶜ F) +ᶜ FUNCT_3.one = (i2 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
          rw [sub_add_cancel hr2 one_isReal,
            ← XCMPLX_1.th1 (rC hkr) (rC hFr) (rC one_isReal),
            XCMPLX_0.add_comm (rC hFr) (rC one_isReal),
            XCMPLX_1.th1 (rC hkr) (rC one_isReal) (rC hFr), hsum]
        exact XCMPLX_1.th2 (rC (add_isReal hkr hFr)) (rC hi2m1_r) (rC one_isReal) hs
      have hs2 : k +ᶜ F = ((i2 -ᶜ FUNCT_3.one) -ᶜ F) +ᶜ F := by
        rw [sub_add_cancel hi2m1_r hFr]; exact h1
      exact XCMPLX_1.th2 (rC hkr) (rC (sub_isReal hi2m1_r hFr)) (rC hFr) hs2
    have hFle : F ≤ᵉ i2 -ᶜ FUNCT_3.one := by
      have hsum : F +ᶜ k = i2 -ᶜ FUNCT_3.one := by
        rw [hkeq, XCMPLX_0.add_comm (rC hFr) (rC (sub_isReal hi2m1_r hFr))]
        exact sub_add_cancel hi2m1_r hFr
      exact th6 hF hi2m1_int (nat_mem_omega hk) hsum
    have hPprev : P (i2 -ᶜ FUNCT_3.one) := hQk (i2 -ᶜ FUNCT_3.one) hi2m1_int hkeq
    have hPnext := hStep (i2 -ᶜ FUNCT_3.one) hi2m1_int hFle hPprev
    rwa [sub_add_cancel hr2 one_isReal] at hPnext
  intro i0 hi0 hle
  have hl : i0 -ᶜ F ∈ NUMBERS.NAT := th5 hi0 hF hle
  exact NAT_1.sch_Ind Q hQ0 hQstep (i0 -ᶜ F) hl i0 hi0 rfl

/-- `INT_1:sch 3` (`IntIndDown`): Downward induction on integers from `F`. -/
theorem sch_IntIndDown {F : TarskiSet.{u}} (hF : isInteger F) (P : TarskiSet.{u} → Prop)
    (hBase : P F)
    (hStep : ∀ i2 : TarskiSet.{u}, isInteger i2 → i2 ≤ᵉ F → P i2 → P (i2 -ᶜ FUNCT_3.one)) :
    ∀ i0 : TarskiSet.{u}, isInteger i0 → i0 ≤ᵉ F → P i0 := by
  have hFr := integer_isReal hF
  let Q : TarskiSet.{u} → Prop := fun x => ∀ i2 : TarskiSet.{u}, isInteger i2 → x = -ᶜ i2 → P i2
  have hQ0 : Q (-ᶜ F) := by
    intro i2 hi2 heq
    have hr2 := integer_isReal hi2
    have h2 : i2 = F := by
      have hneg := congrArg XCMPLX_0.neg heq
      rw [neg_neg hFr, neg_neg hr2] at hneg
      exact hneg.symm
    rw [h2]; exact hBase
  have hQstep : ∀ i2 : TarskiSet.{u}, isInteger i2 → (-ᶜ F) ≤ᵉ i2 → Q i2 → Q (i2 +ᶜ FUNCT_3.one) := by
    intro i2 hi2 hle hQi2 i3 hi3 heq
    have hr2 := integer_isReal hi2
    have hr3 := integer_isReal hi3
    have hi3p1_int : isInteger (i3 +ᶜ FUNCT_3.one) := add_isInteger hi3 one_isInteger
    have hi3p1_r := integer_isReal hi3p1_int
    have hi2eq : i2 = -ᶜ (i3 +ᶜ FUNCT_3.one) := by
      have h1 : (i3 +ᶜ FUNCT_3.one) +ᶜ i2 = ∅ := by
        rw [← XCMPLX_1.th1 (rC hr3) (rC one_isReal) (rC hr2),
          XCMPLX_0.add_comm (rC one_isReal) (rC hr2), heq, XCMPLX_0.def6 (rC hr3)]
      exact XCMPLX_0.neg_uniq (rC hi3p1_r) (rC hr2) h1
    have hle3 : i3 +ᶜ FUNCT_3.one ≤ᵉ F := by
      rw [hi2eq] at hle
      exact (XREAL_1.th24 hi3p1_r hFr).mpr hle
    have hPprev : P (i3 +ᶜ FUNCT_3.one) := hQi2 (i3 +ᶜ FUNCT_3.one) hi3p1_int hi2eq
    have hPnext := hStep (i3 +ᶜ FUNCT_3.one) hi3p1_int hle3 hPprev
    rwa [add_sub_cancel hr3 one_isReal] at hPnext
  intro i0 hi0 hle
  have hr0 := integer_isReal hi0
  have hneg_le : (-ᶜ F) ≤ᵉ (-ᶜ i0) := (XREAL_1.th24 hr0 hFr).mp hle
  exact sch_IntIndUp (neg_isInteger hF) Q hQ0 hQstep (-ᶜ i0) (neg_isInteger hi0) hneg_le i0 hi0 rfl

/-- `INT_1:sch 4` (`IntIndFull`): Full bidirectional induction on integers from `F`. -/
theorem sch_IntIndFull {F : TarskiSet.{u}} (hF : isInteger F) (P : TarskiSet.{u} → Prop)
    (hBase : P F)
    (hStep : ∀ i2 : TarskiSet.{u}, isInteger i2 → P i2 → P (i2 -ᶜ FUNCT_3.one) ∧ P (i2 +ᶜ FUNCT_3.one)) :
    ∀ i0 : TarskiSet.{u}, isInteger i0 → P i0 := by
  intro i0 hi0
  rcases le_total_r (integer_isReal hi0) (integer_isReal hF) with hle | hge
  · exact sch_IntIndDown hF P hBase (fun i2 hi2 _ hP => (hStep i2 hi2 hP).1) i0 hi0 hle
  · exact sch_IntIndUp hF P hBase (fun i2 hi2 _ hP => (hStep i2 hi2 hP).2) i0 hi0 hge

/-- `INT_1:sch 5` (`IntMin`): Minimum integer satisfying `P` when bounded below by `F`. -/
theorem sch_IntMin {F : TarskiSet.{u}} (hF : isInteger F) (P : TarskiSet.{u} → Prop)
    (hBdd : ∀ i1 : TarskiSet.{u}, isInteger i1 → P i1 → F ≤ᵉ i1)
    (hEx : ∃ i1 : TarskiSet.{u}, isInteger i1 ∧ P i1) :
    ∃ i0 : TarskiSet.{u}, isInteger i0 ∧ P i0 ∧
      ∀ i1 : TarskiSet.{u}, isInteger i1 → P i1 → i0 ≤ᵉ i1 := by
  have hFr := integer_isReal hF
  let Q : TarskiSet.{u} → Prop := fun k => P (F +ᶜ k)
  rcases hEx with ⟨i1, hi1, hPi1⟩
  rcases lm6 hF hi1 (hBdd i1 hi1 hPi1) with ⟨k, hk, hFk⟩
  have hQex : ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ Q n :=
    ⟨k, omega_isNatural hk, by show P (F +ᶜ k); rw [hFk]; exact hPi1⟩
  rcases NAT_1.sch_Min Q hQex with ⟨l, hl, hQl, hMin⟩
  have hi0_int : isInteger (F +ᶜ l) := add_isInteger hF (natural_isInteger hl)
  refine ⟨F +ᶜ l, hi0_int, hQl, ?_⟩
  intro j hj hPj
  rcases lm6 hF hj (hBdd j hj hPj) with ⟨n, hn, hFn⟩
  have hln : l ≤ᵉ n := hMin n (omega_isNatural hn) (by show P (F +ᶜ n); rw [hFn]; exact hPj)
  have h := (XREAL_1.th6 (nat_isReal hl) (nat_isReal (omega_isNatural hn)) hFr).mp hln
  rw [XCMPLX_0.add_comm (rC (nat_isReal hl)) (rC hFr),
    XCMPLX_0.add_comm (rC (nat_isReal (omega_isNatural hn))) (rC hFr), hFn] at h
  exact h

/-- `INT_1:sch 6` (`IntMax`): Maximum integer satisfying `P` when bounded above by `F`. -/
theorem sch_IntMax {F : TarskiSet.{u}} (hF : isInteger F) (P : TarskiSet.{u} → Prop)
    (hBdd : ∀ i1 : TarskiSet.{u}, isInteger i1 → P i1 → i1 ≤ᵉ F)
    (hEx : ∃ i1 : TarskiSet.{u}, isInteger i1 ∧ P i1) :
    ∃ i0 : TarskiSet.{u}, isInteger i0 ∧ P i0 ∧
      ∀ i1 : TarskiSet.{u}, isInteger i1 → P i1 → i1 ≤ᵉ i0 := by
  have hFr := integer_isReal hF
  let Q : TarskiSet.{u} → Prop := fun k => P (F -ᶜ k)
  rcases hEx with ⟨i1, hi1, hPi1⟩
  rcases lm7 hi1 hF (hBdd i1 hi1 hPi1) with ⟨k, hk, hFk⟩
  have hQex : ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ Q n :=
    ⟨k, omega_isNatural hk, by show P (F -ᶜ k); rw [hFk]; exact hPi1⟩
  rcases NAT_1.sch_Min Q hQex with ⟨l, hl, hQl, hMin⟩
  have hi0_int : isInteger (F -ᶜ l) := sub_isInteger hF (natural_isInteger hl)
  refine ⟨F -ᶜ l, hi0_int, hQl, ?_⟩
  intro j hj hPj
  rcases lm7 hj hF (hBdd j hj hPj) with ⟨n, hn, hFn⟩
  have hln : l ≤ᵉ n := hMin n (omega_isNatural hn) (by show P (F -ᶜ n); rw [hFn]; exact hPj)
  have hneg : (-ᶜ n) ≤ᵉ (-ᶜ l) := (XREAL_1.th24 (nat_isReal hl) (nat_isReal (omega_isNatural hn))).mp hln
  have h := (XREAL_1.th6 (neg_isReal (nat_isReal (omega_isNatural hn))) (neg_isReal (nat_isReal hl)) hFr).mp hneg
  rw [XCMPLX_0.add_comm (rC (neg_isReal (nat_isReal (omega_isNatural hn)))) (rC hFr),
    XCMPLX_0.add_comm (rC (neg_isReal (nat_isReal hl))) (rC hFr)] at h
  change (F -ᶜ n) ≤ᵉ (F -ᶜ l) at h
  rwa [hFn] at h

/-! ## Divisibility and congruence (`Def3`–`Def5`, `Th11`–`Th22`) -/

/-- `INT_1:def 3`: `i1 divides i2 ↔ ∃ i3, isInteger i3 ∧ i2 = i1 * i3`. -/
def divides (i1 i2 : TarskiSet.{u}) : Prop :=
  ∃ i3 : TarskiSet.{u}, isInteger i3 ∧ i2 = i1 *ᶜ i3

/-- `INT_1:def 3`: definitional equivalence for `divides`. -/
theorem def3 (i1 i2 : TarskiSet.{u}) :
    divides i1 i2 ↔ ∃ i3 : TarskiSet.{u}, isInteger i3 ∧ i2 = i1 *ᶜ i3 := Iff.rfl

/-- Reflexivity of `divides`. -/
theorem divides_refl {a : TarskiSet.{u}} (ha : isInteger a) : divides a a :=
  ⟨FUNCT_3.one, one_isInteger, (mul_one (integer_isReal ha)).symm⟩

/-- `INT_1:def 4`: `i1, i2 are_congruent_mod i3 ↔ i3 divides (i1 - i2)`. -/
def are_congruent_mod (i1 i2 i3 : TarskiSet.{u}) : Prop :=
  divides i3 (i1 -ᶜ i2)

/-- `INT_1:def 4`: definitional equivalence for `are_congruent_mod`. -/
theorem def4 (i1 i2 i3 : TarskiSet.{u}) :
    are_congruent_mod i1 i2 i3 ↔ divides i3 (i1 -ᶜ i2) := Iff.rfl

/-- `INT_1:def 5` (redefinition): `i1, i2 are_congruent_mod i3 ↔ ∃ i4, isInteger i4 ∧ i3 * i4 = i1 - i2`. -/
theorem def5 (i1 i2 i3 : TarskiSet.{u}) :
    are_congruent_mod i1 i2 i3 ↔
      ∃ i4 : TarskiSet.{u}, isInteger i4 ∧ i3 *ᶜ i4 = i1 -ᶜ i2 := by
  constructor
  · rintro ⟨i4, hi4, heq⟩; exact ⟨i4, hi4, heq.symm⟩
  · rintro ⟨i4, hi4, heq⟩; exact ⟨i4, hi4, heq.symm⟩

/-- `INT_1:11`: `i1, i1 are_congruent_mod i2`. -/
theorem th11 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    are_congruent_mod i1 i1 i2 := by
  refine (def5 i1 i1 i2).mpr ⟨∅, zero_isInteger, ?_⟩
  rw [mul_zero (integer_isReal hi2), XCMPLX_1.th14 (rC (integer_isReal hi1))]

/-- `INT_1:12`: `i1, 0 are_congruent_mod i1 ∧ 0, i1 are_congruent_mod i1`. -/
theorem th12 {i1 : TarskiSet.{u}} (hi1 : isInteger i1) :
    are_congruent_mod i1 ∅ i1 ∧ are_congruent_mod ∅ i1 i1 := by
  have hr1 := integer_isReal hi1
  constructor
  · refine (def5 i1 ∅ i1).mpr ⟨FUNCT_3.one, one_isInteger, ?_⟩
    rw [mul_one hr1, XCMPLX_0.def8, neg_zero, add_zero hr1]
  · refine (def5 ∅ i1 i1).mpr ⟨-ᶜ FUNCT_3.one, neg_isInteger one_isInteger, ?_⟩
    rw [← XCMPLX_1.th175 (rC hr1) (rC one_isReal), XCMPLX_1.th174 (rC hr1) (rC one_isReal),
      mul_one hr1, XCMPLX_0.def8, zero_add (neg_isReal hr1)]

/-- `INT_1:13`: `i1, i2 are_congruent_mod 1`. -/
theorem th13 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    are_congruent_mod i1 i2 FUNCT_3.one := by
  refine (def5 i1 i2 FUNCT_3.one).mpr ⟨i1 -ᶜ i2, sub_isInteger hi1 hi2, ?_⟩
  exact one_mul (sub_isReal (integer_isReal hi1) (integer_isReal hi2))

/-- `INT_1:14`: Symmetry of congruence mod `i3`. -/
theorem th14 {i1 i2 i3 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2)
    (hi3 : isInteger i3) (h : are_congruent_mod i1 i2 i3) :
    are_congruent_mod i2 i1 i3 := by
  rcases (def5 i1 i2 i3).mp h with ⟨i4, hi4, heq⟩
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hr3 := integer_isReal hi3
  have hr4 := integer_isReal hi4
  refine (def5 i2 i1 i3).mpr ⟨-ᶜ i4, neg_isInteger hi4, ?_⟩
  rw [← XCMPLX_1.th175 (rC hr3) (rC hr4), XCMPLX_1.th174 (rC hr3) (rC hr4),
    heq, XCMPLX_1.th142 (rC hr1) (rC hr2)]

/-- `INT_1:15`: Transitivity of congruence mod `i5`. -/
theorem th15 {i1 i2 i3 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi3 : isInteger i3) (hi5 : isInteger i5)
    (h12 : are_congruent_mod i1 i2 i5) (h23 : are_congruent_mod i2 i3 i5) :
    are_congruent_mod i1 i3 i5 := by
  rcases (def5 i1 i2 i5).mp h12 with ⟨a, ha, hae⟩
  rcases (def5 i2 i3 i5).mp h23 with ⟨b, hb, hbe⟩
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hr3 := integer_isReal hi3
  have hr5 := integer_isReal hi5
  have hra := integer_isReal ha
  have hrb := integer_isReal hb
  refine (def5 i1 i3 i5).mpr ⟨a +ᶜ b, add_isInteger ha hb, ?_⟩
  rw [XCMPLX_1.th8 (rC hr5) (rC hra) (rC hrb), hae, hbe]
  rw [XCMPLX_0.def8 i2 i3, XCMPLX_0.def8 i1 i3,
    XCMPLX_1.th1 (rC (sub_isReal hr1 hr2)) (rC hr2) (rC (neg_isReal hr3)),
    sub_add_cancel hr1 hr2]

/-- `INT_1:16`: Addition preserves congruence mod `i5`. -/
theorem th16 {i1 i2 i3 i4 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi3 : isInteger i3)
    (hi4 : isInteger i4) (hi5 : isInteger i5)
    (h12 : are_congruent_mod i1 i2 i5) (h34 : are_congruent_mod i3 i4 i5) :
    are_congruent_mod (i1 +ᶜ i3) (i2 +ᶜ i4) i5 := by
  rcases (def5 i1 i2 i5).mp h12 with ⟨a, ha, hae⟩
  rcases (def5 i3 i4 i5).mp h34 with ⟨b, hb, hbe⟩
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hr3 := integer_isReal hi3
  have hr4 := integer_isReal hi4
  have hr5 := integer_isReal hi5
  refine (def5 (i1 +ᶜ i3) (i2 +ᶜ i4) i5).mpr ⟨a +ᶜ b, add_isInteger ha hb, ?_⟩
  rw [XCMPLX_1.th8 (rC hr5) (rC (integer_isReal ha)) (rC (integer_isReal hb)), hae, hbe]
  have hsum : ((i1 -ᶜ i2) +ᶜ (i3 -ᶜ i4)) +ᶜ (i2 +ᶜ i4) = (i1 +ᶜ i3) := by
    rw [XCMPLX_1.th1 (rC (add_isReal (sub_isReal hr1 hr2) (sub_isReal hr3 hr4))) (rC hr2) (rC hr4),
      ← XCMPLX_1.th1 (rC (sub_isReal hr1 hr2)) (rC (sub_isReal hr3 hr4)) (rC hr2),
      XCMPLX_0.add_comm (rC (sub_isReal hr3 hr4)) (rC hr2),
      XCMPLX_1.th1 (rC (sub_isReal hr1 hr2)) (rC hr2) (rC (sub_isReal hr3 hr4)),
      sub_add_cancel hr1 hr2,
      ← XCMPLX_1.th1 (rC hr1) (rC (sub_isReal hr3 hr4)) (rC hr4),
      sub_add_cancel hr3 hr4]
  have hsum2 : ((i1 +ᶜ i3) -ᶜ (i2 +ᶜ i4)) +ᶜ (i2 +ᶜ i4) = (i1 +ᶜ i3) :=
    sub_add_cancel (add_isReal hr1 hr3) (add_isReal hr2 hr4)
  exact XCMPLX_1.th2
    (rC (add_isReal (sub_isReal hr1 hr2) (sub_isReal hr3 hr4)))
    (rC (sub_isReal (add_isReal hr1 hr3) (add_isReal hr2 hr4)))
    (rC (add_isReal hr2 hr4))
    (hsum.trans hsum2.symm)

/-- `INT_1:17`: Subtraction preserves congruence mod `i5`. -/
theorem th17 {i1 i2 i3 i4 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi3 : isInteger i3)
    (hi4 : isInteger i4) (hi5 : isInteger i5)
    (h12 : are_congruent_mod i1 i2 i5) (h34 : are_congruent_mod i3 i4 i5) :
    are_congruent_mod (i1 -ᶜ i3) (i2 -ᶜ i4) i5 := by
  have hneg : are_congruent_mod (-ᶜ i3) (-ᶜ i4) i5 := by
    rcases (def5 i3 i4 i5).mp h34 with ⟨b, hb, hbe⟩
    have hr3 := integer_isReal hi3
    have hr4 := integer_isReal hi4
    have hr5 := integer_isReal hi5
    have hrb := integer_isReal hb
    refine (def5 (-ᶜ i3) (-ᶜ i4) i5).mpr ⟨-ᶜ b, neg_isInteger hb, ?_⟩
    rw [← XCMPLX_1.th175 (rC hr5) (rC hrb), XCMPLX_1.th174 (rC hr5) (rC hrb), hbe,
      XCMPLX_1.th161 (rC hr3) (rC hr4), XCMPLX_0.def8, neg_neg hr4]
  exact th16 hi1 hi2 (neg_isInteger hi3) (neg_isInteger hi4) hi5 h12 hneg

/-- `INT_1:18`: Multiplication preserves congruence mod `i5`. -/
theorem th18 {i1 i2 i3 i4 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi3 : isInteger i3)
    (hi4 : isInteger i4) (hi5 : isInteger i5)
    (h12 : are_congruent_mod i1 i2 i5) (h34 : are_congruent_mod i3 i4 i5) :
    are_congruent_mod (i1 *ᶜ i3) (i2 *ᶜ i4) i5 := by
  rcases (def5 i1 i2 i5).mp h12 with ⟨a, ha, hae⟩
  rcases (def5 i3 i4 i5).mp h34 with ⟨b, hb, hbe⟩
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hr3 := integer_isReal hi3
  have hr4 := integer_isReal hi4
  have hr5 := integer_isReal hi5
  have hra := integer_isReal ha
  have hrb := integer_isReal hb
  have hc_int : isInteger ((a *ᶜ i3) +ᶜ (i2 *ᶜ b)) :=
    add_isInteger (mul_isInteger ha hi3) (mul_isInteger hi2 hb)
  refine (def5 (i1 *ᶜ i3) (i2 *ᶜ i4) i5).mpr ⟨(a *ᶜ i3) +ᶜ (i2 *ᶜ b), hc_int, ?_⟩
  rw [XCMPLX_1.th8 (rC hr5) (rC (mul_isReal hra hr3)) (rC (mul_isReal hr2 hrb)),
    XCMPLX_1.th4 (rC hr5) (rC hra) (rC hr3), hae,
    XCMPLX_0.mul_comm (rC hr2) (rC hrb), XCMPLX_1.th4 (rC hr5) (rC hrb) (rC hr2), hbe,
    XCMPLX_0.mul_comm (rC (sub_isReal hr1 hr2)) (rC hr3),
    XCMPLX_1.th40 (rC hr3) (rC hr1) (rC hr2),
    XCMPLX_0.mul_comm (rC hr3) (rC hr1), XCMPLX_0.mul_comm (rC hr3) (rC hr2),
    XCMPLX_0.mul_comm (rC (sub_isReal hr3 hr4)) (rC hr2),
    XCMPLX_1.th40 (rC hr2) (rC hr3) (rC hr4)]
  rw [XCMPLX_0.def8 (i2 *ᶜ i3) (i2 *ᶜ i4), XCMPLX_0.def8 (i1 *ᶜ i3) (i2 *ᶜ i4),
    XCMPLX_1.th1 (rC (sub_isReal (mul_isReal hr1 hr3) (mul_isReal hr2 hr3)))
      (rC (mul_isReal hr2 hr3)) (rC (neg_isReal (mul_isReal hr2 hr4))),
    sub_add_cancel (mul_isReal hr1 hr3) (mul_isReal hr2 hr3)]

/-- `INT_1:19`: `(i1 + i2), i3 are_congruent_mod i5 ↔ i1, (i3 - i2) are_congruent_mod i5`. -/
theorem th19 {i1 i2 i3 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi3 : isInteger i3) (_hi5 : isInteger i5) :
    are_congruent_mod (i1 +ᶜ i2) i3 i5 ↔ are_congruent_mod i1 (i3 -ᶜ i2) i5 := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hr3 := integer_isReal hi3
  have heq : (i1 +ᶜ i2) -ᶜ i3 = i1 -ᶜ (i3 -ᶜ i2) := by
    rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_1.th161 (rC hr3) (rC hr2),
      ← XCMPLX_1.th1 (rC hr1) (rC hr2) (rC (neg_isReal hr3)),
      XCMPLX_0.add_comm (rC hr2) (rC (neg_isReal hr3))]
  rw [def5, def5, heq]

/-- `INT_1:20`: If `i4 * i5 = i3`, then congruence mod `i3` implies congruence mod `i4`. -/
theorem th20 {i1 i2 i3 i4 i5 : TarskiSet.{u}}
    (_hi1 : isInteger i1) (_hi2 : isInteger i2) (_hi3 : isInteger i3)
    (hi4 : isInteger i4) (hi5 : isInteger i5)
    (hmul : i4 *ᶜ i5 = i3) (h : are_congruent_mod i1 i2 i3) :
    are_congruent_mod i1 i2 i4 := by
  rcases (def5 i1 i2 i3).mp h with ⟨k, hk, hke⟩
  refine (def5 i1 i2 i4).mpr ⟨i5 *ᶜ k, mul_isInteger hi5 hk, ?_⟩
  rw [XCMPLX_1.th4 (rC (integer_isReal hi4)) (rC (integer_isReal hi5)) (rC (integer_isReal hk)),
    hmul, hke]

/-- `INT_1:21`: `i1, i2 are_congruent_mod i5 ↔ (i1 + i5), i2 are_congruent_mod i5`. -/
theorem th21 {i1 i2 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi5 : isInteger i5) :
    are_congruent_mod i1 i2 i5 ↔ are_congruent_mod (i1 +ᶜ i5) i2 i5 := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hr5 := integer_isReal hi5
  have heq : (i1 +ᶜ i5) -ᶜ i2 = (i1 -ᶜ i2) +ᶜ i5 := by
    rw [XCMPLX_0.def8, XCMPLX_0.def8,
      ← XCMPLX_1.th1 (rC hr1) (rC hr5) (rC (neg_isReal hr2)),
      XCMPLX_0.add_comm (rC hr5) (rC (neg_isReal hr2)),
      XCMPLX_1.th1 (rC hr1) (rC (neg_isReal hr2)) (rC hr5)]
  constructor
  · intro h
    rcases (def5 i1 i2 i5).mp h with ⟨a, ha, hae⟩
    refine (def5 (i1 +ᶜ i5) i2 i5).mpr ⟨a +ᶜ FUNCT_3.one, add_isInteger ha one_isInteger, ?_⟩
    rw [XCMPLX_1.th8 (rC hr5) (rC (integer_isReal ha)) (rC one_isReal),
      hae, mul_one hr5, heq]
  · intro h
    rcases (def5 (i1 +ᶜ i5) i2 i5).mp h with ⟨a, ha, hae⟩
    refine (def5 i1 i2 i5).mpr ⟨a -ᶜ FUNCT_3.one, sub_isInteger ha one_isInteger, ?_⟩
    rw [XCMPLX_1.th40 (rC hr5) (rC (integer_isReal ha)) (rC one_isReal),
      hae, mul_one hr5, heq, add_sub_cancel (sub_isReal hr1 hr2) hr5]

/-- `INT_1:22`: `i1, i2 are_congruent_mod i5 ↔ (i1 - i5), i2 are_congruent_mod i5`. -/
theorem th22 {i1 i2 i5 : TarskiSet.{u}}
    (hi1 : isInteger i1) (hi2 : isInteger i2) (hi5 : isInteger i5) :
    are_congruent_mod i1 i2 i5 ↔ are_congruent_mod (i1 -ᶜ i5) i2 i5 := by
  have h := th21 (sub_isInteger hi1 hi5) hi2 hi5
  rw [sub_add_cancel (integer_isReal hi1) (integer_isReal hi5)] at h
  exact h.symm

/-! ## Uniqueness for floor/ceiling, Archimedean lemma, floor, and ceiling (`Th23`–`Th41`) -/

/-- `INT_1:23`: Uniqueness of floor: if `i1, i2` are integers with
`i1 ≤ r`, `r - 1 < i1`, `i2 ≤ r`, `r - 1 < i2`, then `i1 = i2`. -/
theorem th23 {r i1 i2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hi1 : isInteger i1) (hi2 : isInteger i2)
    (h1a : i1 ≤ᵉ r) (h1b : r -ᶜ FUNCT_3.one <ᵉ i1)
    (h2a : i2 ≤ᵉ r) (h2b : r -ᶜ FUNCT_3.one <ᵉ i2) : i1 = i2 := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  rcases le_total_r hr1 hr2 with hle | hge
  · by_cases heq : i1 = i2
    · exact heq
    · have hlt : i1 <ᵉ i2 := ⟨hle, heq⟩
      have h1le : i1 +ᶜ FUNCT_3.one ≤ᵉ i2 := th7 hi1 hi2 hlt
      have hrlt : r <ᵉ i1 +ᶜ FUNCT_3.one := by
        have h := lt_add_right (sub_isReal hr one_isReal) hr1 one_isReal h1b
        rwa [sub_add_cancel hr one_isReal] at h
      have hcontra : r <ᵉ r := lt_of_lt_of_le_r hr (add_isReal hr1 one_isReal) hr hrlt
        (le_trans_r (add_isReal hr1 one_isReal) hr2 hr h1le h2a)
      exact absurd rfl hcontra.2
  · by_cases heq : i2 = i1
    · exact heq.symm
    · have hlt : i2 <ᵉ i1 := ⟨hge, heq⟩
      have h2le : i2 +ᶜ FUNCT_3.one ≤ᵉ i1 := th7 hi2 hi1 hlt
      have hrlt : r <ᵉ i2 +ᶜ FUNCT_3.one := by
        have h := lt_add_right (sub_isReal hr one_isReal) hr2 one_isReal h2b
        rwa [sub_add_cancel hr one_isReal] at h
      have hcontra : r <ᵉ r := lt_of_lt_of_le_r hr (add_isReal hr2 one_isReal) hr hrlt
        (le_trans_r (add_isReal hr2 one_isReal) hr1 hr h2le h1a)
      exact absurd rfl hcontra.2

/-- `INT_1:24`: Uniqueness of ceiling: if `i1, i2` are integers with
`r ≤ i1`, `i1 < r + 1`, `r ≤ i2`, `i2 < r + 1`, then `i1 = i2`. -/
theorem th24 {r i1 i2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hi1 : isInteger i1) (hi2 : isInteger i2)
    (h1a : r ≤ᵉ i1) (h1b : i1 <ᵉ r +ᶜ FUNCT_3.one)
    (h2a : r ≤ᵉ i2) (h2b : i2 <ᵉ r +ᶜ FUNCT_3.one) : i1 = i2 := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  rcases le_total_r hr1 hr2 with hle | hge
  · by_cases heq : i1 = i2
    · exact heq
    · have h1le : i1 +ᶜ FUNCT_3.one ≤ᵉ i2 := th7 hi1 hi2 ⟨hle, heq⟩
      have hrp1 : r +ᶜ FUNCT_3.one ≤ᵉ i1 +ᶜ FUNCT_3.one :=
        (XREAL_1.th6 hr hr1 one_isReal).mp h1a
      have hcontra : r +ᶜ FUNCT_3.one <ᵉ r +ᶜ FUNCT_3.one :=
        lt_of_le_of_lt_r (add_isReal hr one_isReal) hr2 (add_isReal hr one_isReal)
          (le_trans_r (add_isReal hr one_isReal) (add_isReal hr1 one_isReal) hr2 hrp1 h1le) h2b
      exact absurd rfl hcontra.2
  · by_cases heq : i2 = i1
    · exact heq.symm
    · have h2le : i2 +ᶜ FUNCT_3.one ≤ᵉ i1 := th7 hi2 hi1 ⟨hge, heq⟩
      have hrp1 : r +ᶜ FUNCT_3.one ≤ᵉ i2 +ᶜ FUNCT_3.one :=
        (XREAL_1.th6 hr hr2 one_isReal).mp h2a
      have hcontra : r +ᶜ FUNCT_3.one <ᵉ r +ᶜ FUNCT_3.one :=
        lt_of_le_of_lt_r (add_isReal hr one_isReal) hr1 (add_isReal hr one_isReal)
          (le_trans_r (add_isReal hr one_isReal) (add_isReal hr2 one_isReal) hr1 hrp1 h2le) h1b
      exact absurd rfl hcontra.2

/-- `INT_1:Lm8` (Archimedean property): For every real `r`, there exists `n ∈ NAT` with `r < n`. -/
theorem lm8 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ n : TarskiSet.{u}, n ∈ NUMBERS.NAT ∧ r <ᵉ n := by
  apply Classical.byContradiction
  intro hno
  have hle_all : ∀ n : TarskiSet.{u}, n ∈ NUMBERS.NAT → n ≤ᵉ r := by
    intro n hn
    have hnr := nat_isReal (omega_isNatural hn)
    rcases le_total_r hnr hr with hle | hge
    · exact hle
    · by_cases heq : r = n
      · rw [heq]; exact le_refl_r hnr
      · exact (hno ⟨n, hn, ⟨hge, heq⟩⟩).elim
  let Y := AXIOMS.sep NUMBERS.REAL (fun y => ∀ n : TarskiSet.{u}, n ∈ NUMBERS.NAT → n ≤ᵉ y)
  have hYsub : Y ⊆ NUMBERS.REAL := fun y hy => ((AXIOMS.sep_iff NUMBERS.REAL _ y).mp hy).1
  have hrY : r ∈ Y := (AXIOMS.sep_iff NUMBERS.REAL _ r).mpr ⟨(XREAL_0.def1 r).mp hr, hle_all⟩
  have hXY : ∀ x y : TarskiSet.{u}, x ∈ NUMBERS.NAT → y ∈ Y → x ≤ᵉ y := by
    intro x y hx hy
    exact ((AXIOMS.sep_iff NUMBERS.REAL _ y).mp hy).2 x hx
  rcases AXIOMS.th1 NUMBERS.NAT_sub_REAL hYsub hXY with ⟨s, hs_mem, hsep⟩
  have hs : XREAL_0.isReal s := (XREAL_0.def1 s).mpr hs_mem
  have hs_ub : ∀ n : TarskiSet.{u}, n ∈ NUMBERS.NAT → n ≤ᵉ s := fun n hn => (hsep n r hn hrY).1
  have hsm1_Y : (s -ᶜ FUNCT_3.one) ∈ Y := by
    refine (AXIOMS.sep_iff NUMBERS.REAL _ _).mpr ⟨(XREAL_0.def1 _).mp (sub_isReal hs one_isReal), ?_⟩
    intro n hn
    have hnp1 : n +ᶜ FUNCT_3.one ∈ NUMBERS.NAT :=
      nat_mem_omega (NAT_1.add_isNatural (omega_isNatural hn) one_isNatural)
    have hle := hs_ub (n +ᶜ FUNCT_3.one) hnp1
    have hsub := (XREAL_1.th9 (add_isReal (nat_isReal (omega_isNatural hn)) one_isReal) hs one_isReal).mp hle
    rwa [add_sub_cancel (nat_isReal (omega_isNatural hn)) one_isReal] at hsub
  have hs_le_sm1 : s ≤ᵉ (s -ᶜ FUNCT_3.one) :=
    (hsep ∅ (s -ᶜ FUNCT_3.one) NUMBERS.zero_mem_NAT hsm1_Y).2
  have h1 : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th9 hs (sub_isReal hs one_isReal) hs).mp hs_le_sm1
    rw [XCMPLX_1.th14 (rC hs), XCMPLX_0.def8, XCMPLX_0.def8,
      XCMPLX_0.add_comm (rC hs) (rC (neg_isReal one_isReal)),
      ← XCMPLX_1.th1 (rC (neg_isReal one_isReal)) (rC hs) (rC (neg_isReal hs)),
      XCMPLX_0.def6 (rC hs), add_zero (neg_isReal one_isReal)] at h
    exact h
  have h2 : FUNCT_3.one ≤ᵉ ∅ := by
    have := (XREAL_1.th24 zero_isReal (neg_isReal one_isReal)).mp h1
    rwa [neg_neg one_isReal, neg_zero] at this
  exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h2)

/-- Existence of floor for every real `r`. -/
theorem floor_exists {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ i : TarskiSet.{u}, isInteger i ∧ i ≤ᵉ r ∧ r -ᶜ FUNCT_3.one <ᵉ i := by
  rcases lm8 hr with ⟨n, hn, hrn⟩
  rcases lm8 (neg_isReal hr) with ⟨m, hm, hnegrm⟩
  have hnr := nat_isReal (omega_isNatural hn)
  have hmr := nat_isReal (omega_isNatural hm)
  have hnegm_le_r : -ᶜ m ≤ᵉ r := by
    have h := (XREAL_1.th24 (neg_isReal hr) hmr).mp hnegrm.1
    rwa [neg_neg hr] at h
  let P : TarskiSet.{u} → Prop := fun i => i ≤ᵉ r
  have hBdd : ∀ i1 : TarskiSet.{u}, isInteger i1 → P i1 → i1 ≤ᵉ n := fun i1 hi1 hPi1 =>
    le_trans_r (integer_isReal hi1) hr hnr hPi1 hrn.1
  have hEx : ∃ i1 : TarskiSet.{u}, isInteger i1 ∧ P i1 :=
    ⟨-ᶜ m, neg_isInteger (natural_isInteger (omega_isNatural hm)), hnegm_le_r⟩
  rcases sch_IntMax (natural_isInteger (omega_isNatural hn)) P hBdd hEx with ⟨i0, hi0, hi0le, hMax⟩
  have hr0 := integer_isReal hi0
  refine ⟨i0, hi0, hi0le, ?_⟩
  have hnot : ¬ ((i0 +ᶜ FUNCT_3.one) ≤ᵉ r) := by
    intro hle
    have h1 := hMax (i0 +ᶜ FUNCT_3.one) (add_isInteger hi0 one_isInteger) hle
    have h2 := (XREAL_1.th9 (add_isReal hr0 one_isReal) hr0 hr0).mp h1
    rw [XCMPLX_0.add_comm (rC hr0) (rC one_isReal), add_sub_cancel one_isReal hr0,
      XCMPLX_1.th14 (rC hr0)] at h2
    exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h2)
  have hrlt : r <ᵉ i0 +ᶜ FUNCT_3.one := by
    rcases le_total_r (add_isReal hr0 one_isReal) hr with hle | hge
    · exact (hnot hle).elim
    · exact ⟨hge, fun heq => hnot (heq ▸ le_refl_r hr)⟩
  have hsub := lt_sub_right hr (add_isReal hr0 one_isReal) one_isReal hrlt
  rwa [add_sub_cancel hr0 one_isReal] at hsub

/-- `INT_1:def 6`: Floor function `[\ r /]` (returns `∅` outside `REAL`). -/
noncomputable def floor (r : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : XREAL_0.isReal r then Classical.choose (floor_exists h) else ∅

/-- `INT_1:def 6` (type): `floor r` is an integer. -/
theorem floor_isInteger (r : TarskiSet.{u}) : isInteger (floor r) := by
  unfold floor
  by_cases h : XREAL_0.isReal r
  · rw [dite_eq_left h]; exact (Classical.choose_spec (floor_exists h)).1
  · rw [dite_eq_right h]; exact zero_isInteger

/-- `INT_1:def 6` (spec): `floor r ≤ r ∧ r - 1 < floor r` for real `r`. -/
theorem def6_spec {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r ≤ᵉ r ∧ r -ᶜ FUNCT_3.one <ᵉ floor r := by
  unfold floor
  rw [dite_eq_left hr]
  exact (Classical.choose_spec (floor_exists hr)).2

/-- `INT_1:def 6` (characterization): `i = floor r ↔ i ≤ r ∧ r - 1 < i` for integer `i`. -/
theorem def6 {r i : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi : isInteger i) :
    i = floor r ↔ i ≤ᵉ r ∧ r -ᶜ FUNCT_3.one <ᵉ i := by
  constructor
  · intro heq; rw [heq]; exact def6_spec hr
  · rintro ⟨h1, h2⟩
    have hs := def6_spec hr
    exact th23 hr hi (floor_isInteger r) h1 h2 hs.1 hs.2

/-- `INT_1:25`: `[\ r /] = r ↔ r is integer`. -/
theorem th25 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r = r ↔ isInteger r := by
  constructor
  · intro heq; rw [← heq]; exact floor_isInteger r
  · intro hi
    have hlt : r -ᶜ FUNCT_3.one <ᵉ r := by
      have h := lt_add_right (neg_isReal one_isReal) zero_isReal hr
        ((XREAL_1.th58 (neg_isReal one_isReal)).mpr (by rw [neg_neg one_isReal]; exact zero_lt_one))
      rw [XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC hr), zero_add hr] at h
      exact h
    exact ((def6 hr hi).mpr ⟨le_refl_r hr, hlt⟩).symm

/-- `INT_1:26`: `[\ r /] < r ↔ ¬ r is integer`. -/
theorem th26 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r <ᵉ r ↔ ¬ isInteger r := by
  constructor
  · intro hlt hi; exact hlt.2 ((th25 hr).mpr hi)
  · intro hni
    exact ⟨(def6_spec hr).1, fun heq => hni ((th25 hr).mp heq)⟩

/-- `INT_1:27`: `[\ r /] - 1 < r ∧ [\ r /] < r + 1`. -/
theorem th27 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r -ᶜ FUNCT_3.one <ᵉ r ∧ floor r <ᵉ r +ᶜ FUNCT_3.one := by
  have hfr := integer_isReal (floor_isInteger r)
  have hle : floor r ≤ᵉ r := (def6_spec hr).1
  have hneg1 : (-ᶜ FUNCT_3.one) <ᵉ (∅ : TarskiSet.{u}) := by
    have := (XREAL_1.th58 (neg_isReal one_isReal)).mpr (by rw [neg_neg one_isReal]; exact zero_lt_one)
    exact this
  constructor
  · have h1 : floor r -ᶜ FUNCT_3.one <ᵉ floor r := by
      have h := lt_add_right (neg_isReal one_isReal) zero_isReal hfr hneg1
      rw [XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC hfr), zero_add hfr] at h
      exact h
    exact lt_of_lt_of_le_r (sub_isReal hfr one_isReal) hfr hr h1 hle
  · have h2 : r <ᵉ r +ᶜ FUNCT_3.one := by
      have h := lt_add_right zero_isReal one_isReal hr zero_lt_one
      rw [zero_add hr, XCMPLX_0.add_comm (rC one_isReal) (rC hr)] at h
      exact h
    exact lt_of_le_of_lt_r hfr hr (add_isReal hr one_isReal) hle h2

/-- `INT_1:28`: `[\ r /] + i0 = [\ r + i0 /]`. -/
theorem th28 {r i0 : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi0 : isInteger i0) :
    floor r +ᶜ i0 = floor (r +ᶜ i0) := by
  have hr0 := integer_isReal hi0
  have hfr := integer_isReal (floor_isInteger r)
  have hs := def6_spec hr
  refine (def6 (add_isReal hr hr0) (add_isInteger (floor_isInteger r) hi0)).mpr ⟨?_, ?_⟩
  · exact (XREAL_1.th6 hfr hr hr0).mp hs.1
  · have h := lt_add_right (sub_isReal hr one_isReal) hfr hr0 hs.2
    have heq : (r -ᶜ FUNCT_3.one) +ᶜ i0 = (r +ᶜ i0) -ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.def8, XCMPLX_0.def8,
        ← XCMPLX_1.th1 (rC hr) (rC (neg_isReal one_isReal)) (rC hr0),
        XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC hr0),
        XCMPLX_1.th1 (rC hr) (rC hr0) (rC (neg_isReal one_isReal))]
    rwa [heq] at h

/-- `INT_1:29`: `r < [\ r /] + 1`. -/
theorem th29 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r <ᵉ floor r +ᶜ FUNCT_3.one := by
  have h := lt_add_right (sub_isReal hr one_isReal) (integer_isReal (floor_isInteger r))
    one_isReal (def6_spec hr).2
  rwa [sub_add_cancel hr one_isReal] at h

/-- Existence of ceiling for every real `r`. -/
theorem ceil_exists {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ i : TarskiSet.{u}, isInteger i ∧ r ≤ᵉ i ∧ i <ᵉ r +ᶜ FUNCT_3.one := by
  by_cases hi : isInteger r
  · refine ⟨r, hi, le_refl_r hr, ?_⟩
    have h := lt_add_right zero_isReal one_isReal hr zero_lt_one
    rw [zero_add hr, XCMPLX_0.add_comm (rC one_isReal) (rC hr)] at h
    exact h
  · have hlt : floor r <ᵉ r := (th26 hr).mpr hi
    refine ⟨floor r +ᶜ FUNCT_3.one, add_isInteger (floor_isInteger r) one_isInteger,
      (th29 hr).1, lt_add_right (integer_isReal (floor_isInteger r)) hr one_isReal hlt⟩

/-- `INT_1:def 7`: Ceiling function `[/ r \]` (returns `∅` outside `REAL`). -/
noncomputable def ceil (r : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : XREAL_0.isReal r then Classical.choose (ceil_exists h) else ∅

/-- `INT_1:def 7` (type): `ceil r` is an integer. -/
theorem ceil_isInteger (r : TarskiSet.{u}) : isInteger (ceil r) := by
  unfold ceil
  by_cases h : XREAL_0.isReal r
  · rw [dite_eq_left h]; exact (Classical.choose_spec (ceil_exists h)).1
  · rw [dite_eq_right h]; exact zero_isInteger

/-- `INT_1:def 7` (spec): `r ≤ ceil r ∧ ceil r < r + 1` for real `r`. -/
theorem def7_spec {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r ≤ᵉ ceil r ∧ ceil r <ᵉ r +ᶜ FUNCT_3.one := by
  unfold ceil
  rw [dite_eq_left hr]
  exact (Classical.choose_spec (ceil_exists hr)).2

/-- `INT_1:def 7` (characterization): `i = ceil r ↔ r ≤ i ∧ i < r + 1` for integer `i`. -/
theorem def7 {r i : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi : isInteger i) :
    i = ceil r ↔ r ≤ᵉ i ∧ i <ᵉ r +ᶜ FUNCT_3.one := by
  constructor
  · intro heq; rw [heq]; exact def7_spec hr
  · rintro ⟨h1, h2⟩
    have hs := def7_spec hr
    exact th24 hr hi (ceil_isInteger r) h1 h2 hs.1 hs.2

/-- `INT_1:30`: `[/ r \] = r ↔ r is integer`. -/
theorem th30 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ceil r = r ↔ isInteger r := by
  constructor
  · intro heq; rw [← heq]; exact ceil_isInteger r
  · intro hi
    have hlt : r <ᵉ r +ᶜ FUNCT_3.one := by
      have h := lt_add_right zero_isReal one_isReal hr zero_lt_one
      rw [zero_add hr, XCMPLX_0.add_comm (rC one_isReal) (rC hr)] at h
      exact h
    exact ((def7 hr hi).mpr ⟨le_refl_r hr, hlt⟩).symm

/-- `INT_1:31`: `r < [/ r \] ↔ ¬ r is integer`. -/
theorem th31 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r <ᵉ ceil r ↔ ¬ isInteger r := by
  constructor
  · intro hlt hi; exact hlt.2 ((th30 hr).mpr hi).symm
  · intro hni
    exact ⟨(def7_spec hr).1, fun heq => hni ((th30 hr).mp heq.symm)⟩

/-- `INT_1:32`: `r - 1 < [/ r \] ∧ r < [/ r \] + 1`. -/
theorem th32 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r -ᶜ FUNCT_3.one <ᵉ ceil r ∧ r <ᵉ ceil r +ᶜ FUNCT_3.one := by
  have hcr := integer_isReal (ceil_isInteger r)
  have hle : r ≤ᵉ ceil r := (def7_spec hr).1
  have hneg1 : (-ᶜ FUNCT_3.one) <ᵉ (∅ : TarskiSet.{u}) :=
    (XREAL_1.th58 (neg_isReal one_isReal)).mpr (by rw [neg_neg one_isReal]; exact zero_lt_one)
  constructor
  · have h1 : r -ᶜ FUNCT_3.one <ᵉ r := by
      have h := lt_add_right (neg_isReal one_isReal) zero_isReal hr hneg1
      rw [XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC hr), zero_add hr] at h
      exact h
    exact lt_of_lt_of_le_r (sub_isReal hr one_isReal) hr hcr h1 hle
  · have h2 : ceil r <ᵉ ceil r +ᶜ FUNCT_3.one := by
      have h := lt_add_right zero_isReal one_isReal hcr zero_lt_one
      rw [zero_add hcr, XCMPLX_0.add_comm (rC one_isReal) (rC hcr)] at h
      exact h
    exact lt_of_le_of_lt_r hr hcr (add_isReal hcr one_isReal) hle h2

/-- `INT_1:33`: `[/ r \] + i0 = [/ r + i0 \]`. -/
theorem th33 {r i0 : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi0 : isInteger i0) :
    ceil r +ᶜ i0 = ceil (r +ᶜ i0) := by
  have hr0 := integer_isReal hi0
  have hcr := integer_isReal (ceil_isInteger r)
  have hs := def7_spec hr
  refine (def7 (add_isReal hr hr0) (add_isInteger (ceil_isInteger r) hi0)).mpr ⟨?_, ?_⟩
  · exact (XREAL_1.th6 hr hcr hr0).mp hs.1
  · have h := lt_add_right hcr (add_isReal hr one_isReal) hr0 hs.2
    have heq : (r +ᶜ FUNCT_3.one) +ᶜ i0 = (r +ᶜ i0) +ᶜ FUNCT_3.one := by
      rw [← XCMPLX_1.th1 (rC hr) (rC one_isReal) (rC hr0),
        XCMPLX_0.add_comm (rC one_isReal) (rC hr0),
        XCMPLX_1.th1 (rC hr) (rC hr0) (rC one_isReal)]
    rwa [heq] at h

/-- `INT_1:34`: `[\ r /] = [/ r \] ↔ r is integer`. -/
theorem th34 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r = ceil r ↔ isInteger r := by
  have hfr := integer_isReal (floor_isInteger r)
  have hcr := integer_isReal (ceil_isInteger r)
  constructor
  · intro heq
    have h1 : floor r ≤ᵉ r := (def6_spec hr).1
    have h2 : r ≤ᵉ floor r := heq ▸ (def7_spec hr).1
    have hreq : floor r = r := le_antisymm_r hfr hr h1 h2
    exact (th25 hr).mp hreq
  · intro hi
    rw [(th25 hr).mpr hi, (th30 hr).mpr hi]

/-- `INT_1:35`: `[\ r /] < [/ r \] ↔ ¬ r is integer`. -/
theorem th35 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r <ᵉ ceil r ↔ ¬ isInteger r := by
  have hfr := integer_isReal (floor_isInteger r)
  have hcr := integer_isReal (ceil_isInteger r)
  constructor
  · intro hlt hi; exact hlt.2 ((th34 hr).mpr hi)
  · intro hni
    exact ⟨le_trans_r hfr hr hcr (def6_spec hr).1 (def7_spec hr).1,
      fun heq => hni ((th34 hr).mp heq)⟩

/-- `INT_1:36`: `[\ r /] ≤ [/ r \]`. -/
theorem th36 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r ≤ᵉ ceil r :=
  le_trans_r (integer_isReal (floor_isInteger r)) hr (integer_isReal (ceil_isInteger r))
    (def6_spec hr).1 (def7_spec hr).1

/-- `INT_1:37`: `[\ [/ r \] /] = [/ r \]`. -/
theorem th37 {r : TarskiSet.{u}} (_hr : XREAL_0.isReal r) :
    floor (ceil r) = ceil r :=
  (th25 (integer_isReal (ceil_isInteger r))).mpr (ceil_isInteger r)

-- `INT_1:38` and `INT_1:39` are canceled in Mizar (`canceled 2;`).

/-- `INT_1:40`: `[/ [\ r /] \] = [\ r /]`. -/
theorem th40 {r : TarskiSet.{u}} (_hr : XREAL_0.isReal r) :
    ceil (floor r) = floor r :=
  (th30 (integer_isReal (floor_isInteger r))).mpr (floor_isInteger r)

/-- `INT_1:41`: `[\ r /] = [/ r \] ↔ [\ r /] + 1 ≠ [/ r \]`. -/
theorem th41 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor r = ceil r ↔ floor r +ᶜ FUNCT_3.one ≠ ceil r := by
  have hfr := integer_isReal (floor_isInteger r)
  by_cases hi : isInteger r
  · have heq : floor r = ceil r := (th34 hr).mpr hi
    constructor
    · intro _ h1
      rw [← heq] at h1
      have h0 : FUNCT_3.one = ∅ := by
        have hs : FUNCT_3.one +ᶜ floor r = (∅ : TarskiSet.{u}) +ᶜ floor r := by
          rw [XCMPLX_0.add_comm (rC one_isReal) (rC hfr), zero_add hfr]; exact h1
        exact XCMPLX_1.th2 (rC one_isReal) (rC zero_isReal) (rC hfr) hs
      exact zero_ne_one h0.symm
    · intro _; exact heq
  · have hlt : floor r <ᵉ r := (th26 hr).mpr hi
    have hceil_eq : floor r +ᶜ FUNCT_3.one = ceil r :=
      (def7 hr (add_isInteger (floor_isInteger r) one_isInteger)).mpr
        ⟨(th29 hr).1, lt_add_right hfr hr one_isReal hlt⟩
    constructor
    · intro heq; exact absurd ((th34 hr).mp heq) hi
    · intro hne; exact absurd hceil_eq hne

/-! ## Fractional part `frac` (`Def8`, `Th42`–`Th46`) -/

/-- `INT_1:def 8`: Fractional part `frac r = r - floor r`. -/
noncomputable def frac (r : TarskiSet.{u}) : TarskiSet.{u} :=
  r -ᶜ floor r

/-- `INT_1:def 8`: definitional equality for `frac`. -/
theorem def8 (r : TarskiSet.{u}) : frac r = r -ᶜ floor r := rfl

/-- Cluster registration & redefinition: `frac r` is real (`Element of REAL`). -/
theorem frac_isReal {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : XREAL_0.isReal (frac r) :=
  sub_isReal hr (integer_isReal (floor_isInteger r))

theorem frac_mem_REAL {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : frac r ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp (frac_isReal hr)

/-- `INT_1:42`: `r = [\ r /] + frac r`. -/
theorem th42 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r = floor r +ᶜ frac r := by
  unfold frac
  rw [XCMPLX_0.add_comm (rC (integer_isReal (floor_isInteger r)))
    (rC (sub_isReal hr (integer_isReal (floor_isInteger r)))),
    sub_add_cancel hr (integer_isReal (floor_isInteger r))]

/-- `INT_1:43`: `frac r < 1 ∧ 0 ≤ frac r`. -/
theorem th43 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    frac r <ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ frac r := by
  have hfr := integer_isReal (floor_isInteger r)
  have hs := def6_spec hr
  constructor
  · have h := lt_sub_right hr (add_isReal hfr one_isReal) hfr (th29 hr)
    rw [XCMPLX_0.add_comm (rC hfr) (rC one_isReal), add_sub_cancel one_isReal hfr] at h
    exact h
  · have h := (XREAL_1.th9 hfr hr hfr).mp hs.1
    rw [XCMPLX_1.th14 (rC hfr)] at h
    exact h

/-- `INT_1:44`: `[\ frac r /] = 0`. -/
theorem th44 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    floor (frac r) = ∅ := by
  have hfr := frac_isReal hr
  have ⟨hlt1, hge0⟩ := th43 hr
  have hsub := lt_sub_right hfr one_isReal one_isReal hlt1
  rw [XCMPLX_1.th14 (rC one_isReal)] at hsub
  exact ((def6 hfr zero_isInteger).mpr ⟨hge0, hsub⟩).symm

/-- `INT_1:45`: `frac r = 0 ↔ r is integer`. -/
theorem th45 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    frac r = ∅ ↔ isInteger r := by
  have hfr := integer_isReal (floor_isInteger r)
  constructor
  · intro h0
    have heq : floor r = r := by
      have h := th42 hr
      rw [h0, add_zero hfr] at h
      exact h.symm
    exact (th25 hr).mp heq
  · intro hi
    unfold frac
    rw [(th25 hr).mpr hi, XCMPLX_1.th14 (rC hr)]

/-- `INT_1:46`: `0 < frac r ↔ ¬ r is integer`. -/
theorem th46 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) <ᵉ frac r ↔ ¬ isInteger r := by
  constructor
  · intro hlt hi; exact hlt.2 ((th45 hr).mpr hi).symm
  · intro hni
    exact ⟨(th43 hr).2, fun h0 => hni ((th45 hr).mp h0.symm)⟩

/-! ## Integer division `intDiv` and remainder `intMod` (`Def9`–`Def10`, `Th47`–`Th65`) -/

/-- `INT_1:def 9`: Integer division `i1 div i2 = floor (i1 / i2)`. -/
noncomputable def intDiv (i1 i2 : TarskiSet.{u}) : TarskiSet.{u} :=
  floor (i1 /ᶜ i2)

/-- `INT_1:def 9`: definitional equality for `intDiv`. -/
theorem def9 (i1 i2 : TarskiSet.{u}) : intDiv i1 i2 = floor (i1 /ᶜ i2) := rfl

/-- `INT_1:def 9` (type): `intDiv i1 i2` is an integer. -/
theorem intDiv_isInteger (i1 i2 : TarskiSet.{u}) : isInteger (intDiv i1 i2) :=
  floor_isInteger (i1 /ᶜ i2)

/-- `INT_1:def 10`: Integer remainder `i1 mod i2 = i1 - (i1 div i2) * i2` if `i2 ≠ 0`, else `0`. -/
noncomputable def intMod (i1 i2 : TarskiSet.{u}) : TarskiSet.{u} :=
  if i2 ≠ ∅ then i1 -ᶜ (intDiv i1 i2 *ᶜ i2) else ∅

/-- `INT_1:def 10` (when `i2 ≠ 0`): `i1 mod i2 = i1 - (i1 div i2) * i2`. -/
theorem def10_ne {i1 i2 : TarskiSet.{u}} (h2 : i2 ≠ ∅) :
    intMod i1 i2 = i1 -ᶜ (intDiv i1 i2 *ᶜ i2) := by
  unfold intMod; rw [ite_eq_left h2]

/-- `INT_1:def 10` (when `i2 = 0`): `i1 mod 0 = 0`. -/
theorem def10_zero (i1 : TarskiSet.{u}) : intMod i1 ∅ = ∅ := by
  unfold intMod; rw [ite_eq_right (fun h => h rfl)]

/-- `INT_1:def 10` (type): `intMod i1 i2` is an integer when `i1, i2` are integers. -/
theorem intMod_isInteger {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2) :
    isInteger (intMod i1 i2) := by
  by_cases h2 : i2 = ∅
  · rw [h2, def10_zero]; exact zero_isInteger
  · rw [def10_ne h2]
    exact sub_isInteger hi1 (mul_isInteger (intDiv_isInteger i1 i2) hi2)

/-- `INT_1:47`: For real `r ≠ 0`, `[\ r / r /] = 1`. -/
theorem th47 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    floor (r /ᶜ r) = FUNCT_3.one := by
  rw [XCMPLX_1.th60 (rC hr) hr0]
  exact (th25 one_isReal).mpr one_isInteger

/-- `INT_1:48`: For every integer `i`, `i div 0 = 0`. -/
theorem th48 {i : TarskiSet.{u}} (hi : isInteger i) :
    intDiv i ∅ = ∅ := by
  unfold intDiv
  rw [XCMPLX_1.th49 (rC (integer_isReal hi))]
  exact (th25 zero_isReal).mpr zero_isInteger

/-- `INT_1:49`: For every integer `i ≠ 0`, `i div i = 1`. -/
theorem th49 {i : TarskiSet.{u}} (hi : isInteger i) (hi0 : i ≠ ∅) :
    intDiv i i = FUNCT_3.one :=
  th47 (integer_isReal hi) hi0

/-- `INT_1:50`: For every integer `i`, `i mod i = 0`. -/
theorem th50 {i : TarskiSet.{u}} (hi : isInteger i) :
    intMod i i = ∅ := by
  by_cases hi0 : i = ∅
  · rw [hi0, def10_zero]
  · rw [def10_ne hi0, th49 hi hi0, one_mul (integer_isReal hi),
      XCMPLX_1.th14 (rC (integer_isReal hi))]

/-- `INT_1:51`: For integers `k < i`, there exists `j ∈ NAT` with `j = i - k ∧ 1 ≤ j`. -/
theorem th51 {k i : TarskiSet.{u}} (hk : isInteger k) (hi : isInteger i) (hlt : k <ᵉ i) :
    ∃ j : TarskiSet.{u}, j ∈ NUMBERS.NAT ∧ j = i -ᶜ k ∧ FUNCT_3.one ≤ᵉ j := by
  have hrk := integer_isReal hk
  have hri := integer_isReal hi
  have hnat : i -ᶜ k ∈ NUMBERS.NAT := th5 hi hk hlt.1
  have hpos : (∅ : TarskiSet.{u}) <ᵉ i -ᶜ k := by
    have h := lt_sub_right hrk hri hrk hlt
    rwa [XCMPLX_1.th14 (rC hrk)] at h
  exact ⟨i -ᶜ k, hnat, rfl, lm5 (sub_isInteger hi hk) hpos⟩

/-- `INT_1:52`: For integers `a < b`, `a ≤ b - 1`. -/
theorem th52 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hlt : a <ᵉ b) :
    a ≤ᵉ b -ᶜ FUNCT_3.one := by
  have hra := integer_isReal ha
  have hrb := integer_isReal hb
  have h1 := th7 ha hb hlt
  have h2 := (XREAL_1.th9 (add_isReal hra one_isReal) hrb one_isReal).mp h1
  rwa [add_sub_cancel hra one_isReal] at h2

/-- `INT_1:53`: For real `r ≥ 0`, `ceil r ≥ 0`, `floor r ≥ 0`, `ceil r ∈ NAT`, and `floor r ∈ NAT`. -/
theorem th53 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hge : (∅ : TarskiSet.{u}) ≤ᵉ r) :
    (∅ : TarskiSet.{u}) ≤ᵉ ceil r ∧ (∅ : TarskiSet.{u}) ≤ᵉ floor r ∧
      ceil r ∈ NUMBERS.NAT ∧ floor r ∈ NUMBERS.NAT := by
  have hcr := integer_isReal (ceil_isInteger r)
  have hfr := integer_isReal (floor_isInteger r)
  have hc0 : (∅ : TarskiSet.{u}) ≤ᵉ ceil r := le_trans_r zero_isReal hr hcr hge (def7_spec hr).1
  have hf0 : (∅ : TarskiSet.{u}) ≤ᵉ floor r := by
    have hlt : -ᶜ FUNCT_3.one <ᵉ floor r := by
      have h1 : -ᶜ FUNCT_3.one ≤ᵉ r -ᶜ FUNCT_3.one := by
        have h := (XREAL_1.th9 zero_isReal hr one_isReal).mp hge
        rwa [XCMPLX_0.def8, zero_add (neg_isReal one_isReal)] at h
      exact lt_of_le_of_lt_r (neg_isReal one_isReal) (sub_isReal hr one_isReal) hfr h1 (def6_spec hr).2
    have h2 := th7 (neg_isInteger one_isInteger) (floor_isInteger r) hlt
    rwa [XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC one_isReal),
      XCMPLX_0.def6 (rC one_isReal)] at h2
  exact ⟨hc0, hf0, th3 (ceil_isInteger r) hc0, th3 (floor_isInteger r) hf0⟩

/-- `INT_1:54`: For integer `i` and real `r`, `i ≤ r → i ≤ [\ r /]`. -/
theorem th54 {i r : TarskiSet.{u}} (hi : isInteger i) (hr : XREAL_0.isReal r) (hle : i ≤ᵉ r) :
    i ≤ᵉ floor r := by
  have hri := integer_isReal hi
  have hfr := integer_isReal (floor_isInteger r)
  have hlt : i <ᵉ floor r +ᶜ FUNCT_3.one :=
    lt_of_le_of_lt_r hri hr (add_isReal hfr one_isReal) hle (th29 hr)
  have h := th52 hi (add_isInteger (floor_isInteger r) one_isInteger) hlt
  rwa [add_sub_cancel hfr one_isReal] at h

/-- `INT_1:55`: For natural numbers `m, n`, `0 ≤ m div n`. -/
theorem th55 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) ≤ᵉ intDiv m n :=
  th54 zero_isInteger (div_isReal (nat_isReal hm) (nat_isReal hn))
    (XREAL_1.th136 (nat_isReal hm) (nat_isReal hn) (NAT_1.th2 hm) (NAT_1.th2 hn))

/-- `INT_1:56`: For integers `0 < i` and `1 < j`, `i div j < i`. -/
theorem th56 {i j : TarskiSet.{u}} (hi : isInteger i) (hj : isInteger j)
    (hi0 : (∅ : TarskiSet.{u}) <ᵉ i) (hj1 : FUNCT_3.one <ᵉ j) :
    intDiv i j <ᵉ i := by
  have hri := integer_isReal hi
  have hrj := integer_isReal hj
  have hj0 : (∅ : TarskiSet.{u}) <ᵉ j := lt_trans_r zero_isReal one_isReal hrj zero_lt_one hj1
  have hdiv_lt : (i /ᶜ j) <ᵉ i := by
    have hmul : i <ᵉ i *ᶜ j := by
      have h := XREAL_1.th68 one_isReal hrj hri hi0 hj1
      rwa [one_mul hri, XCMPLX_0.mul_comm (rC hrj) (rC hri)] at h
    have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv j := XREAL_0.inv_positive hrj hj0
    have h := XREAL_1.th68 hri (mul_isReal hri hrj) (XREAL_0.inv_isReal hrj) hinv_pos hmul
    rw [← XCMPLX_0.def9, ← XCMPLX_0.def9, ← XCMPLX_1.th89 (rC hri) (rC hrj) hj0.2.symm] at h
    exact h
  exact lt_of_le_of_lt_r (integer_isReal (intDiv_isInteger i j)) (div_isReal hri hrj) hri
    (def6_spec (div_isReal hri hrj)).1 hdiv_lt

/-- `INT_1:57`: For integers `i1, i2`, `i2 ≥ 0 → i1 mod i2 ≥ 0`. -/
theorem th57 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2)
    (hge : (∅ : TarskiSet.{u}) ≤ᵉ i2) : (∅ : TarskiSet.{u}) ≤ᵉ intMod i1 i2 := by
  by_cases h2 : i2 = ∅
  · rw [h2, def10_zero]; exact le_refl_r zero_isReal
  · have hr1 := integer_isReal hi1
    have hr2 := integer_isReal hi2
    have hdiv_r := div_isReal hr1 hr2
    have hle : intDiv i1 i2 ≤ᵉ (i1 /ᶜ i2) := (def6_spec hdiv_r).1
    have hmul : intDiv i1 i2 *ᶜ i2 ≤ᵉ (i1 /ᶜ i2) *ᶜ i2 :=
      XREAL_1.th64 (integer_isReal (intDiv_isInteger i1 i2)) hdiv_r hr2 hle hge
    rw [XCMPLX_1.th87 (rC hr1) (rC hr2) h2] at hmul
    have hsub := (XREAL_1.th9 (mul_isReal (integer_isReal (intDiv_isInteger i1 i2)) hr2) hr1
      (mul_isReal (integer_isReal (intDiv_isInteger i1 i2)) hr2)).mp hmul
    rw [XCMPLX_1.th14 (rC (mul_isReal (integer_isReal (intDiv_isInteger i1 i2)) hr2)),
      ← def10_ne h2] at hsub
    exact hsub

/-- `INT_1:58`: For integers `i1, i2`, `i2 > 0 → i1 mod i2 < i2`. -/
theorem th58 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2)
    (hpos : (∅ : TarskiSet.{u}) <ᵉ i2) : intMod i1 i2 <ᵉ i2 := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hdiv_r := div_isReal hr1 hr2
  have hq_r := integer_isReal (intDiv_isInteger i1 i2)
  have hlt : (i1 /ᶜ i2) -ᶜ FUNCT_3.one <ᵉ intDiv i1 i2 := (def6_spec hdiv_r).2
  have hmul : ((i1 /ᶜ i2) -ᶜ FUNCT_3.one) *ᶜ i2 <ᵉ intDiv i1 i2 *ᶜ i2 :=
    XREAL_1.th68 (sub_isReal hdiv_r one_isReal) hq_r hr2 hpos hlt
  have heq : ((i1 /ᶜ i2) -ᶜ FUNCT_3.one) *ᶜ i2 = i1 -ᶜ i2 := by
    rw [XCMPLX_0.mul_comm (rC (sub_isReal hdiv_r one_isReal)) (rC hr2),
      XCMPLX_1.th40 (rC hr2) (rC hdiv_r) (rC one_isReal),
      XCMPLX_0.mul_comm (rC hr2) (rC hdiv_r), XCMPLX_1.th87 (rC hr1) (rC hr2) hpos.2.symm,
      mul_one hr2]
  rw [heq] at hmul
  have h1 := lt_add_right (sub_isReal hr1 hr2) (mul_isReal hq_r hr2) hr2 hmul
  rw [sub_add_cancel hr1 hr2] at h1
  have h2 := lt_sub_right hr1 (add_isReal (mul_isReal hq_r hr2) hr2) (mul_isReal hq_r hr2) h1
  rw [XCMPLX_0.add_comm (rC (mul_isReal hq_r hr2)) (rC hr2),
    add_sub_cancel hr2 (mul_isReal hq_r hr2), ← def10_ne hpos.2.symm] at h2
  exact h2

/-- `INT_1:59`: For integers `i1, i2`, `i2 ≠ 0 → i1 = (i1 div i2) * i2 + (i1 mod i2)`. -/
theorem th59 {i1 i2 : TarskiSet.{u}} (hi1 : isInteger i1) (hi2 : isInteger i2)
    (h2 : i2 ≠ ∅) : i1 = (intDiv i1 i2 *ᶜ i2) +ᶜ intMod i1 i2 := by
  have hr1 := integer_isReal hi1
  have hr2 := integer_isReal hi2
  have hqm := mul_isReal (integer_isReal (intDiv_isInteger i1 i2)) hr2
  rw [def10_ne h2, XCMPLX_0.add_comm (rC hqm) (rC (sub_isReal hr1 hqm)),
    sub_add_cancel hr1 hqm]

/-- `INT_1:60`: For integers `m, j`, `m * j, 0 are_congruent_mod m`. -/
theorem th60 {m j : TarskiSet.{u}} (hm : isInteger m) (hj : isInteger j) :
    are_congruent_mod (m *ᶜ j) ∅ m := by
  refine (def5 (m *ᶜ j) ∅ m).mpr ⟨j, hj, ?_⟩
  rw [XCMPLX_0.def8, neg_zero, add_zero (mul_isReal (integer_isReal hm) (integer_isReal hj))]

/-- `INT_1:61`: For integers `i ≥ 0` and `j ≥ 0`, `i div j ≥ 0`. -/
theorem th61 {i j : TarskiSet.{u}} (hi : isInteger i) (hj : isInteger j)
    (hi0 : (∅ : TarskiSet.{u}) ≤ᵉ i) (hj0 : (∅ : TarskiSet.{u}) ≤ᵉ j) :
    (∅ : TarskiSet.{u}) ≤ᵉ intDiv i j :=
  th54 zero_isInteger (div_isReal (integer_isReal hi) (integer_isReal hj))
    (XREAL_1.th136 (integer_isReal hi) (integer_isReal hj) hi0 hj0)

/-- `INT_1:62`: For natural `n > 0` and integer `a`, `a mod n = 0 ↔ n divides a`. -/
theorem th62 {n a : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n)
    (ha : isInteger a) : intMod a n = ∅ ↔ divides n a := by
  have hni : isInteger n := natural_isInteger hn
  have hrn := integer_isReal hni
  have hra := integer_isReal ha
  constructor
  · intro hmod
    have heq := th59 ha hni hn0.2.symm
    rw [hmod, add_zero (mul_isReal (integer_isReal (intDiv_isInteger a n)) hrn),
      XCMPLX_0.mul_comm (rC (integer_isReal (intDiv_isInteger a n))) (rC hrn)] at heq
    exact ⟨intDiv a n, intDiv_isInteger a n, heq⟩
  · rintro ⟨k, hk, hak⟩
    have hrk := integer_isReal hk
    have hdiv : a /ᶜ n = k := by
      rw [hak, XCMPLX_0.mul_comm (rC hrn) (rC hrk)]
      exact (XCMPLX_1.th89 (rC hrk) (rC hrn) hn0.2.symm).symm
    have hq : intDiv a n = k := by
      unfold intDiv; rw [hdiv]; exact (th25 hrk).mpr hk
    rw [def10_ne hn0.2.symm, hq, hak, XCMPLX_0.mul_comm (rC hrk) (rC hrn),
      XCMPLX_1.th14 (rC (mul_isReal hrn hrk))]

/-- `INT_1:63`: If `r / s` is not an integer, then `-[\ r / s /] = [\ (-r) / s /] + 1`. -/
theorem th63 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (hni : ¬ isInteger (r /ᶜ s)) :
    -ᶜ floor (r /ᶜ s) = floor ((-ᶜ r) /ᶜ s) +ᶜ FUNCT_3.one := by
  have hq := div_isReal hr hs
  have hfr := integer_isReal (floor_isInteger (r /ᶜ s))
  have hlt1 : floor (r /ᶜ s) <ᵉ (r /ᶜ s) := (th26 hq).mpr hni
  have hlt2 : (r /ᶜ s) <ᵉ floor (r /ᶜ s) +ᶜ FUNCT_3.one := th29 hq
  have hneg_q : (-ᶜ r) /ᶜ s = -ᶜ (r /ᶜ s) := (XCMPLX_1.th187 (rC hr) (rC hs)).symm
  have hneg_q_r : XREAL_0.isReal ((-ᶜ r) /ᶜ s) := div_isReal (neg_isReal hr) hs
  have htarget_int : isInteger ((-ᶜ floor (r /ᶜ s)) -ᶜ FUNCT_3.one) :=
    sub_isInteger (neg_isInteger (floor_isInteger (r /ᶜ s))) one_isInteger
  have hle_a : (-ᶜ floor (r /ᶜ s)) -ᶜ FUNCT_3.one ≤ᵉ (-ᶜ r) /ᶜ s := by
    rw [hneg_q]
    have h := (XREAL_1.th24 hq (add_isReal hfr one_isReal)).mp hlt2.1
    rw [XCMPLX_1.th160 (rC hfr) (rC one_isReal),
      XCMPLX_0.def8, XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC (neg_isReal hfr))] at h
    exact h
  have hlt_b : ((-ᶜ r) /ᶜ s) -ᶜ FUNCT_3.one <ᵉ (-ᶜ floor (r /ᶜ s)) -ᶜ FUNCT_3.one := by
    rw [hneg_q]
    have hneg_lt : -ᶜ (r /ᶜ s) <ᵉ -ᶜ floor (r /ᶜ s) :=
      ⟨(XREAL_1.th24 hfr hq).mp hlt1.1, fun heq => hlt1.2 (by
        have := congrArg XCMPLX_0.neg heq
        rw [neg_neg hq, neg_neg hfr] at this; exact this.symm)⟩
    exact lt_sub_right (neg_isReal hq) (neg_isReal hfr) one_isReal hneg_lt
  have hfl : (-ᶜ floor (r /ᶜ s)) -ᶜ FUNCT_3.one = floor ((-ᶜ r) /ᶜ s) :=
    (def6 hneg_q_r htarget_int).mpr ⟨hle_a, hlt_b⟩
  rw [← hfl, sub_add_cancel (neg_isReal hfr) one_isReal]

/-- `INT_1:64`: If `r / s` is an integer, then `-[\ r / s /] = [\ (-r) / s /]`. -/
theorem th64 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (hi : isInteger (r /ᶜ s)) :
    -ᶜ floor (r /ᶜ s) = floor ((-ᶜ r) /ᶜ s) := by
  have hq := div_isReal hr hs
  rw [(th25 hq).mpr hi, XCMPLX_1.th187 (rC hr) (rC hs)]
  have hni : isInteger ((-ᶜ r) /ᶜ s) := by
    rw [← XCMPLX_1.th187 (rC hr) (rC hs)]; exact neg_isInteger hi
  exact ((th25 (div_isReal (neg_isReal hr) hs)).mpr hni).symm

/-- `INT_1:65`: For real `r` and integer `i`, `r ≤ i → [/ r \] ≤ i`. -/
theorem th65 {r i : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi : isInteger i) (hle : r ≤ᵉ i) :
    ceil r ≤ᵉ i := by
  have hri := integer_isReal hi
  have hcr := integer_isReal (ceil_isInteger r)
  have hlt : ceil r -ᶜ FUNCT_3.one <ᵉ i := by
    have h1 := lt_sub_right hcr (add_isReal hr one_isReal) one_isReal (def7_spec hr).2
    rw [add_sub_cancel hr one_isReal] at h1
    exact lt_of_lt_of_le_r (sub_isReal hcr one_isReal) hr hri h1 hle
  have h2 := th7 (sub_isInteger (ceil_isInteger r) one_isInteger) hi hlt
  rwa [sub_add_cancel hcr one_isReal] at h2

/-! ## Finite induction schemes (`FinInd`, `FinInd2`) -/

/-- `INT_1:sch 7` (`FinInd`): Finite induction on `NAT` from `M` to `N`. -/
theorem sch_FinInd {M N : TarskiSet.{u}} (hM : M ∈ NUMBERS.NAT) (hN : N ∈ NUMBERS.NAT)
    (P : TarskiSet.{u} → Prop)
    (hBase : P M)
    (hStep : ∀ j : TarskiSet.{u}, j ∈ NUMBERS.NAT → M ≤ᵉ j → j <ᵉ N → P j → P (j +ᶜ FUNCT_3.one)) :
    ∀ i : TarskiSet.{u}, i ∈ NUMBERS.NAT → M ≤ᵉ i → i ≤ᵉ N → P i := by
  intro i hi hMi hiN
  apply Classical.byContradiction
  intro hnotP
  let Q : TarskiSet.{u} → Prop := fun k => M ≤ᵉ k ∧ k ≤ᵉ N ∧ ¬ P k
  have hQex : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ Q k :=
    ⟨i, omega_isNatural hi, hMi, hiN, hnotP⟩
  rcases NAT_1.sch_Min Q hQex with ⟨k, hk, ⟨hMk, hkN, hnotPk⟩, hMin⟩
  have hkr := nat_isReal hk
  have hMr := nat_isReal (omega_isNatural hM)
  have hNr := nat_isReal (omega_isNatural hN)
  by_cases hkM : k = M
  · rw [hkM] at hnotPk; exact hnotPk hBase
  · have hMltk : M <ᵉ k := ⟨hMk, fun h => hkM h.symm⟩
    have hMp1_le_k : M +ᶜ FUNCT_3.one ≤ᵉ k := th7 (natural_isInteger (omega_isNatural hM)) (natural_isInteger hk) hMltk
    have hM_le_km1 : M ≤ᵉ k -ᶜ FUNCT_3.one := by
      have h := (XREAL_1.th9 (add_isReal hMr one_isReal) hkr one_isReal).mp hMp1_le_k
      rwa [add_sub_cancel hMr one_isReal] at h
    have hkm1_nat : k -ᶜ FUNCT_3.one ∈ NUMBERS.NAT :=
      th3 (sub_isInteger (natural_isInteger hk) one_isInteger)
        (le_trans_r zero_isReal hMr (sub_isReal hkr one_isReal) (NAT_1.th2 (omega_isNatural hM)) hM_le_km1)
    have hkm1_r := sub_isReal hkr one_isReal
    have hkm1_lt_k : k -ᶜ FUNCT_3.one <ᵉ k := by
      have hneg1 : (-ᶜ FUNCT_3.one) <ᵉ (∅ : TarskiSet.{u}) :=
        (XREAL_1.th58 (neg_isReal one_isReal)).mpr (by rw [neg_neg one_isReal]; exact zero_lt_one)
      have h := lt_add_right (neg_isReal one_isReal) zero_isReal hkr hneg1
      rw [XCMPLX_0.add_comm (rC (neg_isReal one_isReal)) (rC hkr), zero_add hkr] at h
      exact h
    have hkm1_lt_N : k -ᶜ FUNCT_3.one <ᵉ N := lt_of_lt_of_le_r hkm1_r hkr hNr hkm1_lt_k hkN
    have hPkm1 : P (k -ᶜ FUNCT_3.one) := by
      apply Classical.byContradiction
      intro hnotPkm1
      have hle := hMin (k -ᶜ FUNCT_3.one) (omega_isNatural hkm1_nat) ⟨hM_le_km1, hkm1_lt_N.1, hnotPkm1⟩
      exact hkm1_lt_k.2 (le_antisymm_r hkm1_r hkr hkm1_lt_k.1 hle)
    have hPk := hStep (k -ᶜ FUNCT_3.one) hkm1_nat hM_le_km1 hkm1_lt_N hPkm1
    rw [sub_add_cancel hkr one_isReal] at hPk
    exact hnotPk hPk

/-- `INT_1:sch 8` (`FinInd2`): Strong finite induction on `NAT` from `M` to `N`. -/
theorem sch_FinInd2 {M N : TarskiSet.{u}} (hM : M ∈ NUMBERS.NAT) (hN : N ∈ NUMBERS.NAT)
    (P : TarskiSet.{u} → Prop)
    (hBase : P M)
    (hStep : ∀ j : TarskiSet.{u}, j ∈ NUMBERS.NAT → M ≤ᵉ j → j <ᵉ N →
      (∀ j' : TarskiSet.{u}, j' ∈ NUMBERS.NAT → M ≤ᵉ j' → j' ≤ᵉ j → P j') → P (j +ᶜ FUNCT_3.one)) :
    ∀ i : TarskiSet.{u}, i ∈ NUMBERS.NAT → M ≤ᵉ i → i ≤ᵉ N → P i := by
  let Q : TarskiSet.{u} → Prop := fun j =>
    ∀ j' : TarskiSet.{u}, j' ∈ NUMBERS.NAT → M ≤ᵉ j' → j' ≤ᵉ j → P j'
  have hQBase : Q M := by
    intro j' hj' hMj' hj'M
    have heq : j' = M := le_antisymm_r (nat_isReal (omega_isNatural hj')) (nat_isReal (omega_isNatural hM)) hj'M hMj'
    rw [heq]; exact hBase
  have hQStep : ∀ j : TarskiSet.{u}, j ∈ NUMBERS.NAT → M ≤ᵉ j → j <ᵉ N → Q j → Q (j +ᶜ FUNCT_3.one) := by
    intro j hj hMj hjN hQj j' hj' hMj' hj'le
    have hjp1_r := add_isReal (nat_isReal (omega_isNatural hj)) one_isReal
    have hj'r := nat_isReal (omega_isNatural hj')
    by_cases heq : j' = j +ᶜ FUNCT_3.one
    · rw [heq]; exact hStep j hj hMj hjN hQj
    · have hlt : j' <ᵉ j +ᶜ FUNCT_3.one := ⟨hj'le, heq⟩
      have hle : j' ≤ᵉ j := (NAT_1.th13 (omega_isNatural hj') (omega_isNatural hj)).mp hlt
      exact hQj j' hj' hMj' hle
  intro i hi hMi hiN
  exact sch_FinInd hM hN Q hQBase hQStep i hi hMi hiN i hi hMi (le_refl_r (nat_isReal (omega_isNatural hi)))

/-! ## Addenda on `frac` and `floor` (`Th66`–`Th72`) -/

/-- `INT_1:66`: `frac (r + i) = frac r`. -/
theorem th66 {r i : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi : isInteger i) :
    frac (r +ᶜ i) = frac r := by
  have hri := integer_isReal hi
  have hfr := integer_isReal (floor_isInteger r)
  unfold frac
  rw [← th28 hr hi, XCMPLX_0.def8, XCMPLX_1.th160 (rC hfr) (rC hri), XCMPLX_0.def8,
    XCMPLX_1.th1 (rC (add_isReal hr hri)) (rC (neg_isReal hri)) (rC (neg_isReal hfr)),
    ← XCMPLX_1.th1 (rC hr) (rC hri) (rC (neg_isReal hri)),
    XCMPLX_0.def6 (rC hri), add_zero hr]
  rfl

/-- `INT_1:67`: If `r ≤ a` and `a < [\ r /] + 1`, then `[\ a /] = [\ r /]`. -/
theorem th67 {r a : TarskiSet.{u}} (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a)
    (h1 : r ≤ᵉ a) (h2 : a <ᵉ floor r +ᶜ FUNCT_3.one) : floor a = floor r := by
  have hfr := integer_isReal (floor_isInteger r)
  have hle : floor r ≤ᵉ a := le_trans_r hfr hr ha (def6_spec hr).1 h1
  have hlt : a -ᶜ FUNCT_3.one <ᵉ floor r := by
    have h := lt_sub_right ha (add_isReal hfr one_isReal) one_isReal h2
    rwa [add_sub_cancel hfr one_isReal] at h
  exact ((def6 ha (floor_isInteger r)).mpr ⟨hle, hlt⟩).symm

/-- `INT_1:68`: If `r ≤ a` and `a < [\ r /] + 1`, then `frac r ≤ frac a`. -/
theorem th68 {r a : TarskiSet.{u}} (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a)
    (h1 : r ≤ᵉ a) (h2 : a <ᵉ floor r +ᶜ FUNCT_3.one) : frac r ≤ᵉ frac a := by
  unfold frac
  rw [th67 hr ha h1 h2]
  exact (XREAL_1.th9 hr ha (integer_isReal (floor_isInteger r))).mp h1

/-- `INT_1:69`: If `r < a` and `a < [\ r /] + 1`, then `frac r < frac a`. -/
theorem th69 {r a : TarskiSet.{u}} (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a)
    (h1 : r <ᵉ a) (h2 : a <ᵉ floor r +ᶜ FUNCT_3.one) : frac r <ᵉ frac a := by
  unfold frac
  rw [th67 hr ha h1.1 h2]
  exact lt_sub_right hr ha (integer_isReal (floor_isInteger r)) h1

/-- `INT_1:70`: If `[\ r /] + 1 ≤ a` and `a ≤ r + 1`, then `[\ a /] = [\ r /] + 1`. -/
theorem th70 {r a : TarskiSet.{u}} (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a)
    (h1 : floor r +ᶜ FUNCT_3.one ≤ᵉ a) (h2 : a ≤ᵉ r +ᶜ FUNCT_3.one) :
    floor a = floor r +ᶜ FUNCT_3.one := by
  have hfr := integer_isReal (floor_isInteger r)
  have hlt : a -ᶜ FUNCT_3.one <ᵉ floor r +ᶜ FUNCT_3.one := by
    have hsub := (XREAL_1.th9 ha (add_isReal hr one_isReal) one_isReal).mp h2
    rw [add_sub_cancel hr one_isReal] at hsub
    exact lt_of_le_of_lt_r (sub_isReal ha one_isReal) hr (add_isReal hfr one_isReal) hsub (th29 hr)
  exact ((def6 ha (add_isInteger (floor_isInteger r) one_isInteger)).mpr ⟨h1, hlt⟩).symm

/-- `INT_1:71`: If `[\ r /] + 1 ≤ a` and `a < r + 1`, then `frac a < frac r`. -/
theorem th71 {r a : TarskiSet.{u}} (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a)
    (h1 : floor r +ᶜ FUNCT_3.one ≤ᵉ a) (h2 : a <ᵉ r +ᶜ FUNCT_3.one) : frac a <ᵉ frac r := by
  have hfr := integer_isReal (floor_isInteger r)
  unfold frac
  rw [th70 hr ha h1 h2.1]
  have h := lt_sub_right ha (add_isReal hr one_isReal) (add_isReal hfr one_isReal) h2
  have heq : (r +ᶜ FUNCT_3.one) -ᶜ (floor r +ᶜ FUNCT_3.one) = r -ᶜ floor r := by
    rw [XCMPLX_0.def8, XCMPLX_1.th160 (rC hfr) (rC one_isReal), XCMPLX_0.def8,
      XCMPLX_1.th1 (rC (add_isReal hr one_isReal)) (rC (neg_isReal one_isReal)) (rC (neg_isReal hfr)),
      ← XCMPLX_1.th1 (rC hr) (rC one_isReal) (rC (neg_isReal one_isReal)),
      XCMPLX_0.def6 (rC one_isReal), add_zero hr]
    rfl
  rwa [heq] at h

/-- `INT_1:72`: If `r ≤ a < r + 1`, `r ≤ b < r + 1`, and `frac a = frac b`, then `a = b`. -/
theorem th72 {r a b : TarskiSet.{u}} (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b)
    (ha1 : r ≤ᵉ a) (ha2 : a <ᵉ r +ᶜ FUNCT_3.one)
    (hb1 : r ≤ᵉ b) (hb2 : b <ᵉ r +ᶜ FUNCT_3.one)
    (hfrac : frac a = frac b) : a = b := by
  have hfr := integer_isReal (floor_isInteger r)
  have hfp1 := add_isReal hfr one_isReal
  have heq_of_fl : floor a = floor b → a = b := by
    intro hfl
    rw [th42 ha, th42 hb, hfl, hfrac]
  rcases le_total_r hfp1 ha with ha_ge | ha_le <;> rcases le_total_r hfp1 hb with hb_ge | hb_le
  · exact heq_of_fl ((th70 hr ha ha_ge ha2.1).trans (th70 hr hb hb_ge hb2.1).symm)
  · by_cases hbe : b = floor r +ᶜ FUNCT_3.one
    · exact heq_of_fl ((th70 hr ha ha_ge ha2.1).trans (th70 hr hb (hbe.symm ▸ le_refl_r hfp1) hb2.1).symm)
    · have hblt : b <ᵉ floor r +ᶜ FUNCT_3.one := ⟨hb_le, hbe⟩
      have h1 : frac a <ᵉ frac r := th71 hr ha ha_ge ha2
      have h2 : frac r ≤ᵉ frac b := th68 hr hb hb1 hblt
      rw [hfrac] at h1
      exact absurd (lt_of_lt_of_le_r (frac_isReal hb) (frac_isReal hr) (frac_isReal hb) h1 h2)
        (fun h => h.2 rfl)
  · by_cases hae : a = floor r +ᶜ FUNCT_3.one
    · exact heq_of_fl ((th70 hr ha (hae.symm ▸ le_refl_r hfp1) ha2.1).trans (th70 hr hb hb_ge hb2.1).symm)
    · have halt : a <ᵉ floor r +ᶜ FUNCT_3.one := ⟨ha_le, hae⟩
      have h1 : frac b <ᵉ frac r := th71 hr hb hb_ge hb2
      have h2 : frac r ≤ᵉ frac a := th68 hr ha ha1 halt
      rw [← hfrac] at h1
      exact absurd (lt_of_lt_of_le_r (frac_isReal ha) (frac_isReal hr) (frac_isReal ha) h1 h2)
        (fun h => h.2 rfl)
  · by_cases hae : a = floor r +ᶜ FUNCT_3.one
    · by_cases hbe : b = floor r +ᶜ FUNCT_3.one
      · exact hae.trans hbe.symm
      · have hblt : b <ᵉ floor r +ᶜ FUNCT_3.one := ⟨hb_le, hbe⟩
        have h1 : frac a <ᵉ frac r := th71 hr ha (hae.symm ▸ le_refl_r hfp1) ha2
        have h2 : frac r ≤ᵉ frac b := th68 hr hb hb1 hblt
        rw [hfrac] at h1
        exact absurd (lt_of_lt_of_le_r (frac_isReal hb) (frac_isReal hr) (frac_isReal hb) h1 h2)
          (fun h => h.2 rfl)
    · by_cases hbe : b = floor r +ᶜ FUNCT_3.one
      · have halt : a <ᵉ floor r +ᶜ FUNCT_3.one := ⟨ha_le, hae⟩
        have h1 : frac b <ᵉ frac r := th71 hr hb (hbe.symm ▸ le_refl_r hfp1) hb2
        have h2 : frac r ≤ᵉ frac a := th68 hr ha ha1 halt
        rw [← hfrac] at h1
        exact absurd (lt_of_lt_of_le_r (frac_isReal ha) (frac_isReal hr) (frac_isReal ha) h1 h2)
          (fun h => h.2 rfl)
      · exact heq_of_fl ((th67 hr ha ha1 ⟨ha_le, hae⟩).trans (th67 hr hb hb1 ⟨hb_le, hbe⟩).symm)

end INT_1
