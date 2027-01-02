/-
Copyright (c) 2026 Catskills Research. All rights reserved.
Released under the GNU General Public License, version 3, as described in the file LICENSE.
-/
module

public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.SQUARE_1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.REAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE

/-!
# INT_2 — The Divisibility of Integers

Lean 4 translation of `vendor/mml/int_2.miz` (index 63 of 368).

Translates all 34 theorems (`th1`–`th34`, 0 canceled), all 4 definitions
(`def1` `lcm`, `def2` `gcd`, `def3` `are_relative_prime`, `def4` `isPrime`),
the redefinition `abs a -> Element of NAT`, all 9 local lemmas (`lm1`–`lm9`),
and all cluster registrations.
-/

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace INT_2

open XCMPLX_0 (isComplex)
open XREAL_0 (isReal)
open ORDINAL1 (isNatural)
open INT_1 (isInteger divides)
open COMPLEX1 (cabs)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem int_isReal {i : TarskiSet.{u}} (hi : isInteger i) : isReal i :=
  NUMBERS.th15 _ hi

private theorem int_isComplex {i : TarskiSet.{u}} (hi : isInteger i) : isComplex i :=
  XCMPLX_0.real_isComplex (int_isReal hi)

private theorem nat_isInteger {n : TarskiSet.{u}} (hn : isNatural n) : isInteger n :=
  NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn)

private theorem nat_isReal {n : TarskiSet.{u}} (hn : isNatural n) : isReal n :=
  int_isReal (nat_isInteger hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : isNatural n) : isComplex n :=
  int_isComplex (nat_isInteger hn)

private theorem zero_isNatural : isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_isNatural : isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2
private theorem two_isNatural : isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural
private theorem three_isNatural : isNatural (XCMPLX_1.three : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural two_isNatural
private theorem four_isNatural : isNatural (XCMPLX_1.four : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural three_isNatural

private theorem zero_isInteger : isInteger (∅ : TarskiSet.{u}) := nat_isInteger zero_isNatural
private theorem one_isInteger : isInteger (FUNCT_3.one : TarskiSet.{u}) := nat_isInteger one_isNatural
private theorem neg_one_isInteger : isInteger (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  INT_1.neg_isInteger one_isInteger

private theorem zero_isReal : isReal (∅ : TarskiSet.{u}) := int_isReal zero_isInteger
private theorem one_isReal : isReal (FUNCT_3.one : TarskiSet.{u}) := int_isReal one_isInteger
private theorem zero_isComplex : isComplex (∅ : TarskiSet.{u}) := int_isComplex zero_isInteger
private theorem one_isComplex : isComplex (FUNCT_3.one : TarskiSet.{u}) := int_isComplex one_isInteger

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem add_zero {a : TarskiSet.{u}} (ha : isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add {a : TarskiSet.{u}} (ha : isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha, add_zero ha]

private theorem neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]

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

private theorem isNatural_of_int_nonneg {a : TarskiSet.{u}} (ha : isInteger a)
    (h0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : isNatural a :=
  (ORDINAL1.def12 _).mpr (INT_1.th3 ha h0)

/-- Redefinition: for an integer `a`, `abs a` is an element of `NAT`. -/
theorem abs_isNatural {a : TarskiSet.{u}} (ha : isInteger a) : isNatural (cabs a) := by
  rcases ABSVALUE.th1 (int_isReal ha) with h | h
  · rw [h]
    exact isNatural_of_int_nonneg ha (h ▸ COMPLEX1.th46 (int_isComplex ha))
  · rw [h]
    exact isNatural_of_int_nonneg (INT_1.neg_isInteger ha) (h ▸ COMPLEX1.th46 (int_isComplex ha))

theorem abs_mem_NAT {a : TarskiSet.{u}} (ha : isInteger a) : cabs a ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp (abs_isNatural ha)

theorem abs_isInteger {a : TarskiSet.{u}} (ha : isInteger a) : isInteger (cabs a) :=
  nat_isInteger (abs_isNatural ha)

/-! ## Basic divisibility theorems and lemmas (`Th1`–`Th3`, `Lm1`–`Lm9`) -/

/-- `INT_2:1` — `a divides b ∧ a divides b + c → a divides c`. -/
theorem th1 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (h1 : divides a b) (h2 : divides a (b +ᶜ c)) : divides a c := by
  rcases h1 with ⟨k1, hk1, hkb⟩
  rcases h2 with ⟨k2, hk2, hkbc⟩
  refine ⟨k2 -ᶜ k1, INT_1.sub_isInteger hk2 hk1, ?_⟩
  rw [XCMPLX_1.th40 (int_isComplex ha) (int_isComplex hk2) (int_isComplex hk1),
      ← hkbc, ← hkb, XCMPLX_0.add_comm (int_isComplex hb) (int_isComplex hc),
      ← XCMPLX_1.th26 (int_isComplex hc) (int_isComplex hb)]

/-- Helper: `a divides b ∧ a divides c → a divides b + c`. -/
theorem divides_add {a b c : TarskiSet.{u}} (ha : isInteger a) (_hb : isInteger b) (_hc : isInteger c)
    (h1 : divides a b) (h2 : divides a c) : divides a (b +ᶜ c) := by
  rcases h1 with ⟨k1, hk1, rfl⟩
  rcases h2 with ⟨k2, hk2, rfl⟩
  exact ⟨k1 +ᶜ k2, INT_1.add_isInteger hk1 hk2,
         (XCMPLX_1.th8 (int_isComplex ha) (int_isComplex hk1) (int_isComplex hk2)).symm⟩

/-- Helper: `a divides b ∧ a divides c → a divides b - c`. -/
theorem divides_sub {a b c : TarskiSet.{u}} (ha : isInteger a) (_hb : isInteger b) (_hc : isInteger c)
    (h1 : divides a b) (h2 : divides a c) : divides a (b -ᶜ c) := by
  rcases h1 with ⟨k1, hk1, rfl⟩
  rcases h2 with ⟨k2, hk2, rfl⟩
  exact ⟨k1 -ᶜ k2, INT_1.sub_isInteger hk1 hk2,
         (XCMPLX_1.th40 (int_isComplex ha) (int_isComplex hk1) (int_isComplex hk2)).symm⟩

/-- `INT_2:2` — `a divides b → a divides b * c`. -/
theorem th2 {a b c : TarskiSet.{u}} (ha : isInteger a) (_hb : isInteger b) (hc : isInteger c)
    (h : divides a b) : divides a (b *ᶜ c) := by
  rcases h with ⟨k, hk, rfl⟩
  exact ⟨k *ᶜ c, INT_1.mul_isInteger hk hc,
         (XCMPLX_1.th4 (int_isComplex ha) (int_isComplex hk) (int_isComplex hc)).symm⟩

/-- `INT_2:3` — `0 divides a ↔ a = 0`. -/
theorem th3 {a : TarskiSet.{u}} (_ha : isInteger a) :
    divides ∅ a ↔ a = ∅ := by
  constructor
  · rintro ⟨k, hk, rfl⟩; exact zero_mul (int_isComplex hk)
  · rintro rfl; exact ⟨∅, zero_isInteger, (zero_mul zero_isComplex).symm⟩

/-- `INT_2:Lm1` — `a divides -a ∧ -a divides a`. -/
theorem lm1 {a : TarskiSet.{u}} (ha : isInteger a) :
    divides a (-ᶜ a) ∧ divides (-ᶜ a) a := by
  refine ⟨⟨-ᶜ FUNCT_3.one, neg_one_isInteger, ?_⟩, ⟨-ᶜ FUNCT_3.one, neg_one_isInteger, ?_⟩⟩
  · rw [mul_neg (int_isComplex ha) one_isComplex, mul_one (int_isComplex ha)]
  · rw [XCMPLX_1.th176 (int_isComplex ha) one_isComplex, mul_one (int_isComplex ha)]

/-- `INT_2:Lm2` — transitivity of `divides`. -/
theorem lm2 {a b c : TarskiSet.{u}} (ha : isInteger a) (_hb : isInteger b) (_hc : isInteger c)
    (h1 : divides a b) (h2 : divides b c) : divides a c := by
  rcases h1 with ⟨k1, hk1, rfl⟩
  rcases h2 with ⟨k2, hk2, rfl⟩
  exact ⟨k1 *ᶜ k2, INT_1.mul_isInteger hk1 hk2,
         (XCMPLX_1.th4 (int_isComplex ha) (int_isComplex hk1) (int_isComplex hk2)).symm⟩

/-- `INT_2:Lm3` — `a divides b ↔ a divides -b`. -/
theorem lm3 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides a b ↔ divides a (-ᶜ b) :=
  ⟨fun h => lm2 ha hb (INT_1.neg_isInteger hb) h (lm1 hb).1,
   fun h => by
     have h2 := lm2 ha (INT_1.neg_isInteger hb) (INT_1.neg_isInteger (INT_1.neg_isInteger hb)) h (lm1 (INT_1.neg_isInteger hb)).1
     rwa [XCMPLX_0.neg_involutive (int_isComplex hb)] at h2⟩

/-- `INT_2:Lm4` — `a divides b ↔ -a divides b`. -/
theorem lm4 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides a b ↔ divides (-ᶜ a) b :=
  ⟨fun h => lm2 (INT_1.neg_isInteger ha) ha hb (lm1 ha).2 h,
   fun h => lm2 ha (INT_1.neg_isInteger ha) hb (lm1 ha).1 h⟩

/-- `INT_2:Lm5` — `a divides 0 ∧ 1 divides a ∧ -1 divides a`. -/
theorem lm5 {a : TarskiSet.{u}} (ha : isInteger a) :
    divides a ∅ ∧ divides FUNCT_3.one a ∧ divides (-ᶜ FUNCT_3.one) a := by
  refine ⟨⟨∅, zero_isInteger, (mul_zero (int_isComplex ha)).symm⟩,
          ⟨a, ha, (one_mul (int_isComplex ha)).symm⟩,
          ⟨-ᶜ a, INT_1.neg_isInteger ha, ?_⟩⟩
  rw [XCMPLX_1.th176 one_isComplex (int_isComplex ha), one_mul (int_isComplex ha)]

/-- `INT_2:Lm6` — `a divides b ∧ a divides c → a divides b mod c`. -/
theorem lm6 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (h1 : divides a b) (h2 : divides a c) : divides a (INT_1.intMod b c) := by
  by_cases hc0 : c = ∅
  · rw [hc0, INT_1.def10_zero b]; exact (lm5 ha).1
  · have hdiv := INT_1.th59 hb hc hc0
    -- b = (b div c) * c + (b mod c)
    have hq := INT_1.intDiv_isInteger b c
    have hmul : divides a (INT_1.intDiv b c *ᶜ c) := by
      rw [XCMPLX_0.mul_comm (int_isComplex hq) (int_isComplex hc)]
      exact th2 ha hc hq h2
    have heq : INT_1.intMod b c = b -ᶜ (INT_1.intDiv b c *ᶜ c) := by
      have hsub := congrArg (fun t => t -ᶜ (INT_1.intDiv b c *ᶜ c)) hdiv
      rw [XCMPLX_0.add_comm (int_isComplex (INT_1.mul_isInteger hq hc)) (int_isComplex (INT_1.intMod_isInteger hb hc)),
          ← XCMPLX_1.th26 (int_isComplex (INT_1.intMod_isInteger hb hc)) (int_isComplex (INT_1.mul_isInteger hq hc))] at hsub
      exact hsub.symm
    rw [heq]
    exact divides_sub ha hb (INT_1.mul_isInteger hq hc) h1 hmul

/-- `INT_2:Lm7` — for naturals `k, l`, `k divides l ↔ ∃ t : Nat, l = k * t`. -/
theorem lm7 {k l : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) :
    divides k l ↔ ∃ t : TarskiSet.{u}, isNatural t ∧ l = k *ᶜ t := by
  constructor
  · rintro ⟨t, ht, hkt⟩
    by_cases hk0 : k = ∅
    · subst hk0
      rw [zero_mul (int_isComplex ht)] at hkt
      exact ⟨∅, zero_isNatural, hkt.trans (zero_mul zero_isComplex).symm⟩
    · have hkpos : (∅ : TarskiSet.{u}) <ᵉ k := ⟨NAT_1.th2 hk, fun h => hk0 h.symm⟩
      have ht0 : (∅ : TarskiSet.{u}) ≤ᵉ t := by
        rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal (int_isReal ht)) with h | h
        · exact h
        · by_cases hteq : t = ∅
          · subst hteq; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
          · have hlt : t <ᵉ ∅ := ⟨h, hteq⟩
            have hneg := XREAL_1.th132 (nat_isReal hk) (int_isReal ht) hkpos hlt
            rw [← hkt] at hneg
            exact False.elim (hneg.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hl))
                                                   (XREAL_0.real_isExtReal zero_isReal) hneg.1 (NAT_1.th2 hl)))
      exact ⟨t, isNatural_of_int_nonneg ht ht0, hkt⟩
  · rintro ⟨t, ht, hkt⟩
    exact ⟨t, nat_isInteger ht, hkt⟩

/-- `INT_2:Lm9` — for naturals `i, j`, `0 < j ∧ i divides j → i ≤ j`. -/
theorem lm9 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (hj0 : (∅ : TarskiSet.{u}) <ᵉ j) (hd : divides i j) : i ≤ᵉ j := by
  obtain ⟨t, ht, hjt⟩ := (lm7 hi hj).mp hd
  have ht0 : t ≠ ∅ := by
    intro h0; subst h0; rw [mul_zero (nat_isComplex hi)] at hjt
    exact hj0.2 hjt.symm
  exact NAT_1.th24 ht hi ht0 hjt

/-- `INT_2:Lm8` — for naturals `i, j`, `i divides j ∧ j divides i → i = j`. -/
theorem lm8 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (h1 : divides i j) (h2 : divides j i) : i = j := by
  by_cases hi0 : i = ∅
  · subst hi0; exact ((th3 (nat_isInteger hj)).mp h1).symm
  · by_cases hj0 : j = ∅
    · subst hj0; exact (th3 (nat_isInteger hi)).mp h2
    · have hij := lm9 hi hj ⟨NAT_1.th2 hj, fun h => hj0 h.symm⟩ h1
      have hji := lm9 hj hi ⟨NAT_1.th2 hi, fun h => hi0 h.symm⟩ h2
      exact XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hi)) (XREAL_0.real_isExtReal (nat_isReal hj)) hij hji

/-! ## Least common multiple `lcm` (`Def1`, `Th4`) -/

theorem lcm_exists {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    ∃ n : TarskiSet.{u}, isNatural n ∧
      divides a n ∧ divides b n ∧
      ∀ m : TarskiSet.{u}, isInteger m → divides a m → divides b m → divides n m := by
  by_cases hab0 : a = ∅ ∨ b = ∅
  · refine ⟨∅, zero_isNatural, (lm5 ha).1, (lm5 hb).1, fun m hm hma hmb => ?_⟩
    rcases hab0 with rfl | rfl
    · rw [(th3 hm).mp hma]; exact (lm5 zero_isInteger).1
    · rw [(th3 hm).mp hmb]; exact (lm5 zero_isInteger).1
  · have ha0 : a ≠ ∅ := fun h => hab0 (Or.inl h)
    have hb0 : b ≠ ∅ := fun h => hab0 (Or.inr h)
    let P : TarskiSet.{u} → Prop := fun k => (∅ : TarskiSet.{u}) <ᵉ k ∧ divides a k ∧ divides b k
    have hex : ∃ k : TarskiSet.{u}, isNatural k ∧ P k := by
      let k0 := cabs a *ᶜ cabs b
      have hk0_nat : isNatural k0 := NAT_1.mul_isNatural (abs_isNatural ha) (abs_isNatural hb)
      have ha_pos : (∅ : TarskiSet.{u}) <ᵉ cabs a := (COMPLEX1.th47 (int_isComplex ha)).mp ha0
      have hb_pos : (∅ : TarskiSet.{u}) <ᵉ cabs b := (COMPLEX1.th47 (int_isComplex hb)).mp hb0
      have hk0_pos : (∅ : TarskiSet.{u}) <ᵉ k0 :=
        XREAL_1.th129 (COMPLEX1.cabs_isReal a) (COMPLEX1.cabs_isReal b) ha_pos hb_pos
      have hda : divides a (cabs a) := by
        rcases ABSVALUE.th1 (int_isReal ha) with h | h
        · rw [h]; exact INT_1.divides_refl ha
        · rw [h]; exact (lm1 ha).1
      have hdb : divides b (cabs b) := by
        rcases ABSVALUE.th1 (int_isReal hb) with h | h
        · rw [h]; exact INT_1.divides_refl hb
        · rw [h]; exact (lm1 hb).1
      refine ⟨k0, hk0_nat, hk0_pos, th2 ha (abs_isInteger ha) (abs_isInteger hb) hda, ?_⟩
      change divides b (cabs a *ᶜ cabs b)
      rw [XCMPLX_0.mul_comm (int_isComplex (abs_isInteger ha)) (int_isComplex (abs_isInteger hb))]
      exact th2 hb (abs_isInteger hb) (abs_isInteger ha) hdb
    obtain ⟨L, hL_nat, ⟨hL_pos, hLa, hLb⟩, hL_min⟩ := NAT_1.sch_Min P hex
    refine ⟨L, hL_nat, hLa, hLb, fun m hm hma hmb => ?_⟩
    have hL_int : isInteger L := nat_isInteger hL_nat
    have hr_int := INT_1.intMod_isInteger hm hL_int
    have hr_ge : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod m L := INT_1.th57 hm hL_int hL_pos.1
    have hr_lt : INT_1.intMod m L <ᵉ L := INT_1.th58 hm hL_int hL_pos
    have hr_nat : isNatural (INT_1.intMod m L) := isNatural_of_int_nonneg hr_int hr_ge
    have hr_da : divides a (INT_1.intMod m L) := lm6 ha hm hL_int hma hLa
    have hr_db : divides b (INT_1.intMod m L) := lm6 hb hm hL_int hmb hLb
    have hr0 : INT_1.intMod m L = ∅ := Classical.byContradiction fun hne => by
      have hr_pos : (∅ : TarskiSet.{u}) <ᵉ INT_1.intMod m L := ⟨hr_ge, fun h => hne h.symm⟩
      have hle := hL_min (INT_1.intMod m L) hr_nat ⟨hr_pos, hr_da, hr_db⟩
      exact hr_lt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (int_isReal hr_int))
                                  (XREAL_0.real_isExtReal (nat_isReal hL_nat)) hr_lt.1 hle)
    have hdiv := INT_1.th59 hm hL_int hL_pos.2.symm
    rw [hr0, add_zero (int_isComplex (INT_1.mul_isInteger (INT_1.intDiv_isInteger m L) hL_int)),
        XCMPLX_0.mul_comm (int_isComplex (INT_1.intDiv_isInteger m L)) (int_isComplex hL_int)] at hdiv
    exact ⟨INT_1.intDiv m L, INT_1.intDiv_isInteger m L, hdiv⟩

/-- `INT_2:def 1` — least common multiple `a lcm b`. -/
noncomputable def lcm (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isInteger a ∧ isInteger b then Classical.choose (lcm_exists h.1 h.2) else ∅

theorem lcm_isNatural (a b : TarskiSet.{u}) : isNatural (lcm a b) := by
  unfold lcm
  split
  · rename_i h; exact (Classical.choose_spec (lcm_exists h.1 h.2)).1
  · exact zero_isNatural

theorem def1 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides a (lcm a b) ∧ divides b (lcm a b) ∧
    ∀ m : TarskiSet.{u}, isInteger m → divides a m → divides b m → divides (lcm a b) m := by
  unfold lcm
  rw [dite_eq_left ⟨ha, hb⟩]
  exact (Classical.choose_spec (lcm_exists ha hb)).2

theorem lcm_uniq {a b n : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hn : isNatural n)
    (h1 : divides a n) (h2 : divides b n)
    (h3 : ∀ m : TarskiSet.{u}, isInteger m → divides a m → divides b m → divides n m) :
    lcm a b = n := by
  have hd := def1 ha hb
  exact lm8 (lcm_isNatural a b) hn
    (hd.2.2 n (nat_isInteger hn) h1 h2)
    (h3 (lcm a b) (nat_isInteger (lcm_isNatural a b)) hd.1 hd.2.1)

theorem lcm_comm {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    lcm a b = lcm b a := by
  have hd := def1 hb ha
  exact lcm_uniq ha hb (lcm_isNatural b a) hd.2.1 hd.1 (fun m hm h1 h2 => hd.2.2 m hm h2 h1)

/-- `INT_2:4` — `a = 0 ∨ b = 0 ↔ a lcm b = 0`. -/
theorem th4 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    (a = ∅ ∨ b = ∅) ↔ lcm a b = ∅ := by
  constructor
  · intro h
    refine lcm_uniq ha hb zero_isNatural (lm5 ha).1 (lm5 hb).1 (fun m hm hma hmb => ?_)
    rcases h with rfl | rfl
    · rw [(th3 hm).mp hma]; exact (lm5 zero_isInteger).1
    · rw [(th3 hm).mp hmb]; exact (lm5 zero_isInteger).1
  · intro h0
    exact Classical.byContradiction fun hne => by
      have ha0 : a ≠ ∅ := fun h => hne (Or.inl h)
      have hb0 : b ≠ ∅ := fun h => hne (Or.inr h)
      have hab := (def1 ha hb).2.2 (a *ᶜ b) (INT_1.mul_isInteger ha hb)
        (th2 ha ha hb (INT_1.divides_refl ha))
        (by rw [XCMPLX_0.mul_comm (int_isComplex ha) (int_isComplex hb)]; exact th2 hb hb ha (INT_1.divides_refl hb))
      rw [h0] at hab
      have hmul0 := (th3 (INT_1.mul_isInteger ha hb)).mp hab
      rcases XCMPLX_1.th6 (int_isComplex ha) (int_isComplex hb) hmul0 with rfl | rfl
      · exact ha0 rfl
      · exact hb0 rfl

/-! ## Greatest common divisor `gcd` (`Def2`, Bézout's identity, `Th5`) -/

theorem gcd_bezout_exists {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    ∃ d : TarskiSet.{u}, isNatural d ∧
      divides d a ∧ divides d b ∧
      (∀ m : TarskiSet.{u}, isInteger m → divides m a → divides m b → divides m d) ∧
      (∃ x y : TarskiSet.{u}, isInteger x ∧ isInteger y ∧ d = (x *ᶜ a) +ᶜ (y *ᶜ b)) := by
  by_cases hab0 : a = ∅ ∧ b = ∅
  · rcases hab0 with ⟨rfl, rfl⟩
    refine ⟨∅, zero_isNatural, (lm5 zero_isInteger).1, (lm5 zero_isInteger).1,
            fun m hm _ _ => (lm5 hm).1, ⟨∅, ∅, zero_isInteger, zero_isInteger, ?_⟩⟩
    rw [zero_mul zero_isComplex, add_zero zero_isComplex]
  · let P : TarskiSet.{u} → Prop := fun k =>
      (∅ : TarskiSet.{u}) <ᵉ k ∧ ∃ x y : TarskiSet.{u}, isInteger x ∧ isInteger y ∧ k = (x *ᶜ a) +ᶜ (y *ᶜ b)
    have hex : ∃ k : TarskiSet.{u}, isNatural k ∧ P k := by
      by_cases ha0 : a ≠ ∅
      · refine ⟨cabs a, abs_isNatural ha, (COMPLEX1.th47 (int_isComplex ha)).mp ha0, ?_⟩
        rcases ABSVALUE.th1 (int_isReal ha) with h | h
        · refine ⟨FUNCT_3.one, ∅, one_isInteger, zero_isInteger, ?_⟩
          rw [one_mul (int_isComplex ha), zero_mul (int_isComplex hb), add_zero (int_isComplex ha), h]
        · refine ⟨-ᶜ FUNCT_3.one, ∅, neg_one_isInteger, zero_isInteger, ?_⟩
          rw [XCMPLX_1.th174 one_isComplex (int_isComplex ha), one_mul (int_isComplex ha),
              zero_mul (int_isComplex hb), add_zero (XCMPLX_0.neg_isComplex (int_isComplex ha)), h]
      · have haeq : a = ∅ := Classical.not_not.mp ha0
        have hb0 : b ≠ ∅ := fun h => hab0 ⟨haeq, h⟩
        refine ⟨cabs b, abs_isNatural hb, (COMPLEX1.th47 (int_isComplex hb)).mp hb0, ?_⟩
        rcases ABSVALUE.th1 (int_isReal hb) with h | h
        · refine ⟨∅, FUNCT_3.one, zero_isInteger, one_isInteger, ?_⟩
          rw [zero_mul (int_isComplex ha), one_mul (int_isComplex hb), zero_add (int_isComplex hb), h]
        · refine ⟨∅, -ᶜ FUNCT_3.one, zero_isInteger, neg_one_isInteger, ?_⟩
          rw [zero_mul (int_isComplex ha), XCMPLX_1.th174 one_isComplex (int_isComplex hb),
              one_mul (int_isComplex hb), zero_add (XCMPLX_0.neg_isComplex (int_isComplex hb)), h]
    obtain ⟨d, hd_nat, ⟨hd_pos, x, y, hx, hy, hd_eq⟩, hd_min⟩ := NAT_1.sch_Min P hex
    have hd_int : isInteger d := nat_isInteger hd_nat
    have hdiv_lin : ∀ {c : TarskiSet.{u}}, isInteger c →
        (∃ u v : TarskiSet.{u}, isInteger u ∧ isInteger v ∧ c = (u *ᶜ a) +ᶜ (v *ᶜ b)) →
        divides d c := by
      intro c hc ⟨u, v, hu, hv, hc_eq⟩
      have hr_int := INT_1.intMod_isInteger hc hd_int
      have hr_ge : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod c d := INT_1.th57 hc hd_int hd_pos.1
      have hr_lt : INT_1.intMod c d <ᵉ d := INT_1.th58 hc hd_int hd_pos
      have hr_nat : isNatural (INT_1.intMod c d) := isNatural_of_int_nonneg hr_int hr_ge
      have hq := INT_1.intDiv_isInteger c d
      have hdiv := INT_1.th59 hc hd_int hd_pos.2.symm
      have hr_eq : INT_1.intMod c d = ((u -ᶜ (INT_1.intDiv c d *ᶜ x)) *ᶜ a) +ᶜ
                                       ((v -ᶜ (INT_1.intDiv c d *ᶜ y)) *ᶜ b) := by
        have h1 : INT_1.intMod c d = c -ᶜ (INT_1.intDiv c d *ᶜ d) := by
          have hsub := congrArg (fun t => t -ᶜ (INT_1.intDiv c d *ᶜ d)) hdiv
          rw [XCMPLX_0.add_comm (int_isComplex (INT_1.mul_isInteger hq hd_int)) (int_isComplex hr_int),
              ← XCMPLX_1.th26 (int_isComplex hr_int) (int_isComplex (INT_1.mul_isInteger hq hd_int))] at hsub
          exact hsub.symm
        have hqc := int_isComplex hq; have hxc := int_isComplex hx; have hyc := int_isComplex hy
        have huc := int_isComplex hu; have hvc := int_isComplex hv
        have hac := int_isComplex ha; have hbc := int_isComplex hb
        have hdist1 : (u -ᶜ (INT_1.intDiv c d *ᶜ x)) *ᶜ a = (u *ᶜ a) -ᶜ (INT_1.intDiv c d *ᶜ (x *ᶜ a)) := by
          rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex huc (XCMPLX_0.mul_isComplex hqc hxc)) hac,
              XCMPLX_1.th40 hac huc (XCMPLX_0.mul_isComplex hqc hxc),
              XCMPLX_0.mul_comm hac huc,
              XCMPLX_0.mul_comm hac (XCMPLX_0.mul_isComplex hqc hxc),
              ← XCMPLX_1.th4 hqc hxc hac]
        have hdist2 : (v -ᶜ (INT_1.intDiv c d *ᶜ y)) *ᶜ b = (v *ᶜ b) -ᶜ (INT_1.intDiv c d *ᶜ (y *ᶜ b)) := by
          rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex hvc (XCMPLX_0.mul_isComplex hqc hyc)) hbc,
              XCMPLX_1.th40 hbc hvc (XCMPLX_0.mul_isComplex hqc hyc),
              XCMPLX_0.mul_comm hbc hvc,
              XCMPLX_0.mul_comm hbc (XCMPLX_0.mul_isComplex hqc hyc),
              ← XCMPLX_1.th4 hqc hyc hbc]
        have hqcd : c -ᶜ (INT_1.intDiv c d *ᶜ d) = ((u *ᶜ a) +ᶜ (v *ᶜ b)) -ᶜ (INT_1.intDiv c d *ᶜ ((x *ᶜ a) +ᶜ (y *ᶜ b))) := by
          rw [← hc_eq, ← hd_eq]
        rw [h1, hqcd, hdist1, hdist2, XCMPLX_1.th8 hqc (XCMPLX_0.mul_isComplex hxc hac) (XCMPLX_0.mul_isComplex hyc hbc)]
        -- (A + B) - (C + D) = (A - C) + (B - D)
        have hA := XCMPLX_0.mul_isComplex huc hac
        have hB := XCMPLX_0.mul_isComplex hvc hbc
        have hC := XCMPLX_0.mul_isComplex hqc (XCMPLX_0.mul_isComplex hxc hac)
        have hD := XCMPLX_0.mul_isComplex hqc (XCMPLX_0.mul_isComplex hyc hbc)
        rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex hA hB) hC hD]
        change ((u *ᶜ a +ᶜ v *ᶜ b) +ᶜ (-ᶜ (INT_1.intDiv c d *ᶜ (x *ᶜ a)))) +ᶜ (-ᶜ (INT_1.intDiv c d *ᶜ (y *ᶜ b))) =
               (u *ᶜ a +ᶜ (-ᶜ (INT_1.intDiv c d *ᶜ (x *ᶜ a)))) +ᶜ (v *ᶜ b +ᶜ (-ᶜ (INT_1.intDiv c d *ᶜ (y *ᶜ b))))
        rw [← XCMPLX_1.th1 hA hB (XCMPLX_0.neg_isComplex hC),
            XCMPLX_0.add_comm hB (XCMPLX_0.neg_isComplex hC),
            XCMPLX_1.th1 hA (XCMPLX_0.neg_isComplex hC) hB,
            ← XCMPLX_1.th1 (XCMPLX_0.add_isComplex hA (XCMPLX_0.neg_isComplex hC)) hB (XCMPLX_0.neg_isComplex hD)]
      have hr0 : INT_1.intMod c d = ∅ := Classical.byContradiction fun hne => by
        have hr_pos : (∅ : TarskiSet.{u}) <ᵉ INT_1.intMod c d := ⟨hr_ge, fun h => hne h.symm⟩
        have hle := hd_min (INT_1.intMod c d) hr_nat ⟨hr_pos,
          u -ᶜ (INT_1.intDiv c d *ᶜ x), v -ᶜ (INT_1.intDiv c d *ᶜ y),
          INT_1.sub_isInteger hu (INT_1.mul_isInteger hq hx),
          INT_1.sub_isInteger hv (INT_1.mul_isInteger hq hy), hr_eq⟩
        exact hr_lt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (int_isReal hr_int))
                                    (XREAL_0.real_isExtReal (nat_isReal hd_nat)) hr_lt.1 hle)
      rw [hr0, add_zero (int_isComplex (INT_1.mul_isInteger hq hd_int)),
          XCMPLX_0.mul_comm (int_isComplex hq) (int_isComplex hd_int)] at hdiv
      exact ⟨INT_1.intDiv c d, hq, hdiv⟩
    have hda : divides d a := hdiv_lin ha ⟨FUNCT_3.one, ∅, one_isInteger, zero_isInteger, by
      rw [one_mul (int_isComplex ha), zero_mul (int_isComplex hb), add_zero (int_isComplex ha)]⟩
    have hdb : divides d b := hdiv_lin hb ⟨∅, FUNCT_3.one, zero_isInteger, one_isInteger, by
      rw [zero_mul (int_isComplex ha), one_mul (int_isComplex hb), zero_add (int_isComplex hb)]⟩
    refine ⟨d, hd_nat, hda, hdb, fun m hm hma hmb => ?_, ⟨x, y, hx, hy, hd_eq⟩⟩
    rw [hd_eq]
    have h1 : divides m (x *ᶜ a) := by
      rw [XCMPLX_0.mul_comm (int_isComplex hx) (int_isComplex ha)]
      exact th2 hm ha hx hma
    have h2 : divides m (y *ᶜ b) := by
      rw [XCMPLX_0.mul_comm (int_isComplex hy) (int_isComplex hb)]
      exact th2 hm hb hy hmb
    exact divides_add hm (INT_1.mul_isInteger hx ha) (INT_1.mul_isInteger hy hb) h1 h2

/-- `INT_2:def 2` — greatest common divisor `a gcd b`. -/
noncomputable def gcd (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isInteger a ∧ isInteger b then Classical.choose (gcd_bezout_exists h.1 h.2) else ∅

theorem gcd_isNatural (a b : TarskiSet.{u}) : isNatural (gcd a b) := by
  unfold gcd
  split
  · rename_i h; exact (Classical.choose_spec (gcd_bezout_exists h.1 h.2)).1
  · exact zero_isNatural

theorem def2 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides (gcd a b) a ∧ divides (gcd a b) b ∧
    ∀ m : TarskiSet.{u}, isInteger m → divides m a → divides m b → divides m (gcd a b) := by
  unfold gcd
  rw [dite_eq_left ⟨ha, hb⟩]
  have h := Classical.choose_spec (gcd_bezout_exists ha hb)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Bézout's identity for `gcd`: `∃ x y ∈ INT, a gcd b = x * a + y * b`. -/
theorem gcd_bezout {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    ∃ x y : TarskiSet.{u}, isInteger x ∧ isInteger y ∧ gcd a b = (x *ᶜ a) +ᶜ (y *ᶜ b) := by
  unfold gcd
  rw [dite_eq_left ⟨ha, hb⟩]
  exact (Classical.choose_spec (gcd_bezout_exists ha hb)).2.2.2.2

theorem gcd_uniq {a b d : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hd : isNatural d)
    (h1 : divides d a) (h2 : divides d b)
    (h3 : ∀ m : TarskiSet.{u}, isInteger m → divides m a → divides m b → divides m d) :
    gcd a b = d := by
  have hdef := def2 ha hb
  exact lm8 (gcd_isNatural a b) hd
    (h3 (gcd a b) (nat_isInteger (gcd_isNatural a b)) hdef.1 hdef.2.1)
    (hdef.2.2 d (nat_isInteger hd) h1 h2)

theorem gcd_comm {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    gcd a b = gcd b a := by
  have hdef := def2 hb ha
  exact gcd_uniq ha hb (gcd_isNatural b a) hdef.2.1 hdef.1 (fun m hm h1 h2 => hdef.2.2 m hm h2 h1)

/-- `INT_2:5` — `a = 0 ∧ b = 0 ↔ a gcd b = 0`. -/
theorem th5 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    (a = ∅ ∧ b = ∅) ↔ gcd a b = ∅ := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact gcd_uniq zero_isInteger zero_isInteger zero_isNatural
      (lm5 zero_isInteger).1 (lm5 zero_isInteger).1 (fun m hm _ _ => (lm5 hm).1)
  · intro h0
    have hdef := def2 ha hb
    rw [h0] at hdef
    exact ⟨(th3 ha).mp hdef.1, (th3 hb).mp hdef.2.1⟩


/-! ## Negation, divisibility properties, and coprimality (`Th6`–`Th26`, `Def3`) -/

/-- `INT_2:6` — `-n ∈ NAT ↔ n = 0`. -/
theorem th6 {n : TarskiSet.{u}} (hn : isNatural n) :
    (-ᶜ n) ∈ NUMBERS.NAT ↔ n = ∅ := by
  constructor
  · intro hneg
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ n) := NAT_1.th2 ((ORDINAL1.def12 _).mpr hneg)
    have hle : n ≤ᵉ ∅ := by
      have h := (XREAL_1.th24 zero_isReal (XREAL_0.neg_isReal (nat_isReal hn))).mp hge
      rw [neg_zero, XCMPLX_0.neg_involutive (nat_isComplex hn)] at h
      exact h
    exact XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hn))
                       (XREAL_0.real_isExtReal zero_isReal) hle (NAT_1.th2 hn)
  · rintro rfl; rw [neg_zero]; exact (ORDINAL1.def12 _).mp zero_isNatural

/-- Registration: for positive natural `n`, `-n` is non-natural. -/
theorem neg_pos_not_natural {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : n ≠ ∅) :
    ¬ isNatural (-ᶜ n) := fun h =>
  hn0 ((th6 hn).mp ((ORDINAL1.def12 _).mp h))

/-- `INT_2:7` — `-1 ∉ NAT`. -/
theorem th7 : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) ∉ NUMBERS.NAT := fun h =>
  zero_ne_one ((th6 one_isNatural).mp h).symm

/-- `INT_2:8` — `a divides -a ∧ -a divides a`. -/
theorem th8 {a : TarskiSet.{u}} (ha : isInteger a) :
    divides a (-ᶜ a) ∧ divides (-ᶜ a) a := lm1 ha

/-- `INT_2:9` — transitivity of `divides`. -/
theorem th9 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (h1 : divides a b) (h2 : divides b c) : divides a c := lm2 ha hb hc h1 h2

/-- `INT_2:10` — sign-invariance of `divides`. -/
theorem th10 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    (divides a b ↔ divides a (-ᶜ b)) ∧
    (divides a b ↔ divides (-ᶜ a) b) ∧
    (divides a b ↔ divides (-ᶜ a) (-ᶜ b)) ∧
    (divides a (-ᶜ b) ↔ divides (-ᶜ a) b) :=
  ⟨lm3 ha hb, lm4 ha hb,
   (lm3 ha hb).trans (lm4 ha (INT_1.neg_isInteger hb)),
   (lm3 ha hb).symm.trans (lm4 ha hb)⟩

/-- `INT_2:11` — `a divides b ∧ b divides a → a = b ∨ a = -b`. -/
theorem th11 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b)
    (h1 : divides a b) (h2 : divides b a) : a = b ∨ a = -ᶜ b := by
  have hab1 : divides (cabs a) (cabs b) := by
    rcases ABSVALUE.th1 (int_isReal ha) with hae | hae <;>
    rcases ABSVALUE.th1 (int_isReal hb) with hbe | hbe <;> rw [hae, hbe]
    · exact h1
    · exact (lm3 ha hb).mp h1
    · exact (lm4 ha hb).mp h1
    · exact ((th10 ha hb).2.2.1).mp h1
  have hab2 : divides (cabs b) (cabs a) := by
    rcases ABSVALUE.th1 (int_isReal ha) with hae | hae <;>
    rcases ABSVALUE.th1 (int_isReal hb) with hbe | hbe <;> rw [hae, hbe]
    · exact h2
    · exact (lm4 hb ha).mp h2
    · exact (lm3 hb ha).mp h2
    · exact ((th10 hb ha).2.2.1).mp h2
  have heq : cabs a = cabs b := lm8 (abs_isNatural ha) (abs_isNatural hb) hab1 hab2
  exact ABSVALUE.th28 (int_isReal ha) (int_isReal hb) heq

/-- `INT_2:12` — `a divides 0 ∧ 1 divides a ∧ -1 divides a`. -/
theorem th12 {a : TarskiSet.{u}} (ha : isInteger a) :
    divides a ∅ ∧ divides FUNCT_3.one a ∧ divides (-ᶜ FUNCT_3.one) a := lm5 ha

/-- `INT_2:13` — `a divides 1 ∨ a divides -1 → a = 1 ∨ a = -1`. -/
theorem th13 {a : TarskiSet.{u}} (ha : isInteger a)
    (h : divides a FUNCT_3.one ∨ divides a (-ᶜ FUNCT_3.one)) :
    a = FUNCT_3.one ∨ a = -ᶜ FUNCT_3.one := by
  have h1 : divides a FUNCT_3.one := by
    rcases h with h | h
    · exact h
    · exact (lm3 ha one_isInteger).mpr h
  exact th11 ha one_isInteger h1 (lm5 ha).2.1

/-- `INT_2:14` — `a = 1 ∨ a = -1 → a divides 1 ∧ a divides -1`. -/
theorem th14 {a : TarskiSet.{u}} (h : a = FUNCT_3.one ∨ a = -ᶜ FUNCT_3.one) :
    divides a FUNCT_3.one ∧ divides a (-ᶜ FUNCT_3.one) := by
  rcases h with rfl | rfl
  · exact ⟨(lm5 one_isInteger).2.1, (lm5 neg_one_isInteger).2.1⟩
  · exact ⟨(lm5 one_isInteger).2.2, (lm5 neg_one_isInteger).2.2⟩

/-- `INT_2:15` — `a, b are_congruent_mod c ↔ c divides (a - b)`. -/
theorem th15 {a b c : TarskiSet.{u}} (_ha : isInteger a) (_hb : isInteger b) (_hc : isInteger c) :
    INT_1.are_congruent_mod a b c ↔ divides c (a -ᶜ b) := Iff.rfl

/-- `INT_2:16` — `a divides b ↔ abs a divides abs b`. -/
theorem th16 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides a b ↔ divides (cabs a) (cabs b) := by
  rcases ABSVALUE.th1 (int_isReal ha) with hae | hae <;>
  rcases ABSVALUE.th1 (int_isReal hb) with hbe | hbe
  · rw [hae, hbe]
  · rw [hae, hbe]; exact lm3 ha hb
  · rw [hae, hbe]; exact lm4 ha hb
  · rw [hae, hbe]; exact (th10 ha hb).2.2.1

/-- `INT_2:17` — `a lcm b ∈ NAT`. -/
theorem th17 (a b : TarskiSet.{u}) : lcm a b ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp (lcm_isNatural a b)

/-- `INT_2:18` — `a divides a lcm b`. -/
theorem th18 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides a (lcm a b) := (def1 ha hb).1

/-- `INT_2:19` — `a divides c ∧ b divides c → a lcm b divides c`. -/
theorem th19 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (h1 : divides a c) (h2 : divides b c) : divides (lcm a b) c :=
  (def1 ha hb).2.2 c hc h1 h2

/-- `INT_2:20` — `a gcd b ∈ NAT`. -/
theorem th20 (a b : TarskiSet.{u}) : gcd a b ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp (gcd_isNatural a b)

/-- `INT_2:21` — `a gcd b divides a`. -/
theorem th21 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    divides (gcd a b) a := (def2 ha hb).1

/-- `INT_2:22` — `c divides a ∧ c divides b → c divides a gcd b`. -/
theorem th22 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (h1 : divides c a) (h2 : divides c b) : divides c (gcd a b) :=
  (def2 ha hb).2.2 c hc h1 h2

/-- `INT_2:def 3` — `a, b are_relative_prime ↔ a gcd b = 1`. -/
def are_relative_prime (a b : TarskiSet.{u}) : Prop :=
  gcd a b = FUNCT_3.one

theorem def3 (a b : TarskiSet.{u}) :
    are_relative_prime a b ↔ gcd a b = FUNCT_3.one := Iff.rfl

theorem are_relative_prime_symm {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b)
    (h : are_relative_prime a b) : are_relative_prime b a := by
  unfold are_relative_prime at *; rw [gcd_comm hb ha]; exact h

/-- `INT_2:23` — if `a ≠ 0 ∨ b ≠ 0`, `∃ a1 b1 ∈ INT, a = (a gcd b) * a1 ∧ b = (a gcd b) * b1 ∧ a1, b1 are_relative_prime`. -/
theorem th23 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b)
    (hne : a ≠ ∅ ∨ b ≠ ∅) :
    ∃ a1 b1 : TarskiSet.{u}, isInteger a1 ∧ isInteger b1 ∧
      a = gcd a b *ᶜ a1 ∧ b = gcd a b *ᶜ b1 ∧ are_relative_prime a1 b1 := by
  have hd_nat := gcd_isNatural a b
  have hd_int := nat_isInteger hd_nat
  have hd0 : gcd a b ≠ ∅ := fun h0 => by
    have ⟨ha0, hb0⟩ := (th5 ha hb).mpr h0
    rcases hne with h | h
    · exact h ha0
    · exact h hb0
  obtain ⟨a1, ha1, ha_eq⟩ := (def2 ha hb).1
  obtain ⟨b1, hb1, hb_eq⟩ := (def2 ha hb).2.1
  refine ⟨a1, b1, ha1, hb1, ha_eq, hb_eq, ?_⟩
  obtain ⟨x, y, hx, hy, hbez⟩ := gcd_bezout ha hb
  -- d = x*(d*a1) + y*(d*b1) = d*(x*a1 + y*b1), cancel d ≠ 0 → 1 = x*a1 + y*b1
  have h1 : gcd a b *ᶜ ((x *ᶜ a1) +ᶜ (y *ᶜ b1)) = gcd a b *ᶜ FUNCT_3.one := by
    rw [mul_one (int_isComplex hd_int),
        XCMPLX_1.th8 (int_isComplex hd_int) (int_isComplex (INT_1.mul_isInteger hx ha1))
                     (int_isComplex (INT_1.mul_isInteger hy hb1))]
    have hxa : gcd a b *ᶜ (x *ᶜ a1) = x *ᶜ a := by
      rw [XCMPLX_1.th4 (int_isComplex hd_int) (int_isComplex hx) (int_isComplex ha1),
          XCMPLX_0.mul_comm (int_isComplex hd_int) (int_isComplex hx),
          ← XCMPLX_1.th4 (int_isComplex hx) (int_isComplex hd_int) (int_isComplex ha1), ← ha_eq]
    have hyb : gcd a b *ᶜ (y *ᶜ b1) = y *ᶜ b := by
      rw [XCMPLX_1.th4 (int_isComplex hd_int) (int_isComplex hy) (int_isComplex hb1),
          XCMPLX_0.mul_comm (int_isComplex hd_int) (int_isComplex hy),
          ← XCMPLX_1.th4 (int_isComplex hy) (int_isComplex hd_int) (int_isComplex hb1), ← hb_eq]
    rw [hxa, hyb, ← hbez]
  have h1' : ((x *ᶜ a1) +ᶜ (y *ᶜ b1)) *ᶜ gcd a b = FUNCT_3.one *ᶜ gcd a b := by
    rw [XCMPLX_0.mul_comm (int_isComplex (INT_1.add_isInteger (INT_1.mul_isInteger hx ha1) (INT_1.mul_isInteger hy hb1))) (int_isComplex hd_int),
        XCMPLX_0.mul_comm one_isComplex (int_isComplex hd_int)]
    exact h1
  have hbez1 : (x *ᶜ a1) +ᶜ (y *ᶜ b1) = FUNCT_3.one :=
    XCMPLX_1.th5 (int_isComplex (INT_1.add_isInteger (INT_1.mul_isInteger hx ha1) (INT_1.mul_isInteger hy hb1)))
                 one_isComplex (int_isComplex hd_int) hd0 h1'
  apply gcd_uniq ha1 hb1 one_isNatural (lm5 ha1).2.1 (lm5 hb1).2.1
  intro m hm hma hmb
  rw [← hbez1]
  have hm1 : divides m (x *ᶜ a1) := by
    rw [XCMPLX_0.mul_comm (int_isComplex hx) (int_isComplex ha1)]; exact th2 hm ha1 hx hma
  have hm2 : divides m (y *ᶜ b1) := by
    rw [XCMPLX_0.mul_comm (int_isComplex hy) (int_isComplex hb1)]; exact th2 hm hb1 hy hmb
  exact divides_add hm (INT_1.mul_isInteger hx ha1) (INT_1.mul_isInteger hy hb1) hm1 hm2

/-- `INT_2:24` — `a, b are_relative_prime → (c*a gcd c*b) = abs c` (and all 4 commutations). -/
theorem th24 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (hrp : are_relative_prime a b) :
    gcd (c *ᶜ a) (c *ᶜ b) = cabs c ∧
    gcd (c *ᶜ a) (b *ᶜ c) = cabs c ∧
    gcd (a *ᶜ c) (c *ᶜ b) = cabs c ∧
    gcd (a *ᶜ c) (b *ᶜ c) = cabs c := by
  have hmain : gcd (c *ᶜ a) (c *ᶜ b) = cabs c := by
    obtain ⟨x, y, hx, hy, hbez⟩ := gcd_bezout ha hb
    rw [hrp] at hbez
    have hca : divides (cabs c) (c *ᶜ a) := by
      have hdc : divides (cabs c) c := (th16 (abs_isInteger hc) hc).mpr (by
        rw [COMPLEX1.cabs_projective (int_isComplex hc)]; exact INT_1.divides_refl (abs_isInteger hc))
      exact th2 (abs_isInteger hc) hc ha hdc
    have hcb : divides (cabs c) (c *ᶜ b) := by
      have hdc : divides (cabs c) c := (th16 (abs_isInteger hc) hc).mpr (by
        rw [COMPLEX1.cabs_projective (int_isComplex hc)]; exact INT_1.divides_refl (abs_isInteger hc))
      exact th2 (abs_isInteger hc) hc hb hdc
    apply gcd_uniq (INT_1.mul_isInteger hc ha) (INT_1.mul_isInteger hc hb) (abs_isNatural hc) hca hcb
    intro m hm hm1 hm2
    have hmc : divides m c := by
      have hlin : c = (x *ᶜ (c *ᶜ a)) +ᶜ (y *ᶜ (c *ᶜ b)) := by
        have h1 : x *ᶜ (c *ᶜ a) = c *ᶜ (x *ᶜ a) := by
          rw [XCMPLX_1.th4 (int_isComplex hx) (int_isComplex hc) (int_isComplex ha),
              XCMPLX_0.mul_comm (int_isComplex hx) (int_isComplex hc),
              ← XCMPLX_1.th4 (int_isComplex hc) (int_isComplex hx) (int_isComplex ha)]
        have h2 : y *ᶜ (c *ᶜ b) = c *ᶜ (y *ᶜ b) := by
          rw [XCMPLX_1.th4 (int_isComplex hy) (int_isComplex hc) (int_isComplex hb),
              XCMPLX_0.mul_comm (int_isComplex hy) (int_isComplex hc),
              ← XCMPLX_1.th4 (int_isComplex hc) (int_isComplex hy) (int_isComplex hb)]
        rw [h1, h2, ← XCMPLX_1.th8 (int_isComplex hc) (int_isComplex (INT_1.mul_isInteger hx ha))
                                   (int_isComplex (INT_1.mul_isInteger hy hb)),
            ← hbez, mul_one (int_isComplex hc)]
      rw [hlin]
      have h1' : divides m (x *ᶜ (c *ᶜ a)) := by
        rw [XCMPLX_0.mul_comm (int_isComplex hx) (int_isComplex (INT_1.mul_isInteger hc ha))]
        exact th2 hm (INT_1.mul_isInteger hc ha) hx hm1
      have h2' : divides m (y *ᶜ (c *ᶜ b)) := by
        rw [XCMPLX_0.mul_comm (int_isComplex hy) (int_isComplex (INT_1.mul_isInteger hc hb))]
        exact th2 hm (INT_1.mul_isInteger hc hb) hy hm2
      exact divides_add hm (INT_1.mul_isInteger hx (INT_1.mul_isInteger hc ha))
                           (INT_1.mul_isInteger hy (INT_1.mul_isInteger hc hb)) h1' h2'
    rcases ABSVALUE.th1 (int_isReal hc) with h | h
    · rw [h]; exact hmc
    · rw [h]; exact (lm3 hm hc).mp hmc
  refine ⟨hmain, ?_, ?_, ?_⟩
  · rw [XCMPLX_0.mul_comm (int_isComplex hb) (int_isComplex hc)]; exact hmain
  · rw [XCMPLX_0.mul_comm (int_isComplex ha) (int_isComplex hc)]; exact hmain
  · rw [XCMPLX_0.mul_comm (int_isComplex ha) (int_isComplex hc),
        XCMPLX_0.mul_comm (int_isComplex hb) (int_isComplex hc)]; exact hmain

/-- `INT_2:25` — Euclid's lemma: `c divides a * b ∧ a, c are_relative_prime → c divides b`. -/
theorem th25 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (hd : divides c (a *ᶜ b)) (hrp : are_relative_prime a c) : divides c b := by
  obtain ⟨x, y, hx, hy, hbez⟩ := gcd_bezout ha hc
  rw [hrp] at hbez
  have hb_eq : b = (x *ᶜ (a *ᶜ b)) +ᶜ (c *ᶜ (y *ᶜ b)) := by
    have h1 : x *ᶜ (a *ᶜ b) = (x *ᶜ a) *ᶜ b :=
      XCMPLX_1.th4 (int_isComplex hx) (int_isComplex ha) (int_isComplex hb)
    have h2 : c *ᶜ (y *ᶜ b) = (y *ᶜ c) *ᶜ b := by
      rw [XCMPLX_1.th4 (int_isComplex hc) (int_isComplex hy) (int_isComplex hb),
          XCMPLX_0.mul_comm (int_isComplex hc) (int_isComplex hy)]
    rw [h1, h2,
        XCMPLX_0.mul_comm (int_isComplex (INT_1.mul_isInteger hx ha)) (int_isComplex hb),
        XCMPLX_0.mul_comm (int_isComplex (INT_1.mul_isInteger hy hc)) (int_isComplex hb),
        ← XCMPLX_1.th8 (int_isComplex hb) (int_isComplex (INT_1.mul_isInteger hx ha))
                       (int_isComplex (INT_1.mul_isInteger hy hc)),
        ← hbez, mul_one (int_isComplex hb)]
  rw [hb_eq]
  have h1 : divides c (x *ᶜ (a *ᶜ b)) := by
    rw [XCMPLX_0.mul_comm (int_isComplex hx) (int_isComplex (INT_1.mul_isInteger ha hb))]
    exact th2 hc (INT_1.mul_isInteger ha hb) hx hd
  have h2 : divides c (c *ᶜ (y *ᶜ b)) :=
    ⟨y *ᶜ b, INT_1.mul_isInteger hy hb, rfl⟩
  exact divides_add hc (INT_1.mul_isInteger hx (INT_1.mul_isInteger ha hb))
                       (INT_1.mul_isInteger hc (INT_1.mul_isInteger hy hb)) h1 h2

/-- `INT_2:26` — `a, c are_relative_prime ∧ b, c are_relative_prime → a * b, c are_relative_prime`. -/
theorem th26 {a b c : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) (hc : isInteger c)
    (h1 : are_relative_prime a c) (h2 : are_relative_prime b c) :
    are_relative_prime (a *ᶜ b) c := by
  apply gcd_uniq (INT_1.mul_isInteger ha hb) hc one_isNatural
    (lm5 (INT_1.mul_isInteger ha hb)).2.1 (lm5 hc).2.1
  intro m hm hmab hmc
  have hmac : are_relative_prime a m := by
    apply gcd_uniq ha hm one_isNatural (lm5 ha).2.1 (lm5 hm).2.1
    intro k hk hka hkm
    have hkc : divides k c := lm2 hk hm hc hkm hmc
    have hk1 : divides k (gcd a c) := (def2 ha hc).2.2 k hk hka hkc
    rwa [h1] at hk1
  have hmb : divides m b := th25 ha hb hm hmab hmac
  have hm1 : divides m (gcd b c) := (def2 hb hc).2.2 m hm hmb hmc
  rwa [h2] at hm1

/-! ## Prime numbers (`Def4`, `Th27`–`Th34`, registrations) -/

/-- `INT_2:def 4` — `p is prime`. -/
def isPrime (p : TarskiSet.{u}) : Prop :=
  (FUNCT_3.one : TarskiSet.{u}) <ᵉ p ∧
  ∀ n : TarskiSet.{u}, isNatural n → divides n p → n = FUNCT_3.one ∨ n = p

theorem def4 (p : TarskiSet.{u}) :
    isPrime p ↔ ((FUNCT_3.one : TarskiSet.{u}) <ᵉ p ∧
      ∀ n : TarskiSet.{u}, isNatural n → divides n p → n = FUNCT_3.one ∨ n = p) := Iff.rfl

/-- `INT_2:27` — `0 < b ∧ a divides b → a ≤ b`. -/
theorem th27 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hd : divides a b) : a ≤ᵉ b := by
  have hb_nat : isNatural b := isNatural_of_int_nonneg hb hb0.1
  have hab : divides (cabs a) b := by
    have h := (th16 ha hb).mp hd
    rwa [COMPLEX1.th43 (int_isReal hb) hb0.1] at h
  have hle : cabs a ≤ᵉ b := lm9 (abs_isNatural ha) hb_nat hb0 hab
  exact XXREAL_0.th2 (XREAL_0.real_isExtReal (int_isReal ha))
                     (XREAL_0.real_isExtReal (COMPLEX1.cabs_isReal a))
                     (XREAL_0.real_isExtReal (int_isReal hb))
                     (COMPLEX1.th76 (int_isReal ha)).2 hle

/-- Helper: `1 < 2`. -/
private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  have h2eq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
    have h1 := one_isReal
    have h1p : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
    have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp one_isNatural
    rw [XCMPLX_0.add_real h1 h1, ARYTM_0.add_pos_pos h1p h1p,
        ARYTM_2.lm47 (ARYTM_2.lm5 _ h1w) (ARYTM_2.lm5 _ h1w), ← ARYTM_2.lm45 h1w h1w]
    have h1s : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := NUMBERS.lm2
    have hstep := ORDINAL2.th28 (ORDINAL1.natural_isOrdinal one_isNatural)
                                (ORDINAL1.natural_isOrdinal zero_isNatural)
    rw [ORDINAL2.th27 (ORDINAL1.natural_isOrdinal one_isNatural), ← h1s] at hstep
    exact hstep.symm
  rw [h2eq]
  exact XREAL_1.th29 one_isReal one_isReal zero_lt_one

/-- `INT_2:28` — `2 is prime`. -/
theorem th28 : isPrime (XCMPLX_1.two : TarskiSet.{u}) := by
  refine ⟨one_lt_two, fun n hn hnd => ?_⟩
  have h2pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
    ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal one_isReal)
                  (XREAL_0.real_isExtReal (nat_isReal two_isNatural)) zero_lt_one.1 one_lt_two.1,
     fun h0 => zero_lt_one.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal)
                                           (XREAL_0.real_isExtReal one_isReal) zero_lt_one.1 (h0 ▸ one_lt_two.1))⟩
  have hle : n ≤ᵉ XCMPLX_1.two := lm9 hn two_isNatural h2pos hnd
  have h2c : (XCMPLX_1.two : TarskiSet.{u}) = CARD_1.num2 := by
    change ORDINAL1.succ FUNCT_3.one = ORDINAL1.succ (ORDINAL1.succ ∅)
    rw [← NUMBERS.lm2]
  rw [h2c] at hle
  rcases NAT_1.th26 hn hle with rfl | rfl | rfl
  · have h20 := (th3 (nat_isInteger two_isNatural)).mp hnd
    exact False.elim (h2pos.2 h20.symm)
  · left; exact NUMBERS.lm2.symm
  · right; exact h2c.symm

/-- `INT_2:29` — `¬ (4 is prime)`. -/
theorem th29 : ¬ isPrime (XCMPLX_1.four : TarskiSet.{u}) := by
  intro hp
  have h4eq : (XCMPLX_1.four : TarskiSet.{u}) = XCMPLX_1.two *ᶜ XCMPLX_1.two := by
    have hsq := SQUARE_1.th20
    have h4pos : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_1.four := NAT_1.th2 four_isNatural
    have hdef := (SQUARE_1.def2 (nat_isReal four_isNatural) h4pos).2
    rw [hsq] at hdef
    exact hdef.symm
  have h2div4 : divides XCMPLX_1.two XCMPLX_1.four :=
    ⟨XCMPLX_1.two, nat_isInteger two_isNatural, h4eq⟩
  rcases hp.2 XCMPLX_1.two two_isNatural h2div4 with h21 | h24
  · exact one_lt_two.2 h21.symm
  · have h2ne0 : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := by
      intro h0; have hmem : (FUNCT_3.one : TarskiSet.{u}) ∈ XCMPLX_1.two := ORDINAL1.th6 FUNCT_3.one
      rw [h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
    have h12 : FUNCT_3.one *ᶜ (XCMPLX_1.two : TarskiSet.{u}) = XCMPLX_1.two *ᶜ XCMPLX_1.two :=
      (one_mul (nat_isComplex two_isNatural)).trans (h24.trans h4eq)
    exact one_lt_two.2 (XCMPLX_1.th5 one_isComplex (nat_isComplex two_isNatural) (nat_isComplex two_isNatural) h2ne0 h12)

/-- Registration: existence of a prime natural number (`2`). -/
theorem exists_prime : ∃ p : TarskiSet.{u}, isNatural p ∧ isPrime p :=
  ⟨XCMPLX_1.two, two_isNatural, th28⟩

/-- Registration: existence of a non-zero non-prime natural number (`1`). -/
theorem exists_nonzero_nonprime : ∃ n : TarskiSet.{u}, isNatural n ∧ n ≠ ∅ ∧ ¬ isPrime n :=
  ⟨FUNCT_3.one, one_isNatural, zero_ne_one.symm, fun hp => hp.1.2 rfl⟩

/-- `INT_2:30` — `p is prime ∧ q is prime → p, q are_relative_prime ∨ p = q`. -/
theorem th30 {p q : TarskiSet.{u}} (hp_nat : isNatural p) (hq_nat : isNatural q)
    (hp : isPrime p) (hq : isPrime q) :
    are_relative_prime p q ∨ p = q := by
  have hd_nat := gcd_isNatural p q
  have hdp : divides (gcd p q) p := (def2 (nat_isInteger hp_nat) (nat_isInteger hq_nat)).1
  have hdq : divides (gcd p q) q := (def2 (nat_isInteger hp_nat) (nat_isInteger hq_nat)).2.1
  rcases hp.2 (gcd p q) hd_nat hdp with h1 | hp_eq
  · exact Or.inl h1
  · rw [hp_eq] at hdq
    rcases hq.2 p hp_nat hdq with hp1 | hpq
    · exact False.elim (hp.1.2 hp1.symm)
    · exact Or.inr hpq

/-- `INT_2:31` — `l ≥ 2 → ∃ p ∈ NAT, p is prime ∧ p divides l`. -/
theorem th31 {l : TarskiSet.{u}} (hl : isNatural l) (hl2 : (XCMPLX_1.two : TarskiSet.{u}) ≤ᵉ l) :
    ∃ p : TarskiSet.{u}, p ∈ NUMBERS.NAT ∧ isPrime p ∧ divides p l := by
  let P : TarskiSet.{u} → Prop := fun k => (FUNCT_3.one : TarskiSet.{u}) <ᵉ k ∧ divides k l
  have hl1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ l :=
    ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal one_isReal) (XREAL_0.real_isExtReal (nat_isReal two_isNatural))
                  (XREAL_0.real_isExtReal (nat_isReal hl)) one_lt_two.1 hl2,
     fun h => one_lt_two.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal)
                                         (XREAL_0.real_isExtReal (nat_isReal two_isNatural)) one_lt_two.1 (h ▸ hl2))⟩
  have hex : ∃ k : TarskiSet.{u}, isNatural k ∧ P k :=
    ⟨l, hl, hl1, INT_1.divides_refl (nat_isInteger hl)⟩
  obtain ⟨p, hp_nat, ⟨hp1, hpl⟩, hp_min⟩ := NAT_1.sch_Min P hex
  refine ⟨p, (ORDINAL1.def12 _).mp hp_nat, ⟨hp1, fun n hn hnp => ?_⟩, hpl⟩
  have hp_pos : (∅ : TarskiSet.{u}) <ᵉ p :=
    ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal one_isReal)
                  (XREAL_0.real_isExtReal (nat_isReal hp_nat)) zero_lt_one.1 hp1.1,
     fun h => zero_lt_one.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal)
                                          (XREAL_0.real_isExtReal one_isReal) zero_lt_one.1 (h ▸ hp1.1))⟩
  have hnp_le : n ≤ᵉ p := lm9 hn hp_nat hp_pos hnp
  by_cases hn0 : n = ∅
  · subst hn0
    have hp0 := (th3 (nat_isInteger hp_nat)).mp hnp
    exact False.elim (hp_pos.2 hp0.symm)
  · by_cases hn1 : n = FUNCT_3.one
    · exact Or.inl hn1
    · right
      have hn_gt1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ n := by
        rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal one_isReal) (XREAL_0.real_isExtReal (nat_isReal hn)) with h | h
        · exact ⟨h, fun heq => hn1 heq.symm⟩
        · have h1c : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := NUMBERS.lm2
          rw [h1c] at h
          rcases NAT_1.th25 hn h with rfl | h1eq
          · exact False.elim (hn0 rfl)
          · exact False.elim (hn1 (h1eq.trans h1c.symm))
      have hnl : divides n l := lm2 (nat_isInteger hn) (nat_isInteger hp_nat) (nat_isInteger hl) hnp hpl
      have hpn_le : p ≤ᵉ n := hp_min n hn ⟨hn_gt1, hnl⟩
      exact XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hn)) (XREAL_0.real_isExtReal (nat_isReal hp_nat)) hnp_le hpn_le

/-- `INT_2:32` — for `i ≥ 0, j ≥ 0`, `abs i mod abs j = i mod j ∧ abs i div abs j = i div j`. -/
theorem th32 {i j : TarskiSet.{u}} (hi : isInteger i) (hj : isInteger j)
    (hi0 : (∅ : TarskiSet.{u}) ≤ᵉ i) (hj0 : (∅ : TarskiSet.{u}) ≤ᵉ j) :
    INT_1.intMod (cabs i) (cabs j) = INT_1.intMod i j ∧
    INT_1.intDiv (cabs i) (cabs j) = INT_1.intDiv i j := by
  rw [COMPLEX1.th43 (int_isReal hi) hi0, COMPLEX1.th43 (int_isReal hj) hj0]
  exact ⟨rfl, rfl⟩

/-- `INT_2:33` — `a lcm b = abs a lcm abs b`. -/
theorem th33 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    lcm a b = lcm (cabs a) (cabs b) := by
  have hd := def1 (abs_isInteger ha) (abs_isInteger hb)
  have hL_int := nat_isInteger (lcm_isNatural (cabs a) (cabs b))
  have hda : divides a (lcm (cabs a) (cabs b)) :=
    (th16 ha hL_int).mpr (by rw [COMPLEX1.th43 (int_isReal hL_int) (NAT_1.th2 (lcm_isNatural (cabs a) (cabs b)))]; exact hd.1)
  have hdb : divides b (lcm (cabs a) (cabs b)) :=
    (th16 hb hL_int).mpr (by rw [COMPLEX1.th43 (int_isReal hL_int) (NAT_1.th2 (lcm_isNatural (cabs a) (cabs b)))]; exact hd.2.1)
  refine lcm_uniq ha hb (lcm_isNatural (cabs a) (cabs b)) hda hdb (fun m hm hma hmb => ?_)
  have hma' : divides (cabs a) m := by
    rcases ABSVALUE.th1 (int_isReal ha) with h | h <;> rw [h]
    · exact hma
    · exact (lm4 ha hm).mp hma
  have hmb' : divides (cabs b) m := by
    rcases ABSVALUE.th1 (int_isReal hb) with h | h <;> rw [h]
    · exact hmb
    · exact (lm4 hb hm).mp hmb
  exact hd.2.2 m hm hma' hmb'

/-- `INT_2:34` — `a gcd b = abs a gcd abs b`. -/
theorem th34 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    gcd a b = gcd (cabs a) (cabs b) := by
  have hd := def2 (abs_isInteger ha) (abs_isInteger hb)
  have hD_int := nat_isInteger (gcd_isNatural (cabs a) (cabs b))
  have hda : divides (gcd (cabs a) (cabs b)) a := by
    have h1 := hd.1
    rcases ABSVALUE.th1 (int_isReal ha) with h | h
    · exact Eq.subst (motive := fun t => divides (gcd (cabs a) (cabs b)) t) h h1
    · exact (lm3 hD_int ha).mpr (Eq.subst (motive := fun t => divides (gcd (cabs a) (cabs b)) t) h h1)
  have hdb : divides (gcd (cabs a) (cabs b)) b := by
    have h1 := hd.2.1
    rcases ABSVALUE.th1 (int_isReal hb) with h | h
    · exact Eq.subst (motive := fun t => divides (gcd (cabs a) (cabs b)) t) h h1
    · exact (lm3 hD_int hb).mpr (Eq.subst (motive := fun t => divides (gcd (cabs a) (cabs b)) t) h h1)
  refine gcd_uniq ha hb (gcd_isNatural (cabs a) (cabs b)) hda hdb (fun m hm hma hmb => ?_)
  have hma' : divides m (cabs a) := by
    rcases ABSVALUE.th1 (int_isReal ha) with h | h <;> rw [h]
    · exact hma
    · exact (lm3 hm ha).mp hma
  have hmb' : divides m (cabs b) := by
    rcases ABSVALUE.th1 (int_isReal hb) with h | h <;> rw [h]
    · exact hmb
    · exact (lm3 hm hb).mp hmb
  exact hd.2.2 m hm hma' hmb'

end INT_2
