/-
Copyright (c) 2026 Catskills Research. All rights reserved.
Released under the GNU General Public License, version 3, as described in the file LICENSE.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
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
public import MizarCCL.INT_2

/-!
# NAT_D — Divisibility of Natural Numbers

Lean 4 translation of `vendor/mml/nat_d.miz` (index 64 of 368).

Translates all 70 theorems (`th1`–`th70`, 0 canceled), all 5 redefinitions
(`def1`–`def5`: `k div l`, `k mod l`, `k divides l`, `k lcm n`, `k gcd n`)
and type redefinitions (`k div l`, `k mod l`, `k lcm n`, `k gcd n`, `i -' j`
as elements of `NAT`), both local lemmas (`lm1`–`lm2`), and both schemes
(`sch_Euklides`, `sch_INDI`).
-/

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace NAT_D

open XCMPLX_0 (isComplex)
open XREAL_0 (isReal)
open ORDINAL1 (isNatural)
open INT_1 (isInteger divides intDiv intMod are_congruent_mod)
open INT_2 (lcm gcd)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infixl:65 " -' " => XREAL_0.subPlus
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

private theorem zero_isInteger : isInteger (∅ : TarskiSet.{u}) := nat_isInteger zero_isNatural
private theorem one_isInteger : isInteger (FUNCT_3.one : TarskiSet.{u}) := nat_isInteger one_isNatural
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

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp one_isNatural
  have h1p : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real one_isReal one_isReal, ARYTM_0.add_pos_pos h1p h1p,
      ARYTM_2.lm47 (ARYTM_2.lm5 _ h1w) (ARYTM_2.lm5 _ h1w), ← ARYTM_2.lm45 h1w h1w]
  have h1s : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := NUMBERS.lm2
  have hstep := ORDINAL2.th28 (ORDINAL1.natural_isOrdinal one_isNatural)
                              (ORDINAL1.natural_isOrdinal zero_isNatural)
  rw [ORDINAL2.th27 (ORDINAL1.natural_isOrdinal one_isNatural), ← h1s] at hstep
  exact hstep.symm

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one

private theorem add_zero {a : TarskiSet.{u}} (ha : isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add {a : TarskiSet.{u}} (ha : isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha, add_zero ha]

private theorem neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]

private theorem sub_zero {a : TarskiSet.{u}} (ha : isComplex a) : a -ᶜ ∅ = a := by
  change a +ᶜ (-ᶜ ∅) = a; rw [neg_zero, add_zero ha]

private theorem sub_self {a : TarskiSet.{u}} (ha : isComplex a) : a -ᶜ a = ∅ :=
  XCMPLX_0.def6 ha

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

private theorem isNatural_of_int_nonneg {a : TarskiSet.{u}} (ha : isInteger a)
    (h0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : isNatural a :=
  (ORDINAL1.def12 _).mpr (INT_1.th3 ha h0)

private theorem le_trans {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h1 h2

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc h1 h2.1,
   fun heq => h2.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h2.1 (heq ▸ h1))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc h1.1 h2,
   fun heq => h1.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) h1.1 (heq ▸ h2))⟩

private theorem lt_trans {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le ha hb hc h1 h2.1

private theorem add_lt_add_right {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h : a <ᵉ b) : (a +ᶜ c) <ᵉ (b +ᶜ c) :=
  ⟨(XREAL_1.th6 ha hb hc).mp h.1, fun heq => h.2 (XCMPLX_1.th2 (XCMPLX_0.real_isComplex ha) (XCMPLX_0.real_isComplex hb) (XCMPLX_0.real_isComplex hc) heq)⟩

private theorem nat_add_one_le_of_lt {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (h : i <ᵉ j) : (i +ᶜ FUNCT_3.one) ≤ᵉ j := by
  obtain ⟨d, _, hd, h1d⟩ := INT_1.th51 (nat_isInteger hi) (nat_isInteger hj) h
  rw [hd] at h1d
  have h2 := (XREAL_1.th6 one_isReal (XREAL_0.sub_isReal (nat_isReal hj) (nat_isReal hi)) (nat_isReal hi)).mp h1d
  rw [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex one_isReal) (XCMPLX_0.real_isComplex (nat_isReal hi)),
      ← XCMPLX_1.th27 (XCMPLX_0.real_isComplex (nat_isReal hj)) (XCMPLX_0.real_isComplex (nat_isReal hi))] at h2
  exact h2

private theorem sub_lt_sub_right {a b c : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) (hc : isReal c)
    (h : a <ᵉ b) : (a -ᶜ c) <ᵉ (b -ᶜ c) :=
  add_lt_add_right ha hb (XREAL_0.neg_isReal hc) h

private theorem nat_pos_of_ne_zero {n : TarskiSet.{u}} (hn : isNatural n) (h0 : n ≠ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ n :=
  ⟨NAT_1.th2 hn, fun h => h0 h.symm⟩

/-! ## Natural division and remainder (`Lm1`–`Lm2`, `Def1`–`Def2`, `Th1`–`Th2`) -/

/-- `NAT_D:Lm1` — for naturals `k, l`, `k div l` is a natural number. -/
theorem lm1 {k l : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) :
    isNatural (intDiv k l) := by
  have hq := INT_1.intDiv_isInteger k l
  have h0 : (∅ : TarskiSet.{u}) ≤ᵉ intDiv k l := by
    by_cases hl0 : l = ∅
    · rw [hl0, INT_1.th48 (nat_isInteger hk)]
      exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
    · have hlpos := nat_pos_of_ne_zero hl hl0
      have hdiv0 : (∅ : TarskiSet.{u}) ≤ᵉ (k /ᶜ l) :=
        XREAL_1.th136 (nat_isReal hk) (nat_isReal hl) (NAT_1.th2 hk) hlpos.1
      have hfl := INT_1.th54 zero_isInteger (XREAL_0.div_isReal (nat_isReal hk) (nat_isReal hl)) hdiv0
      exact hfl
  exact isNatural_of_int_nonneg hq h0

/-- `NAT_D:Lm2` — for naturals `k, l`, `k mod l` is a natural number. -/
theorem lm2 {k l : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) :
    isNatural (intMod k l) :=
  isNatural_of_int_nonneg (INT_1.intMod_isInteger (nat_isInteger hk) (nat_isInteger hl))
    (INT_1.th57 (nat_isInteger hk) (nat_isInteger hl) (NAT_1.th2 hl))

/-- Redefinition: `k div l ∈ NAT` and `k mod l ∈ NAT`. -/
theorem intDiv_mem_NAT {k l : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) :
    intDiv k l ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp (lm1 hk hl)

theorem intMod_mem_NAT {k l : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) :
    intMod k l ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp (lm2 hk hl)

/-- `NAT_D:def 1` — characterization of `k div l` on natural numbers. -/
theorem def1 {k l r : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) (hr : isNatural r) :
    r = intDiv k l ↔ (∃ t : TarskiSet.{u}, isNatural t ∧ k = (l *ᶜ r) +ᶜ t ∧ t <ᵉ l) ∨ (r = ∅ ∧ l = ∅) := by
  by_cases hl0 : l = ∅
  · subst hl0
    rw [INT_1.th48 (nat_isInteger hk)]
    constructor
    · intro h; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨t, ht, _, hlt⟩ | ⟨h, _⟩)
      · exact False.elim (hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal ht))
                                              (XREAL_0.real_isExtReal zero_isReal) hlt.1 (NAT_1.th2 ht)))
      · exact h
  · have hlpos := nat_pos_of_ne_zero hl hl0
    have hdiv := INT_1.th59 (nat_isInteger hk) (nat_isInteger hl) hl0
    rw [XCMPLX_0.mul_comm (int_isComplex (INT_1.intDiv_isInteger k l)) (nat_isComplex hl)] at hdiv
    have hlt := INT_1.th58 (nat_isInteger hk) (nat_isInteger hl) hlpos
    constructor
    · rintro rfl
      exact Or.inl ⟨intMod k l, lm2 hk hl, hdiv, hlt⟩
    · rintro (⟨t, ht, hkt, htlt⟩ | ⟨_, h0⟩)
      · exact (NAT_1.th18 hl hr ht (lm1 hk hl) (lm2 hk hl) hkt htlt hdiv hlt).1
      · exact False.elim (hl0 h0)

/-- `NAT_D:def 2` — characterization of `k mod l` on natural numbers. -/
theorem def2 {k l r : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) (hr : isNatural r) :
    r = intMod k l ↔ (∃ t : TarskiSet.{u}, isNatural t ∧ k = (l *ᶜ t) +ᶜ r ∧ r <ᵉ l) ∨ (r = ∅ ∧ l = ∅) := by
  by_cases hl0 : l = ∅
  · subst hl0
    rw [INT_1.def10_zero k]
    constructor
    · intro h; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨_, _, _, hlt⟩ | ⟨h, _⟩)
      · exact False.elim (hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hr))
                                              (XREAL_0.real_isExtReal zero_isReal) hlt.1 (NAT_1.th2 hr)))
      · exact h
  · have hlpos := nat_pos_of_ne_zero hl hl0
    have hdiv := INT_1.th59 (nat_isInteger hk) (nat_isInteger hl) hl0
    rw [XCMPLX_0.mul_comm (int_isComplex (INT_1.intDiv_isInteger k l)) (nat_isComplex hl)] at hdiv
    have hlt := INT_1.th58 (nat_isInteger hk) (nat_isInteger hl) hlpos
    constructor
    · rintro rfl
      exact Or.inl ⟨intDiv k l, lm1 hk hl, hdiv, hlt⟩
    · rintro (⟨t, ht, hkt, hrlt⟩ | ⟨_, h0⟩)
      · exact (NAT_1.th18 hl ht hr (lm1 hk hl) (lm2 hk hl) hkt hrlt hdiv hlt).2
      · exact False.elim (hl0 h0)

/-- `NAT_D:1` — `0 < i → j mod i < i`. -/
theorem th1 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hi0 : (∅ : TarskiSet.{u}) <ᵉ i) :
    intMod j i <ᵉ i :=
  INT_1.th58 (nat_isInteger hj) (nat_isInteger hi) hi0

/-- `NAT_D:2` — `0 < i → j = i * (j div i) + (j mod i)`. -/
theorem th2 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hi0 : (∅ : TarskiSet.{u}) <ᵉ i) :
    j = (i *ᶜ intDiv j i) +ᶜ intMod j i := by
  have h := INT_1.th59 (nat_isInteger hj) (nat_isInteger hi) hi0.2.symm
  rwa [XCMPLX_0.mul_comm (int_isComplex (INT_1.intDiv_isInteger j i)) (nat_isComplex hi)] at h

/-! ## Divisibility, `lcm`, `gcd` on naturals (`Def3`–`Def5`, `Th3`–`Th11`, `sch_Euklides`) -/

/-- `NAT_D:def 3` — `k divides l ↔ ∃ t : Nat, l = k * t`. -/
theorem def3 {k l : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) :
    divides k l ↔ ∃ t : TarskiSet.{u}, isNatural t ∧ l = k *ᶜ t :=
  INT_2.lm7 hk hl

/-- `NAT_D:3` — `j divides i ↔ i = j * (i div j)`. -/
theorem th3 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) :
    divides j i ↔ i = j *ᶜ intDiv i j := by
  constructor
  · intro hd
    by_cases hj0 : j = ∅
    · subst hj0
      have hi0 := (INT_2.th3 (nat_isInteger hi)).mp hd
      rw [hi0, zero_mul (nat_isComplex (lm1 zero_isNatural zero_isNatural))]
    · obtain ⟨t, ht, hit⟩ := (def3 hj hi).mp hd
      have hqt : t = intDiv i j := (def1 hi hj ht).mpr (Or.inl ⟨∅, zero_isNatural,
        by rw [add_zero (nat_isComplex (NAT_1.mul_isNatural hj ht))]; exact hit, nat_pos_of_ne_zero hj hj0⟩)
      rw [← hqt]; exact hit
  · intro h; exact ⟨intDiv i j, nat_isInteger (lm1 hi hj), h⟩

/-- `NAT_D:4` — transitivity of `divides` on naturals. -/
theorem th4 {i j h : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hh : isNatural h)
    (h1 : divides i j) (h2 : divides j h) : divides i h :=
  INT_2.th9 (nat_isInteger hi) (nat_isInteger hj) (nat_isInteger hh) h1 h2

/-- `NAT_D:5` — antisymmetry of `divides` on naturals. -/
theorem th5 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (h1 : divides i j) (h2 : divides j i) : i = j :=
  INT_2.lm8 hi hj h1 h2

/-- `NAT_D:6` — `i divides 0 ∧ 1 divides i`. -/
theorem th6 {i : TarskiSet.{u}} (hi : isNatural i) :
    divides i ∅ ∧ divides FUNCT_3.one i :=
  ⟨(INT_2.th12 (nat_isInteger hi)).1, (INT_2.th12 (nat_isInteger hi)).2.1⟩

/-- `NAT_D:7` — `0 < j ∧ i divides j → i ≤ j`. -/
theorem th7 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (hj0 : (∅ : TarskiSet.{u}) <ᵉ j) (hd : divides i j) : i ≤ᵉ j :=
  INT_2.lm9 hi hj hj0 hd

/-- `NAT_D:8` — `i divides j ∧ i divides h → i divides j + h`. -/
theorem th8 {i j h : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hh : isNatural h)
    (h1 : divides i j) (h2 : divides i h) : divides i (j +ᶜ h) :=
  INT_2.divides_add (nat_isInteger hi) (nat_isInteger hj) (nat_isInteger hh) h1 h2

/-- `NAT_D:9` — `i divides j → i divides j * h`. -/
theorem th9 {i j h : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hh : isNatural h)
    (h1 : divides i j) : divides i (j *ᶜ h) :=
  INT_2.th2 (nat_isInteger hi) (nat_isInteger hj) (nat_isInteger hh) h1

/-- `NAT_D:10` — `i divides j ∧ i divides j + h → i divides h`. -/
theorem th10 {i j h : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hh : isNatural h)
    (h1 : divides i j) (h2 : divides i (j +ᶜ h)) : divides i h :=
  INT_2.th1 (nat_isInteger hi) (nat_isInteger hj) (nat_isInteger hh) h1 h2

/-- `NAT_D:11` — `i divides j ∧ i divides h → i divides j mod h`. -/
theorem th11 {i j h : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hh : isNatural h)
    (h1 : divides i j) (h2 : divides i h) : divides i (intMod j h) :=
  INT_2.lm6 (nat_isInteger hi) (nat_isInteger hj) (nat_isInteger hh) h1 h2

/-- `NAT_D:def 4` — `lcm` characterization on naturals. -/
theorem def4 {k n r : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hr : isNatural r) :
    r = lcm k n ↔ (divides k r ∧ divides n r ∧
      ∀ m : TarskiSet.{u}, isNatural m → divides k m → divides n m → divides r m) := by
  constructor
  · rintro rfl
    have h := INT_2.def1 (nat_isInteger hk) (nat_isInteger hn)
    exact ⟨h.1, h.2.1, fun m hm => h.2.2 m (nat_isInteger hm)⟩
  · rintro ⟨h1, h2, h3⟩
    have h := INT_2.def1 (nat_isInteger hk) (nat_isInteger hn)
    exact th5 hr (INT_2.lcm_isNatural k n)
      (h3 (lcm k n) (INT_2.lcm_isNatural k n) h.1 h.2.1)
      (h.2.2 r (nat_isInteger hr) h1 h2)

/-- Redefinition: `k lcm n ∈ NAT` and `k gcd n ∈ NAT`. -/
theorem lcm_mem_NAT (k n : TarskiSet.{u}) : lcm k n ∈ NUMBERS.NAT := INT_2.th17 k n
theorem gcd_mem_NAT (k n : TarskiSet.{u}) : gcd k n ∈ NUMBERS.NAT := INT_2.th20 k n

/-- `NAT_D:def 5` — `gcd` characterization on naturals. -/
theorem def5 {k n r : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hr : isNatural r) :
    r = gcd k n ↔ (divides r k ∧ divides r n ∧
      ∀ m : TarskiSet.{u}, isNatural m → divides m k → divides m n → divides m r) := by
  constructor
  · rintro rfl
    have h := INT_2.def2 (nat_isInteger hk) (nat_isInteger hn)
    exact ⟨h.1, h.2.1, fun m hm => h.2.2 m (nat_isInteger hm)⟩
  · rintro ⟨h1, h2, h3⟩
    have h := INT_2.def2 (nat_isInteger hk) (nat_isInteger hn)
    exact th5 hr (INT_2.gcd_isNatural k n)
      (h.2.2 r (nat_isInteger hr) h1 h2)
      (h3 (gcd k n) (INT_2.gcd_isNatural k n) h.1 h.2.1)

/-! ## Euclidean algorithm and mod/div identities (`Th12`–`Th33`, `sch_Euklides`, `sch_INDI`) -/

/-- `NAT_D:12` — `n mod 2 = 0 ∨ n mod 2 = 1`. -/
theorem th12 {n : TarskiSet.{u}} (hn : isNatural n) :
    intMod n XCMPLX_1.two = ∅ ∨ intMod n XCMPLX_1.two = FUNCT_3.one := by
  have h2pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
    lt_trans zero_isReal one_isReal (nat_isReal two_isNatural) zero_lt_one one_lt_two
  exact NAT_1.th23 (lm2 hn two_isNatural) (th1 two_isNatural hn h2pos)

/-- `NAT_D:13` — `(k * n) mod k = 0`. -/
theorem th13 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) :
    intMod (k *ᶜ n) k = ∅ := by
  symm
  rw [def2 (NAT_1.mul_isNatural hk hn) hk zero_isNatural]
  by_cases hk0 : k = ∅
  · exact Or.inr ⟨rfl, hk0⟩
  · exact Or.inl ⟨n, hn, (add_zero (nat_isComplex (NAT_1.mul_isNatural hk hn))).symm, nat_pos_of_ne_zero hk hk0⟩

/-- `NAT_D:14` — `k > 1 → 1 mod k = 1`. -/
theorem th14 {k : TarskiSet.{u}} (hk : isNatural k) (hk1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ k) :
    intMod FUNCT_3.one k = FUNCT_3.one := by
  symm
  rw [def2 one_isNatural hk one_isNatural]
  exact Or.inl ⟨∅, zero_isNatural, by rw [mul_zero (nat_isComplex hk), zero_add one_isComplex], hk1⟩

/-- `NAT_D:15` — `k mod n = 0 ∧ l = k - m * n → l mod n = 0`. -/
theorem th15 {k l m n : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l)
    (hm : isNatural m) (hn : isNatural n)
    (h1 : intMod k n = ∅) (h2 : l = k -ᶜ (m *ᶜ n)) : intMod l n = ∅ := by
  by_cases hn0 : n = ∅
  · subst hn0; exact INT_1.def10_zero l
  · have hnpos := nat_pos_of_ne_zero hn hn0
    have hnk : divides n k := by
      have hdiv := th2 hn hk hnpos
      rw [h1, add_zero (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hk hn)))] at hdiv
      exact ⟨intDiv k n, nat_isInteger (lm1 hk hn), hdiv⟩
    have hnm : divides n (m *ᶜ n) := by
      rw [XCMPLX_0.mul_comm (nat_isComplex hm) (nat_isComplex hn)]
      exact th9 hn hn hm (INT_1.divides_refl (nat_isInteger hn))
    have hnl : divides n l := by
      rw [h2]; exact INT_2.divides_sub (nat_isInteger hn) (nat_isInteger hk)
        (nat_isInteger (NAT_1.mul_isNatural hm hn)) hnk hnm
    obtain ⟨t, ht, rfl⟩ := (def3 hn hl).mp hnl
    exact th13 hn ht

/-- `NAT_D:16` — `n ≠ 0 ∧ k mod n = 0 ∧ l < n → (k + l) mod n = l`. -/
theorem th16 {k l n : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) (hn : isNatural n)
    (hn0 : n ≠ ∅) (h1 : intMod k n = ∅) (h2 : l <ᵉ n) :
    intMod (k +ᶜ l) n = l := by
  have hnpos := nat_pos_of_ne_zero hn hn0
  have hk_eq := th2 hn hk hnpos
  rw [h1, add_zero (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hk hn)))] at hk_eq
  symm
  rw [def2 (NAT_1.add_isNatural hk hl) hn hl]
  exact Or.inl ⟨intDiv k n, lm1 hk hn, by rw [← hk_eq], h2⟩

/-- `NAT_D:17` — `k mod n = 0 → (k + l) mod n = l mod n`. -/
theorem th17 {k l n : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) (hn : isNatural n)
    (h1 : intMod k n = ∅) : intMod (k +ᶜ l) n = intMod l n := by
  by_cases hn0 : n = ∅
  · subst hn0; rw [INT_1.def10_zero, INT_1.def10_zero]
  · have hnpos := nat_pos_of_ne_zero hn hn0
    have hk_eq := th2 hn hk hnpos
    rw [h1, add_zero (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hk hn)))] at hk_eq
    have hl_eq := th2 hn hl hnpos
    symm
    rw [def2 (NAT_1.add_isNatural hk hl) hn (lm2 hl hn)]
    refine Or.inl ⟨intDiv k n +ᶜ intDiv l n, NAT_1.add_isNatural (lm1 hk hn) (lm1 hl hn), ?_, th1 hn hl hnpos⟩
    rw [XCMPLX_1.th8 (nat_isComplex hn) (nat_isComplex (lm1 hk hn)) (nat_isComplex (lm1 hl hn)),
        ← hk_eq, ← XCMPLX_1.th1 (nat_isComplex hk) (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hl hn))) (nat_isComplex (lm2 hl hn)),
        ← hl_eq]

/-- `NAT_D:18` — `k ≠ 0 → (k * n) div k = n`. -/
theorem th18 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hk0 : k ≠ ∅) :
    intDiv (k *ᶜ n) k = n := by
  symm
  rw [def1 (NAT_1.mul_isNatural hk hn) hk hn]
  exact Or.inl ⟨∅, zero_isNatural, (add_zero (nat_isComplex (NAT_1.mul_isNatural hk hn))).symm, nat_pos_of_ne_zero hk hk0⟩

/-- `NAT_D:19` — `k mod n = 0 → (k + l) div n = (k div n) + (l div n)`. -/
theorem th19 {k l n : TarskiSet.{u}} (hk : isNatural k) (hl : isNatural l) (hn : isNatural n)
    (h1 : intMod k n = ∅) : intDiv (k +ᶜ l) n = intDiv k n +ᶜ intDiv l n := by
  by_cases hn0 : n = ∅
  · subst hn0
    rw [INT_1.th48 (nat_isInteger (NAT_1.add_isNatural hk hl)),
        INT_1.th48 (nat_isInteger hk), INT_1.th48 (nat_isInteger hl), add_zero zero_isComplex]
  · have hnpos := nat_pos_of_ne_zero hn hn0
    have hk_eq := th2 hn hk hnpos
    rw [h1, add_zero (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hk hn)))] at hk_eq
    have hl_eq := th2 hn hl hnpos
    symm
    rw [def1 (NAT_1.add_isNatural hk hl) hn (NAT_1.add_isNatural (lm1 hk hn) (lm1 hl hn))]
    refine Or.inl ⟨intMod l n, lm2 hl hn, ?_, th1 hn hl hnpos⟩
    rw [XCMPLX_1.th8 (nat_isComplex hn) (nat_isComplex (lm1 hk hn)) (nat_isComplex (lm1 hl hn)),
        ← hk_eq, ← XCMPLX_1.th1 (nat_isComplex hk) (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hl hn))) (nat_isComplex (lm2 hl hn)),
        ← hl_eq]

/-- `NAT_D:20` — `k ≠ 0 → (m * k) div k = m`. -/
theorem th20 {m k : TarskiSet.{u}} (hm : isNatural m) (hk : isNatural k) (hk0 : k ≠ ∅) :
    intDiv (m *ᶜ k) k = m := by
  rw [XCMPLX_0.mul_comm (nat_isComplex hm) (nat_isComplex hk)]
  exact th18 hk hm hk0

/-- `NAT_D:21` — `m mod n = (n * k + m) mod n`. -/
theorem th21 {m n k : TarskiSet.{u}} (hm : isNatural m) (hn : isNatural n) (hk : isNatural k) :
    intMod m n = intMod ((n *ᶜ k) +ᶜ m) n :=
  (th17 (NAT_1.mul_isNatural hn hk) hm hn (th13 hn hk)).symm

/-- `NAT_D:22` — `(p + s) mod n = ((p mod n) + s) mod n`. -/
theorem th22 {p s n : TarskiSet.{u}} (hp : isNatural p) (hs : isNatural s) (hn : isNatural n) :
    intMod (p +ᶜ s) n = intMod (intMod p n +ᶜ s) n := by
  by_cases hn0 : n = ∅
  · subst hn0; rw [INT_1.def10_zero, INT_1.def10_zero]
  · have hnpos := nat_pos_of_ne_zero hn hn0
    have hp_eq := th2 hn hp hnpos
    have heq : p +ᶜ s = (n *ᶜ intDiv p n) +ᶜ (intMod p n +ᶜ s) := by
      calc p +ᶜ s = ((n *ᶜ intDiv p n) +ᶜ intMod p n) +ᶜ s := congrArg (fun t => t +ᶜ s) hp_eq
        _ = (n *ᶜ intDiv p n) +ᶜ (intMod p n +ᶜ s) :=
            (XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hn (lm1 hp hn))) (nat_isComplex (lm2 hp hn)) (nat_isComplex hs)).symm
    rw [heq]
    exact (th21 (NAT_1.add_isNatural (lm2 hp hn) hs) hn (lm1 hp hn)).symm

/-- `NAT_D:23` — `(p + s) mod n = (p + (s mod n)) mod n`. -/
theorem th23 {p s n : TarskiSet.{u}} (hp : isNatural p) (hs : isNatural s) (hn : isNatural n) :
    intMod (p +ᶜ s) n = intMod (p +ᶜ intMod s n) n := by
  rw [XCMPLX_0.add_comm (nat_isComplex hp) (nat_isComplex hs), th22 hs hp hn,
      XCMPLX_0.add_comm (nat_isComplex (lm2 hs hn)) (nat_isComplex hp)]

/-- `NAT_D:24` — `k < n → k mod n = k`. -/
theorem th24 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (h : k <ᵉ n) :
    intMod k n = k := by
  symm
  rw [def2 hk hn hk]
  exact Or.inl ⟨∅, zero_isNatural, by rw [mul_zero (nat_isComplex hn), zero_add (nat_isComplex hk)], h⟩

/-- `NAT_D:25` — `n mod n = 0`. -/
theorem th25 {n : TarskiSet.{u}} (hn : isNatural n) :
    intMod n n = ∅ := by
  have h := th13 hn one_isNatural
  rwa [mul_one (nat_isComplex hn)] at h

/-- `NAT_D:26` — `0 = 0 mod n`. -/
theorem th26 {n : TarskiSet.{u}} (hn : isNatural n) :
    (∅ : TarskiSet.{u}) = intMod ∅ n := by
  have h := th13 hn zero_isNatural
  rw [mul_zero (nat_isComplex hn)] at h
  exact h.symm

/-- `NAT_D:27` — `i < j → i div j = 0`. -/
theorem th27 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (h : i <ᵉ j) :
    intDiv i j = ∅ := by
  symm
  rw [def1 hi hj zero_isNatural]
  exact Or.inl ⟨i, hi, by rw [mul_zero (nat_isComplex hj), zero_add (nat_isComplex hi)], h⟩

/-- `NAT_D:30` — for integers `i ≥ 0, j > 0`, `i gcd j = j gcd (i mod j)`. -/
theorem th30 {i j : TarskiSet.{u}} (hi : isInteger i) (hj : isInteger j)
    (_hi0 : (∅ : TarskiSet.{u}) ≤ᵉ i) (hj0 : (∅ : TarskiSet.{u}) <ᵉ j) :
    gcd i j = gcd j (intMod i j) := by
  have hr_int := INT_1.intMod_isInteger hi hj
  have hd := INT_2.def2 hj hr_int
  have hdiv := INT_1.th59 hi hj hj0.2.symm
  have hq := INT_1.intDiv_isInteger i j
  apply INT_2.gcd_uniq hi hj (INT_2.gcd_isNatural j (intMod i j))
  · have h1 : divides (gcd j (intMod i j)) (intDiv i j *ᶜ j) := by
      rw [XCMPLX_0.mul_comm (int_isComplex hq) (int_isComplex hj)]
      exact INT_2.th2 (nat_isInteger (INT_2.gcd_isNatural j (intMod i j))) hj hq hd.1
    have h2 := INT_2.divides_add (nat_isInteger (INT_2.gcd_isNatural j (intMod i j)))
      (INT_1.mul_isInteger hq hj) hr_int h1 hd.2.1
    exact Eq.subst (motive := fun t => divides (gcd j (intMod i j)) t) hdiv.symm h2
  · exact hd.1
  · intro m hm hmi hmj
    exact hd.2.2 m hm hmj (INT_2.lm6 hm hi hj hmi hmj)

/-- `NAT_D:28` — for naturals `n, m` with `m > 0`, `n gcd m = m gcd (n mod m)`. -/
theorem th28 {n m : TarskiSet.{u}} (hn : isNatural n) (hm : isNatural m) (hm0 : (∅ : TarskiSet.{u}) <ᵉ m) :
    gcd n m = gcd m (intMod n m) :=
  th30 (nat_isInteger hn) (nat_isInteger hm) (NAT_1.th2 hn) hm0

/-- `NAT_D:sch Euklides` — Euclidean algorithm termination scheme. -/
theorem sch_Euklides (Q : TarskiSet.{u} → TarskiSet.{u}) {a b : TarskiSet.{u}}
    (ha : isNatural a) (hb : isNatural b)
    (hQ : ∀ n : TarskiSet.{u}, isNatural n → isNatural (Q n))
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (_hba : b <ᵉ a)
    (hQ0 : Q ∅ = a) (hQ1 : Q FUNCT_3.one = b)
    (hstep : ∀ n : TarskiSet.{u}, isNatural n → Q (n +ᶜ XCMPLX_1.two) = intMod (Q n) (Q (n +ᶜ FUNCT_3.one))) :
    ∃ n : TarskiSet.{u}, n ∈ NUMBERS.NAT ∧ Q n = gcd a b ∧ Q (n +ᶜ FUNCT_3.one) = ∅ := by
  -- Step 1: gcd(Q(k), Q(k+1)) = gcd(a, b) for all k ∈ NAT, whenever Q(k+1) > 0 up to k
  -- Step 2: By well-ordering on { Q(k) | k ∈ NAT }, there is a least k with Q(k+1) = 0
  have hzero_exists : ∃ k : TarskiSet.{u}, isNatural k ∧ Q k = ∅ := by
    let P : TarskiSet.{u} → Prop := fun v => ∃ k : TarskiSet.{u}, isNatural k ∧ Q k = v
    obtain ⟨v, hv_nat, ⟨k, hk, hQk⟩, hv_min⟩ := NAT_1.sch_Min P ⟨a, ha, ∅, zero_isNatural, hQ0⟩
    by_cases hv0 : v = ∅
    · exact ⟨k, hk, hQk.trans hv0⟩
    · -- Q(k) = v > 0; check Q(k+1)
      have hvpos := nat_pos_of_ne_zero hv_nat hv0
      by_cases h1 : Q (k +ᶜ FUNCT_3.one) = ∅
      · exact ⟨k +ᶜ FUNCT_3.one, NAT_1.add_isNatural hk one_isNatural, h1⟩
      · have hq1_nat := hQ (k +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hk one_isNatural)
        have hq1_pos := nat_pos_of_ne_zero hq1_nat h1
        have hq2_eq : Q (k +ᶜ XCMPLX_1.two) = intMod (Q k) (Q (k +ᶜ FUNCT_3.one)) := hstep k hk
        have hq2_lt : Q (k +ᶜ XCMPLX_1.two) <ᵉ Q (k +ᶜ FUNCT_3.one) := by
          rw [hq2_eq]; exact th1 hq1_nat (hQ k hk) hq1_pos
        -- Also Q(k+1) >= v, so if Q(k+1) = v then Q(k+2) < v, contradiction;
        -- if Q(k+1) > v, then Q(k) mod Q(k+1) = Q(k) = v; wait: Q(k+2) = v < Q(k+1) so Q(k+3) = Q(k+1) mod v < v!
        have hv_le1 : v ≤ᵉ Q (k +ᶜ FUNCT_3.one) :=
          hv_min (Q (k +ᶜ FUNCT_3.one)) hq1_nat ⟨k +ᶜ FUNCT_3.one, NAT_1.add_isNatural hk one_isNatural, rfl⟩
        by_cases heq1 : Q (k +ᶜ FUNCT_3.one) = v
        · rw [heq1] at hq2_lt
          have hle2 := hv_min (Q (k +ᶜ XCMPLX_1.two)) (hQ _ (NAT_1.add_isNatural hk two_isNatural))
            ⟨k +ᶜ XCMPLX_1.two, NAT_1.add_isNatural hk two_isNatural, rfl⟩
          exact False.elim (hq2_lt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal (hQ _ (NAT_1.add_isNatural hk two_isNatural))))
                                                   (XREAL_0.real_isExtReal (nat_isReal hv_nat)) hq2_lt.1 hle2))
        · have hv_lt1 : v <ᵉ Q (k +ᶜ FUNCT_3.one) := ⟨hv_le1, fun h => heq1 h.symm⟩
          have hq2_v : Q (k +ᶜ XCMPLX_1.two) = v := by
            rw [hq2_eq, hQk]; exact th24 hv_nat hq1_nat hv_lt1
          have hk3_eq : (k +ᶜ FUNCT_3.one) +ᶜ XCMPLX_1.two = (k +ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one := by
            rw [← XCMPLX_1.th1 (nat_isComplex hk) one_isComplex (nat_isComplex two_isNatural),
                ← XCMPLX_1.th1 (nat_isComplex hk) (nat_isComplex two_isNatural) one_isComplex,
                XCMPLX_0.add_comm one_isComplex (nat_isComplex two_isNatural)]
          have hk11 : (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = k +ᶜ XCMPLX_1.two := by
            rw [← XCMPLX_1.th1 (nat_isComplex hk) one_isComplex one_isComplex, ← two_eq_one_add_one]
          have hq3_eq : Q ((k +ᶜ FUNCT_3.one) +ᶜ XCMPLX_1.two) = intMod (Q (k +ᶜ FUNCT_3.one)) v := by
            rw [hstep (k +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hk one_isNatural), hk11, hq2_v]
          have hq3_lt : Q ((k +ᶜ FUNCT_3.one) +ᶜ XCMPLX_1.two) <ᵉ v := by
            rw [hq3_eq]; exact th1 hv_nat hq1_nat hvpos
          have hle3 := hv_min _ (hQ _ (NAT_1.add_isNatural (NAT_1.add_isNatural hk one_isNatural) two_isNatural))
            ⟨(k +ᶜ FUNCT_3.one) +ᶜ XCMPLX_1.two, NAT_1.add_isNatural (NAT_1.add_isNatural hk one_isNatural) two_isNatural, rfl⟩
          exact False.elim (hq3_lt.2 (XXREAL_0.th1
            (XREAL_0.real_isExtReal (nat_isReal (hQ _ (NAT_1.add_isNatural (NAT_1.add_isNatural hk one_isNatural) two_isNatural))))
            (XREAL_0.real_isExtReal (nat_isReal hv_nat)) hq3_lt.1 hle3))
  obtain ⟨m, hm_nat, hQm0, hm_min⟩ := NAT_1.sch_Min (fun k => Q k = ∅) hzero_exists
  have hm_ne0 : m ≠ ∅ := by
    intro h0; subst h0; rw [hQ0] at hQm0
    have hapos := lt_trans zero_isReal (nat_isReal hb) (nat_isReal ha) hb0 _hba
    exact hapos.2 hQm0.symm
  have hm_ge1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := by
    have h0lt := nat_pos_of_ne_zero hm_nat hm_ne0
    have h := (NAT_1.th13 zero_isNatural hm_nat).mp
    exact (NAT_1.th14 hm_nat) |> fun _ => by
      rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal one_isReal) (XREAL_0.real_isExtReal (nat_isReal hm_nat)) with h1 | h1
      · exact h1
      · have h1c : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := NUMBERS.lm2
        rw [h1c] at h1
        rcases NAT_1.th25 hm_nat h1 with rfl | h1eq
        · exact False.elim (hm_ne0 rfl)
        · rw [h1eq, ← h1c]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal)
  let n := m -ᶜ FUNCT_3.one
  have hn_nat : isNatural n := (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNatural hm_nat hm_ge1)
  have hnm : n +ᶜ FUNCT_3.one = m := (XCMPLX_1.th27 (nat_isComplex hm_nat) one_isComplex).symm
  -- Prove by induction on k ≤ n that gcd(Q k, Q (k+1)) = gcd a b
  have hinv : ∀ k : TarskiSet.{u}, isNatural k → k ≤ᵉ n → gcd (Q k) (Q (k +ᶜ FUNCT_3.one)) = gcd a b := by
    intro k hk
    have hind := NAT_1.sch_NatInd (fun j => j ≤ᵉ n → gcd (Q j) (Q (j +ᶜ FUNCT_3.one)) = gcd a b)
      (fun _ => by rw [zero_add one_isComplex, hQ0, hQ1])
      (fun j hj ih hj1_le => by
        have hj_le : j ≤ᵉ n := le_trans (nat_isReal hj) (nat_isReal (NAT_1.add_isNatural hj one_isNatural))
          (nat_isReal hn_nat) (NAT_1.th11 hj one_isNatural) hj1_le
        have hj1_lt_m : j +ᶜ FUNCT_3.one <ᵉ m := by
          have h1 : j +ᶜ FUNCT_3.one ≤ᵉ n := hj1_le
          have h2 : n <ᵉ m := by rw [← hnm]; exact XREAL_1.th29 one_isReal (nat_isReal hn_nat) zero_lt_one
          exact lt_of_le_of_lt (nat_isReal (NAT_1.add_isNatural hj one_isNatural)) (nat_isReal hn_nat) (nat_isReal hm_nat) h1 h2
        have hqj1_ne0 : Q (j +ᶜ FUNCT_3.one) ≠ ∅ := fun h0 =>
          hj1_lt_m.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hj one_isNatural)))
                                   (XREAL_0.real_isExtReal (nat_isReal hm_nat)) hj1_lt_m.1
                                   (hm_min (j +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hj one_isNatural) h0))
        have hj11 : (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = j +ᶜ XCMPLX_1.two := by
          rw [← XCMPLX_1.th1 (nat_isComplex hj) one_isComplex one_isComplex, ← two_eq_one_add_one]
        rw [hj11, hstep j hj, ← th28 (hQ j hj) (hQ _ (NAT_1.add_isNatural hj one_isNatural))
              (nat_pos_of_ne_zero (hQ _ (NAT_1.add_isNatural hj one_isNatural)) hqj1_ne0)]
        exact ih hj_le)
      k hk
    exact hind
  have hgcd_n := hinv n hn_nat (XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hn_nat)))
  rw [hnm, hQm0] at hgcd_n
  have hgcd_zero : gcd (Q n) ∅ = Q n := by
    apply INT_2.gcd_uniq (nat_isInteger (hQ n hn_nat)) zero_isInteger (hQ n hn_nat)
      (INT_1.divides_refl (nat_isInteger (hQ n hn_nat))) (INT_2.lm5 (nat_isInteger (hQ n hn_nat))).1
      (fun m _ hm1 _ => hm1)
  rw [hgcd_zero] at hgcd_n
  exact ⟨n, (ORDINAL1.def12 _).mp hn_nat, hgcd_n, hnm.symm ▸ hQm0⟩

/-- `NAT_D:sch INDI` — stride-`k` induction scheme on `NAT`. -/
theorem sch_INDI {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n)
    (P : TarskiSet.{u} → Prop)
    (h0 : P ∅) (hk0 : (∅ : TarskiSet.{u}) <ᵉ k)
    (hstep : ∀ i j : TarskiSet.{u}, isNatural i → isNatural j →
      P (k *ᶜ i) → j ≠ ∅ → j ≤ᵉ k → P ((k *ᶜ i) +ᶜ j)) : P n := by
  have hmult : ∀ i : TarskiSet.{u}, isNatural i → P (k *ᶜ i) :=
    NAT_1.sch_NatInd (fun i => P (k *ᶜ i))
      (by rw [mul_zero (nat_isComplex hk)]; exact h0)
      (fun i hi ih => by
        have heq : k *ᶜ (i +ᶜ FUNCT_3.one) = (k *ᶜ i) +ᶜ k := by
          rw [XCMPLX_1.th8 (nat_isComplex hk) (nat_isComplex hi) one_isComplex, mul_one (nat_isComplex hk)]
        rw [heq]
        exact hstep i k hi hk ih hk0.2.symm (XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hk))))
  have hdiv := th2 hk hn hk0
  have hq := lm1 hn hk
  have hr := lm2 hn hk
  by_cases hr0 : intMod n k = ∅
  · rw [hdiv, hr0, add_zero (nat_isComplex (NAT_1.mul_isNatural hk hq))]
    exact hmult (intDiv n k) hq
  · rw [hdiv]
    exact hstep (intDiv n k) (intMod n k) hq hr (hmult (intDiv n k) hq) hr0 (th1 hk hn hk0).1

/-- `NAT_D:29` — `i * j = (i lcm j) * (i gcd j)`. -/
theorem th29 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) :
    i *ᶜ j = lcm i j *ᶜ gcd i j := by
  by_cases hij0 : i = ∅ ∨ j = ∅
  · have hl0 := (INT_2.th4 (nat_isInteger hi) (nat_isInteger hj)).mp hij0
    rw [hl0, zero_mul (nat_isComplex (INT_2.gcd_isNatural i j))]
    rcases hij0 with rfl | rfl
    · exact zero_mul (nat_isComplex hj)
    · exact mul_zero (nat_isComplex hi)
  · have hi0 : i ≠ ∅ := fun h => hij0 (Or.inl h)
    have hj0 : j ≠ ∅ := fun h => hij0 (Or.inr h)
    obtain ⟨i1, j1, hi1, hj1, hi_eq, hj_eq, hrp⟩ :=
      INT_2.th23 (nat_isInteger hi) (nat_isInteger hj) (Or.inl hi0)
    have hd_nat := INT_2.gcd_isNatural i j
    have hd_int := nat_isInteger hd_nat
    have hd0 : gcd i j ≠ ∅ := fun h0 => hi0 ((INT_2.th5 (nat_isInteger hi) (nat_isInteger hj)).mpr h0).1
    have hd_pos := nat_pos_of_ne_zero hd_nat hd0
    -- i1, j1 are positive naturals
    have hi1_nat : isNatural i1 := by
      have hge : (∅ : TarskiSet.{u}) ≤ᵉ i1 := by
        rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal (int_isReal hi1)) with h | h
        · exact h
        · by_cases h0 : i1 = ∅
          · subst h0; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
          · have hlt := XREAL_1.th132 (nat_isReal hd_nat) (int_isReal hi1) hd_pos ⟨h, h0⟩
            rw [← hi_eq] at hlt
            exact False.elim (hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hi))
                                                  (XREAL_0.real_isExtReal zero_isReal) hlt.1 (NAT_1.th2 hi)))
      exact isNatural_of_int_nonneg hi1 hge
    have hj1_nat : isNatural j1 := by
      have hge : (∅ : TarskiSet.{u}) ≤ᵉ j1 := by
        rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal zero_isReal) (XREAL_0.real_isExtReal (int_isReal hj1)) with h | h
        · exact h
        · by_cases h0 : j1 = ∅
          · subst h0; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
          · have hlt := XREAL_1.th132 (nat_isReal hd_nat) (int_isReal hj1) hd_pos ⟨h, h0⟩
            rw [← hj_eq] at hlt
            exact False.elim (hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal hj))
                                                  (XREAL_0.real_isExtReal zero_isReal) hlt.1 (NAT_1.th2 hj)))
      exact isNatural_of_int_nonneg hj1 hge
    -- Show lcm i j = (gcd i j) * i1 * j1
    have hlcm_eq : lcm i j = (gcd i j *ᶜ i1) *ᶜ j1 := by
      apply INT_2.lcm_uniq (nat_isInteger hi) (nat_isInteger hj)
        (NAT_1.mul_isNatural (NAT_1.mul_isNatural hd_nat hi1_nat) hj1_nat)
      · rw [← hi_eq]; exact ⟨j1, hj1, rfl⟩
      · have hcomm : (gcd i j *ᶜ i1) *ᶜ j1 = (gcd i j *ᶜ j1) *ᶜ i1 := by
          rw [← XCMPLX_1.th4 (nat_isComplex hd_nat) (int_isComplex hi1) (int_isComplex hj1),
              XCMPLX_0.mul_comm (int_isComplex hi1) (int_isComplex hj1),
              XCMPLX_1.th4 (nat_isComplex hd_nat) (int_isComplex hj1) (int_isComplex hi1)]
        rw [hcomm, ← hj_eq]; exact ⟨i1, hi1, rfl⟩
      · intro m hm hmi hmj
        obtain ⟨u, hu, hmu⟩ := hmi
        obtain ⟨v, hv, hmv⟩ := hmj
        -- d*i1*u = m = d*j1*v → i1*u = j1*v → j1 divides i1*u → j1 divides u (since gcd(i1,j1)=1)
        have hmul_eq : (i1 *ᶜ u) *ᶜ gcd i j = (j1 *ᶜ v) *ᶜ gcd i j := by
          have h1 : (i1 *ᶜ u) *ᶜ gcd i j = i *ᶜ u := by
            rw [XCMPLX_0.mul_comm (int_isComplex (INT_1.mul_isInteger hi1 hu)) (nat_isComplex hd_nat),
                XCMPLX_1.th4 (nat_isComplex hd_nat) (int_isComplex hi1) (int_isComplex hu), ← hi_eq]
          have h2 : (j1 *ᶜ v) *ᶜ gcd i j = j *ᶜ v := by
            rw [XCMPLX_0.mul_comm (int_isComplex (INT_1.mul_isInteger hj1 hv)) (nat_isComplex hd_nat),
                XCMPLX_1.th4 (nat_isComplex hd_nat) (int_isComplex hj1) (int_isComplex hv), ← hj_eq]
          rw [h1, h2, ← hmu, ← hmv]
        have hi1u_eq : i1 *ᶜ u = j1 *ᶜ v :=
          XCMPLX_1.th5 (int_isComplex (INT_1.mul_isInteger hi1 hu))
                       (int_isComplex (INT_1.mul_isInteger hj1 hv)) (nat_isComplex hd_nat) hd0 hmul_eq
        have hj1_div_u : divides j1 u :=
          INT_2.th25 hi1 hu hj1 ⟨v, hv, hi1u_eq⟩ hrp
        obtain ⟨w, hw, rfl⟩ := hj1_div_u
        refine ⟨w, hw, ?_⟩
        exact hmu.trans ((congrArg (fun t => t *ᶜ (j1 *ᶜ w)) hi_eq).trans (XCMPLX_1.th4 (int_isComplex (INT_1.mul_isInteger hd_int hi1)) (int_isComplex hj1) (int_isComplex hw)))
    rw [hlcm_eq, ← hi_eq,
        ← XCMPLX_1.th4 (nat_isComplex hi) (int_isComplex hj1) (nat_isComplex hd_nat),
        XCMPLX_0.mul_comm (int_isComplex hj1) (nat_isComplex hd_nat), ← hj_eq]

/-- `NAT_D:31` — `i lcm i = i`. -/
theorem th31 {i : TarskiSet.{u}} (hi : isNatural i) : lcm i i = i := by
  symm
  rw [def4 hi hi hi]
  exact ⟨INT_1.divides_refl (nat_isInteger hi), INT_1.divides_refl (nat_isInteger hi), fun _ _ h _ => h⟩

/-- `NAT_D:32` — `i gcd i = i`. -/
theorem th32 {i : TarskiSet.{u}} (hi : isNatural i) : gcd i i = i := by
  symm
  rw [def5 hi hi hi]
  exact ⟨INT_1.divides_refl (nat_isInteger hi), INT_1.divides_refl (nat_isInteger hi), fun _ _ h _ => h⟩

/-- `NAT_D:33` — `i < j ∧ i ≠ 0 → ¬ isInteger (i / j)`. -/
theorem th33 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (hij : i <ᵉ j) (hi0 : i ≠ ∅) : ¬ isInteger (i /ᶜ j) := by
  intro hint
  have hipos := nat_pos_of_ne_zero hi hi0
  have hjpos := lt_trans zero_isReal (nat_isReal hi) (nat_isReal hj) hipos hij
  have hgt0 : (∅ : TarskiSet.{u}) <ᵉ (i /ᶜ j) :=
    XREAL_1.th139 (nat_isReal hi) (nat_isReal hj) hipos hjpos
  have hlt1 : (i /ᶜ j) <ᵉ FUNCT_3.one :=
    XREAL_1.th189 (nat_isReal hi) (nat_isReal hj) (NAT_1.th2 hi) hij
  have hnat : isNatural (i /ᶜ j) := isNatural_of_int_nonneg hint hgt0.1
  have h0 := NAT_1.th14 hnat hlt1
  exact hgt0.2 h0.symm


/-! ## Truncated subtraction `-'` on naturals (`Th34`–`Th59`) -/

/-- Redefinition: for naturals `i, j`, `i -' j` is a natural number (element of `NAT`). -/
theorem subPlus_isNatural {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) :
    isNatural (i -' j) := by
  unfold XREAL_0.subPlus
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ (i -ᶜ j)
  · rw [ite_eq_left h]
    exact isNatural_of_int_nonneg (INT_1.sub_isInteger (nat_isInteger hi) (nat_isInteger hj)) h
  · rw [ite_eq_right h]; exact zero_isNatural

theorem subPlus_mem_NAT {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) :
    (i -' j) ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp (subPlus_isNatural hi hj)

private theorem subPlus_eq_zero_of_le {i j : TarskiSet.{u}} (hi : isReal i) (hj : isReal j)
    (h : i ≤ᵉ j) : (i -' j) = ∅ := by
  unfold XREAL_0.subPlus
  by_cases h0 : (∅ : TarskiSet.{u}) ≤ᵉ (i -ᶜ j)
  · rw [ite_eq_left h0]
    have hle := XREAL_1.th47 hi hj h
    exact XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.sub_isReal hi hj))
                       (XREAL_0.real_isExtReal zero_isReal) hle h0
  · rw [ite_eq_right h0]

/-- `NAT_D:34` — `(i + j) -' j = i`. -/
theorem th34 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) :
    ((i +ᶜ j) -' j) = i := by
  have hle : j ≤ᵉ (i +ᶜ j) := by
    rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hj)]
    exact NAT_1.th11 hj hi
  rw [XREAL_1.th233 (nat_isReal (NAT_1.add_isNatural hi hj)) (nat_isReal hj) hle]
  exact (XCMPLX_1.th26 (nat_isComplex hi) (nat_isComplex hj)).symm

/-- `NAT_D:35` — `a -' b ≤ a`. -/
theorem th35 {a b : TarskiSet.{u}} (ha : isNatural a) (hb : isNatural b) :
    (a -' b) ≤ᵉ a := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hb)) (XREAL_0.real_isExtReal (nat_isReal ha)) with h | h
  · rw [XREAL_1.th233 (nat_isReal ha) (nat_isReal hb) h]
    exact XREAL_1.th43 (nat_isReal hb) (nat_isReal ha) (NAT_1.th2 hb)
  · rw [subPlus_eq_zero_of_le (nat_isReal ha) (nat_isReal hb) h]; exact NAT_1.th2 ha

/-- `NAT_D:36` — `n -' i = 0 → n ≤ i`. -/
theorem th36 {n i : TarskiSet.{u}} (hn : isNatural n) (hi : isNatural i)
    (h : (n -' i) = ∅) : n ≤ᵉ i := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hn)) (XREAL_0.real_isExtReal (nat_isReal hi)) with hle | hle
  · exact hle
  · rw [XREAL_1.th233 (nat_isReal hn) (nat_isReal hi) hle] at h
    have heq : n = i := XCMPLX_1.th15 (nat_isComplex hn) (nat_isComplex hi) h
    rw [heq]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hi))

/-- `NAT_D:37` — `i ≤ j → (j + k) -' i = j + k - i`. -/
theorem th37 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (hij : i ≤ᵉ j) : ((j +ᶜ k) -' i) = ((j +ᶜ k) -ᶜ i) :=
  XREAL_1.th233 (nat_isReal (NAT_1.add_isNatural hj hk)) (nat_isReal hi) (NAT_1.th12 hi hj hk hij)

/-- `NAT_D:38` — `i ≤ j → (j + k) -' i = (j -' i) + k`. -/
theorem th38 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (hij : i ≤ᵉ j) : ((j +ᶜ k) -' i) = ((j -' i) +ᶜ k) := by
  rw [th37 hi hj hk hij, XREAL_1.th233 (nat_isReal hj) (nat_isReal hi) hij]
  exact XCMPLX_1.th29 (nat_isComplex hj) (nat_isComplex hk) (nat_isComplex hi)

/-- `NAT_D:39` — `i -' i1 ≥ 1 ∨ i - i1 ≥ 1 → i -' i1 = i - i1`. -/
theorem th39 {i i1 : TarskiSet.{u}} (hi : isNatural i) (hi1 : isNatural i1)
    (h : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -' i1) ∨ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -ᶜ i1)) :
    (i -' i1) = (i -ᶜ i1) := by
  have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ (i -ᶜ i1) := by
    rcases h with h1 | h1
    · have hne0 : (i -' i1) ≠ ∅ := (lt_of_lt_of_le zero_isReal one_isReal (nat_isReal (subPlus_isNatural hi hi1)) zero_lt_one h1).2.symm
      unfold XREAL_0.subPlus at hne0
      by_cases hc : (∅ : TarskiSet.{u}) ≤ᵉ (i -ᶜ i1)
      · exact hc
      · rw [ite_eq_right hc] at hne0; exact False.elim (hne0 rfl)
    · exact le_trans zero_isReal one_isReal (XREAL_0.sub_isReal (nat_isReal hi) (nat_isReal hi1)) XREAL_0.lm8 h1
  unfold XREAL_0.subPlus; rw [ite_eq_left hge0]

/-- `NAT_D:40` — `n -' 0 = n`. -/
theorem th40 {n : TarskiSet.{u}} (hn : isNatural n) : (n -' ∅) = n := by
  rw [XREAL_1.th233 (nat_isReal hn) zero_isReal (NAT_1.th2 hn), sub_zero (nat_isComplex hn)]

/-- `NAT_D:41` — `i1 ≤ i2 → n -' i2 ≤ n -' i1`. -/
theorem th41 {n i1 i2 : TarskiSet.{u}} (hn : isNatural n) (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : i1 ≤ᵉ i2) : (n -' i2) ≤ᵉ (n -' i1) := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hi2)) (XREAL_0.real_isExtReal (nat_isReal hn)) with h2n | hn2
  · have h1n := le_trans (nat_isReal hi1) (nat_isReal hi2) (nat_isReal hn) h h2n
    rw [XREAL_1.th233 (nat_isReal hn) (nat_isReal hi2) h2n,
        XREAL_1.th233 (nat_isReal hn) (nat_isReal hi1) h1n]
    exact (XREAL_1.th10 (nat_isReal hi1) (nat_isReal hi2) (nat_isReal hn)).mp h
  · rw [subPlus_eq_zero_of_le (nat_isReal hn) (nat_isReal hi2) hn2]
    exact NAT_1.th2 (subPlus_isNatural hn hi1)

/-- `NAT_D:42` — `i1 ≤ i2 → i1 -' n ≤ i2 -' n`. -/
theorem th42 {n i1 i2 : TarskiSet.{u}} (hn : isNatural n) (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : i1 ≤ᵉ i2) : (i1 -' n) ≤ᵉ (i2 -' n) := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hn)) (XREAL_0.real_isExtReal (nat_isReal hi1)) with hn1 | h1n
  · have hn2 := le_trans (nat_isReal hn) (nat_isReal hi1) (nat_isReal hi2) hn1 h
    rw [XREAL_1.th233 (nat_isReal hi1) (nat_isReal hn) hn1,
        XREAL_1.th233 (nat_isReal hi2) (nat_isReal hn) hn2]
    exact (XREAL_1.th9 (nat_isReal hi1) (nat_isReal hi2) (nat_isReal hn)).mp h
  · rw [subPlus_eq_zero_of_le (nat_isReal hi1) (nat_isReal hn) h1n]
    exact NAT_1.th2 (subPlus_isNatural hi2 hn)

/-- `NAT_D:43` — `i -' i1 ≥ 1 ∨ i - i1 ≥ 1 → (i -' i1) + i1 = i`. -/
theorem th43 {i i1 : TarskiSet.{u}} (hi : isNatural i) (hi1 : isNatural i1)
    (h : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -' i1) ∨ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -ᶜ i1)) :
    ((i -' i1) +ᶜ i1) = i := by
  rw [th39 hi hi1 h, ← XCMPLX_1.th27 (nat_isComplex hi) (nat_isComplex hi1)]

/-- `NAT_D:44` — `i1 ≤ i2 → i1 -' 1 ≤ i2`. -/
theorem th44 {i1 i2 : TarskiSet.{u}} (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : i1 ≤ᵉ i2) : (i1 -' FUNCT_3.one) ≤ᵉ i2 :=
  le_trans (nat_isReal (subPlus_isNatural hi1 one_isNatural)) (nat_isReal hi1) (nat_isReal hi2)
    (th35 hi1 one_isNatural) h

/-- `NAT_D:45` — `i -' 2 = (i -' 1) -' 1`. -/
theorem th45 {i : TarskiSet.{u}} (hi : isNatural i) :
    (i -' XCMPLX_1.two) = ((i -' FUNCT_3.one) -' FUNCT_3.one) := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal two_isNatural)) (XREAL_0.real_isExtReal (nat_isReal hi)) with h2 | h2
  · have h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i :=
      le_trans one_isReal (nat_isReal two_isNatural) (nat_isReal hi) one_lt_two.1 h2
    have h1' : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -ᶜ FUNCT_3.one) := by
      have := (XREAL_1.th9 (nat_isReal two_isNatural) (nat_isReal hi) one_isReal).mp h2
      rw [two_eq_one_add_one, ← XCMPLX_1.th26 one_isComplex one_isComplex] at this
      exact this
    rw [XREAL_1.th233 (nat_isReal hi) (nat_isReal two_isNatural) h2,
        XREAL_1.th233 (nat_isReal hi) one_isReal h1,
        XREAL_1.th233 (XREAL_0.sub_isReal (nat_isReal hi) one_isReal) one_isReal h1',
        two_eq_one_add_one, XCMPLX_1.th36 (nat_isComplex hi) one_isComplex one_isComplex]
  · have h2c : (XCMPLX_1.two : TarskiSet.{u}) = CARD_1.num2 := by
      change ORDINAL1.succ FUNCT_3.one = ORDINAL1.succ (ORDINAL1.succ ∅); rw [← NUMBERS.lm2]
    rw [subPlus_eq_zero_of_le (nat_isReal hi) (nat_isReal two_isNatural) h2]
    rw [h2c] at h2
    rcases NAT_1.th26 hi h2 with rfl | h1eq | h2eq
    · change ∅ = (∅ -' FUNCT_3.one) -' FUNCT_3.one
      rw [subPlus_eq_zero_of_le zero_isReal one_isReal XREAL_0.lm8,
          subPlus_eq_zero_of_le zero_isReal one_isReal XREAL_0.lm8]
    · have h1 : i = FUNCT_3.one := h1eq.trans NUMBERS.lm2.symm
      rw [h1, XREAL_1.th232 one_isReal, subPlus_eq_zero_of_le zero_isReal one_isReal XREAL_0.lm8]
    · have h2' : i = XCMPLX_1.two := h2eq.trans h2c.symm
      rw [h2', XREAL_1.th233 (nat_isReal two_isNatural) one_isReal one_lt_two.1,
          two_eq_one_add_one, ← XCMPLX_1.th26 one_isComplex one_isComplex, XREAL_1.th232 one_isReal]

/-- `NAT_D:46` — `i1 + 1 ≤ i2 → i1 -' 1 < i2 ∧ i1 -' 2 < i2 ∧ i1 ≤ i2`. -/
theorem th46 {i1 i2 : TarskiSet.{u}} (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : (i1 +ᶜ FUNCT_3.one) ≤ᵉ i2) :
    (i1 -' FUNCT_3.one) <ᵉ i2 ∧ (i1 -' XCMPLX_1.two) <ᵉ i2 ∧ i1 ≤ᵉ i2 := by
  have hlt : i1 <ᵉ i2 := lt_of_lt_of_le (nat_isReal hi1) (nat_isReal (NAT_1.add_isNatural hi1 one_isNatural))
    (nat_isReal hi2) (XREAL_1.th29 one_isReal (nat_isReal hi1) zero_lt_one) h
  exact ⟨lt_of_le_of_lt (nat_isReal (subPlus_isNatural hi1 one_isNatural)) (nat_isReal hi1) (nat_isReal hi2)
           (th35 hi1 one_isNatural) hlt,
         lt_of_le_of_lt (nat_isReal (subPlus_isNatural hi1 two_isNatural)) (nat_isReal hi1) (nat_isReal hi2)
           (th35 hi1 two_isNatural) hlt,
         hlt.1⟩

/-- `NAT_D:47` — consequences of `i1 + 2 ≤ i2 ∨ i1 + 1 + 1 ≤ i2`. -/
theorem th47 {i1 i2 : TarskiSet.{u}} (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : (i1 +ᶜ XCMPLX_1.two) ≤ᵉ i2 ∨ ((i1 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) ≤ᵉ i2) :
    (i1 +ᶜ FUNCT_3.one) <ᵉ i2 ∧ ((i1 +ᶜ FUNCT_3.one) -' FUNCT_3.one) <ᵉ i2 ∧
    ((i1 +ᶜ FUNCT_3.one) -' XCMPLX_1.two) <ᵉ i2 ∧ (i1 +ᶜ FUNCT_3.one) ≤ᵉ i2 ∧
    ((i1 -' FUNCT_3.one) +ᶜ FUNCT_3.one) <ᵉ i2 ∧ (((i1 -' FUNCT_3.one) +ᶜ FUNCT_3.one) -' FUNCT_3.one) <ᵉ i2 ∧
    i1 <ᵉ i2 ∧ (i1 -' FUNCT_3.one) <ᵉ i2 ∧ (i1 -' XCMPLX_1.two) <ᵉ i2 ∧ i1 ≤ᵉ i2 := by
  have h11 : ((i1 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) ≤ᵉ i2 := by
    rcases h with h | h
    · rwa [two_eq_one_add_one, XCMPLX_1.th1 (nat_isComplex hi1) one_isComplex one_isComplex] at h
    · exact h
  have hi11 := NAT_1.add_isNatural hi1 one_isNatural
  have hlt1 : (i1 +ᶜ FUNCT_3.one) <ᵉ i2 :=
    lt_of_lt_of_le (nat_isReal hi11) (nat_isReal (NAT_1.add_isNatural hi11 one_isNatural))
      (nat_isReal hi2) (XREAL_1.th29 one_isReal (nat_isReal hi11) zero_lt_one) h11
  have hsub1_le : ((i1 -' FUNCT_3.one) +ᶜ FUNCT_3.one) ≤ᵉ (i1 +ᶜ FUNCT_3.one) :=
    (XREAL_1.th6 (nat_isReal (subPlus_isNatural hi1 one_isNatural)) (nat_isReal hi1) one_isReal).mp (th35 hi1 one_isNatural)
  have hlt_s1 : ((i1 -' FUNCT_3.one) +ᶜ FUNCT_3.one) <ᵉ i2 :=
    lt_of_le_of_lt (nat_isReal (NAT_1.add_isNatural (subPlus_isNatural hi1 one_isNatural) one_isNatural))
      (nat_isReal hi11) (nat_isReal hi2) hsub1_le hlt1
  have h46 := th46 hi1 hi2 hlt1.1
  have h46' := th46 hi11 hi2 h11
  have hlt_i1 : i1 <ᵉ i2 :=
    lt_trans (nat_isReal hi1) (nat_isReal hi11) (nat_isReal hi2)
      (XREAL_1.th29 one_isReal (nat_isReal hi1) zero_lt_one) hlt1
  refine ⟨hlt1, h46'.1, h46'.2.1, hlt1.1, hlt_s1, ?_, hlt_i1, h46.1, h46.2.1, h46.2.2⟩
  rw [th34 (subPlus_isNatural hi1 one_isNatural) one_isNatural]; exact h46.1

/-- `NAT_D:48` — consequences of `i1 ≤ i2 ∨ i1 ≤ i2 -' 1`. -/
theorem th48 {i1 i2 : TarskiSet.{u}} (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : i1 ≤ᵉ i2 ∨ i1 ≤ᵉ (i2 -' FUNCT_3.one)) :
    i1 <ᵉ (i2 +ᶜ FUNCT_3.one) ∧ i1 ≤ᵉ (i2 +ᶜ FUNCT_3.one) ∧
    i1 <ᵉ ((i2 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) ∧ i1 ≤ᵉ ((i2 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) ∧
    i1 <ᵉ (i2 +ᶜ XCMPLX_1.two) ∧ i1 ≤ᵉ (i2 +ᶜ XCMPLX_1.two) := by
  have hle : i1 ≤ᵉ i2 := by
    rcases h with h | h
    · exact h
    · exact le_trans (nat_isReal hi1) (nat_isReal (subPlus_isNatural hi2 one_isNatural)) (nat_isReal hi2)
        h (th35 hi2 one_isNatural)
  have h1 : i1 <ᵉ (i2 +ᶜ FUNCT_3.one) :=
    lt_of_le_of_lt (nat_isReal hi1) (nat_isReal hi2) (nat_isReal (NAT_1.add_isNatural hi2 one_isNatural))
      hle (XREAL_1.th29 one_isReal (nat_isReal hi2) zero_lt_one)
  have h2 : i1 <ᵉ ((i2 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) :=
    lt_trans (nat_isReal hi1) (nat_isReal (NAT_1.add_isNatural hi2 one_isNatural))
      (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural hi2 one_isNatural) one_isNatural))
      h1 (XREAL_1.th29 one_isReal (nat_isReal (NAT_1.add_isNatural hi2 one_isNatural)) zero_lt_one)
  have h2eq : (i2 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = i2 +ᶜ XCMPLX_1.two := by
    rw [← XCMPLX_1.th1 (nat_isComplex hi2) one_isComplex one_isComplex, ← two_eq_one_add_one]
  exact ⟨h1, h1.1, h2, h2.1, h2eq ▸ h2, h2eq ▸ h2.1⟩

/-- `NAT_D:49` — `i1 < i2 ∨ i1 + 1 ≤ i2 → i1 ≤ i2 -' 1`. -/
theorem th49 {i1 i2 : TarskiSet.{u}} (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : i1 <ᵉ i2 ∨ (i1 +ᶜ FUNCT_3.one) ≤ᵉ i2) :
    i1 ≤ᵉ (i2 -' FUNCT_3.one) := by
  have h1 : (i1 +ᶜ FUNCT_3.one) ≤ᵉ i2 := by
    rcases h with hlt | hle
    · exact nat_add_one_le_of_lt hi1 hi2 hlt
    · exact hle
  have hge1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i2 :=
    le_trans one_isReal (nat_isReal (NAT_1.add_isNatural hi1 one_isNatural)) (nat_isReal hi2)
      (by rw [XCMPLX_0.add_comm (nat_isComplex hi1) one_isComplex]; exact NAT_1.th11 one_isNatural hi1) h1
  rw [XREAL_1.th233 (nat_isReal hi2) one_isReal hge1]
  have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hi1 one_isNatural)) (nat_isReal hi2) one_isReal).mp h1
  rwa [← XCMPLX_1.th26 (nat_isComplex hi1) one_isComplex] at h2

/-- `NAT_D:50` — `i ≥ i1 → i ≥ i1 -' i2`. -/
theorem th50 {i i1 i2 : TarskiSet.{u}} (hi : isNatural i) (hi1 : isNatural i1) (hi2 : isNatural i2)
    (h : i1 ≤ᵉ i) : (i1 -' i2) ≤ᵉ i :=
  le_trans (nat_isReal (subPlus_isNatural hi1 hi2)) (nat_isReal hi1) (nat_isReal hi) (th35 hi1 hi2) h

/-- `NAT_D:51` — `1 ≤ i ∧ 1 ≤ i1 -' i → i1 -' i < i1`. -/
theorem th51 {i i1 : TarskiSet.{u}} (hi : isNatural i) (hi1 : isNatural i1)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (h2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i1 -' i)) :
    (i1 -' i) <ᵉ i1 := by
  rw [th39 hi1 hi (Or.inl h2)]
  have hipos := lt_of_lt_of_le zero_isReal one_isReal (nat_isReal hi) zero_lt_one h1
  exact XREAL_1.th44 (nat_isReal hi) (nat_isReal hi1) hipos

/-- `NAT_D:52` — `i -' k ≤ j → i ≤ j + k`. -/
theorem th52 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (h : (i -' k) ≤ᵉ j) : i ≤ᵉ (j +ᶜ k) := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hk)) (XREAL_0.real_isExtReal (nat_isReal hi)) with hki | hik
  · have h1 := (XREAL_1.th6 (nat_isReal (subPlus_isNatural hi hk)) (nat_isReal hj) (nat_isReal hk)).mp h
    rwa [XREAL_1.th235 (nat_isReal hi) (nat_isReal hk) hki] at h1
  · exact le_trans (nat_isReal hi) (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hj hk))
      hik (by rw [XCMPLX_0.add_comm (nat_isComplex hj) (nat_isComplex hk)]; exact NAT_1.th11 hk hj)

/-- `NAT_D:53` — `i ≤ j + k → i -' k ≤ j`. -/
theorem th53 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (h : i ≤ᵉ (j +ᶜ k)) : (i -' k) ≤ᵉ j := by
  have h1 := th42 hk hi (NAT_1.add_isNatural hj hk) h
  rwa [th34 hj hk] at h1

/-- `NAT_D:54` — `i ≤ j -' k ∧ k ≤ j → i + k ≤ j`. -/
theorem th54 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (h1 : i ≤ᵉ (j -' k)) (h2 : k ≤ᵉ j) : (i +ᶜ k) ≤ᵉ j := by
  have h3 := (XREAL_1.th6 (nat_isReal hi) (nat_isReal (subPlus_isNatural hj hk)) (nat_isReal hk)).mp h1
  rwa [XREAL_1.th235 (nat_isReal hj) (nat_isReal hk) h2] at h3

/-- `NAT_D:55` — `j + k ≤ i → k ≤ i -' j`. -/
theorem th55 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (h : (j +ᶜ k) ≤ᵉ i) : k ≤ᵉ (i -' j) := by
  have h1 := th42 hj (NAT_1.add_isNatural hj hk) hi h
  rw [XCMPLX_0.add_comm (nat_isComplex hj) (nat_isComplex hk), th34 hk hj] at h1
  exact h1

/-- `NAT_D:56` — `k ≤ i ∧ i < j → i -' k < j -' k`. -/
theorem th56 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (h1 : k ≤ᵉ i) (h2 : i <ᵉ j) : (i -' k) <ᵉ (j -' k) := by
  have hkj := le_trans (nat_isReal hk) (nat_isReal hi) (nat_isReal hj) h1 h2.1
  rw [XREAL_1.th233 (nat_isReal hi) (nat_isReal hk) h1,
      XREAL_1.th233 (nat_isReal hj) (nat_isReal hk) hkj]
  exact sub_lt_sub_right (nat_isReal hi) (nat_isReal hj) (nat_isReal hk) h2

/-- `NAT_D:57` — `i < j ∧ k < j → i -' k < j -' k`. -/
theorem th57 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k)
    (h1 : i <ᵉ j) (h2 : k <ᵉ j) : (i -' k) <ᵉ (j -' k) := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal hk)) (XREAL_0.real_isExtReal (nat_isReal hi)) with hki | hik
  · exact th56 hi hj hk hki h1
  · rw [subPlus_eq_zero_of_le (nat_isReal hi) (nat_isReal hk) hik,
        XREAL_1.th233 (nat_isReal hj) (nat_isReal hk) h2.1]
    exact XREAL_1.th50 (nat_isReal hk) (nat_isReal hj) h2

/-- `NAT_D:58` — `i ≤ j → j -' (j -' i) = i`. -/
theorem th58 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (h : i ≤ᵉ j) :
    (j -' (j -' i)) = i := by
  have hsub := th35 hj hi
  rw [XREAL_1.th233 (nat_isReal hj) (nat_isReal (subPlus_isNatural hj hi)) hsub,
      XREAL_1.th233 (nat_isReal hj) (nat_isReal hi) h,
      XCMPLX_1.th37 (nat_isComplex hj) (nat_isComplex hj) (nat_isComplex hi),
      sub_self (nat_isComplex hj), zero_add (nat_isComplex hi)]

/-- `NAT_D:59` — `n < k → (k -' (n + 1)) + 1 = k -' n`. -/
theorem th59 {n k : TarskiSet.{u}} (hn : isNatural n) (hk : isNatural k) (h : n <ᵉ k) :
    ((k -' (n +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) = (k -' n) := by
  have hn1 : (n +ᶜ FUNCT_3.one) ≤ᵉ k := nat_add_one_le_of_lt hn hk h
  rw [XREAL_1.th233 (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) hn1,
      XREAL_1.th233 (nat_isReal hk) (nat_isReal hn) h.1,
      XCMPLX_1.th36 (nat_isComplex hk) (nat_isComplex hn) one_isComplex,
      ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex (nat_isComplex hk) (nat_isComplex hn)) one_isComplex]

/-! ## Trivial finite sets, modular arithmetic, and Bézout (`Th60`–`Th70`) -/

/-- `NAT_D:60` — for a finite set `A`, `A is trivial ↔ card A < 2`. -/
theorem th60 {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A) :
    ZFMISC_1.isTrivial A ↔ CARD_1.card A <ᵉ XCMPLX_1.two := by
  have hc_nat : isNatural (CARD_1.card A) := (ORDINAL1.def12 _).mpr (CARD_1.card_finite_mem_omega hA)
  constructor
  · intro htriv
    by_cases hne : A = ∅
    · subst hne; rw [CARD_1.th27]
      exact lt_trans zero_isReal one_isReal (nat_isReal two_isNatural) zero_lt_one one_lt_two
    · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
      have hsing : A = TARSKI.singleton x := TARSKI.th1 fun y =>
        ⟨fun hy => (TARSKI.def1 _ _).mpr (htriv y x hy hx),
         fun hy => ((TARSKI.def1 _ _).mp hy) ▸ hx⟩
      rw [hsing, CARD_1.th30 x]
      have h1 : CARD_1.num1 = FUNCT_3.one := NUMBERS.lm2.symm
      rw [h1]; exact one_lt_two
  · intro hlt a b ha hb
    rcases NAT_1.th23 hc_nat hlt with h0 | h1
    · have hA0 : A = ∅ := CARD_1.th26 ((CARD_1.card_eq_iff CARD_1.empty_isCardinal).mp h0)
      subst hA0; exact False.elim ((XBOOLE_0.empty_iff a).mp ha)
    · have heq : TARSKI.are_equipotent A FUNCT_3.one :=
        (CARD_1.card_eq_iff (CARD_1.natural_isCardinal one_isNatural)).mp h1
      obtain ⟨Z, hZ1, _, hZ3⟩ := heq
      have h1s : (FUNCT_3.one : TarskiSet.{u}) = TARSKI.singleton ∅ := ORDINAL3.th15
      obtain ⟨ya, hya, hpa⟩ := hZ1 a ha
      obtain ⟨yb, hyb, hpb⟩ := hZ1 b hb
      have hya0 : ya = ∅ := (TARSKI.def1 _ _).mp (h1s ▸ hya)
      have hyb0 : yb = ∅ := (TARSKI.def1 _ _).mp (h1s ▸ hyb)
      exact (hZ3 a ya b yb hpa hpb).mpr (hya0.trans hyb0.symm)

/-- `NAT_D:61` — for integers `n, a, k`, `(n ≠ 0 → (a + n * k) div n = (a div n) + k) ∧ (a + n * k) mod n = a mod n`. -/
theorem th61 {n a k : TarskiSet.{u}} (hn : isInteger n) (ha : isInteger a) (hk : isInteger k) :
    (n ≠ ∅ → intDiv (a +ᶜ (n *ᶜ k)) n = intDiv a n +ᶜ k) ∧
    intMod (a +ᶜ (n *ᶜ k)) n = intMod a n := by
  have hdiv_eq : n ≠ ∅ → intDiv (a +ᶜ (n *ᶜ k)) n = intDiv a n +ᶜ k := by
    intro hn0
    have h1 : (a +ᶜ (n *ᶜ k)) /ᶜ n = (a /ᶜ n) +ᶜ k := by
      rw [← XCMPLX_1.th62 (int_isComplex ha) (int_isComplex (INT_1.mul_isInteger hn hk)) (int_isComplex hn),
          XCMPLX_0.mul_comm (int_isComplex hn) (int_isComplex hk),
          ← XCMPLX_1.th89 (int_isComplex hk) (int_isComplex hn) hn0]
    unfold intDiv
    rw [h1]
    exact (INT_1.th28 (XREAL_0.div_isReal (int_isReal ha) (int_isReal hn)) hk).symm
  refine ⟨hdiv_eq, ?_⟩
  by_cases hn0 : n = ∅
  · subst hn0; rw [INT_1.def10_zero, INT_1.def10_zero]
  · rw [INT_1.def10_ne hn0, INT_1.def10_ne hn0, hdiv_eq hn0]
    have hqc := int_isComplex (INT_1.intDiv_isInteger a n)
    have hnc := int_isComplex hn; have hac := int_isComplex ha; have hkc := int_isComplex hk
    rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hqc hkc) hnc,
        XCMPLX_1.th8 hnc hqc hkc,
        XCMPLX_0.mul_comm hnc hqc,
        XCMPLX_1.th36 (XCMPLX_0.add_isComplex hac (XCMPLX_0.mul_isComplex hnc hkc))
                      (XCMPLX_0.mul_isComplex hqc hnc) (XCMPLX_0.mul_isComplex hnc hkc)]
    -- (a + n*k) - (a div n)*n - n*k = a - (a div n)*n
    have h1 : ((a +ᶜ (n *ᶜ k)) -ᶜ (intDiv a n *ᶜ n)) -ᶜ (n *ᶜ k) = a -ᶜ (intDiv a n *ᶜ n) := by
      rw [XCMPLX_1.th29 hac (XCMPLX_0.mul_isComplex hnc hkc) (XCMPLX_0.mul_isComplex hqc hnc),
          ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex hac (XCMPLX_0.mul_isComplex hqc hnc)) (XCMPLX_0.mul_isComplex hnc hkc)]
    exact h1

/-- `NAT_D:62` — for natural `n > 0` and integer `a`, `0 ≤ a mod n ∧ a mod n < n`. -/
theorem th62 {n a : TarskiSet.{u}} (hn : isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) (ha : isInteger a) :
    (∅ : TarskiSet.{u}) ≤ᵉ intMod a n ∧ intMod a n <ᵉ n :=
  ⟨INT_1.th57 ha (nat_isInteger hn) hn0.1, INT_1.th58 ha (nat_isInteger hn) hn0⟩

/-- `NAT_D:63` — for integers `n, a`, `(0 ≤ a ∧ a < n → a mod n = a) ∧ (a < 0 ∧ -n ≤ a → a mod n = n + a)`. -/
theorem th63 {n a : TarskiSet.{u}} (hn : isInteger n) (ha : isInteger a) :
    (((∅ : TarskiSet.{u}) ≤ᵉ a ∧ a <ᵉ n) → intMod a n = a) ∧
    ((a <ᵉ ∅ ∧ (-ᶜ n) ≤ᵉ a) → intMod a n = n +ᶜ a) := by
  constructor
  · rintro ⟨ha0, han⟩
    have hn_pos := lt_of_le_of_lt zero_isReal (int_isReal ha) (int_isReal hn) ha0 han
    have ha_nat := isNatural_of_int_nonneg ha ha0
    have hn_nat := isNatural_of_int_nonneg hn hn_pos.1
    exact th24 ha_nat hn_nat han
  · rintro ⟨ha0, hna⟩
    have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := by
      have hneg := lt_of_le_of_lt (XREAL_0.neg_isReal (int_isReal hn)) (int_isReal ha) zero_isReal hna ha0
      have h := (XREAL_1.th24 (XREAL_0.neg_isReal (int_isReal hn)) zero_isReal).mp hneg.1
      rw [neg_zero, XCMPLX_0.neg_involutive (int_isComplex hn)] at h
      exact ⟨h, fun h0 => hneg.2 (by rw [← h0, neg_zero])⟩
    have hna_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ (n +ᶜ a) := by
      have h := (XREAL_1.th6 (XREAL_0.neg_isReal (int_isReal hn)) (int_isReal ha) (int_isReal hn)).mp hna
      rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (int_isComplex hn)) (int_isComplex hn),
          XCMPLX_0.def6 (int_isComplex hn), XCMPLX_0.add_comm (int_isComplex ha) (int_isComplex hn)] at h
      exact h
    have hna_ltn : (n +ᶜ a) <ᵉ n := by
      have h := add_lt_add_right (int_isReal ha) zero_isReal (int_isReal hn) ha0
      rw [zero_add (int_isComplex hn), XCMPLX_0.add_comm (int_isComplex ha) (int_isComplex hn)] at h
      exact h
    have h61 := (th61 hn ha one_isInteger).2
    rw [mul_one (int_isComplex hn), XCMPLX_0.add_comm (int_isComplex ha) (int_isComplex hn)] at h61
    rw [← h61]
    exact th24 (isNatural_of_int_nonneg (INT_1.add_isInteger hn ha) hna_ge0)
               (isNatural_of_int_nonneg hn hn_pos.1) hna_ltn

/-- `NAT_D:64` — for integers `n, a, b`, `(n ≠ 0 ∧ a mod n = b mod n → a ≡ b (mod n)) ∧ (a ≡ b (mod n) → a mod n = b mod n)`. -/
theorem th64 {n a b : TarskiSet.{u}} (hn : isInteger n) (ha : isInteger a) (hb : isInteger b) :
    ((n ≠ ∅ ∧ intMod a n = intMod b n) → are_congruent_mod a b n) ∧
    (are_congruent_mod a b n → intMod a n = intMod b n) := by
  constructor
  · rintro ⟨hn0, hmod⟩
    have hda := INT_1.th59 ha hn hn0
    have hdb := INT_1.th59 hb hn hn0
    refine ⟨intDiv a n -ᶜ intDiv b n, INT_1.sub_isInteger (INT_1.intDiv_isInteger a n) (INT_1.intDiv_isInteger b n), ?_⟩
    have hqa := int_isComplex (INT_1.intDiv_isInteger a n)
    have hqb := int_isComplex (INT_1.intDiv_isInteger b n)
    have hnc := int_isComplex hn
    have hmr := int_isComplex (INT_1.intMod_isInteger ha hn)
    calc a -ᶜ b = ((intDiv a n *ᶜ n) +ᶜ intMod a n) -ᶜ ((intDiv b n *ᶜ n) +ᶜ intMod b n) := by rw [← hda, ← hdb]
      _ = ((intDiv a n *ᶜ n) +ᶜ intMod a n) -ᶜ ((intDiv b n *ᶜ n) +ᶜ intMod a n) := by rw [hmod]
      _ = (intDiv a n *ᶜ n) -ᶜ (intDiv b n *ᶜ n) := by
          rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hqa hnc) hmr)
                            (XCMPLX_0.mul_isComplex hqb hnc) hmr,
              XCMPLX_1.th29 (XCMPLX_0.mul_isComplex hqa hnc) hmr (XCMPLX_0.mul_isComplex hqb hnc),
              ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hqa hnc) (XCMPLX_0.mul_isComplex hqb hnc)) hmr]
      _ = n *ᶜ (intDiv a n -ᶜ intDiv b n) := by
          rw [XCMPLX_1.th40 hnc hqa hqb, XCMPLX_0.mul_comm hnc hqa, XCMPLX_0.mul_comm hnc hqb]
  · intro hcong
    rcases hcong with ⟨k, hk, hab⟩
    have ha_eq : a = b +ᶜ (n *ᶜ k) := by
      rw [← hab, XCMPLX_0.add_comm (int_isComplex hb) (XCMPLX_0.sub_isComplex (int_isComplex ha) (int_isComplex hb)),
          ← XCMPLX_1.th27 (int_isComplex ha) (int_isComplex hb)]
    rw [ha_eq]
    exact (th61 hn hb hk).2

/-- `NAT_D:65` — for natural `n` and integer `a`, `(a mod n) mod n = a mod n`. -/
theorem th65 {n a : TarskiSet.{u}} (hn : isNatural n) (ha : isInteger a) :
    intMod (intMod a n) n = intMod a n := by
  by_cases hn0 : n = ∅
  · subst hn0; rw [INT_1.def10_zero, INT_1.def10_zero]
  · have hnpos := nat_pos_of_ne_zero hn hn0
    have ⟨hge, hlt⟩ := th62 hn hnpos ha
    exact (th63 (nat_isInteger hn) (INT_1.intMod_isInteger ha (nat_isInteger hn))).1 ⟨hge, hlt⟩

/-- `NAT_D:66` — for integers `n, a, b`, `(a + b) mod n = ((a mod n) + (b mod n)) mod n`. -/
theorem th66 {n a b : TarskiSet.{u}} (hn : isInteger n) (ha : isInteger a) (hb : isInteger b) :
    intMod (a +ᶜ b) n = intMod (intMod a n +ᶜ intMod b n) n := by
  by_cases hn0 : n = ∅
  · subst hn0; rw [INT_1.def10_zero, INT_1.def10_zero]
  · apply (th64 hn (INT_1.add_isInteger ha hb)
            (INT_1.add_isInteger (INT_1.intMod_isInteger ha hn) (INT_1.intMod_isInteger hb hn))).2
    have hda := INT_1.th59 ha hn hn0
    have hdb := INT_1.th59 hb hn hn0
    have hqa := INT_1.intDiv_isInteger a n; have hqb := INT_1.intDiv_isInteger b n
    have hma := INT_1.intMod_isInteger ha hn; have hmb := INT_1.intMod_isInteger hb hn
    refine ⟨intDiv a n +ᶜ intDiv b n, INT_1.add_isInteger hqa hqb, ?_⟩
    have hsum : a +ᶜ b = (n *ᶜ (intDiv a n +ᶜ intDiv b n)) +ᶜ (intMod a n +ᶜ intMod b n) := by
      have h1 := congrArg (fun t => t +ᶜ b) hda
      have h2 := congrArg (fun t => ((intDiv a n *ᶜ n) +ᶜ intMod a n) +ᶜ t) hdb
      have h12 := h1.trans h2
      rw [h12, XCMPLX_1.th8 (int_isComplex hn) (int_isComplex hqa) (int_isComplex hqb),
          XCMPLX_0.mul_comm (int_isComplex hn) (int_isComplex hqa),
          XCMPLX_0.mul_comm (int_isComplex hn) (int_isComplex hqb)]
      have hA := int_isComplex (INT_1.mul_isInteger hqa hn)
      have hB := int_isComplex hma
      have hC := int_isComplex (INT_1.mul_isInteger hqb hn)
      have hD := int_isComplex hmb
      rw [← XCMPLX_1.th1 hA hB (XCMPLX_0.add_isComplex hC hD),
          XCMPLX_1.th1 hB hC hD, XCMPLX_0.add_comm hB hC,
          ← XCMPLX_1.th1 hC hB hD, XCMPLX_1.th1 hA hC (XCMPLX_0.add_isComplex hB hD)]
    rw [hsum, ← XCMPLX_1.th26 (int_isComplex (INT_1.mul_isInteger hn (INT_1.add_isInteger hqa hqb)))
                              (int_isComplex (INT_1.add_isInteger hma hmb))]

/-- `NAT_D:67` — for integers `n, a, b`, `(a * b) mod n = ((a mod n) * (b mod n)) mod n`. -/
theorem th67 {n a b : TarskiSet.{u}} (hn : isInteger n) (ha : isInteger a) (hb : isInteger b) :
    intMod (a *ᶜ b) n = intMod (intMod a n *ᶜ intMod b n) n := by
  by_cases hn0 : n = ∅
  · subst hn0; rw [INT_1.def10_zero, INT_1.def10_zero]
  · apply (th64 hn (INT_1.mul_isInteger ha hb)
            (INT_1.mul_isInteger (INT_1.intMod_isInteger ha hn) (INT_1.intMod_isInteger hb hn))).2
    have hda := INT_1.th59 ha hn hn0
    have hdb := INT_1.th59 hb hn hn0
    have hqa := INT_1.intDiv_isInteger a n; have hqb := INT_1.intDiv_isInteger b n
    have hma := INT_1.intMod_isInteger ha hn; have hmb := INT_1.intMod_isInteger hb hn
    -- a*b - (a mod n)*(b mod n) = n * (qa*b + qb*(a mod n))
    have hdiff : (a *ᶜ b) -ᶜ (intMod a n *ᶜ intMod b n) =
        n *ᶜ ((intDiv a n *ᶜ b) +ᶜ (intDiv b n *ᶜ intMod a n)) := by
      have h1 : a *ᶜ b = (n *ᶜ (intDiv a n *ᶜ b)) +ᶜ (intMod a n *ᶜ b) := by
        calc a *ᶜ b = ((intDiv a n *ᶜ n) +ᶜ intMod a n) *ᶜ b := congrArg (fun t => t *ᶜ b) hda
          _ = ((intDiv a n *ᶜ n) *ᶜ b) +ᶜ (intMod a n *ᶜ b) := by
              rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (int_isComplex (INT_1.mul_isInteger hqa hn)) (int_isComplex hma)) (int_isComplex hb),
                  XCMPLX_1.th8 (int_isComplex hb) (int_isComplex (INT_1.mul_isInteger hqa hn)) (int_isComplex hma),
                  XCMPLX_0.mul_comm (int_isComplex hb) (int_isComplex (INT_1.mul_isInteger hqa hn)),
                  XCMPLX_0.mul_comm (int_isComplex hb) (int_isComplex hma)]
          _ = (n *ᶜ (intDiv a n *ᶜ b)) +ᶜ (intMod a n *ᶜ b) := by
              congr 1
              rw [XCMPLX_0.mul_comm (int_isComplex hqa) (int_isComplex hn),
                  ← XCMPLX_1.th4 (int_isComplex hn) (int_isComplex hqa) (int_isComplex hb)]
      have h2 : intMod a n *ᶜ b = (n *ᶜ (intDiv b n *ᶜ intMod a n)) +ᶜ (intMod a n *ᶜ intMod b n) := by
        calc intMod a n *ᶜ b = intMod a n *ᶜ ((intDiv b n *ᶜ n) +ᶜ intMod b n) := congrArg (XCMPLX_0.mul (intMod a n)) hdb
          _ = (intMod a n *ᶜ (intDiv b n *ᶜ n)) +ᶜ (intMod a n *ᶜ intMod b n) :=
              XCMPLX_1.th8 (int_isComplex hma) (int_isComplex (INT_1.mul_isInteger hqb hn)) (int_isComplex hmb)
          _ = (n *ᶜ (intDiv b n *ᶜ intMod a n)) +ᶜ (intMod a n *ᶜ intMod b n) := by
              congr 1
              rw [XCMPLX_0.mul_comm (int_isComplex hma) (int_isComplex (INT_1.mul_isInteger hqb hn)),
                  XCMPLX_0.mul_comm (int_isComplex hqb) (int_isComplex hn),
                  ← XCMPLX_1.th4 (int_isComplex hn) (int_isComplex hqb) (int_isComplex hma)]
      rw [h1, h2,
          XCMPLX_1.th1 (int_isComplex (INT_1.mul_isInteger hn (INT_1.mul_isInteger hqa hb)))
                       (int_isComplex (INT_1.mul_isInteger hn (INT_1.mul_isInteger hqb hma)))
                       (int_isComplex (INT_1.mul_isInteger hma hmb)),
          ← XCMPLX_1.th8 (int_isComplex hn) (int_isComplex (INT_1.mul_isInteger hqa hb))
                         (int_isComplex (INT_1.mul_isInteger hqb hma)),
          ← XCMPLX_1.th26 (int_isComplex (INT_1.mul_isInteger hn (INT_1.add_isInteger (INT_1.mul_isInteger hqa hb) (INT_1.mul_isInteger hqb hma))))
                          (int_isComplex (INT_1.mul_isInteger hma hmb))]
    exact ⟨(intDiv a n *ᶜ b) +ᶜ (intDiv b n *ᶜ intMod a n),
           INT_1.add_isInteger (INT_1.mul_isInteger hqa hb) (INT_1.mul_isInteger hqb hma), hdiff⟩

/-- `NAT_D:68` — Bézout's identity for integers `a, b`. -/
theorem th68 {a b : TarskiSet.{u}} (ha : isInteger a) (hb : isInteger b) :
    ∃ s t : TarskiSet.{u}, isInteger s ∧ isInteger t ∧ gcd a b = (s *ᶜ a) +ᶜ (t *ᶜ b) :=
  INT_2.gcd_bezout ha hb

/-- `NAT_D:69` — `n mod k = k - 1 → (n + 1) mod k = 0`. -/
theorem th69 {n k : TarskiSet.{u}} (hn : isNatural n) (hk : isNatural k)
    (h : intMod n k = k -ᶜ FUNCT_3.one) :
    intMod (n +ᶜ FUNCT_3.one) k = ∅ := by
  rw [th22 hn one_isNatural hk, h, ← XCMPLX_1.th27 (nat_isComplex hk) one_isComplex]
  exact th25 hk

/-- `NAT_D:70` — `n mod k < k - 1 → (n + 1) mod k = (n mod k) + 1`. -/
theorem th70 {n k : TarskiSet.{u}} (hn : isNatural n) (hk : isNatural k)
    (h : intMod n k <ᵉ (k -ᶜ FUNCT_3.one)) :
    intMod (n +ᶜ FUNCT_3.one) k = intMod n k +ᶜ FUNCT_3.one := by
  have hlt : (intMod n k +ᶜ FUNCT_3.one) <ᵉ k := by
    have h1 := add_lt_add_right (nat_isReal (lm2 hn hk)) (XREAL_0.sub_isReal (nat_isReal hk) one_isReal) one_isReal h
    rwa [← XCMPLX_1.th27 (nat_isComplex hk) one_isComplex] at h1
  rw [th22 hn one_isNatural hk]
  exact th24 (NAT_1.add_isNatural (lm2 hn hk) one_isNatural) hk hlt

end NAT_D
