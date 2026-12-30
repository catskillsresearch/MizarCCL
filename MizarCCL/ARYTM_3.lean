/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/arytm_3.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3

/-!
# Arithmetic of Non Negative Rational Numbers

1–1 Lean rendering of Mizar article `ARYTM_3`
(`vendor/mml/arytm_3.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 43 in `mizarccl_translation_order.yaml`).

Covers:
- Natural ordinals, `one` (`def1`), `areRelativePrime` (`def2`),
  `divides` (`def3`), `lcm` (`def4`), `hcf` (`def5`), `RED` (`def6`);
- Non-negative rationals `RATplus` (`def7`), `numerator` (`def8`),
  `denominator` (`def9`), `quotient` (`def10`), addition `add` (`def11`),
  multiplication `mul` (`def12`), order `le` (`def13`) and strict order `lt`;
- All 95 theorem slots (`th1`–`th95`; no canceled slots), lemmas `lm1`–`lm5`,
  scheme `sch_DisNat`, registrations, and redefinitions.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace ARYTM_3

local infixl:65 " +ᵒ " => ORDINAL2.ordinalAdd
local infixl:70 " *ᵒ " => ORDINAL2.ordinalMul

private theorem nat_ord {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    ORDINAL1.isOrdinal a :=
  ORDINAL1.natural_isOrdinal ha

private theorem not_mem_self (x : TarskiSet.{u}) : x ∉ x :=
  fun h => ORDINAL1.th5 h (TARSKI.subset_refl x)

private theorem isNatural_of_sub {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isOrdinal a) (hb : ORDINAL1.isNatural b) (h : a ⊆ b) :
    ORDINAL1.isNatural a := by
  rcases ORDINAL1.th14 ha (nat_ord hb) with h1 | h1 | h1
  · exact ORDINAL1.def11.1.1 b hb a h1
  · exact h1 ▸ hb
  · exact (not_mem_self b (h b h1)).elim

private theorem isNatural_of_mem {a b : TarskiSet.{u}}
    (hb : ORDINAL1.isNatural b) (h : a ∈ b) :
    ORDINAL1.isNatural a :=
  ORDINAL1.def11.1.1 b hb a h

private theorem ord_zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem mul_one_right {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A *ᵒ FUNCT_3.one = A :=
  (ORDINAL2.th39 hA).2

private theorem mul_one_left {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    FUNCT_3.one *ᵒ A = A :=
  (ORDINAL2.th39 hA).1

private theorem mul_zero_left {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    (∅ : TarskiSet.{u}) *ᵒ A = ∅ :=
  ORDINAL2.th35 hA

private theorem mul_zero_right {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A *ᵒ (∅ : TarskiSet.{u}) = ∅ :=
  ORDINAL2.th38 hA

private theorem add_zero_right {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A +ᵒ (∅ : TarskiSet.{u}) = A :=
  ORDINAL2.th27 hA

private theorem add_zero_left {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    (∅ : TarskiSet.{u}) +ᵒ A = A :=
  ORDINAL2.th30 hA

private theorem mul_left_distrib_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    a *ᵒ (b +ᵒ c) = a *ᵒ b +ᵒ a *ᵒ c := by
  rw [ORDINAL3.mul_comm_natural ha (ORDINAL2.add_natural hb hc),
      ORDINAL3.th46 (nat_ord hb) (nat_ord hc) (nat_ord ha),
      ORDINAL3.mul_comm_natural hb ha,
      ORDINAL3.mul_comm_natural hc ha]

private theorem mul_cancel_left_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hne : a ≠ ∅) (h : a *ᵒ b = a *ᵒ c) : b = c := by
  rw [ORDINAL3.mul_comm_natural ha hb, ORDINAL3.mul_comm_natural ha hc] at h
  exact ORDINAL3.th33 (nat_ord ha) (nat_ord hb) (nat_ord hc) hne h

private theorem add_cancel_right_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : a +ᵒ c = b +ᵒ c) : a = b := by
  rw [ORDINAL3.add_comm_natural ha hc, ORDINAL3.add_comm_natural hb hc] at h
  exact ORDINAL3.th21 (nat_ord hc) (nat_ord ha) (nat_ord hb) h

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [ORDINAL3.lm1]
  exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural :
    ORDINAL1.isNatural (ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u})) :=
  ORDINAL1.succ_isNatural one_isNatural

/-! ## Natural ordinals -/

/-- `ARYTM_3:Lm1`. -/
theorem lm1 : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  ORDINAL1.empty_isNatural

/-- `ARYTM_3:Lm2`. -/
theorem lm2 : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega :=
  one_isNatural

/-- `ARYTM_3:def 1`. -/
noncomputable def one : TarskiSet.{u} := FUNCT_3.one

theorem def1 : (one : TarskiSet.{u}) = FUNCT_3.one := rfl

/-! ## Relative prime numbers and divisibility -/

/-- `ARYTM_3:def 2` (`a,b are_relative_prime`). -/
def areRelativePrime (a b : TarskiSet.{u}) : Prop :=
  ∀ c d1 d2, ORDINAL1.isOrdinal c → ORDINAL1.isOrdinal d1 → ORDINAL1.isOrdinal d2 →
    a = c *ᵒ d1 → b = c *ᵒ d2 → c = FUNCT_3.one

theorem def2 (a b : TarskiSet.{u}) :
    areRelativePrime a b ↔
      ∀ c d1 d2, ORDINAL1.isOrdinal c → ORDINAL1.isOrdinal d1 → ORDINAL1.isOrdinal d2 →
        a = c *ᵒ d1 → b = c *ᵒ d2 → c = FUNCT_3.one := Iff.rfl

theorem areRelativePrime_symm {a b : TarskiSet.{u}}
    (h : areRelativePrime a b) : areRelativePrime b a :=
  fun c d1 d2 hc hd1 hd2 hb ha => h c d2 d1 hc hd2 hd1 ha hb

/-- `ARYTM_3:1`. -/
theorem th1 : ¬ areRelativePrime (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) := by
  intro h
  have h2 := h (∅ : TarskiSet.{u}) ∅ ∅
    ORDINAL1.empty_isOrdinal ORDINAL1.empty_isOrdinal ORDINAL1.empty_isOrdinal
    (mul_zero_left ORDINAL1.empty_isOrdinal).symm
    (mul_zero_left ORDINAL1.empty_isOrdinal).symm
  exact ord_zero_ne_one h2

/-- `ARYTM_3:2` (`Th2`). -/
theorem th2 {A : TarskiSet.{u}} (_hA : ORDINAL1.isOrdinal A) :
    areRelativePrime FUNCT_3.one A := by
  intro c d1 _ hc hd1 _ h1 _
  exact (ORDINAL3.th37 hc hd1 h1.symm).1

/-- `ARYTM_3:3` (`Th3`). -/
theorem th3 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (h : areRelativePrime (∅ : TarskiSet.{u}) A) : A = FUNCT_3.one :=
  h A (∅ : TarskiSet.{u}) FUNCT_3.one hA ORDINAL1.empty_isOrdinal (nat_ord one_isNatural)
    (mul_zero_right hA).symm (mul_one_right hA).symm

/-- `ARYTM_3:4`. -/
theorem th4 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hne : a ≠ ∅ ∨ b ≠ ∅) :
    ∃ c d1 d2, ORDINAL1.isNatural c ∧ ORDINAL1.isNatural d1 ∧ ORDINAL1.isNatural d2 ∧
      areRelativePrime d1 d2 ∧ a = c *ᵒ d1 ∧ b = c *ᵒ d2 := by
  let P : TarskiSet.{u} → Prop := fun m =>
    ORDINAL1.isNatural m ∧ m ≠ ∅ ∧
    ∃ x y, ORDINAL1.isNatural x ∧ ORDINAL1.isNatural y ∧
      (x ⊆ m ∧ y ⊆ m) ∧ (x = m ∨ y = m) ∧
      ¬ ∃ c d1 d2, ORDINAL1.isNatural c ∧ ORDINAL1.isNatural d1 ∧ ORDINAL1.isNatural d2 ∧
        areRelativePrime d1 d2 ∧ x = c *ᵒ d1 ∧ y = c *ᵒ d2
  apply Classical.byContradiction
  intro hno
  have hex : ∃ m, ORDINAL1.isOrdinal m ∧ P m := by
    rcases ORDINAL1.th15 (nat_ord ha) (nat_ord hb) with hab | hba
    · refine ⟨b, nat_ord hb, hb, ?_, a, b, ha, hb, ⟨hab, TARSKI.subset_refl _⟩, Or.inr rfl, hno⟩
      intro hb0; subst hb0
      rcases hne with ha0 | hb0
      · exact ha0 (XBOOLE_1.th3 hab)
      · exact hb0 rfl
    · refine ⟨a, nat_ord ha, ha, ?_, a, b, ha, hb, ⟨TARSKI.subset_refl _, hba⟩, Or.inl rfl, hno⟩
      intro ha0; subst ha0
      rcases hne with ha0 | hb0
      · exact ha0 rfl
      · exact hb0 (XBOOLE_1.th3 hba)
  obtain ⟨m, _hmOrd, hPm, hMin⟩ := ORDINAL1.sch_OrdinalMin P hex
  obtain ⟨_hmNat, hmNe, x, y, hxNat, hyNat, ⟨hxm, hym⟩, hmEq, hxyNo⟩ := hPm
  have hnotRP : ¬ areRelativePrime x y := by
    intro hrp
    exact hxyNo ⟨FUNCT_3.one, x, y, one_isNatural, hxNat, hyNat, hrp,
      (mul_one_left (nat_ord hxNat)).symm, (mul_one_left (nat_ord hyNat)).symm⟩
  have hexFac : ∃ c d1 d2, ORDINAL1.isOrdinal c ∧ ORDINAL1.isOrdinal d1 ∧ ORDINAL1.isOrdinal d2 ∧
      x = c *ᵒ d1 ∧ y = c *ᵒ d2 ∧ c ≠ FUNCT_3.one := by
    apply Classical.byContradiction
    intro h
    apply hnotRP
    intro c d1 d2 hc hd1 hd2 hx hy
    apply Classical.byContradiction
    intro hc1
    exact h ⟨c, d1, d2, hc, hd1, hd2, hx, hy, hc1⟩
  obtain ⟨c, d1, d2, hcOrd, hd1Ord, hd2Ord, hxEq, hyEq, hcNe1⟩ := hexFac
  have hxOrYNe : x ≠ ∅ ∨ y ≠ ∅ := by
    rcases hmEq with rfl | rfl
    · exact Or.inl hmNe
    · exact Or.inr hmNe
  have hcNe0 : c ≠ ∅ := by
    intro hc0; subst hc0
    rw [mul_zero_left hd1Ord] at hxEq
    rw [mul_zero_left hd2Ord] at hyEq
    rcases hxOrYNe with h | h <;> exact h (by assumption)
  have hcNat : ORDINAL1.isNatural c := by
    rcases hxOrYNe with hxNe | hyNe
    · have : c *ᵒ d1 ≠ ∅ := hxEq ▸ hxNe
      exact (ORDINAL3.th75 hcOrd hd1Ord (hxEq ▸ hxNat) this).1
    · have : c *ᵒ d2 ≠ ∅ := hyEq ▸ hyNe
      exact (ORDINAL3.th75 hcOrd hd2Ord (hyEq ▸ hyNat) this).1
  have hd1Nat : ORDINAL1.isNatural d1 := by
    by_cases hd10 : d1 = ∅
    · exact hd10 ▸ ORDINAL1.empty_isNatural
    · have hne' : c *ᵒ d1 ≠ ∅ := fun h => by
        rcases ORDINAL3.th31 hcOrd hd1Ord h with h1 | h2
        · exact hcNe0 h1
        · exact hd10 h2
      exact (ORDINAL3.th75 hcOrd hd1Ord (hxEq ▸ hxNat) hne').2
  have hd2Nat : ORDINAL1.isNatural d2 := by
    by_cases hd20 : d2 = ∅
    · exact hd20 ▸ ORDINAL1.empty_isNatural
    · have hne' : c *ᵒ d2 ≠ ∅ := fun h => by
        rcases ORDINAL3.th31 hcOrd hd2Ord h with h1 | h2
        · exact hcNe0 h1
        · exact hd20 h2
      exact (ORDINAL3.th75 hcOrd hd2Ord (hyEq ▸ hyNat) hne').2
  have h1c : FUNCT_3.one ∈ c := by
    rcases ORDINAL1.th14 (nat_ord one_isNatural) hcOrd with h | h | h
    · exact h
    · exact (hcNe1 h.symm).elim
    · exact (hcNe0 (ORDINAL3.th14 hcOrd h)).elim
  have hd1_lt : d1 ≠ ∅ → d1 ∈ x := by
    intro hd10
    have h1 : FUNCT_3.one *ᵒ d1 ∈ c *ᵒ d1 :=
      ORDINAL3.th19 (nat_ord one_isNatural) hcOrd hd1Ord hd1Ord h1c
        (Or.inl ⟨TARSKI.subset_refl _, hd10⟩)
    rw [mul_one_left hd1Ord, ← hxEq] at h1
    exact h1
  have hd2_lt : d2 ≠ ∅ → d2 ∈ y := by
    intro hd20
    have h1 : FUNCT_3.one *ᵒ d2 ∈ c *ᵒ d2 :=
      ORDINAL3.th19 (nat_ord one_isNatural) hcOrd hd2Ord hd2Ord h1c
        (Or.inl ⟨TARSKI.subset_refl _, hd20⟩)
    rw [mul_one_left hd2Ord, ← hyEq] at h1
    exact h1
  have hd1_ne_or_d2_ne : d1 ≠ ∅ ∨ d2 ≠ ∅ := by
    rcases hxOrYNe with hxNe | hyNe
    · left; intro h0; subst h0; rw [mul_zero_right hcOrd] at hxEq; exact hxNe hxEq
    · right; intro h0; subst h0; rw [mul_zero_right hcOrd] at hyEq; exact hyNe hyEq
  have hd12 : ∃ c' e1 e2, ORDINAL1.isNatural c' ∧ ORDINAL1.isNatural e1 ∧ ORDINAL1.isNatural e2 ∧
      areRelativePrime e1 e2 ∧ d1 = c' *ᵒ e1 ∧ d2 = c' *ᵒ e2 := by
    apply Classical.byContradiction
    intro hdNo
    rcases ORDINAL1.th15 hd1Ord hd2Ord with hle | hle
    · have hd2Ne : d2 ≠ ∅ := by
        intro h0; subst h0
        rcases hd1_ne_or_d2_ne with h1 | h2
        · exact h1 (XBOOLE_1.th3 hle)
        · exact h2 rfl
      have hPd2 : P d2 :=
        ⟨hd2Nat, hd2Ne, d1, d2, hd1Nat, hd2Nat, ⟨hle, TARSKI.subset_refl _⟩, Or.inr rfl, hdNo⟩
      have hmd2 : m ⊆ d2 := hMin d2 hd2Ord hPd2
      exact not_mem_self d2 (hmd2 d2 (hym d2 (hd2_lt hd2Ne)))
    · have hd1Ne : d1 ≠ ∅ := by
        intro h0; subst h0
        rcases hd1_ne_or_d2_ne with h1 | h2
        · exact h1 rfl
        · exact h2 (XBOOLE_1.th3 hle)
      have hPd1 : P d1 :=
        ⟨hd1Nat, hd1Ne, d1, d2, hd1Nat, hd2Nat, ⟨TARSKI.subset_refl _, hle⟩, Or.inl rfl, hdNo⟩
      have hmd1 : m ⊆ d1 := hMin d1 hd1Ord hPd1
      exact not_mem_self d1 (hmd1 d1 (hxm d1 (hd1_lt hd1Ne)))
  obtain ⟨c', e1, e2, hc'Nat, he1Nat, he2Nat, hrp, hd1Eq, hd2Eq⟩ := hd12
  refine hxyNo ⟨c *ᵒ c', e1, e2, ORDINAL3.mul_natural hcNat hc'Nat, he1Nat, he2Nat, hrp, ?_, ?_⟩
  · rw [hxEq, hd1Eq, ORDINAL3.th50 hcOrd (nat_ord hc'Nat) (nat_ord he1Nat)]
  · rw [hyEq, hd2Eq, ORDINAL3.th50 hcOrd (nat_ord hc'Nat) (nat_ord he2Nat)]

/-- Registration: `m div^ n` is natural for natural `m, n`. -/
theorem div_natural {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (ORDINAL3.ordinalDiv m n) := by
  by_cases hn0 : n = ∅
  · rw [(ORDINAL3.def6 (nat_ord hm) (nat_ord hn)).2 hn0]
    exact ORDINAL1.empty_isNatural
  · have hqOrd := ORDINAL3.ordinalDiv_isOrdinal m n
    have hsub1 : ORDINAL3.ordinalDiv m n ⊆ ORDINAL3.ordinalDiv m n *ᵒ n :=
      (ORDINAL3.th36 hqOrd (nat_ord hn) hn0).1
    have hsub2 : ORDINAL3.ordinalDiv m n *ᵒ n ⊆ m :=
      ORDINAL3.th64 (nat_ord hm) (nat_ord hn)
    exact isNatural_of_sub hqOrd hm (XBOOLE_1.th1 hsub1 hsub2)

/-- Registration: `m mod^ n` is natural for natural `m, n`. -/
theorem mod_natural {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (ORDINAL3.ordinalMod m n) := by
  rw [ORDINAL3.def7]
  exact ORDINAL3.sub_natural hm (ORDINAL3.mul_natural (div_natural hm hn) hn)

/-- `ARYTM_3:def 3` (`k divides n`). -/
def divides (k n : TarskiSet.{u}) : Prop :=
  ∃ a, ORDINAL1.isOrdinal a ∧ n = k *ᵒ a

theorem def3 (k n : TarskiSet.{u}) :
    divides k n ↔ ∃ a, ORDINAL1.isOrdinal a ∧ n = k *ᵒ a := Iff.rfl

theorem divides_refl {k : TarskiSet.{u}} (hk : ORDINAL1.isOrdinal k) :
    divides k k :=
  ⟨FUNCT_3.one, nat_ord one_isNatural, (mul_one_right hk).symm⟩

/-- `ARYTM_3:5` (`Th5`). -/
theorem th5 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    divides a b ↔ ∃ c, ORDINAL1.isNatural c ∧ b = a *ᵒ c := by
  constructor
  · rintro ⟨c, hcOrd, hEq⟩
    by_cases hb0 : b = ∅
    · exact ⟨∅, ORDINAL1.empty_isNatural, by rw [hb0, mul_zero_right (nat_ord ha)]⟩
    · have hne : a *ᵒ c ≠ ∅ := hEq ▸ hb0
      exact ⟨c, (ORDINAL3.th75 (nat_ord ha) hcOrd (hEq ▸ hb) hne).2, hEq⟩
  · rintro ⟨c, hcNat, hEq⟩
    exact ⟨c, nat_ord hcNat, hEq⟩

/-- `ARYTM_3:6` (`Th6`). -/
theorem th6 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hpos : (∅ : TarskiSet.{u}) ∈ m) :
    ORDINAL3.ordinalMod n m ∈ m := by
  have hmNe : m ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hpos)
  obtain ⟨C, hCOrd, hEq, hCm⟩ := (ORDINAL3.def6 (nat_ord hn) (nat_ord hm)).1 hmNe
  have hmod := (ORDINAL3.th66 (nat_ord hn) (ORDINAL3.ordinalDiv_isOrdinal n m)
    (nat_ord hm) hCOrd hEq hCm).2
  exact hmod ▸ hCm

/-- `ARYTM_3:7` (`Th7`). -/
theorem th7 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    divides m n ↔ n = m *ᵒ ORDINAL3.ordinalDiv n m := by
  constructor
  · intro hdiv
    obtain ⟨c, hcNat, hEq⟩ := (th5 hm hn).mp hdiv
    by_cases hm0 : m = ∅
    · subst hm0
      rw [mul_zero_left (nat_ord hcNat)] at hEq
      rw [hEq, mul_zero_left (ORDINAL3.ordinalDiv_isOrdinal ∅ ∅)]
    · rw [hEq, ORDINAL3.mul_comm_natural hm hcNat,
          ORDINAL3.th68 (nat_ord hcNat) (nat_ord hm) hm0,
          ORDINAL3.mul_comm_natural hcNat hm]
  · intro hEq
    exact ⟨ORDINAL3.ordinalDiv n m, ORDINAL3.ordinalDiv_isOrdinal n m, hEq⟩

/-- `ARYTM_3:8` (`Th8`). -/
theorem th8 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h1 : divides n m) (h2 : divides m n) : n = m := by
  obtain ⟨a, ha, hma⟩ := (th5 hn hm).mp h1
  obtain ⟨b, hb, hnb⟩ := (th5 hm hn).mp h2
  by_cases hn0 : n = ∅
  · subst hn0; rw [hma, mul_zero_left (nat_ord ha)]
  · have hEq : n *ᵒ FUNCT_3.one = n *ᵒ (a *ᵒ b) := by
      rw [mul_one_right (nat_ord hn), ← ORDINAL3.th50 (nat_ord hn) (nat_ord ha) (nat_ord hb),
          ← hma, ← hnb]
    have hab1 : a *ᵒ b = FUNCT_3.one :=
      (mul_cancel_left_nat hn one_isNatural (ORDINAL3.mul_natural ha hb) hn0 hEq).symm
    have ha1 : a = FUNCT_3.one := (ORDINAL3.th37 (nat_ord ha) (nat_ord hb) hab1).1
    rw [hma, ha1, mul_one_right (nat_ord hn)]

/-- `ARYTM_3:9` (`Th9`). -/
theorem th9 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    divides n (∅ : TarskiSet.{u}) ∧ divides FUNCT_3.one n :=
  ⟨⟨∅, ORDINAL1.empty_isOrdinal, (mul_zero_right (nat_ord hn)).symm⟩,
   ⟨n, nat_ord hn, (mul_one_left (nat_ord hn)).symm⟩⟩

/-- `ARYTM_3:10` (`Th10`). -/
theorem th10 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hpos : (∅ : TarskiSet.{u}) ∈ m) (hdiv : divides n m) : n ⊆ m := by
  obtain ⟨c, hcNat, hEq⟩ := (th5 hn hm).mp hdiv
  have hcNe : c ≠ ∅ := by
    intro h0; subst h0
    rw [mul_zero_right (nat_ord hn)] at hEq
    exact (XBOOLE_0.empty_iff _).mp (hEq ▸ hpos)
  rw [hEq]
  exact (ORDINAL3.th36 (nat_ord hn) (nat_ord hcNat) hcNe).1

/-- `ARYTM_3:11` (`Th11`). -/
theorem th11 {n m l : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (hl : ORDINAL1.isNatural l)
    (h1 : divides n m) (h2 : divides n (m +ᵒ l)) : divides n l := by
  obtain ⟨a, ha, hma⟩ := (th5 hn hm).mp h1
  obtain ⟨b, hb, hmlb⟩ := (th5 hn (ORDINAL2.add_natural hm hl)).mp h2
  by_cases hn0 : n = ∅
  · subst hn0
    rw [mul_zero_left (nat_ord ha)] at hma
    rw [mul_zero_left (nat_ord hb), hma, add_zero_left (nat_ord hl)] at hmlb
    rw [hmlb]; exact (th9 ORDINAL1.empty_isNatural).1
  · have hab : a ⊆ b := by
      have hle : m ⊆ m +ᵒ l := (ORDINAL3.th24 (nat_ord hm) (nat_ord hl)).1
      have hle' : n *ᵒ a ⊆ n *ᵒ b := hma ▸ hmlb ▸ hle
      rw [ORDINAL3.mul_comm_natural hn ha, ORDINAL3.mul_comm_natural hn hb] at hle'
      exact ORDINAL3.th35 (nat_ord hn) (nat_ord ha) (nat_ord hb) hn0 hle'
    obtain ⟨c, hcOrd, hbc⟩ := ORDINAL3.th27 (nat_ord ha) (nat_ord hb) hab
    have hcNat : ORDINAL1.isNatural c :=
      (ORDINAL3.th74 (nat_ord ha) hcOrd (hbc ▸ hb)).2
    have hEq : m +ᵒ l = m +ᵒ (n *ᵒ c) := by
      rw [hmlb, hbc, mul_left_distrib_nat hn ha hcNat, ← hma]
    have hlEq : l = n *ᵒ c :=
      ORDINAL3.th21 (nat_ord hm) (nat_ord hl) (nat_ord (ORDINAL3.mul_natural hn hcNat)) hEq
    exact ⟨c, hcOrd, hlEq⟩

/-- `ARYTM_3:Lm3`. -/
theorem lm3 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) :=
  ORDINAL3.lm1

private theorem divides_trans {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : divides a b) (h2 : divides b c) : divides a c := by
  obtain ⟨x, hx, rfl⟩ := (th5 ha hb).mp h1
  obtain ⟨y, hy, rfl⟩ := (th5 hb hc).mp h2
  exact ⟨x *ᵒ y, nat_ord (ORDINAL3.mul_natural hx hy),
    ORDINAL3.th50 (nat_ord ha) (nat_ord hx) (nat_ord hy)⟩

theorem lcm_exists {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    ∃ it, ORDINAL1.isNatural it ∧ divides k it ∧ divides n it ∧
      ∀ m, ORDINAL1.isNatural m → divides k m → divides n m → divides it m := by
  by_cases hkn0 : k = ∅ ∨ n = ∅
  · refine ⟨∅, ORDINAL1.empty_isNatural, (th9 hk).1, (th9 hn).1, ?_⟩
    intro m hm hkm hnm
    rcases hkn0 with rfl | rfl
    · exact hkm
    · exact hnm
  · have hk0 : k ≠ ∅ := fun h => hkn0 (Or.inl h)
    have hn0 : n ≠ ∅ := fun h => hkn0 (Or.inr h)
    let P : TarskiSet.{u} → Prop := fun x =>
      ORDINAL1.isNatural x ∧ x ≠ ∅ ∧ divides k x ∧ divides n x
    have hknNe : k *ᵒ n ≠ ∅ := fun h => by
      rcases ORDINAL3.th31 (nat_ord hk) (nat_ord hn) h with h1 | h2
      · exact hk0 h1
      · exact hn0 h2
    have hex : ∃ x, ORDINAL1.isOrdinal x ∧ P x :=
      ⟨k *ᵒ n, nat_ord (ORDINAL3.mul_natural hk hn),
       ORDINAL3.mul_natural hk hn, hknNe,
       ⟨n, nat_ord hn, rfl⟩,
       ⟨k, nat_ord hk, ORDINAL3.mul_comm_natural hk hn⟩⟩
    obtain ⟨it, hitOrd, ⟨hitNat, hitNe, hkit, hnit⟩, hMin⟩ := ORDINAL1.sch_OrdinalMin P hex
    refine ⟨it, hitNat, hkit, hnit, ?_⟩
    intro m hm hkm hnm
    have hpos : (∅ : TarskiSet.{u}) ∈ it := ORDINAL3.th8 hitOrd hitNe
    have hrNat : ORDINAL1.isNatural (ORDINAL3.ordinalMod m it) := mod_natural hm hitNat
    have hrLt : ORDINAL3.ordinalMod m it ∈ it := th6 hitNat hm hpos
    have hqNat : ORDINAL1.isNatural (ORDINAL3.ordinalDiv m it) := div_natural hm hitNat
    have hdecomp : m = ORDINAL3.ordinalDiv m it *ᵒ it +ᵒ ORDINAL3.ordinalMod m it :=
      ORDINAL3.th65 (nat_ord hm) hitOrd
    have hqitNat : ORDINAL1.isNatural (ORDINAL3.ordinalDiv m it *ᵒ it) :=
      ORDINAL3.mul_natural hqNat hitNat
    have hk_qit : divides k (ORDINAL3.ordinalDiv m it *ᵒ it) := by
      rw [ORDINAL3.mul_comm_natural hqNat hitNat]
      exact divides_trans hk hitNat (ORDINAL3.mul_natural hitNat hqNat) hkit
        ⟨ORDINAL3.ordinalDiv m it, nat_ord hqNat, rfl⟩
    have hn_qit : divides n (ORDINAL3.ordinalDiv m it *ᵒ it) := by
      rw [ORDINAL3.mul_comm_natural hqNat hitNat]
      exact divides_trans hn hitNat (ORDINAL3.mul_natural hitNat hqNat) hnit
        ⟨ORDINAL3.ordinalDiv m it, nat_ord hqNat, rfl⟩
    have hkr : divides k (ORDINAL3.ordinalMod m it) :=
      th11 hk hqitNat hrNat hk_qit (hdecomp ▸ hkm)
    have hnr : divides n (ORDINAL3.ordinalMod m it) :=
      th11 hn hqitNat hrNat hn_qit (hdecomp ▸ hnm)
    have hr0 : ORDINAL3.ordinalMod m it = ∅ := by
      apply Classical.byContradiction
      intro hrNe
      have hsub : it ⊆ ORDINAL3.ordinalMod m it :=
        hMin (ORDINAL3.ordinalMod m it) (nat_ord hrNat) ⟨hrNat, hrNe, hkr, hnr⟩
      exact not_mem_self _ (hsub _ hrLt)
    rw [hr0, add_zero_right (nat_ord hqitNat), ORDINAL3.mul_comm_natural hqNat hitNat] at hdecomp
    exact ⟨ORDINAL3.ordinalDiv m it, nat_ord hqNat, hdecomp⟩

/-- `ARYTM_3:def 4` (`k lcm n`). -/
noncomputable def lcm (k n : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural k ∧ ORDINAL1.isNatural n then
    Classical.choose (lcm_exists h.1 h.2)
  else ∅

theorem lcm_isNatural (k n : TarskiSet.{u}) : ORDINAL1.isNatural (lcm k n) := by
  unfold lcm
  by_cases h : ORDINAL1.isNatural k ∧ ORDINAL1.isNatural n
  · rw [dite_eq_left h]; exact (Classical.choose_spec (lcm_exists h.1 h.2)).1
  · rw [dite_eq_right h]; exact ORDINAL1.empty_isNatural

theorem def4 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    divides k (lcm k n) ∧ divides n (lcm k n) ∧
      ∀ m, ORDINAL1.isNatural m → divides k m → divides n m → divides (lcm k n) m := by
  have h : ORDINAL1.isNatural k ∧ ORDINAL1.isNatural n := ⟨hk, hn⟩
  unfold lcm
  rw [dite_eq_left h]
  exact (Classical.choose_spec (lcm_exists hk hn)).2

theorem lcm_uniq {k n it : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) (hit : ORDINAL1.isNatural it)
    (h1 : divides k it) (h2 : divides n it)
    (h3 : ∀ m, ORDINAL1.isNatural m → divides k m → divides n m → divides it m) :
    it = lcm k n := by
  have hd := def4 hk hn
  exact th8 hit (lcm_isNatural k n) (h3 _ (lcm_isNatural k n) hd.1 hd.2.1) (hd.2.2 it hit h1 h2)

theorem lcm_comm {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    lcm k n = lcm n k := by
  have hd := def4 hk hn
  exact lcm_uniq hn hk (lcm_isNatural k n) hd.2.1 hd.1 (fun m hm hnm hkm => hd.2.2 m hm hkm hnm)

/-- `ARYTM_3:12` (`Th12`). -/
theorem th12 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    divides (lcm m n) (m *ᵒ n) :=
  (def4 hm hn).2.2 (m *ᵒ n) (ORDINAL3.mul_natural hm hn)
    ⟨n, nat_ord hn, rfl⟩
    ⟨m, nat_ord hm, ORDINAL3.mul_comm_natural hm hn⟩

/-- `ARYTM_3:13` (`Th13`). -/
theorem th13 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    divides (ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n)) m := by
  have hlNat := lcm_isNatural m n
  have hmnNat := ORDINAL3.mul_natural hm hn
  have hdiv1 : divides (lcm m n) (m *ᵒ n) := th12 hm hn
  have hEq1 : m *ᵒ n = lcm m n *ᵒ ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n) :=
    (th7 hmnNat hlNat).mp hdiv1
  obtain ⟨c, hcNat, hlc⟩ := (th5 hn hlNat).mp (def4 hm hn).2.1
  have hqNat := div_natural hmnNat hlNat
  have hEq2 : n *ᵒ m = n *ᵒ (c *ᵒ ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n)) := by
    calc n *ᵒ m = m *ᵒ n := ORDINAL3.mul_comm_natural hn hm
      _ = lcm m n *ᵒ ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n) := hEq1
      _ = (n *ᵒ c) *ᵒ ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n) := by rw [hlc]
      _ = n *ᵒ (c *ᵒ ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n)) :=
          ORDINAL3.th50 (nat_ord hn) (nat_ord hcNat) (nat_ord hqNat)
  have hmEq : m = c *ᵒ ORDINAL3.ordinalDiv (m *ᵒ n) (lcm m n) :=
    mul_cancel_left_nat hn hm (ORDINAL3.mul_natural hcNat hqNat) hn0 hEq2
  rw [ORDINAL3.mul_comm_natural hcNat hqNat] at hmEq
  exact ⟨c, nat_ord hcNat, hmEq⟩

theorem hcf_exists {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    ∃ it, ORDINAL1.isNatural it ∧ divides it k ∧ divides it n ∧
      ∀ m, ORDINAL1.isNatural m → divides m k → divides m n → divides m it := by
  by_cases hk0 : k = ∅
  · subst hk0
    exact ⟨n, hn, (th9 hn).1, divides_refl (nat_ord hn), fun m _ _ hmn => hmn⟩
  · by_cases hn0 : n = ∅
    · subst hn0
      exact ⟨k, hk, divides_refl (nat_ord hk), (th9 hk).1, fun m _ hmk _ => hmk⟩
    · let it := ORDINAL3.ordinalDiv (k *ᵒ n) (lcm k n)
      have hitNat : ORDINAL1.isNatural it :=
        div_natural (ORDINAL3.mul_natural hk hn) (lcm_isNatural k n)
      have hitk : divides it k := th13 hk hn hn0
      have hitn : divides it n := by
        have h := th13 hn hk hk0
        rw [ORDINAL3.mul_comm_natural hn hk, lcm_comm hn hk] at h
        exact h
      refine ⟨it, hitNat, hitk, hitn, ?_⟩
      intro m hm hmk hmn
      obtain ⟨a, ha, hka⟩ := (th5 hm hk).mp hmk
      obtain ⟨b, hb, hnb⟩ := (th5 hm hn).mp hmn
      have hm0 : m ≠ ∅ := by
        intro h0; subst h0; rw [mul_zero_left (nat_ord ha)] at hka; exact hk0 hka
      have hkab : divides k (m *ᵒ a *ᵒ b) := by
        rw [← hka]; exact ⟨b, nat_ord hb, rfl⟩
      have hnab : divides n (m *ᵒ a *ᵒ b) := by
        have hEq : m *ᵒ a *ᵒ b = n *ᵒ a := by
          rw [hnb, ORDINAL3.th50 (nat_ord hm) (nat_ord ha) (nat_ord hb),
              ORDINAL3.mul_comm_natural ha hb,
              ← ORDINAL3.th50 (nat_ord hm) (nat_ord hb) (nat_ord ha)]
        exact ⟨a, nat_ord ha, hEq⟩
      have hlNat := lcm_isNatural k n
      have hdivL : divides (lcm k n) (m *ᵒ a *ᵒ b) :=
        (def4 hk hn).2.2 _ (ORDINAL3.mul_natural (ORDINAL3.mul_natural hm ha) hb) hkab hnab
      obtain ⟨d, hd, hdEq⟩ := (th5 hlNat (ORDINAL3.mul_natural (ORDINAL3.mul_natural hm ha) hb)).mp hdivL
      have hknNat := ORDINAL3.mul_natural hk hn
      have hknEq : k *ᵒ n = lcm k n *ᵒ it := (th7 hknNat hlNat).mp (th12 hk hn)
      have hlNe : lcm k n ≠ ∅ := by
        intro h0
        rw [h0, mul_zero_left (nat_ord hitNat)] at hknEq
        rcases ORDINAL3.th31 (nat_ord hk) (nat_ord hn) hknEq with h1 | h2
        · exact hk0 h1
        · exact hn0 h2
      have hEq : lcm k n *ᵒ it = lcm k n *ᵒ (d *ᵒ m) := by
        have h1 : (m *ᵒ a) *ᵒ (m *ᵒ b) = (m *ᵒ a *ᵒ b) *ᵒ m := by
          rw [ORDINAL3.mul_comm_natural hm hb,
              ← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hm ha)) (nat_ord hb) (nat_ord hm)]
        calc lcm k n *ᵒ it = k *ᵒ n := hknEq.symm
          _ = (m *ᵒ a) *ᵒ (m *ᵒ b) := by rw [hka, hnb]
          _ = (m *ᵒ a *ᵒ b) *ᵒ m := h1
          _ = (lcm k n *ᵒ d) *ᵒ m := by rw [hdEq]
          _ = lcm k n *ᵒ (d *ᵒ m) := ORDINAL3.th50 (nat_ord hlNat) (nat_ord hd) (nat_ord hm)
      have hitEq : it = d *ᵒ m :=
        mul_cancel_left_nat hlNat hitNat (ORDINAL3.mul_natural hd hm) hlNe hEq
      rw [ORDINAL3.mul_comm_natural hd hm] at hitEq
      exact ⟨d, nat_ord hd, hitEq⟩

/-- `ARYTM_3:def 5` (`k hcf n`). -/
noncomputable def hcf (k n : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural k ∧ ORDINAL1.isNatural n then
    Classical.choose (hcf_exists h.1 h.2)
  else ∅

theorem hcf_isNatural (k n : TarskiSet.{u}) : ORDINAL1.isNatural (hcf k n) := by
  unfold hcf
  by_cases h : ORDINAL1.isNatural k ∧ ORDINAL1.isNatural n
  · rw [dite_eq_left h]; exact (Classical.choose_spec (hcf_exists h.1 h.2)).1
  · rw [dite_eq_right h]; exact ORDINAL1.empty_isNatural

theorem def5 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    divides (hcf k n) k ∧ divides (hcf k n) n ∧
      ∀ m, ORDINAL1.isNatural m → divides m k → divides m n → divides m (hcf k n) := by
  have h : ORDINAL1.isNatural k ∧ ORDINAL1.isNatural n := ⟨hk, hn⟩
  unfold hcf
  rw [dite_eq_left h]
  exact (Classical.choose_spec (hcf_exists hk hn)).2

theorem hcf_uniq {k n it : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) (hit : ORDINAL1.isNatural it)
    (h1 : divides it k) (h2 : divides it n)
    (h3 : ∀ m, ORDINAL1.isNatural m → divides m k → divides m n → divides m it) :
    it = hcf k n := by
  have hd := def5 hk hn
  exact th8 hit (hcf_isNatural k n) (hd.2.2 it hit h1 h2) (h3 _ (hcf_isNatural k n) hd.1 hd.2.1)

theorem hcf_comm {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    hcf k n = hcf n k := by
  have hd := def5 hk hn
  exact hcf_uniq hn hk (hcf_isNatural k n) hd.2.1 hd.1 (fun m hm hmn hmk => hd.2.2 m hm hmk hmn)

/-- `ARYTM_3:14` (`Th14`). -/
theorem th14 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    hcf a (∅ : TarskiSet.{u}) = a ∧ lcm a (∅ : TarskiSet.{u}) = ∅ := by
  constructor
  · exact (hcf_uniq ha ORDINAL1.empty_isNatural ha (divides_refl (nat_ord ha)) (th9 ha).1
      (fun m _ hma _ => hma)).symm
  · exact (lcm_uniq ha ORDINAL1.empty_isNatural ORDINAL1.empty_isNatural
      (th9 ha).1 (th9 ORDINAL1.empty_isNatural).1 (fun m _ _ hm0 => hm0)).symm

/-- `ARYTM_3:15` (`Th15`). -/
theorem th15 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : hcf a b = ∅) : a = ∅ := by
  have hd : divides ∅ a := h ▸ (def5 ha hb).1
  obtain ⟨c, hc, hEq⟩ := (th5 ORDINAL1.empty_isNatural ha).mp hd
  rw [hEq, mul_zero_left (nat_ord hc)]

/-- `ARYTM_3:16` (`Th16`). -/
theorem th16 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    hcf a a = a ∧ lcm a a = a := by
  constructor
  · exact (hcf_uniq ha ha ha (divides_refl (nat_ord ha)) (divides_refl (nat_ord ha))
      (fun m _ hma _ => hma)).symm
  · exact (lcm_uniq ha ha ha (divides_refl (nat_ord ha)) (divides_refl (nat_ord ha))
      (fun m _ hma _ => hma)).symm

/-- `ARYTM_3:17` (`Th17`). -/
theorem th17 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    hcf (a *ᵒ c) (b *ᵒ c) = hcf a b *ᵒ c := by
  by_cases hc0 : c = ∅
  · subst hc0
    rw [mul_zero_right (nat_ord ha), mul_zero_right (nat_ord hb),
        mul_zero_right (nat_ord (hcf_isNatural a b))]
    exact (th16 ORDINAL1.empty_isNatural).1
  · have hd := def5 ha hb
    have hNat := hcf_isNatural a b
    have h1 : divides (hcf a b *ᵒ c) (a *ᵒ c) := by
      obtain ⟨x, hx, hEq⟩ := (th5 hNat ha).mp hd.1
      refine ⟨x, nat_ord hx, ?_⟩
      calc a *ᵒ c = (hcf a b *ᵒ x) *ᵒ c := congrArg (· *ᵒ c) hEq
        _ = hcf a b *ᵒ (x *ᵒ c) := ORDINAL3.th50 (nat_ord hNat) (nat_ord hx) (nat_ord hc)
        _ = hcf a b *ᵒ (c *ᵒ x) := by rw [ORDINAL3.mul_comm_natural hx hc]
        _ = (hcf a b *ᵒ c) *ᵒ x := (ORDINAL3.th50 (nat_ord hNat) (nat_ord hc) (nat_ord hx)).symm
    have h2 : divides (hcf a b *ᵒ c) (b *ᵒ c) := by
      obtain ⟨x, hx, hEq⟩ := (th5 hNat hb).mp hd.2.1
      refine ⟨x, nat_ord hx, ?_⟩
      calc b *ᵒ c = (hcf a b *ᵒ x) *ᵒ c := congrArg (· *ᵒ c) hEq
        _ = hcf a b *ᵒ (x *ᵒ c) := ORDINAL3.th50 (nat_ord hNat) (nat_ord hx) (nat_ord hc)
        _ = hcf a b *ᵒ (c *ᵒ x) := by rw [ORDINAL3.mul_comm_natural hx hc]
        _ = (hcf a b *ᵒ c) *ᵒ x := (ORDINAL3.th50 (nat_ord hNat) (nat_ord hc) (nat_ord hx)).symm
    have hac := ORDINAL3.mul_natural ha hc
    have hbc := ORDINAL3.mul_natural hb hc
    have hd2 := def5 hac hbc
    have h3 : divides (hcf a b *ᵒ c) (hcf (a *ᵒ c) (b *ᵒ c)) :=
      hd2.2.2 _ (ORDINAL3.mul_natural hNat hc) h1 h2
    have h4 : divides (hcf (a *ᵒ c) (b *ᵒ c)) (hcf a b *ᵒ c) := by
      have hcdiv : divides c (hcf (a *ᵒ c) (b *ᵒ c)) :=
        hd2.2.2 c hc ⟨a, nat_ord ha, ORDINAL3.mul_comm_natural ha hc⟩
          ⟨b, nat_ord hb, ORDINAL3.mul_comm_natural hb hc⟩
      obtain ⟨d, hdNat, hdEq⟩ := (th5 hc (hcf_isNatural (a *ᵒ c) (b *ᵒ c))).mp hcdiv
      have hda : divides d a := by
        obtain ⟨x, hx, hEq⟩ := (th5 (hcf_isNatural (a *ᵒ c) (b *ᵒ c)) hac).mp hd2.1
        rw [hdEq, ORDINAL3.th50 (nat_ord hc) (nat_ord hdNat) (nat_ord hx),
            ORDINAL3.mul_comm_natural ha hc] at hEq
        exact ⟨x, nat_ord hx, mul_cancel_left_nat hc ha (ORDINAL3.mul_natural hdNat hx) hc0 hEq⟩
      have hdb : divides d b := by
        obtain ⟨x, hx, hEq⟩ := (th5 (hcf_isNatural (a *ᵒ c) (b *ᵒ c)) hbc).mp hd2.2.1
        rw [hdEq, ORDINAL3.th50 (nat_ord hc) (nat_ord hdNat) (nat_ord hx),
            ORDINAL3.mul_comm_natural hb hc] at hEq
        exact ⟨x, nat_ord hx, mul_cancel_left_nat hc hb (ORDINAL3.mul_natural hdNat hx) hc0 hEq⟩
      obtain ⟨y, hy, hyEq⟩ := (th5 hdNat hNat).mp (hd.2.2 d hdNat hda hdb)
      refine ⟨y, nat_ord hy, ?_⟩
      rw [hyEq, hdEq, ORDINAL3.mul_comm_natural hc hdNat,
          ORDINAL3.th50 (nat_ord hdNat) (nat_ord hy) (nat_ord hc),
          ORDINAL3.mul_comm_natural hy hc,
          ← ORDINAL3.th50 (nat_ord hdNat) (nat_ord hc) (nat_ord hy)]
    exact th8 (hcf_isNatural (a *ᵒ c) (b *ᵒ c)) (ORDINAL3.mul_natural hNat hc) h4 h3

/-- `ARYTM_3:18` (`Th18`). -/
theorem th18 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hb0 : b ≠ ∅) :
    hcf a b ≠ ∅ ∧ ORDINAL3.ordinalDiv b (hcf a b) ≠ ∅ := by
  have hhNe : hcf a b ≠ ∅ := fun h => hb0 (th15 hb ha (hcf_comm hb ha ▸ h))
  refine ⟨hhNe, ?_⟩
  intro hq0
  have hEq : b = hcf a b *ᵒ ORDINAL3.ordinalDiv b (hcf a b) :=
    (th7 hb (hcf_isNatural a b)).mp (def5 ha hb).2.1
  rw [hq0, mul_zero_right (nat_ord (hcf_isNatural a b))] at hEq
  exact hb0 hEq

/-- `ARYTM_3:19` (`Th19`). -/
theorem th19 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hne : a ≠ ∅ ∨ b ≠ ∅) :
    areRelativePrime (ORDINAL3.ordinalDiv a (hcf a b)) (ORDINAL3.ordinalDiv b (hcf a b)) := by
  have hhNat := hcf_isNatural a b
  have hhNe : hcf a b ≠ ∅ := by
    rcases hne with ha0 | hb0
    · intro h; exact ha0 (th15 ha hb h)
    · exact (th18 ha hb hb0).1
  have hqa := div_natural ha hhNat
  have hqb := div_natural hb hhNat
  have haEq : a = hcf a b *ᵒ ORDINAL3.ordinalDiv a (hcf a b) :=
    (th7 ha hhNat).mp (def5 ha hb).1
  have hbEq : b = hcf a b *ᵒ ORDINAL3.ordinalDiv b (hcf a b) :=
    (th7 hb hhNat).mp (def5 ha hb).2.1
  intro c d1 d2 hc hd1 hd2 h1 h2
  have hqOrNe : ORDINAL3.ordinalDiv a (hcf a b) ≠ ∅ ∨ ORDINAL3.ordinalDiv b (hcf a b) ≠ ∅ := by
    rcases hne with ha0 | hb0
    · left; intro h0; rw [h0, mul_zero_right (nat_ord hhNat)] at haEq; exact ha0 haEq
    · exact Or.inr (th18 ha hb hb0).2
  have hcNat : ORDINAL1.isNatural c := by
    rcases hqOrNe with hq1 | hq2
    · exact (ORDINAL3.th75 hc hd1 (h1 ▸ hqa) (h1 ▸ hq1)).1
    · exact (ORDINAL3.th75 hc hd2 (h2 ▸ hqb) (h2 ▸ hq2)).1
  have hdivA : divides (hcf a b *ᵒ c) a := by
    refine ⟨d1, hd1, ?_⟩
    calc a = hcf a b *ᵒ ORDINAL3.ordinalDiv a (hcf a b) := haEq
      _ = hcf a b *ᵒ (c *ᵒ d1) := by rw [h1]
      _ = (hcf a b *ᵒ c) *ᵒ d1 := (ORDINAL3.th50 (nat_ord hhNat) hc hd1).symm
  have hdivB : divides (hcf a b *ᵒ c) b := by
    refine ⟨d2, hd2, ?_⟩
    calc b = hcf a b *ᵒ ORDINAL3.ordinalDiv b (hcf a b) := hbEq
      _ = hcf a b *ᵒ (c *ᵒ d2) := by rw [h2]
      _ = (hcf a b *ᵒ c) *ᵒ d2 := (ORDINAL3.th50 (nat_ord hhNat) hc hd2).symm
  have hdivH : divides (hcf a b *ᵒ c) (hcf a b) :=
    (def5 ha hb).2.2 _ (ORDINAL3.mul_natural hhNat hcNat) hdivA hdivB
  obtain ⟨e, heNat, heEq⟩ := (th5 (ORDINAL3.mul_natural hhNat hcNat) hhNat).mp hdivH
  have hEq : hcf a b *ᵒ FUNCT_3.one = hcf a b *ᵒ (c *ᵒ e) := by
    rw [mul_one_right (nat_ord hhNat), ← ORDINAL3.th50 (nat_ord hhNat) hc (nat_ord heNat), ← heEq]
  have hce1 : c *ᵒ e = FUNCT_3.one :=
    (mul_cancel_left_nat hhNat one_isNatural (ORDINAL3.mul_natural hcNat heNat) hhNe hEq).symm
  exact (ORDINAL3.th37 hc (nat_ord heNat) hce1).1

/-- `ARYTM_3:20` (`Th20`). -/
theorem th20 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    areRelativePrime a b ↔ hcf a b = FUNCT_3.one := by
  constructor
  · intro hrp
    have hd := def5 ha hb
    obtain ⟨d1, hd1, h1⟩ := hd.1
    obtain ⟨d2, hd2, h2⟩ := hd.2.1
    exact hrp (hcf a b) d1 d2 (nat_ord (hcf_isNatural a b)) hd1 hd2 h1 h2
  · intro hh1 c d1 d2 hc hd1 hd2 h1 h2
    have hcdiv : divides c (hcf a b) := by
      by_cases hab0 : a = ∅ ∧ b = ∅
      · rcases hab0 with ⟨rfl, rfl⟩
        rw [(th16 ORDINAL1.empty_isNatural).1] at hh1
        exact (ord_zero_ne_one hh1).elim
      · have hcNat : ORDINAL1.isNatural c := by
          by_cases ha0 : a ≠ ∅
          · exact (ORDINAL3.th75 hc hd1 (h1 ▸ ha) (h1 ▸ ha0)).1
          · have ha0' : a = ∅ := Classical.not_not.mp ha0
            have hb0 : b ≠ ∅ := fun h => hab0 ⟨ha0', h⟩
            exact (ORDINAL3.th75 hc hd2 (h2 ▸ hb) (h2 ▸ hb0)).1
        exact (def5 ha hb).2.2 c hcNat ⟨d1, hd1, h1⟩ ⟨d2, hd2, h2⟩
    rw [hh1] at hcdiv
    obtain ⟨e, he, hEq⟩ := hcdiv
    exact (ORDINAL3.th37 hc he hEq.symm).1

/-- `ARYTM_3:def 6` (`RED(a,b)`). -/
noncomputable def RED (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  ORDINAL3.ordinalDiv a (hcf a b)

theorem def6 (a b : TarskiSet.{u}) : RED a b = ORDINAL3.ordinalDiv a (hcf a b) := rfl

theorem RED_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (_hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (RED a b) :=
  div_natural ha (hcf_isNatural a b)

/-- `ARYTM_3:21` (`Th21`). -/
theorem th21 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    RED a b *ᵒ hcf a b = a := by
  have h := (th7 ha (hcf_isNatural a b)).mp (def5 ha hb).1
  rw [ORDINAL3.mul_comm_natural (RED_isNatural ha hb) (hcf_isNatural a b)]
  exact h.symm

/-- `ARYTM_3:22`. -/
theorem th22 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hne : a ≠ ∅ ∨ b ≠ ∅) :
    areRelativePrime (RED a b) (RED b a) := by
  unfold RED
  rw [hcf_comm hb ha]
  exact th19 ha hb hne

/-- `ARYTM_3:23` (`Th23`). -/
theorem th23 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : areRelativePrime a b) : RED a b = a := by
  unfold RED
  rw [(th20 ha hb).mp h]
  exact (ORDINAL3.th71 (nat_ord ha)).1

/-- `ARYTM_3:24` (`Th24`). -/
theorem th24 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    RED a FUNCT_3.one = a ∧ RED FUNCT_3.one a = FUNCT_3.one :=
  ⟨th23 ha one_isNatural (areRelativePrime_symm (th2 (nat_ord ha))),
   th23 one_isNatural ha (th2 (nat_ord ha))⟩

/-- `ARYTM_3:25`. -/
theorem th25 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hb0 : b ≠ ∅) :
    RED b a ≠ ∅ := by
  unfold RED
  rw [hcf_comm hb ha]
  exact (th18 ha hb hb0).2

/-- `ARYTM_3:26` (`Th26`). -/
theorem th26 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    RED (∅ : TarskiSet.{u}) a = ∅ ∧ (a ≠ ∅ → RED a (∅ : TarskiSet.{u}) = FUNCT_3.one) := by
  constructor
  · unfold RED
    exact (ORDINAL3.th70 (nat_ord (hcf_isNatural ∅ a))).1
  · intro ha0
    unfold RED
    rw [(th14 ha).1]
    have h := ORDINAL3.th68 (nat_ord one_isNatural) (nat_ord ha) ha0
    rw [mul_one_left (nat_ord ha)] at h
    exact h

/-- `ARYTM_3:27` (`Th27`). -/
theorem th27 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (ha0 : a ≠ ∅) :
    RED a a = FUNCT_3.one := by
  unfold RED
  rw [(th16 ha).1]
  have h := ORDINAL3.th68 (nat_ord one_isNatural) (nat_ord ha) ha0
  rw [mul_one_left (nat_ord ha)] at h
  exact h

/-- `ARYTM_3:28` (`Th28`). -/
theorem th28 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hc0 : c ≠ ∅) :
    RED (a *ᵒ c) (b *ᵒ c) = RED a b := by
  by_cases ha0 : a = ∅
  · subst ha0
    rw [mul_zero_left (nat_ord hc), (th26 (ORDINAL3.mul_natural hb hc)).1, (th26 hb).1]
  · have hhNe : hcf a b ≠ ∅ := fun h => ha0 (th15 ha hb h)
    have hhcNe : hcf a b *ᵒ c ≠ ∅ := fun h => by
      rcases ORDINAL3.th31 (nat_ord (hcf_isNatural a b)) (nat_ord hc) h with h1 | h2
      · exact hhNe h1
      · exact hc0 h2
    have h1 := th21 (ORDINAL3.mul_natural ha hc) (ORDINAL3.mul_natural hb hc)
    rw [th17 ha hb hc] at h1
    have h2 : RED a b *ᵒ (hcf a b *ᵒ c) = a *ᵒ c := by
      rw [← ORDINAL3.th50 (nat_ord (RED_isNatural ha hb)) (nat_ord (hcf_isNatural a b)) (nat_ord hc),
          th21 ha hb]
    exact ORDINAL3.th33 (nat_ord (ORDINAL3.mul_natural (hcf_isNatural a b) hc))
      (nat_ord (RED_isNatural (ORDINAL3.mul_natural ha hc) (ORDINAL3.mul_natural hb hc)))
      (nat_ord (RED_isNatural ha hb)) hhcNe (h1.trans h2.symm)


/-! ## Non negative rationals -/

/-- The proper-fraction part of `RAT+`:
    `{[i, j] : i, j ∈ omega ∧ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ 1}`. -/
noncomputable def RATplusFrac : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega)
    (fun p => ∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
      p = TARSKI.pair i j ∧ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ FUNCT_3.one))

theorem mem_RATplusFrac (p : TarskiSet.{u}) :
    p ∈ RATplusFrac ↔
      ∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
        p = TARSKI.pair i j ∧ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ FUNCT_3.one := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega)
    (fun p => ∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
      p = TARSKI.pair i j ∧ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ FUNCT_3.one)) p
  unfold RATplusFrac
  rw [hspec]
  constructor
  · exact fun h => h.2
  · rintro ⟨i, j, hi, hj, hp, hrp, hj0, hj1⟩
    exact ⟨(ZFMISC_1.def2 ORDINAL1.omega ORDINAL1.omega p).mpr ⟨i, j, hi, hj, hp⟩,
      i, j, hi, hj, hp, hrp, hj0, hj1⟩

/-- `ARYTM_3:def 7` (`RAT+`). -/
noncomputable def RATplus : TarskiSet.{u} :=
  RATplusFrac ∪ ORDINAL1.omega

theorem def7 (x : TarskiSet.{u}) :
    x ∈ RATplus ↔
      (∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
        x = TARSKI.pair i j ∧ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ FUNCT_3.one) ∨
      x ∈ ORDINAL1.omega := by
  unfold RATplus
  rw [XBOOLE_0.def3, mem_RATplusFrac]

/-- `ARYTM_3:Lm4`. -/
theorem lm4 {a b : TarskiSet.{u}}
    (_ha : ORDINAL1.isNatural a) (_hb : ORDINAL1.isNatural b)
    (h : TARSKI.pair a b ∈ RATplusFrac) :
    areRelativePrime a b ∧ b ≠ ∅ := by
  obtain ⟨i, j, _, _, hp, hrp, hj0, _⟩ := (mem_RATplusFrac _).mp h
  obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp
  exact ⟨hrp, hj0⟩

/-- `ARYTM_3:Lm5`. -/
theorem lm5 : (ORDINAL1.omega : TarskiSet.{u}) ⊆ RATplus :=
  fun x hx => (def7 x).mpr (Or.inr hx)

/-- Registration: `RAT+` is non empty. -/
theorem RATplus_nonempty : ¬ XBOOLE_0.isEmpty (RATplus : TarskiSet.{u}) :=
  fun h => h ⟨∅, lm5 ∅ lm1⟩

/-- Registration: existence of a non empty ordinal element of `RAT+`. -/
theorem RATplus_nonempty_ordinal_exists :
    ∃ x : TarskiSet.{u}, x ∈ RATplus ∧ x ≠ ∅ ∧ ORDINAL1.isOrdinal x :=
  ⟨FUNCT_3.one, lm5 FUNCT_3.one lm2, ord_zero_ne_one.symm, nat_ord one_isNatural⟩

/-- `ARYTM_3:29` (`Th29`). -/
theorem th29 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    x ∈ ORDINAL1.omega ∨
      ∃ i j, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
        x = TARSKI.pair i j ∧ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ FUNCT_3.one := by
  rcases (def7 x).mp hx with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- `ARYTM_3:30` (`Th30`). -/
theorem th30 : ¬ ∃ i j : TarskiSet.{u}, ORDINAL1.isOrdinal (TARSKI.pair i j) := by
  rintro ⟨i, j, hOrd⟩
  have hne : TARSKI.pair i j ≠ ∅ := by
    intro h
    have hmem : TARSKI.singleton i ∈ TARSKI.pair i j :=
      (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    rw [h] at hmem
    exact (XBOOLE_0.empty_iff _).mp hmem
  have h0mem : (∅ : TarskiSet.{u}) ∈ TARSKI.pair i j := ORDINAL3.th8 hOrd hne
  rcases (TARSKI.def2 _ _ _).mp h0mem with h1 | h2
  · have : i ∈ TARSKI.upair i j := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    rw [← h1] at this
    exact (XBOOLE_0.empty_iff _).mp this
  · have : i ∈ TARSKI.singleton i := (TARSKI.def1 _ _).mpr rfl
    rw [← h2] at this
    exact (XBOOLE_0.empty_iff _).mp this

/-- `ARYTM_3:31` (`Th31`). -/
theorem th31 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (h : A ∈ RATplus) :
    A ∈ ORDINAL1.omega := by
  rcases th29 h with h1 | ⟨i, j, _, _, hEq, _, _, _⟩
  · exact h1
  · exact (th30 ⟨i, j, hEq ▸ hA⟩).elim

/-- Registration: every ordinal element of `RAT+` is natural. -/
theorem ordinal_RATplus_isNatural {x : TarskiSet.{u}}
    (hx : x ∈ RATplus) (hOrd : ORDINAL1.isOrdinal x) :
    ORDINAL1.isNatural x :=
  th31 hOrd hx

/-- `ARYTM_3:32` (`Th32`). -/
theorem th32 : ¬ ∃ i j : TarskiSet.{u}, TARSKI.pair i j ∈ ORDINAL1.omega := by
  rintro ⟨i, j, h⟩
  exact th30 ⟨i, j, nat_ord h⟩

/-- `ARYTM_3:33` (`Th33`). -/
theorem th33 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    TARSKI.pair i j ∈ RATplus ↔ areRelativePrime i j ∧ j ≠ ∅ ∧ j ≠ FUNCT_3.one := by
  constructor
  · intro h
    rcases th29 h with h1 | ⟨i', j', _, _, hEq, hrp, hj0, hj1⟩
    · exact (th32 ⟨i, j, h1⟩).elim
    · obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hEq
      exact ⟨hrp, hj0, hj1⟩
  · rintro ⟨hrp, hj0, hj1⟩
    exact (def7 _).mpr (Or.inl ⟨i, j, hi, hj, rfl, hrp, hj0, hj1⟩)

/-- `ARYTM_3:def 8` (`numerator x`). -/
noncomputable def numerator (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ ORDINAL1.omega then x else XTUPLE_0.fst x

/-- `ARYTM_3:def 9` (`denominator x`). -/
noncomputable def denominator (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ ORDINAL1.omega then FUNCT_3.one else XTUPLE_0.snd x

theorem numerator_isNatural {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    ORDINAL1.isNatural (numerator x) := by
  unfold numerator
  by_cases h : x ∈ ORDINAL1.omega
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]
    rcases th29 hx with h1 | ⟨i, j, hi, _, hEq, _, _, _⟩
    · exact (h h1).elim
    · rw [hEq, XTUPLE_0.fst_pair]; exact hi

theorem denominator_isNatural {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    ORDINAL1.isNatural (denominator x) := by
  unfold denominator
  by_cases h : x ∈ ORDINAL1.omega
  · rw [ite_eq_left h]; exact one_isNatural
  · rw [ite_eq_right h]
    rcases th29 hx with h1 | ⟨i, j, _, hj, hEq, _, _, _⟩
    · exact (h h1).elim
    · rw [hEq, XTUPLE_0.snd_pair]; exact hj

theorem def8 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    (x ∈ ORDINAL1.omega → numerator x = x) ∧
    (x ∉ ORDINAL1.omega → ∃ a, ORDINAL1.isNatural a ∧ x = TARSKI.pair (numerator x) a) := by
  constructor
  · intro h; unfold numerator; rw [ite_eq_left h]
  · intro h
    rcases th29 hx with h1 | ⟨i, j, _, hj, hEq, _, _, _⟩
    · exact (h h1).elim
    · refine ⟨j, hj, ?_⟩
      unfold numerator; rw [ite_eq_right h, hEq, XTUPLE_0.fst_pair]

theorem def9 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    (x ∈ ORDINAL1.omega → denominator x = FUNCT_3.one) ∧
    (x ∉ ORDINAL1.omega → ∃ a, ORDINAL1.isNatural a ∧ x = TARSKI.pair a (denominator x)) := by
  constructor
  · intro h; unfold denominator; rw [ite_eq_left h]
  · intro h
    rcases th29 hx with h1 | ⟨i, j, hi, _, hEq, _, _, _⟩
    · exact (h h1).elim
    · refine ⟨i, hi, ?_⟩
      unfold denominator; rw [ite_eq_right h, hEq, XTUPLE_0.snd_pair]

/-- `ARYTM_3:34` (`Th34`). -/
theorem th34 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    areRelativePrime (numerator x) (denominator x) := by
  by_cases h : x ∈ ORDINAL1.omega
  · rw [(def8 hx).1 h, (def9 hx).1 h]
    exact areRelativePrime_symm (th2 (nat_ord h))
  · rcases th29 hx with h1 | ⟨i, j, _, _, hEq, hrp, _, _⟩
    · exact (h h1).elim
    · unfold numerator denominator
      rw [ite_eq_right h, ite_eq_right h, hEq, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact hrp

/-- `ARYTM_3:35` (`Th35`). -/
theorem th35 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    denominator x ≠ ∅ := by
  by_cases h : x ∈ ORDINAL1.omega
  · rw [(def9 hx).1 h]; exact ord_zero_ne_one.symm
  · rcases th29 hx with h1 | ⟨i, j, _, _, hEq, _, hj0, _⟩
    · exact (h h1).elim
    · unfold denominator; rw [ite_eq_right h, hEq, XTUPLE_0.snd_pair]; exact hj0

/-- `ARYTM_3:36` (`Th36`). -/
theorem th36 {x : TarskiSet.{u}} (hx : x ∈ RATplus) (h : x ∉ ORDINAL1.omega) :
    x = TARSKI.pair (numerator x) (denominator x) ∧ denominator x ≠ FUNCT_3.one := by
  rcases th29 hx with h1 | ⟨i, j, _, _, hEq, _, _, hj1⟩
  · exact (h h1).elim
  · unfold numerator denominator
    rw [ite_eq_right h, ite_eq_right h, hEq, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨rfl, hj1⟩

/-- `ARYTM_3:37` (`Th37`). -/
theorem th37 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    x ≠ ∅ ↔ numerator x ≠ ∅ := by
  by_cases h : x ∈ ORDINAL1.omega
  · rw [(def8 hx).1 h]
  · have hne : x ≠ ∅ := fun h0 => h (h0 ▸ lm1)
    constructor
    · intro _ hnum0
      have hrp := th34 hx
      rw [hnum0] at hrp
      have hd1 : denominator x = FUNCT_3.one := th3 (nat_ord (denominator_isNatural hx)) hrp
      exact (th36 hx h).2 hd1
    · intro _; exact hne

/-- `ARYTM_3:38`. -/
theorem th38 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    x ∈ ORDINAL1.omega ↔ denominator x = FUNCT_3.one := by
  constructor
  · exact (def9 hx).1
  · intro hd1
    apply Classical.byContradiction
    intro h
    exact (th36 hx h).2 hd1

/-- `ARYTM_3:def 10` (`i/j`, synonym `quotient(i,j)`). -/
noncomputable def quotient (i j : TarskiSet.{u}) : TarskiSet.{u} :=
  if j = ∅ then ∅
  else if RED j i = FUNCT_3.one then RED i j
  else TARSKI.pair (RED i j) (RED j i)

theorem def10 (i j : TarskiSet.{u}) :
    quotient i j =
      if j = ∅ then ∅
      else if RED j i = FUNCT_3.one then RED i j
      else TARSKI.pair (RED i j) (RED j i) := rfl

theorem quotient_mem_RATplus {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    quotient i j ∈ RATplus := by
  unfold quotient
  by_cases hj0 : j = ∅
  · rw [ite_eq_left hj0]; exact lm5 ∅ lm1
  · rw [ite_eq_right hj0]
    by_cases h1 : RED j i = FUNCT_3.one
    · rw [ite_eq_left h1]; exact lm5 _ (RED_isNatural hi hj)
    · rw [ite_eq_right h1]
      exact (th33 (RED_isNatural hi hj) (RED_isNatural hj hi)).mpr
        ⟨th22 hi hj (Or.inr hj0), th25 hi hj hj0, h1⟩

/-- `ARYTM_3:39` (`Th39`). -/
theorem th39 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    quotient (numerator x) (denominator x) = x := by
  unfold quotient
  rw [ite_eq_right (th35 hx)]
  have hnum := numerator_isNatural hx
  have hden := denominator_isNatural hx
  have hrp := th34 hx
  rw [th23 hnum hden hrp, th23 hden hnum (areRelativePrime_symm hrp)]
  by_cases h : x ∈ ORDINAL1.omega
  · rw [ite_eq_left ((th38 hx).mp h), (def8 hx).1 h]
  · rw [ite_eq_right (th36 hx h).2, ← (th36 hx h).1]

/-- `ARYTM_3:40` (`Th40`). -/
theorem th40 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    quotient (∅ : TarskiSet.{u}) b = ∅ ∧ quotient a FUNCT_3.one = a := by
  constructor
  · unfold quotient
    by_cases hb0 : b = ∅
    · rw [ite_eq_left hb0]
    · rw [ite_eq_right hb0, (th26 hb).2 hb0, ite_eq_left rfl, (th26 hb).1]
  · unfold quotient
    rw [ite_eq_right ord_zero_ne_one.symm, (th24 ha).2, ite_eq_left rfl, (th24 ha).1]

/-- `ARYTM_3:41` (`Th41`). -/
theorem th41 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (ha0 : a ≠ ∅) :
    quotient a a = FUNCT_3.one := by
  unfold quotient
  rw [ite_eq_right ha0, th27 ha ha0, ite_eq_left rfl]

/-- `ARYTM_3:42` (`Th42`). -/
theorem th42 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hb0 : b ≠ ∅) :
    numerator (quotient a b) = RED a b ∧ denominator (quotient a b) = RED b a := by
  have hq := quotient_mem_RATplus ha hb
  unfold quotient at hq ⊢
  rw [ite_eq_right hb0] at hq ⊢
  by_cases h1 : RED b a = FUNCT_3.one
  · rw [ite_eq_left h1] at hq ⊢
    have hmem : RED a b ∈ ORDINAL1.omega := RED_isNatural ha hb
    rw [(def8 hq).1 hmem, (def9 hq).1 hmem, h1]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h1] at hq ⊢
    have hnot : TARSKI.pair (RED a b) (RED b a) ∉ ORDINAL1.omega :=
      fun hm => th32 ⟨RED a b, RED b a, hm⟩
    unfold numerator denominator
    rw [ite_eq_right hnot, ite_eq_right hnot, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨rfl, rfl⟩

/-- `ARYTM_3:43` (`Th43`). -/
theorem th43 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hrp : areRelativePrime i j) (hj0 : j ≠ ∅) :
    numerator (quotient i j) = i ∧ denominator (quotient i j) = j := by
  have h := th42 hi hj hj0
  rw [th23 hi hj hrp, th23 hj hi (areRelativePrime_symm hrp)] at h
  exact h

/-- `ARYTM_3:44` (`Th44`). -/
theorem th44 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hc0 : c ≠ ∅) :
    quotient (a *ᵒ c) (b *ᵒ c) = quotient a b := by
  unfold quotient
  by_cases hb0 : b = ∅
  · subst hb0
    rw [mul_zero_left (nat_ord hc), ite_eq_left rfl, ite_eq_left rfl]
  · have hbc0 : b *ᵒ c ≠ ∅ := fun h => by
      rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hc) h with h1 | h2
      · exact hb0 h1
      · exact hc0 h2
    rw [ite_eq_right hbc0, ite_eq_right hb0, th28 ha hb hc hc0, th28 hb ha hc hc0]

/-- `ARYTM_3:45` (`Th45`). -/
theorem th45 {i j k l : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hj0 : j ≠ ∅) (hl0 : l ≠ ∅) :
    quotient i j = quotient k l ↔ i *ᵒ l = j *ᵒ k := by
  constructor
  · intro hEq
    have h1 := th42 hi hj hj0
    have h2 := th42 hk hl hl0
    have hred1 : RED i j = RED k l := by rw [← h1.1, hEq, h2.1]
    have hred2 : RED j i = RED l k := by rw [← h1.2, hEq, h2.2]
    have hij := hcf_isNatural i j
    have hkl := hcf_isNatural k l
    calc i *ᵒ l = (RED i j *ᵒ hcf i j) *ᵒ (RED l k *ᵒ hcf l k) := by
          rw [th21 hi hj, th21 hl hk]
      _ = RED k l *ᵒ hcf i j *ᵒ (RED j i *ᵒ hcf k l) := by
          rw [hred1, ← hred2, hcf_comm hl hk]
      _ = (RED j i *ᵒ hcf i j) *ᵒ (RED k l *ᵒ hcf k l) := by
          have hri := RED_isNatural hi hj
          have hrj := RED_isNatural hj hi
          have hrk := RED_isNatural hk hl
          rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrk hij)) (nat_ord hrj) (nat_ord hkl),
              ORDINAL3.mul_comm_natural hrk hij,
              ORDINAL3.th50 (nat_ord hij) (nat_ord hrk) (nat_ord hrj),
              ORDINAL3.mul_comm_natural hrk hrj,
              ← ORDINAL3.th50 (nat_ord hij) (nat_ord hrj) (nat_ord hrk),
              ORDINAL3.mul_comm_natural hij hrj,
              ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hij)) (nat_ord hrk) (nat_ord hkl)]
      _ = j *ᵒ k := by
          rw [hcf_comm hi hj, th21 hj hi, th21 hk hl]
  · intro hEq
    calc quotient i j = quotient (i *ᵒ l) (j *ᵒ l) := (th44 hi hj hl hl0).symm
      _ = quotient (j *ᵒ k) (j *ᵒ l) := by rw [hEq]
      _ = quotient (k *ᵒ j) (l *ᵒ j) := by
          rw [ORDINAL3.mul_comm_natural hj hk, ORDINAL3.mul_comm_natural hj hl]
      _ = quotient k l := th44 hk hl hj hj0

/-- `ARYTM_3:def 11` (`x + y`). -/
noncomputable def add (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  quotient ((numerator x *ᵒ denominator y) +ᵒ (numerator y *ᵒ denominator x))
           (denominator x *ᵒ denominator y)

theorem def11 (x y : TarskiSet.{u}) :
    add x y =
      quotient ((numerator x *ᵒ denominator y) +ᵒ (numerator y *ᵒ denominator x))
               (denominator x *ᵒ denominator y) := rfl

theorem add_mem_RATplus {x y : TarskiSet.{u}} (hx : x ∈ RATplus) (hy : y ∈ RATplus) :
    add x y ∈ RATplus :=
  quotient_mem_RATplus
    (ORDINAL2.add_natural
      (ORDINAL3.mul_natural (numerator_isNatural hx) (denominator_isNatural hy))
      (ORDINAL3.mul_natural (numerator_isNatural hy) (denominator_isNatural hx)))
    (ORDINAL3.mul_natural (denominator_isNatural hx) (denominator_isNatural hy))

theorem add_comm {x y : TarskiSet.{u}} (hx : x ∈ RATplus) (hy : y ∈ RATplus) :
    add x y = add y x := by
  unfold add
  rw [ORDINAL3.add_comm_natural
        (ORDINAL3.mul_natural (numerator_isNatural hx) (denominator_isNatural hy))
        (ORDINAL3.mul_natural (numerator_isNatural hy) (denominator_isNatural hx)),
      ORDINAL3.mul_comm_natural (denominator_isNatural hx) (denominator_isNatural hy)]

/-- `ARYTM_3:def 12` (`x *' y`). -/
noncomputable def mul (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  quotient (numerator x *ᵒ numerator y) (denominator x *ᵒ denominator y)

theorem def12 (x y : TarskiSet.{u}) :
    mul x y = quotient (numerator x *ᵒ numerator y) (denominator x *ᵒ denominator y) := rfl

theorem mul_mem_RATplus {x y : TarskiSet.{u}} (hx : x ∈ RATplus) (hy : y ∈ RATplus) :
    mul x y ∈ RATplus :=
  quotient_mem_RATplus
    (ORDINAL3.mul_natural (numerator_isNatural hx) (numerator_isNatural hy))
    (ORDINAL3.mul_natural (denominator_isNatural hx) (denominator_isNatural hy))

theorem mul_comm {x y : TarskiSet.{u}} (hx : x ∈ RATplus) (hy : y ∈ RATplus) :
    mul x y = mul y x := by
  unfold mul
  rw [ORDINAL3.mul_comm_natural (numerator_isNatural hx) (numerator_isNatural hy),
      ORDINAL3.mul_comm_natural (denominator_isNatural hx) (denominator_isNatural hy)]

/-- `ARYTM_3:46` (`Th46`). -/
theorem th46 {i j k l : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hj0 : j ≠ ∅) (hl0 : l ≠ ∅) :
    add (quotient i j) (quotient k l) = quotient ((i *ᵒ l) +ᵒ (j *ᵒ k)) (j *ᵒ l) := by
  unfold add
  have h1 := th42 hi hj hj0
  have h2 := th42 hk hl hl0
  rw [h1.1, h1.2, h2.1, h2.2]
  have hri := RED_isNatural hi hj
  have hrj := RED_isNatural hj hi
  have hrk := RED_isNatural hk hl
  have hrl := RED_isNatural hl hk
  have hrj0 : RED j i ≠ ∅ := th25 hi hj hj0
  have hrl0 : RED l k ≠ ∅ := th25 hk hl hl0
  have hjl0 : j *ᵒ l ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord hj) (nat_ord hl) h with h' | h'
    · exact hj0 h'
    · exact hl0 h'
  have hrjl0 : RED j i *ᵒ RED l k ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord hrj) (nat_ord hrl) h with h' | h'
    · exact hrj0 h'
    · exact hrl0 h'
  rw [th45
    (ORDINAL2.add_natural (ORDINAL3.mul_natural hri hrl) (ORDINAL3.mul_natural hrk hrj))
    (ORDINAL3.mul_natural hrj hrl)
    (ORDINAL2.add_natural (ORDINAL3.mul_natural hi hl) (ORDINAL3.mul_natural hj hk))
    (ORDINAL3.mul_natural hj hl) hrjl0 hjl0]
  have hij := hcf_isNatural i j
  have hkl := hcf_isNatural k l
  have hiEq : i = RED i j *ᵒ hcf i j := (th21 hi hj).symm
  have hjEq : j = RED j i *ᵒ hcf i j := by rw [hcf_comm hi hj]; exact (th21 hj hi).symm
  have hkEq : k = RED k l *ᵒ hcf k l := (th21 hk hl).symm
  have hlEq : l = RED l k *ᵒ hcf k l := by rw [hcf_comm hk hl]; exact (th21 hl hk).symm
  -- Multiply out using distributivity, associativity, commutativity on natural ordinals
  rw [ORDINAL3.th46 (nat_ord (ORDINAL3.mul_natural hri hrl))
                    (nat_ord (ORDINAL3.mul_natural hrk hrj))
                    (nat_ord (ORDINAL3.mul_natural hj hl)),
      mul_left_distrib_nat (ORDINAL3.mul_natural hrj hrl)
                           (ORDINAL3.mul_natural hi hl)
                           (ORDINAL3.mul_natural hj hk)]
  -- Both sums have matching first and second summands!
  have hterm1 : (RED i j *ᵒ RED l k) *ᵒ (j *ᵒ l) = (RED j i *ᵒ RED l k) *ᵒ (i *ᵒ l) := by
    have hij_eq : RED i j *ᵒ j = RED j i *ᵒ i := by
      calc RED i j *ᵒ j = RED i j *ᵒ (RED j i *ᵒ hcf i j) := congrArg (RED i j *ᵒ ·) hjEq
        _ = (RED i j *ᵒ RED j i) *ᵒ hcf i j := (ORDINAL3.th50 (nat_ord hri) (nat_ord hrj) (nat_ord hij)).symm
        _ = (RED j i *ᵒ RED i j) *ᵒ hcf i j := by rw [ORDINAL3.mul_comm_natural hri hrj]
        _ = RED j i *ᵒ (RED i j *ᵒ hcf i j) := ORDINAL3.th50 (nat_ord hrj) (nat_ord hri) (nat_ord hij)
        _ = RED j i *ᵒ i := congrArg (RED j i *ᵒ ·) hiEq.symm
    calc (RED i j *ᵒ RED l k) *ᵒ (j *ᵒ l)
        = (RED i j *ᵒ j) *ᵒ (RED l k *ᵒ l) := by
          rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hri hrl)) (nat_ord hj) (nat_ord hl),
              ORDINAL3.th50 (nat_ord hri) (nat_ord hrl) (nat_ord hj),
              ORDINAL3.mul_comm_natural hrl hj,
              ← ORDINAL3.th50 (nat_ord hri) (nat_ord hj) (nat_ord hrl),
              ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hri hj)) (nat_ord hrl) (nat_ord hl)]
      _ = (RED j i *ᵒ i) *ᵒ (RED l k *ᵒ l) := by rw [hij_eq]
      _ = (RED j i *ᵒ RED l k) *ᵒ (i *ᵒ l) := by
          rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hi)) (nat_ord hrl) (nat_ord hl),
              ORDINAL3.th50 (nat_ord hrj) (nat_ord hi) (nat_ord hrl),
              ORDINAL3.mul_comm_natural hi hrl,
              ← ORDINAL3.th50 (nat_ord hrj) (nat_ord hrl) (nat_ord hi),
              ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hrl)) (nat_ord hi) (nat_ord hl)]
  have hterm2 : (RED k l *ᵒ RED j i) *ᵒ (j *ᵒ l) = (RED j i *ᵒ RED l k) *ᵒ (j *ᵒ k) := by
    have hkl_eq : RED k l *ᵒ l = RED l k *ᵒ k := by
      calc RED k l *ᵒ l = RED k l *ᵒ (RED l k *ᵒ hcf k l) := congrArg (RED k l *ᵒ ·) hlEq
        _ = (RED k l *ᵒ RED l k) *ᵒ hcf k l := (ORDINAL3.th50 (nat_ord hrk) (nat_ord hrl) (nat_ord hkl)).symm
        _ = (RED l k *ᵒ RED k l) *ᵒ hcf k l := by rw [ORDINAL3.mul_comm_natural hrk hrl]
        _ = RED l k *ᵒ (RED k l *ᵒ hcf k l) := ORDINAL3.th50 (nat_ord hrl) (nat_ord hrk) (nat_ord hkl)
        _ = RED l k *ᵒ k := congrArg (RED l k *ᵒ ·) hkEq.symm
    calc (RED k l *ᵒ RED j i) *ᵒ (j *ᵒ l)
        = (RED j i *ᵒ j) *ᵒ (RED k l *ᵒ l) := by
          rw [ORDINAL3.mul_comm_natural hrk hrj,
              ← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hrk)) (nat_ord hj) (nat_ord hl),
              ORDINAL3.th50 (nat_ord hrj) (nat_ord hrk) (nat_ord hj),
              ORDINAL3.mul_comm_natural hrk hj,
              ← ORDINAL3.th50 (nat_ord hrj) (nat_ord hj) (nat_ord hrk),
              ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hj)) (nat_ord hrk) (nat_ord hl)]
      _ = (RED j i *ᵒ j) *ᵒ (RED l k *ᵒ k) := by rw [hkl_eq]
      _ = (RED j i *ᵒ RED l k) *ᵒ (j *ᵒ k) := by
          rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hj)) (nat_ord hrl) (nat_ord hk),
              ORDINAL3.th50 (nat_ord hrj) (nat_ord hj) (nat_ord hrl),
              ORDINAL3.mul_comm_natural hj hrl,
              ← ORDINAL3.th50 (nat_ord hrj) (nat_ord hrl) (nat_ord hj),
              ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hrl)) (nat_ord hj) (nat_ord hk)]
  rw [hterm1, hterm2]

/-- `ARYTM_3:47` (`Th47`). -/
theorem th47 {i j k : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hk : ORDINAL1.isNatural k)
    (hk0 : k ≠ ∅) :
    add (quotient i k) (quotient j k) = quotient (i +ᵒ j) k := by
  rw [th46 hi hk hj hk hk0 hk0,
      ORDINAL3.mul_comm_natural hk hj,
      ← ORDINAL3.th46 (nat_ord hi) (nat_ord hj) (nat_ord hk),
      th44 (ORDINAL2.add_natural hi hj) hk hk hk0]

/-- Registration: empty element of `RAT+` exists, and redefinitions of `∅` and `one`. -/
theorem empty_mem_RATplus : (∅ : TarskiSet.{u}) ∈ RATplus := lm5 ∅ lm1
theorem one_mem_RATplus : (one : TarskiSet.{u}) ∈ RATplus := lm5 FUNCT_3.one lm2

/-- `ARYTM_3:48` (`Th48`). -/
theorem th48 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    mul x (∅ : TarskiSet.{u}) = ∅ := by
  unfold mul
  rw [(def8 empty_mem_RATplus).1 lm1, mul_zero_right (nat_ord (numerator_isNatural hx))]
  exact (th40 (numerator_isNatural hx)
    (ORDINAL3.mul_natural (denominator_isNatural hx) (denominator_isNatural empty_mem_RATplus))).1

/-- `ARYTM_3:49` (`Th49`). -/
theorem th49 {i j k l : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l) :
    mul (quotient i j) (quotient k l) = quotient (i *ᵒ k) (j *ᵒ l) := by
  by_cases hj0 : j = ∅
  · subst hj0
    have hq1 : quotient i (∅ : TarskiSet.{u}) = ∅ := by unfold quotient; rw [ite_eq_left rfl]
    have hq2 : quotient (i *ᵒ k) ((∅ : TarskiSet.{u}) *ᵒ l) = ∅ := by
      rw [mul_zero_left (nat_ord hl)]; unfold quotient; rw [ite_eq_left rfl]
    rw [hq1, hq2, mul_comm empty_mem_RATplus (quotient_mem_RATplus hk hl)]
    exact th48 (quotient_mem_RATplus hk hl)
  · by_cases hl0 : l = ∅
    · subst hl0
      have hq1 : quotient k (∅ : TarskiSet.{u}) = ∅ := by unfold quotient; rw [ite_eq_left rfl]
      have hq2 : quotient (i *ᵒ k) (j *ᵒ (∅ : TarskiSet.{u})) = ∅ := by
        rw [mul_zero_right (nat_ord hj)]; unfold quotient; rw [ite_eq_left rfl]
      rw [hq1, hq2]
      exact th48 (quotient_mem_RATplus hi hj)
    · unfold mul
      have h1 := th42 hi hj hj0
      have h2 := th42 hk hl hl0
      rw [h1.1, h1.2, h2.1, h2.2]
      have hri := RED_isNatural hi hj
      have hrj := RED_isNatural hj hi
      have hrk := RED_isNatural hk hl
      have hrl := RED_isNatural hl hk
      have hjl0 : j *ᵒ l ≠ ∅ := fun h => by
        rcases ORDINAL3.th31 (nat_ord hj) (nat_ord hl) h with h' | h'
        · exact hj0 h'
        · exact hl0 h'
      have hrjl0 : RED j i *ᵒ RED l k ≠ ∅ := fun h => by
        rcases ORDINAL3.th31 (nat_ord hrj) (nat_ord hrl) h with h' | h'
        · exact th25 hi hj hj0 h'
        · exact th25 hk hl hl0 h'
      rw [th45 (ORDINAL3.mul_natural hri hrk) (ORDINAL3.mul_natural hrj hrl)
               (ORDINAL3.mul_natural hi hk) (ORDINAL3.mul_natural hj hl) hrjl0 hjl0]
      have hij := hcf_isNatural i j
      have hkl := hcf_isNatural k l
      have hij_eq : RED i j *ᵒ j = RED j i *ᵒ i := by
        have h1' := th21 hi hj
        have h2' : RED j i *ᵒ hcf i j = j := by rw [hcf_comm hi hj]; exact th21 hj hi
        calc RED i j *ᵒ j = RED i j *ᵒ (RED j i *ᵒ hcf i j) := by rw [h2']
          _ = (RED i j *ᵒ RED j i) *ᵒ hcf i j := (ORDINAL3.th50 (nat_ord hri) (nat_ord hrj) (nat_ord hij)).symm
          _ = (RED j i *ᵒ RED i j) *ᵒ hcf i j := by rw [ORDINAL3.mul_comm_natural hri hrj]
          _ = RED j i *ᵒ (RED i j *ᵒ hcf i j) := ORDINAL3.th50 (nat_ord hrj) (nat_ord hri) (nat_ord hij)
          _ = RED j i *ᵒ i := by rw [h1']
      have hkl_eq : RED k l *ᵒ l = RED l k *ᵒ k := by
        have h1' := th21 hk hl
        have h2' : RED l k *ᵒ hcf k l = l := by rw [hcf_comm hk hl]; exact th21 hl hk
        calc RED k l *ᵒ l = RED k l *ᵒ (RED l k *ᵒ hcf k l) := by rw [h2']
          _ = (RED k l *ᵒ RED l k) *ᵒ hcf k l := (ORDINAL3.th50 (nat_ord hrk) (nat_ord hrl) (nat_ord hkl)).symm
          _ = (RED l k *ᵒ RED k l) *ᵒ hcf k l := by rw [ORDINAL3.mul_comm_natural hrk hrl]
          _ = RED l k *ᵒ (RED k l *ᵒ hcf k l) := ORDINAL3.th50 (nat_ord hrl) (nat_ord hrk) (nat_ord hkl)
          _ = RED l k *ᵒ k := by rw [h1']
      calc (RED i j *ᵒ RED k l) *ᵒ (j *ᵒ l)
          = (RED i j *ᵒ j) *ᵒ (RED k l *ᵒ l) := by
            rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hri hrk)) (nat_ord hj) (nat_ord hl),
                ORDINAL3.th50 (nat_ord hri) (nat_ord hrk) (nat_ord hj),
                ORDINAL3.mul_comm_natural hrk hj,
                ← ORDINAL3.th50 (nat_ord hri) (nat_ord hj) (nat_ord hrk),
                ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hri hj)) (nat_ord hrk) (nat_ord hl)]
        _ = (RED j i *ᵒ i) *ᵒ (RED l k *ᵒ k) := by rw [hij_eq, hkl_eq]
        _ = (RED j i *ᵒ RED l k) *ᵒ (i *ᵒ k) := by
            rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hi)) (nat_ord hrl) (nat_ord hk),
                ORDINAL3.th50 (nat_ord hrj) (nat_ord hi) (nat_ord hrl),
                ORDINAL3.mul_comm_natural hi hrl,
                ← ORDINAL3.th50 (nat_ord hrj) (nat_ord hrl) (nat_ord hi),
                ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hrj hrl)) (nat_ord hi) (nat_ord hk)]

/-- `ARYTM_3:50` (`Th50`). -/
theorem th50 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    add x (∅ : TarskiSet.{u}) = x := by
  unfold add
  rw [(def8 empty_mem_RATplus).1 lm1, (def9 empty_mem_RATplus).1 lm1,
      mul_one_right (nat_ord (numerator_isNatural hx)),
      mul_zero_left (nat_ord (denominator_isNatural hx)),
      add_zero_right (nat_ord (numerator_isNatural hx)),
      mul_one_right (nat_ord (denominator_isNatural hx))]
  exact th39 hx

/-- `ARYTM_3:51` (`Th51`). -/
theorem th51 {x y z : TarskiSet.{u}}
    (hx : x ∈ RATplus) (hy : y ∈ RATplus) (hz : z ∈ RATplus) :
    add (add x y) z = add x (add y z) := by
  have hx' := (th39 hx).symm
  have hy' := (th39 hy).symm
  have hz' := (th39 hz).symm
  generalize numerator x = a, denominator x = b at hx'
  generalize numerator y = c, denominator y = d at hy'
  generalize numerator z = e, denominator z = f at hz'
  -- Actually simpler: keep the naturals directly!
  clear hx' hy' hz' a b c d e f
  let a := numerator x; let b := denominator x
  let c := numerator y; let d := denominator y
  let e := numerator z; let f := denominator z
  have ha := numerator_isNatural hx; have hb := denominator_isNatural hx; have hb0 := th35 hx
  have hc := numerator_isNatural hy; have hd := denominator_isNatural hy; have hd0 := th35 hy
  have he := numerator_isNatural hz; have hf := denominator_isNatural hz; have hf0 := th35 hz
  have hbd0 : b *ᵒ d ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hd) h with h' | h'
    · exact hb0 h'
    · exact hd0 h'
  have hdf0 : d *ᵒ f ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord hd) (nat_ord hf) h with h' | h'
    · exact hd0 h'
    · exact hf0 h'
  rw [← th39 hx, ← th39 hy, ← th39 hz]
  change add (add (quotient a b) (quotient c d)) (quotient e f) =
         add (quotient a b) (add (quotient c d) (quotient e f))
  rw [th46 ha hb hc hd hb0 hd0,
      th46 (ORDINAL2.add_natural (ORDINAL3.mul_natural ha hd) (ORDINAL3.mul_natural hb hc))
           (ORDINAL3.mul_natural hb hd) he hf hbd0 hf0,
      th46 hc hd he hf hd0 hf0,
      th46 ha hb
           (ORDINAL2.add_natural (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he))
           (ORDINAL3.mul_natural hd hf) hb0 hdf0]
  rw [ORDINAL3.th46 (nat_ord (ORDINAL3.mul_natural ha hd)) (nat_ord (ORDINAL3.mul_natural hb hc)) (nat_ord hf),
      mul_left_distrib_nat hb (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he),
      ORDINAL3.th50 (nat_ord ha) (nat_ord hd) (nat_ord hf),
      ORDINAL3.th50 (nat_ord hb) (nat_ord hc) (nat_ord hf),
      ORDINAL3.th50 (nat_ord hb) (nat_ord hd) (nat_ord he),
      ORDINAL3.th50 (nat_ord hb) (nat_ord hd) (nat_ord hf),
      ORDINAL3.th30
        (nat_ord (ORDINAL3.mul_natural ha (ORDINAL3.mul_natural hd hf)))
        (nat_ord (ORDINAL3.mul_natural hb (ORDINAL3.mul_natural hc hf)))
        (nat_ord (ORDINAL3.mul_natural hb (ORDINAL3.mul_natural hd he)))]

/-- `ARYTM_3:52` (`Th52`). -/
theorem th52 {x y z : TarskiSet.{u}}
    (hx : x ∈ RATplus) (hy : y ∈ RATplus) (hz : z ∈ RATplus) :
    mul (mul x y) z = mul x (mul y z) := by
  let a := numerator x; let b := denominator x
  let c := numerator y; let d := denominator y
  let e := numerator z; let f := denominator z
  have ha := numerator_isNatural hx; have hb := denominator_isNatural hx
  have hc := numerator_isNatural hy; have hd := denominator_isNatural hy
  have he := numerator_isNatural hz; have hf := denominator_isNatural hz
  rw [← th39 hx, ← th39 hy, ← th39 hz]
  change mul (mul (quotient a b) (quotient c d)) (quotient e f) =
         mul (quotient a b) (mul (quotient c d) (quotient e f))
  rw [th49 ha hb hc hd, th49 (ORDINAL3.mul_natural ha hc) (ORDINAL3.mul_natural hb hd) he hf,
      th49 hc hd he hf, th49 ha hb (ORDINAL3.mul_natural hc he) (ORDINAL3.mul_natural hd hf),
      ORDINAL3.th50 (nat_ord ha) (nat_ord hc) (nat_ord he),
      ORDINAL3.th50 (nat_ord hb) (nat_ord hd) (nat_ord hf)]

/-- `ARYTM_3:53` (`Th53`). -/
theorem th53 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    mul x one = x := by
  unfold mul
  have h1 : (one : TarskiSet.{u}) ∈ ORDINAL1.omega := lm2
  rw [(def8 one_mem_RATplus).1 h1, (def9 one_mem_RATplus).1 h1,
      def1, mul_one_right (nat_ord (numerator_isNatural hx)),
      mul_one_right (nat_ord (denominator_isNatural hx))]
  exact th39 hx


/-- `ARYTM_3:54` (`Th54`). -/
theorem th54 {x : TarskiSet.{u}} (hx : x ∈ RATplus) (hx0 : x ≠ ∅) :
    ∃ y, y ∈ RATplus ∧ mul x y = FUNCT_3.one := by
  let y := quotient (denominator x) (numerator x)
  have hy : y ∈ RATplus := quotient_mem_RATplus (denominator_isNatural hx) (numerator_isNatural hx)
  refine ⟨y, hy, ?_⟩
  rw [← th39 hx]
  change mul (quotient (numerator x) (denominator x)) (quotient (denominator x) (numerator x)) = FUNCT_3.one
  rw [th49 (numerator_isNatural hx) (denominator_isNatural hx)
           (denominator_isNatural hx) (numerator_isNatural hx),
      ORDINAL3.mul_comm_natural (denominator_isNatural hx) (numerator_isNatural hx)]
  have hne : numerator x *ᵒ denominator x ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord (numerator_isNatural hx)) (nat_ord (denominator_isNatural hx)) h with h1 | h2
    · exact (th37 hx).mp hx0 h1
    · exact th35 hx h2
  exact th41 (ORDINAL3.mul_natural (numerator_isNatural hx) (denominator_isNatural hx)) hne

/-- `ARYTM_3:55` (`Th55`). -/
theorem th55 {x y : TarskiSet.{u}} (hx : x ∈ RATplus) (hy : y ∈ RATplus) (hx0 : x ≠ ∅) :
    ∃ z, z ∈ RATplus ∧ y = mul x z := by
  obtain ⟨x', hx', hxx'⟩ := th54 hx hx0
  refine ⟨mul x' y, mul_mem_RATplus hx' hy, ?_⟩
  rw [← th52 hx hx' hy, hxx', ← def1, mul_comm one_mem_RATplus hy]
  exact (th53 hy).symm

/-- `ARYTM_3:56` (`Th56`). -/
theorem th56 {x y z : TarskiSet.{u}}
    (hx : x ∈ RATplus) (hy : y ∈ RATplus) (hz : z ∈ RATplus)
    (hx0 : x ≠ ∅) (h : mul x y = mul x z) : y = z := by
  obtain ⟨x', hx', hxx'⟩ := th54 hx hx0
  have h1 : mul x' (mul x y) = mul x' (mul x z) := congrArg (mul x') h
  rw [← th52 hx' hx hy, ← th52 hx' hx hz, mul_comm hx' hx, hxx', ← def1,
      mul_comm one_mem_RATplus hy, mul_comm one_mem_RATplus hz,
      th53 hy, th53 hz] at h1
  exact h1

/-- `ARYTM_3:57` (`Th57`). -/
theorem th57 {x y z : TarskiSet.{u}}
    (hx : x ∈ RATplus) (hy : y ∈ RATplus) (hz : z ∈ RATplus) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  let a := numerator x; let b := denominator x
  let c := numerator y; let d := denominator y
  let e := numerator z; let f := denominator z
  have ha := numerator_isNatural hx; have hb := denominator_isNatural hx; have hb0 := th35 hx
  have hc := numerator_isNatural hy; have hd := denominator_isNatural hy; have hd0 := th35 hy
  have he := numerator_isNatural hz; have hf := denominator_isNatural hz; have hf0 := th35 hz
  have hbd0 : b *ᵒ d ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hd) h with h' | h'
    · exact hb0 h'
    · exact hd0 h'
  have hbf0 : b *ᵒ f ≠ ∅ := fun h => by
    rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hf) h with h' | h'
    · exact hb0 h'
    · exact hf0 h'
  rw [← th39 hx, ← th39 hy, ← th39 hz]
  change mul (quotient a b) (add (quotient c d) (quotient e f)) =
         add (mul (quotient a b) (quotient c d)) (mul (quotient a b) (quotient e f))
  rw [th46 hc hd he hf hd0 hf0,
      th49 ha hb (ORDINAL2.add_natural (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he))
           (ORDINAL3.mul_natural hd hf),
      th49 ha hb hc hd, th49 ha hb he hf,
      th46 (ORDINAL3.mul_natural ha hc) (ORDINAL3.mul_natural hb hd)
           (ORDINAL3.mul_natural ha he) (ORDINAL3.mul_natural hb hf) hbd0 hbf0]
  -- Cancel one factor of b from RHS using th44!
  have hnum_eq : ((a *ᵒ c) *ᵒ (b *ᵒ f)) +ᵒ ((b *ᵒ d) *ᵒ (a *ᵒ e)) =
      (a *ᵒ ((c *ᵒ f) +ᵒ (d *ᵒ e))) *ᵒ b := by
    rw [mul_left_distrib_nat ha (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he),
        ORDINAL3.th46 (nat_ord (ORDINAL3.mul_natural ha (ORDINAL3.mul_natural hc hf)))
                      (nat_ord (ORDINAL3.mul_natural ha (ORDINAL3.mul_natural hd he))) (nat_ord hb)]
    have h1 : (a *ᵒ c) *ᵒ (b *ᵒ f) = (a *ᵒ (c *ᵒ f)) *ᵒ b := by
      rw [ORDINAL3.mul_comm_natural hb hf,
          ← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural ha hc)) (nat_ord hf) (nat_ord hb),
          ORDINAL3.th50 (nat_ord ha) (nat_ord hc) (nat_ord hf)]
    have h2 : (b *ᵒ d) *ᵒ (a *ᵒ e) = (a *ᵒ (d *ᵒ e)) *ᵒ b := by
      rw [ORDINAL3.mul_comm_natural hb hd,
          ORDINAL3.th50 (nat_ord hd) (nat_ord hb) (nat_ord (ORDINAL3.mul_natural ha he)),
          ORDINAL3.mul_comm_natural hb (ORDINAL3.mul_natural ha he),
          ← ORDINAL3.th50 (nat_ord hd) (nat_ord (ORDINAL3.mul_natural ha he)) (nat_ord hb),
          ORDINAL3.mul_comm_natural hd (ORDINAL3.mul_natural ha he),
          ORDINAL3.th50 (nat_ord ha) (nat_ord he) (nat_ord hd),
          ORDINAL3.mul_comm_natural he hd]
    rw [h1, h2]
  have hden_eq : (b *ᵒ d) *ᵒ (b *ᵒ f) = (b *ᵒ (d *ᵒ f)) *ᵒ b := by
    rw [ORDINAL3.mul_comm_natural hb hf,
        ← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hb hd)) (nat_ord hf) (nat_ord hb),
        ORDINAL3.th50 (nat_ord hb) (nat_ord hd) (nat_ord hf)]
  rw [hnum_eq, hden_eq,
      th44 (ORDINAL3.mul_natural ha (ORDINAL2.add_natural (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he)))
           (ORDINAL3.mul_natural hb (ORDINAL3.mul_natural hd hf)) hb hb0]

/-- `ARYTM_3:58` (`Th58`). -/
theorem th58 {i j : TarskiSet.{u}}
    (hi : i ∈ RATplus) (hj : j ∈ RATplus)
    (hiOrd : ORDINAL1.isOrdinal i) (hjOrd : ORDINAL1.isOrdinal j) :
    add i j = i +ᵒ j := by
  have hiNat : ORDINAL1.isNatural i := th31 hiOrd hi
  have hjNat : ORDINAL1.isNatural j := th31 hjOrd hj
  unfold add
  rw [(def8 hi).1 hiNat, (def8 hj).1 hjNat, (def9 hi).1 hiNat, (def9 hj).1 hjNat,
      mul_one_right hiOrd, mul_one_right hjOrd, mul_one_right (nat_ord one_isNatural)]
  exact (th40 (ORDINAL2.add_natural hiNat hjNat) one_isNatural).2

/-- `ARYTM_3:59`. -/
theorem th59 {i j : TarskiSet.{u}}
    (hi : i ∈ RATplus) (hj : j ∈ RATplus)
    (hiOrd : ORDINAL1.isOrdinal i) (hjOrd : ORDINAL1.isOrdinal j) :
    mul i j = i *ᵒ j := by
  have hiNat : ORDINAL1.isNatural i := th31 hiOrd hi
  have hjNat : ORDINAL1.isNatural j := th31 hjOrd hj
  unfold mul
  rw [(def8 hi).1 hiNat, (def8 hj).1 hjNat, (def9 hi).1 hiNat, (def9 hj).1 hjNat,
      mul_one_right (nat_ord one_isNatural)]
  exact (th40 (ORDINAL3.mul_natural hiNat hjNat) one_isNatural).2

/-- `ARYTM_3:60` (`Th60`). -/
theorem th60 {x : TarskiSet.{u}} (hx : x ∈ RATplus) :
    ∃ y, y ∈ RATplus ∧ x = add y y := by
  let two := ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u})
  have htwoNat : ORDINAL1.isNatural two := two_isNatural
  have htwoMem : two ∈ RATplus := lm5 two htwoNat
  have htwoNe : two ≠ ∅ := by
    intro h
    have hmem : (FUNCT_3.one : TarskiSet.{u}) ∈ two := ORDINAL1.th6 FUNCT_3.one
    rw [h] at hmem
    exact (XBOOLE_0.empty_iff _).mp hmem
  obtain ⟨y, hy, hxy⟩ := th55 htwoMem hx htwoNe
  refine ⟨y, hy, ?_⟩
  have htwoEq : two = add one one := by
    rw [th58 one_mem_RATplus one_mem_RATplus (nat_ord one_isNatural) (nat_ord one_isNatural)]
    exact (ORDINAL2.th31 (nat_ord one_isNatural)).symm
  rw [hxy, htwoEq, mul_comm (add_mem_RATplus one_mem_RATplus one_mem_RATplus) hy,
      th57 hy one_mem_RATplus one_mem_RATplus, th53 hy]

/-- `ARYTM_3:def 13` (`x <=' y`) and antonym `y < x` (`lt`). -/
def le (x y : TarskiSet.{u}) : Prop :=
  ∃ z, z ∈ RATplus ∧ y = add x z

theorem def13 (x y : TarskiSet.{u}) :
    le x y ↔ ∃ z, z ∈ RATplus ∧ y = add x z := Iff.rfl

/-- Antonym `x < y` for `y <=' x`. -/
def lt (x y : TarskiSet.{u}) : Prop := ¬ le y x

theorem lt_def (x y : TarskiSet.{u}) : lt x y ↔ ¬ le y x := Iff.rfl

/-- Connectedness of `le` on `RAT+`. -/
theorem le_connected {x y : TarskiSet.{u}} (hx : x ∈ RATplus) (hy : y ∈ RATplus) :
    le x y ∨ le y x := by
  let a := numerator x; let b := denominator x
  let c := numerator y; let d := denominator y
  have ha := numerator_isNatural hx; have hb := denominator_isNatural hx; have hb0 := th35 hx
  have hc := numerator_isNatural hy; have hd := denominator_isNatural hy; have hd0 := th35 hy
  have had := ORDINAL3.mul_natural ha hd
  have hbc := ORDINAL3.mul_natural hb hc
  rcases ORDINAL1.th15 (nat_ord had) (nat_ord hbc) with hsub | hsub
  · left
    obtain ⟨k, hkOrd, hkEq⟩ := ORDINAL3.th27 (nat_ord had) (nat_ord hbc) hsub
    have hkNat : ORDINAL1.isNatural k := (ORDINAL3.th74 (nat_ord had) hkOrd (hkEq ▸ hbc)).2
    refine ⟨quotient k (b *ᵒ d), quotient_mem_RATplus hkNat (ORDINAL3.mul_natural hb hd), ?_⟩
    rw [← th39 hx, ← th39 hy]
    change quotient c d = add (quotient a b) (quotient k (b *ᵒ d))
    have hbd0 : b *ᵒ d ≠ ∅ := fun h => by
      rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hd) h with h' | h'
      · exact hb0 h'
      · exact hd0 h'
    rw [th46 ha hb hkNat (ORDINAL3.mul_natural hb hd) hb0 hbd0,
        th45 hc hd
          (ORDINAL2.add_natural (ORDINAL3.mul_natural ha (ORDINAL3.mul_natural hb hd)) (ORDINAL3.mul_natural hb hkNat))
          (ORDINAL3.mul_natural hb (ORDINAL3.mul_natural hb hd)) hd0
          (fun h => by rcases ORDINAL3.th31 (nat_ord hb) (nat_ord (ORDINAL3.mul_natural hb hd)) h with h' | h'
                       · exact hb0 h'
                       · exact hbd0 h')]
    have h1 : a *ᵒ (b *ᵒ d) +ᵒ b *ᵒ k = b *ᵒ (b *ᵒ c) := by
      have ha' : a *ᵒ (b *ᵒ d) = b *ᵒ (a *ᵒ d) := by
        rw [← ORDINAL3.th50 (nat_ord ha) (nat_ord hb) (nat_ord hd),
            ORDINAL3.mul_comm_natural ha hb,
            ORDINAL3.th50 (nat_ord hb) (nat_ord ha) (nat_ord hd)]
      rw [ha', ← mul_left_distrib_nat hb had hkNat, ← hkEq]
    rw [h1]
    calc c *ᵒ (b *ᵒ (b *ᵒ d)) = (b *ᵒ (b *ᵒ c)) *ᵒ d := by
          rw [ORDINAL3.mul_comm_natural hc (ORDINAL3.mul_natural hb (ORDINAL3.mul_natural hb hd)),
              ORDINAL3.th50 (nat_ord hb) (nat_ord (ORDINAL3.mul_natural hb hd)) (nat_ord hc),
              ORDINAL3.th50 (nat_ord hb) (nat_ord hd) (nat_ord hc),
              ORDINAL3.mul_comm_natural hd hc,
              ← ORDINAL3.th50 (nat_ord hb) (nat_ord hc) (nat_ord hd),
              ← ORDINAL3.th50 (nat_ord hb) (nat_ord (ORDINAL3.mul_natural hb hc)) (nat_ord hd)]
      _ = d *ᵒ (b *ᵒ (b *ᵒ c)) := ORDINAL3.mul_comm_natural (ORDINAL3.mul_natural hb hbc) hd
  · right
    obtain ⟨k, hkOrd, hkEq⟩ := ORDINAL3.th27 (nat_ord hbc) (nat_ord had) hsub
    have hkNat : ORDINAL1.isNatural k := (ORDINAL3.th74 (nat_ord hbc) hkOrd (hkEq ▸ had)).2
    refine ⟨quotient k (b *ᵒ d), quotient_mem_RATplus hkNat (ORDINAL3.mul_natural hb hd), ?_⟩
    rw [← th39 hx, ← th39 hy]
    change quotient a b = add (quotient c d) (quotient k (b *ᵒ d))
    have hbd0 : b *ᵒ d ≠ ∅ := fun h => by
      rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hd) h with h' | h'
      · exact hb0 h'
      · exact hd0 h'
    rw [th46 hc hd hkNat (ORDINAL3.mul_natural hb hd) hd0 hbd0,
        th45 ha hb
          (ORDINAL2.add_natural (ORDINAL3.mul_natural hc (ORDINAL3.mul_natural hb hd)) (ORDINAL3.mul_natural hd hkNat))
          (ORDINAL3.mul_natural hd (ORDINAL3.mul_natural hb hd)) hb0
          (fun h => by rcases ORDINAL3.th31 (nat_ord hd) (nat_ord (ORDINAL3.mul_natural hb hd)) h with h' | h'
                       · exact hd0 h'
                       · exact hbd0 h')]
    have h1 : c *ᵒ (b *ᵒ d) +ᵒ d *ᵒ k = d *ᵒ (a *ᵒ d) := by
      have hc' : c *ᵒ (b *ᵒ d) = d *ᵒ (b *ᵒ c) := by
        rw [← ORDINAL3.th50 (nat_ord hc) (nat_ord hb) (nat_ord hd),
            ORDINAL3.mul_comm_natural hc hb,
            ORDINAL3.mul_comm_natural (ORDINAL3.mul_natural hb hc) hd]
      rw [hc', ← mul_left_distrib_nat hd hbc hkNat, ← hkEq]
    rw [h1]
    calc a *ᵒ (d *ᵒ (b *ᵒ d)) = (d *ᵒ (a *ᵒ d)) *ᵒ b := by
          rw [ORDINAL3.mul_comm_natural hb hd,
              ← ORDINAL3.th50 (nat_ord hd) (nat_ord hd) (nat_ord hb),
              ← ORDINAL3.th50 (nat_ord ha) (nat_ord (ORDINAL3.mul_natural hd hd)) (nat_ord hb),
              ← ORDINAL3.th50 (nat_ord ha) (nat_ord hd) (nat_ord hd),
              ORDINAL3.mul_comm_natural (ORDINAL3.mul_natural ha hd) hd]
      _ = b *ᵒ (d *ᵒ (a *ᵒ d)) := ORDINAL3.mul_comm_natural (ORDINAL3.mul_natural hd had) hb

/-- `ARYTM_3:61`. -/
theorem th61 : ¬ ∃ y : TarskiSet.{u}, TARSKI.pair (∅ : TarskiSet.{u}) y ∈ RATplus := by
  rintro ⟨y, hy⟩
  rcases th29 hy with h1 | ⟨i, j, _, hj, hEq, hrp, _, hj1⟩
  · exact th32 ⟨∅, y, h1⟩
  · obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hEq
    exact hj1 (th3 (nat_ord hj) hrp)

/-- `ARYTM_3:62` (`Th62`). -/
theorem th62 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h : add s t = add r t) : s = r := by
  let a := numerator s; let b := denominator s
  let c := numerator r; let d := denominator r
  let e := numerator t; let f := denominator t
  have ha := numerator_isNatural hs; have hb := denominator_isNatural hs; have hb0 := th35 hs
  have hc := numerator_isNatural hr; have hd := denominator_isNatural hr; have hd0 := th35 hr
  have he := numerator_isNatural ht; have hf := denominator_isNatural ht; have hf0 := th35 ht
  rw [← th39 hs, ← th39 hr] at h ⊢
  rw [← th39 ht] at h
  change add (quotient a b) (quotient e f) = add (quotient c d) (quotient e f) at h
  change quotient a b = quotient c d
  rw [th46 ha hb he hf hb0 hf0, th46 hc hd he hf hd0 hf0] at h
  have hbf0 : b *ᵒ f ≠ ∅ := fun h0 => by
    rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hf) h0 with h' | h'
    · exact hb0 h'
    · exact hf0 h'
  have hdf0 : d *ᵒ f ≠ ∅ := fun h0 => by
    rcases ORDINAL3.th31 (nat_ord hd) (nat_ord hf) h0 with h' | h'
    · exact hd0 h'
    · exact hf0 h'
  rw [th45 (ORDINAL2.add_natural (ORDINAL3.mul_natural ha hf) (ORDINAL3.mul_natural hb he))
           (ORDINAL3.mul_natural hb hf)
           (ORDINAL2.add_natural (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he))
           (ORDINAL3.mul_natural hd hf) hbf0 hdf0] at h
  rw [ORDINAL3.th46 (nat_ord (ORDINAL3.mul_natural ha hf)) (nat_ord (ORDINAL3.mul_natural hb he))
                    (nat_ord (ORDINAL3.mul_natural hd hf)),
      mul_left_distrib_nat (ORDINAL3.mul_natural hb hf)
                           (ORDINAL3.mul_natural hc hf) (ORDINAL3.mul_natural hd he)] at h
  have hcancel : (b *ᵒ e) *ᵒ (d *ᵒ f) = (b *ᵒ f) *ᵒ (d *ᵒ e) := by
    rw [ORDINAL3.th50 (nat_ord hb) (nat_ord he) (nat_ord (ORDINAL3.mul_natural hd hf)),
        ORDINAL3.th50 (nat_ord hb) (nat_ord hf) (nat_ord (ORDINAL3.mul_natural hd he)),
        ORDINAL3.mul_comm_natural hd hf,
        ← ORDINAL3.th50 (nat_ord he) (nat_ord hf) (nat_ord hd),
        ORDINAL3.mul_comm_natural he hf,
        ORDINAL3.th50 (nat_ord hf) (nat_ord he) (nat_ord hd),
        ORDINAL3.mul_comm_natural he hd]
  rw [hcancel] at h
  have hEq1 : (a *ᵒ f) *ᵒ (d *ᵒ f) = (b *ᵒ f) *ᵒ (c *ᵒ f) :=
    add_cancel_right_nat
      (ORDINAL3.mul_natural (ORDINAL3.mul_natural ha hf) (ORDINAL3.mul_natural hd hf))
      (ORDINAL3.mul_natural (ORDINAL3.mul_natural hb hf) (ORDINAL3.mul_natural hc hf))
      (ORDINAL3.mul_natural (ORDINAL3.mul_natural hb hf) (ORDINAL3.mul_natural hd he)) h
  have hEq2 : (a *ᵒ d) *ᵒ (f *ᵒ f) = (b *ᵒ c) *ᵒ (f *ᵒ f) := by
    have hL : (a *ᵒ f) *ᵒ (d *ᵒ f) = (a *ᵒ d) *ᵒ (f *ᵒ f) := by
      rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural ha hf)) (nat_ord hd) (nat_ord hf),
          ORDINAL3.th50 (nat_ord ha) (nat_ord hf) (nat_ord hd),
          ORDINAL3.mul_comm_natural hf hd,
          ← ORDINAL3.th50 (nat_ord ha) (nat_ord hd) (nat_ord hf),
          ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural ha hd)) (nat_ord hf) (nat_ord hf)]
    have hR : (b *ᵒ f) *ᵒ (c *ᵒ f) = (b *ᵒ c) *ᵒ (f *ᵒ f) := by
      rw [← ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hb hf)) (nat_ord hc) (nat_ord hf),
          ORDINAL3.th50 (nat_ord hb) (nat_ord hf) (nat_ord hc),
          ORDINAL3.mul_comm_natural hf hc,
          ← ORDINAL3.th50 (nat_ord hb) (nat_ord hc) (nat_ord hf),
          ORDINAL3.th50 (nat_ord (ORDINAL3.mul_natural hb hc)) (nat_ord hf) (nat_ord hf)]
    rw [← hL, ← hR]; exact hEq1
  have hff0 : f *ᵒ f ≠ ∅ := fun h0 => by
    rcases ORDINAL3.th31 (nat_ord hf) (nat_ord hf) h0 with h' | h' <;> exact hf0 h'
  have hadbc : a *ᵒ d = b *ᵒ c :=
    ORDINAL3.th33 (nat_ord (ORDINAL3.mul_natural hf hf))
      (nat_ord (ORDINAL3.mul_natural ha hd)) (nat_ord (ORDINAL3.mul_natural hb hc)) hff0 hEq2
  exact (th45 ha hb hc hd hb0 hd0).mpr hadbc

/-- `ARYTM_3:63` (`Th63`). -/
theorem th63 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (hs : s ∈ RATplus)
    (h : add r s = ∅) : r = ∅ := by
  let a := numerator r; let b := denominator r
  let c := numerator s; let d := denominator s
  have ha := numerator_isNatural hr; have hb := denominator_isNatural hr; have hb0 := th35 hr
  have hc := numerator_isNatural hs; have hd := denominator_isNatural hs; have hd0 := th35 hs
  have hbd0 : b *ᵒ d ≠ ∅ := fun h0 => by
    rcases ORDINAL3.th31 (nat_ord hb) (nat_ord hd) h0 with h' | h'
    · exact hb0 h'
    · exact hd0 h'
  rw [← th39 hr] at h ⊢
  rw [← th39 hs] at h
  change add (quotient a b) (quotient c d) = ∅ at h
  change quotient a b = ∅
  rw [th46 ha hb hc hd hb0 hd0] at h
  have h0 : (∅ : TarskiSet.{u}) = quotient (∅ : TarskiSet.{u}) FUNCT_3.one :=
    ((th40 ORDINAL1.empty_isNatural one_isNatural).1).symm
  rw [h0, th45 (ORDINAL2.add_natural (ORDINAL3.mul_natural ha hd) (ORDINAL3.mul_natural hb hc))
               (ORDINAL3.mul_natural hb hd) ORDINAL1.empty_isNatural one_isNatural
               hbd0 ord_zero_ne_one.symm,
      mul_one_right (nat_ord (ORDINAL2.add_natural (ORDINAL3.mul_natural ha hd) (ORDINAL3.mul_natural hb hc))),
      mul_zero_right (nat_ord (ORDINAL3.mul_natural hb hd))] at h
  have had0 : a *ᵒ d = ∅ :=
    (ORDINAL3.th26 (nat_ord (ORDINAL3.mul_natural ha hd)) (nat_ord (ORDINAL3.mul_natural hb hc)) h).1
  rcases ORDINAL3.th31 (nat_ord ha) (nat_ord hd) had0 with ha0 | hd0'
  · change quotient (numerator r) (denominator r) = ∅; rw [ha0]; exact (th40 ha hb).1
  · exact (hd0 hd0').elim

/-- `ARYTM_3:64` (`Th64`). -/
theorem th64 {s : TarskiSet.{u}} (hs : s ∈ RATplus) :
    le (∅ : TarskiSet.{u}) s :=
  ⟨s, hs, by rw [add_comm empty_mem_RATplus hs, th50 hs]⟩

/-- `ARYTM_3:65`. -/
theorem th65 {s : TarskiSet.{u}} (hs : s ∈ RATplus) (h : le s (∅ : TarskiSet.{u})) :
    s = ∅ := by
  obtain ⟨z, hz, hEq⟩ := h
  exact th63 hs hz hEq.symm

/-- `ARYTM_3:66` (`Th66`). -/
theorem th66 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (_hs : s ∈ RATplus)
    (h1 : le r s) (h2 : le s r) : r = s := by
  obtain ⟨z1, hz1, hEq1⟩ := h1
  obtain ⟨z2, hz2, hEq2⟩ := h2
  have h3 : add (add z1 z2) r = add (∅ : TarskiSet.{u}) r := by
    rw [add_comm (add_mem_RATplus hz1 hz2) hr, ← th51 hr hz1 hz2, ← hEq1, ← hEq2,
        add_comm empty_mem_RATplus hr, th50 hr]
  have hz12 : add z1 z2 = ∅ := th62 empty_mem_RATplus (add_mem_RATplus hz1 hz2) hr h3
  have hz10 : z1 = ∅ := th63 hz1 hz2 hz12
  rw [hEq1, hz10, th50 hr]

/-- `ARYTM_3:67` (`Th67`). -/
theorem th67 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (_hs : s ∈ RATplus) (_ht : t ∈ RATplus)
    (h1 : le r s) (h2 : le s t) : le r t := by
  obtain ⟨z1, hz1, hEq1⟩ := h1
  obtain ⟨z2, hz2, hEq2⟩ := h2
  exact ⟨add z1 z2, add_mem_RATplus hz1 hz2, by rw [hEq2, hEq1, th51 hr hz1 hz2]⟩

/-- `ARYTM_3:68`. -/
theorem th68 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (hs : s ∈ RATplus) :
    lt r s ↔ le r s ∧ r ≠ s := by
  constructor
  · intro hlt
    refine ⟨?_, ?_⟩
    · rcases le_connected hr hs with h | h
      · exact h
      · exact (hlt h).elim
    · intro hEq; subst hEq
      exact hlt ⟨∅, empty_mem_RATplus, (th50 hr).symm⟩
  · rintro ⟨hle, hne⟩ hsr
    exact hne (th66 hr hs hle hsr)

/-- `ARYTM_3:69`. -/
theorem th69 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h : (lt r s ∧ le s t) ∨ (le r s ∧ lt s t)) : lt r t := by
  intro htr
  rcases h with ⟨hlt, hst⟩ | ⟨hrs, hlt⟩
  · exact hlt (th67 hs ht hr hst htr)
  · exact hlt (th67 ht hr hs htr hrs)

/-- `ARYTM_3:70`. -/
theorem th70 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h1 : lt r s) (h2 : lt s t) : lt r t :=
  th69 hr hs ht (Or.inl ⟨h1, ((th68 hs ht).mp h2).1⟩)

/-- `ARYTM_3:71` (`Th71`). -/
theorem th71 {x y : TarskiSet.{u}}
    (hx : x ∈ RATplus) (hy : y ∈ RATplus)
    (hxw : x ∈ ORDINAL1.omega) (hxyw : add x y ∈ ORDINAL1.omega) :
    y ∈ ORDINAL1.omega := by
  have hden1 : denominator (add x y) = FUNCT_3.one := (th38 (add_mem_RATplus hx hy)).mp hxyw
  unfold add at hden1
  rw [(def8 hx).1 hxw, (def9 hx).1 hxw, mul_one_left (nat_ord (denominator_isNatural hy)),
      mul_one_right (nat_ord (numerator_isNatural hy))] at hden1
  have h42 := th42 (ORDINAL2.add_natural (ORDINAL3.mul_natural hxw (denominator_isNatural hy))
                                        (numerator_isNatural hy))
                   (denominator_isNatural hy) (th35 hy)
  rw [h42.2] at hden1
  -- RED(den y, x*den y + num y) = 1 means den y divides x*den y + num y, hence den y divides num y!
  have hdy := denominator_isNatural hy
  have hny := numerator_isNatural hy
  have hsum := ORDINAL2.add_natural (ORDINAL3.mul_natural hxw hdy) hny
  let dy := denominator y
  let sum := x *ᵒ dy +ᵒ numerator y
  have hhEq : hcf dy sum = dy := by
    have h := th21 hdy hsum
    change RED dy sum *ᵒ hcf dy sum = dy at h
    rw [hden1, mul_one_left (nat_ord (hcf_isNatural dy sum))] at h
    exact h
  have hdivSum : divides dy sum :=
    hhEq ▸ (def5 hdy hsum).2.1
  have hdivProd : divides dy (x *ᵒ dy) :=
    ⟨x, nat_ord hxw, ORDINAL3.mul_comm_natural hxw hdy⟩
  have hdivNum : divides dy (numerator y) :=
    th11 hdy (ORDINAL3.mul_natural hxw hdy) hny hdivProd hdivSum
  have hdy1 : denominator y = FUNCT_3.one := by
    obtain ⟨c, hc, hcEq⟩ := hdivNum
    exact th34 hy (denominator y) c FUNCT_3.one (nat_ord hdy) hc (nat_ord one_isNatural)
      hcEq (mul_one_right (nat_ord hdy)).symm
  exact (th38 hy).mpr hdy1

/-- `ARYTM_3:72` (`Th72`). -/
theorem th72 {i x : TarskiSet.{u}}
    (hi : i ∈ RATplus) (hx : x ∈ RATplus) (hiOrd : ORDINAL1.isOrdinal i)
    (h1 : lt i x) (h2 : lt x (add i one)) : x ∉ ORDINAL1.omega := by
  intro hxw
  have hiw : i ∈ ORDINAL1.omega := th31 hiOrd hi
  obtain ⟨z1, hz1, hxEq⟩ := ((th68 hi hx).mp h1).1
  have hz1w : z1 ∈ ORDINAL1.omega := th71 hi hz1 hiw (hxEq ▸ hxw)
  have hz1ne : z1 ≠ ∅ := by
    intro h0; subst h0; rw [th50 hi] at hxEq
    exact ((th68 hi hx).mp h1).2 hxEq.symm
  have h0z1 : (∅ : TarskiSet.{u}) ∈ z1 := ORDINAL3.th8 (nat_ord hz1w) hz1ne
  have h1z1 : FUNCT_3.one ⊆ z1 := by
    intro u hu
    rw [ORDINAL3.th15] at hu
    have hu0 : u = ∅ := (TARSKI.def1 _ _).mp hu
    exact hu0 ▸ h0z1
  obtain ⟨z2, hz2Ord, hz2Eq⟩ := ORDINAL3.th27 (nat_ord one_isNatural) (nat_ord hz1w) h1z1
  have hz2w : z2 ∈ ORDINAL1.omega := (ORDINAL3.th74 (nat_ord one_isNatural) hz2Ord (hz2Eq ▸ hz1w)).2
  have hle : le (add i one) x := by
    refine ⟨z2, lm5 z2 hz2w, ?_⟩
    rw [hxEq, th51 hi one_mem_RATplus (lm5 z2 hz2w),
        th58 one_mem_RATplus (lm5 z2 hz2w) (nat_ord one_isNatural) hz2Ord]
    exact congrArg (add i) hz2Eq
  exact h2 hle

/-- `ARYTM_3:73` (`Th73`). -/
theorem th73 {t : TarskiSet.{u}} (ht : t ∈ RATplus) (ht0 : t ≠ ∅) :
    ∃ r, r ∈ RATplus ∧ lt r t ∧ r ∉ ORDINAL1.omega := by
  let two := ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u})
  have htwoNat : ORDINAL1.isNatural two := two_isNatural
  have htwoNe : two ≠ ∅ := by
    intro h; have hm : (FUNCT_3.one : TarskiSet.{u}) ∈ two := ORDINAL1.th6 FUNCT_3.one
    rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have htwoNe1 : two ≠ FUNCT_3.one := by
    intro h
    have hmem : (FUNCT_3.one : TarskiSet.{u}) ∈ two := ORDINAL1.th6 FUNCT_3.one
    rw [h] at hmem
    exact not_mem_self _ hmem
  -- Take r = quotient 1 (succ (denominator t) *^ two)? Even simpler:
  -- Take r = t / 2 if t ≤ 1, or if t > 1 take r = 1/2!
  -- Wait: if t > 1, 1/2 < 1 < t and 1/2 ∉ omega!
  -- If t ≤ 1, then t/2 < t (since t/2 + t/2 = t and t/2 ≠ 0) and 0 < t/2 < 1 = 0 + 1, so by th72, t/2 ∉ omega!
  rcases le_connected one_mem_RATplus ht with h1t | ht1
  · let half := quotient FUNCT_3.one two
    have hhalf : half ∈ RATplus := quotient_mem_RATplus one_isNatural htwoNat
    have hhalfAdd : add half half = one := by
      unfold half
      rw [th47 one_isNatural one_isNatural htwoNat htwoNe]
      have h11 : (FUNCT_3.one : TarskiSet.{u}) +ᵒ FUNCT_3.one = two :=
        ORDINAL2.th31 (nat_ord one_isNatural)
      rw [h11, th41 htwoNat htwoNe]; rfl
    have hhalfNe0 : half ≠ ∅ := by
      intro h0
      rw [h0, th50 empty_mem_RATplus] at hhalfAdd
      exact ord_zero_ne_one hhalfAdd
    have hhalfLt1 : lt half one := by
      rw [th68 hhalf one_mem_RATplus]
      refine ⟨⟨half, hhalf, hhalfAdd.symm⟩, ?_⟩
      intro hEq
      have h11 : add one one = add (∅ : TarskiSet.{u}) one := by
        calc add one one = add half half := by rw [hEq]
          _ = one := hhalfAdd
          _ = add (∅ : TarskiSet.{u}) one := by rw [add_comm empty_mem_RATplus one_mem_RATplus, th50 one_mem_RATplus]
      have h := th62 empty_mem_RATplus one_mem_RATplus one_mem_RATplus h11
      exact ord_zero_ne_one.symm h
    have hhalfNotW : half ∉ ORDINAL1.omega := by
      apply th72 empty_mem_RATplus hhalf ORDINAL1.empty_isOrdinal
      · rw [th68 empty_mem_RATplus hhalf]; exact ⟨th64 hhalf, hhalfNe0.symm⟩
      · rw [add_comm empty_mem_RATplus one_mem_RATplus, th50 one_mem_RATplus]; exact hhalfLt1
    exact ⟨half, hhalf, th69 hhalf one_mem_RATplus ht (Or.inl ⟨hhalfLt1, h1t⟩), hhalfNotW⟩
  · obtain ⟨r, hr, htr⟩ := th60 ht
    have hrNe0 : r ≠ ∅ := by
      intro h0; subst h0; rw [th50 empty_mem_RATplus] at htr; exact ht0 htr
    have hrt : lt r t := by
      rw [th68 hr ht]
      refine ⟨⟨r, hr, htr⟩, ?_⟩
      intro hEq
      have h := th62 empty_mem_RATplus hr hr
        (by rw [add_comm empty_mem_RATplus hr, th50 hr, ← htr, ← hEq])
      exact hrNe0 h
    have hrLt1 : lt r one := th69 hr ht one_mem_RATplus (Or.inl ⟨hrt, ht1⟩)
    have hrNotW : r ∉ ORDINAL1.omega := by
      apply th72 empty_mem_RATplus hr ORDINAL1.empty_isOrdinal
      · rw [th68 empty_mem_RATplus hr]; exact ⟨th64 hr, hrNe0.symm⟩
      · rw [add_comm empty_mem_RATplus one_mem_RATplus, th50 one_mem_RATplus]; exact hrLt1
    exact ⟨r, hr, hrt, hrNotW⟩

/-- `ARYTM_3:74`. -/
theorem th74 {t : TarskiSet.{u}} (ht : t ∈ RATplus) :
    (Classical.choose (XBOOLE_0.sch_separation RATplus (fun s => lt s t)) ∈ RATplus) ↔ t = ∅ := by
  let A := Classical.choose (XBOOLE_0.sch_separation RATplus (fun s => lt s t))
  have hA : ∀ s, s ∈ A ↔ s ∈ RATplus ∧ lt s t :=
    Classical.choose_spec (XBOOLE_0.sch_separation RATplus (fun s => lt s t))
  change A ∈ RATplus ↔ t = ∅
  constructor
  · intro hAR
    apply Classical.byContradiction
    intro ht0
    rcases th29 hAR with hAw | ⟨i, j, _, _, hEq, _, _, _⟩
    · obtain ⟨r, hr, hrt, hrNotW⟩ := th73 ht ht0
      have hrA : r ∈ A := (hA r).mpr ⟨hr, hrt⟩
      exact hrNotW (isNatural_of_mem hAw hrA)
    · have h0A : (∅ : TarskiSet.{u}) ∈ A :=
        (hA ∅).mpr ⟨empty_mem_RATplus, (th68 empty_mem_RATplus ht).mpr ⟨th64 ht, Ne.symm ht0⟩⟩
      rw [hEq] at h0A
      rcases (TARSKI.def2 _ _ _).mp h0A with h1 | h2
      · exact (XBOOLE_0.empty_iff i).mp (h1 ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl))
      · exact (XBOOLE_0.empty_iff i).mp (h2 ▸ (TARSKI.def1 _ _).mpr rfl)
  · intro ht0; subst ht0
    have hA0 : A = ∅ := XBOOLE_0.empty_eq fun ⟨s, hs⟩ => by
      obtain ⟨hsR, hlt⟩ := (hA s).mp hs
      exact hlt (th64 hsR)
    rw [hA0]; exact empty_mem_RATplus

/-- `ARYTM_3:75`. -/
theorem th75 {A : TarskiSet.{u}} (hAsub : A ⊆ RATplus)
    (hex : ∃ t, t ∈ A ∧ t ≠ ∅)
    (hdown : ∀ r s, r ∈ RATplus → s ∈ RATplus → r ∈ A → le s r → s ∈ A) :
    ∃ r1 r2 r3, r1 ∈ RATplus ∧ r2 ∈ RATplus ∧ r3 ∈ RATplus ∧
      r1 ∈ A ∧ r2 ∈ A ∧ r3 ∈ A ∧ r1 ≠ r2 ∧ r2 ≠ r3 ∧ r3 ≠ r1 := by
  obtain ⟨t, htA, ht0⟩ := hex
  have ht : t ∈ RATplus := hAsub t htA
  obtain ⟨r2, hr2, htr2⟩ := th60 ht
  have hr2_ne0 : r2 ≠ ∅ := fun h0 => ht0 (by rw [htr2, h0, th50 empty_mem_RATplus])
  have hr2_lt : lt r2 t := by
    rw [th68 hr2 ht]
    refine ⟨⟨r2, hr2, htr2⟩, fun hEq => hr2_ne0 (th62 empty_mem_RATplus hr2 hr2 ?_)⟩
    rw [← htr2, ← hEq, add_comm empty_mem_RATplus hr2, th50 hr2]
  have hr2A : r2 ∈ A := hdown t r2 ht hr2 htA ((th68 hr2 ht).mp hr2_lt).1
  have h0A : (∅ : TarskiSet.{u}) ∈ A := hdown t ∅ ht empty_mem_RATplus htA (th64 ht)
  exact ⟨∅, r2, t, empty_mem_RATplus, hr2, ht, h0A, hr2A, htA,
    hr2_ne0.symm, ((th68 hr2 ht).mp hr2_lt).2, ht0⟩

/-- `ARYTM_3:76` (`Th76`). -/
theorem th76 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus) :
    le (add s t) (add r t) ↔ le s r := by
  constructor
  · rintro ⟨z, hz, hEq⟩
    refine ⟨z, hz, ?_⟩
    have hEq' : add r t = add (add s z) t := by
      rw [hEq, th51 hs ht hz, add_comm ht hz, ← th51 hs hz ht]
    exact th62 (add_mem_RATplus hs hz) hr ht hEq'
  · rintro ⟨z, hz, hEq⟩
    exact ⟨z, hz, by rw [hEq, th51 hs hz ht, add_comm hz ht, ← th51 hs ht hz]⟩

/-- `ARYTM_3:77`. -/
theorem th77 {s t : TarskiSet.{u}} (_hs : s ∈ RATplus) (ht : t ∈ RATplus) :
    le s (add s t) :=
  ⟨t, ht, rfl⟩

/-- `ARYTM_3:78`. -/
theorem th78 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (hs : s ∈ RATplus)
    (h : mul r s = ∅) : r = ∅ ∨ s = ∅ := by
  by_cases hr0 : r = ∅
  · exact Or.inl hr0
  · right
    have h1 : mul r s = mul r (∅ : TarskiSet.{u}) := by rw [h, th48 hr]
    exact th56 hr hs empty_mem_RATplus hr0 h1

/-- `ARYTM_3:79` (`Th79`). -/
theorem th79 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h : le r (mul s t)) :
    ∃ t0, t0 ∈ RATplus ∧ r = mul s t0 ∧ le t0 t := by
  by_cases hs0 : s = ∅
  · subst hs0
    rw [mul_comm empty_mem_RATplus ht, th48 ht] at h
    exact ⟨∅, empty_mem_RATplus, by rw [th65 hr h, th48 empty_mem_RATplus], th64 ht⟩
  · obtain ⟨t0, ht0, hrEq⟩ := th55 hs hr hs0
    obtain ⟨z, hz, hstEq⟩ := h
    obtain ⟨z0, hz0, hzEq⟩ := th55 hs hz hs0
    refine ⟨t0, ht0, hrEq, ⟨z0, hz0, ?_⟩⟩
    have hEq : mul s t = mul s (add t0 z0) := by
      rw [hstEq, hrEq, hzEq, th57 hs ht0 hz0]
    exact th56 hs ht (add_mem_RATplus ht0 hz0) hs0 hEq

/-- `ARYTM_3:80`. -/
theorem th80 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (ht0 : t ≠ ∅) (h : le (mul s t) (mul r t)) : le s r := by
  obtain ⟨z, hz, hEq⟩ := h
  obtain ⟨z0, hz0, hzEq⟩ := th55 ht hz ht0
  refine ⟨z0, hz0, ?_⟩
  have h1 : mul t r = mul t (add s z0) := by
    rw [mul_comm ht hr, hEq, hzEq, mul_comm hs ht, th57 ht hs hz0]
  exact th56 ht hr (add_mem_RATplus hs hz0) ht0 h1

/-- `ARYTM_3:81`. -/
theorem th81 {r1 r2 s1 s2 : TarskiSet.{u}}
    (hr1 : r1 ∈ RATplus) (hr2 : r2 ∈ RATplus) (hs1 : s1 ∈ RATplus) (hs2 : s2 ∈ RATplus)
    (h : add r1 r2 = add s1 s2) : le r1 s1 ∨ le r2 s2 := by
  rcases le_connected hr1 hs1 with h1 | h1
  · exact Or.inl h1
  · right
    obtain ⟨z, hz, hr1Eq⟩ := h1
    refine ⟨z, hz, ?_⟩
    have h2 : add (add r2 z) s1 = add s2 s1 := by
      rw [add_comm (add_mem_RATplus hr2 hz) hs1, ← th51 hs1 hr2 hz,
          add_comm hs1 hr2, th51 hr2 hs1 hz, add_comm hr2 (add_mem_RATplus hs1 hz),
          ← hr1Eq, h, add_comm hs1 hs2]
    exact (th62 hs2 (add_mem_RATplus hr2 hz) hs1 h2).symm

/-- `ARYTM_3:82` (`Th82`). -/
theorem th82 {r s t : TarskiSet.{u}}
    (_hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h : le s r) : le (mul s t) (mul r t) := by
  obtain ⟨z, hz, hrEq⟩ := h
  refine ⟨mul z t, mul_mem_RATplus hz ht, ?_⟩
  rw [hrEq, mul_comm (add_mem_RATplus hs hz) ht, th57 ht hs hz,
      mul_comm ht hs, mul_comm ht hz]

/-- `ARYTM_3:83`. -/
theorem th83 {r1 r2 s1 s2 : TarskiSet.{u}}
    (hr1 : r1 ∈ RATplus) (hr2 : r2 ∈ RATplus) (hs1 : s1 ∈ RATplus) (hs2 : s2 ∈ RATplus)
    (h : mul r1 r2 = mul s1 s2) : le r1 s1 ∨ le r2 s2 := by
  rcases le_connected hr1 hs1 with h1 | h1
  · exact Or.inl h1
  · by_cases hs10 : s1 = ∅
    · subst hs10
      rw [mul_comm empty_mem_RATplus hs2, th48 hs2] at h
      rcases th78 hr1 hr2 h with hr10 | hr20
      · exact Or.inl (hr10 ▸ th64 empty_mem_RATplus)
      · exact Or.inr (hr20 ▸ th64 hs2)
    · right
      have hle : le (mul s1 r2) (mul s1 s2) := by
        rw [← h]
        exact th82 hr1 hs1 hr2 h1
      rw [mul_comm hs1 hr2, mul_comm hs1 hs2] at hle
      exact th80 hs2 hr2 hs1 hs10 hle

/-- `ARYTM_3:84`. -/
theorem th84 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (hs : s ∈ RATplus) :
    r = ∅ ↔ add r s = s := by
  constructor
  · intro h; subst h; rw [add_comm empty_mem_RATplus hs, th50 hs]
  · intro h
    exact th62 empty_mem_RATplus hr hs (by rw [h, add_comm empty_mem_RATplus hs, th50 hs])

/-- `ARYTM_3:85`. -/
theorem th85 {s1 t1 s2 t2 : TarskiSet.{u}}
    (hs1 : s1 ∈ RATplus) (ht1 : t1 ∈ RATplus) (_hs2 : s2 ∈ RATplus) (ht2 : t2 ∈ RATplus)
    (h : add s1 t1 = add s2 t2) (hle : le s1 s2) : le t2 t1 := by
  obtain ⟨z, hz, hs2Eq⟩ := hle
  refine ⟨z, hz, ?_⟩
  have h1 : add t1 s1 = add (add t2 z) s1 := by
    rw [add_comm ht1 hs1, h, hs2Eq, th51 hs1 hz ht2, add_comm hz ht2, add_comm hs1 (add_mem_RATplus ht2 hz)]
  exact th62 (add_mem_RATplus ht2 hz) ht1 hs1 h1

/-- `ARYTM_3:86` (`Th86`). -/
theorem th86 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (_hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h1 : le r s) (h2 : le s (add r t)) :
    ∃ t0, t0 ∈ RATplus ∧ s = add r t0 ∧ le t0 t := by
  obtain ⟨t0, ht0, hsEq⟩ := h1
  refine ⟨t0, ht0, hsEq, ?_⟩
  rw [hsEq, add_comm hr ht0, add_comm hr ht] at h2
  exact (th76 ht ht0 hr).mp h2

/-- `ARYTM_3:87`. -/
theorem th87 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h : le r (add s t)) :
    ∃ s0 t0, s0 ∈ RATplus ∧ t0 ∈ RATplus ∧ r = add s0 t0 ∧ le s0 s ∧ le t0 t := by
  rcases le_connected hr hs with hrs | hsr
  · exact ⟨r, ∅, hr, empty_mem_RATplus, (th50 hr).symm, hrs, th64 ht⟩
  · obtain ⟨t0, ht0, hrEq, ht0t⟩ := th86 hs hr ht hsr h
    exact ⟨s, t0, hs, ht0, hrEq, ⟨∅, empty_mem_RATplus, (th50 hs).symm⟩, ht0t⟩

/-- `ARYTM_3:88`. -/
theorem th88 {r s t : TarskiSet.{u}}
    (_hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h1 : lt r s) (h2 : lt r t) :
    ∃ t0, t0 ∈ RATplus ∧ le t0 s ∧ le t0 t ∧ lt r t0 := by
  rcases le_connected hs ht with hst | hts
  · exact ⟨s, hs, ⟨∅, empty_mem_RATplus, (th50 hs).symm⟩, hst, h1⟩
  · exact ⟨t, ht, hts, ⟨∅, empty_mem_RATplus, (th50 ht).symm⟩, h2⟩

/-- `ARYTM_3:89`. -/
theorem th89 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h1 : le r s) (h2 : le s t) (h3 : s ≠ t) : r ≠ t := by
  intro hEq; subst hEq
  exact h3 (th66 hs hr h2 h1)

/-- `ARYTM_3:90`. -/
theorem th90 {r s t : TarskiSet.{u}}
    (hr : r ∈ RATplus) (hs : s ∈ RATplus) (ht : t ∈ RATplus)
    (h1 : lt s (add r t)) (ht0 : t ≠ ∅) :
    ∃ r0 t0, r0 ∈ RATplus ∧ t0 ∈ RATplus ∧ s = add r0 t0 ∧ le r0 r ∧ le t0 t ∧ t0 ≠ t := by
  obtain ⟨r0, t0, hr0, ht0R, hsEq, hr0r, ht0t⟩ := th87 hs hr ht ((th68 hs (add_mem_RATplus hr ht)).mp h1).1
  by_cases hne : t0 ≠ t
  · exact ⟨r0, t0, hr0, ht0R, hsEq, hr0r, ht0t, hne⟩
  · rcases le_connected hs hr with hsr | hrs
    · exact ⟨s, ∅, hs, empty_mem_RATplus, (th50 hs).symm, hsr, th64 ht, ht0.symm⟩
    · obtain ⟨t1, ht1, hsEq', ht1t⟩ := th86 hr hs ht hrs ((th68 hs (add_mem_RATplus hr ht)).mp h1).1
      have ht1ne : t1 ≠ t := fun h => ((th68 hs (add_mem_RATplus hr ht)).mp h1).2 (by rw [hsEq', h])
      exact ⟨r, t1, hr, ht1, hsEq', ⟨∅, empty_mem_RATplus, (th50 hr).symm⟩, ht1t, ht1ne⟩

/-- `ARYTM_3:91`. -/
theorem th91 {A : TarskiSet.{u}}
    (hAsub : A ⊆ RATplus) (hAne : ¬ XBOOLE_0.isEmpty A) (hAR : A ∈ RATplus) :
    ∃ s, s ∈ RATplus ∧ s ∈ A ∧ ∀ r, r ∈ RATplus → r ∈ A → le r s := by
  rcases th29 hAR with hAw | ⟨i, j, _, _, hEq, _, _, _⟩
  · -- A is a nonempty natural ordinal, so A = succ k for some k ∈ omega!
    have hAne0 : A ≠ ∅ := fun h => hAne (h ▸ XBOOLE_0.emptySet_empty)
    have hsucc : ∃ k, ORDINAL1.isNatural k ∧ A = ORDINAL1.succ k := by
      let P : TarskiSet.{u} → Prop := fun n =>
        n ≠ ∅ → ∃ k, ORDINAL1.isNatural k ∧ n = ORDINAL1.succ k
      have h0 : P ∅ := fun h => (h rfl).elim
      have hs : ∀ n, ORDINAL1.isNatural n → P n → P (ORDINAL1.succ n) :=
        fun n hn _ _ => ⟨n, hn, rfl⟩
      exact ORDINAL2.sch_OmegaInd hAw P h0 hs hAne0
    obtain ⟨k, hkNat, hAk⟩ := hsucc
    have hkA : k ∈ A := hAk ▸ ORDINAL1.th6 k
    refine ⟨k, lm5 k hkNat, hkA, ?_⟩
    intro r hr hrA
    have hrNat : ORDINAL1.isNatural r := isNatural_of_mem hAw hrA
    have hrk : r ⊆ k := by
      rw [hAk] at hrA
      rcases (XBOOLE_0.def3 _ _ _).mp hrA with h1 | h2
      · exact (ORDINAL1.def2 k).mp (nat_ord hkNat).1 r h1
      · have hEq : r = k := (TARSKI.def1 _ _).mp h2
        exact hEq ▸ TARSKI.subset_refl k
    obtain ⟨c, hcOrd, hcEq⟩ := ORDINAL3.th27 (nat_ord hrNat) (nat_ord hkNat) hrk
    have hcNat : ORDINAL1.isNatural c := (ORDINAL3.th74 (nat_ord hrNat) hcOrd (hcEq ▸ hkNat)).2
    refine ⟨c, lm5 c hcNat, ?_⟩
    rw [th58 hr (lm5 c hcNat) (nat_ord hrNat) hcOrd]
    exact hcEq
  · -- A = {{i, j}, {i}} has at most 2 elements!
    let a := TARSKI.upair i j
    let b := TARSKI.singleton i
    have haA : a ∈ A := hEq ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    have hbA : b ∈ A := hEq ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    have haR : a ∈ RATplus := hAsub a haA
    have hbR : b ∈ RATplus := hAsub b hbA
    rcases le_connected haR hbR with hab | hba
    · refine ⟨b, hbR, hbA, ?_⟩
      intro r _ hrA
      rw [hEq] at hrA
      rcases (TARSKI.def2 _ _ _).mp hrA with rfl | rfl
      · exact hab
      · exact ⟨∅, empty_mem_RATplus, (th50 hbR).symm⟩
    · refine ⟨a, haR, haA, ?_⟩
      intro r _ hrA
      rw [hEq] at hrA
      rcases (TARSKI.def2 _ _ _).mp hrA with rfl | rfl
      · exact ⟨∅, empty_mem_RATplus, (th50 haR).symm⟩
      · exact hba

/-- `ARYTM_3:92`. -/
theorem th92 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (hs : s ∈ RATplus) :
    ∃ t, t ∈ RATplus ∧ (add r t = s ∨ add s t = r) := by
  rcases le_connected hr hs with ⟨t, ht, hEq⟩ | ⟨t, ht, hEq⟩
  · exact ⟨t, ht, Or.inl hEq.symm⟩
  · exact ⟨t, ht, Or.inr hEq.symm⟩

/-- `ARYTM_3:93`. -/
theorem th93 {r s : TarskiSet.{u}} (hr : r ∈ RATplus) (hs : s ∈ RATplus)
    (h : lt r s) :
    ∃ t, t ∈ RATplus ∧ lt r t ∧ lt t s := by
  obtain ⟨z, hz, hsEq⟩ := ((th68 hr hs).mp h).1
  have hz0 : z ≠ ∅ := fun h0 => ((th68 hr hs).mp h).2 (by rw [hsEq, h0, th50 hr])
  obtain ⟨z2, hz2, hzEq⟩ := th60 hz
  have hz2_0 : z2 ≠ ∅ := fun h0 => hz0 (by rw [hzEq, h0, th50 empty_mem_RATplus])
  let t := add r z2
  have ht : t ∈ RATplus := add_mem_RATplus hr hz2
  refine ⟨t, ht, ?_, ?_⟩
  · rw [th68 hr ht]
    refine ⟨th77 hr hz2, ?_⟩
    intro hEq
    have hEq' : add z2 r = add (∅ : TarskiSet.{u}) r := by
      rw [add_comm hz2 hr, add_comm empty_mem_RATplus hr, th50 hr]; exact hEq.symm
    exact hz2_0 (th62 empty_mem_RATplus hz2 hr hEq')
  · rw [th68 ht hs]
    refine ⟨⟨z2, hz2, by rw [hsEq, hzEq, ← th51 hr hz2 hz2]⟩, ?_⟩
    intro hEq
    have hEq' : add z2 t = add (∅ : TarskiSet.{u}) t := by
      have h1 : add t z2 = s := by rw [hsEq, hzEq, ← th51 hr hz2 hz2]
      rw [add_comm hz2 ht, h1, ← hEq, add_comm empty_mem_RATplus ht, th50 ht]
    exact hz2_0 (th62 empty_mem_RATplus hz2 ht hEq')

/-- `ARYTM_3:94`. -/
theorem th94 {r : TarskiSet.{u}} (hr : r ∈ RATplus) :
    ∃ s, s ∈ RATplus ∧ lt r s := by
  refine ⟨add r one, add_mem_RATplus hr one_mem_RATplus, ?_⟩
  rw [th68 hr (add_mem_RATplus hr one_mem_RATplus)]
  refine ⟨th77 hr one_mem_RATplus, ?_⟩
  intro hEq
  have := th62 empty_mem_RATplus one_mem_RATplus hr
    (by rw [add_comm one_mem_RATplus hr, ← hEq, add_comm empty_mem_RATplus hr, th50 hr])
  exact ord_zero_ne_one.symm this

/-- `ARYTM_3:95`. -/
theorem th95 {r t : TarskiSet.{u}} (hr : r ∈ RATplus) (ht : t ∈ RATplus) (ht0 : t ≠ ∅) :
    ∃ s, s ∈ RATplus ∧ s ∈ ORDINAL1.omega ∧ le r (mul s t) := by
  obtain ⟨z, hz, hzEq⟩ := th55 ht hr ht0
  -- Choose s = numerator z ∈ omega; then z = num z / den z ≤ num z (since 1 ≤ den z)!
  let s := numerator z
  have hsNat : ORDINAL1.isNatural s := numerator_isNatural hz
  have hsR : s ∈ RATplus := lm5 s hsNat
  have hzle : le z s := by
    have hden := denominator_isNatural hz
    have hden0 : denominator z ≠ ∅ := th35 hz
    have h1den : FUNCT_3.one ⊆ denominator z := by
      intro u hu
      rw [ORDINAL3.th15] at hu
      have hu0 : u = ∅ := (TARSKI.def1 _ _).mp hu
      exact hu0 ▸ ORDINAL3.th8 (nat_ord hden) hden0
    obtain ⟨k, hkOrd, hkEq⟩ := ORDINAL3.th27 (nat_ord one_isNatural) (nat_ord hden) h1den
    have hkNat : ORDINAL1.isNatural k := (ORDINAL3.th74 (nat_ord one_isNatural) hkOrd (hkEq ▸ hden)).2
    have h1le : le (quotient FUNCT_3.one (denominator z)) one := by
      refine ⟨quotient k (denominator z), quotient_mem_RATplus hkNat hden, ?_⟩
      rw [th47 one_isNatural hkNat hden hden0, ← hkEq, th41 hden hden0]; rfl
    have hmul := th82 one_mem_RATplus (quotient_mem_RATplus one_isNatural hden) hsR h1le
    rw [mul_comm one_mem_RATplus hsR, th53 hsR] at hmul
    have hzEq' : mul (quotient FUNCT_3.one (denominator z)) s = z := by
      have hsEq : s = quotient s FUNCT_3.one := ((th40 hsNat one_isNatural).2).symm
      calc mul (quotient FUNCT_3.one (denominator z)) s
          = mul (quotient FUNCT_3.one (denominator z)) (quotient s FUNCT_3.one) :=
            congrArg (mul (quotient FUNCT_3.one (denominator z))) hsEq
        _ = quotient (FUNCT_3.one *ᵒ s) (denominator z *ᵒ FUNCT_3.one) :=
            th49 one_isNatural hden hsNat one_isNatural
        _ = quotient s (denominator z) :=
            by rw [mul_one_left (nat_ord hsNat), mul_one_right (nat_ord hden)]
        _ = z := th39 hz
    exact hzEq' ▸ hmul
  refine ⟨s, hsR, hsNat, ?_⟩
  rw [hzEq, mul_comm ht hz]
  exact th82 hsR hz ht hzle

/-- `ARYTM_3:sch 1` (`DisNat`). -/
theorem sch_DisNat {n0 n1 n2 : TarskiSet.{u}}
    (P : TarskiSet.{u} → Prop)
    (_hn0R : n0 ∈ RATplus) (_hn1R : n1 ∈ RATplus) (_hn2R : n2 ∈ RATplus)
    (hA1 : n1 = FUNCT_3.one) (hA2 : n0 = ∅) (hA3 : n2 ∈ ORDINAL1.omega)
    (hA4 : P n0) (hA5 : ¬ P n2) :
    ∃ s, s ∈ RATplus ∧ s ∈ ORDINAL1.omega ∧ P s ∧ ¬ P (add s n1) := by
  subst hA1; subst hA2
  -- By ORDINAL1.sch_OrdinalMin, take the least natural ordinal m with ¬ P m
  let Q : TarskiSet.{u} → Prop := fun m => ORDINAL1.isNatural m ∧ ¬ P m
  obtain ⟨m, _hmOrd, ⟨hmNat, hnotPm⟩, hMin⟩ :=
    ORDINAL1.sch_OrdinalMin Q ⟨n2, nat_ord hA3, hA3, hA5⟩
  have hmNe0 : m ≠ ∅ := fun h => hnotPm (h ▸ hA4)
  -- Since m ∈ omega and m ≠ ∅, m = succ s for some s ∈ omega
  have hsucc : ∃ s, ORDINAL1.isNatural s ∧ m = ORDINAL1.succ s := by
    let R : TarskiSet.{u} → Prop := fun n =>
      n ≠ ∅ → ∃ s, ORDINAL1.isNatural s ∧ n = ORDINAL1.succ s
    exact ORDINAL2.sch_OmegaInd hmNat R (fun h => (h rfl).elim) (fun n hn _ _ => ⟨n, hn, rfl⟩) hmNe0
  obtain ⟨s, hsNat, hms⟩ := hsucc
  have hPs : P s := by
    apply Classical.byContradiction
    intro hnotPs
    have hsub : m ⊆ s := hMin s (nat_ord hsNat) ⟨hsNat, hnotPs⟩
    exact not_mem_self s (hsub s (hms ▸ ORDINAL1.th6 s))
  refine ⟨s, lm5 s hsNat, hsNat, hPs, ?_⟩
  rw [← def1, th58 (lm5 s hsNat) one_mem_RATplus (nat_ord hsNat) (nat_ord one_isNatural),
      def1, ORDINAL2.th31 (nat_ord hsNat), ← hms]
  exact hnotPm

end ARYTM_3
