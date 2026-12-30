/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/xxreal_0.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.XREGULAR
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0

/-!
# Introduction to Arithmetic of Extended Real Numbers

1–1 Lean rendering of Mizar article `XXREAL_0`
(`vendor/mml/xxreal_0.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 49 in `mizarccl_translation_order.yaml`).

Covers:
- All 11 definitions (`def1`–`def11`: `isExtReal`, `posInfty` `+infty`,
  `negInfty` `-infty`, `ExtREAL` redefinition, `le`/`lt`, `isPositive`,
  `isNegative`, `isZero`, `min`, `max`, `IFGT`);
- All 50 theorem slots (`th1`–`th50`; no canceled slots), lemmas `lm1`–`lm9`,
  and all cluster registrations.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace XXREAL_0

local infix:50 " ≤ᵖ " => ARYTM_2.le

private theorem zero_mem_REALplus : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus :=
  ARYTM_2.th20.{u, u}.1

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ zero_mem_REALplus

private theorem le_refl_plus {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) : x ≤ᵖ x :=
  ARYTM_2.th19 hx zero_mem_REALplus hx (by rw [ARYTM_2.add_comm]; unfold ARYTM_2.add; rw [ite_eq_left rfl])

private theorem not_mem_self (X : TarskiSet.{u}) : X ∉ X :=
  fun h => XREGULAR.th7 ⟨h, h, h⟩

private theorem not_pair_of_zero_mem {X a b : TarskiSet.{u}}
    (h0 : (∅ : TarskiSet.{u}) ∈ X) (hEq : X = TARSKI.pair a b) : False := by
  rw [hEq] at h0
  rcases (TARSKI.def2 _ _ _).mp h0 with h1 | h1
  · have hm : a ∈ (∅ : TarskiSet.{u}) := by
      have : a ∈ TARSKI.upair a b := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      rwa [← h1] at this
    exact (XBOOLE_0.empty_iff _).mp hm
  · have hm : a ∈ (∅ : TarskiSet.{u}) := by
      have : a ∈ TARSKI.singleton a := (TARSKI.def1 _ _).mpr rfl
      rwa [← h1] at this
    exact (XBOOLE_0.empty_iff _).mp hm

/-! ## Extended reals and infinities (`Def1`–`Def4`) -/

/-- `XXREAL_0:def 1` — `x is ext-real`. -/
def isExtReal (x : TarskiSet.{u}) : Prop :=
  x ∈ NUMBERS.ExtREAL

theorem def1 (x : TarskiSet.{u}) : isExtReal x ↔ x ∈ NUMBERS.ExtREAL := Iff.rfl

/-- `XXREAL_0:def 2` — `+infty = REAL`. -/
noncomputable def posInfty : TarskiSet.{u} := NUMBERS.REAL

theorem def2 : (posInfty : TarskiSet.{u}) = NUMBERS.REAL := rfl

/-- `XXREAL_0:def 3` — `-infty = [0, REAL]`. -/
noncomputable def negInfty : TarskiSet.{u} := TARSKI.pair ∅ NUMBERS.REAL

theorem def3 : (negInfty : TarskiSet.{u}) = TARSKI.pair ∅ NUMBERS.REAL := rfl

/-- `XXREAL_0:def 4` — redefinition `ExtREAL = REAL ∪ {+infty, -infty}`. -/
theorem def4 :
    (NUMBERS.ExtREAL : TarskiSet.{u}) =
      NUMBERS.REAL ∪ TARSKI.upair posInfty negInfty := rfl

/-- Registration: `+infty` is ext-real. -/
theorem posInfty_isExtReal : isExtReal (posInfty : TarskiSet.{u}) :=
  (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))

/-- Registration: `-infty` is ext-real. -/
theorem negInfty_isExtReal : isExtReal (negInfty : TarskiSet.{u}) :=
  (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))

/-- Registration: existence of an ext-real number. -/
theorem exists_extReal : ∃ x : TarskiSet.{u}, isExtReal x :=
  ⟨posInfty, posInfty_isExtReal⟩

/-- Registration: every `Element of ExtREAL` is ext-real. -/
theorem extReal_mem_isExtReal {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.ExtREAL) : isExtReal x := hx

/-- Registration: sethood of ext-real numbers. -/
theorem sethood_extReal : ∃ X : TarskiSet.{u}, ∀ x : TarskiSet.{u}, isExtReal x → x ∈ X :=
  ⟨NUMBERS.ExtREAL, fun _ hx => hx⟩

/-- Registration: every natural number is ext-real. -/
theorem natural_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : isExtReal n :=
  (XBOOLE_0.def3 _ _ _).mpr (Or.inl (NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 n).mp hn)))

theorem real_isExtReal {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) : isExtReal x :=
  (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)

/-! ## Non-membership lemmas (`Lm1`–`Lm5`, `Lm9`) -/

/-- `XXREAL_0:Lm1` — `+infty ≠ [0, 0]`. -/
theorem lm1 : (posInfty : TarskiSet.{u}) ≠ TARSKI.pair ∅ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ posInfty := zero_mem_REAL
  rw [h] at h0
  rcases (TARSKI.def2 _ _ _).mp h0 with h1 | h1
  · have hm : (∅ : TarskiSet.{u}) ∈ (∅ : TarskiSet.{u}) := by
      have : (∅ : TarskiSet.{u}) ∈ TARSKI.upair (∅ : TarskiSet.{u}) ∅ :=
        (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      rwa [← h1] at this
    exact (XBOOLE_0.empty_iff _).mp hm
  · have hm : (∅ : TarskiSet.{u}) ∈ (∅ : TarskiSet.{u}) := by
      have : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
        (TARSKI.def1 _ _).mpr rfl
      rwa [← h1] at this
    exact (XBOOLE_0.empty_iff _).mp hm

/-- `XXREAL_0:8` — `+infty ∉ REAL`. -/
theorem th8 : (posInfty : TarskiSet.{u}) ∉ NUMBERS.REAL :=
  not_mem_self NUMBERS.REAL

/-- `XXREAL_0:Lm2` — `+infty ∉ REAL+`. -/
theorem lm2 : (posInfty : TarskiSet.{u}) ∉ ARYTM_2.REALplus :=
  fun h => th8 (ARYTM_0.th1 _ h)

/-- `XXREAL_0:11` — `-infty ∉ REAL`. -/
theorem th11 : (negInfty : TarskiSet.{u}) ∉ NUMBERS.REAL := by
  intro h
  have h1 : (NUMBERS.REAL : TarskiSet.{u}) ∈ TARSKI.upair ∅ NUMBERS.REAL :=
    (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have h2 : TARSKI.upair ∅ (NUMBERS.REAL : TarskiSet.{u}) ∈ negInfty :=
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  exact XREGULAR.th7 ⟨h1, h2, h⟩

/-- `XXREAL_0:Lm3` — `-infty ∉ REAL+`. -/
theorem lm3 : (negInfty : TarskiSet.{u}) ∉ ARYTM_2.REALplus :=
  fun h => th11 (ARYTM_0.th1 _ h)

/-- `XXREAL_0:Lm4` — `+infty ∉ [:{0}, REAL+:]`. -/
theorem lm4 : (posInfty : TarskiSet.{u}) ∉ ARYTM_0.negSet := by
  intro h
  obtain ⟨a, b, _, _, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp h
  exact not_pair_of_zero_mem zero_mem_REAL hEq

/-- `XXREAL_0:Lm5` — `-infty ∉ [:{0}, REAL+:]`. -/
theorem lm5 : (negInfty : TarskiSet.{u}) ∉ ARYTM_0.negSet := by
  intro h
  obtain ⟨_, b, _, hb, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp h
  have hRb : (NUMBERS.REAL : TarskiSet.{u}) = b := (XTUPLE_0.th1 hEq).2
  exact lm2 (by rw [def2, hRb]; exact hb)

private theorem posInfty_ne_negInfty : (posInfty : TarskiSet.{u}) ≠ negInfty :=
  fun h => not_pair_of_zero_mem zero_mem_REAL h

/-- `XXREAL_0:Lm9` — every ext-real is in `REAL`, `+infty`, or `-infty`. -/
theorem lm9 {a : TarskiSet.{u}} (ha : isExtReal a) :
    a ∈ NUMBERS.REAL ∨ a = posInfty ∨ a = negInfty := by
  rcases (XBOOLE_0.def3 _ _ _).mp ha with hR | hInf
  · exact Or.inl hR
  · exact Or.inr ((TARSKI.def2 _ _ _).mp hInf)

/-- `XXREAL_0:14` — `a ∈ REAL ∨ a = +infty ∨ a = -infty`. -/
theorem th14 {a : TarskiSet.{u}} (ha : isExtReal a) :
    a ∈ NUMBERS.REAL ∨ a = posInfty ∨ a = negInfty :=
  lm9 ha

private theorem extReal_cases {a : TarskiSet.{u}} (ha : isExtReal a) :
    a = negInfty ∨
    (∃ a' : TarskiSet.{u}, a' ∈ ARYTM_2.REALplus ∧ a' ≠ ∅ ∧ a = TARSKI.pair ∅ a') ∨
    a ∈ ARYTM_2.REALplus ∨
    a = posInfty := by
  rcases lm9 ha with hR | rfl | rfl
  · rw [NUMBERS.def1, XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1] at hR
    rcases hR.1 with hRp | hNeg
    · exact Or.inr (Or.inr (Or.inl hRp))
    · obtain ⟨u, v, hu, hv, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hNeg
      have hu0 : u = ∅ := (TARSKI.def1 _ _).mp hu
      rw [hu0] at hEq
      refine Or.inr (Or.inl ⟨v, hv, ?_, hEq⟩)
      intro hv0; exact hR.2 (by rw [hEq, hv0])
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl

/-! ## Order on extended reals (`Def5`, `Lm6`–`Lm8`, `Th1`–`Th13`) -/

/-- `XXREAL_0:def 5` — order `x ≤ y` on extended real numbers. -/
def le (x y : TarskiSet.{u}) : Prop :=
  if x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus then x ≤ᵖ y
  else if x ∈ ARYTM_0.negSet ∧ y ∈ ARYTM_0.negSet then XTUPLE_0.snd y ≤ᵖ XTUPLE_0.snd x
  else (y ∈ ARYTM_2.REALplus ∧ x ∈ ARYTM_0.negSet) ∨ x = negInfty ∨ y = posInfty

/-- Strict order `x < y` on extended real numbers. -/
def lt (x y : TarskiSet.{u}) : Prop :=
  le x y ∧ x ≠ y

local infix:50 " ≤ᵉ " => le
local infix:50 " <ᵉ " => lt

private theorem pair_mem_negSet {a' : TarskiSet.{u}} (ha' : a' ∈ ARYTM_2.REALplus) :
    TARSKI.pair ∅ a' ∈ ARYTM_0.negSet :=
  ZFMISC_1.th87.mpr ⟨ARYTM_0.lm1, ha'⟩

private theorem pair_not_mem_REALplus (a' : TarskiSet.{u}) :
    TARSKI.pair ∅ a' ∉ ARYTM_2.REALplus :=
  fun h => ARYTM_2.th3 ⟨a', h⟩

private theorem not_mem_negSet_of_REALplus {a : TarskiSet.{u}} (ha : a ∈ ARYTM_2.REALplus) :
    a ∉ ARYTM_0.negSet := fun h => by
  have hm : a ∈ (ARYTM_2.REALplus : TarskiSet.{u}) ∩ ARYTM_0.negSet :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨ha, h⟩
  rw [show ((ARYTM_2.REALplus : TarskiSet.{u}) ∩ ARYTM_0.negSet) = ∅ from ARYTM_0.th5] at hm
  exact (XBOOLE_0.empty_iff a).mp hm

theorem le_pos_pos {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    (x ≤ᵉ y) ↔ (x ≤ᵖ y) := by
  unfold le; rw [ite_eq_left ⟨hx, hy⟩]

theorem le_neg_neg {x' y' : TarskiSet.{u}}
    (hx' : x' ∈ ARYTM_2.REALplus) (hy' : y' ∈ ARYTM_2.REALplus) :
    (TARSKI.pair ∅ x' ≤ᵉ TARSKI.pair ∅ y') ↔ (y' ≤ᵖ x') := by
  unfold le
  rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_left ⟨pair_mem_negSet hx', pair_mem_negSet hy'⟩,
      XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

theorem le_neg_pos {x' y : TarskiSet.{u}}
    (hx' : x' ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    TARSKI.pair ∅ x' ≤ᵉ y := by
  unfold le
  rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => not_mem_negSet_of_REALplus hy h.2)]
  exact Or.inl ⟨hy, pair_mem_negSet hx'⟩

theorem not_le_pos_neg {x y' : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy' : y' ∈ ARYTM_2.REALplus) :
    ¬ (x ≤ᵉ TARSKI.pair ∅ y') := by
  unfold le
  rw [ite_eq_right (fun h => pair_not_mem_REALplus y' h.2),
      ite_eq_right (fun h => not_mem_negSet_of_REALplus hx h.1)]
  rintro (⟨h1, _⟩ | h2 | h3)
  · exact pair_not_mem_REALplus y' h1
  · exact lm3 (h2 ▸ hx)
  · exact lm4 (h3 ▸ pair_mem_negSet hy')

/-- `XXREAL_0:3` — `a ≤ +infty`. -/
theorem th3 (a : TarskiSet.{u}) : a ≤ᵉ posInfty := by
  unfold le
  rw [ite_eq_right (fun h => lm2 h.2), ite_eq_right (fun h => lm4 h.2)]
  exact Or.inr (Or.inr rfl)

/-- `XXREAL_0:5` — `-infty ≤ a`. -/
theorem th5 (a : TarskiSet.{u}) : negInfty ≤ᵉ a := by
  unfold le
  rw [ite_eq_right (fun h => lm3 h.1), ite_eq_right (fun h => lm5 h.1)]
  exact Or.inr (Or.inl rfl)

/-- `XXREAL_0:Lm7` — `a ≤ -infty → a = -infty`. -/
theorem lm7 {a : TarskiSet.{u}} (h : a ≤ᵉ negInfty) : a = negInfty := by
  unfold le at h
  rw [ite_eq_right (fun hc => lm3 hc.2), ite_eq_right (fun hc => lm5 hc.2)] at h
  rcases h with ⟨h1, _⟩ | h2 | h3
  · exact False.elim (lm3 h1)
  · exact h2
  · exact False.elim (posInfty_ne_negInfty h3.symm)

/-- `XXREAL_0:Lm8` — `+infty ≤ a → a = +infty`. -/
theorem lm8 {a : TarskiSet.{u}} (h : posInfty ≤ᵉ a) : a = posInfty := by
  unfold le at h
  rw [ite_eq_right (fun hc => lm2 hc.1), ite_eq_right (fun hc => lm4 hc.1)] at h
  rcases h with ⟨_, h1⟩ | h2 | h3
  · exact False.elim (lm4 h1)
  · exact False.elim (posInfty_ne_negInfty h2)
  · exact h3

/-- `XXREAL_0:4` — `+infty ≤ a → a = +infty`. -/
theorem th4 {a : TarskiSet.{u}} (h : posInfty ≤ᵉ a) : a = posInfty := lm8 h

/-- `XXREAL_0:6` — `a ≤ -infty → a = -infty`. -/
theorem th6 {a : TarskiSet.{u}} (h : a ≤ᵉ negInfty) : a = negInfty := lm7 h

/-- `XXREAL_0:Lm6` — `-infty < +infty`. -/
theorem lm6 : (negInfty : TarskiSet.{u}) <ᵉ posInfty :=
  ⟨th3 negInfty, posInfty_ne_negInfty.symm⟩

/-- `XXREAL_0:7` — `-infty < +infty`. -/
theorem th7 : (negInfty : TarskiSet.{u}) <ᵉ posInfty := lm6

/-- `XXREAL_0:def 5` reflexivity: `x ≤ x`. -/
theorem le_refl {x : TarskiSet.{u}} (hx : isExtReal x) : x ≤ᵉ x := by
  rcases extReal_cases hx with rfl | ⟨x', hx', _, rfl⟩ | hxP | rfl
  · exact th5 negInfty
  · exact (le_neg_neg hx' hx').mpr (le_refl_plus hx')
  · exact (le_pos_pos hxP hxP).mpr (le_refl_plus hxP)
  · exact th3 posInfty

/-- `XXREAL_0:def 5` connectedness: `x ≤ y ∨ y ≤ x`. -/
theorem le_connected {x y : TarskiSet.{u}} (hx : isExtReal x) (hy : isExtReal y) :
    x ≤ᵉ y ∨ y ≤ᵉ x := by
  rcases extReal_cases hx with rfl | ⟨x', hx', _, rfl⟩ | hxP | rfl
  · exact Or.inl (th5 y)
  · rcases extReal_cases hy with rfl | ⟨y', hy', _, rfl⟩ | hyP | rfl
    · exact Or.inr (th5 _)
    · rcases ARYTM_2.le_connected hx' hy' with h | h
      · exact Or.inr ((le_neg_neg hy' hx').mpr h)
      · exact Or.inl ((le_neg_neg hx' hy').mpr h)
    · exact Or.inl (le_neg_pos hx' hyP)
    · exact Or.inl (th3 _)
  · rcases extReal_cases hy with rfl | ⟨y', hy', _, rfl⟩ | hyP | rfl
    · exact Or.inr (th5 x)
    · exact Or.inr (le_neg_pos hy' hxP)
    · rcases ARYTM_2.le_connected hxP hyP with h | h
      · exact Or.inl ((le_pos_pos hxP hyP).mpr h)
      · exact Or.inr ((le_pos_pos hyP hxP).mpr h)
    · exact Or.inl (th3 x)
  · exact Or.inr (th3 y)

/-- `XXREAL_0:def 5` characterization. -/
theorem def5 {x y : TarskiSet.{u}} (_hx : isExtReal x) (_hy : isExtReal y) :
    (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus →
      ((x ≤ᵉ y) ↔ ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = x' ∧ y = y' ∧ x' ≤ᵖ y')) ∧
    (x ∈ ARYTM_0.negSet ∧ y ∈ ARYTM_0.negSet →
      ((x ≤ᵉ y) ↔ ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = TARSKI.pair ∅ x' ∧ y = TARSKI.pair ∅ y' ∧ y' ≤ᵖ x')) ∧
    (¬ (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus) →
     ¬ (x ∈ ARYTM_0.negSet ∧ y ∈ ARYTM_0.negSet) →
      ((x ≤ᵉ y) ↔ (y ∈ ARYTM_2.REALplus ∧ x ∈ ARYTM_0.negSet) ∨ x = negInfty ∨ y = posInfty)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hxP, hyP⟩
    rw [le_pos_pos hxP hyP]
    exact ⟨fun h => ⟨x, y, hxP, hyP, rfl, rfl, h⟩,
           fun ⟨x', y', _, _, hxEq, hyEq, h⟩ => hxEq ▸ hyEq ▸ h⟩
  · rintro ⟨hxN, hyN⟩
    obtain ⟨a, x', ha, hx', hxEq⟩ := (ZFMISC_1.def2 _ _ _).mp hxN
    obtain ⟨b, y', hb, hy', hyEq⟩ := (ZFMISC_1.def2 _ _ _).mp hyN
    have ha0 : a = ∅ := (TARSKI.def1 _ _).mp ha
    have hb0 : b = ∅ := (TARSKI.def1 _ _).mp hb
    subst ha0; subst hb0; subst hxEq; subst hyEq
    rw [le_neg_neg hx' hy']
    constructor
    · intro h; exact ⟨x', y', hx', hy', rfl, rfl, h⟩
    · rintro ⟨u, v, _, _, hu, hv, h⟩
      rw [(XTUPLE_0.th1 hu).2, (XTUPLE_0.th1 hv).2]; exact h
  · intro h1 h2
    unfold le; rw [ite_eq_right h1, ite_eq_right h2]

/-- `XXREAL_0:1` — antisymmetry: `a ≤ b ∧ b ≤ a → a = b`. -/
theorem th1 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b := by
  rcases extReal_cases ha with rfl | ⟨a', ha', _, rfl⟩ | haP | rfl
  · exact (lm7 hba).symm
  · rcases extReal_cases hb with rfl | ⟨b', hb', _, rfl⟩ | hbP | rfl
    · exact lm7 hab
    · have h1 := (le_neg_neg ha' hb').mp hab
      have h2 := (le_neg_neg hb' ha').mp hba
      exact congrArg (TARSKI.pair ∅) (ARYTM_1.th4 ha' hb' h2 h1)
    · exact False.elim (not_le_pos_neg hbP ha' hba)
    · exact lm8 hba
  · rcases extReal_cases hb with rfl | ⟨b', hb', _, rfl⟩ | hbP | rfl
    · exact lm7 hab
    · exact False.elim (not_le_pos_neg haP hb' hab)
    · exact ARYTM_1.th4 haP hbP ((le_pos_pos haP hbP).mp hab) ((le_pos_pos hbP haP).mp hba)
    · exact lm8 hba
  · exact (lm8 hab).symm

/-- `XXREAL_0:2` — transitivity: `a ≤ b ∧ b ≤ c → a ≤ c`. -/
theorem th2 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c := by
  rcases extReal_cases ha with rfl | ⟨a', ha', _, rfl⟩ | haP | rfl
  · exact th5 c
  · rcases extReal_cases hc with rfl | ⟨c', hc', _, rfl⟩ | hcP | rfl
    · rcases extReal_cases hb with rfl | ⟨b', hb', _, rfl⟩ | hbP | rfl
      · exact hab
      · exact False.elim (lm5 ((lm7 hbc) ▸ pair_mem_negSet hb'))
      · exact False.elim (lm3 ((lm7 hbc) ▸ hbP))
      · exact False.elim (posInfty_ne_negInfty (lm7 hbc))
    · rcases extReal_cases hb with rfl | ⟨b', hb', _, rfl⟩ | hbP | rfl
      · exact False.elim (lm5 ((lm7 hab) ▸ pair_mem_negSet ha'))
      · exact (le_neg_neg ha' hc').mpr
          (ARYTM_1.th3 hc' hb' ha' ((le_neg_neg hb' hc').mp hbc) ((le_neg_neg ha' hb').mp hab))
      · exact False.elim (not_le_pos_neg hbP hc' hbc)
      · exact False.elim (lm4 ((lm8 hbc) ▸ pair_mem_negSet hc'))
    · exact le_neg_pos ha' hcP
    · exact th3 _
  · rcases extReal_cases hc with rfl | ⟨c', hc', _, rfl⟩ | hcP | rfl
    · have hbneg := lm7 hbc
      rw [hbneg] at hab
      exact False.elim (lm3 ((lm7 hab) ▸ haP))
    · rcases extReal_cases hb with rfl | ⟨b', hb', _, rfl⟩ | hbP | rfl
      · exact False.elim (lm3 ((lm7 hab) ▸ haP))
      · exact False.elim (not_le_pos_neg haP hb' hab)
      · exact False.elim (not_le_pos_neg hbP hc' hbc)
      · exact False.elim (lm4 ((lm8 hbc) ▸ pair_mem_negSet hc'))
    · rcases extReal_cases hb with rfl | ⟨b', hb', _, rfl⟩ | hbP | rfl
      · exact False.elim (lm3 ((lm7 hab) ▸ haP))
      · exact False.elim (not_le_pos_neg haP hb' hab)
      · exact (le_pos_pos haP hcP).mpr
          (ARYTM_1.th3 haP hbP hcP ((le_pos_pos haP hbP).mp hab) ((le_pos_pos hbP hcP).mp hbc))
      · exact False.elim (lm2 ((lm8 hbc) ▸ hcP))
    · exact th3 a
  · rw [lm8 hab] at hbc; exact hbc

/-- `XXREAL_0:9` — `a ∈ REAL → a < +infty`. -/
theorem th9 {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) : a <ᵉ posInfty :=
  ⟨th3 a, fun h => th8 (h ▸ ha)⟩

/-- `XXREAL_0:10` — `a ∈ REAL ∧ a ≤ b → b ∈ REAL ∨ b = +infty`. -/
theorem th10 {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) (hb : isExtReal b)
    (hab : a ≤ᵉ b) : b ∈ NUMBERS.REAL ∨ b = posInfty := by
  rcases lm9 hb with hR | rfl | rfl
  · exact Or.inl hR
  · exact Or.inr rfl
  · exact False.elim (th11 ((lm7 hab) ▸ ha))

/-- `XXREAL_0:12` — `a ∈ REAL → -infty < a`. -/
theorem th12 {a : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) : negInfty <ᵉ a :=
  ⟨th5 a, fun h => th11 (h.symm ▸ ha)⟩

/-- `XXREAL_0:13` — `a ∈ REAL ∧ b ≤ a → b ∈ REAL ∨ b = -infty`. -/
theorem th13 {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) (hb : isExtReal b)
    (hba : b ≤ᵉ a) : b ∈ NUMBERS.REAL ∨ b = negInfty := by
  rcases lm9 hb with hR | rfl | rfl
  · exact Or.inl hR
  · exact False.elim (th8 ((lm8 hba) ▸ ha))
  · exact Or.inr rfl

private theorem lt_iff_not_le {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    (a <ᵉ b) ↔ ¬ (b ≤ᵉ a) := by
  constructor
  · rintro ⟨hab, hne⟩ hba; exact hne (th1 ha hb hab hba)
  · intro hnot
    refine ⟨(le_connected ha hb).resolve_right hnot, ?_⟩
    intro hEq; rw [hEq] at hnot; exact hnot (le_refl hb)

private theorem le_of_lt {a b : TarskiSet.{u}} (h : a <ᵉ b) : a ≤ᵉ b := h.1

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨th2 ha hb hc hab hbc.1, fun hEq => hbc.2 (th1 hb hc hbc.1 (hEq ▸ hab))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨th2 ha hb hc hab.1 hbc, fun hEq => hab.2 (th1 ha hb hab.1 (hEq.symm ▸ hbc))⟩

/-! ## Sign attributes and registrations (`Def6`–`Def8`) -/

/-- `XXREAL_0:def 6` — `a is positive` (`0 < a`). -/
def isPositive (a : TarskiSet.{u}) : Prop := (∅ : TarskiSet.{u}) <ᵉ a

/-- `XXREAL_0:def 7` — `a is negative` (`a < 0`). -/
def isNegative (a : TarskiSet.{u}) : Prop := a <ᵉ (∅ : TarskiSet.{u})

/-- `XXREAL_0:def 8` — `a is zero` (`a = 0`). -/
def isZero (a : TarskiSet.{u}) : Prop := a = ∅

theorem def6 (a : TarskiSet.{u}) : isPositive a ↔ (∅ : TarskiSet.{u}) <ᵉ a := Iff.rfl
theorem def7 (a : TarskiSet.{u}) : isNegative a ↔ a <ᵉ (∅ : TarskiSet.{u}) := Iff.rfl
theorem def8 (a : TarskiSet.{u}) : isZero a ↔ a = ∅ := Iff.rfl

private theorem zero_isExtReal : isExtReal (∅ : TarskiSet.{u}) :=
  real_isExtReal zero_mem_REAL

/-- Registrations for `positive`, `negative`, `zero`. -/
theorem positive_not_negative {a : TarskiSet.{u}} (ha : isExtReal a) (hp : isPositive a) :
    ¬ isNegative a :=
  fun hn => hp.2 (th1 zero_isExtReal ha hp.1 hn.1)

theorem positive_not_zero {a : TarskiSet.{u}} (hp : isPositive a) : ¬ isZero a :=
  fun hz => hp.2 hz.symm

theorem nonneg_nonzero_positive {a : TarskiSet.{u}} (ha : isExtReal a)
    (hnn : ¬ isNegative a) (hnz : ¬ isZero a) : isPositive a :=
  ⟨(le_connected zero_isExtReal ha).resolve_right (fun h => hnn ⟨h, hnz⟩),
   fun h => hnz h.symm⟩

theorem negative_not_positive {a : TarskiSet.{u}} (ha : isExtReal a) (hn : isNegative a) :
    ¬ isPositive a :=
  fun hp => positive_not_negative ha hp hn

theorem negative_not_zero {a : TarskiSet.{u}} (hn : isNegative a) : ¬ isZero a :=
  fun hz => hn.2 hz

theorem nonpos_nonzero_negative {a : TarskiSet.{u}} (ha : isExtReal a)
    (hnp : ¬ isPositive a) (hnz : ¬ isZero a) : isNegative a :=
  ⟨(le_connected ha zero_isExtReal).resolve_right (fun h => hnp ⟨h, fun h0 => hnz h0.symm⟩),
   hnz⟩

theorem zero_not_negative {a : TarskiSet.{u}} (hz : isZero a) : ¬ isNegative a :=
  fun hn => hn.2 hz

theorem zero_not_positive {a : TarskiSet.{u}} (hz : isZero a) : ¬ isPositive a :=
  fun hp => hp.2 hz.symm

theorem nonneg_nonpos_zero {a : TarskiSet.{u}} (ha : isExtReal a)
    (hnn : ¬ isNegative a) (hnp : ¬ isPositive a) : isZero a :=
  Classical.byContradiction fun hnz => hnp (nonneg_nonzero_positive ha hnn hnz)

theorem posInfty_isPositive : isPositive (posInfty : TarskiSet.{u}) :=
  th9 zero_mem_REAL

theorem negInfty_isNegative : isNegative (negInfty : TarskiSet.{u}) :=
  th12 zero_mem_REAL

theorem exists_positive_extReal : ∃ a : TarskiSet.{u}, isExtReal a ∧ isPositive a :=
  ⟨posInfty, posInfty_isExtReal, posInfty_isPositive⟩

theorem exists_negative_extReal : ∃ a : TarskiSet.{u}, isExtReal a ∧ isNegative a :=
  ⟨negInfty, negInfty_isExtReal, negInfty_isNegative⟩

theorem exists_zero_extReal : ∃ a : TarskiSet.{u}, isExtReal a ∧ isZero a :=
  ⟨∅, zero_isExtReal, rfl⟩

/-! ## `min` and `max` (`Def9`–`Def10`, `Th15`–`Th44`) -/

/-- `XXREAL_0:def 9` — `min(a, b)`. -/
noncomputable def min (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  if a ≤ᵉ b then a else b

/-- `XXREAL_0:def 10` — `max(a, b)`. -/
noncomputable def max (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  if b ≤ᵉ a then a else b

theorem def9 (a b : TarskiSet.{u}) : min a b = if a ≤ᵉ b then a else b := rfl
theorem def10 (a b : TarskiSet.{u}) : max a b = if b ≤ᵉ a then a else b := rfl

theorem min_comm {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    min a b = min b a := by
  unfold min
  by_cases hab : a ≤ᵉ b
  · by_cases hba : b ≤ᵉ a
    · rw [ite_eq_left hab, ite_eq_left hba]; exact th1 ha hb hab hba
    · rw [ite_eq_left hab, ite_eq_right hba]
  · have hba : b ≤ᵉ a := (le_connected ha hb).resolve_left hab
    rw [ite_eq_right hab, ite_eq_left hba]

theorem min_idem {a : TarskiSet.{u}} : min a a = a := by
  unfold min; by_cases h : a ≤ᵉ a <;> simp [h]

theorem max_comm {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    max a b = max b a := by
  unfold max
  by_cases hba : b ≤ᵉ a
  · by_cases hab : a ≤ᵉ b
    · rw [ite_eq_left hba, ite_eq_left hab]; exact th1 ha hb hab hba
    · rw [ite_eq_left hba, ite_eq_right hab]
  · have hab : a ≤ᵉ b := (le_connected ha hb).resolve_right hba
    rw [ite_eq_right hba, ite_eq_left hab]

theorem max_idem {a : TarskiSet.{u}} : max a a = a := by
  unfold max; by_cases h : a ≤ᵉ a <;> simp [h]

/-- `XXREAL_0:15` — `min(a, b) = a ∨ min(a, b) = b`. -/
theorem th15 (a b : TarskiSet.{u}) : min a b = a ∨ min a b = b := by
  unfold min; by_cases h : a ≤ᵉ b
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

/-- `XXREAL_0:16` — `max(a, b) = a ∨ max(a, b) = b`. -/
theorem th16 (a b : TarskiSet.{u}) : max a b = a ∨ max a b = b := by
  unfold max; by_cases h : b ≤ᵉ a
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

/-- Registration: `min(a, b)` is ext-real. -/
theorem min_isExtReal {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    isExtReal (min a b) :=
  (th15 a b).elim (fun h => by rw [h]; exact ha) (fun h => by rw [h]; exact hb)

/-- Registration: `max(a, b)` is ext-real. -/
theorem max_isExtReal {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    isExtReal (max a b) :=
  (th16 a b).elim (fun h => by rw [h]; exact ha) (fun h => by rw [h]; exact hb)

/-- `XXREAL_0:17` — `min(a, b) ≤ a`. -/
theorem th17 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    min a b ≤ᵉ a := by
  unfold min; by_cases h : a ≤ᵉ b
  · rw [ite_eq_left h]; exact le_refl ha
  · rw [ite_eq_right h]; exact (le_connected ha hb).resolve_left h

private theorem min_le_right {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    min a b ≤ᵉ b := by
  rw [min_comm ha hb]; exact th17 hb ha

/-- `XXREAL_0:18` — `a ≤ b ∧ c ≤ d → min(a, c) ≤ min(b, d)`. -/
theorem th18 {a b c d : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) (hd : isExtReal d)
    (hab : a ≤ᵉ b) (hcd : c ≤ᵉ d) : min a c ≤ᵉ min b d := by
  rcases th15 b d with hEq | hEq <;> rw [hEq]
  · exact th2 (min_isExtReal ha hc) ha hb (th17 ha hc) hab
  · exact th2 (min_isExtReal ha hc) hc hd (min_le_right ha hc) hcd

/-- `XXREAL_0:19` — `a < b ∧ c < d → min(a, c) < min(b, d)`. -/
theorem th19 {a b c d : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) (hd : isExtReal d)
    (hab : a <ᵉ b) (hcd : c <ᵉ d) : min a c <ᵉ min b d := by
  rcases th15 b d with hEq | hEq <;> rw [hEq]
  · exact lt_of_le_of_lt (min_isExtReal ha hc) ha hb (th17 ha hc) hab
  · exact lt_of_le_of_lt (min_isExtReal ha hc) hc hd (min_le_right ha hc) hcd

/-- `XXREAL_0:20` — `a ≤ b ∧ a ≤ c → a ≤ min(b, c)`. -/
theorem th20 {a b c : TarskiSet.{u}} (hab : a ≤ᵉ b) (hac : a ≤ᵉ c) :
    a ≤ᵉ min b c := by
  rcases th15 b c with hEq | hEq <;> rw [hEq] <;> assumption

/-- `XXREAL_0:21` — `a < b ∧ a < c → a < min(b, c)`. -/
theorem th21 {a b c : TarskiSet.{u}} (hab : a <ᵉ b) (hac : a <ᵉ c) :
    a <ᵉ min b c := by
  rcases th15 b c with hEq | hEq <;> rw [hEq] <;> assumption

/-- `XXREAL_0:22` — `a ≤ min(b, c) → a ≤ b`. -/
theorem th22 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (h : a ≤ᵉ min b c) : a ≤ᵉ b :=
  th2 ha (min_isExtReal hb hc) hb h (th17 hb hc)

/-- `XXREAL_0:23` — `a < min(b, c) → a < b`. -/
theorem th23 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (h : a <ᵉ min b c) : a <ᵉ b :=
  lt_of_lt_of_le ha (min_isExtReal hb hc) hb h (th17 hb hc)

/-- `XXREAL_0:24` — universal property of `min`. -/
theorem th24 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (hca : c ≤ᵉ a) (hcb : c ≤ᵉ b)
    (hmax : ∀ d, isExtReal d → d ≤ᵉ a → d ≤ᵉ b → d ≤ᵉ c) :
    c = min a b :=
  th1 hc (min_isExtReal ha hb) (th20 hca hcb)
    (hmax (min a b) (min_isExtReal ha hb) (th17 ha hb) (min_le_right ha hb))

/-- `XXREAL_0:25` — `a ≤ max(a, b)`. -/
theorem th25 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    a ≤ᵉ max a b := by
  unfold max; by_cases h : b ≤ᵉ a
  · rw [ite_eq_left h]; exact le_refl ha
  · rw [ite_eq_right h]; exact (le_connected ha hb).resolve_right h

private theorem right_le_max {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    b ≤ᵉ max a b := by
  rw [max_comm ha hb]; exact th25 hb ha

/-- `XXREAL_0:26` — `a ≤ b ∧ c ≤ d → max(a, c) ≤ max(b, d)`. -/
theorem th26 {a b c d : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) (hd : isExtReal d)
    (hab : a ≤ᵉ b) (hcd : c ≤ᵉ d) : max a c ≤ᵉ max b d := by
  rcases th16 a c with hEq | hEq <;> rw [hEq]
  · exact th2 ha hb (max_isExtReal hb hd) hab (th25 hb hd)
  · exact th2 hc hd (max_isExtReal hb hd) hcd (right_le_max hb hd)

/-- `XXREAL_0:27` — `a < b ∧ c < d → max(a, c) < max(b, d)`. -/
theorem th27 {a b c d : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) (hd : isExtReal d)
    (hab : a <ᵉ b) (hcd : c <ᵉ d) : max a c <ᵉ max b d := by
  rcases th16 a c with hEq | hEq <;> rw [hEq]
  · exact lt_of_lt_of_le ha hb (max_isExtReal hb hd) hab (th25 hb hd)
  · exact lt_of_lt_of_le hc hd (max_isExtReal hb hd) hcd (right_le_max hb hd)

/-- `XXREAL_0:28` — `b ≤ a ∧ c ≤ a → max(b, c) ≤ a`. -/
theorem th28 {a b c : TarskiSet.{u}} (hba : b ≤ᵉ a) (hca : c ≤ᵉ a) :
    max b c ≤ᵉ a := by
  rcases th16 b c with hEq | hEq <;> rw [hEq] <;> assumption

/-- `XXREAL_0:29` — `b < a ∧ c < a → max(b, c) < a`. -/
theorem th29 {a b c : TarskiSet.{u}} (hba : b <ᵉ a) (hca : c <ᵉ a) :
    max b c <ᵉ a := by
  rcases th16 b c with hEq | hEq <;> rw [hEq] <;> assumption

/-- `XXREAL_0:30` — `max(b, c) ≤ a → b ≤ a`. -/
theorem th30 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (h : max b c ≤ᵉ a) : b ≤ᵉ a :=
  th2 hb (max_isExtReal hb hc) ha (th25 hb hc) h

/-- `XXREAL_0:31` — `max(b, c) < a → b < a`. -/
theorem th31 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (h : max b c <ᵉ a) : b <ᵉ a :=
  lt_of_le_of_lt hb (max_isExtReal hb hc) ha (th25 hb hc) h

/-- `XXREAL_0:32` — universal property of `max`. -/
theorem th32 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (hac : a ≤ᵉ c) (hbc : b ≤ᵉ c)
    (hmin : ∀ d, isExtReal d → a ≤ᵉ d → b ≤ᵉ d → c ≤ᵉ d) :
    c = max a b :=
  th1 hc (max_isExtReal ha hb)
    (hmin (max a b) (max_isExtReal ha hb) (th25 ha hb) (right_le_max ha hb))
    (th28 hac hbc)

/-- `XXREAL_0:33` — associativity of `min`. -/
theorem th33 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) :
    min (min a b) c = min a (min b c) :=
  th1 (min_isExtReal (min_isExtReal ha hb) hc) (min_isExtReal ha (min_isExtReal hb hc))
    (th20 (th22 (min_isExtReal (min_isExtReal ha hb) hc) ha hb (th17 (min_isExtReal ha hb) hc))
          (th20 (th2 (min_isExtReal (min_isExtReal ha hb) hc) (min_isExtReal ha hb) hb
                  (th17 (min_isExtReal ha hb) hc) (min_le_right ha hb))
                (min_le_right (min_isExtReal ha hb) hc)))
    (th20 (th20 (th17 ha (min_isExtReal hb hc))
                (th2 (min_isExtReal ha (min_isExtReal hb hc)) (min_isExtReal hb hc) hb
                  (min_le_right ha (min_isExtReal hb hc)) (th17 hb hc)))
          (th2 (min_isExtReal ha (min_isExtReal hb hc)) (min_isExtReal hb hc) hc
            (min_le_right ha (min_isExtReal hb hc)) (min_le_right hb hc)))

/-- `XXREAL_0:34` — associativity of `max`. -/
theorem th34 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) :
    max (max a b) c = max a (max b c) :=
  th1 (max_isExtReal (max_isExtReal ha hb) hc) (max_isExtReal ha (max_isExtReal hb hc))
    (th28 (th28 (th25 ha (max_isExtReal hb hc))
                (th2 hb (max_isExtReal hb hc) (max_isExtReal ha (max_isExtReal hb hc))
                  (th25 hb hc) (right_le_max ha (max_isExtReal hb hc))))
          (th2 hc (max_isExtReal hb hc) (max_isExtReal ha (max_isExtReal hb hc))
            (right_le_max hb hc) (right_le_max ha (max_isExtReal hb hc))))
    (th28 (th2 ha (max_isExtReal ha hb) (max_isExtReal (max_isExtReal ha hb) hc)
            (th25 ha hb) (th25 (max_isExtReal ha hb) hc))
          (th28 (th2 hb (max_isExtReal ha hb) (max_isExtReal (max_isExtReal ha hb) hc)
                  (right_le_max ha hb) (th25 (max_isExtReal ha hb) hc))
                (right_le_max (max_isExtReal ha hb) hc)))

/-- `XXREAL_0:35` — absorption: `min(max(a, b), b) = b`. -/
theorem th35 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    min (max a b) b = b :=
  th1 (min_isExtReal (max_isExtReal ha hb) hb) hb
    (min_le_right (max_isExtReal ha hb) hb)
    (th20 (right_le_max ha hb) (le_refl hb))

/-- `XXREAL_0:36` — absorption: `max(min(a, b), b) = b`. -/
theorem th36 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    max (min a b) b = b :=
  th1 (max_isExtReal (min_isExtReal ha hb) hb) hb
    (th28 (min_le_right ha hb) (le_refl hb))
    (right_le_max (min_isExtReal ha hb) hb)

/-- `XXREAL_0:37` — modular law: `a ≤ c → max(a, min(b, c)) = min(max(a, b), c)`. -/
theorem th37 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c)
    (hac : a ≤ᵉ c) : max a (min b c) = min (max a b) c := by
  by_cases hbc : b ≤ᵉ c
  · have hmin : min b c = b := by unfold min; rw [ite_eq_left hbc]
    rw [hmin]
    unfold min; rw [ite_eq_left (th28 hac hbc)]
  · have hcb : c ≤ᵉ b := (le_connected hb hc).resolve_left hbc
    have hmin : min b c = c := by unfold min; rw [ite_eq_right hbc]
    exact th1 (max_isExtReal ha (min_isExtReal hb hc)) (min_isExtReal (max_isExtReal ha hb) hc)
      (by rw [hmin]; exact th28 (th20 (th25 ha hb) hac) (th20 (th2 hc hb (max_isExtReal ha hb) hcb (right_le_max ha hb)) (le_refl hc)))
      (by rw [hmin]; exact th2 (min_isExtReal (max_isExtReal ha hb) hc) hc (max_isExtReal ha hc) (min_le_right (max_isExtReal ha hb) hc) (right_le_max ha hc))

/-- `XXREAL_0:38` — distributivity: `min(a, max(b, c)) = max(min(a, b), min(a, c))`. -/
theorem th38 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) :
    min a (max b c) = max (min a b) (min a c) := by
  rcases le_connected hb hc with hbc | hcb
  · have hmax : max b c = c := by
      exact th1 (max_isExtReal hb hc) hc (th28 hbc (le_refl hc)) (right_le_max hb hc)
    rw [hmax]
    exact (th1 (max_isExtReal (min_isExtReal ha hb) (min_isExtReal ha hc)) (min_isExtReal ha hc)
      (th28 (th18 ha ha hb hc (le_refl ha) hbc) (le_refl (min_isExtReal ha hc)))
      (right_le_max (min_isExtReal ha hb) (min_isExtReal ha hc))).symm
  · have hmax : max b c = b := by
      exact th1 (max_isExtReal hb hc) hb (th28 (le_refl hb) hcb) (th25 hb hc)
    rw [hmax]
    exact (th1 (max_isExtReal (min_isExtReal ha hb) (min_isExtReal ha hc)) (min_isExtReal ha hb)
      (th28 (le_refl (min_isExtReal ha hb)) (th18 ha ha hc hb (le_refl ha) hcb))
      (th25 (min_isExtReal ha hb) (min_isExtReal ha hc))).symm

/-- `XXREAL_0:39` — distributivity: `max(a, min(b, c)) = min(max(a, b), max(a, c))`. -/
theorem th39 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) :
    max a (min b c) = min (max a b) (max a c) := by
  rcases le_connected hb hc with hbc | hcb
  · have hmin : min b c = b := by
      exact th1 (min_isExtReal hb hc) hb (th17 hb hc) (th20 (le_refl hb) hbc)
    rw [hmin]
    exact (th1 (min_isExtReal (max_isExtReal ha hb) (max_isExtReal ha hc)) (max_isExtReal ha hb)
      (th17 (max_isExtReal ha hb) (max_isExtReal ha hc))
      (th20 (le_refl (max_isExtReal ha hb)) (th26 ha ha hb hc (le_refl ha) hbc))).symm
  · have hmin : min b c = c := by
      exact th1 (min_isExtReal hb hc) hc (min_le_right hb hc) (th20 hcb (le_refl hc))
    rw [hmin]
    exact (th1 (min_isExtReal (max_isExtReal ha hb) (max_isExtReal ha hc)) (max_isExtReal ha hc)
      (min_le_right (max_isExtReal ha hb) (max_isExtReal ha hc))
      (th20 (th26 ha ha hc hb (le_refl ha) hcb) (le_refl (max_isExtReal ha hc)))).symm

/-- `XXREAL_0:40` — median identity. -/
theorem th40 {a b c : TarskiSet.{u}}
    (ha : isExtReal a) (hb : isExtReal b) (hc : isExtReal c) :
    max (max (min a b) (min b c)) (min c a) =
      min (min (max a b) (max b c)) (max c a) := by
  have h1 : min (min (max a b) (max b c)) (max c a) =
      min (max b (min a c)) (max c a) := by
    rw [max_comm ha hb, ← th39 hb ha hc]
  have h2 : max (max (min a b) (min b c)) (min c a) =
      max (min b (max a c)) (min c a) := by
    rw [min_comm ha hb, ← th38 hb ha hc]
  rw [h1, h2, min_comm hc ha, max_comm hc ha,
      max_comm (min_isExtReal hb (max_isExtReal ha hc)) (min_isExtReal ha hc),
      th37 (min_isExtReal ha hc) hb (max_isExtReal ha hc)
        (th2 (min_isExtReal ha hc) ha (max_isExtReal ha hc) (th17 ha hc) (th25 ha hc)),
      max_comm (min_isExtReal ha hc) hb]

/-- `XXREAL_0:41` — `max(a, +infty) = +infty`. -/
theorem th41 {a : TarskiSet.{u}} (ha : isExtReal a) : max a posInfty = posInfty :=
  th1 (max_isExtReal ha posInfty_isExtReal) posInfty_isExtReal
    (th3 _) (right_le_max ha posInfty_isExtReal)

/-- `XXREAL_0:42` — `min(a, +infty) = a`. -/
theorem th42 {a : TarskiSet.{u}} (_ha : isExtReal a) : min a posInfty = a := by
  unfold min; rw [ite_eq_left (th3 a)]

/-- `XXREAL_0:43` — `max(a, -infty) = a`. -/
theorem th43 {a : TarskiSet.{u}} (_ha : isExtReal a) : max a negInfty = a := by
  unfold max; rw [ite_eq_left (th5 a)]

/-- `XXREAL_0:44` — `min(a, -infty) = -infty`. -/
theorem th44 {a : TarskiSet.{u}} (ha : isExtReal a) : min a negInfty = negInfty :=
  th1 (min_isExtReal ha negInfty_isExtReal) negInfty_isExtReal
    (min_le_right ha negInfty_isExtReal) (th5 _)

/-! ## Interval membership in `REAL` (`Th45`–`Th48`), `IFGT` (`Def11`), and `Th49`–`Th50` -/

/-- `XXREAL_0:45` — `a ∈ REAL ∧ c ∈ REAL ∧ a ≤ b ∧ b ≤ c → b ∈ REAL`. -/
theorem th45 {a b c : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.REAL) (hb : isExtReal b) (hc : c ∈ NUMBERS.REAL)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : b ∈ NUMBERS.REAL := by
  rcases th10 ha hb hab with hR | rfl
  · exact hR
  · exact False.elim (th8 ((lm8 hbc) ▸ hc))

/-- `XXREAL_0:46` — `a ∈ REAL ∧ a ≤ b ∧ b < c → b ∈ REAL`. -/
theorem th46 {a b c : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.REAL) (hb : isExtReal b) (_hc : isExtReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : b ∈ NUMBERS.REAL := by
  rcases th10 ha hb hab with hR | rfl
  · exact hR
  · exact False.elim (hbc.2 (lm8 hbc.1).symm)

/-- `XXREAL_0:47` — `c ∈ REAL ∧ a < b ∧ b ≤ c → b ∈ REAL`. -/
theorem th47 {a b c : TarskiSet.{u}}
    (_ha : isExtReal a) (hb : isExtReal b) (hc : c ∈ NUMBERS.REAL)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : b ∈ NUMBERS.REAL := by
  rcases th13 hc hb hbc with hR | rfl
  · exact hR
  · exact False.elim (hab.2 (lm7 hab.1))

/-- `XXREAL_0:48` — `a < b ∧ b < c → b ∈ REAL`. -/
theorem th48 {a b c : TarskiSet.{u}}
    (_ha : isExtReal a) (hb : isExtReal b) (_hc : isExtReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : b ∈ NUMBERS.REAL := by
  rcases lm9 hb with hR | rfl | rfl
  · exact hR
  · exact False.elim (hbc.2 (lm8 hbc.1).symm)
  · exact False.elim (hab.2 (lm7 hab.1))

/-- `XXREAL_0:def 11` — `IFGT(x, y, a, b)`. -/
noncomputable def IFGT (x y a b : TarskiSet.{u}) : TarskiSet.{u} :=
  if y <ᵉ x then a else b

theorem def11 (x y a b : TarskiSet.{u}) :
    IFGT x y a b = if y <ᵉ x then a else b := rfl

/-- Registration: `IFGT(x, y, a, b)` is natural when `a, b` are natural. -/
theorem IFGT_isNatural {x y a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (IFGT x y a b) := by
  unfold IFGT; by_cases h : y <ᵉ x
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

/-- `XXREAL_0:49` — `max(a, b) ≤ a → max(a, b) = a`. -/
theorem th49 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (h : max a b ≤ᵉ a) : max a b = a :=
  th1 (max_isExtReal ha hb) ha h (th25 ha hb)

/-- `XXREAL_0:50` — `a ≤ min(a, b) → min(a, b) = a`. -/
theorem th50 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (h : a ≤ᵉ min a b) : min a b = a :=
  th1 (min_isExtReal ha hb) ha (th17 ha hb) h

end XXREAL_0
