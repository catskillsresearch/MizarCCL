/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/arytm_0.miz`.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL3
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS

/-!
# Introduction to Arithmetics

1–1 Lean rendering of Mizar article `ARYTM_0`
(`vendor/mml/arytm_0.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 47 in `mizarccl_translation_order.yaml`).

Covers:
- Real addition `add` (`def1`), real multiplication `mul` (`def2`),
  additive inverse `opp` (`def3`), multiplicative inverse `inv` (`def4`),
  and complex pair constructor `mkComplex` `[*x,y*]` (`def5`);
- All 25 theorem slots (`th1`–`th25`; no canceled slots) and lemmas
  `lm1`–`lm3`, establishing the field laws on `NUMBERS.REAL` and the
  decomposition of `NUMBERS.COMPLEX` into pairs of reals.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace ARYTM_0

local infixl:65 " +ᵖ " => ARYTM_2.add
local infixl:70 " *ᵖ " => ARYTM_2.mul
local infix:50 " ≤ᵖ " => ARYTM_2.le
local infixl:65 " -' " => ARYTM_1.subPlus
local infixl:65 " -ᴿ " => ARYTM_1.sub

noncomputable abbrev negSet : TarskiSet.{u} :=
  ZFMISC_1.product (TARSKI.singleton (∅ : TarskiSet.{u})) ARYTM_2.REALplus

private theorem zero_mem_REALplus : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus :=
  ARYTM_2.th20.{u, u}.1

private theorem one_mem_REALplus : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus :=
  ARYTM_2.th20.{u, u}.2

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem add_zero_right_plus (x : TarskiSet.{u}) : x +ᵖ ∅ = x := by
  unfold ARYTM_2.add; rw [ite_eq_left rfl]

private theorem add_zero_left_plus (x : TarskiSet.{u}) : ∅ +ᵖ x = x := by
  rw [ARYTM_2.add_comm, add_zero_right_plus]

private theorem mul_one_left_plus {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) :
    FUNCT_3.one *ᵖ x = x :=
  ARYTM_2.th15 one_mem_REALplus hx rfl

private theorem le_refl_plus {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) : x ≤ᵖ x :=
  ARYTM_2.th19 hx zero_mem_REALplus hx (add_zero_left_plus x).symm

/-! ## Basic membership and disjointness (`Lm1`–`Th7`) -/

/-- `ARYTM_0:Lm1` — `{} ∈ {{}}`. -/
theorem lm1 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  (TARSKI.def1 _ _).mpr rfl

/-- `ARYTM_0:1` — `REAL+ ⊆ REAL`. -/
theorem th1 : (ARYTM_2.REALplus : TarskiSet.{u}) ⊆ NUMBERS.REAL :=
  NUMBERS.lm3

/-- `ARYTM_0:2` — for `x ∈ REAL+`, `x ≠ 0 → [0, x] ∈ REAL`. -/
theorem th2 {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hx0 : x ≠ ∅) :
    TARSKI.pair ∅ x ∈ NUMBERS.REAL := by
  rw [NUMBERS.def1, XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
  refine ⟨Or.inr (ZFMISC_1.th87.mpr ⟨lm1, hx⟩), ?_⟩
  intro hEq
  exact hx0 (XTUPLE_0.th1 hEq).2

/-- `ARYTM_0:3` — `[0, y] ∈ REAL → y ≠ 0`. -/
theorem th3 {y : TarskiSet.{u}} (hy : TARSKI.pair ∅ y ∈ NUMBERS.REAL) : y ≠ ∅ := by
  rw [NUMBERS.def1, XBOOLE_0.def5, TARSKI.def1] at hy
  intro h0
  exact hy.2 (by rw [h0])

/-- `ARYTM_0:4` — for `x, y ∈ REAL+`, `x - y ∈ REAL`. -/
theorem th4 {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    x -ᴿ y ∈ NUMBERS.REAL := by
  rw [ARYTM_1.def2]
  by_cases hle : y ≤ᵖ x
  · rw [ite_eq_left hle]
    exact th1 _ (ARYTM_1.subPlus_mem_REALplus x y)
  · rw [ite_eq_right hle]
    have hxy : x ≤ᵖ y := (ARYTM_2.le_connected hx hy).resolve_right hle
    have hne : y -' x ≠ ∅ := by
      intro h0
      have hyx : y = x := (ARYTM_1.th10 hx hy hxy h0).symm
      exact hle (by rw [hyx]; exact le_refl_plus hx)
    exact th2 (ARYTM_1.subPlus_mem_REALplus y x) hne

/-- `ARYTM_0:5` — `REAL+` and `[:{0}, REAL+:]` are disjoint. -/
theorem th5 :
    XBOOLE_0.misses (ARYTM_2.REALplus : TarskiSet.{u}) negSet := by
  rw [XBOOLE_0.def7]
  apply TARSKI.th1
  intro x
  rw [XBOOLE_0.def4]
  constructor
  · rintro ⟨hxR, hxP⟩
    obtain ⟨a, b, ha, _, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hxP
    have ha0 : a = ∅ := (TARSKI.def1 _ _).mp ha
    rw [ha0] at hEq
    exact False.elim (ARYTM_2.th3 ⟨b, hEq ▸ hxR⟩)
  · intro h; exact False.elim ((XBOOLE_0.empty_iff x).mp h)

/-- `ARYTM_0:6` — for `x, y ∈ REAL+`, `x - y = 0 → x = y`. -/
theorem th6 {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h : x -ᴿ y = ∅) : x = y := by
  rw [ARYTM_1.def2] at h
  by_cases hle : y ≤ᵖ x
  · rw [ite_eq_left hle] at h
    exact (ARYTM_1.th10 hy hx hle h).symm
  · rw [ite_eq_right hle] at h
    have hmem : TARSKI.pair ∅ (y -' x) ∈ ARYTM_2.REALplus := by rw [h]; exact zero_mem_REALplus
    exact False.elim (ARYTM_2.th3 ⟨y -' x, hmem⟩)

/-- `ARYTM_0:Lm2` — `1` is not an ordered pair. -/
theorem lm2 : ¬ ∃ a b : TarskiSet.{u}, (FUNCT_3.one : TarskiSet.{u}) = TARSKI.pair a b := by
  rintro ⟨a, b, hEq⟩
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = TARSKI.singleton ∅ := ORDINAL3.th15
  rw [h1] at hEq
  have hmem : TARSKI.singleton a ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := by
    rw [hEq]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hsa : TARSKI.singleton a = ∅ := (TARSKI.def1 _ _).mp hmem
  exact (XBOOLE_0.empty_iff a).mp (hsa ▸ (TARSKI.def1 a a).mpr rfl)

/-- `ARYTM_0:7` — left cancellation for multiplication on `REAL+`. -/
theorem th7 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (hx0 : x ≠ ∅) (h : x *ᵖ y = x *ᵖ z) : y = z :=
  ARYTM_1.lm1 hx hy hz h hx0

/-! ## Helper decomposition of `REAL` -/

private theorem mem_REAL_cases {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    x ∈ ARYTM_2.REALplus ∨
      ∃ x' : TarskiSet.{u}, x' ∈ ARYTM_2.REALplus ∧ x' ≠ ∅ ∧ x = TARSKI.pair ∅ x' := by
  rw [NUMBERS.def1, XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1] at hx
  rcases hx.1 with hRp | hNeg
  · exact Or.inl hRp
  · obtain ⟨a, b, ha, hb, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hNeg
    have ha0 : a = ∅ := (TARSKI.def1 _ _).mp ha
    rw [ha0] at hEq
    refine Or.inr ⟨b, hb, ?_, hEq⟩
    intro hb0
    exact hx.2 (by rw [hEq, hb0])

private theorem pair_mem_negSet {x' : TarskiSet.{u}} (hx' : x' ∈ ARYTM_2.REALplus) :
    TARSKI.pair ∅ x' ∈ negSet :=
  ZFMISC_1.th87.mpr ⟨lm1, hx'⟩

private theorem not_mem_negSet_of_mem_REALplus {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) :
    x ∉ negSet := fun h => by
  have hmem : x ∈ (ARYTM_2.REALplus : TarskiSet.{u}) ∩ negSet :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hx, h⟩
  rw [show ((ARYTM_2.REALplus : TarskiSet.{u}) ∩ negSet) = ∅ from th5] at hmem
  exact (XBOOLE_0.empty_iff x).mp hmem

private theorem pair_not_mem_REALplus (x' : TarskiSet.{u}) :
    TARSKI.pair ∅ x' ∉ ARYTM_2.REALplus :=
  fun h => ARYTM_2.th3 ⟨x', h⟩

private theorem pair_ne_zero (x' : TarskiSet.{u}) :
    TARSKI.pair ∅ x' ≠ ∅ :=
  fun h => pair_not_mem_REALplus x' (by rw [h]; exact zero_mem_REALplus)

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  th1 _ zero_mem_REALplus

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  th1 _ one_mem_REALplus

private theorem mul_ne_zero_plus {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (hx0 : x ≠ ∅) (hy0 : y ≠ ∅) : x *ᵖ y ≠ ∅ :=
  fun h => (ARYTM_1.th2 hx hy h).elim hx0 hy0

/-! ## Real addition (`Def1`) -/

/-- `ARYTM_0:def 1` — addition `+(x, y)` on `REAL`. -/
noncomputable def add (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus then x +ᵖ y
  else if x ∈ ARYTM_2.REALplus ∧ y ∈ negSet then x -ᴿ XTUPLE_0.snd y
  else if y ∈ ARYTM_2.REALplus ∧ x ∈ negSet then y -ᴿ XTUPLE_0.snd x
  else TARSKI.pair ∅ (XTUPLE_0.snd x +ᵖ XTUPLE_0.snd y)

theorem add_pos_pos {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    add x y = x +ᵖ y := by
  unfold add; rw [ite_eq_left ⟨hx, hy⟩]

theorem add_pos_neg {x y' : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy' : y' ∈ ARYTM_2.REALplus) :
    add x (TARSKI.pair ∅ y') = x -ᴿ y' := by
  unfold add
  rw [ite_eq_right (fun h => pair_not_mem_REALplus y' h.2),
      ite_eq_left ⟨hx, pair_mem_negSet hy'⟩, XTUPLE_0.snd_pair]

theorem add_neg_pos {x' y : TarskiSet.{u}}
    (hx' : x' ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    add (TARSKI.pair ∅ x') y = y -ᴿ x' := by
  unfold add
  rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_left ⟨hy, pair_mem_negSet hx'⟩, XTUPLE_0.snd_pair]

theorem add_neg_neg {x' y' : TarskiSet.{u}}
    (_hx' : x' ∈ ARYTM_2.REALplus) (_hy' : y' ∈ ARYTM_2.REALplus) :
    add (TARSKI.pair ∅ x') (TARSKI.pair ∅ y') = TARSKI.pair ∅ (x' +ᵖ y') := by
  unfold add
  rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => pair_not_mem_REALplus y' h.1),
      XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

/-- Closure of `add` on `REAL`. -/
theorem add_mem_REAL {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    add x y ∈ NUMBERS.REAL := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · rw [add_pos_pos hxP hyP]; exact th1 _ (ARYTM_2.add_mem_REALplus hxP hyP)
    · rw [add_pos_neg hxP hy']; exact th4 hxP hy'
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · rw [add_neg_pos hx' hyP]; exact th4 hyP hx'
    · rw [add_neg_neg hx' hy']
      refine th2 (ARYTM_2.add_mem_REALplus hx' hy') ?_
      intro h0
      exact hx'0 (ARYTM_2.th5 hx' hy' h0)

/-- `ARYTM_0:def 1` characterization. -/
theorem def1 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = x' ∧ y = y' ∧ add x y = x' +ᵖ y') ∧
    (x ∈ ARYTM_2.REALplus ∧ y ∈ negSet →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = x' ∧ y = TARSKI.pair ∅ y' ∧ add x y = x' -ᴿ y') ∧
    (y ∈ ARYTM_2.REALplus ∧ x ∈ negSet →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = TARSKI.pair ∅ x' ∧ y = y' ∧ add x y = y' -ᴿ x') ∧
    (¬ (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus) →
     ¬ (x ∈ ARYTM_2.REALplus ∧ y ∈ negSet) →
     ¬ (y ∈ ARYTM_2.REALplus ∧ x ∈ negSet) →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = TARSKI.pair ∅ x' ∧ y = TARSKI.pair ∅ y' ∧
        add x y = TARSKI.pair ∅ (x' +ᵖ y')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hxP, hyP⟩
    exact ⟨x, y, hxP, hyP, rfl, rfl, add_pos_pos hxP hyP⟩
  · rintro ⟨hxP, hyN⟩
    rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · exact False.elim (not_mem_negSet_of_mem_REALplus hyP hyN)
    · exact ⟨x, y', hxP, hy', rfl, rfl, add_pos_neg hxP hy'⟩
  · rintro ⟨hyP, hxN⟩
    rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
    · exact False.elim (not_mem_negSet_of_mem_REALplus hxP hxN)
    · exact ⟨x', y, hx', hyP, rfl, rfl, add_neg_pos hx' hyP⟩
  · intro h1 h2 h3
    rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
    · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · exact False.elim (h1 ⟨hxP, hyP⟩)
      · exact False.elim (h2 ⟨hxP, pair_mem_negSet hy'⟩)
    · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · exact False.elim (h3 ⟨hyP, pair_mem_negSet hx'⟩)
      · exact ⟨x', y', hx', hy', rfl, rfl, add_neg_neg hx' hy'⟩

/-- Commutativity of `add` (`ARYTM_0:def 1` commutativity). -/
theorem add_comm {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    add x y = add y x := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · rw [add_pos_pos hxP hyP, add_pos_pos hyP hxP, ARYTM_2.add_comm]
    · rw [add_pos_neg hxP hy', add_neg_pos hy' hxP]
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · rw [add_neg_pos hx' hyP, add_pos_neg hyP hx']
    · rw [add_neg_neg hx' hy', add_neg_neg hy' hx', ARYTM_2.add_comm]

/-! ## Real multiplication (`Def2`) -/

/-- `ARYTM_0:def 2` — multiplication `*(x, y)` on `REAL`. -/
noncomputable def mul (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus then x *ᵖ y
  else if x ∈ ARYTM_2.REALplus ∧ y ∈ negSet ∧ x ≠ ∅ then
    TARSKI.pair ∅ (x *ᵖ XTUPLE_0.snd y)
  else if y ∈ ARYTM_2.REALplus ∧ x ∈ negSet ∧ y ≠ ∅ then
    TARSKI.pair ∅ (y *ᵖ XTUPLE_0.snd x)
  else if x ∈ negSet ∧ y ∈ negSet then
    XTUPLE_0.snd y *ᵖ XTUPLE_0.snd x
  else ∅

theorem mul_pos_pos {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    mul x y = x *ᵖ y := by
  unfold mul; rw [ite_eq_left ⟨hx, hy⟩]

theorem mul_pos_neg {x y' : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy' : y' ∈ ARYTM_2.REALplus) (hx0 : x ≠ ∅) :
    mul x (TARSKI.pair ∅ y') = TARSKI.pair ∅ (x *ᵖ y') := by
  unfold mul
  rw [ite_eq_right (fun h => pair_not_mem_REALplus y' h.2),
      ite_eq_left ⟨hx, pair_mem_negSet hy', hx0⟩, XTUPLE_0.snd_pair]

theorem mul_neg_pos {x' y : TarskiSet.{u}}
    (hx' : x' ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hy0 : y ≠ ∅) :
    mul (TARSKI.pair ∅ x') y = TARSKI.pair ∅ (y *ᵖ x') := by
  unfold mul
  rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_left ⟨hy, pair_mem_negSet hx', hy0⟩, XTUPLE_0.snd_pair]

theorem mul_neg_neg {x' y' : TarskiSet.{u}}
    (hx' : x' ∈ ARYTM_2.REALplus) (hy' : y' ∈ ARYTM_2.REALplus) :
    mul (TARSKI.pair ∅ x') (TARSKI.pair ∅ y') = y' *ᵖ x' := by
  unfold mul
  rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
      ite_eq_right (fun h => pair_not_mem_REALplus y' h.1),
      ite_eq_left ⟨pair_mem_negSet hx', pair_mem_negSet hy'⟩,
      XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

theorem mul_zero_left {y : TarskiSet.{u}} (hy : y ∈ NUMBERS.REAL) :
    mul ∅ y = ∅ := by
  rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
  · rw [mul_pos_pos zero_mem_REALplus hyP, ARYTM_2.th4 zero_mem_REALplus hyP rfl]
  · unfold mul
    rw [ite_eq_right (fun h => pair_not_mem_REALplus y' h.2),
        ite_eq_right (fun h => h.2.2 rfl),
        ite_eq_right (fun h => pair_not_mem_REALplus y' h.1),
        ite_eq_right (fun h => not_mem_negSet_of_mem_REALplus zero_mem_REALplus h.1)]

theorem mul_zero_right {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    mul x ∅ = ∅ := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · rw [mul_pos_pos hxP zero_mem_REALplus, ARYTM_2.mul_comm,
        ARYTM_2.th4 zero_mem_REALplus hxP rfl]
  · unfold mul
    rw [ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
        ite_eq_right (fun h => pair_not_mem_REALplus x' h.1),
        ite_eq_right (fun h => h.2.2 rfl),
        ite_eq_right (fun h => not_mem_negSet_of_mem_REALplus zero_mem_REALplus h.2)]

/-- Closure of `mul` on `REAL`. -/
theorem mul_mem_REAL {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    mul x y ∈ NUMBERS.REAL := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', hy'0, rfl⟩
    · rw [mul_pos_pos hxP hyP]; exact th1 _ (ARYTM_2.mul_mem_REALplus hxP hyP)
    · by_cases hx0 : x = ∅
      · rw [hx0, mul_zero_left (th2 hy' hy'0)]; exact zero_mem_REAL
      · rw [mul_pos_neg hxP hy' hx0]
        exact th2 (ARYTM_2.mul_mem_REALplus hxP hy') (mul_ne_zero_plus hxP hy' hx0 hy'0)
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · by_cases hy0 : y = ∅
      · rw [hy0, mul_zero_right (th2 hx' hx'0)]; exact zero_mem_REAL
      · rw [mul_neg_pos hx' hyP hy0]
        exact th2 (ARYTM_2.mul_mem_REALplus hyP hx') (mul_ne_zero_plus hyP hx' hy0 hx'0)
    · rw [mul_neg_neg hx' hy']; exact th1 _ (ARYTM_2.mul_mem_REALplus hy' hx')

/-- `ARYTM_0:def 2` characterization. -/
theorem def2 {x y : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = x' ∧ y = y' ∧ mul x y = x' *ᵖ y') ∧
    (x ∈ ARYTM_2.REALplus ∧ y ∈ negSet ∧ x ≠ ∅ →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = x' ∧ y = TARSKI.pair ∅ y' ∧ mul x y = TARSKI.pair ∅ (x' *ᵖ y')) ∧
    (y ∈ ARYTM_2.REALplus ∧ x ∈ negSet ∧ y ≠ ∅ →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = TARSKI.pair ∅ x' ∧ y = y' ∧ mul x y = TARSKI.pair ∅ (y' *ᵖ x')) ∧
    (x ∈ negSet ∧ y ∈ negSet →
      ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
        x = TARSKI.pair ∅ x' ∧ y = TARSKI.pair ∅ y' ∧ mul x y = y' *ᵖ x') ∧
    (¬ (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus) →
     ¬ (x ∈ ARYTM_2.REALplus ∧ y ∈ negSet ∧ x ≠ ∅) →
     ¬ (y ∈ ARYTM_2.REALplus ∧ x ∈ negSet ∧ y ≠ ∅) →
     ¬ (x ∈ negSet ∧ y ∈ negSet) →
      mul x y = ∅) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hxP, hyP⟩
    exact ⟨x, y, hxP, hyP, rfl, rfl, mul_pos_pos hxP hyP⟩
  · rintro ⟨hxP, hyN, hx0⟩
    rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · exact False.elim (not_mem_negSet_of_mem_REALplus hyP hyN)
    · exact ⟨x, y', hxP, hy', rfl, rfl, mul_pos_neg hxP hy' hx0⟩
  · rintro ⟨hyP, hxN, hy0⟩
    rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
    · exact False.elim (not_mem_negSet_of_mem_REALplus hxP hxN)
    · exact ⟨x', y, hx', hyP, rfl, rfl, mul_neg_pos hx' hyP hy0⟩
  · rintro ⟨hxN, hyN⟩
    rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
    · exact False.elim (not_mem_negSet_of_mem_REALplus hxP hxN)
    · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · exact False.elim (not_mem_negSet_of_mem_REALplus hyP hyN)
      · exact ⟨x', y', hx', hy', rfl, rfl, mul_neg_neg hx' hy'⟩
  · intro h1 h2 h3 h4
    unfold mul
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Commutativity of `mul` (`ARYTM_0:def 2` commutativity). -/
theorem mul_comm {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    mul x y = mul y x := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', hy'0, rfl⟩
    · rw [mul_pos_pos hxP hyP, mul_pos_pos hyP hxP, ARYTM_2.mul_comm]
    · by_cases hx0 : x = ∅
      · rw [hx0, mul_zero_left (th2 hy' hy'0), mul_zero_right (th2 hy' hy'0)]
      · rw [mul_pos_neg hxP hy' hx0, mul_neg_pos hy' hxP hx0]
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · by_cases hy0 : y = ∅
      · rw [hy0, mul_zero_right (th2 hx' hx'0), mul_zero_left (th2 hx' hx'0)]
      · rw [mul_neg_pos hx' hyP hy0, mul_pos_neg hyP hx' hy0]
    · rw [mul_neg_neg hx' hy', mul_neg_neg hy' hx', ARYTM_2.mul_comm]

/-! ## Additive inverse `opp` (`Def3`) -/

/-- `ARYTM_0:def 3` — additive inverse `opp x` on `REAL`. -/
noncomputable def opp (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if x = ∅ then ∅
  else if x ∈ ARYTM_2.REALplus then TARSKI.pair ∅ x
  else XTUPLE_0.snd x

theorem opp_zero : opp (∅ : TarskiSet.{u}) = ∅ := by
  unfold opp; rw [ite_eq_left rfl]

theorem opp_pos {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hx0 : x ≠ ∅) :
    opp x = TARSKI.pair ∅ x := by
  unfold opp; rw [ite_eq_right hx0, ite_eq_left hx]

theorem opp_neg {x' : TarskiSet.{u}} :
    opp (TARSKI.pair ∅ x') = x' := by
  unfold opp
  rw [ite_eq_right (pair_ne_zero x'), ite_eq_right (pair_not_mem_REALplus x'), XTUPLE_0.snd_pair]

/-- Closure of `opp` on `REAL`. -/
theorem opp_mem_REAL {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    opp x ∈ NUMBERS.REAL := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · by_cases hx0 : x = ∅
    · rw [hx0, opp_zero]; exact zero_mem_REAL
    · rw [opp_pos hxP hx0]; exact th2 hxP hx0
  · rw [opp_neg]; exact th1 _ hx'

/-- `ARYTM_0:def 3` — `+(x, opp x) = 0`. -/
theorem def3 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    add x (opp x) = ∅ := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · by_cases hx0 : x = ∅
    · rw [hx0, opp_zero, add_pos_pos zero_mem_REALplus zero_mem_REALplus,
          add_zero_right_plus]
    · rw [opp_pos hxP hx0, add_pos_neg hxP hxP, ARYTM_1.th18 hxP]
  · rw [opp_neg, add_neg_pos hx' hx', ARYTM_1.th18 hx']

/-- Uniqueness of `opp` (`ARYTM_0:def 3` uniqueness). -/
theorem opp_uniq {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL)
    (h : add x y = ∅) : y = opp x := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', hy'0, rfl⟩
    · rw [add_pos_pos hxP hyP] at h
      have hx0 : x = ∅ := ARYTM_2.th5 hxP hyP h
      rw [ARYTM_2.add_comm] at h
      have hy0 : y = ∅ := ARYTM_2.th5 hyP hxP h
      rw [hx0, hy0, opp_zero]
    · rw [add_pos_neg hxP hy'] at h
      have hxy : x = y' := th6 hxP hy' h
      have hx0 : x ≠ ∅ := hxy ▸ hy'0
      rw [opp_pos hxP hx0, hxy]
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · rw [add_neg_pos hx' hyP] at h
      rw [opp_neg]
      exact th6 hyP hx' h
    · rw [add_neg_neg hx' hy'] at h
      exact False.elim (pair_ne_zero _ h)

/-- Involutiveness of `opp` (`ARYTM_0:def 3` involutiveness). -/
theorem opp_involutive {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    opp (opp x) = x := by
  have h := def3 hx
  rw [add_comm hx (opp_mem_REAL hx)] at h
  exact (opp_uniq (opp_mem_REAL hx) hx h).symm

/-! ## Multiplicative inverse `inv` (`Def4`) -/

noncomputable def invPlus (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : x ∈ ARYTM_2.REALplus ∧ x ≠ ∅ then
    Classical.choose (ARYTM_2.th14 h.1 h.2)
  else ∅

private theorem invPlus_spec {x : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hx0 : x ≠ ∅) :
    invPlus x ∈ ARYTM_2.REALplus ∧ x *ᵖ invPlus x = FUNCT_3.one := by
  unfold invPlus
  rw [dite_eq_left ⟨hx, hx0⟩]
  exact Classical.choose_spec (ARYTM_2.th14 hx hx0)

private theorem invPlus_ne_zero {x : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hx0 : x ≠ ∅) :
    invPlus x ≠ ∅ := by
  intro h0
  have hmul := (invPlus_spec hx hx0).2
  rw [h0, ARYTM_2.mul_comm, ARYTM_2.th4 zero_mem_REALplus hx rfl] at hmul
  exact zero_ne_one hmul

/-- `ARYTM_0:def 4` — multiplicative inverse `inv x` on `REAL`. -/
noncomputable def inv (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if x = ∅ then ∅
  else if x ∈ ARYTM_2.REALplus then invPlus x
  else TARSKI.pair ∅ (invPlus (XTUPLE_0.snd x))

theorem inv_zero : inv (∅ : TarskiSet.{u}) = ∅ := by
  unfold inv; rw [ite_eq_left rfl]

/-- Closure of `inv` on `REAL`. -/
theorem inv_mem_REAL {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    inv x ∈ NUMBERS.REAL := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · by_cases hx0 : x = ∅
    · rw [hx0, inv_zero]; exact zero_mem_REAL
    · unfold inv
      rw [ite_eq_right hx0, ite_eq_left hxP]
      exact th1 _ (invPlus_spec hxP hx0).1
  · unfold inv
    rw [ite_eq_right (pair_ne_zero x'), ite_eq_right (pair_not_mem_REALplus x'), XTUPLE_0.snd_pair]
    exact th2 (invPlus_spec hx' hx'0).1 (invPlus_ne_zero hx' hx'0)

/-- `ARYTM_0:def 4` characterization. -/
theorem def4 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    (x ≠ ∅ → mul x (inv x) = FUNCT_3.one) ∧ (x = ∅ → inv x = ∅) := by
  refine ⟨?_, fun h0 => h0 ▸ inv_zero⟩
  intro hx0
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · unfold inv
    rw [ite_eq_right hx0, ite_eq_left hxP, mul_pos_pos hxP (invPlus_spec hxP hx0).1]
    exact (invPlus_spec hxP hx0).2
  · unfold inv
    rw [ite_eq_right (pair_ne_zero x'), ite_eq_right (pair_not_mem_REALplus x'), XTUPLE_0.snd_pair,
        mul_neg_neg hx' (invPlus_spec hx' hx'0).1, ARYTM_2.mul_comm]
    exact (invPlus_spec hx' hx'0).2

/-- Uniqueness of `inv` (`ARYTM_0:def 4` uniqueness). -/
theorem inv_uniq {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL)
    (h1 : x ≠ ∅ → mul x y = FUNCT_3.one) (h0 : x = ∅ → y = ∅) :
    y = inv x := by
  by_cases hx0 : x = ∅
  · rw [h0 hx0, hx0, inv_zero]
  · have hm := h1 hx0
    have hmi := (def4 hx).1 hx0
    rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
    · have hiP : inv x ∈ ARYTM_2.REALplus := by
        unfold inv; rw [ite_eq_right hx0, ite_eq_left hxP]; exact (invPlus_spec hxP hx0).1
      rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · rw [mul_pos_pos hxP hyP] at hm
        rw [mul_pos_pos hxP hiP] at hmi
        exact th7 hxP hyP hiP hx0 (hm.trans hmi.symm)
      · rw [mul_pos_neg hxP hy' hx0] at hm
        exact False.elim (lm2 ⟨∅, x *ᵖ y', hm.symm⟩)
    · have hiEq : inv (TARSKI.pair ∅ x') = TARSKI.pair ∅ (invPlus x') := by
        unfold inv
        rw [ite_eq_right (pair_ne_zero x'), ite_eq_right (pair_not_mem_REALplus x'), XTUPLE_0.snd_pair]
      rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · by_cases hy0 : y = ∅
        · rw [hy0, mul_zero_right hx] at hm; exact False.elim (zero_ne_one hm)
        · rw [mul_neg_pos hx' hyP hy0] at hm
          exact False.elim (lm2 ⟨∅, y *ᵖ x', hm.symm⟩)
      · rw [mul_neg_neg hx' hy', ARYTM_2.mul_comm] at hm
        rw [hiEq, mul_neg_neg hx' (invPlus_spec hx' hx'0).1, ARYTM_2.mul_comm] at hmi
        rw [hiEq]
        exact congrArg (TARSKI.pair ∅)
          (th7 hx' hy' (invPlus_spec hx' hx'0).1 hx'0 (hm.trans hmi.symm))

/-- Involutiveness of `inv` (`ARYTM_0:def 4` involutiveness). -/
theorem inv_involutive {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    inv (inv x) = x := by
  symm
  refine inv_uniq (inv_mem_REAL hx) hx ?_ ?_
  · intro hi0
    have hx0 : x ≠ ∅ := by
      intro h0; exact hi0 (h0 ▸ inv_zero)
    rw [mul_comm (inv_mem_REAL hx) hx]
    exact (def4 hx).1 hx0
  · intro hi0
    exact Classical.byContradiction fun hx0 => by
      have h1 := (def4 hx).1 hx0
      rw [hi0, mul_zero_right hx] at h1
      exact zero_ne_one h1

/-! ## Complex pair constructor (`Lm3`, `Th8`, `Def5`, `Th9`–`Th10`) -/

/-- `ARYTM_0:Lm3` — `[x, y] = {z} → z = {x} ∧ x = y`. -/
theorem lm3 {x y z : TarskiSet.{u}} (h : TARSKI.pair x y = TARSKI.singleton z) :
    z = TARSKI.singleton x ∧ x = y :=
  NUMBERS.lm6 h

/-- `ARYTM_0:8` — `(0, 1) --> (a, b) ∉ REAL`. -/
theorem th8 {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.REAL) (hb : b ∈ NUMBERS.REAL) :
    FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b ∉ NUMBERS.REAL :=
  NUMBERS.lm7 ha hb

/-- `ARYTM_0:def 5` — `[*x, y*]`, the complex number with real part `x` and imaginary part `y`. -/
noncomputable def mkComplex (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if y = ∅ then x else FUNCT_4.pairMapsTo ∅ FUNCT_3.one x y

/-- `ARYTM_0:def 5` characterization. -/
theorem def5 (x y : TarskiSet.{u}) :
    (y = ∅ → mkComplex x y = x) ∧
    (y ≠ ∅ → mkComplex x y = FUNCT_4.pairMapsTo ∅ FUNCT_3.one x y) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- Coherence of `mkComplex`: `[*x, y*] ∈ COMPLEX`. -/
theorem mkComplex_mem_COMPLEX {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    mkComplex x y ∈ NUMBERS.COMPLEX := by
  rw [NUMBERS.def2]
  by_cases hy0 : y = ∅
  · rw [(def5 x y).1 hy0]; exact Or.inr hx
  · rw [(def5 x y).2 hy0]
    refine Or.inl ⟨?_, ?_⟩
    · rw [FUNCT_2.def2]
      refine ⟨FUNCT_4.pairMapsTo ∅ FUNCT_3.one x y,
              FUNCT_4.pairMapsTo_isFunction _ _ _ _, rfl, ?_, ?_⟩
      · exact (FUNCT_4.th62 ∅ FUNCT_3.one x y).1
      · intro v hv
        have hsub := (FUNCT_4.th62 ∅ FUNCT_3.one x y).2
        rcases (TARSKI.def2 _ _ _).mp (hsub v hv) with rfl | rfl <;> assumption
    · rw [(FUNCT_4.th63 ∅ FUNCT_3.one x y).2]
      exact hy0

/-- `ARYTM_0:9` — every `c ∈ COMPLEX` has the form `[*r, s*]` for `r, s ∈ REAL`. -/
theorem th9 {c : TarskiSet.{u}} (hc : c ∈ NUMBERS.COMPLEX) :
    ∃ r s : TarskiSet.{u}, r ∈ NUMBERS.REAL ∧ s ∈ NUMBERS.REAL ∧ c = mkComplex r s := by
  rcases (NUMBERS.def2 c).mp hc with ⟨hF, hne⟩ | hR
  · obtain ⟨f, hf, rfl, hdom, hrng⟩ := (FUNCT_2.def2 _ _ _).mp hF
    have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom c := by
      rw [hdom]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom c := by
      rw [hdom]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    have hr : FUNCT_1.apply c ∅ ∈ NUMBERS.REAL :=
      hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨∅, h0dom, rfl⟩)
    have hs : FUNCT_1.apply c FUNCT_3.one ∈ NUMBERS.REAL :=
      hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩)
    refine ⟨FUNCT_1.apply c ∅, FUNCT_1.apply c FUNCT_3.one, hr, hs, ?_⟩
    rw [(def5 _ _).2 hne]
    refine FUNCT_1.th2 hf (FUNCT_4.pairMapsTo_isFunction _ _ _ _) ?_ ?_
    · rw [hdom, (FUNCT_4.th62 _ _ _ _).1]
    · intro k hk
      rw [hdom] at hk
      rcases (TARSKI.def2 _ _ _).mp hk with rfl | rfl
      · rw [(FUNCT_4.th63 ∅ FUNCT_3.one _ _).1 zero_ne_one]
      · rw [(FUNCT_4.th63 ∅ FUNCT_3.one _ _).2]
  · exact ⟨c, ∅, hR, zero_mem_REAL, ((def5 c ∅).1 rfl).symm⟩

/-- `ARYTM_0:10` — injectivity of `[*x, y*]`. -/
theorem th10 {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (hy1 : y1 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL)
    (h : mkComplex x1 x2 = mkComplex y1 y2) :
    x1 = y1 ∧ x2 = y2 := by
  by_cases hx20 : x2 = ∅
  · by_cases hy20 : y2 = ∅
    · rw [(def5 x1 x2).1 hx20, (def5 y1 y2).1 hy20] at h
      exact ⟨h, hx20.trans hy20.symm⟩
    · rw [(def5 x1 x2).1 hx20, (def5 y1 y2).2 hy20] at h
      exact False.elim (th8 hy1 hy2 (h ▸ hx1))
  · by_cases hy20 : y2 = ∅
    · rw [(def5 x1 x2).2 hx20, (def5 y1 y2).1 hy20] at h
      exact False.elim (th8 hx1 hx2 (h.symm ▸ hy1))
    · rw [(def5 x1 x2).2 hx20, (def5 y1 y2).2 hy20] at h
      have h1 : x1 = y1 := by
        have := congrArg (fun f => FUNCT_1.apply f ∅) h
        rwa [(FUNCT_4.th63 ∅ FUNCT_3.one x1 x2).1 zero_ne_one,
             (FUNCT_4.th63 ∅ FUNCT_3.one y1 y2).1 zero_ne_one] at this
      have h2 : x2 = y2 := by
        have := congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) h
        rwa [(FUNCT_4.th63 ∅ FUNCT_3.one x1 x2).2,
             (FUNCT_4.th63 ∅ FUNCT_3.one y1 y2).2] at this
      exact ⟨h1, h2⟩

/-! ## Field laws on `REAL` (`Th11`–`Th25`) -/

/-- `ARYTM_0:11` — `+(x, 0) = x`. -/
theorem th11 {x o : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (_ho : o ∈ NUMBERS.REAL) (ho0 : o = ∅) :
    add x o = x := by
  subst ho0
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · rw [add_pos_pos hxP zero_mem_REALplus, add_zero_right_plus]
  · rw [add_neg_pos hx' zero_mem_REALplus, ARYTM_1.def2]
    have hnot : ¬ (x' ≤ᵖ ∅) := fun h => hx'0 (ARYTM_1.th5 hx' zero_mem_REALplus h rfl)
    rw [ite_eq_right hnot, ARYTM_1.lm4 zero_mem_REALplus hx' rfl]

/-- `ARYTM_0:12` — `*(x, 0) = 0`. -/
theorem th12 {x o : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (_ho : o ∈ NUMBERS.REAL) (ho0 : o = ∅) :
    mul x o = ∅ := by
  subst ho0; exact mul_zero_right hx

/-- `ARYTM_0:15` — `*(opp x, y) = opp *(x, y)`. -/
theorem th15 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    mul (opp x) y = opp (mul x y) := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · by_cases hx0 : x = ∅
    · rw [hx0, opp_zero, mul_zero_left hy, opp_zero]
    · rw [opp_pos hxP hx0]
      rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · by_cases hy0 : y = ∅
        · rw [hy0, mul_zero_right (th2 hxP hx0), mul_zero_right hx, opp_zero]
        · rw [mul_neg_pos hxP hyP hy0, mul_pos_pos hxP hyP,
              opp_pos (ARYTM_2.mul_mem_REALplus hxP hyP) (mul_ne_zero_plus hxP hyP hx0 hy0),
              ARYTM_2.mul_comm]
      · rw [mul_neg_neg hxP hy', mul_pos_neg hxP hy' hx0, opp_neg, ARYTM_2.mul_comm]
  · rw [opp_neg]
    rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · by_cases hy0 : y = ∅
      · rw [hy0, mul_zero_right (th1 _ hx'), mul_zero_right hx, opp_zero]
      · rw [mul_pos_pos hx' hyP, mul_neg_pos hx' hyP hy0, opp_neg, ARYTM_2.mul_comm]
    · rw [mul_pos_neg hx' hy' hx'0, mul_neg_neg hx' hy',
          opp_pos (ARYTM_2.mul_mem_REALplus hy' hx') (mul_ne_zero_plus hy' hx' (th3 hy) hx'0),
          ARYTM_2.mul_comm]

private theorem mul_opp_right {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    mul x (opp y) = opp (mul x y) := by
  rw [mul_comm hx (opp_mem_REAL hy), th15 hy hx, mul_comm hy hx]

/-- `ARYTM_0:13` — associativity of real multiplication: `*(x, *(y, z)) = *(*(x, y), z)`. -/
theorem th13 {x y z : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) (hz : z ∈ NUMBERS.REAL) :
    mul x (mul y z) = mul (mul x y) z := by
  suffices hpos : ∀ a b c : TarskiSet.{u},
      a ∈ ARYTM_2.REALplus → b ∈ ARYTM_2.REALplus → c ∈ ARYTM_2.REALplus →
      mul a (mul b c) = mul (mul a b) c by
    have h1 : ∀ a b c : TarskiSet.{u},
        a ∈ NUMBERS.REAL → b ∈ ARYTM_2.REALplus → c ∈ ARYTM_2.REALplus →
        mul a (mul b c) = mul (mul a b) c := by
      intro a b c ha hb hc
      rcases mem_REAL_cases ha with haP | ⟨a', ha', _, rfl⟩
      · exact hpos a b c haP hb hc
      · have hP := hpos a' b c ha' hb hc
        have ha'R := th1 _ ha'; have hbR := th1 _ hb; have hcR := th1 _ hc
        have := congrArg opp hP
        rwa [← th15 ha'R (mul_mem_REAL hbR hcR), ← th15 (mul_mem_REAL ha'R hbR) hcR,
             ← th15 ha'R hbR, opp_pos ha' (th3 ha)] at this
    have h2 : ∀ a b c : TarskiSet.{u},
        a ∈ NUMBERS.REAL → b ∈ NUMBERS.REAL → c ∈ ARYTM_2.REALplus →
        mul a (mul b c) = mul (mul a b) c := by
      intro a b c ha hb hc
      rcases mem_REAL_cases hb with hbP | ⟨b', hb', _, rfl⟩
      · exact h1 a b c ha hbP hc
      · have hP := h1 a b' c ha hb' hc
        have hb'R := th1 _ hb'; have hcR := th1 _ hc
        have := congrArg opp hP
        rwa [← mul_opp_right ha (mul_mem_REAL hb'R hcR), ← th15 hb'R hcR,
             ← th15 (mul_mem_REAL ha hb'R) hcR, ← mul_opp_right ha hb'R,
             opp_pos hb' (th3 hb)] at this
    rcases mem_REAL_cases hz with hzP | ⟨z', hz', _, rfl⟩
    · exact h2 x y z hx hy hzP
    · have hP := h2 x y z' hx hy hz'
      have hz'R := th1 _ hz'
      have := congrArg opp hP
      rwa [← mul_opp_right hx (mul_mem_REAL hy hz'R), ← mul_opp_right hy hz'R,
           ← mul_opp_right (mul_mem_REAL hx hy) hz'R, opp_pos hz' (th3 hz)] at this
  intro a b c ha hb hc
  rw [mul_pos_pos hb hc, mul_pos_pos ha (ARYTM_2.mul_mem_REALplus hb hc),
      mul_pos_pos ha hb, mul_pos_pos (ARYTM_2.mul_mem_REALplus ha hb) hc,
      ARYTM_2.th12 ha hb hc]

/-- `ARYTM_0:25` — `opp +(x, y) = +(opp x, opp y)`. -/
theorem th25 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    opp (add x y) = add (opp x) (opp y) := by
  symm
  refine opp_uniq (add_mem_REAL hx hy) (add_mem_REAL (opp_mem_REAL hx) (opp_mem_REAL hy)) ?_
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · by_cases hx0 : x = ∅
    · rw [hx0, opp_zero, add_comm zero_mem_REAL hy, th11 hy zero_mem_REAL rfl,
          add_comm zero_mem_REAL (opp_mem_REAL hy), th11 (opp_mem_REAL hy) zero_mem_REAL rfl,
          def3 hy]
    · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
      · by_cases hy0 : y = ∅
        · rw [hy0, opp_zero, th11 hx zero_mem_REAL rfl,
              th11 (opp_mem_REAL hx) zero_mem_REAL rfl, def3 hx]
        · rw [add_pos_pos hxP hyP, opp_pos hxP hx0, opp_pos hyP hy0,
              add_neg_neg hxP hyP,
              add_pos_neg (ARYTM_2.add_mem_REALplus hxP hyP) (ARYTM_2.add_mem_REALplus hxP hyP),
              ARYTM_1.th18 (ARYTM_2.add_mem_REALplus hxP hyP)]
      · rw [add_pos_neg hxP hy', opp_pos hxP hx0, opp_neg, add_neg_pos hxP hy',
            ARYTM_1.def2 x y', ARYTM_1.def2 y' x]
        by_cases hle : y' ≤ᵖ x
        · rw [ite_eq_left hle]
          by_cases hxy : x = y'
          · rw [hxy, ite_eq_left (le_refl_plus hy'), ARYTM_1.lm3 hy',
                add_pos_pos zero_mem_REALplus zero_mem_REALplus, add_zero_right_plus]
          · have hnot : ¬ (x ≤ᵖ y') := fun h => hxy (ARYTM_1.th4 hxP hy' h hle)
            rw [ite_eq_right hnot,
                add_pos_neg (ARYTM_1.subPlus_mem_REALplus x y') (ARYTM_1.subPlus_mem_REALplus x y'),
                ARYTM_1.th18 (ARYTM_1.subPlus_mem_REALplus x y')]
        · have hxy : x ≤ᵖ y' := (ARYTM_2.le_connected hxP hy').resolve_right hle
          rw [ite_eq_right hle, ite_eq_left hxy,
              add_neg_pos (ARYTM_1.subPlus_mem_REALplus y' x) (ARYTM_1.subPlus_mem_REALplus y' x),
              ARYTM_1.th18 (ARYTM_1.subPlus_mem_REALplus y' x)]
  · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
    · by_cases hy0 : y = ∅
      · rw [hy0, opp_zero, th11 hx zero_mem_REAL rfl,
            th11 (opp_mem_REAL hx) zero_mem_REAL rfl, def3 hx]
      · rw [add_neg_pos hx' hyP, opp_neg, opp_pos hyP hy0, add_pos_neg hx' hyP,
            ARYTM_1.def2 y x', ARYTM_1.def2 x' y]
        by_cases hle : x' ≤ᵖ y
        · rw [ite_eq_left hle]
          by_cases hyx : y = x'
          · rw [hyx, ite_eq_left (le_refl_plus hx'), ARYTM_1.lm3 hx',
                add_pos_pos zero_mem_REALplus zero_mem_REALplus, add_zero_right_plus]
          · have hnot : ¬ (y ≤ᵖ x') := fun h => hyx (ARYTM_1.th4 hyP hx' h hle)
            rw [ite_eq_right hnot,
                add_pos_neg (ARYTM_1.subPlus_mem_REALplus y x') (ARYTM_1.subPlus_mem_REALplus y x'),
                ARYTM_1.th18 (ARYTM_1.subPlus_mem_REALplus y x')]
        · have hyx : y ≤ᵖ x' := (ARYTM_2.le_connected hyP hx').resolve_right hle
          rw [ite_eq_right hle, ite_eq_left hyx,
              add_neg_pos (ARYTM_1.subPlus_mem_REALplus x' y) (ARYTM_1.subPlus_mem_REALplus x' y),
              ARYTM_1.th18 (ARYTM_1.subPlus_mem_REALplus x' y)]
    · rw [add_neg_neg hx' hy', opp_neg, opp_neg, add_pos_pos hx' hy',
          add_neg_pos (ARYTM_2.add_mem_REALplus hx' hy') (ARYTM_2.add_mem_REALplus hx' hy'),
          ARYTM_1.th18 (ARYTM_2.add_mem_REALplus hx' hy')]

private theorem mul_subPlus_distrib {a b c : TarskiSet.{u}}
    (ha : a ∈ ARYTM_2.REALplus) (hb : b ∈ ARYTM_2.REALplus) (hc : c ∈ ARYTM_2.REALplus)
    (hle : c ≤ᵖ b) :
    a *ᵖ (b -' c) = (a *ᵖ b) -' (a *ᵖ c) := by
  refine (ARYTM_1.subPlus_uniq (ARYTM_2.mul_mem_REALplus ha hb) (ARYTM_2.mul_mem_REALplus ha hc)
    (ARYTM_2.mul_mem_REALplus ha (ARYTM_1.subPlus_mem_REALplus b c)) ?_).symm
  rw [← ARYTM_2.th13 ha (ARYTM_1.subPlus_mem_REALplus b c) hc, (ARYTM_1.def1 hb hc).1 hle]

private theorem mul_pos_sub {a b c : TarskiSet.{u}}
    (ha : a ∈ ARYTM_2.REALplus) (hb : b ∈ ARYTM_2.REALplus) (hc : c ∈ ARYTM_2.REALplus)
    (ha0 : a ≠ ∅) :
    mul a (b -ᴿ c) = (a *ᵖ b) -ᴿ (a *ᵖ c) := by
  rw [ARYTM_1.def2 b c, ARYTM_1.def2 (a *ᵖ b) (a *ᵖ c)]
  by_cases hle : c ≤ᵖ b
  · have hle' : a *ᵖ c ≤ᵖ a *ᵖ b := by
      rw [ARYTM_2.mul_comm a c, ARYTM_2.mul_comm a b]
      exact ARYTM_1.th8 hc hb ha hle
    rw [ite_eq_left hle, ite_eq_left hle',
        mul_pos_pos ha (ARYTM_1.subPlus_mem_REALplus b c),
        mul_subPlus_distrib ha hb hc hle]
  · have hbc : b ≤ᵖ c := (ARYTM_2.le_connected hb hc).resolve_right hle
    have hnot' : ¬ (a *ᵖ c ≤ᵖ a *ᵖ b) := fun hle' =>
      hle (ARYTM_1.lm2 ha hc hb hle' ha0)
    rw [ite_eq_right hle, ite_eq_right hnot',
        mul_pos_neg ha (ARYTM_1.subPlus_mem_REALplus c b) ha0,
        mul_subPlus_distrib ha hc hb hbc]

/-- `ARYTM_0:14` — distributivity: `*(x, +(y, z)) = +(*(x, y), *(x, z))`. -/
theorem th14 {x y z : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) (hz : z ∈ NUMBERS.REAL) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  suffices hpos : ∀ a : TarskiSet.{u}, a ∈ ARYTM_2.REALplus →
      ∀ b c : TarskiSet.{u}, b ∈ NUMBERS.REAL → c ∈ NUMBERS.REAL →
      mul a (add b c) = add (mul a b) (mul a c) by
    rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
    · exact hpos x hxP y z hy hz
    · have hP := hpos x' hx' y z hy hz
      have hx'R := th1 _ hx'
      have := congrArg opp hP
      rw [← th15 hx'R (add_mem_REAL hy hz), th25 (mul_mem_REAL hx'R hy) (mul_mem_REAL hx'R hz),
          ← th15 hx'R hy, ← th15 hx'R hz, opp_pos hx' (th3 hx)] at this
      exact this
  intro a ha b c hb hc
  by_cases ha0 : a = ∅
  · rw [ha0, mul_zero_left (add_mem_REAL hb hc), mul_zero_left hb, mul_zero_left hc,
        add_pos_pos zero_mem_REALplus zero_mem_REALplus, add_zero_right_plus]
  · rcases mem_REAL_cases hb with hbP | ⟨b', hb', _, rfl⟩
    · rcases mem_REAL_cases hc with hcP | ⟨c', hc', _, rfl⟩
      · rw [add_pos_pos hbP hcP, mul_pos_pos ha (ARYTM_2.add_mem_REALplus hbP hcP),
            mul_pos_pos ha hbP, mul_pos_pos ha hcP,
            add_pos_pos (ARYTM_2.mul_mem_REALplus ha hbP) (ARYTM_2.mul_mem_REALplus ha hcP),
            ARYTM_2.th13 ha hbP hcP]
      · rw [add_pos_neg hbP hc', mul_pos_sub ha hbP hc' ha0,
            mul_pos_pos ha hbP, mul_pos_neg ha hc' ha0,
            add_pos_neg (ARYTM_2.mul_mem_REALplus ha hbP) (ARYTM_2.mul_mem_REALplus ha hc')]
    · rcases mem_REAL_cases hc with hcP | ⟨c', hc', _, rfl⟩
      · rw [add_neg_pos hb' hcP, mul_pos_sub ha hcP hb' ha0,
            mul_pos_neg ha hb' ha0, mul_pos_pos ha hcP,
            add_neg_pos (ARYTM_2.mul_mem_REALplus ha hb') (ARYTM_2.mul_mem_REALplus ha hcP)]
      · rw [add_neg_neg hb' hc', mul_pos_neg ha (ARYTM_2.add_mem_REALplus hb' hc') ha0,
            mul_pos_neg ha hb' ha0, mul_pos_neg ha hc' ha0,
            add_neg_neg (ARYTM_2.mul_mem_REALplus ha hb') (ARYTM_2.mul_mem_REALplus ha hc'),
            ARYTM_2.th13 ha hb' hc']

/-- `ARYTM_0:16` — `*(x, x) ∈ REAL+`. -/
theorem th16 {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    mul x x ∈ ARYTM_2.REALplus := by
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · rw [mul_pos_pos hxP hxP]; exact ARYTM_2.mul_mem_REALplus hxP hxP
  · rw [mul_neg_neg hx' hx']; exact ARYTM_2.mul_mem_REALplus hx' hx'

/-- `ARYTM_0:17` — `+(*(x, x), *(y, y)) = 0 → x = 0`. -/
theorem th17 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL)
    (h : add (mul x x) (mul y y) = ∅) : x = ∅ := by
  have hx2 : mul x x ∈ ARYTM_2.REALplus := th16 hx
  have hy2 : mul y y ∈ ARYTM_2.REALplus := th16 hy
  rw [add_pos_pos hx2 hy2] at h
  have hx0 : mul x x = ∅ := ARYTM_2.th5 hx2 hy2 h
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', hx'0, rfl⟩
  · rw [mul_pos_pos hxP hxP] at hx0
    exact (ARYTM_1.th2 hxP hxP hx0).elim id id
  · rw [mul_neg_neg hx' hx'] at hx0
    exact False.elim (mul_ne_zero_plus hx' hx' hx'0 hx'0 hx0)

/-- `ARYTM_0:18` — uniqueness of multiplicative inverse: `x ≠ 0 ∧ *(x, y) = 1 ∧ *(x, z) = 1 → y = z`. -/
theorem th18 {x y z : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) (hz : z ∈ NUMBERS.REAL)
    (hx0 : x ≠ ∅) (hxy : mul x y = FUNCT_3.one) (hxz : mul x z = FUNCT_3.one) :
    y = z := by
  have hyi : y = inv x := inv_uniq hx hy (fun _ => hxy) (fun h0 => absurd h0 hx0)
  have hzi : z = inv x := inv_uniq hx hz (fun _ => hxz) (fun h0 => absurd h0 hx0)
  exact hyi.trans hzi.symm

/-- `ARYTM_0:19` — `*(x, 1) = x`. -/
theorem th19 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (_hy : y ∈ NUMBERS.REAL) (hy1 : y = FUNCT_3.one) :
    mul x y = x := by
  subst hy1
  rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
  · rw [mul_pos_pos hxP one_mem_REALplus, ARYTM_2.mul_comm, mul_one_left_plus hxP]
  · rw [mul_neg_pos hx' one_mem_REALplus zero_ne_one.symm, mul_one_left_plus hx']

/-- `ARYTM_0:20` — `y ≠ 0 → *(*(x, y), inv y) = x`. -/
theorem th20 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) (hy0 : y ≠ ∅) :
    mul (mul x y) (inv y) = x := by
  rw [← th13 hx hy (inv_mem_REAL hy), (def4 hy).1 hy0, th19 hx one_mem_REAL rfl]

/-- `ARYTM_0:21` — `*(x, y) = 0 → x = 0 ∨ y = 0`. -/
theorem th21 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL)
    (h : mul x y = ∅) : x = ∅ ∨ y = ∅ := by
  by_cases hy0 : y = ∅
  · exact Or.inr hy0
  · refine Or.inl ?_
    have h1 := th20 hx hy hy0
    rw [h, mul_zero_left (inv_mem_REAL hy)] at h1
    exact h1.symm

/-- `ARYTM_0:22` — `inv *(x, y) = *(inv x, inv y)`. -/
theorem th22 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    inv (mul x y) = mul (inv x) (inv y) := by
  symm
  refine inv_uniq (mul_mem_REAL hx hy) (mul_mem_REAL (inv_mem_REAL hx) (inv_mem_REAL hy)) ?_ ?_
  · intro hxy0
    have hx0 : x ≠ ∅ := fun h => hxy0 (h ▸ mul_zero_left hy)
    have hy0 : y ≠ ∅ := fun h => hxy0 (h ▸ mul_zero_right hx)
    rw [th13 (mul_mem_REAL hx hy) (inv_mem_REAL hx) (inv_mem_REAL hy)]
    have hswap : mul (mul x y) (inv x) = y := by
      rw [mul_comm hx hy, th20 hy hx hx0]
    rw [hswap, (def4 hy).1 hy0]
  · intro hxy0
    rcases th21 hx hy hxy0 with rfl | rfl
    · rw [inv_zero, mul_zero_left (inv_mem_REAL hy)]
    · rw [inv_zero, mul_zero_right (inv_mem_REAL hx)]

private theorem add_assoc_pos_pos_neg {a b c : TarskiSet.{u}}
    (ha : a ∈ ARYTM_2.REALplus) (hb : b ∈ ARYTM_2.REALplus) (hc : c ∈ ARYTM_2.REALplus) :
    add a (b -ᴿ c) = (a +ᵖ b) -ᴿ c := by
  rw [ARYTM_1.def2 b c, ARYTM_1.def2 (a +ᵖ b) c]
  by_cases hcb : c ≤ᵖ b
  · have hcab : c ≤ᵖ a +ᵖ b :=
      ARYTM_1.th3 hc hb (ARYTM_2.add_mem_REALplus ha hb) hcb
        (ARYTM_2.th19 (ARYTM_2.add_mem_REALplus ha hb) ha hb rfl)
    rw [ite_eq_left hcb, ite_eq_left hcab, add_pos_pos ha (ARYTM_1.subPlus_mem_REALplus b c)]
    refine (ARYTM_1.subPlus_uniq (ARYTM_2.add_mem_REALplus ha hb) hc
      (ARYTM_2.add_mem_REALplus ha (ARYTM_1.subPlus_mem_REALplus b c)) ?_).symm
    rw [← ARYTM_2.th6 ha (ARYTM_1.subPlus_mem_REALplus b c) hc, (ARYTM_1.def1 hb hc).1 hcb]
  · have hbc : b ≤ᵖ c := (ARYTM_2.le_connected hb hc).resolve_right hcb
    rw [ite_eq_right hcb, add_pos_neg ha (ARYTM_1.subPlus_mem_REALplus c b),
        ARYTM_1.def2 a (c -' b)]
    by_cases hcab : c ≤ᵖ a +ᵖ b
    · have hle' : c -' b ≤ᵖ a := by
        have h1 : ((a +ᵖ b) -' c) +ᵖ (c -' b) +ᵖ b = a +ᵖ b := by
          rw [← ARYTM_2.th6 (ARYTM_1.subPlus_mem_REALplus (a +ᵖ b) c)
                (ARYTM_1.subPlus_mem_REALplus c b) hb,
              (ARYTM_1.def1 hc hb).1 hbc,
              (ARYTM_1.def1 (ARYTM_2.add_mem_REALplus ha hb) hc).1 hcab]
        have h2 : ((a +ᵖ b) -' c) +ᵖ (c -' b) = a := by
          have h1' : b +ᵖ (((a +ᵖ b) -' c) +ᵖ (c -' b)) = b +ᵖ a := by
            rw [ARYTM_2.add_comm b (((a +ᵖ b) -' c) +ᵖ (c -' b)), ARYTM_2.add_comm b a]
            exact h1
          exact ARYTM_2.th11 hb (ARYTM_2.add_mem_REALplus (ARYTM_1.subPlus_mem_REALplus (a +ᵖ b) c)
            (ARYTM_1.subPlus_mem_REALplus c b)) ha h1'
        exact ARYTM_2.th19 ha (ARYTM_1.subPlus_mem_REALplus (a +ᵖ b) c)
          (ARYTM_1.subPlus_mem_REALplus c b) h2.symm
      rw [ite_eq_left hle', ite_eq_left hcab]
      refine (ARYTM_1.subPlus_uniq (ARYTM_2.add_mem_REALplus ha hb) hc
        (ARYTM_1.subPlus_mem_REALplus a (c -' b)) ?_).symm
      have h1 : ((a -' (c -' b)) +ᵖ c) = ((a -' (c -' b)) +ᵖ (c -' b)) +ᵖ b := by
        rw [← ARYTM_2.th6 (ARYTM_1.subPlus_mem_REALplus a (c -' b))
              (ARYTM_1.subPlus_mem_REALplus c b) hb,
            (ARYTM_1.def1 hc hb).1 hbc]
      rw [h1, (ARYTM_1.def1 ha (ARYTM_1.subPlus_mem_REALplus c b)).1 hle']
    · have hnot' : ¬ (c -' b ≤ᵖ a) := by
        intro hle'
        have h1 : (a -' (c -' b)) +ᵖ c = a +ᵖ b := by
          have h2 : (a -' (c -' b)) +ᵖ c = ((a -' (c -' b)) +ᵖ (c -' b)) +ᵖ b := by
            rw [← ARYTM_2.th6 (ARYTM_1.subPlus_mem_REALplus a (c -' b))
                  (ARYTM_1.subPlus_mem_REALplus c b) hb,
                (ARYTM_1.def1 hc hb).1 hbc]
          rw [h2, (ARYTM_1.def1 ha (ARYTM_1.subPlus_mem_REALplus c b)).1 hle']
        exact hcab (ARYTM_2.th19 (ARYTM_2.add_mem_REALplus ha hb)
          (ARYTM_1.subPlus_mem_REALplus a (c -' b)) hc h1.symm)
      have ha_le : a ≤ᵖ c -' b :=
        (ARYTM_2.le_connected ha (ARYTM_1.subPlus_mem_REALplus c b)).resolve_right hnot'
      rw [ite_eq_right hnot', ite_eq_right hcab]
      apply congrArg (TARSKI.pair ∅)
      refine (ARYTM_1.subPlus_uniq hc (ARYTM_2.add_mem_REALplus ha hb)
        (ARYTM_1.subPlus_mem_REALplus (c -' b) a) ?_).symm
      rw [ARYTM_2.th6 (ARYTM_1.subPlus_mem_REALplus (c -' b) a) ha hb,
          (ARYTM_1.def1 (ARYTM_1.subPlus_mem_REALplus c b) ha).1 ha_le,
          (ARYTM_1.def1 hc hb).1 hbc]

/-- `ARYTM_0:23` — associativity of real addition: `+(x, +(y, z)) = +(+(x, y), z)`. -/
theorem th23 {x y z : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) (hz : z ∈ NUMBERS.REAL) :
    add x (add y z) = add (add x y) z := by
  have hppn : ∀ a b c : TarskiSet.{u},
      a ∈ ARYTM_2.REALplus → b ∈ ARYTM_2.REALplus → c ∈ ARYTM_2.REALplus →
      add a (add b (TARSKI.pair ∅ c)) = add (add a b) (TARSKI.pair ∅ c) := by
    intro a b c ha hb hc
    rw [add_pos_neg hb hc, add_pos_pos ha hb, add_pos_neg (ARYTM_2.add_mem_REALplus ha hb) hc]
    exact add_assoc_pos_pos_neg ha hb hc
  have h2pos : ∀ a b c : TarskiSet.{u},
      a ∈ NUMBERS.REAL → b ∈ NUMBERS.REAL → c ∈ NUMBERS.REAL →
      ((a ∈ ARYTM_2.REALplus ∧ b ∈ ARYTM_2.REALplus) ∨
       (a ∈ ARYTM_2.REALplus ∧ c ∈ ARYTM_2.REALplus) ∨
       (b ∈ ARYTM_2.REALplus ∧ c ∈ ARYTM_2.REALplus)) →
      add a (add b c) = add (add a b) c := by
    intro a b c ha hb hc hcases
    rcases mem_REAL_cases ha with haP | ⟨a', ha', _, rfl⟩
    · rcases mem_REAL_cases hb with hbP | ⟨b', hb', _, rfl⟩
      · rcases mem_REAL_cases hc with hcP | ⟨c', hc', _, rfl⟩
        · rw [add_pos_pos hbP hcP, add_pos_pos haP (ARYTM_2.add_mem_REALplus hbP hcP),
              add_pos_pos haP hbP, add_pos_pos (ARYTM_2.add_mem_REALplus haP hbP) hcP,
              ARYTM_2.th6 haP hbP hcP]
        · exact hppn a b c' haP hbP hc'
      · rcases mem_REAL_cases hc with hcP | ⟨c', hc', _, rfl⟩
        · have h1 := hppn a c b' haP hcP hb'
          have h2 := hppn c a b' hcP haP hb'
          rw [add_comm hb hc, h1, add_comm ha hc, ← h2, add_comm hc (add_mem_REAL ha hb)]
        · rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact False.elim (pair_not_mem_REALplus b' h)
          · exact False.elim (pair_not_mem_REALplus c' h)
          · exact False.elim (pair_not_mem_REALplus b' h)
    · rcases mem_REAL_cases hb with hbP | ⟨b', hb', _, rfl⟩
      · rcases mem_REAL_cases hc with hcP | ⟨c', hc', _, rfl⟩
        · have h1 := hppn c b a' hcP hbP ha'
          rw [add_comm ha (add_mem_REAL hb hc), add_comm hb hc, ← h1,
              add_comm hc (add_mem_REAL hb ha), add_comm hb ha]
        · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact False.elim (pair_not_mem_REALplus a' h)
          · exact False.elim (pair_not_mem_REALplus a' h)
          · exact False.elim (pair_not_mem_REALplus c' h)
      · rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact False.elim (pair_not_mem_REALplus a' h)
        · exact False.elim (pair_not_mem_REALplus a' h)
        · exact False.elim (pair_not_mem_REALplus b' h)
  by_cases h : (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus) ∨
               (x ∈ ARYTM_2.REALplus ∧ z ∈ ARYTM_2.REALplus) ∨
               (y ∈ ARYTM_2.REALplus ∧ z ∈ ARYTM_2.REALplus)
  · exact h2pos x y z hx hy hz h
  · have hox := opp_mem_REAL hx
    have hoy := opp_mem_REAL hy
    have hoz := opp_mem_REAL hz
    have h2opp : (opp x ∈ ARYTM_2.REALplus ∧ opp y ∈ ARYTM_2.REALplus) ∨
                 (opp x ∈ ARYTM_2.REALplus ∧ opp z ∈ ARYTM_2.REALplus) ∨
                 (opp y ∈ ARYTM_2.REALplus ∧ opp z ∈ ARYTM_2.REALplus) := by
      rcases mem_REAL_cases hx with hxP | ⟨x', hx', _, rfl⟩
      · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
        · exact False.elim (h (Or.inl ⟨hxP, hyP⟩))
        · rcases mem_REAL_cases hz with hzP | ⟨z', hz', _, rfl⟩
          · exact False.elim (h (Or.inr (Or.inl ⟨hxP, hzP⟩)))
          · rw [opp_neg, opp_neg]; exact Or.inr (Or.inr ⟨hy', hz'⟩)
      · rcases mem_REAL_cases hy with hyP | ⟨y', hy', _, rfl⟩
        · rcases mem_REAL_cases hz with hzP | ⟨z', hz', _, rfl⟩
          · exact False.elim (h (Or.inr (Or.inr ⟨hyP, hzP⟩)))
          · rw [opp_neg, opp_neg]; exact Or.inr (Or.inl ⟨hx', hz'⟩)
        · rw [opp_neg, opp_neg]; exact Or.inl ⟨hx', hy'⟩
    have hopp := h2pos (opp x) (opp y) (opp z) hox hoy hoz h2opp
    rw [← th25 hy hz, ← th25 hx (add_mem_REAL hy hz),
        ← th25 hx hy, ← th25 (add_mem_REAL hx hy) hz] at hopp
    have := congrArg opp hopp
    rwa [opp_involutive (add_mem_REAL hx (add_mem_REAL hy hz)),
         opp_involutive (add_mem_REAL (add_mem_REAL hx hy) hz)] at this

/-- `ARYTM_0:24` — `[*x, y*] ∈ REAL → y = 0`. -/
theorem th24 {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL)
    (h : mkComplex x y ∈ NUMBERS.REAL) : y = ∅ :=
  Classical.byContradiction fun hy0 => by
    rw [(def5 x y).2 hy0] at h
    exact th8 hx hy h

end ARYTM_0
