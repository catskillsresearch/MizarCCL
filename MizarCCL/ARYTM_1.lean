/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/arytm_1.miz`.
Authors: Krzysztof Hryniewiecki (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.SUBSET_1
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2

/-!
# Non Negative Real Numbers. Part II

1–1 Lean rendering of Mizar article `ARYTM_1`
(`vendor/mml/arytm_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 45 in `mizarccl_translation_order.yaml`).

Covers:
- Truncated subtraction `subPlus` (`x -' y`, `def1`) and signed subtraction
  `sub` (`x - y`, `def2`) on `REAL+`;
- All 28 theorem slots (`th1`–`th28`; no canceled slots) and lemmas `lm1`–`lm14`.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace ARYTM_1

local infixl:65 " +ᴿ " => ARYTM_2.add
local infixl:70 " *ᴿ " => ARYTM_2.mul
local infix:50 " ≤ᴿ " => ARYTM_2.le

private theorem zero_mem : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus.{u} := ARYTM_2.th1 (∅ : TarskiSet.{u}) ARYTM_3.empty_mem_RATplus
private theorem one_mem : (ARYTM_3.one.{u} : TarskiSet.{u}) ∈ ARYTM_2.REALplus.{u} := ARYTM_2.th20.{u}.2

private theorem add_zero_right (x : TarskiSet.{u}) : x +ᴿ ∅ = x := by
  rw [ARYTM_2.def8, ite_eq_left rfl]

private theorem add_zero_left (x : TarskiSet.{u}) : (∅ : TarskiSet.{u}) +ᴿ x = x := by
  rw [ARYTM_2.add_comm, add_zero_right]

private theorem le_refl {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) : x ≤ᴿ x :=
  ARYTM_2.lm20 hx hx (TARSKI.subset_refl _)

/-- `ARYTM_1:1` (`Th1`). -/
theorem th1 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h : x +ᴿ y = y) : x = ∅ := by
  rw [ARYTM_2.add_comm] at h
  exact ARYTM_2.lm35 hy hx h

/-- `ARYTM_1:Lm1`. -/
theorem lm1 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : x *ᴿ y = x *ᴿ z) (hx0 : x ≠ ∅) : y = z := by
  obtain ⟨u, hu, hxu⟩ := ARYTM_2.th14 hx hx0
  have h1 : u *ᴿ (x *ᴿ y) = u *ᴿ (x *ᴿ z) := congrArg (u *ᴿ ·) h
  rw [ARYTM_2.th12 hu hx hy, ARYTM_2.th12 hu hx hz, ARYTM_2.mul_comm u x, hxu,
      ARYTM_2.th15 one_mem hy rfl, ARYTM_2.th15 one_mem hz rfl] at h1
  exact h1

/-- `ARYTM_1:2`. -/
theorem th2 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h : x *ᴿ y = ∅) : x = ∅ ∨ y = ∅ :=
  ARYTM_2.lm40 hx hy h

/-- `ARYTM_1:3` (`Th3`). -/
theorem th3 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : x ≤ᴿ y) (h2 : y ≤ᴿ z) : x ≤ᴿ z :=
  ARYTM_2.lm31 hx hy hz h1 h2

/-- `ARYTM_1:4` (`Th4`). -/
theorem th4 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h1 : x ≤ᴿ y) (h2 : y ≤ᴿ x) : x = y :=
  ARYTM_2.lm21 hx hy h1 h2

/-- `ARYTM_1:5` (`Th5`). -/
theorem th5 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h1 : x ≤ᴿ y) (h2 : y = ∅) : x = ∅ := by
  subst h2
  obtain ⟨z, hz, hzEq⟩ := ARYTM_2.th9 hx hy h1
  exact ARYTM_2.th5 hx hz hzEq

/-- `ARYTM_1:6` (`Th6`). -/
theorem th6 {x y : TarskiSet.{u}} (_hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (hx0 : x = ∅) : x ≤ᴿ y := by
  subst hx0
  exact ARYTM_2.th19 hy hy zero_mem (add_zero_right y).symm

/-- `ARYTM_1:7` (`Th7`). -/
theorem th7 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus) :
    x ≤ᴿ y ↔ x +ᴿ z ≤ᴿ y +ᴿ z := by
  constructor
  · intro hxy
    obtain ⟨u, hu, huEq⟩ := ARYTM_2.th9 hx hy hxy
    have hEq : y +ᴿ z = u +ᴿ (x +ᴿ z) := by
      calc y +ᴿ z = (x +ᴿ u) +ᴿ z := by rw [huEq]
        _ = (u +ᴿ x) +ᴿ z := by rw [ARYTM_2.add_comm x u]
        _ = u +ᴿ (x +ᴿ z) := (ARYTM_2.th6 hu hx hz).symm
    exact ARYTM_2.th19 (ARYTM_2.add_mem_REALplus hy hz) hu (ARYTM_2.add_mem_REALplus hx hz) hEq
  · intro hxz
    obtain ⟨u, hu, huEq⟩ := ARYTM_2.th9 (ARYTM_2.add_mem_REALplus hx hz) (ARYTM_2.add_mem_REALplus hy hz) hxz
    have hEq : z +ᴿ (x +ᴿ u) = z +ᴿ y := by
      rw [ARYTM_2.th6 hz hx hu, ARYTM_2.add_comm z x, huEq, ARYTM_2.add_comm y z]
    have hyEq : x +ᴿ u = y := ARYTM_2.th11 hz (ARYTM_2.add_mem_REALplus hx hu) hy hEq
    exact ARYTM_2.th19 hy hu hx (by rw [ARYTM_2.add_comm u x, hyEq])

/-- `ARYTM_1:8` (`Th8`). -/
theorem th8 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : x ≤ᴿ y) : x *ᴿ z ≤ᴿ y *ᴿ z := by
  obtain ⟨u, hu, huEq⟩ := ARYTM_2.th9 hx hy h
  have hEq : y *ᴿ z = (u *ᴿ z) +ᴿ (x *ᴿ z) := by
    rw [← huEq, ARYTM_2.mul_comm (x +ᴿ u) z, ARYTM_2.th13 hz hx hu,
        ARYTM_2.mul_comm z x, ARYTM_2.mul_comm z u, ARYTM_2.add_comm]
  exact ARYTM_2.th19 (ARYTM_2.mul_mem_REALplus hy hz) (ARYTM_2.mul_mem_REALplus hu hz)
    (ARYTM_2.mul_mem_REALplus hx hz) hEq

/-- `ARYTM_1:Lm2`. -/
theorem lm2 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : x *ᴿ y ≤ᴿ x *ᴿ z) (hx0 : x ≠ ∅) : y ≤ᴿ z := by
  obtain ⟨u, hu, hxu⟩ := ARYTM_2.th14 hx hx0
  have h1 := th8 (ARYTM_2.mul_mem_REALplus hx hy) (ARYTM_2.mul_mem_REALplus hx hz) hu h
  rw [ARYTM_2.mul_comm (x *ᴿ y) u, ARYTM_2.mul_comm (x *ᴿ z) u,
      ARYTM_2.th12 hu hx hy, ARYTM_2.th12 hu hx hz, ARYTM_2.mul_comm u x, hxu,
      ARYTM_2.th15 one_mem hy rfl, ARYTM_2.th15 one_mem hz rfl] at h1
  exact h1

/-- `ARYTM_1:def 1` (`x -' y`). -/
noncomputable def subPlus (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus ∧ y ≤ᴿ x then
    Classical.choose (ARYTM_2.th9 h.2.1 h.1 h.2.2)
  else ∅

local infixl:65 " -' " => subPlus

theorem subPlus_mem_REALplus (x y : TarskiSet.{u}) : (x -' y) ∈ ARYTM_2.REALplus := by
  unfold subPlus
  by_cases h : x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus ∧ y ≤ᴿ x
  · rw [dite_eq_left h]; exact (Classical.choose_spec (ARYTM_2.th9 h.2.1 h.1 h.2.2)).1
  · rw [dite_eq_right h]; exact zero_mem

theorem def1 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    (y ≤ᴿ x → (x -' y) +ᴿ y = x) ∧ (¬ (y ≤ᴿ x) → x -' y = ∅) := by
  constructor
  · intro hyx
    have h : x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus ∧ y ≤ᴿ x := ⟨hx, hy, hyx⟩
    unfold subPlus
    rw [dite_eq_left h, ARYTM_2.add_comm]
    exact (Classical.choose_spec (ARYTM_2.th9 hy hx hyx)).2
  · intro hnot
    have h : ¬ (x ∈ ARYTM_2.REALplus ∧ y ∈ ARYTM_2.REALplus ∧ y ≤ᴿ x) := fun hc => hnot hc.2.2
    unfold subPlus
    rw [dite_eq_right h]

theorem subPlus_uniq {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : z +ᴿ y = x) : x -' y = z := by
  have hyx : y ≤ᴿ x := ARYTM_2.th19 hx hz hy h.symm
  have h1 : y +ᴿ (x -' y) = y +ᴿ z := by
    rw [ARYTM_2.add_comm y (x -' y), (def1 hx hy).1 hyx, ARYTM_2.add_comm y z, h]
  exact ARYTM_2.th11 hy (subPlus_mem_REALplus x y) hz h1

/-- `ARYTM_1:Lm3`. -/
theorem lm3 {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) : x -' x = ∅ :=
  subPlus_uniq hx hx zero_mem (add_zero_left x)

/-- `ARYTM_1:9` (`Th9`). -/
theorem th9 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    x ≤ᴿ y ∨ x -' y ≠ ∅ := by
  by_cases hxy : x ≤ᴿ y
  · exact Or.inl hxy
  · right
    have hyx : y ≤ᴿ x := by
      rcases ARYTM_2.le_connected hx hy with h1 | h2
      · exact (hxy h1).elim
      · exact h2
    intro h0
    have hEq := (def1 hx hy).1 hyx
    rw [h0, add_zero_left] at hEq
    exact hxy (by rw [← hEq]; exact le_refl hy)

/-- `ARYTM_1:10`. -/
theorem th10 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h1 : x ≤ᴿ y) (h2 : y -' x = ∅) : x = y := by
  have hEq := (def1 hy hx).1 h1
  rw [h2, add_zero_left] at hEq
  exact hEq

/-- `ARYTM_1:11` (`Th11`). -/
theorem th11 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    x -' y ≤ᴿ x := by
  by_cases hyx : y ≤ᴿ x
  · exact ARYTM_2.th19 hx hy (subPlus_mem_REALplus x y) (by rw [ARYTM_2.add_comm y (x -' y)]; exact ((def1 hx hy).1 hyx).symm)
  · rw [(def1 hx hy).2 hyx]
    exact th6 zero_mem hx rfl

/-- `ARYTM_1:Lm4`. -/
theorem lm4 {x y : TarskiSet.{u}} (_hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (hx0 : x = ∅) : y -' x = y := by
  subst hx0
  exact subPlus_uniq hy zero_mem hy (add_zero_right y)

/-- `ARYTM_1:Lm5`. -/
theorem lm5 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) :
    (x +ᴿ y) -' y = x :=
  subPlus_uniq (ARYTM_2.add_mem_REALplus hx hy) hy hx rfl

/-- `ARYTM_1:Lm6`. -/
theorem lm6 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (h : x ≤ᴿ y) : y -' (y -' x) = x :=
  subPlus_uniq hy (subPlus_mem_REALplus y x) hx (by rw [ARYTM_2.add_comm, (def1 hy hx).1 h])

/-- `ARYTM_1:Lm7`. -/
theorem lm7 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus) :
    z -' y ≤ᴿ x ↔ z ≤ᴿ x +ᴿ y := by
  by_cases hyz : y ≤ᴿ z
  · rw [th7 (subPlus_mem_REALplus z y) hx hy, (def1 hz hy).1 hyz]
  · have hzy : z ≤ᴿ y := by
      rcases ARYTM_2.le_connected hy hz with h1 | h2
      · exact (hyz h1).elim
      · exact h2
    rw [(def1 hz hy).2 hyz]
    constructor
    · intro _
      exact th3 hz hy (ARYTM_2.add_mem_REALplus hx hy) hzy (ARYTM_2.th19 (ARYTM_2.add_mem_REALplus hx hy) hx hy rfl)
    · intro _; exact th6 zero_mem hx rfl

/-- `ARYTM_1:Lm8`. -/
theorem lm8 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (hyx : y ≤ᴿ x) : z +ᴿ y ≤ᴿ x ↔ z ≤ᴿ x -' y := by
  rw [th7 hz (subPlus_mem_REALplus x y) hy, (def1 hx hy).1 hyx]

/-- `ARYTM_1:Lm9`. -/
theorem lm9 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus) :
    (z -' y) -' x = z -' (x +ᴿ y) := by
  by_cases hxy : x +ᴿ y ≤ᴿ z
  · have hyz : y ≤ᴿ z :=
      th3 hy (ARYTM_2.add_mem_REALplus hx hy) hz (ARYTM_2.th19 (ARYTM_2.add_mem_REALplus hx hy) hx hy rfl) hxy
    have hxzy : x ≤ᴿ z -' y := (lm8 hz hy hx hyz).mp hxy
    symm
    apply subPlus_uniq hz (ARYTM_2.add_mem_REALplus hx hy) (subPlus_mem_REALplus (z -' y) x)
    rw [ARYTM_2.th6 (subPlus_mem_REALplus (z -' y) x) hx hy,
        (def1 (subPlus_mem_REALplus z y) hx).1 hxzy, (def1 hz hy).1 hyz]
  · rw [(def1 hz (ARYTM_2.add_mem_REALplus hx hy)).2 hxy]
    by_cases hyz : y ≤ᴿ z
    · have hnot : ¬ (x ≤ᴿ z -' y) := fun h => hxy ((lm8 hz hy hx hyz).mpr h)
      exact (def1 (subPlus_mem_REALplus z y) hx).2 hnot
    · rw [(def1 hz hy).2 hyz]
      by_cases hx0 : x = ∅
      · rw [hx0, lm3 zero_mem]
      · exact (def1 zero_mem hx).2 (fun h => hx0 (th5 hx zero_mem h rfl))

/-- `ARYTM_1:Lm10`. -/
theorem lm10 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus) :
    (y -' z) -' x = (y -' x) -' z := by
  rw [lm9 hx hz hy, ARYTM_2.add_comm x z, ← lm9 hz hx hy]

/-- `ARYTM_1:12`. -/
theorem th12 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : y ≤ᴿ x) (h2 : y ≤ᴿ z) : x +ᴿ (z -' y) = (x -' y) +ᴿ z := by
  have hEq : y +ᴿ (x +ᴿ (z -' y)) = y +ᴿ ((x -' y) +ᴿ z) := by
    calc y +ᴿ (x +ᴿ (z -' y)) = x +ᴿ ((z -' y) +ᴿ y) := by
          rw [ARYTM_2.th6 hy hx (subPlus_mem_REALplus z y), ARYTM_2.add_comm y x,
              ← ARYTM_2.th6 hx hy (subPlus_mem_REALplus z y), ARYTM_2.add_comm y (z -' y)]
      _ = x +ᴿ z := by rw [(def1 hz hy).1 h2]
      _ = ((x -' y) +ᴿ y) +ᴿ z := by rw [(def1 hx hy).1 h1]
      _ = y +ᴿ ((x -' y) +ᴿ z) := by
          rw [ARYTM_2.add_comm (x -' y) y, ← ARYTM_2.th6 hy (subPlus_mem_REALplus x y) hz]
  exact ARYTM_2.th11 hy (ARYTM_2.add_mem_REALplus hx (subPlus_mem_REALplus z y))
    (ARYTM_2.add_mem_REALplus (subPlus_mem_REALplus x y) hz) hEq

/-- `ARYTM_1:13` (`Th13`). -/
theorem th13 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : z ≤ᴿ y) : x +ᴿ (y -' z) = (x +ᴿ y) -' z := by
  symm
  apply subPlus_uniq (ARYTM_2.add_mem_REALplus hx hy) hz (ARYTM_2.add_mem_REALplus hx (subPlus_mem_REALplus y z))
  rw [← ARYTM_2.th6 hx (subPlus_mem_REALplus y z) hz, (def1 hy hz).1 h]

/-- `ARYTM_1:Lm11`. -/
theorem lm11 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : y ≤ᴿ z) : x -' (z -' y) = (x +ᴿ y) -' z := by
  by_cases hzx : z ≤ᴿ x +ᴿ y
  · have hzyx : z -' y ≤ᴿ x := (lm7 hx hy hz).mpr hzx
    symm
    apply subPlus_uniq (ARYTM_2.add_mem_REALplus hx hy) hz (subPlus_mem_REALplus x (z -' y))
    calc (x -' (z -' y)) +ᴿ z = (x -' (z -' y)) +ᴿ ((z -' y) +ᴿ y) := by rw [(def1 hz hy).1 h]
      _ = ((x -' (z -' y)) +ᴿ (z -' y)) +ᴿ y := ARYTM_2.th6 (subPlus_mem_REALplus x (z -' y)) (subPlus_mem_REALplus z y) hy
      _ = x +ᴿ y := by rw [(def1 hx (subPlus_mem_REALplus z y)).1 hzyx]
  · have hnot : ¬ (z -' y ≤ᴿ x) := fun h' => hzx ((lm7 hx hy hz).mp h')
    rw [(def1 hx (subPlus_mem_REALplus z y)).2 hnot, (def1 (ARYTM_2.add_mem_REALplus hx hy) hz).2 hzx]

/-- `ARYTM_1:Lm12`. -/
theorem lm12 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : z ≤ᴿ x) (h2 : y ≤ᴿ z) : x -' (z -' y) = (x -' z) +ᴿ y := by
  rw [lm11 hx hy hz h2, ARYTM_2.add_comm x y, ← th13 hy hx hz h1, ARYTM_2.add_comm]

/-- `ARYTM_1:Lm13`. -/
theorem lm13 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : x ≤ᴿ z) (h2 : y ≤ᴿ z) : x -' (z -' y) = y -' (z -' x) := by
  rw [lm11 hx hy hz h2, lm11 hy hx hz h1, ARYTM_2.add_comm x y]

/-- `ARYTM_1:14`. -/
theorem th14 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : z ≤ᴿ x) (h2 : y ≤ᴿ z) : (x -' z) +ᴿ y = x -' (z -' y) :=
  (lm12 hx hy hz h1 h2).symm

/-- `ARYTM_1:15`. -/
theorem th15 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : y ≤ᴿ x) (h2 : y ≤ᴿ z) : (z -' y) +ᴿ x = (x -' y) +ᴿ z := by
  rw [ARYTM_2.add_comm (z -' y) x]
  exact th12 hx hy hz h1 h2

/-- `ARYTM_1:16`. -/
theorem th16 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : x ≤ᴿ y) : z -' y ≤ᴿ z -' x := by
  by_cases hyz : y ≤ᴿ z
  · have hxz : x ≤ᴿ z := th3 hx hy hz h hyz
    rw [← lm8 hz hx (subPlus_mem_REALplus z y) hxz]
    have h1 : (z -' y) +ᴿ x ≤ᴿ (z -' y) +ᴿ y := by
      rw [ARYTM_2.add_comm (z -' y) x, ARYTM_2.add_comm (z -' y) y]
      exact (th7 hx hy (subPlus_mem_REALplus z y)).mp h
    rw [(def1 hz hy).1 hyz] at h1
    exact h1
  · rw [(def1 hz hy).2 hyz]
    exact th6 zero_mem (subPlus_mem_REALplus z x) rfl

/-- `ARYTM_1:17`. -/
theorem th17 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : x ≤ᴿ y) : x -' z ≤ᴿ y -' z := by
  by_cases hzx : z ≤ᴿ x
  · have hzy : z ≤ᴿ y := th3 hz hx hy hzx h
    rw [th7 (subPlus_mem_REALplus x z) (subPlus_mem_REALplus y z) hz,
        (def1 hx hz).1 hzx, (def1 hy hz).1 hzy]
    exact h
  · rw [(def1 hx hz).2 hzx]
    exact th6 zero_mem (subPlus_mem_REALplus y z) rfl

/-- `ARYTM_1:Lm14`. -/
theorem lm14 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus) :
    x *ᴿ (y -' z) = (x *ᴿ y) -' (x *ᴿ z) := by
  by_cases hzy : z ≤ᴿ y
  · symm
    apply subPlus_uniq (ARYTM_2.mul_mem_REALplus hx hy) (ARYTM_2.mul_mem_REALplus hx hz)
      (ARYTM_2.mul_mem_REALplus hx (subPlus_mem_REALplus y z))
    rw [← ARYTM_2.th13 hx (subPlus_mem_REALplus y z) hz, (def1 hy hz).1 hzy]
  · rw [(def1 hy hz).2 hzy]
    by_cases hx0 : x = ∅
    · subst hx0
      rw [ARYTM_2.th4 zero_mem zero_mem rfl, ARYTM_2.th4 zero_mem hy rfl,
          ARYTM_2.th4 zero_mem hz rfl, lm3 zero_mem]
    · have hnot : ¬ (x *ᴿ z ≤ᴿ x *ᴿ y) := fun h => hzy (lm2 hx hz hy h hx0)
      rw [ARYTM_2.mul_comm x ∅, ARYTM_2.th4 zero_mem hx rfl,
          (def1 (ARYTM_2.mul_mem_REALplus hx hy) (ARYTM_2.mul_mem_REALplus hx hz)).2 hnot]

/-- `ARYTM_1:def 2` (`x - y`). -/
noncomputable def sub (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if y ≤ᴿ x then x -' y else TARSKI.pair ∅ (y -' x)

local infixl:65 " -ᴿ " => sub

theorem def2 (x y : TarskiSet.{u}) :
    x -ᴿ y = if y ≤ᴿ x then x -' y else TARSKI.pair ∅ (y -' x) := rfl

/-- `ARYTM_1:18`. -/
theorem th18 {x : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) : x -ᴿ x = ∅ := by
  unfold sub; rw [ite_eq_left (le_refl hx), lm3 hx]

/-- `ARYTM_1:19`. -/
theorem th19 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus)
    (hx0 : x = ∅) (hy0 : y ≠ ∅) : x -ᴿ y = TARSKI.pair ∅ y := by
  subst hx0
  unfold sub
  have hnot : ¬ (y ≤ᴿ ∅) := fun h => hy0 (th5 hy zero_mem h rfl)
  rw [ite_eq_right hnot, lm4 zero_mem hy rfl]

/-- `ARYTM_1:20`. -/
theorem th20 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : z ≤ᴿ y) : x +ᴿ (y -' z) = (x +ᴿ y) -ᴿ z := by
  have hzx : z ≤ᴿ x +ᴿ y :=
    th3 hz hy (ARYTM_2.add_mem_REALplus hx hy) h (ARYTM_2.th19 (ARYTM_2.add_mem_REALplus hx hy) hx hy rfl)
  unfold sub; rw [ite_eq_left hzx]
  exact th13 hx hy hz h

/-- `ARYTM_1:21`. -/
theorem th21 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : ¬ (z ≤ᴿ y)) : x -ᴿ (z -' y) = (x +ᴿ y) -ᴿ z := by
  have hyz : y ≤ᴿ z := by
    rcases ARYTM_2.le_connected hz hy with h1 | h2
    · exact (h h1).elim
    · exact h2
  unfold sub
  by_cases hzx : z ≤ᴿ x +ᴿ y
  · have hzyx : z -' y ≤ᴿ x := (lm7 hx hy hz).mpr hzx
    rw [ite_eq_left hzyx, ite_eq_left hzx]
    exact lm11 hx hy hz hyz
  · have hnot : ¬ (z -' y ≤ᴿ x) := fun h' => hzx ((lm7 hx hy hz).mp h')
    rw [ite_eq_right hnot, ite_eq_right hzx, lm9 hx hy hz]

/-- `ARYTM_1:22`. -/
theorem th22 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : y ≤ᴿ x) (h2 : ¬ (y ≤ᴿ z)) : x -ᴿ (y -' z) = (x -' y) +ᴿ z := by
  have hzy : z ≤ᴿ y := by
    rcases ARYTM_2.le_connected hy hz with h' | h'
    · exact (h2 h').elim
    · exact h'
  have hyzx : y -' z ≤ᴿ x := th3 (subPlus_mem_REALplus y z) hy hx (th11 hy hz) h1
  unfold sub; rw [ite_eq_left hyzx]
  exact lm12 hx hz hy h1 hzy

/-- `ARYTM_1:23`. -/
theorem th23 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : ¬ (y ≤ᴿ x)) (h2 : ¬ (y ≤ᴿ z)) : x -ᴿ (y -' z) = z -ᴿ (y -' x) := by
  have hxy : x ≤ᴿ y := by
    rcases ARYTM_2.le_connected hy hx with h' | h'
    · exact (h1 h').elim
    · exact h'
  have hzy : z ≤ᴿ y := by
    rcases ARYTM_2.le_connected hy hz with h' | h'
    · exact (h2 h').elim
    · exact h'
  unfold sub
  have hiff : y -' z ≤ᴿ x ↔ y -' x ≤ᴿ z := by
    rw [lm7 hx hz hy, lm7 hz hx hy, ARYTM_2.add_comm x z]
  by_cases hc : y -' z ≤ᴿ x
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    exact lm13 hx hz hy hxy hzy
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h')), lm10 hx hy hz]

/-- `ARYTM_1:24`. -/
theorem th24 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : y ≤ᴿ x) : x -ᴿ (y +ᴿ z) = (x -' y) -ᴿ z := by
  unfold sub
  have hiff : y +ᴿ z ≤ᴿ x ↔ z ≤ᴿ x -' y := by
    rw [ARYTM_2.add_comm y z, lm8 hx hy hz h]
  by_cases hc : y +ᴿ z ≤ᴿ x
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), ARYTM_2.add_comm y z, lm9 hz hy hx]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h'))]
    -- Show (y + z) -' x = z -' (x -' y)
    congr 1
    rw [lm11 hz hy hx h, ARYTM_2.add_comm z y]

/-- `ARYTM_1:25`. -/
theorem th25 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : x ≤ᴿ y) (h2 : z ≤ᴿ y) : (y -' z) -ᴿ x = (y -' x) -ᴿ z := by
  rw [← th24 hy hz hx h2, ← th24 hy hx hz h1, ARYTM_2.add_comm z x]

/-- `ARYTM_1:26`. -/
theorem th26 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h : z ≤ᴿ y) : x *ᴿ (y -' z) = (x *ᴿ y) -ᴿ (x *ᴿ z) := by
  have hxz : x *ᴿ z ≤ᴿ x *ᴿ y := by
    rw [ARYTM_2.mul_comm x z, ARYTM_2.mul_comm x y]
    exact th8 hz hy hx h
  unfold sub; rw [ite_eq_left hxz]
  exact lm14 hx hy hz

/-- `ARYTM_1:27` (`Th27`). -/
theorem th27 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : ¬ (z ≤ᴿ y)) (hx0 : x ≠ ∅) :
    TARSKI.pair ∅ (x *ᴿ (z -' y)) = (x *ᴿ y) -ᴿ (x *ᴿ z) := by
  have hnot : ¬ (x *ᴿ z ≤ᴿ x *ᴿ y) := fun h => h1 (lm2 hx hz hy h hx0)
  unfold sub; rw [ite_eq_right hnot, lm14 hx hz hy]

/-- `ARYTM_1:28`. -/
theorem th28 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_2.REALplus) (hy : y ∈ ARYTM_2.REALplus) (hz : z ∈ ARYTM_2.REALplus)
    (h1 : y -' z ≠ ∅) (h2 : z ≤ᴿ y) (hx0 : x ≠ ∅) :
    (x *ᴿ z) -ᴿ (x *ᴿ y) = TARSKI.pair ∅ (x *ᴿ (y -' z)) := by
  have hnot : ¬ (y ≤ᴿ z) := fun hyz => h1 (by rw [th4 hy hz hyz h2, lm3 hz])
  exact (th27 hx hz hy hnot hx0).symm

end ARYTM_1
