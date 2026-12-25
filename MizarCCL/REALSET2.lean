/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.MEMBERED
public import MizarCCL.REALSET1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.GROUP_1
public import MizarCCL.VECTSP_1

/-!
# REALSET2 — Properties of Fields

1–1 translation of Mizar's `REALSET2` (`vendor/mml/realset2.miz`,
*Properties of Fields*, by Józef Białas).

Covers:
- Definitions `Def1`–`Def6`: `add_2`, `mult_2`, `dL_Z_2` (the 2-element field `ℤ/2ℤ`),
  `isFieldLike` (`Field-like`), `omf`, `revf` (multiplicative inverse on `NonZero F`).
- All cluster registrations (properties of `dL_Z_2`, `Field → Field-like`,
  and `Field-like + Abelian + distributive + add-associative + right_zeroed + right_complementable → Field`).
- All 26 theorems (`th1`–`th26`).
-/

@[expose] public section

namespace REALSET2

open XBOOLE_0

/-! ## Private Helpers -/

private theorem elem_mem {C x : TarskiSet.{u}} (hC : C ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x C) : x ∈ C :=
  SUBSET_1.isElement_mem (fun h => hC (XBOOLE_0.empty_eq h)) hx

private theorem mem_elem {C x : TarskiSet.{u}} (hx : x ∈ C) :
    SUBSET_1.isElement x C :=
  SUBSET_1.isElement_of hx

private theorem num0_ne_num1 : (CARD_1.num0 : TarskiSet.{u}) ≠ (CARD_1.num1 : TarskiSet.{u}) := by
  intro h
  have h01 : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := by
    rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h01
  exact (XBOOLE_0.empty_iff _).mp h01

private theorem mem_num2_iff (x : TarskiSet.{u}) :
    x ∈ (CARD_1.num2 : TarskiSet.{u}) ↔ x = CARD_1.num0 ∨ x = CARD_1.num1 := by
  rw [CARD_1.th50]; exact TARSKI.def2 CARD_1.num0 CARD_1.num1 x

theorem num0_mem_num2 : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) :=
  (mem_num2_iff _).mpr (Or.inl rfl)

theorem num1_mem_num2 : (CARD_1.num1 : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) :=
  (mem_num2_iff _).mpr (Or.inr rfl)

private theorem num2_nonempty : (CARD_1.num2 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff _).mp (h ▸ num0_mem_num2)

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem dotArrow_dom (x y : TarskiSet.{u}) :
    RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x :=
  (FUNCOP_1.th13 (TARSKI.singleton x) y).1

private theorem dotArrow_isFunction (x y : TarskiSet.{u}) :
    FUNCT_1.isFunction (FUNCOP_1.dotArrow x y) :=
  FUNCOP_1.mapsTo_isFunction (TARSKI.singleton x) y

private theorem dotArrow_apply (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FUNCOP_1.dotArrow x y) x = y :=
  FUNCOP_1.th7 ((TARSKI.def1 x x).mpr rfl)

private theorem pair_ne_left {a b c d : TarskiSet.{u}} (h : a ≠ c) :
    TARSKI.pair a b ≠ TARSKI.pair c d := fun heq => h (XTUPLE_0.th1 heq).1

private theorem pair_ne_right {a b c d : TarskiSet.{u}} (h : b ≠ d) :
    TARSKI.pair a b ≠ TARSKI.pair c d := fun heq => h (XTUPLE_0.th1 heq).2

private theorem not_mem_singleton {a b : TarskiSet.{u}} (h : a ≠ b) :
    a ∉ TARSKI.singleton b := fun hm => h ((TARSKI.def1 b a).mp hm)

/-! ## Binary Operations on `2` and the Field `dL-Z_2` (`Def1`–`Def3`) -/

/-- Mizar `REALSET2:def 1`: `add_2 = ((0,0).-->0) +* ((0,1).-->1) +* ((1,0).-->1) +* ((1,1).-->0)`. -/
noncomputable def add_2 : TarskiSet.{u} :=
  FUNCT_4.override
    (FUNCT_4.override
      (FUNCT_4.override
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) CARD_1.num0)
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) CARD_1.num1))
      (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) CARD_1.num1))
    (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num1) CARD_1.num0)

/-- Mizar `REALSET2:def 2`: `mult_2 = ((0,0).-->0) +* ((0,1).-->0) +* ((1,0).-->0) +* ((1,1).-->1)`. -/
noncomputable def mult_2 : TarskiSet.{u} :=
  FUNCT_4.override
    (FUNCT_4.override
      (FUNCT_4.override
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) CARD_1.num0)
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) CARD_1.num0))
      (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) CARD_1.num0))
    (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num1) CARD_1.num1)

private theorem override4_isFunction (a b c d : TarskiSet.{u}) :
    FUNCT_1.isFunction
      (FUNCT_4.override
        (FUNCT_4.override
          (FUNCT_4.override
            (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) a)
            (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) b))
          (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) c))
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num1) d)) :=
  FUNCT_4.override_isFunction _ _

private theorem override4_dom (a b c d : TarskiSet.{u}) :
    RELAT_1.dom
      (FUNCT_4.override
        (FUNCT_4.override
          (FUNCT_4.override
            (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) a)
            (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) b))
          (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) c))
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num1) d)) =
      ZFMISC_1.product CARD_1.num2 CARD_1.num2 := by
  have h1 := (FUNCT_4.def1
    (FUNCT_4.override
      (FUNCT_4.override
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) a)
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) b))
      (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) c))
    (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num1) d)).2.1
  have h2 := (FUNCT_4.def1
    (FUNCT_4.override
      (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) a)
      (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) b))
    (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) c)).2.1
  have h3 := (FUNCT_4.def1
    (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) a)
    (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) b)).2.1
  rw [h1, h2, h3, dotArrow_dom, dotArrow_dom, dotArrow_dom, dotArrow_dom]
  apply eq_of_sub
  · intro p hp
    rcases (XBOOLE_0.def3 _ _ p).mp hp with hp | hp
    · rcases (XBOOLE_0.def3 _ _ p).mp hp with hp | hp
      · rcases (XBOOLE_0.def3 _ _ p).mp hp with hp | hp
        · rw [(TARSKI.def1 _ p).mp hp]; exact ZFMISC_1.th87.mpr ⟨num0_mem_num2, num0_mem_num2⟩
        · rw [(TARSKI.def1 _ p).mp hp]; exact ZFMISC_1.th87.mpr ⟨num0_mem_num2, num1_mem_num2⟩
      · rw [(TARSKI.def1 _ p).mp hp]; exact ZFMISC_1.th87.mpr ⟨num1_mem_num2, num0_mem_num2⟩
    · rw [(TARSKI.def1 _ p).mp hp]; exact ZFMISC_1.th87.mpr ⟨num1_mem_num2, num1_mem_num2⟩
  · intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    rcases (mem_num2_iff x).mp hx with rfl | rfl <;> rcases (mem_num2_iff y).mp hy with rfl | rfl
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))))))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))))))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))

private theorem override4_eval (a b c d : TarskiSet.{u}) :
    let f := FUNCT_4.override
      (FUNCT_4.override
        (FUNCT_4.override
          (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num0) a)
          (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num0 CARD_1.num1) b))
        (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num0) c))
      (FUNCOP_1.dotArrow (TARSKI.pair CARD_1.num1 CARD_1.num1) d)
    BINOP_1.apply2 f CARD_1.num0 CARD_1.num0 = a ∧
    BINOP_1.apply2 f CARD_1.num0 CARD_1.num1 = b ∧
    BINOP_1.apply2 f CARD_1.num1 CARD_1.num0 = c ∧
    BINOP_1.apply2 f CARD_1.num1 CARD_1.num1 = d := by
  intro f
  have h01 := num0_ne_num1.{u}
  have h10 : (CARD_1.num1 : TarskiSet.{u}) ≠ CARD_1.num0 := fun h => h01 h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BINOP_1.apply2 f
    rw [FUNCT_4.th11 (by rw [dotArrow_dom]; exact not_mem_singleton (pair_ne_left h01)),
        FUNCT_4.th11 (by rw [dotArrow_dom]; exact not_mem_singleton (pair_ne_left h01)),
        FUNCT_4.th11 (by rw [dotArrow_dom]; exact not_mem_singleton (pair_ne_right h01)),
        dotArrow_apply]
  · unfold BINOP_1.apply2 f
    rw [FUNCT_4.th11 (by rw [dotArrow_dom]; exact not_mem_singleton (pair_ne_left h01)),
        FUNCT_4.th11 (by rw [dotArrow_dom]; exact not_mem_singleton (pair_ne_left h01)),
        FUNCT_4.th13 (by rw [dotArrow_dom]; exact (TARSKI.def1 _ _).mpr rfl),
        dotArrow_apply]
  · unfold BINOP_1.apply2 f
    rw [FUNCT_4.th11 (by rw [dotArrow_dom]; exact not_mem_singleton (pair_ne_right h01)),
        FUNCT_4.th13 (by rw [dotArrow_dom]; exact (TARSKI.def1 _ _).mpr rfl),
        dotArrow_apply]
  · unfold BINOP_1.apply2 f
    rw [FUNCT_4.th13 (by rw [dotArrow_dom]; exact (TARSKI.def1 _ _).mpr rfl),
        dotArrow_apply]

theorem add_2_eval :
    BINOP_1.apply2 (add_2.{u}) CARD_1.num0 CARD_1.num0 = CARD_1.num0 ∧
    BINOP_1.apply2 (add_2.{u}) CARD_1.num0 CARD_1.num1 = CARD_1.num1 ∧
    BINOP_1.apply2 (add_2.{u}) CARD_1.num1 CARD_1.num0 = CARD_1.num1 ∧
    BINOP_1.apply2 (add_2.{u}) CARD_1.num1 CARD_1.num1 = CARD_1.num0 :=
  override4_eval CARD_1.num0 CARD_1.num1 CARD_1.num1 CARD_1.num0

theorem mult_2_eval :
    BINOP_1.apply2 (mult_2.{u}) CARD_1.num0 CARD_1.num0 = CARD_1.num0 ∧
    BINOP_1.apply2 (mult_2.{u}) CARD_1.num0 CARD_1.num1 = CARD_1.num0 ∧
    BINOP_1.apply2 (mult_2.{u}) CARD_1.num1 CARD_1.num0 = CARD_1.num0 ∧
    BINOP_1.apply2 (mult_2.{u}) CARD_1.num1 CARD_1.num1 = CARD_1.num1 :=
  override4_eval CARD_1.num0 CARD_1.num0 CARD_1.num0 CARD_1.num1

theorem add_2_isBinOp : BINOP_1.isBinOp (add_2.{u}) CARD_1.num2 := by
  refine FUNCT_2.th3 (override4_isFunction _ _ _ _) (override4_dom _ _ _ _) ?_
  intro p hp
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
  have hev := add_2_eval.{u}
  rcases (mem_num2_iff x).mp hx with rfl | rfl <;> rcases (mem_num2_iff y).mp hy with rfl | rfl
  · change BINOP_1.apply2 add_2 _ _ ∈ _; rw [hev.1]; exact num0_mem_num2
  · change BINOP_1.apply2 add_2 _ _ ∈ _; rw [hev.2.1]; exact num1_mem_num2
  · change BINOP_1.apply2 add_2 _ _ ∈ _; rw [hev.2.2.1]; exact num1_mem_num2
  · change BINOP_1.apply2 add_2 _ _ ∈ _; rw [hev.2.2.2]; exact num0_mem_num2

theorem mult_2_isBinOp : BINOP_1.isBinOp (mult_2.{u}) CARD_1.num2 := by
  refine FUNCT_2.th3 (override4_isFunction _ _ _ _) (override4_dom _ _ _ _) ?_
  intro p hp
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
  have hev := mult_2_eval.{u}
  rcases (mem_num2_iff x).mp hx with rfl | rfl <;> rcases (mem_num2_iff y).mp hy with rfl | rfl
  · change BINOP_1.apply2 mult_2 _ _ ∈ _; rw [hev.1]; exact num0_mem_num2
  · change BINOP_1.apply2 mult_2 _ _ ∈ _; rw [hev.2.1]; exact num0_mem_num2
  · change BINOP_1.apply2 mult_2 _ _ ∈ _; rw [hev.2.2.1]; exact num0_mem_num2
  · change BINOP_1.apply2 mult_2 _ _ ∈ _; rw [hev.2.2.2]; exact num1_mem_num2

/-- Mizar `REALSET2:def 3`: `dL-Z_2 = doubleLoopStr(# 2, add_2, mult_2, In(1,2), In(0,2) #)`. -/
noncomputable def dL_Z_2 : ALGSTR_0.DoubleLoopStr.{u} :=
  { carrier := CARD_1.num2
    ZeroF := CARD_1.num0
    zeroF_elem := SUBSET_1.isElement_of num0_mem_num2
    addF := add_2
    addF_binOp := add_2_isBinOp
    OneF := CARD_1.num1
    oneF_elem := SUBSET_1.isElement_of num1_mem_num2
    multF := mult_2
    multF_binOp := mult_2_isBinOp }

/-- Mizar `REALSET2` registration: `dL-Z_2` is non-empty and non-degenerated. -/
theorem dL_Z_2_nonEmpty_nonDegenerated :
    (dL_Z_2.{u}).carrier ≠ (∅ : TarskiSet.{u}) ∧
    ¬ STRUCT_0.isDegenerated (dL_Z_2.{u}).toZeroOneStr :=
  ⟨num2_nonempty, num0_ne_num1⟩

/-- Mizar `REALSET2` registration: `dL-Z_2` is add-associative and distributive. -/
theorem dL_Z_2_addAssociative_distributive :
    RLVECT_1.isAddAssociative (dL_Z_2.{u}).toAddMagma ∧
    VECTSP_1.isDistributive (dL_Z_2.{u}) := by
  have ha := add_2_eval.{u}
  have hm := mult_2_eval.{u}
  constructor
  · intro x y z hx hy hz
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl <;>
    rcases (mem_num2_iff y).mp (elem_mem num2_nonempty hy) with rfl | rfl <;>
    rcases (mem_num2_iff z).mp (elem_mem num2_nonempty hz) with rfl | rfl <;>
    (change BINOP_1.apply2 add_2 (BINOP_1.apply2 add_2 _ _) _ = BINOP_1.apply2 add_2 _ (BINOP_1.apply2 add_2 _ _);
     simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
  · intro x y z hx hy hz
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl <;>
    rcases (mem_num2_iff y).mp (elem_mem num2_nonempty hy) with rfl | rfl <;>
    rcases (mem_num2_iff z).mp (elem_mem num2_nonempty hz) with rfl | rfl <;>
    exact ⟨by change BINOP_1.apply2 mult_2 _ (BINOP_1.apply2 add_2 _ _) = BINOP_1.apply2 add_2 (BINOP_1.apply2 mult_2 _ _) (BINOP_1.apply2 mult_2 _ _)
              simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2],
           by change BINOP_1.apply2 mult_2 (BINOP_1.apply2 add_2 _ _) _ = BINOP_1.apply2 add_2 (BINOP_1.apply2 mult_2 _ _) (BINOP_1.apply2 mult_2 _ _)
              simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]⟩

/-- Mizar `REALSET2` registration: `the carrier of dL-Z_2` is natural-membered. -/
theorem dL_Z_2_carrier_isNaturalMembered : MEMBERED.isNaturalMembered (dL_Z_2.{u}).carrier := by
  intro x hx
  rcases (mem_num2_iff x).mp hx with rfl | rfl
  · exact ORDINAL1.empty_isNatural
  · exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

/-- Mizar `REALSET2` registration: `dL-Z_2` has an empty element (`0`). -/
theorem dL_Z_2_exists_empty_elem :
    ∃ x, STRUCT_0.isElement x (dL_Z_2.{u}).toOneSorted ∧ x = (∅ : TarskiSet.{u}) :=
  ⟨CARD_1.num0, mem_elem num0_mem_num2, rfl⟩

/-- Mizar `REALSET2` registration: `dL-Z_2` is a Field. -/
theorem dL_Z_2_isField : VECTSP_1.isField (dL_Z_2.{u}) := by
  have ha := add_2_eval.{u}
  have hm := mult_2_eval.{u}
  have hAD := dL_Z_2_addAssociative_distributive.{u}
  refine ⟨num2_nonempty, hAD.1, ?_, ?_, ?_, ?_, ?_, ?_, hAD.2, ?_, num0_ne_num1⟩
  · -- right_zeroed
    intro x hx
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl
    · exact ha.1
    · exact ha.2.2.1
  · -- right_complementable
    intro x hx
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl
    · exact ⟨CARD_1.num0, mem_elem num0_mem_num2, ha.1⟩
    · exact ⟨CARD_1.num1, mem_elem num1_mem_num2, ha.2.2.2⟩
  · -- Abelian
    intro x y hx hy
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl <;>
    rcases (mem_num2_iff y).mp (elem_mem num2_nonempty hy) with rfl | rfl <;>
    (change BINOP_1.apply2 add_2 _ _ = BINOP_1.apply2 add_2 _ _;
     simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
  · -- commutative
    intro x y hx hy
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl <;>
    rcases (mem_num2_iff y).mp (elem_mem num2_nonempty hy) with rfl | rfl <;>
    (change BINOP_1.apply2 mult_2 _ _ = BINOP_1.apply2 mult_2 _ _;
     simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2])
  · -- associative
    intro x y z hx hy hz
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl <;>
    rcases (mem_num2_iff y).mp (elem_mem num2_nonempty hy) with rfl | rfl <;>
    rcases (mem_num2_iff z).mp (elem_mem num2_nonempty hz) with rfl | rfl <;>
    (change BINOP_1.apply2 mult_2 (BINOP_1.apply2 mult_2 _ _) _ = BINOP_1.apply2 mult_2 _ (BINOP_1.apply2 mult_2 _ _);
     simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2])
  · -- well-unital
    intro x hx
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl
    · exact ⟨hm.2.1, hm.2.2.1⟩
    · exact ⟨hm.2.2.2, hm.2.2.2⟩
  · -- almost_left_invertible
    intro x hx hx0
    rcases (mem_num2_iff x).mp (elem_mem num2_nonempty hx) with rfl | rfl
    · exact absurd rfl hx0
    · exact ⟨CARD_1.num1, mem_elem num1_mem_num2, hm.2.2.2⟩

/-! ## `Field-like` Attribute and `omf` (`Def4`–`Def5`) -/

/-- Mizar `REALSET2:def 4`: `L is Field-like`. -/
def isFieldLike (L : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  REALSET1.isDnT L.multF L.ZeroF L.carrier ∧
  ∀ (B P e : TarskiSet.{u}) (_hB : B ≠ (∅ : TarskiSet.{u}))
    (hP : BINOP_1.isBinOp P B) (he : SUBSET_1.isElement e B),
    B = STRUCT_0.NonZero L.toZeroStr →
    e = L.OneF →
    P = REALSET1.restrictBinOp L.multF (STRUCT_0.NonZero L.toZeroStr) →
    VECTSP_1.isAbGroup
      { carrier := B
        addF := P
        addF_binOp := hP
        ZeroF := e
        zeroF_elem := he }

theorem def4 (L : ALGSTR_0.DoubleLoopStr.{u}) :
    isFieldLike L ↔
      REALSET1.isDnT L.multF L.ZeroF L.carrier ∧
      ∀ (B P e : TarskiSet.{u}) (_hB : B ≠ (∅ : TarskiSet.{u}))
        (hP : BINOP_1.isBinOp P B) (he : SUBSET_1.isElement e B),
        B = STRUCT_0.NonZero L.toZeroStr →
        e = L.OneF →
        P = REALSET1.restrictBinOp L.multF (STRUCT_0.NonZero L.toZeroStr) →
        VECTSP_1.isAbGroup
          { carrier := B
            addF := P
            addF_binOp := hP
            ZeroF := e
            zeroF_elem := he } :=
  Iff.rfl

/-- Helper: in a non-degenerated `DoubleLoopStr`, `1.L ∈ NonZero L`, so `NonZero L ≠ ∅`. -/
private theorem one_mem_NonZero {L : ALGSTR_0.DoubleLoopStr.{u}}
    (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hnd : ¬ STRUCT_0.isDegenerated L.toZeroOneStr) :
    L.OneF ∈ STRUCT_0.NonZero L.toZeroStr :=
  (XBOOLE_0.def5 _ _ _).mpr
    ⟨elem_mem hne L.oneF_elem, fun hm => hnd ((TARSKI.def1 _ _).mp hm).symm⟩

private theorem NonZero_nonempty {L : ALGSTR_0.DoubleLoopStr.{u}}
    (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hnd : ¬ STRUCT_0.isDegenerated L.toZeroOneStr) :
    STRUCT_0.NonZero L.toZeroStr ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff _).mp (h ▸ one_mem_NonZero hne hnd)

private theorem NonZero_mem_carrier {L : ALGSTR_0.DoubleLoopStr.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ STRUCT_0.NonZero L.toZeroStr) : x ∈ L.carrier :=
  ((XBOOLE_0.def5 _ _ _).mp hx).1

private theorem NonZero_ne_zero {L : ALGSTR_0.DoubleLoopStr.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ STRUCT_0.NonZero L.toZeroStr) : x ≠ L.ZeroF :=
  fun h => ((XBOOLE_0.def5 _ _ _).mp hx).2 ((TARSKI.def1 _ _).mpr h)

private theorem restrictBinOp_apply2 {L : ALGSTR_0.DoubleLoopStr.{u}}
    {x y : TarskiSet.{u}}
    (hx : x ∈ STRUCT_0.NonZero L.toZeroStr) (hy : y ∈ STRUCT_0.NonZero L.toZeroStr) :
    BINOP_1.apply2 (REALSET1.restrictBinOp L.multF (STRUCT_0.NonZero L.toZeroStr)) x y =
      ALGSTR_0.mul L.toMultMagma x y := by
  have hfun := FUNCT_2.functionOf_isFunction L.multF_binOp
  have hdom : RELAT_1.dom L.multF = ZFMISC_1.product L.carrier L.carrier :=
    L.multF_binOp.2.1 (fun h => (XBOOLE_0.empty_iff _).mp (h ▸ NonZero_mem_carrier hx))
  have hsub : ZFMISC_1.product (STRUCT_0.NonZero L.toZeroStr) (STRUCT_0.NonZero L.toZeroStr) ⊆
      RELAT_1.dom L.multF := by
    rw [hdom]
    exact ZFMISC_1.th96 (fun z hz => NonZero_mem_carrier hz) (fun z hz => NonZero_mem_carrier hz)
  have hp : TARSKI.pair x y ∈ RELAT_1.dom (REALSET1.restrictBinOp L.multF (STRUCT_0.NonZero L.toZeroStr)) := by
    rw [REALSET1.def2, RELAT_1.th62 hsub]
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  exact FUNCT_1.th47 hfun.2 hp

/-- Helper: every `Field` is `Field-like` (Mizar `REALSET2` cluster registration). -/
theorem isField_isFieldLike {L : ALGSTR_0.DoubleLoopStr.{u}} (hL : VECTSP_1.isField L) :
    isFieldLike L := by
  rcases hL with ⟨hne, hadd, hrz, hrc, hab, hcomm, hass, hwu, hdist, hali, hnd⟩
  have hdnt : REALSET1.isDnT L.multF L.ZeroF L.carrier := by
    refine ⟨L.multF_binOp, fun p hp => ?_⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    have hxC : x ∈ L.carrier := ((XBOOLE_0.def5 _ _ _).mp hx).1
    have hyC : y ∈ L.carrier := ((XBOOLE_0.def5 _ _ _).mp hy).1
    have hx0 : x ≠ L.ZeroF := fun h => ((XBOOLE_0.def5 _ _ _).mp hx).2 ((TARSKI.def1 _ _).mpr h)
    have hy0 : y ≠ L.ZeroF := fun h => ((XBOOLE_0.def5 _ _ _).mp hy).2 ((TARSKI.def1 _ _).mpr h)
    have hxyC : ALGSTR_0.mul L.toMultMagma x y ∈ L.carrier :=
      elem_mem hne (ALGSTR_0.mul_isElement L.toMultMagma (mem_elem hxC) (mem_elem hyC))
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨hxyC, fun hm => ?_⟩
    have hxy0 : ALGSTR_0.mul L.toMultMagma x y = L.ZeroF := (TARSKI.def1 _ _).mp hm
    rcases hali x (mem_elem hxC) hx0 with ⟨z, hz, hzx⟩
    have hy1 : y = L.ZeroF := by
      calc y = ALGSTR_0.mul L.toMultMagma L.OneF y := (hwu y (mem_elem hyC)).2.symm
        _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma z x) y := by rw [hzx]; rfl
        _ = ALGSTR_0.mul L.toMultMagma z (ALGSTR_0.mul L.toMultMagma x y) := hass z x y hz (mem_elem hxC) (mem_elem hyC)
        _ = ALGSTR_0.mul L.toMultMagma z L.ZeroF := by rw [hxy0]
        _ = L.ZeroF := VECTSP_1.th6 hadd hrz hrc (VECTSP_1.isDistributive_iff.mp hdist).1 hz
    exact hy0 hy1
  refine ⟨hdnt, fun B P e hB hP he hBeq heeq hPeq => ?_⟩
  subst hBeq; subst heeq; subst hPeq
  refine ⟨?_, hB, ?_, ?_, ?_⟩
  · -- Abelian
    intro x y hx hy
    have hxN := elem_mem hB hx
    have hyN := elem_mem hB hy
    change BINOP_1.apply2 (REALSET1.restrictBinOp L.multF (STRUCT_0.NonZero L.toZeroStr)) x y =
           BINOP_1.apply2 (REALSET1.restrictBinOp L.multF (STRUCT_0.NonZero L.toZeroStr)) y x
    rw [restrictBinOp_apply2 hxN hyN, restrictBinOp_apply2 hyN hxN]
    exact hcomm x y (mem_elem (NonZero_mem_carrier hxN)) (mem_elem (NonZero_mem_carrier hyN))
  · -- add-associative
    intro x y z hx hy hz
    have hxN := elem_mem hB hx
    have hyN := elem_mem hB hy
    have hzN := elem_mem hB hz
    have hxyN : ALGSTR_0.mul L.toMultMagma x y ∈ STRUCT_0.NonZero L.toZeroStr :=
      hdnt.2 (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hxN, hyN⟩)
    have hyzN : ALGSTR_0.mul L.toMultMagma y z ∈ STRUCT_0.NonZero L.toZeroStr :=
      hdnt.2 (TARSKI.pair y z) (ZFMISC_1.th87.mpr ⟨hyN, hzN⟩)
    change BINOP_1.apply2 (REALSET1.restrictBinOp L.multF _)
             (BINOP_1.apply2 (REALSET1.restrictBinOp L.multF _) x y) z =
           BINOP_1.apply2 (REALSET1.restrictBinOp L.multF _) x
             (BINOP_1.apply2 (REALSET1.restrictBinOp L.multF _) y z)
    rw [restrictBinOp_apply2 hxN hyN, restrictBinOp_apply2 hxyN hzN,
        restrictBinOp_apply2 hyN hzN, restrictBinOp_apply2 hxN hyzN]
    exact hass x y z (mem_elem (NonZero_mem_carrier hxN))
      (mem_elem (NonZero_mem_carrier hyN)) (mem_elem (NonZero_mem_carrier hzN))
  · -- right_zeroed
    intro x hx
    have hxN := elem_mem hB hx
    have h1N := one_mem_NonZero hne hnd
    change BINOP_1.apply2 (REALSET1.restrictBinOp L.multF _) x L.OneF = x
    rw [restrictBinOp_apply2 hxN h1N]
    exact (hwu x (mem_elem (NonZero_mem_carrier hxN))).1
  · -- right_complementable
    intro x hx
    have hxN := elem_mem hB hx
    rcases hali x (mem_elem (NonZero_mem_carrier hxN)) (NonZero_ne_zero hxN) with ⟨y, hy, hyx⟩
    have hy0 : y ≠ L.ZeroF := by
      intro hy0
      have h10 : L.ZeroF = L.OneF := by
        calc L.ZeroF = ALGSTR_0.mul L.toMultMagma L.ZeroF x :=
              (VECTSP_1.th7 hadd hrz hrc (VECTSP_1.isDistributive_iff.mp hdist).2 (mem_elem (NonZero_mem_carrier hxN))).symm
          _ = ALGSTR_0.mul L.toMultMagma y x := by rw [hy0]
          _ = L.OneF := hyx
      exact hnd h10
    have hyN : y ∈ STRUCT_0.NonZero L.toZeroStr :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hne hy, fun hm => hy0 ((TARSKI.def1 _ _).mp hm)⟩
    refine ⟨y, mem_elem hyN, ?_⟩
    change BINOP_1.apply2 (REALSET1.restrictBinOp L.multF _) x y = L.OneF
    rw [restrictBinOp_apply2 hxN hyN, hcomm x y (mem_elem (NonZero_mem_carrier hxN)) hy, hyx]; rfl

/-- Mizar `REALSET2` existence registration: a strict Field-like Abelian distributive
add-associative right_zeroed right_complementable non-degenerated `doubleLoopStr` exists. -/
theorem exists_FieldLike_DoubleLoopStr :
    ∃ L : ALGSTR_0.DoubleLoopStr.{u},
      isFieldLike L ∧ VECTSP_1.isField L :=
  ⟨dL_Z_2, isField_isFieldLike dL_Z_2_isField, dL_Z_2_isField⟩

/-- Mizar `REALSET2:def 5`: `omf(F) = the multF of F` (as a `DnT of 0.F, the carrier of F`). -/
def omf (F : ALGSTR_0.DoubleLoopStr.{u}) : TarskiSet.{u} := F.multF

theorem omf_isDnT {F : ALGSTR_0.DoubleLoopStr.{u}} (hFL : isFieldLike F) :
    REALSET1.isDnT (omf F) F.ZeroF F.carrier :=
  hFL.1

/-! ## Helper: the Multiplicative Abelian Group on `NonZero F` -/

/-- Shorthand for the hypotheses of `REALSET2` Theorems 4–7 and 19–21. -/
def isPreField (F : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  F.carrier ≠ (∅ : TarskiSet.{u}) ∧
  ¬ STRUCT_0.isDegenerated F.toZeroOneStr ∧
  isFieldLike F ∧
  RLVECT_1.isAbelian F.toAddMagma ∧
  VECTSP_1.isDistributive F ∧
  RLVECT_1.isAddAssociative F.toAddMagma ∧
  RLVECT_1.isRightZeroed F.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable F.toAddLoopStr

private noncomputable def multAbGroup {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F) :
    ALGSTR_0.AddLoopStr.{u} :=
  { carrier := STRUCT_0.NonZero F.toZeroStr
    addF := REALSET1.restrictBinOp F.multF (STRUCT_0.NonZero F.toZeroStr)
    addF_binOp := REALSET1.th2 hF.2.2.1.1.1
      ⟨fun _ hz => NonZero_mem_carrier hz, hF.2.2.1.1.2⟩
    ZeroF := F.OneF
    zeroF_elem := mem_elem (one_mem_NonZero hF.1 hF.2.1) }

private theorem multAbGroup_isAbGroup {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F) :
    VECTSP_1.isAbGroup (multAbGroup hF) :=
  hF.2.2.1.2 _ _ _ (NonZero_nonempty hF.1 hF.2.1)
    (multAbGroup hF).addF_binOp (multAbGroup hF).zeroF_elem rfl rfl rfl

/-! ## Theorems `Th1`–`Th26` -/

/-- Mizar `REALSET2:1`: for any `Field F`, `the addLoopStr of F is AbGroup`. -/
theorem th1 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) :
    VECTSP_1.isAbGroup F.toAddLoopStr :=
  ⟨hF.2.2.2.2.1, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1⟩

/-- Mizar `REALSET2:2`: `a + 0.F = a ∧ 0.F + a = a`. -/
theorem th2 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a F.toOneSorted) :
    ALGSTR_0.add F.toAddMagma a F.ZeroF = a ∧
    ALGSTR_0.add F.toAddMagma F.ZeroF a = a :=
  ⟨hF.2.2.1 a ha,
   (hF.2.2.2.2.1 F.ZeroF a F.zeroF_elem ha).trans (hF.2.2.1 a ha)⟩

/-- Mizar `REALSET2:3`: in an `AbGroup`, every element has a two-sided additive inverse. -/
theorem th3 {F : ALGSTR_0.AddLoopStr.{u}} (hF : VECTSP_1.isAbGroup F)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a F.toOneSorted) :
    ∃ b, STRUCT_0.isElement b F.toOneSorted ∧
      ALGSTR_0.add F.toAddMagma a b = F.ZeroF ∧
      ALGSTR_0.add F.toAddMagma b a = F.ZeroF := by
  rcases hF.2.2.2.2 a ha with ⟨b, hb, hab⟩
  exact ⟨b, hb, hab, (hF.1 b a hb ha).trans hab⟩

/-- Mizar `REALSET2:4`: associativity of multiplication on `NonZero F`. -/
theorem th4 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a b c : TarskiSet.{u}}
    (ha : a ∈ STRUCT_0.NonZero F.toZeroStr)
    (hb : b ∈ STRUCT_0.NonZero F.toZeroStr)
    (hc : c ∈ STRUCT_0.NonZero F.toZeroStr) :
    ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma a b) c =
      ALGSTR_0.mul F.toMultMagma a (ALGSTR_0.mul F.toMultMagma b c) := by
  have hab : ALGSTR_0.mul F.toMultMagma a b ∈ STRUCT_0.NonZero F.toZeroStr :=
    hF.2.2.1.1.2 (TARSKI.pair a b) (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
  have hbc : ALGSTR_0.mul F.toMultMagma b c ∈ STRUCT_0.NonZero F.toZeroStr :=
    hF.2.2.1.1.2 (TARSKI.pair b c) (ZFMISC_1.th87.mpr ⟨hb, hc⟩)
  have hG := (multAbGroup_isAbGroup hF).2.2.1 a b c (mem_elem ha) (mem_elem hb) (mem_elem hc)
  change BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _)
           (BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) a b) c =
         BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) a
           (BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) b c) at hG
  rwa [restrictBinOp_apply2 ha hb, restrictBinOp_apply2 hab hc,
       restrictBinOp_apply2 hb hc, restrictBinOp_apply2 ha hbc] at hG

/-- Mizar `REALSET2:5`: commutativity of multiplication on `NonZero F`. -/
theorem th5 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a b : TarskiSet.{u}}
    (ha : a ∈ STRUCT_0.NonZero F.toZeroStr)
    (hb : b ∈ STRUCT_0.NonZero F.toZeroStr) :
    ALGSTR_0.mul F.toMultMagma a b = ALGSTR_0.mul F.toMultMagma b a := by
  have hG := (multAbGroup_isAbGroup hF).1 a b (mem_elem ha) (mem_elem hb)
  change BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) a b =
         BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) b a at hG
  rwa [restrictBinOp_apply2 ha hb, restrictBinOp_apply2 hb ha] at hG

/-- Mizar `REALSET2:6`: `a * 1.F = a ∧ 1.F * a = a` for `a ∈ NonZero F`. -/
theorem th6 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a : TarskiSet.{u}} (ha : a ∈ STRUCT_0.NonZero F.toZeroStr) :
    ALGSTR_0.mul F.toMultMagma a F.OneF = a ∧
    ALGSTR_0.mul F.toMultMagma F.OneF a = a := by
  have h1 := one_mem_NonZero hF.1 hF.2.1
  have hG := (multAbGroup_isAbGroup hF).2.2.2.1 a (mem_elem ha)
  change BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) a F.OneF = a at hG
  rw [restrictBinOp_apply2 ha h1] at hG
  exact ⟨hG, (th5 hF h1 ha).trans hG⟩

/-- Mizar `REALSET2:7`: every `a ∈ NonZero F` has a two-sided multiplicative inverse in `NonZero F`. -/
theorem th7 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a : TarskiSet.{u}} (ha : a ∈ STRUCT_0.NonZero F.toZeroStr) :
    ∃ b, b ∈ STRUCT_0.NonZero F.toZeroStr ∧
      ALGSTR_0.mul F.toMultMagma a b = F.OneF ∧
      ALGSTR_0.mul F.toMultMagma b a = F.OneF := by
  rcases th3 (multAbGroup_isAbGroup hF) (mem_elem ha) with ⟨b, hb, hab, hba⟩
  have hbN := elem_mem (NonZero_nonempty hF.1 hF.2.1) hb
  change BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) a b = F.OneF at hab
  change BINOP_1.apply2 (REALSET1.restrictBinOp F.multF _) b a = F.OneF at hba
  rw [restrictBinOp_apply2 ha hbN] at hab
  rw [restrictBinOp_apply2 hbN ha] at hba
  exact ⟨b, hbN, hab, hba⟩

/-- Mizar `REALSET2:8`: `x + y = 0.F → y = (comp F).x`. -/
theorem th8 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted)
    (hy : STRUCT_0.isElement y F.toOneSorted)
    (hxy : ALGSTR_0.add F.toAddMagma x y = F.ZeroF) :
    y = FUNCT_1.apply (VECTSP_1.comp F.toAddLoopStr) x := by
  rw [VECTSP_1.comp_apply hF.1 hx]
  have hneg := RLVECT_1.th5 hF.2.1 hF.2.2.1 hF.2.2.2.1 hx
  have h1 : ALGSTR_0.add F.toAddMagma x y =
      ALGSTR_0.add F.toAddMagma x (ALGSTR_0.neg F.toAddLoopStr x) := by
    rw [hxy, hneg.1]; rfl
  exact RLVECT_1.th8 hF.2.1 hF.2.2.1 hF.2.2.2.1 hx hy (ALGSTR_0.neg_isElement F.toAddLoopStr x) (Or.inl h1)

/-- Mizar `REALSET2:9`: `x = (comp F).((comp F).x)`. -/
theorem th9 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x F.toOneSorted) :
    x = FUNCT_1.apply (VECTSP_1.comp F.toAddLoopStr)
          (FUNCT_1.apply (VECTSP_1.comp F.toAddLoopStr) x) := by
  have hnx : STRUCT_0.isElement (ALGSTR_0.neg F.toAddLoopStr x) F.toOneSorted :=
    ALGSTR_0.neg_isElement F.toAddLoopStr x
  rw [VECTSP_1.comp_apply hF.1 hx, VECTSP_1.comp_apply hF.1 hnx]
  exact (RLVECT_1.th17 hF.2.1 hF.2.2.1 hF.2.2.2.1 hx).symm

/-- Mizar `REALSET2:10`: closure of `addF`, `omf`, and `comp` on `the carrier of F`. -/
theorem th10 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted) :
    STRUCT_0.isElement (BINOP_1.apply2 F.addF a b) F.toOneSorted ∧
    STRUCT_0.isElement (BINOP_1.apply2 (omf F) a b) F.toOneSorted ∧
    STRUCT_0.isElement (FUNCT_1.apply (VECTSP_1.comp F.toAddLoopStr) a) F.toOneSorted :=
  ⟨ALGSTR_0.add_isElement F.toAddMagma ha hb,
   ALGSTR_0.mul_isElement F.toMultMagma ha hb,
   by rw [VECTSP_1.comp_apply hF.1 ha]; exact ALGSTR_0.neg_isElement F.toAddLoopStr a⟩

/-- Mizar `REALSET2:11`: `a * (b - c) = a * b - a * c`. -/
theorem th11 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma a (ALGSTR_0.sub F.toAddLoopStr b c) =
      ALGSTR_0.sub F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma a b) (ALGSTR_0.mul F.toMultMagma a c) :=
  VECTSP_1.th11 hF.2.1 hF.2.2.1 hF.2.2.2.1 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.2.2.2.2.1).1 ha hb hc

/-- Mizar `REALSET2:12`: `(a - b) * c = a * c - b * c`. -/
theorem th12 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma (ALGSTR_0.sub F.toAddLoopStr a b) c =
      ALGSTR_0.sub F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma a c) (ALGSTR_0.mul F.toMultMagma b c) :=
  VECTSP_1.th13 hF.2.1 hF.2.2.1 hF.2.2.2.1 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.2.2.2.2.1).2 ha hb hc

/-- Mizar `REALSET2:13`: `a * 0.F = 0.F`. -/
theorem th13 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma a F.ZeroF = F.ZeroF :=
  VECTSP_1.th6 hF.2.1 hF.2.2.1 hF.2.2.2.1 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.2.2.2.2.1).1 ha

/-- Mizar `REALSET2:14`: `0.F * a = 0.F`. -/
theorem th14 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma F.ZeroF a = F.ZeroF :=
  VECTSP_1.th7 hF.2.1 hF.2.2.1 hF.2.2.2.1 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.2.2.2.2.1).2 ha

/-- Mizar `REALSET2:15`: `-(a * b) = a * (-b)`. -/
theorem th15 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted) :
    ALGSTR_0.neg F.toAddLoopStr (ALGSTR_0.mul F.toMultMagma a b) =
      ALGSTR_0.mul F.toMultMagma a (ALGSTR_0.neg F.toAddLoopStr b) :=
  (VECTSP_1.th8 hF.2.1 hF.2.2.1 hF.2.2.2.1 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.2.2.2.2.1).1 ha hb).symm

/-- Mizar `REALSET2:16`: `1.F * 0.F = 0.F`. -/
theorem th16 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) :
    ALGSTR_0.mul F.toMultMagma F.OneF F.ZeroF = F.ZeroF :=
  th13 hF F.oneF_elem

/-- Mizar `REALSET2:17`: `0.F * 1.F = 0.F`. -/
theorem th17 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) :
    ALGSTR_0.mul F.toMultMagma F.ZeroF F.OneF = F.ZeroF :=
  th14 hF F.oneF_elem

/-- Mizar `REALSET2:18`: `omf(F).(a,b)` is an Element of `the carrier of F`. -/
theorem th18 {F : ALGSTR_0.DoubleLoopStr.{u}} (_hF : VECTSP_1.isField F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted) :
    STRUCT_0.isElement (BINOP_1.apply2 (omf F) a b) F.toOneSorted :=
  ALGSTR_0.mul_isElement F.toMultMagma ha hb

/-- Mizar `REALSET2:19`: associativity of multiplication on all of `F`. -/
theorem th19 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma a b) c =
      ALGSTR_0.mul F.toMultMagma a (ALGSTR_0.mul F.toMultMagma b c) := by
  have hm0r : ∀ x, STRUCT_0.isElement x F.toOneSorted → ALGSTR_0.mul F.toMultMagma x F.ZeroF = F.ZeroF :=
    fun x hx => VECTSP_1.th6 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.1).1 hx
  have hm0l : ∀ x, STRUCT_0.isElement x F.toOneSorted → ALGSTR_0.mul F.toMultMagma F.ZeroF x = F.ZeroF :=
    fun x hx => VECTSP_1.th7 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.1).2 hx
  by_cases ha0 : a = F.ZeroF
  · subst ha0; rw [hm0l b hb, hm0l c hc, hm0l _ (ALGSTR_0.mul_isElement F.toMultMagma hb hc)]
  · by_cases hb0 : b = F.ZeroF
    · subst hb0; rw [hm0r a ha, hm0l c hc, hm0r a ha]
    · by_cases hc0 : c = F.ZeroF
      · subst hc0; rw [hm0r _ (ALGSTR_0.mul_isElement F.toMultMagma ha hb), hm0r b hb, hm0r a ha]
      · exact th4 hF
          ((XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 ha, not_mem_singleton ha0⟩)
          ((XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 hb, not_mem_singleton hb0⟩)
          ((XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 hc, not_mem_singleton hc0⟩)

/-- Mizar `REALSET2:20`: commutativity of multiplication on all of `F`. -/
theorem th20 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma a b = ALGSTR_0.mul F.toMultMagma b a := by
  have hm0r : ∀ x, STRUCT_0.isElement x F.toOneSorted → ALGSTR_0.mul F.toMultMagma x F.ZeroF = F.ZeroF :=
    fun x hx => VECTSP_1.th6 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.1).1 hx
  have hm0l : ∀ x, STRUCT_0.isElement x F.toOneSorted → ALGSTR_0.mul F.toMultMagma F.ZeroF x = F.ZeroF :=
    fun x hx => VECTSP_1.th7 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.1).2 hx
  by_cases ha0 : a = F.ZeroF
  · subst ha0; rw [hm0l b hb, hm0r b hb]
  · by_cases hb0 : b = F.ZeroF
    · subst hb0; rw [hm0r a ha, hm0l a ha]
    · exact th5 hF
        ((XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 ha, not_mem_singleton ha0⟩)
        ((XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 hb, not_mem_singleton hb0⟩)

/-- Mizar `REALSET2:21`: `a * 1.F = a ∧ 1.F * a = a` on all of `F`. -/
theorem th21 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a F.toOneSorted) :
    ALGSTR_0.mul F.toMultMagma a F.OneF = a ∧
    ALGSTR_0.mul F.toMultMagma F.OneF a = a := by
  by_cases ha0 : a = F.ZeroF
  · subst ha0
    exact ⟨VECTSP_1.th7 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.1).2 F.oneF_elem,
           VECTSP_1.th6 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (VECTSP_1.isDistributive_iff.mp hF.2.2.2.2.1).1 F.oneF_elem⟩
  · exact th6 hF ((XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 ha, not_mem_singleton ha0⟩)

/-- Mizar `REALSET2` cluster registration: a Field-like Abelian distributive add-associative
right_zeroed right_complementable non-degenerated `doubleLoopStr` is a `Field`. -/
theorem isPreField_isField {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isPreField F) :
    VECTSP_1.isField F := by
  refine ⟨hF.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2, hF.2.2.2.1,
    fun x y hx hy => th20 hF hx hy,
    fun x y z hx hy hz => th19 hF hx hy hz,
    fun x hx => th21 hF hx,
    hF.2.2.2.2.1, ?_, hF.2.1⟩
  intro x hx hx0
  have hxN : x ∈ STRUCT_0.NonZero F.toZeroStr :=
    (XBOOLE_0.def5 _ _ _).mpr ⟨elem_mem hF.1 hx, not_mem_singleton hx0⟩
  rcases th7 hF hxN with ⟨y, hyN, _, hyx⟩
  exact ⟨y, mem_elem (NonZero_mem_carrier hyN), hyx⟩

/-! ## Multiplicative Inverse Operator `revf` (`Def6`, `Th22`–`Th26`) -/

theorem revf_exists {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) :
    ∃ g, BINOP_1.isUnOp g (STRUCT_0.NonZero F.toZeroStr) ∧
      ∀ x, x ∈ STRUCT_0.NonZero F.toZeroStr →
        BINOP_1.apply2 (omf F) x (FUNCT_1.apply g x) = F.OneF := by
  have hPF : isPreField F :=
    ⟨hF.1, hF.2.2.2.2.2.2.2.2.2.2, isField_isFieldLike hF,
     hF.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hF.2.1, hF.2.2.1, hF.2.2.2.1⟩
  obtain ⟨g, hg, hspec⟩ := FUNCT_2.sch_FuncEx1
    (STRUCT_0.NonZero F.toZeroStr) (STRUCT_0.NonZero F.toZeroStr)
    (fun x y => BINOP_1.apply2 (omf F) x y = F.OneF)
    (fun x hx => by
      rcases th7 hPF hx with ⟨y, hy, hxy, _⟩
      exact ⟨y, hy, hxy⟩)
  exact ⟨g, hg, hspec⟩

/-- Mizar `REALSET2:def 6`: `revf(F)` — multiplicative inverse as a `UnOp of NonZero F`. -/
noncomputable def revf {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) : TarskiSet.{u} :=
  Classical.choose (revf_exists hF)

theorem revf_isUnOp {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) :
    BINOP_1.isUnOp (revf hF) (STRUCT_0.NonZero F.toZeroStr) :=
  (Classical.choose_spec (revf_exists hF)).1

theorem def6 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {x : TarskiSet.{u}} (hx : x ∈ STRUCT_0.NonZero F.toZeroStr) :
    BINOP_1.apply2 (omf F) x (FUNCT_1.apply (revf hF) x) = F.OneF :=
  (Classical.choose_spec (revf_exists hF)).2 x hx

private theorem revf_mem_NonZero {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {x : TarskiSet.{u}} (hx : x ∈ STRUCT_0.NonZero F.toZeroStr) :
    FUNCT_1.apply (revf hF) x ∈ STRUCT_0.NonZero F.toZeroStr := by
  have hne := NonZero_nonempty hF.1 hF.2.2.2.2.2.2.2.2.2.2
  exact FUNCT_2.th5 (revf_isUnOp hF) hne hx

/-- Mizar `REALSET2:22`: `x * y = 1.F → y = revf(F).x` for `x, y ∈ NonZero F`. -/
theorem th22 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {x y : TarskiSet.{u}}
    (hx : x ∈ STRUCT_0.NonZero F.toZeroStr)
    (hy : y ∈ STRUCT_0.NonZero F.toZeroStr)
    (hxy : ALGSTR_0.mul F.toMultMagma x y = F.OneF) :
    y = FUNCT_1.apply (revf hF) x := by
  have hrx := revf_mem_NonZero hF hx
  have hxE := mem_elem (NonZero_mem_carrier hx)
  have hyE := mem_elem (NonZero_mem_carrier hy)
  have hrxE := mem_elem (NonZero_mem_carrier hrx)
  have hcomm := hF.2.2.2.2.2.1
  have hass := hF.2.2.2.2.2.2.1
  have hwu := hF.2.2.2.2.2.2.2.1
  calc y = ALGSTR_0.mul F.toMultMagma F.OneF y := (hwu y hyE).2.symm
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma x (FUNCT_1.apply (revf hF) x)) y := by
        rw [← def6 hF hx]; rfl
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) x) x) y := by
        rw [hcomm x _ hxE hrxE]
    _ = ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) x) (ALGSTR_0.mul F.toMultMagma x y) :=
        hass _ x y hrxE hxE hyE
    _ = ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) x) F.OneF := by rw [hxy]
    _ = FUNCT_1.apply (revf hF) x := (hwu _ hrxE).1

/-- Mizar `REALSET2:23`: `x = revf(F).(revf(F).x)` for `x ∈ NonZero F`. -/
theorem th23 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {x : TarskiSet.{u}} (hx : x ∈ STRUCT_0.NonZero F.toZeroStr) :
    x = FUNCT_1.apply (revf hF) (FUNCT_1.apply (revf hF) x) := by
  have hrx := revf_mem_NonZero hF hx
  have hcomm := hF.2.2.2.2.2.1
  have h1 : ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) x) x = F.OneF := by
    rw [hcomm _ x (mem_elem (NonZero_mem_carrier hrx)) (mem_elem (NonZero_mem_carrier hx))]
    exact def6 hF hx
  exact th22 hF hrx hx h1

/-- Mizar `REALSET2:24`: `omf(F).(a,b)` and `revf(F).a` are in `NonZero F`. -/
theorem th24 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b : TarskiSet.{u}}
    (ha : a ∈ STRUCT_0.NonZero F.toZeroStr)
    (hb : b ∈ STRUCT_0.NonZero F.toZeroStr) :
    BINOP_1.apply2 (omf F) a b ∈ STRUCT_0.NonZero F.toZeroStr ∧
    FUNCT_1.apply (revf hF) a ∈ STRUCT_0.NonZero F.toZeroStr :=
  ⟨(isField_isFieldLike hF).1.2 (TARSKI.pair a b) (ZFMISC_1.th87.mpr ⟨ha, hb⟩),
   revf_mem_NonZero hF ha⟩

/-- Mizar `REALSET2:25`: additive left cancellation `a + b = a + c → b = c`. -/
theorem th25 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b c : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a F.toOneSorted)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted)
    (h : ALGSTR_0.add F.toAddMagma a b = ALGSTR_0.add F.toAddMagma a c) :
    b = c :=
  RLVECT_1.th8 hF.2.1 hF.2.2.1 hF.2.2.2.1 ha hb hc (Or.inl h)

/-- Mizar `REALSET2:26`: multiplicative left cancellation `a * b = a * c → b = c` for `a ∈ NonZero F`. -/
theorem th26 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {a b c : TarskiSet.{u}}
    (ha : a ∈ STRUCT_0.NonZero F.toZeroStr)
    (hb : STRUCT_0.isElement b F.toOneSorted)
    (hc : STRUCT_0.isElement c F.toOneSorted)
    (h : ALGSTR_0.mul F.toMultMagma a b = ALGSTR_0.mul F.toMultMagma a c) :
    b = c := by
  have hra := revf_mem_NonZero hF ha
  have haE := mem_elem (NonZero_mem_carrier ha)
  have hraE := mem_elem (NonZero_mem_carrier hra)
  have hcomm := hF.2.2.2.2.2.1
  have hass := hF.2.2.2.2.2.2.1
  have hwu := hF.2.2.2.2.2.2.2.1
  calc b = ALGSTR_0.mul F.toMultMagma F.OneF b := (hwu b hb).2.symm
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma a (FUNCT_1.apply (revf hF) a)) b := by
        rw [← def6 hF ha]; rfl
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) a) a) b := by
        rw [hcomm a _ haE hraE]
    _ = ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) a) (ALGSTR_0.mul F.toMultMagma a b) :=
        hass _ a b hraE haE hb
    _ = ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) a) (ALGSTR_0.mul F.toMultMagma a c) := by
        rw [h]
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma (FUNCT_1.apply (revf hF) a) a) c :=
        (hass _ a c hraE haE hc).symm
    _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma a (FUNCT_1.apply (revf hF) a)) c := by
        rw [hcomm a _ haE hraE]
    _ = ALGSTR_0.mul F.toMultMagma F.OneF c := by rw [← def6 hF ha]; rfl
    _ = c := (hwu c hc).2

end REALSET2
