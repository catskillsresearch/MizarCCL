module

public import MizarCCL.SETFAM_1
public import MizarCCL.ENUMSET1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL2
public import MizarCCL.CARD_1
public import MizarCCL.WELLORD2

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/classes1.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Tarski's Classes and Ranks

1–1 Lean rendering of Mizar article `CLASSES1`
(`vendor/mml/classes1.miz`, Mizar 7.13.01 / MML 4.181.1147).

Covers:
- Subset-closed and Tarski classes (`def1`–`def5`, `lm1`, `th1`–`th28`);
- Von Neumann cumulative hierarchy `Rank` (`def6`, `lm2`, `th29`–`th47`);
- Epsilon-transitivity and transitive closure (`def7`, `th48`–`th62`);
- Set rank `theRankOf` (`def8`, `th63`–`th74`);
- Choice function existence scheme `sch_NonUniqFuncEx` (`CLASSES1:sch 1`);
- Fiberwise equipotence (`def9`, `lm3`, `th75`–`th83`).

## Axiom discipline for Tarski classes

Following `TARSKI.lean`, `TarskiSet.{u}` stays free of extra Lean axioms
(only `propext`, `Classical.choice`, and `Quot.sound`). Because
`∃ B : TarskiSet.{u}, isTarskiClassOf B X` is Tarski's Axiom of Universes
(independent of ZFC), the theorems about `TarskiClass X` and
`TarskiClassAt X A` (`def4`, `def5`, `lm1`, `th2`–`th28`, `th46`,
`th47`, `th74`) take `hasTarskiClass X` explicitly as a hypothesis.

By contrast, `th62` (`∃ A, isOrdinal A ∧ X ⊆ Rank A`), `theRankOf`
(`def8`), and `th63`–`th73` do **not** need Tarski classes: `th62` is
proved unconditionally by ε-induction (`TARSKI.acc_mem`) and
`ORDINAL2.sup`, matching the exact Mizar statements without extra axioms.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace CLASSES1

/-! ## Local helpers -/

private theorem def10_mp {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem eq_of_mem {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

theorem sep_exists (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ Y : TarskiSet.{u}, ∀ x, x ∈ Y ↔ x ∈ X ∧ P x :=
  XBOOLE_0.sch_separation X P

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    TarskiSet.{u} :=
  Classical.choose (sep_exists X P)

private theorem mem_sep {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    {x : TarskiSet.{u}} : x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (sep_exists X P) x

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}}
    (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hne =>
    h (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => hne ⟨x, hx⟩)

private theorem mem_union_iff {X x : TarskiSet.{u}} :
    x ∈ TARSKI.union X ↔ ∃ Y, x ∈ Y ∧ Y ∈ X :=
  TARSKI.def4 X x

private theorem mem_bool_iff {X Y : TarskiSet.{u}} :
    Y ∈ ZFMISC_1.bool X ↔ Y ⊆ X :=
  ZFMISC_1.def1 X Y

private theorem card_lt_of_subset_not_equip {X W : TarskiSet.{u}}
    (hXW : X ⊆ W) (hne : ¬ TARSKI.are_equipotent X W) :
    CARD_1.card X ∈ CARD_1.card W := by
  have hsub : CARD_1.card X ⊆ CARD_1.card W := CARD_1.th11 hXW
  have hneq : CARD_1.card X ≠ CARD_1.card W := fun heq =>
    hne ((CARD_1.th5 X W).mpr heq)
  exact ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)).1
    (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)) ⟨hsub, hneq⟩

/-! ## Subset-closed and Tarski classes (`Def1`–`Def4`, `Th1`–`Th6`) -/

/-- `CLASSES1:def 1` (`Def1`): `B` is subset-closed. -/
def isSubsetClosed (B : TarskiSet.{u}) : Prop :=
  ∀ X Y, X ∈ B → Y ⊆ X → Y ∈ B

/-- `CLASSES1:def 1` (`Def1`). -/
theorem def1 (B : TarskiSet.{u}) :
    isSubsetClosed B ↔ ∀ X Y, X ∈ B → Y ⊆ X → Y ∈ B :=
  Iff.rfl

/-- `CLASSES1:def 2` (`Def2`): `B` is a Tarski class. -/
def isTarski (B : TarskiSet.{u}) : Prop :=
  isSubsetClosed B ∧
    (∀ X, X ∈ B → ZFMISC_1.bool X ∈ B) ∧
    (∀ X, X ⊆ B → TARSKI.are_equipotent X B ∨ X ∈ B)

/-- `CLASSES1:def 2` (`Def2`). -/
theorem def2 (B : TarskiSet.{u}) :
    isTarski B ↔
      isSubsetClosed B ∧
        (∀ X, X ∈ B → ZFMISC_1.bool X ∈ B) ∧
        (∀ X, X ⊆ B → TARSKI.are_equipotent X B ∨ X ∈ B) :=
  Iff.rfl

/-- `CLASSES1:def 3` (`Def3`): `B` is a Tarski class of `A`. -/
def isTarskiClassOf (B A : TarskiSet.{u}) : Prop :=
  A ∈ B ∧ isTarski B

/-- `CLASSES1:def 3` (`Def3`). -/
theorem def3 (A B : TarskiSet.{u}) :
    isTarskiClassOf B A ↔ A ∈ B ∧ isTarski B :=
  Iff.rfl

/-- Existence of a Tarski class containing `A` (Tarski's Axiom of Universes
for `A`). Passed explicitly to `TarskiClass` theorems so the module stays
free of extra Lean axioms. -/
def hasTarskiClass (A : TarskiSet.{u}) : Prop :=
  ∃ B : TarskiSet.{u}, isTarskiClassOf B A

private theorem tarski_inter {B₁ B₂ : TarskiSet.{u}}
    (h1 : isTarski B₁) (h2 : isTarski B₂) : isTarski (B₁ ∩ B₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hYX
    have ⟨hX1, hX2⟩ := (XBOOLE_0.def4 B₁ B₂ X).mp hX
    exact (XBOOLE_0.def4 B₁ B₂ Y).mpr ⟨h1.1 X Y hX1 hYX, h2.1 X Y hX2 hYX⟩
  · intro X hX
    have ⟨hX1, hX2⟩ := (XBOOLE_0.def4 B₁ B₂ X).mp hX
    exact (XBOOLE_0.def4 B₁ B₂ _).mpr ⟨h1.2.1 X hX1, h2.2.1 X hX2⟩
  · intro X hX
    have hX1 : X ⊆ B₁ := fun x hx => ((XBOOLE_0.def4 B₁ B₂ x).mp (hX x hx)).1
    have hX2 : X ⊆ B₂ := fun x hx => ((XBOOLE_0.def4 B₁ B₂ x).mp (hX x hx)).2
    rcases Classical.em (X ∈ B₁ ∩ B₂) with hin | hnin
    · exact Or.inr hin
    · left
      have hnot : X ∉ B₁ ∨ X ∉ B₂ := by
        refine Classical.byContradiction fun h => ?_
        exact hnin ((XBOOLE_0.def4 B₁ B₂ X).mpr
          ⟨Classical.byContradiction fun h1' => h (Or.inl h1'),
           Classical.byContradiction fun h2' => h (Or.inr h2')⟩)
      rcases hnot with h1n | h2n
      · have heq : TARSKI.are_equipotent X B₁ :=
          (h1.2.2 X hX1).resolve_right h1n
        have hc1 : CARD_1.card X = CARD_1.card B₁ := (CARD_1.th5 _ _).mp heq
        have hcsub1 : CARD_1.card X ⊆ CARD_1.card (B₁ ∩ B₂) := CARD_1.th11 hX
        have hcsub2 : CARD_1.card (B₁ ∩ B₂) ⊆ CARD_1.card B₁ :=
          CARD_1.th11 (fun x hx => ((XBOOLE_0.def4 B₁ B₂ x).mp hx).1)
        have hce : CARD_1.card X = CARD_1.card (B₁ ∩ B₂) :=
          def10_mp hcsub1 (hc1 ▸ hcsub2)
        exact (CARD_1.th5 X (B₁ ∩ B₂)).mpr hce
      · have heq : TARSKI.are_equipotent X B₂ :=
          (h2.2.2 X hX2).resolve_right h2n
        have hc2 : CARD_1.card X = CARD_1.card B₂ := (CARD_1.th5 _ _).mp heq
        have hcsub1 : CARD_1.card X ⊆ CARD_1.card (B₁ ∩ B₂) := CARD_1.th11 hX
        have hcsub2 : CARD_1.card (B₁ ∩ B₂) ⊆ CARD_1.card B₂ :=
          CARD_1.th11 (fun x hx => ((XBOOLE_0.def4 B₁ B₂ x).mp hx).2)
        have hce : CARD_1.card X = CARD_1.card (B₁ ∩ B₂) :=
          def10_mp hcsub1 (hc2 ▸ hcsub2)
        exact (CARD_1.th5 X (B₁ ∩ B₂)).mpr hce

private theorem tarski_meet {S : TarskiSet.{u}}
    (hne : S ≠ (∅ : TarskiSet.{u}))
    (hS : ∀ D, D ∈ S → isTarski D) :
    isTarski (SETFAM_1.meet S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hYX
    rw [SETFAM_1.def1 hne]
    intro D hD
    exact (hS D hD).1 X Y ((SETFAM_1.def1 hne).mp hX D hD) hYX
  · intro X hX
    rw [SETFAM_1.def1 hne]
    intro D hD
    exact (hS D hD).2.1 X ((SETFAM_1.def1 hne).mp hX D hD)
  · intro X hX
    rcases Classical.em (X ∈ SETFAM_1.meet S) with hin | hnin
    · exact Or.inr hin
    · left
      have hnotall : ∃ D, D ∈ S ∧ X ∉ D := by
        refine Classical.byContradiction fun h => ?_
        apply hnin
        rw [SETFAM_1.def1 hne]
        intro D hD
        exact Classical.byContradiction fun hXD => h ⟨D, hD, hXD⟩
      obtain ⟨D, hDS, hXD⟩ := hnotall
      have hXsubD : X ⊆ D := fun x hx =>
        (SETFAM_1.def1 hne).mp (hX x hx) D hDS
      have heq : TARSKI.are_equipotent X D :=
        ((hS D hDS).2.2 X hXsubD).resolve_right hXD
      have hc1 : CARD_1.card X = CARD_1.card D := (CARD_1.th5 _ _).mp heq
      have hcsub1 : CARD_1.card X ⊆ CARD_1.card (SETFAM_1.meet S) := CARD_1.th11 hX
      have hcsub2 : CARD_1.card (SETFAM_1.meet S) ⊆ CARD_1.card D :=
        CARD_1.th11 (fun x hx => (SETFAM_1.def1 hne).mp hx D hDS)
      exact (CARD_1.th5 X (SETFAM_1.meet S)).mpr
        (def10_mp hcsub1 (hc1 ▸ hcsub2))

/-- `CLASSES1:def 4` (`Def4`): the least Tarski class containing `A`
(when `hasTarskiClass A` holds; `∅` otherwise). -/
noncomputable def TarskiClass (A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : hasTarskiClass A then
    let B0 := Classical.choose h
    SETFAM_1.meet (sep (ZFMISC_1.bool B0) (fun D => isTarskiClassOf D A))
  else
    (∅ : TarskiSet.{u})

/-- `CLASSES1:def 4` (`Def4`). -/
theorem def4 {A : TarskiSet.{u}} (hEx : hasTarskiClass A) :
    isTarskiClassOf (TarskiClass A) A ∧
      ∀ D, isTarskiClassOf D A → TarskiClass A ⊆ D := by
  unfold TarskiClass
  rw [dite_eq_left hEx]
  let B0 := Classical.choose hEx
  have hB0 : isTarskiClassOf B0 A := Classical.choose_spec hEx
  let S := sep (ZFMISC_1.bool B0) (fun D => isTarskiClassOf D A)
  have hB0S : B0 ∈ S := mem_sep.mpr ⟨mem_bool_iff.mpr (TARSKI.subset_refl B0), hB0⟩
  have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h =>
    (XBOOLE_0.empty_iff B0).mp (h ▸ hB0S)
  constructor
  · refine ⟨?_, tarski_meet hSne (fun D hD => (mem_sep.mp hD).2.2)⟩
    rw [SETFAM_1.def1 hSne]
    intro D hD
    exact (mem_sep.mp hD).2.1
  · intro D hD
    have hDB0 : isTarskiClassOf (D ∩ B0) A :=
      ⟨(XBOOLE_0.def4 D B0 A).mpr ⟨hD.1, hB0.1⟩, tarski_inter hD.2 hB0.2⟩
    have hDB0S : D ∩ B0 ∈ S :=
      mem_sep.mpr ⟨mem_bool_iff.mpr (fun x hx => ((XBOOLE_0.def4 D B0 x).mp hx).2), hDB0⟩
    intro x hx
    exact ((XBOOLE_0.def4 D B0 x).mp ((SETFAM_1.def1 hSne).mp hx (D ∩ B0) hDB0S)).1

/-- `CLASSES1` registration: `Tarski-Class A` is nonempty. -/
theorem TarskiClass_nonempty {A : TarskiSet.{u}} (hEx : hasTarskiClass A) :
    TarskiClass A ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff A).mp (h ▸ (def4 hEx).1.1)

/-- `CLASSES1:1` (`Th1`): cardinal characterization of Tarski classes. -/
theorem th1 (W : TarskiSet.{u}) :
    isTarski W ↔
      isSubsetClosed W ∧
        (∀ X, X ∈ W → ZFMISC_1.bool X ∈ W) ∧
        (∀ X, X ⊆ W → CARD_1.card X ∈ CARD_1.card W → X ∈ W) := by
  constructor
  · intro hW
    refine ⟨hW.1, hW.2.1, ?_⟩
    intro X hXW hlt
    rcases hW.2.2 X hXW with heq | hin
    · have hce : CARD_1.card X = CARD_1.card W := (CARD_1.th5 _ _).mp heq
      rw [hce] at hlt
      exact (ORDINAL1.not_mem_self _ hlt).elim
    · exact hin
  · rintro ⟨hsc, hbool, hcard⟩
    refine ⟨hsc, hbool, ?_⟩
    intro X hXW
    rcases Classical.em (TARSKI.are_equipotent X W) with heq | hne
    · exact Or.inl heq
    · exact Or.inr (hcard X hXW (card_lt_of_subset_not_equip hXW hne))

/-- `CLASSES1:2` (`Th2`): `X ∈ Tarski-Class X`. -/
theorem th2 {X : TarskiSet.{u}} (hEx : hasTarskiClass X) :
    X ∈ TarskiClass X :=
  (def4 hEx).1.1

/-- `CLASSES1:3` (`Th3`): `Tarski-Class X` is subset-closed. -/
theorem th3 {X Y Z : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ∈ TarskiClass X) (hZY : Z ⊆ Y) : Z ∈ TarskiClass X :=
  (def4 hEx).1.2.1 Y Z hY hZY

/-- `CLASSES1:4` (`Th4`): `Tarski-Class X` is closed under `bool`. -/
theorem th4 {X Y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ∈ TarskiClass X) : ZFMISC_1.bool Y ∈ TarskiClass X :=
  (def4 hEx).1.2.2.1 Y hY

/-- `CLASSES1:5` (`Th5`): subsets of `Tarski-Class X` are equipotent or elements. -/
theorem th5 {X Y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ⊆ TarskiClass X) :
    TARSKI.are_equipotent Y (TarskiClass X) ∨ Y ∈ TarskiClass X :=
  (def4 hEx).1.2.2.2 Y hY

/-- `CLASSES1:6` (`Th6`): small subsets of `Tarski-Class X` belong to it. -/
theorem th6 {X Y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ⊆ TarskiClass X) (hcard : CARD_1.card Y ∈ CARD_1.card (TarskiClass X)) :
    Y ∈ TarskiClass X :=
  ((th1 (TarskiClass X)).mp (def4 hEx).1.2).2.2 Y hY hcard

/-! ## Transfinite hierarchy `Tarski-Class(X, A)` (`Def5`, `Lm1`, `Th7`–`Th28`) -/

/-- Step operator for `TarskiClassAt`. -/
noncomputable def tarskiStep (X : TarskiSet.{u}) (_C S : TarskiSet.{u}) :
    TarskiSet.{u} :=
  sep (TarskiClass X) (fun u =>
    (∃ v, v ∈ S ∧ u ⊆ v) ∨ (∃ v, v ∈ S ∧ u = ZFMISC_1.bool v) ∨
    (u ⊆ S ∧ u ∈ TarskiClass X))

/-- Limit operator for `TarskiClassAt`. -/
noncomputable def tarskiLim (X : TarskiSet.{u}) (_C L : TarskiSet.{u}) :
    TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng L) ∩ TarskiClass X

private theorem mem_tarskiStep {X C S u : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hS : S ⊆ TarskiClass X) :
    u ∈ tarskiStep X C S ↔
      (u ⊆ S ∧ u ∈ TarskiClass X) ∨
      ∃ v, v ∈ S ∧ (u ⊆ v ∨ u = ZFMISC_1.bool v) := by
  unfold tarskiStep
  rw [mem_sep]
  constructor
  · rintro ⟨_, h1 | h2 | h3⟩
    · obtain ⟨v, hv, huv⟩ := h1; exact Or.inr ⟨v, hv, Or.inl huv⟩
    · obtain ⟨v, hv, rfl⟩ := h2; exact Or.inr ⟨v, hv, Or.inr rfl⟩
    · exact Or.inl h3
  · rintro (⟨huS, huT⟩ | ⟨v, hv, huv | rfl⟩)
    · exact ⟨huT, Or.inr (Or.inr ⟨huS, huT⟩)⟩
    · exact ⟨th3 hEx (hS v hv) huv, Or.inl ⟨v, hv, huv⟩⟩
    · exact ⟨th4 hEx (hS v hv), Or.inr (Or.inl ⟨v, hv, rfl⟩)⟩

/-- `CLASSES1:def 5` (`Def5`): transfinite stages `Tarski-Class(X, A)`. -/
noncomputable def TarskiClassAt (X A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isOrdinal A then
    Classical.choose
      (ORDINAL2.sch_TSDef (A := A) (B0 := TARSKI.singleton X) h
        (tarskiStep X) (tarskiLim X)).1
  else
    (∅ : TarskiSet.{u})

/-- `CLASSES1:def 5` (`Def5`). -/
theorem def5 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ORDINAL2.RecWitness A (TarskiClassAt X A) (TARSKI.singleton X)
      (tarskiStep X) (tarskiLim X) := by
  unfold TarskiClassAt
  rw [dite_eq_left hA]
  exact Classical.choose_spec
    (ORDINAL2.sch_TSDef (A := A) (B0 := TARSKI.singleton X) hA
      (tarskiStep X) (tarskiLim X)).1

private theorem TarskiClassAt_char (X : TarskiSet.{u}) :
    ∀ E, ORDINAL1.isOrdinal E → ∀ x,
      x = TarskiClassAt X E ↔
        ORDINAL2.RecWitness E x (TARSKI.singleton X)
          (tarskiStep X) (tarskiLim X) := by
  intro E hE x
  constructor
  · intro hx; rw [hx]; exact def5 hE
  · intro hx
    exact (ORDINAL2.sch_TSDef (A := E) (B0 := TARSKI.singleton X) hE
      (tarskiStep X) (tarskiLim X)).2 x (TarskiClassAt X E) hx (def5 hE)

/-- `CLASSES1:Lm1` (zero case): `Tarski-Class(X, ∅) = {X}`. -/
theorem lm1_zero (X : TarskiSet.{u}) :
    TarskiClassAt X (∅ : TarskiSet.{u}) = TARSKI.singleton X :=
  ORDINAL2.sch_TSResult0 (TarskiClassAt X) (tarskiStep X) (tarskiLim X)
    (TarskiClassAt_char X)

/-- `CLASSES1:Lm1` (successor case). -/
theorem lm1_succ {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    TarskiClassAt X (ORDINAL1.succ A) = tarskiStep X A (TarskiClassAt X A) :=
  ORDINAL2.sch_TSResultS (TarskiClassAt X) (tarskiStep X) (tarskiLim X)
    (TarskiClassAt_char X) A hA

/-- `CLASSES1:Lm1` (limit case). -/
theorem lm1_limit {X A L : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A)
    (hL : ORDINAL1.isTSequence L) (hdom : RELAT_1.dom L = A)
    (hval : ∀ B, ORDINAL1.isOrdinal B → B ∈ A →
      FUNCT_1.apply L B = TarskiClassAt X B) :
    TarskiClassAt X A = TARSKI.union (RELAT_1.rng L) ∩ TarskiClass X :=
  ORDINAL2.sch_TSResultL (TarskiClassAt X) (tarskiStep X) (tarskiLim X)
    (TarskiClassAt_char X) hA hne hlim hL hdom hval

/-- `CLASSES1` redefinition: `Tarski-Class(X, A) ⊆ Tarski-Class X`. -/
theorem TarskiClassAt_subset {X A : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A) :
    TarskiClassAt X A ⊆ TarskiClass X := by
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => TarskiClassAt X E ⊆ TarskiClass X) ?_ A hA
  intro E hE _
  rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
  · rw [lm1_zero]
    intro u hu
    rw [(TARSKI.def1 X u).mp hu]
    exact th2 hEx
  · rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
    · obtain ⟨L, hL, hdom, hval⟩ :=
        ORDINAL2.sch_TSLambda hE (fun B => TarskiClassAt X B)
      rw [lm1_limit hE hne hlim hL hdom hval]
      intro u hu
      exact ((XBOOLE_0.def4 _ _ u).mp hu).2
    · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
      rw [lm1_succ hB]
      intro u hu
      exact (mem_sep.mp hu).1

/-- `CLASSES1:7` (`Th7`): `Tarski-Class(X, ∅) = {X}`. -/
theorem th7 (X : TarskiSet.{u}) :
    TarskiClassAt X (∅ : TarskiSet.{u}) = TARSKI.singleton X :=
  lm1_zero X

/-- `CLASSES1:8` (`Th8`): successor formula for `Tarski-Class(X, succ A)`. -/
theorem th8 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    TarskiClassAt X (ORDINAL1.succ A) = tarskiStep X A (TarskiClassAt X A) :=
  lm1_succ hA

/-- `CLASSES1:13` (`Th13`): membership at a nonzero limit ordinal. -/
theorem th13 {X A x : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal A) :
    x ∈ TarskiClassAt X A ↔
      ∃ B, ORDINAL1.isOrdinal B ∧ B ∈ A ∧ x ∈ TarskiClassAt X B := by
  obtain ⟨L, hL, hdom, hval⟩ :=
    ORDINAL2.sch_TSLambda hA (fun B => TarskiClassAt X B)
  rw [lm1_limit hA hne hlim hL hdom hval]
  rw [XBOOLE_0.def4, mem_union_iff]
  constructor
  · rintro ⟨⟨Y, hxY, hYrng⟩, _⟩
    obtain ⟨B, hBdom, rfl⟩ := (FUNCT_1.def3 hL.1.2).mp hYrng
    rw [hdom] at hBdom
    have hBord := ORDINAL1.th13 hA hBdom
    rw [hval B (ORDINAL1.th13 hA hBdom) hBdom] at hxY
    exact ⟨B, hBord, hBdom, hxY⟩
  · rintro ⟨B, hBord, hBA, hxB⟩
    refine ⟨⟨TarskiClassAt X B, hxB, ?_⟩, TarskiClassAt_subset hEx hBord x hxB⟩
    rw [FUNCT_1.def3 hL.1.2]
    exact ⟨B, hdom.symm ▸ hBA, (hval B (ORDINAL1.th13 hA hBA) hBA).symm⟩

/-- `CLASSES1:9` (`Th9`): set-comprehension form at a nonzero limit ordinal. -/
theorem th9 {X A : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal A) :
    TarskiClassAt X A =
      sep (TarskiClass X) (fun u =>
        ∃ B, ORDINAL1.isOrdinal B ∧ B ∈ A ∧ u ∈ TarskiClassAt X B) := by
  apply eq_of_mem; intro u
  rw [mem_sep, th13 hEx hA hne hlim]
  constructor
  · intro h
    obtain ⟨B, hB, hBA, huB⟩ := h
    exact ⟨TarskiClassAt_subset hEx hB u huB, B, hB, hBA, huB⟩
  · exact And.right

/-- `CLASSES1:10` (`Th10`): membership in `Tarski-Class(X, succ A)`. -/
theorem th10 {X A Y : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A) :
    Y ∈ TarskiClassAt X (ORDINAL1.succ A) ↔
      (Y ⊆ TarskiClassAt X A ∧ Y ∈ TarskiClass X) ∨
      ∃ Z, Z ∈ TarskiClassAt X A ∧ (Y ⊆ Z ∨ Y = ZFMISC_1.bool Z) := by
  rw [lm1_succ hA]
  exact mem_tarskiStep hEx (TarskiClassAt_subset hEx hA)

/-- `CLASSES1:11` (`Th11`): subsets of members enter at `succ A`. -/
theorem th11 {X A Y Z : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hYZ : Y ⊆ Z) (hZ : Z ∈ TarskiClassAt X A) :
    Y ∈ TarskiClassAt X (ORDINAL1.succ A) :=
  (th10 hEx hA).mpr (Or.inr ⟨Z, hZ, Or.inl hYZ⟩)

/-- `CLASSES1:12` (`Th12`): power sets of members enter at `succ A`. -/
theorem th12 {X A Y : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hY : Y ∈ TarskiClassAt X A) :
    ZFMISC_1.bool Y ∈ TarskiClassAt X (ORDINAL1.succ A) :=
  (th10 hEx hA).mpr (Or.inr ⟨Y, hY, Or.inr rfl⟩)

/-- `CLASSES1:14` (`Th14`): limit stages are closed under subsets and `bool`. -/
theorem th14 {X A Y Z : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal A)
    (hY : Y ∈ TarskiClassAt X A) (hZY : Z ⊆ Y ∨ Z = ZFMISC_1.bool Y) :
    Z ∈ TarskiClassAt X A := by
  obtain ⟨B, hB, hBA, hYB⟩ := (th13 hEx hA hne hlim).mp hY
  have hsB : ORDINAL1.succ B ∈ A := (ORDINAL1.th28 hA).mp hlim B hBA
  refine (th13 hEx hA hne hlim).mpr ⟨ORDINAL1.succ B, ORDINAL1.th17 hB, hsB, ?_⟩
  rcases hZY with hsub | rfl
  · exact th11 hEx hB hsub hYB
  · exact th12 hEx hB hYB

/-- `CLASSES1:15` (`Th15`): `Tarski-Class(X, A) ⊆ Tarski-Class(X, succ A)`. -/
theorem th15 {X A : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A) :
    TarskiClassAt X A ⊆ TarskiClassAt X (ORDINAL1.succ A) := fun Y hY =>
  th11 hEx hA (TARSKI.subset_refl Y) hY

/-- `CLASSES1:16` (`Th16`): monotonicity of `Tarski-Class(X, A)` in `A`. -/
theorem th16 {X A B : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hB : ORDINAL1.isOrdinal B) (hAB : A ⊆ B) :
    TarskiClassAt X A ⊆ TarskiClassAt X B := by
  revert hAB
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => A ⊆ E → TarskiClassAt X A ⊆ TarskiClassAt X E) ?_ B hB
  intro E hE ih hAE
  rcases Classical.em (A = E) with rfl | hne
  · exact TARSKI.subset_refl _
  · have hAinE : A ∈ E :=
      ORDINAL1.th11 hA.1 hE ⟨hAE, hne⟩
    have hEne : E ≠ (∅ : TarskiSet.{u}) := fun h =>
      (XBOOLE_0.empty_iff A).mp (h ▸ hAinE)
    rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
    · intro x hx
      exact (th13 hEx hE hEne hlim).mpr ⟨A, hA, hAinE, hx⟩
    · obtain ⟨C, hC, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
      have hAC : A ⊆ C := (ORDINAL1.th22 hA hC).mp hAinE
      exact XBOOLE_1.th1 (ih C (ORDINAL1.th6 C) hAC) (th15 hEx hC)

/-- `CLASSES1:17` (`Th17`): `Tarski-Class(X, A)` stabilizes at some ordinal `A`. -/
theorem th17 {X : TarskiSet.{u}} (hEx : hasTarskiClass X) :
    ∃ A, ORDINAL1.isOrdinal A ∧
      TarskiClassAt X A = TarskiClassAt X (ORDINAL1.succ A) := by
  refine Classical.byContradiction fun hno => ?_
  have hstrict : ∀ A, ORDINAL1.isOrdinal A →
      ∃ y, y ∈ TarskiClassAt X (ORDINAL1.succ A) ∧ y ∉ TarskiClassAt X A := by
    intro A hA
    have hne : TarskiClassAt X A ≠ TarskiClassAt X (ORDINAL1.succ A) := fun heq =>
      hno ⟨A, hA, heq⟩
    have hsub := th15 hEx hA
    have hnot : ¬ TarskiClassAt X (ORDINAL1.succ A) ⊆ TarskiClassAt X A := fun h =>
      hne (def10_mp hsub h)
    refine Classical.byContradiction fun hall => ?_
    apply hnot; intro y hy
    exact Classical.byContradiction fun hny => hall ⟨y, hy, hny⟩
  -- Injection from nextcard (TarskiClass X) into TarskiClass X: contradiction!
  let K := CARD_1.nextcard (TarskiClass X)
  have hKcard : CARD_1.isCardinal K := CARD_1.nextcard_isCardinal (TarskiClass X)
  have hKord : ORDINAL1.isOrdinal K := CARD_1.cardinal_isOrdinal hKcard
  let pick : TarskiSet.{u} → TarskiSet.{u} := fun A =>
    if h : ORDINAL1.isOrdinal A then Classical.choose (hstrict A h)
    else (∅ : TarskiSet.{u})
  have hpick_spec : ∀ A, ORDINAL1.isOrdinal A →
      pick A ∈ TarskiClassAt X (ORDINAL1.succ A) ∧
      pick A ∉ TarskiClassAt X A := by
    intro A hA
    simp only [pick, dite_eq_left hA]
    exact Classical.choose_spec (hstrict A hA)
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda K pick
  have hinj : FUNCT_1.isOneToOne f := by
    rw [FUNCT_1.def4 f]
    intro a b ha hb heq
    rw [hdom] at ha hb
    have haO := ORDINAL1.th13 hKord ha
    have hbO := ORDINAL1.th13 hKord hb
    rw [happ a ha, happ b hb] at heq
    rcases ORDINAL1.th14 haO hbO with hab | rfl | hba
    · have hsub : ORDINAL1.succ a ⊆ b := (ORDINAL1.th21 haO hbO).mp hab
      have hmem : pick a ∈ TarskiClassAt X b :=
        th16 hEx (ORDINAL1.th17 haO) hbO hsub _ (hpick_spec a haO).1
      rw [heq] at hmem
      exact ((hpick_spec b hbO).2 hmem).elim
    · rfl
    · have hsub : ORDINAL1.succ b ⊆ a := (ORDINAL1.th21 hbO haO).mp hba
      have hmem : pick b ∈ TarskiClassAt X a :=
        th16 hEx (ORDINAL1.th17 hbO) haO hsub _ (hpick_spec b hbO).1
      rw [← heq] at hmem
      exact ((hpick_spec a haO).2 hmem).elim
  have hrng : RELAT_1.rng f ⊆ TarskiClass X := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [hdom] at ha
    have haO := ORDINAL1.th13 hKord ha
    rw [happ a ha]
    exact TarskiClassAt_subset hEx (ORDINAL1.th17 haO) _ (hpick_spec a haO).1
  have heqK : TARSKI.are_equipotent K (RELAT_1.rng f) :=
    (WELLORD2.are_equipotent_fun K (RELAT_1.rng f)).mpr ⟨f, hf, hinj, hdom, rfl⟩
  have hcK : K ⊆ CARD_1.card (TarskiClass X) := by
    have h1 : CARD_1.card K = CARD_1.card (RELAT_1.rng f) := (CARD_1.th5 _ _).mp heqK
    have h2 : CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (TarskiClass X) := CARD_1.th11 hrng
    rw [CARD_1.card_of_cardinal hKcard] at h1
    exact h1 ▸ h2
  have hlt : CARD_1.card (TarskiClass X) ∈ K := (CARD_1.def3 (TarskiClass X)).1
  exact ORDINAL1.not_mem_self _ (hcK _ hlt)

/-- `CLASSES1:18` (`Th18`): a fixed stage equals `Tarski-Class X`. -/
theorem th18 {X A : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hA : ORDINAL1.isOrdinal A)
    (hfix : TarskiClassAt X A = TarskiClassAt X (ORDINAL1.succ A)) :
    TarskiClassAt X A = TarskiClass X := by
  have hsub := TarskiClassAt_subset hEx hA
  apply def10_mp hsub
  apply (def4 hEx).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : X ∈ TarskiClassAt X (∅ : TarskiSet.{u}) := by
      rw [lm1_zero]; exact (TARSKI.def1 X X).mpr rfl
    exact th16 hEx ORDINAL1.empty_isOrdinal hA XBOOLE_1.th2 X h0
  · intro Y Z hY hZY
    rw [hfix]
    exact th11 hEx hA hZY hY
  · intro Y hY
    rw [hfix]
    exact th12 hEx hA hY
  · intro Y hY
    rcases Classical.em (Y ∈ TarskiClass X) with hin | hnin
    · right; rw [hfix]; exact (th10 hEx hA).mpr (Or.inl ⟨hY, hin⟩)
    · left
      have hYT : Y ⊆ TarskiClass X := XBOOLE_1.th1 hY hsub
      have heq : TARSKI.are_equipotent Y (TarskiClass X) :=
        (th5 hEx hYT).resolve_right hnin
      have hc1 : CARD_1.card Y = CARD_1.card (TarskiClass X) := (CARD_1.th5 _ _).mp heq
      have hc2 : CARD_1.card Y ⊆ CARD_1.card (TarskiClassAt X A) := CARD_1.th11 hY
      have hc3 : CARD_1.card (TarskiClassAt X A) ⊆ CARD_1.card (TarskiClass X) :=
        CARD_1.th11 hsub
      exact (CARD_1.th5 Y (TarskiClassAt X A)).mpr
        (def10_mp hc2 (hc1 ▸ hc3))

/-- `CLASSES1:19` (`Th19`): `Tarski-Class X = Tarski-Class(X, A)` for some ordinal `A`. -/
theorem th19 {X : TarskiSet.{u}} (hEx : hasTarskiClass X) :
    ∃ A, ORDINAL1.isOrdinal A ∧ TarskiClassAt X A = TarskiClass X := by
  obtain ⟨A, hA, hfix⟩ := th17 hEx
  exact ⟨A, hA, th18 hEx hA hfix⟩

/-- `CLASSES1:20` (`Th20`): least ordinal `A` with `Tarski-Class(X, A) = Tarski-Class X`. -/
theorem th20 {X : TarskiSet.{u}} (hEx : hasTarskiClass X) :
    ∃ A, ORDINAL1.isOrdinal A ∧ TarskiClassAt X A = TarskiClass X ∧
      ∀ B, ORDINAL1.isOrdinal B → B ∈ A → TarskiClassAt X B ≠ TarskiClass X := by
  obtain ⟨A, hA, hEq, hmin⟩ :=
    ORDINAL1.sch_OrdinalMin (fun E => TarskiClassAt X E = TarskiClass X) (th19 hEx)
  refine ⟨A, hA, hEq, fun B hB hBA heq => ?_⟩
  exact ORDINAL1.not_mem_self B ((hmin B hB heq) B hBA)

/-- `CLASSES1:21` (`Th21`): every element `Y ≠ X` of `Tarski-Class X` first appears
at a successor stage. -/
theorem th21 {X Y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hYX : Y ≠ X) (hY : Y ∈ TarskiClass X) :
    ∃ A, ORDINAL1.isOrdinal A ∧
      Y ∉ TarskiClassAt X A ∧ Y ∈ TarskiClassAt X (ORDINAL1.succ A) := by
  have hex : ∃ E, ORDINAL1.isOrdinal E ∧ Y ∈ TarskiClassAt X E := by
    obtain ⟨A, hA, hEq⟩ := th19 hEx
    exact ⟨A, hA, hEq.symm ▸ hY⟩
  obtain ⟨E, hE, hYE, hmin⟩ :=
    ORDINAL1.sch_OrdinalMin (fun E => Y ∈ TarskiClassAt X E) hex
  have hEne : E ≠ (∅ : TarskiSet.{u}) := by
    intro h0; subst h0
    rw [lm1_zero, TARSKI.def1] at hYE
    exact hYX hYE
  have hnlim : ¬ ORDINAL1.isLimitOrdinal E := by
    intro hlim
    obtain ⟨B, hB, hBE, hYB⟩ := (th13 hEx hE hEne hlim).mp hYE
    exact ORDINAL1.not_mem_self B ((hmin B hB hYB) B hBE)
  obtain ⟨A, hA, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
  refine ⟨A, hA, ?_, hYE⟩
  intro hYA
  exact ORDINAL1.not_mem_self A ((hmin A hA hYA) A (ORDINAL1.th6 A))

/-- `CLASSES1:22` (`Th22`): if `X` is ε-transitive, then `Tarski-Class(X, A)` is
ε-transitive for every nonzero ordinal `A`. -/
theorem th22 {X A : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hX : ORDINAL1.isEpsilonTransitive X)
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u})) :
    ORDINAL1.isEpsilonTransitive (TarskiClassAt X A) := by
  revert hne
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => E ≠ (∅ : TarskiSet.{u}) →
      ORDINAL1.isEpsilonTransitive (TarskiClassAt X E)) ?_ A hA
  intro E hE ih hEne
  rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
  · intro Y hY Z hZY
    obtain ⟨B, hB, hBE, hYB⟩ := (th13 hEx hE hEne hlim).mp hY
    have hsB : ORDINAL1.succ B ∈ E := (ORDINAL1.th28 hE).mp hlim B hBE
    have htr := ih (ORDINAL1.succ B) hsB (fun h0 =>
      (XBOOLE_0.empty_iff B).mp (Eq.subst (motive := fun s => B ∈ s) h0 (ORDINAL1.th6 B)))
    have hYsB : Y ∈ TarskiClassAt X (ORDINAL1.succ B) := th15 hEx hB Y hYB
    exact (th13 hEx hE hEne hlim).mpr
      ⟨ORDINAL1.succ B, ORDINAL1.th17 hB, hsB, htr Y hYsB Z hZY⟩
  · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
    intro Y hY Z hZY
    rcases (th10 hEx hB).mp hY with ⟨hYB, _⟩ | ⟨W, hWB, hYW | rfl⟩
    · exact th15 hEx hB Z (hYB Z hZY)
    · have hZW : Z ∈ W := hYW Z hZY
      rcases Classical.em (B = (∅ : TarskiSet.{u})) with rfl | hBne
      · rw [lm1_zero, TARSKI.def1] at hWB
        rw [hWB] at hZW
        have hZX : Z ⊆ X := hX Z hZW
        exact th11 hEx ORDINAL1.empty_isOrdinal hZX
          (by rw [lm1_zero]; exact (TARSKI.def1 X X).mpr rfl)
      · exact th15 hEx hB Z (ih B (ORDINAL1.th6 B) hBne W hWB Z hZW)
    · exact th11 hEx hB (mem_bool_iff.mp hZY) hWB

/-- `CLASSES1:23` (`Th23`): if `X` is ε-transitive, so is `Tarski-Class X`. -/
theorem th23 {X : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hX : ORDINAL1.isEpsilonTransitive X) :
    ORDINAL1.isEpsilonTransitive (TarskiClass X) := by
  obtain ⟨A, hA, hEq⟩ := th19 hEx
  have h1 : TarskiClassAt X (ORDINAL1.succ A) = TarskiClass X :=
    def10_mp (TarskiClassAt_subset hEx (ORDINAL1.th17 hA))
      (hEq ▸ th15 hEx hA)
  rw [← h1]
  exact th22 hEx hX (ORDINAL1.th17 hA) (fun h0 =>
    (XBOOLE_0.empty_iff A).mp (h0 ▸ ORDINAL1.th6 A))

/-- `CLASSES1:24` (`Th24`): `Y ∈ Tarski-Class X → card Y ∈ card (Tarski-Class X)`. -/
theorem th24 {X Y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ∈ TarskiClass X) :
    CARD_1.card Y ∈ CARD_1.card (TarskiClass X) := by
  have hbool : ZFMISC_1.bool Y ∈ TarskiClass X := th4 hEx hY
  have hsub : ZFMISC_1.bool Y ⊆ TarskiClass X := fun Z hZ =>
    th3 hEx hY (mem_bool_iff.mp hZ)
  have hlt1 : CARD_1.card Y ∈ CARD_1.card (ZFMISC_1.bool Y) := CARD_1.th14 Y
  have hle2 : CARD_1.card (ZFMISC_1.bool Y) ⊆ CARD_1.card (TarskiClass X) :=
    CARD_1.th11 hsub
  exact hle2 _ hlt1

/-- `CLASSES1:25` (`Th25`): no element of `Tarski-Class X` is equipotent to it. -/
theorem th25 {X Y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ∈ TarskiClass X) :
    ¬ TARSKI.are_equipotent Y (TarskiClass X) := by
  intro heq
  have hlt := th24 hEx hY
  rw [(CARD_1.th5 _ _).mp heq] at hlt
  exact ORDINAL1.not_mem_self _ hlt

private theorem card_singleton_le_bool {x X : TarskiSet.{u}}
    (hEx : hasTarskiClass X) (hx : x ∈ TarskiClass X) :
    CARD_1.card (TARSKI.singleton x) ∈ CARD_1.card (TarskiClass X) := by
  have hlt0 : CARD_1.card (∅ : TarskiSet.{u}) ∈ CARD_1.card (TarskiClass X) := by
    have he : (∅ : TarskiSet.{u}) ∈ TarskiClass X := th3 hEx hx XBOOLE_1.th2
    exact th24 hEx he
  have hbool0 : ZFMISC_1.bool (∅ : TarskiSet.{u}) ∈ TarskiClass X :=
    th4 hEx (th3 hEx hx XBOOLE_1.th2)
  have h1 : CARD_1.card (TARSKI.singleton x) = CARD_1.card (ZFMISC_1.bool (∅ : TarskiSet.{u})) := by
    rw [ZFMISC_1.th1]
    exact (CARD_1.th5 _ _).mp ((CARD_1.th28 (TARSKI.singleton x) (∅ : TarskiSet.{u})).mpr ⟨x, rfl⟩)
  rw [h1]
  exact th24 hEx hbool0

/-- `CLASSES1:26` (`Th26`): `Tarski-Class X` is closed under singletons and pairs. -/
theorem th26 {X x y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hx : x ∈ TarskiClass X) (hy : y ∈ TarskiClass X) :
    TARSKI.singleton x ∈ TarskiClass X ∧ TARSKI.upair x y ∈ TarskiClass X := by
  have hsx : TARSKI.singleton x ∈ TarskiClass X := by
    refine th6 hEx (fun z hz => (TARSKI.def1 x z).mp hz ▸ hx) ?_
    exact card_singleton_le_bool hEx hx
  refine ⟨hsx, ?_⟩
  rcases Classical.em (x = y) with rfl | hne
  · rw [ENUMSET1.th29]; exact hsx
  · have hb1 : ZFMISC_1.bool (ZFMISC_1.bool (∅ : TarskiSet.{u})) ∈ TarskiClass X :=
      th4 hEx (th4 hEx (th3 hEx hx XBOOLE_1.th2))
    have hsub : TARSKI.upair x y ⊆ TarskiClass X := fun z hz => by
      rcases (TARSKI.def2 x y z).mp hz with rfl | rfl <;> assumption
    refine th6 hEx hsub ?_
    have heq : TARSKI.are_equipotent (TARSKI.upair x y)
        (ZFMISC_1.bool (ZFMISC_1.bool (∅ : TarskiSet.{u}))) := by
      have hbb : ZFMISC_1.bool (ZFMISC_1.bool (∅ : TarskiSet.{u})) =
          TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) := by
        rw [ZFMISC_1.th1, ZFMISC_1.th24]
      rw [hbb, WELLORD2.are_equipotent_fun]
      have hne0 : (∅ : TarskiSet.{u}) ≠ TARSKI.singleton (∅ : TarskiSet.{u}) := fun h =>
        (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp
          (Eq.subst (motive := fun s => (∅ : TarskiSet.{u}) ∈ s) h.symm
            ((TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl))
      obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda (TARSKI.upair x y)
        (fun a => if a = x then (∅ : TarskiSet.{u}) else TARSKI.singleton (∅ : TarskiSet.{u}))
      refine ⟨f, hf, ?_, hdom, ?_⟩
      · rw [FUNCT_1.def4 f]
        intro a b ha hb heq
        rw [hdom] at ha hb
        rw [happ a ha, happ b hb] at heq
        rcases (TARSKI.def2 x y a).mp ha with hax | hay <;>
        rcases (TARSKI.def2 x y b).mp hb with hbx | hby
        · exact hax.trans hbx.symm
        · rw [ite_eq_left hax, ite_eq_right (fun h => hne (h.symm.trans hby))] at heq; exact (hne0 heq).elim
        · rw [ite_eq_right (fun h => hne (h.symm.trans hay)), ite_eq_left hbx] at heq; exact (hne0 heq.symm).elim
        · exact hay.trans hby.symm
      · apply eq_of_mem; intro z
        rw [FUNCT_1.def3 hf.2, TARSKI.def2]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [hdom] at ha; rw [happ a ha]
          rcases (TARSKI.def2 x y a).mp ha with rfl | rfl
          · exact Or.inl (ite_eq_left rfl)
          · exact Or.inr (ite_eq_right (Ne.symm hne))
        · rintro (rfl | rfl)
          · refine ⟨x, hdom.symm ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl), ?_⟩
            rw [happ x ((TARSKI.def2 x y x).mpr (Or.inl rfl)), ite_eq_left rfl]
          · refine ⟨y, hdom.symm ▸ (TARSKI.def2 x y y).mpr (Or.inr rfl), ?_⟩
            rw [happ y ((TARSKI.def2 x y y).mpr (Or.inr rfl)), ite_eq_right (Ne.symm hne)]
    rw [(CARD_1.th5 _ _).mp heq]
    exact th24 hEx hb1

/-- `CLASSES1:27` (`Th27`): `Tarski-Class X` is closed under ordered pairs. -/
theorem th27 {X x y : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hx : x ∈ TarskiClass X) (hy : y ∈ TarskiClass X) :
    TARSKI.pair x y ∈ TarskiClass X := by
  have h1 := (th26 hEx hx hy).1
  have h2 := (th26 hEx hx hy).2
  rw [TARSKI.pair_eq]
  exact (th26 hEx h2 h1).2

/-- `CLASSES1:28` (`Th28`): Cartesian product of subsets of `Tarski-Class X`. -/
theorem th28 {X Y Z : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hY : Y ⊆ TarskiClass X) (hZ : Z ⊆ TarskiClass X) :
    ZFMISC_1.product Y Z ⊆ TarskiClass X := by
  intro p hp
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 Y Z p).mp hp
  exact th27 hEx (hY x hx) (hZ y hy)

/-! ## Cumulative hierarchy `Rank` (`Def6`, `Lm2`, `Th29`–`Th47`) -/

/-- `CLASSES1:def 6` (`Def6`): von Neumann cumulative hierarchy `Rank A`. -/
noncomputable def Rank (A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isOrdinal A then
    Classical.choose
      (ORDINAL2.sch_TSDef (A := A) (B0 := (∅ : TarskiSet.{u})) h
        (fun _ S => ZFMISC_1.bool S)
        (fun _ L => TARSKI.union (RELAT_1.rng L))).1
  else
    (∅ : TarskiSet.{u})

/-- `CLASSES1:def 6` (`Def6`). -/
theorem def6 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ORDINAL2.RecWitness A (Rank A) (∅ : TarskiSet.{u})
      (fun _ S => ZFMISC_1.bool S)
      (fun _ L => TARSKI.union (RELAT_1.rng L)) := by
  unfold Rank
  rw [dite_eq_left hA]
  exact Classical.choose_spec
    (ORDINAL2.sch_TSDef (A := A) (B0 := (∅ : TarskiSet.{u})) hA
      (fun _ S => ZFMISC_1.bool S)
      (fun _ L => TARSKI.union (RELAT_1.rng L))).1

private theorem Rank_char :
    ∀ E, ORDINAL1.isOrdinal E → ∀ x,
      x = Rank E ↔
        ORDINAL2.RecWitness E x (∅ : TarskiSet.{u})
          (fun _ S => ZFMISC_1.bool S)
          (fun _ L => TARSKI.union (RELAT_1.rng L)) := by
  intro E hE x
  constructor
  · intro hx; rw [hx]; exact def6 hE
  · intro hx
    exact (ORDINAL2.sch_TSDef (A := E) (B0 := (∅ : TarskiSet.{u})) hE
      (fun _ S => ZFMISC_1.bool S)
      (fun _ L => TARSKI.union (RELAT_1.rng L))).2 x (Rank E) hx (def6 hE)

/-- `CLASSES1:Lm2` (zero case): `Rank ∅ = ∅`. -/
theorem lm2_zero : Rank (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  ORDINAL2.sch_TSResult0 Rank
    (fun _ S => ZFMISC_1.bool S) (fun _ L => TARSKI.union (RELAT_1.rng L)) Rank_char

/-- `CLASSES1:Lm2` (successor case): `Rank (succ A) = bool (Rank A)`. -/
theorem lm2_succ {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    Rank (ORDINAL1.succ A) = ZFMISC_1.bool (Rank A) :=
  ORDINAL2.sch_TSResultS Rank
    (fun _ S => ZFMISC_1.bool S) (fun _ L => TARSKI.union (RELAT_1.rng L)) Rank_char A hA

/-- `CLASSES1:Lm2` (limit case). -/
theorem lm2_limit {A L : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A)
    (hL : ORDINAL1.isTSequence L) (hdom : RELAT_1.dom L = A)
    (hval : ∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply L B = Rank B) :
    Rank A = TARSKI.union (RELAT_1.rng L) :=
  ORDINAL2.sch_TSResultL Rank
    (fun _ S => ZFMISC_1.bool S) (fun _ L => TARSKI.union (RELAT_1.rng L))
    Rank_char hA hne hlim hL hdom hval

/-- `CLASSES1:29` (`Th29`): `Rank ∅ = ∅`. -/
theorem th29 : Rank (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := lm2_zero

/-- `CLASSES1:30` (`Th30`): `Rank (succ A) = bool (Rank A)`. -/
theorem th30 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    Rank (ORDINAL1.succ A) = ZFMISC_1.bool (Rank A) := lm2_succ hA

/-- `CLASSES1:31` (`Th31`): membership in `Rank A` at a nonzero limit ordinal. -/
theorem th31 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal A)
    (x : TarskiSet.{u}) :
    x ∈ Rank A ↔ ∃ B, ORDINAL1.isOrdinal B ∧ B ∈ A ∧ x ∈ Rank B := by
  obtain ⟨L, hL, hdom, hval⟩ := ORDINAL2.sch_TSLambda hA Rank
  rw [lm2_limit hA hne hlim hL hdom hval, mem_union_iff]
  constructor
  · rintro ⟨Y, hxY, hYrng⟩
    obtain ⟨B, hBdom, rfl⟩ := (FUNCT_1.def3 hL.1.2).mp hYrng
    rw [hdom] at hBdom
    rw [hval B (ORDINAL1.th13 hA hBdom) hBdom] at hxY
    exact ⟨B, ORDINAL1.th13 hA hBdom, hBdom, hxY⟩
  · rintro ⟨B, hB, hBA, hxB⟩
    refine ⟨Rank B, hxB, ?_⟩
    rw [FUNCT_1.def3 hL.1.2]
    exact ⟨B, hdom.symm ▸ hBA, (hval B hB hBA).symm⟩

/-- `CLASSES1:32` (`Th32`): `X ⊆ Rank A ↔ X ∈ Rank (succ A)`. -/
theorem th32 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    X ⊆ Rank A ↔ X ∈ Rank (ORDINAL1.succ A) := by
  rw [th30 hA, mem_bool_iff]

/-- `CLASSES1` registration: `Rank A` is ε-transitive. -/
theorem Rank_isEpsilonTransitive {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ORDINAL1.isEpsilonTransitive (Rank A) := by
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => ORDINAL1.isEpsilonTransitive (Rank E)) ?_ A hA
  intro E hE ih
  rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
  · rw [th29]; intro x hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  · rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
    · intro X hX y hy
      obtain ⟨B, hB, hBE, hXB⟩ := (th31 hE hne hlim X).mp hX
      exact (th31 hE hne hlim y).mpr ⟨B, hB, hBE, ih B hBE X hXB y hy⟩
    · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
      intro X hX y hy
      have hXB : X ⊆ Rank B := (th32 hB).mpr hX
      have hyB : y ∈ Rank B := hXB y hy
      exact (th32 hB).mp (ih B (ORDINAL1.th6 B) y hyB)

/-- `CLASSES1:33` (`Th33`): `Rank A ⊆ Rank (succ A)`. -/
theorem th33 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    Rank A ⊆ Rank (ORDINAL1.succ A) := fun X hX =>
  (th32 hA).mp (Rank_isEpsilonTransitive hA X hX)

/-- `CLASSES1:34` (`Th34`): `union (Rank A) ⊆ Rank A`. -/
theorem th34 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    TARSKI.union (Rank A) ⊆ Rank A := by
  intro x hx
  obtain ⟨Y, hxY, hYA⟩ := mem_union_iff.mp hx
  exact Rank_isEpsilonTransitive hA Y hYA x hxY

/-- `CLASSES1:35` (`Th35`): `X ∈ Rank A → union X ∈ Rank A`. -/
theorem th35 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hX : X ∈ Rank A) : TARSKI.union X ∈ Rank A := by
  revert hX
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => X ∈ Rank E → TARSKI.union X ∈ Rank E) ?_ A hA
  intro E hE ih hXE
  rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
  · rw [th29] at hXE; exact ((XBOOLE_0.empty_iff X).mp hXE).elim
  · rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
    · obtain ⟨B, hB, hBE, hXB⟩ := (th31 hE hne hlim X).mp hXE
      exact (th31 hE hne hlim _).mpr ⟨B, hB, hBE, ih B hBE hXB⟩
    · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
      have hXB : X ⊆ Rank B := (th32 hB).mpr hXE
      rw [← th32 hB]
      intro y hy
      obtain ⟨Z, hyZ, hZX⟩ := mem_union_iff.mp hy
      exact Rank_isEpsilonTransitive hB Z (hXB Z hZX) y hyZ

/-- `CLASSES1:36` (`Th36`): `A ∈ B ↔ Rank A ∈ Rank B`. -/
theorem th36 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ∈ B ↔ Rank A ∈ Rank B := by
  have hfwd : ∀ E, ORDINAL1.isOrdinal E → ∀ C, ORDINAL1.isOrdinal C →
      C ∈ E → Rank C ∈ Rank E := by
    intro E hE
    refine ORDINAL1.sch_TransfiniteInd
      (fun D => ∀ C, ORDINAL1.isOrdinal C → C ∈ D → Rank C ∈ Rank D) ?_ E hE
    intro D hD ih C hC hCD
    have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h =>
      (XBOOLE_0.empty_iff C).mp (h ▸ hCD)
    rcases Classical.em (ORDINAL1.isLimitOrdinal D) with hlim | hnlim
    · have hsC : ORDINAL1.succ C ∈ D := (ORDINAL1.th28 hD).mp hlim C hCD
      exact (th31 hD hDne hlim _).mpr
        ⟨ORDINAL1.succ C, ORDINAL1.th17 hC, hsC,
         (th32 hC).mp (TARSKI.subset_refl (Rank C))⟩
    · obtain ⟨F, hF, rfl⟩ := (ORDINAL1.th29 hD).mp hnlim
      rcases (ORDINAL1.th8 C F).mp hCD with hCF | rfl
      · exact th33 hF _ (ih F (ORDINAL1.th6 F) C hC hCF)
      · exact (th32 hC).mp (TARSKI.subset_refl (Rank C))
  constructor
  · exact hfwd B hB A hA
  · intro hmem
    rcases ORDINAL1.th14 hA hB with hab | rfl | hba
    · exact hab
    · exact (ORDINAL1.not_mem_self _ hmem).elim
    · have hback := hfwd A hA B hB hba
      exact (ORDINAL1.not_two_cycle ⟨hmem, hback⟩).elim

/-- `CLASSES1:37` (`Th37`): `A ⊆ B ↔ Rank A ⊆ Rank B`. -/
theorem th37 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ⊆ B ↔ Rank A ⊆ Rank B := by
  constructor
  · intro hAB
    rcases Classical.em (A = B) with rfl | hne
    · exact TARSKI.subset_refl _
    · have hAinB : A ∈ B :=
        ORDINAL1.th11 hA.1 hB ⟨hAB, hne⟩
      exact Rank_isEpsilonTransitive hB (Rank A) ((th36 hA hB).mp hAinB)
  · intro hRB
    rcases ORDINAL1.th14 hA hB with hab | rfl | hba
    · exact hB.1 A hab
    · exact TARSKI.subset_refl A
    · have hmem : Rank B ∈ Rank A := (th36 hB hA).mp hba
      exact (ORDINAL1.not_mem_self (Rank B) (hRB (Rank B) hmem)).elim

/-- `CLASSES1:38` (`Th38`): `A ⊆ Rank A`. -/
theorem th38 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A ⊆ Rank A := by
  refine ORDINAL1.sch_TransfiniteInd (fun E => E ⊆ Rank E) ?_ A hA
  intro E hE ih x hx
  have hxO := ORDINAL1.th13 hE hx
  have h1 : x ⊆ Rank x := ih x hx
  have h2 : x ∈ Rank (ORDINAL1.succ x) := (th32 hxO).mp h1
  have hsub : ORDINAL1.succ x ⊆ E := (ORDINAL1.th21 hxO hE).mp hx
  exact (th37 (ORDINAL1.th17 hxO) hE).mp hsub x h2

/-- `CLASSES1:39` (`Th39`): elements of `Rank A` have strictly smaller cardinality. -/
theorem th39 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hX : X ∈ Rank A) :
    ¬ TARSKI.are_equipotent X (Rank A) ∧
      CARD_1.card X ∈ CARD_1.card (Rank A) := by
  have hXsub : X ⊆ Rank A := Rank_isEpsilonTransitive hA X hX
  have hlt : CARD_1.card X ∈ CARD_1.card (Rank A) := by
    revert hX hXsub
    refine ORDINAL1.sch_TransfiniteInd
      (fun E => X ∈ Rank E → X ⊆ Rank E → CARD_1.card X ∈ CARD_1.card (Rank E)) ?_ A hA
    intro E hE ih hXE _
    rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
    · rw [th29] at hXE; exact ((XBOOLE_0.empty_iff X).mp hXE).elim
    · rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
      · obtain ⟨B, hB, hBE, hXB⟩ := (th31 hE hne hlim X).mp hXE
        have hltB := ih B hBE hXB (Rank_isEpsilonTransitive hB X hXB)
        have hsubBE : Rank B ⊆ Rank E := (th37 hB hE).mp (hE.1 B hBE)
        exact CARD_1.th11 hsubBE _ hltB
      · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
        have hXB : X ⊆ Rank B := (th32 hB).mpr hXE
        have h1 : CARD_1.card X ⊆ CARD_1.card (Rank B) := CARD_1.th11 hXB
        have h2 : CARD_1.card (Rank B) ∈ CARD_1.card (ZFMISC_1.bool (Rank B)) :=
          CARD_1.th14 (Rank B)
        rw [th30 hB]
        have hcX := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)
        have hcB := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal (Rank B))
        have hcS := CARD_1.cardinal_isOrdinal
          (CARD_1.card_isCardinal (ZFMISC_1.bool (Rank B)))
        rcases Classical.em (CARD_1.card X = CARD_1.card (Rank B)) with heq | hne'
        · exact heq ▸ h2
        · have hmem : CARD_1.card X ∈ CARD_1.card (Rank B) :=
            ORDINAL1.th11 hcX.1 hcB ⟨h1, hne'⟩
          exact ORDINAL1.th10 hcS.1 hmem h2
  refine ⟨fun heq => ?_, hlt⟩
  rw [(CARD_1.th5 _ _).mp heq] at hlt
  exact ORDINAL1.not_mem_self _ hlt

/-- `CLASSES1:40` (`Th40`): `X ⊆ Rank A ↔ bool X ⊆ Rank (succ A)`. -/
theorem th40 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    X ⊆ Rank A ↔ ZFMISC_1.bool X ⊆ Rank (ORDINAL1.succ A) := by
  constructor
  · intro hX Y hY
    exact (th32 hA).mp (XBOOLE_1.th1 (mem_bool_iff.mp hY) hX)
  · intro hB
    exact (th32 hA).mpr (hB X (mem_bool_iff.mpr (TARSKI.subset_refl X)))

/-- `CLASSES1:41` (`Th41`): `Rank A` is subset-closed. -/
theorem th41 {A X Y : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hXY : X ⊆ Y) (hY : Y ∈ Rank A) : X ∈ Rank A := by
  revert hY
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => Y ∈ Rank E → X ∈ Rank E) ?_ A hA
  intro E hE ih hYE
  rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
  · rw [th29] at hYE; exact ((XBOOLE_0.empty_iff Y).mp hYE).elim
  · rcases Classical.em (ORDINAL1.isLimitOrdinal E) with hlim | hnlim
    · obtain ⟨B, hB, hBE, hYB⟩ := (th31 hE hne hlim Y).mp hYE
      exact (th31 hE hne hlim X).mpr ⟨B, hB, hBE, ih B hBE hYB⟩
    · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
      exact (th32 hB).mp (XBOOLE_1.th1 hXY ((th32 hB).mpr hYE))

/-- `CLASSES1:42` (`Th42`): `X ∈ Rank A ↔ bool X ∈ Rank (succ A)`. -/
theorem th42 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    X ∈ Rank A ↔ ZFMISC_1.bool X ∈ Rank (ORDINAL1.succ A) := by
  constructor
  · intro hX
    exact (th32 hA).mp (fun Y hY => th41 hA (mem_bool_iff.mp hY) hX)
  · intro hB
    exact (th32 hA).mpr hB X (mem_bool_iff.mpr (TARSKI.subset_refl X))

/-- `CLASSES1:43` (`Th43`): `x ∈ Rank A ↔ {x} ∈ Rank (succ A)`. -/
theorem th43 {A x : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    x ∈ Rank A ↔ TARSKI.singleton x ∈ Rank (ORDINAL1.succ A) := by
  rw [← th32 hA]
  exact ZFMISC_1.lm1.symm

/-- `CLASSES1:44` (`Th44`): `x ∈ Rank A ∧ y ∈ Rank A ↔ {x, y} ∈ Rank (succ A)`. -/
theorem th44 {A x y : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    (x ∈ Rank A ∧ y ∈ Rank A) ↔ TARSKI.upair x y ∈ Rank (ORDINAL1.succ A) := by
  rw [← th32 hA]
  constructor
  · rintro ⟨hx, hy⟩ z hz
    rcases (TARSKI.def2 x y z).mp hz with rfl | rfl <;> assumption
  · intro h
    exact ⟨h x ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
           h y ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩

/-- `CLASSES1:45` (`Th45`): `x ∈ Rank A ∧ y ∈ Rank A ↔ [x, y] ∈ Rank (succ (succ A))`. -/
theorem th45 {A x y : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    (x ∈ Rank A ∧ y ∈ Rank A) ↔
      TARSKI.pair x y ∈ Rank (ORDINAL1.succ (ORDINAL1.succ A)) := by
  rw [TARSKI.pair_eq, ← th44 (ORDINAL1.th17 hA), ← th44 hA, ← th43 hA]
  exact ⟨fun ⟨hx, hy⟩ => ⟨⟨hx, hy⟩, hx⟩, fun ⟨h, _⟩ => h⟩

/-- `CLASSES1:46` (`Th46`): fixed intersection of `Rank A` with `Tarski-Class X`
contains `Tarski-Class X`. -/
theorem th46 {X A : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hX : ORDINAL1.isEpsilonTransitive X) (hA : ORDINAL1.isOrdinal A)
    (hfix : Rank A ∩ TarskiClass X = Rank (ORDINAL1.succ A) ∩ TarskiClass X) :
    TarskiClass X ⊆ Rank A := by
  have htr : ORDINAL1.isEpsilonTransitive (TarskiClass X) := th23 hEx hX
  refine Classical.byContradiction fun hnot => ?_
  have hdiff_ne : TarskiClass X \ Rank A ≠ (∅ : TarskiSet.{u}) := fun h =>
    hnot (XBOOLE_1.th37.mp h)
  obtain ⟨Y, hYdiff, hYdisj⟩ := TARSKI.th2 (exists_mem_of_ne_empty hdiff_ne).choose_spec
  have hYT : Y ∈ TarskiClass X := ((XBOOLE_0.def5 _ _ Y).mp hYdiff).1
  have hYnR : Y ∉ Rank A := ((XBOOLE_0.def5 _ _ Y).mp hYdiff).2
  have hYsub : Y ⊆ Rank A := by
    intro z hz
    have hzT : z ∈ TarskiClass X := htr Y hYT z hz
    refine Classical.byContradiction fun hznR => ?_
    have hzdiff : z ∈ TarskiClass X \ Rank A := (XBOOLE_0.def5 _ _ z).mpr ⟨hzT, hznR⟩
    exact hYdisj ⟨z, hzdiff, hz⟩
  have hYsA : Y ∈ Rank (ORDINAL1.succ A) ∩ TarskiClass X :=
    (XBOOLE_0.def4 _ _ Y).mpr ⟨(th32 hA).mp hYsub, hYT⟩
  rw [← hfix] at hYsA
  exact hYnR ((XBOOLE_0.def4 _ _ Y).mp hYsA).1

/-- `CLASSES1:47` (`Th47`): if `X` is ε-transitive, `Tarski-Class X ⊆ Rank A`
for some ordinal `A`. -/
theorem th47 {X : TarskiSet.{u}} (hEx : hasTarskiClass X)
    (hX : ORDINAL1.isEpsilonTransitive X) :
    ∃ A, ORDINAL1.isOrdinal A ∧ TarskiClass X ⊆ Rank A := by
  refine Classical.byContradiction fun hno => ?_
  have hstrict : ∀ A, ORDINAL1.isOrdinal A →
      ∃ y, y ∈ (Rank (ORDINAL1.succ A) ∩ TarskiClass X) ∧
           y ∉ (Rank A ∩ TarskiClass X) := by
    intro A hA
    have hneq : Rank A ∩ TarskiClass X ≠ Rank (ORDINAL1.succ A) ∩ TarskiClass X :=
      fun heq => hno ⟨A, hA, th46 hEx hX hA heq⟩
    have hsub : Rank A ∩ TarskiClass X ⊆ Rank (ORDINAL1.succ A) ∩ TarskiClass X := by
      intro y hy
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ y).mp hy
      exact (XBOOLE_0.def4 _ _ y).mpr ⟨th33 hA y h1, h2⟩
    have hnot : ¬ (Rank (ORDINAL1.succ A) ∩ TarskiClass X ⊆ Rank A ∩ TarskiClass X) :=
      fun h => hneq (def10_mp hsub h)
    refine Classical.byContradiction fun hall => ?_
    apply hnot; intro y hy
    exact Classical.byContradiction fun hny => hall ⟨y, hy, hny⟩
  let K := CARD_1.nextcard (TarskiClass X)
  have hKcard := CARD_1.nextcard_isCardinal (TarskiClass X)
  have hKord := CARD_1.cardinal_isOrdinal hKcard
  let pick : TarskiSet.{u} → TarskiSet.{u} := fun A =>
    if h : ORDINAL1.isOrdinal A then Classical.choose (hstrict A h)
    else (∅ : TarskiSet.{u})
  have hpick : ∀ A, ORDINAL1.isOrdinal A →
      pick A ∈ (Rank (ORDINAL1.succ A) ∩ TarskiClass X) ∧
      pick A ∉ (Rank A ∩ TarskiClass X) := by
    intro A hA; simp only [pick, dite_eq_left hA]; exact Classical.choose_spec (hstrict A hA)
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda K pick
  have hinj : FUNCT_1.isOneToOne f := by
    rw [FUNCT_1.def4 f]
    intro a b ha hb heq
    rw [hdom] at ha hb
    have haO := ORDINAL1.th13 hKord ha
    have hbO := ORDINAL1.th13 hKord hb
    rw [happ a ha, happ b hb] at heq
    rcases ORDINAL1.th14 haO hbO with hab | rfl | hba
    · have hsub : Rank (ORDINAL1.succ a) ⊆ Rank b :=
        (th37 (ORDINAL1.th17 haO) hbO).mp ((ORDINAL1.th21 haO hbO).mp hab)
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (hpick a haO).1
      have hmem : pick a ∈ Rank b ∩ TarskiClass X :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hsub _ h1, h2⟩
      rw [heq] at hmem
      exact ((hpick b hbO).2 hmem).elim
    · rfl
    · have hsub : Rank (ORDINAL1.succ b) ⊆ Rank a :=
        (th37 (ORDINAL1.th17 hbO) haO).mp ((ORDINAL1.th21 hbO haO).mp hba)
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (hpick b hbO).1
      have hmem : pick b ∈ Rank a ∩ TarskiClass X :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hsub _ h1, h2⟩
      rw [← heq] at hmem
      exact ((hpick a haO).2 hmem).elim
  have hrng : RELAT_1.rng f ⊆ TarskiClass X := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [hdom] at ha
    rw [happ a ha]
    exact ((XBOOLE_0.def4 _ _ _).mp (hpick a (ORDINAL1.th13 hKord ha)).1).2
  have heqK : TARSKI.are_equipotent K (RELAT_1.rng f) :=
    (WELLORD2.are_equipotent_fun K (RELAT_1.rng f)).mpr ⟨f, hf, hinj, hdom, rfl⟩
  have hcK : K ⊆ CARD_1.card (TarskiClass X) := by
    have h1 : K = CARD_1.card (RELAT_1.rng f) :=
      (CARD_1.card_of_cardinal hKcard).symm.trans ((CARD_1.th5 _ _).mp heqK)
    rw [h1]
    exact CARD_1.th11 hrng
  exact ORDINAL1.not_mem_self _ (hcK _ (CARD_1.def3 (TarskiClass X)).1)

/-! ## Epsilon-transitivity and transitive closure (`Def7`, `Th48`–`Th62`) -/

/-- `CLASSES1:48` (`Th48`): `X is epsilon-transitive → union X ⊆ X`. -/
theorem th48 {X : TarskiSet.{u}} (hX : ORDINAL1.isEpsilonTransitive X) :
    TARSKI.union X ⊆ X := by
  intro x hx
  obtain ⟨Y, hxY, hYX⟩ := mem_union_iff.mp hx
  exact hX Y hYX x hxY

/-- `CLASSES1:49` (`Th49`): union of ε-transitive sets is ε-transitive. -/
theorem th49 {X Y : TarskiSet.{u}}
    (hX : ORDINAL1.isEpsilonTransitive X) (hY : ORDINAL1.isEpsilonTransitive Y) :
    ORDINAL1.isEpsilonTransitive (X ∪ Y) := by
  intro Z hZ z hz
  rcases (XBOOLE_0.def3 X Y Z).mp hZ with hZX | hZY
  · exact (XBOOLE_0.def3 X Y z).mpr (Or.inl (hX Z hZX z hz))
  · exact (XBOOLE_0.def3 X Y z).mpr (Or.inr (hY Z hZY z hz))

/-- `CLASSES1:50` (`Th50`): intersection of ε-transitive sets is ε-transitive. -/
theorem th50 {X Y : TarskiSet.{u}}
    (hX : ORDINAL1.isEpsilonTransitive X) (hY : ORDINAL1.isEpsilonTransitive Y) :
    ORDINAL1.isEpsilonTransitive (X ∩ Y) := by
  intro Z hZ z hz
  have ⟨hZX, hZY⟩ := (XBOOLE_0.def4 X Y Z).mp hZ
  exact (XBOOLE_0.def4 X Y z).mpr ⟨hX Z hZX z hz, hY Z hZY z hz⟩

theorem tcSeq_exists (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u},
      FUNCT_1.isFunction f ∧ RELAT_1.dom f = ORDINAL1.omega ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = X ∧
      ∀ k, ORDINAL1.isNatural k →
        FUNCT_1.apply f (ORDINAL1.succ k) = TARSKI.union (FUNCT_1.apply f k) := by
  obtain ⟨L, hL, hdom, h0, hs, _⟩ :=
    ORDINAL2.sch_TSExist1 (A := ORDINAL1.omega) (B0 := X)
      ORDINAL1.def11.1
      (fun _ S => TARSKI.union S)
      (fun _ _ => (∅ : TarskiSet.{u}))
  refine ⟨L, hL.1, hdom, h0 ORDINAL1.def11.2.1, ?_⟩
  intro k hk
  exact hs k (ORDINAL1.natural_isOrdinal hk) (ORDINAL1.succ_isNatural hk)

private theorem tcSeq_unique {X f₁ f₂ : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f₁) (hd1 : RELAT_1.dom f₁ = ORDINAL1.omega)
    (h01 : FUNCT_1.apply f₁ (∅ : TarskiSet.{u}) = X)
    (hs1 : ∀ k, ORDINAL1.isNatural k →
      FUNCT_1.apply f₁ (ORDINAL1.succ k) = TARSKI.union (FUNCT_1.apply f₁ k))
    (hf2 : FUNCT_1.isFunction f₂) (hd2 : RELAT_1.dom f₂ = ORDINAL1.omega)
    (h02 : FUNCT_1.apply f₂ (∅ : TarskiSet.{u}) = X)
    (hs2 : ∀ k, ORDINAL1.isNatural k →
      FUNCT_1.apply f₂ (ORDINAL1.succ k) = TARSKI.union (FUNCT_1.apply f₂ k)) :
    f₁ = f₂ := by
  apply FUNCT_1.th2 hf1 hf2 (hd1.trans hd2.symm)
  intro n hn
  rw [hd1] at hn
  have hord := ORDINAL1.natural_isOrdinal hn
  revert hn
  refine ORDINAL1.sch_TransfiniteInd
    (fun E => ORDINAL1.isNatural E → FUNCT_1.apply f₁ E = FUNCT_1.apply f₂ E)
    ?_ n hord
  intro E hE ih hEnat
  rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
  · exact h01.trans h02.symm
  · have hnlim : ¬ ORDINAL1.isLimitOrdinal E := by
      intro hlim
      have h0E : (∅ : TarskiSet.{u}) ∈ E :=
        ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 hE ⟨XBOOLE_1.th2, fun h => hne h.symm⟩
      have hom : ORDINAL1.omega ⊆ E :=
        ORDINAL1.def11.2.2.2 E hE h0E hlim
      exact ORDINAL1.not_mem_self E (hom E hEnat)
    obtain ⟨k, hk, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
    have hknat : ORDINAL1.isNatural k :=
      ORDINAL1.def11.1.1 (ORDINAL1.succ k) hEnat k (ORDINAL1.th6 k)
    rw [hs1 k hknat, hs2 k hknat, ih k (ORDINAL1.th6 k) hknat]

/-- `CLASSES1:def 7` (`Def7`): transitive closure `the_transitive-closure_of X`. -/
noncomputable def theTransitiveClosureOf (X : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (Classical.choose (tcSeq_exists X)))

/-- `CLASSES1:def 7` (`Def7`). -/
theorem def7 (X x : TarskiSet.{u}) :
    x ∈ theTransitiveClosureOf X ↔
      ∃ f n, FUNCT_1.isFunction f ∧ ORDINAL1.isNatural n ∧
        x ∈ FUNCT_1.apply f n ∧ RELAT_1.dom f = ORDINAL1.omega ∧
        FUNCT_1.apply f (∅ : TarskiSet.{u}) = X ∧
        ∀ k, ORDINAL1.isNatural k →
          FUNCT_1.apply f (ORDINAL1.succ k) = TARSKI.union (FUNCT_1.apply f k) := by
  let f0 := Classical.choose (tcSeq_exists X)
  have ⟨hf0, hd0, h00, hs0⟩ := Classical.choose_spec (tcSeq_exists X)
  unfold theTransitiveClosureOf
  change x ∈ TARSKI.union (RELAT_1.rng f0) ↔ _
  rw [mem_union_iff]
  constructor
  · rintro ⟨Y, hxY, hYrng⟩
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf0.2).mp hYrng
    rw [hd0] at hn
    exact ⟨f0, n, hf0, hn, hxY, hd0, h00, hs0⟩
  · rintro ⟨f, n, hf, hn, hxfn, hd, h0, hs⟩
    have heq : f = f0 := tcSeq_unique hf hd h0 hs hf0 hd0 h00 hs0
    rw [heq] at hxfn
    refine ⟨FUNCT_1.apply f0 n, hxfn, ?_⟩
    rw [FUNCT_1.def3 hf0.2]
    exact ⟨n, hd0.symm ▸ hn, rfl⟩

/-- `CLASSES1:51` (`Th51`): `the_transitive-closure_of X` is ε-transitive. -/
theorem th51 (X : TarskiSet.{u}) :
    ORDINAL1.isEpsilonTransitive (theTransitiveClosureOf X) := by
  intro Y hY z hz
  obtain ⟨f, n, hf, hn, hYfn, hd, h0, hs⟩ := (def7 X Y).mp hY
  refine (def7 X z).mpr ⟨f, ORDINAL1.succ n, hf, ORDINAL1.succ_isNatural hn, ?_, hd, h0, hs⟩
  rw [hs n hn, mem_union_iff]
  exact ⟨Y, hz, hYfn⟩

/-- `CLASSES1:52` (`Th52`): `X ⊆ the_transitive-closure_of X`. -/
theorem th52 (X : TarskiSet.{u}) : X ⊆ theTransitiveClosureOf X := by
  obtain ⟨f, hf, hd, h0, hs⟩ := tcSeq_exists X
  intro x hx
  exact (def7 X x).mpr ⟨f, (∅ : TarskiSet.{u}), hf, ORDINAL1.empty_isNatural,
    h0.symm ▸ hx, hd, h0, hs⟩

/-- `CLASSES1:53` (`Th53`): `the_transitive-closure_of X` is the least
ε-transitive superset of `X`. -/
theorem th53 {X Y : TarskiSet.{u}}
    (hXY : X ⊆ Y) (hY : ORDINAL1.isEpsilonTransitive Y) :
    theTransitiveClosureOf X ⊆ Y := by
  intro x hx
  obtain ⟨f, n, hf, hn, hxfn, hd, h0, hs⟩ := (def7 X x).mp hx
  have hsub : ∀ m, ORDINAL1.isOrdinal m → ORDINAL1.isNatural m →
      FUNCT_1.apply f m ⊆ Y := by
    intro m hm
    refine ORDINAL1.sch_TransfiniteInd
      (fun E => ORDINAL1.isNatural E → FUNCT_1.apply f E ⊆ Y) ?_ m hm
    intro E hE ih hEnat
    rcases Classical.em (E = (∅ : TarskiSet.{u})) with rfl | hne
    · rw [h0]; exact hXY
    · have hnlim : ¬ ORDINAL1.isLimitOrdinal E := by
        intro hlim
        have h0E : (∅ : TarskiSet.{u}) ∈ E :=
          ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 hE ⟨XBOOLE_1.th2, fun h => hne h.symm⟩
        exact ORDINAL1.not_mem_self E
          (ORDINAL1.def11.2.2.2 E hE h0E hlim E hEnat)
      obtain ⟨k, hk, rfl⟩ := (ORDINAL1.th29 hE).mp hnlim
      have hknat : ORDINAL1.isNatural k :=
        ORDINAL1.def11.1.1 (ORDINAL1.succ k) hEnat k (ORDINAL1.th6 k)
      rw [hs k hknat]
      intro z hz
      obtain ⟨W, hzW, hWfk⟩ := mem_union_iff.mp hz
      exact hY W (ih k (ORDINAL1.th6 k) hknat W hWfk) z hzW
  exact hsub n (ORDINAL1.natural_isOrdinal hn) hn x hxfn

/-- `CLASSES1:54` (`Th54`): uniqueness of transitive closure. -/
theorem th54 {X Y : TarskiSet.{u}}
    (hmin : ∀ Z, X ⊆ Z → ORDINAL1.isEpsilonTransitive Z → Y ⊆ Z)
    (hXY : X ⊆ Y) (hY : ORDINAL1.isEpsilonTransitive Y) :
    theTransitiveClosureOf X = Y :=
  def10_mp (th53 hXY hY) (hmin _ (th52 X) (th51 X))

/-- `CLASSES1:55` (`Th55`): ε-transitive sets equal their own transitive closure. -/
theorem th55 {X : TarskiSet.{u}} (hX : ORDINAL1.isEpsilonTransitive X) :
    theTransitiveClosureOf X = X :=
  def10_mp (th53 (TARSKI.subset_refl X) hX) (th52 X)

/-- `CLASSES1:56` (`Th56`): `the_transitive-closure_of ∅ = ∅`. -/
theorem th56 : theTransitiveClosureOf (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  th55 ORDINAL1.empty_isOrdinal.1

/-- `CLASSES1:57` (`Th57`): `the_transitive-closure_of A = A` for an ordinal `A`. -/
theorem th57 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    theTransitiveClosureOf A = A :=
  th55 hA.1

/-- `CLASSES1:58` (`Th58`): monotonicity of `the_transitive-closure_of`. -/
theorem th58 {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    theTransitiveClosureOf X ⊆ theTransitiveClosureOf Y :=
  th53 (XBOOLE_1.th1 hXY (th52 Y)) (th51 Y)

/-- `CLASSES1:59` (`Th59`): idempotence of `the_transitive-closure_of`. -/
theorem th59 (X : TarskiSet.{u}) :
    theTransitiveClosureOf (theTransitiveClosureOf X) = theTransitiveClosureOf X :=
  th55 (th51 X)

/-- `CLASSES1:60` (`Th60`): transitive closure distributes over union. -/
theorem th60 (X Y : TarskiSet.{u}) :
    theTransitiveClosureOf (X ∪ Y) =
      theTransitiveClosureOf X ∪ theTransitiveClosureOf Y := by
  apply XBOOLE_0.def10.mpr; constructor
  · refine th53 ?_ (th49 (th51 X) (th51 Y))
    intro z hz
    rcases (XBOOLE_0.def3 X Y z).mp hz with hX | hY
    · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl (th52 X z hX))
    · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr (th52 Y z hY))
  · intro z hz
    rcases (XBOOLE_0.def3 _ _ z).mp hz with hX | hY
    · exact th58 (XBOOLE_1.th7) z hX
    · exact th58 (fun w hw => (XBOOLE_0.def3 X Y w).mpr (Or.inr hw)) z hY

/-- `CLASSES1:61` (`Th61`): transitive closure of intersection. -/
theorem th61 (X Y : TarskiSet.{u}) :
    theTransitiveClosureOf (X ∩ Y) ⊆
      theTransitiveClosureOf X ∩ theTransitiveClosureOf Y := by
  intro z hz
  exact (XBOOLE_0.def4 _ _ z).mpr
    ⟨th58 (XBOOLE_1.th17) z hz,
     th58 (fun w hw => ((XBOOLE_0.def4 X Y w).mp hw).2) z hz⟩

/-- `CLASSES1:62` (`Th62`): every set is contained in `Rank A` for some ordinal `A`.

*Proof note:* Mizar proves this via `Th47` (Tarski classes). To keep `th62`
and `theRankOf` unconditional and axiom-free, we prove the exact same
statement directly by ε-induction (`TARSKI.acc_mem`) and `ORDINAL2.sup`. -/
theorem th62 (X : TarskiSet.{u}) :
    ∃ A, ORDINAL1.isOrdinal A ∧ X ⊆ Rank A := by
  -- ε-induction via TARSKI.acc_mem on PreSet
  have hpre : ∀ p : PreSet.{u}, ∃ A, ORDINAL1.isOrdinal A ∧ mk p ⊆ Rank A := by
    intro p
    refine (TARSKI.acc_mem p).rec (motive := fun q _ =>
      ∃ A, ORDINAL1.isOrdinal A ∧ mk q ⊆ Rank A) ?_
    intro q _ ih
    have hmem : ∀ y, y ∈ mk q → ∃ A, ORDINAL1.isOrdinal A ∧ y ⊆ Rank A := by
      intro y hy
      refine inductionOn (β := fun y => y ∈ mk q →
        ∃ A, ORDINAL1.isOrdinal A ∧ y ⊆ Rank A) y (fun r hr => ?_) hy
      have hrel : PreSet.Mem r q := (mem_mk_iff r q).mp hr
      exact ih r hrel
    -- Assign each y ∈ mk q its least ordinal A with y ⊆ Rank A, then take succ
    let rOf : TarskiSet.{u} → TarskiSet.{u} := fun y =>
      if h : ∃ A, ORDINAL1.isOrdinal A ∧ y ⊆ Rank A then
        ORDINAL1.succ (Classical.choose (ORDINAL1.sch_OrdinalMin (fun A => y ⊆ Rank A) h))
      else (∅ : TarskiSet.{u})
    obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda (mk q) rOf
    refine ⟨ORDINAL2.sup (RELAT_1.rng f), ORDINAL2.sup_isOrdinal _, ?_⟩
    intro y hy
    have hspec := Classical.choose_spec
      (ORDINAL1.sch_OrdinalMin (fun A => y ⊆ Rank A) (hmem y hy))
    let A0 := Classical.choose
      (ORDINAL1.sch_OrdinalMin (fun A => y ⊆ Rank A) (hmem y hy))
    have hA0 : ORDINAL1.isOrdinal A0 := hspec.1
    have hyA0 : y ⊆ Rank A0 := hspec.2.1
    have hyin : y ∈ Rank (ORDINAL1.succ A0) := (th32 hA0).mp hyA0
    have hfy : FUNCT_1.apply f y = ORDINAL1.succ A0 := by
      rw [happ y hy]
      simp only [rOf, dite_eq_left (hmem y hy)]
      rfl
    have hfrng : ORDINAL1.succ A0 ∈ RELAT_1.rng f := by
      rw [FUNCT_1.def3 hf.2]
      exact ⟨y, hdom.symm ▸ hy, hfy.symm⟩
    have hle : ORDINAL1.succ A0 ⊆ ORDINAL2.sup (RELAT_1.rng f) :=
      (ORDINAL2.sup_isOrdinal _).1 _ (ORDINAL2.th19 (ORDINAL1.th17 hA0) hfrng)
    exact (th37 (ORDINAL1.th17 hA0) (ORDINAL2.sup_isOrdinal _)).mp hle y hyin
  exact inductionOn (β := fun X => ∃ A, ORDINAL1.isOrdinal A ∧ X ⊆ Rank A) X hpre

/-! ## Set rank `the_rank_of` (`Def8`, `Th63`–`Th74`) -/

theorem theRankOf_min (X : TarskiSet.{u}) :
    ∃ A, ORDINAL1.isOrdinal A ∧ X ⊆ Rank A ∧
      ∀ B, ORDINAL1.isOrdinal B → X ⊆ Rank B → A ⊆ B :=
  ORDINAL1.sch_OrdinalMin (fun A => X ⊆ Rank A) (th62 X)

/-- `CLASSES1:def 8` (`Def8`): `the_rank_of X`. -/
noncomputable def theRankOf (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (theRankOf_min X)

/-- `the_rank_of X` is an ordinal. -/
theorem theRankOf_isOrdinal (X : TarskiSet.{u}) :
    ORDINAL1.isOrdinal (theRankOf X) :=
  (Classical.choose_spec (theRankOf_min X)).1

/-- `CLASSES1:def 8` (`Def8`). -/
theorem def8 (X : TarskiSet.{u}) :
    X ⊆ Rank (theRankOf X) ∧
      ∀ B, ORDINAL1.isOrdinal B → X ⊆ Rank B → theRankOf X ⊆ B :=
  (Classical.choose_spec (theRankOf_min X)).2

private theorem theRankOf_eq {X A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A)
    (h1 : X ⊆ Rank A)
    (h2 : ∀ B, ORDINAL1.isOrdinal B → X ⊆ Rank B → A ⊆ B) :
    theRankOf X = A :=
  def10_mp ((def8 X).2 A hA h1) (h2 (theRankOf X) (theRankOf_isOrdinal X) (def8 X).1)

/-- `CLASSES1:65` (`Th65`): `X ⊆ Rank A ↔ the_rank_of X ⊆ A`. -/
theorem th65 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    X ⊆ Rank A ↔ theRankOf X ⊆ A := by
  constructor
  · exact (def8 X).2 A hA
  · intro hle
    exact XBOOLE_1.th1 (def8 X).1 ((th37 (theRankOf_isOrdinal X) hA).mp hle)

/-- `CLASSES1:66` (`Th66`): `X ∈ Rank A ↔ the_rank_of X ∈ A`. -/
theorem th66 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    X ∈ Rank A ↔ theRankOf X ∈ A := by
  constructor
  · intro hX
    rcases Classical.em (A = (∅ : TarskiSet.{u})) with rfl | hne
    · rw [th29] at hX; exact ((XBOOLE_0.empty_iff X).mp hX).elim
    · rcases Classical.em (ORDINAL1.isLimitOrdinal A) with hlim | hnlim
      · obtain ⟨B, hB, hBA, hXB⟩ := (th31 hA hne hlim X).mp hX
        have hle : theRankOf X ⊆ B :=
          (th65 hB).mp (Rank_isEpsilonTransitive hB X hXB)
        rcases Classical.em (theRankOf X = B) with heq | hneq
        · exact heq ▸ hBA
        · have hlt : theRankOf X ∈ B :=
            ORDINAL1.th11 (theRankOf_isOrdinal X).1 hB ⟨hle, hneq⟩
          exact ORDINAL1.th10 hA.1 hlt hBA
      · obtain ⟨B, hB, rfl⟩ := (ORDINAL1.th29 hA).mp hnlim
        have hle : theRankOf X ⊆ B := (th65 hB).mp ((th32 hB).mpr hX)
        exact (ORDINAL1.th22 (theRankOf_isOrdinal X) hB).mpr hle
  · intro hlt
    have hs : ORDINAL1.succ (theRankOf X) ⊆ A :=
      (ORDINAL1.th21 (theRankOf_isOrdinal X) hA).mp hlt
    exact (th37 (ORDINAL1.th17 (theRankOf_isOrdinal X)) hA).mp hs X
      ((th32 (theRankOf_isOrdinal X)).mp (def8 X).1)

/-- `CLASSES1:63` (`Th63`): `the_rank_of (bool X) = succ (the_rank_of X)`. -/
theorem th63 (X : TarskiSet.{u}) :
    theRankOf (ZFMISC_1.bool X) = ORDINAL1.succ (theRankOf X) := by
  have hrX := theRankOf_isOrdinal X
  apply theRankOf_eq (ORDINAL1.th17 hrX)
  · exact (th40 hrX).mp (def8 X).1
  · intro B hB hboolB
    have hXinB : X ∈ Rank B := hboolB X (mem_bool_iff.mpr (TARSKI.subset_refl X))
    exact (ORDINAL1.th21 hrX hB).mp ((th66 hB).mp hXinB)

/-- `CLASSES1:64` (`Th64`): `the_rank_of (Rank A) = A`. -/
theorem th64 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    theRankOf (Rank A) = A := by
  apply theRankOf_eq hA (TARSKI.subset_refl _)
  intro B hB hRB
  exact (th37 hA hB).mpr hRB

/-- `CLASSES1:67` (`Th67`): monotonicity of `the_rank_of`. -/
theorem th67 {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    theRankOf X ⊆ theRankOf Y :=
  (th65 (theRankOf_isOrdinal Y)).mp (XBOOLE_1.th1 hXY (def8 Y).1)

/-- `CLASSES1:68` (`Th68`): `X ∈ Y → the_rank_of X ∈ the_rank_of Y`. -/
theorem th68 {X Y : TarskiSet.{u}} (hXY : X ∈ Y) :
    theRankOf X ∈ theRankOf Y :=
  (th66 (theRankOf_isOrdinal Y)).mp ((def8 Y).1 X hXY)

/-- `CLASSES1:69` (`Th69`): `the_rank_of X ⊆ A ↔ ∀ Y ∈ X, the_rank_of Y ∈ A`. -/
theorem th69 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    theRankOf X ⊆ A ↔ ∀ Y, Y ∈ X → theRankOf Y ∈ A := by
  rw [← th65 hA]
  constructor
  · intro hsub Y hY
    exact (th66 hA).mp (hsub Y hY)
  · intro h Y hY
    exact (th66 hA).mpr (h Y hY)

/-- `CLASSES1:70` (`Th70`): `A ⊆ the_rank_of X ↔ ∀ B ∈ A, ∃ Y ∈ X, B ⊆ the_rank_of Y`. -/
theorem th70 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A ⊆ theRankOf X ↔
      ∀ B, ORDINAL1.isOrdinal B → B ∈ A → ∃ Y, Y ∈ X ∧ B ⊆ theRankOf Y := by
  have hrX := theRankOf_isOrdinal X
  constructor
  · intro hsub B hB hBA
    have hBin : B ∈ theRankOf X := hsub B hBA
    refine Classical.byContradiction fun hno => ?_
    have hlt : ∀ Y, Y ∈ X → theRankOf Y ∈ B := by
      intro Y hY
      have hnle : ¬ B ⊆ theRankOf Y := fun h => hno ⟨Y, hY, h⟩
      rcases ORDINAL1.th14 (theRankOf_isOrdinal Y) hB with h | heq | h
      · exact h
      · exact (hnle (heq ▸ TARSKI.subset_refl B)).elim
      · exact (hnle ((theRankOf_isOrdinal Y).1 B h)).elim
    have hle : theRankOf X ⊆ B := (th69 hB).mpr hlt
    exact ORDINAL1.not_mem_self B (hle B hBin)
  · intro hall
    rcases ORDINAL1.th14 hA hrX with hlt | heq | hgt
    · exact hrX.1 A hlt
    · exact heq ▸ TARSKI.subset_refl A
    · obtain ⟨Y, hYX, hle⟩ := hall (theRankOf X) hrX hgt
      have hltY : theRankOf Y ∈ theRankOf X := th68 hYX
      exact (ORDINAL1.not_mem_self (theRankOf Y) (hle _ hltY)).elim

/-- `CLASSES1:71` (`Th71`): `the_rank_of X = ∅ ↔ X = ∅`. -/
theorem th71 (X : TarskiSet.{u}) :
    theRankOf X = (∅ : TarskiSet.{u}) ↔ X = (∅ : TarskiSet.{u}) := by
  constructor
  · intro h
    have hsub : X ⊆ Rank (∅ : TarskiSet.{u}) := (th65 ORDINAL1.empty_isOrdinal).mpr (h ▸ TARSKI.subset_refl _)
    rw [th29] at hsub
    exact XBOOLE_1.th3 hsub
  · intro h; subst h
    apply theRankOf_eq ORDINAL1.empty_isOrdinal XBOOLE_1.th2
    intro B _ _; exact XBOOLE_1.th2

/-- `CLASSES1:72` (`Th72`): if `the_rank_of X = succ A`, some `Y ∈ X` has `the_rank_of Y = A`. -/
theorem th72 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (heq : theRankOf X = ORDINAL1.succ A) :
    ∃ Y, Y ∈ X ∧ theRankOf Y = A := by
  have hsub : ORDINAL1.succ A ⊆ theRankOf X := heq ▸ TARSKI.subset_refl _
  obtain ⟨Y, hYX, hle⟩ := (th70 (ORDINAL1.th17 hA)).mp hsub A hA (ORDINAL1.th6 A)
  have hlt : theRankOf Y ∈ ORDINAL1.succ A := heq ▸ th68 hYX
  have hge : theRankOf Y ⊆ A := (ORDINAL1.th22 (theRankOf_isOrdinal Y) hA).mp hlt
  exact ⟨Y, hYX, def10_mp hge hle⟩

/-- `CLASSES1:73` (`Th73`): `the_rank_of A = A` for every ordinal `A`. -/
theorem th73 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    theRankOf A = A := by
  refine ORDINAL1.sch_TransfiniteInd (fun E => theRankOf E = E) ?_ A hA
  intro E hE ih
  apply XBOOLE_0.def10.mpr; constructor
  · exact (th65 hE).mp (th38 hE)
  · intro B hBE
    have hlt : theRankOf B ∈ theRankOf E := th68 hBE
    rw [ih B hBE] at hlt
    exact hlt

/-- `CLASSES1:74` (`Th74`): `the_rank_of (Tarski-Class X)` is a nonzero limit ordinal. -/
theorem th74 {X : TarskiSet.{u}} (hEx : hasTarskiClass X) :
    theRankOf (TarskiClass X) ≠ (∅ : TarskiSet.{u}) ∧
      ORDINAL1.isLimitOrdinal (theRankOf (TarskiClass X)) := by
  have hne : theRankOf (TarskiClass X) ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    exact TarskiClass_nonempty hEx ((th71 _).mp h0)
  refine ⟨hne, ?_⟩
  refine Classical.byContradiction fun hnlim => ?_
  obtain ⟨A, hA, heq⟩ := (ORDINAL1.th29 (theRankOf_isOrdinal (TarskiClass X))).mp hnlim
  obtain ⟨Y, hYT, hYr⟩ := th72 hA heq
  have hboolT : ZFMISC_1.bool Y ∈ TarskiClass X := th4 hEx hYT
  have hlt : theRankOf (ZFMISC_1.bool Y) ∈ theRankOf (TarskiClass X) := th68 hboolT
  rw [th63 Y, hYr, heq] at hlt
  exact ORDINAL1.not_mem_self _ hlt

/-! ## Choice function scheme (`CLASSES1:sch 1`, `NonUniqFuncEx`) -/

/-- `CLASSES1:sch 1` (`NonUniqFuncEx`): from `∀ e ∈ X, ∃ u, P e u`, construct
a function `f` with `dom f = X` and `∀ e ∈ X, P e (f.e)`. -/
theorem sch_NonUniqFuncEx (X : TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ e, e ∈ X → ∃ u, P e u) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = X ∧
      ∀ e, e ∈ X → P e (FUNCT_1.apply f e) := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun e =>
    if he : e ∈ X then Classical.choose (h e he) else (∅ : TarskiSet.{u})
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda X F
  refine ⟨f, hf, hdom, fun e he => ?_⟩
  rw [happ e he]
  simp only [F, dite_eq_left he]
  exact Classical.choose_spec (h e he)

/-! ## Fiberwise equipotence (`Def9`, `Lm3`, `Th75`–`Th83`) -/

/-- `CLASSES1:def 9` (`Def9`): `F, G are_fiberwise_equipotent`. -/
def areFiberwiseEquipotent (F G : TarskiSet.{u}) : Prop :=
  ∀ x, CARD_1.card (RELAT_1.Coim F x) = CARD_1.card (RELAT_1.Coim G x)

/-- `CLASSES1:def 9` (`Def9`). -/
theorem def9 (F G : TarskiSet.{u}) :
    areFiberwiseEquipotent F G ↔
      ∀ x, CARD_1.card (RELAT_1.Coim F x) = CARD_1.card (RELAT_1.Coim G x) :=
  Iff.rfl

/-- Reflexivity of `areFiberwiseEquipotent`. -/
theorem areFiberwiseEquipotent_refl (F : TarskiSet.{u}) :
    areFiberwiseEquipotent F F := fun _ => rfl

/-- Symmetry of `areFiberwiseEquipotent`. -/
theorem areFiberwiseEquipotent_symm {F G : TarskiSet.{u}}
    (h : areFiberwiseEquipotent F G) : areFiberwiseEquipotent G F :=
  fun x => (h x).symm

private theorem mem_coim_func {F x y : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) :
    y ∈ RELAT_1.Coim F x ↔ y ∈ RELAT_1.dom F ∧ FUNCT_1.apply F y = x := by
  unfold RELAT_1.Coim
  rw [FUNCT_1.def7 hF.2, TARSKI.def1]

/-- `CLASSES1:Lm3`: if `x ∉ rng F`, then `Coim(F, x) = ∅`. -/
theorem lm3 {F x : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hx : x ∉ RELAT_1.rng F) : RELAT_1.Coim F x = (∅ : TarskiSet.{u}) := by
  apply XBOOLE_0.empty_eq
  rintro ⟨y, hy⟩
  have ⟨hydom, hFy⟩ := (mem_coim_func hF).mp hy
  apply hx
  rw [FUNCT_1.def3 hF.2]
  exact ⟨y, hydom, hFy.symm⟩

/-- `CLASSES1:75` (`Th75`): fiberwise equipotent functions have equal ranges. -/
theorem th75 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hfg : areFiberwiseEquipotent F G) :
    RELAT_1.rng F = RELAT_1.rng G := by
  apply eq_of_mem; intro x
  constructor
  · intro hx
    obtain ⟨y, hydom, rfl⟩ := (FUNCT_1.def3 hF.2).mp hx
    have hyC : y ∈ RELAT_1.Coim F (FUNCT_1.apply F y) :=
      (mem_coim_func hF).mpr ⟨hydom, rfl⟩
    refine Classical.byContradiction fun hnot => ?_
    have hCG : RELAT_1.Coim G (FUNCT_1.apply F y) = (∅ : TarskiSet.{u}) := lm3 hG hnot
    have hc := hfg (FUNCT_1.apply F y)
    rw [hCG, CARD_1.th27] at hc
    have hCF : RELAT_1.Coim F (FUNCT_1.apply F y) = (∅ : TarskiSet.{u}) :=
      CARD_1.th26 ((CARD_1.th5 _ _).mpr (hc.trans CARD_1.th27.symm))
    exact (XBOOLE_0.empty_iff y).mp (hCF ▸ hyC)
  · intro hx
    obtain ⟨y, hydom, rfl⟩ := (FUNCT_1.def3 hG.2).mp hx
    have hyC : y ∈ RELAT_1.Coim G (FUNCT_1.apply G y) :=
      (mem_coim_func hG).mpr ⟨hydom, rfl⟩
    refine Classical.byContradiction fun hnot => ?_
    have hCF : RELAT_1.Coim F (FUNCT_1.apply G y) = (∅ : TarskiSet.{u}) := lm3 hF hnot
    have hc := (hfg (FUNCT_1.apply G y)).symm
    rw [hCF, CARD_1.th27] at hc
    have hCG : RELAT_1.Coim G (FUNCT_1.apply G y) = (∅ : TarskiSet.{u}) :=
      CARD_1.th26 ((CARD_1.th5 _ _).mpr (hc.trans CARD_1.th27.symm))
    exact (XBOOLE_0.empty_iff y).mp (hCG ▸ hyC)

/-- `CLASSES1:76` (`Th76`): transitivity of `areFiberwiseEquipotent`. -/
theorem th76 {F G H : TarskiSet.{u}}
    (h1 : areFiberwiseEquipotent F G) (h2 : areFiberwiseEquipotent F H) :
    areFiberwiseEquipotent G H :=
  fun x => (h1 x).symm.trans (h2 x)

/-- `CLASSES1:77` (`Th77`): `F, G are_fiberwise_equipotent` iff `F = G * H` for
a bijection `H` from `dom F` onto `dom G`. -/
theorem th77 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G) :
    areFiberwiseEquipotent F G ↔
      ∃ H, FUNCT_1.isFunction H ∧ RELAT_1.dom H = RELAT_1.dom F ∧
        RELAT_1.rng H = RELAT_1.dom G ∧ FUNCT_1.isOneToOne H ∧
        F = RELAT_1.comp H G := by
  constructor
  · intro hfg
    have hrng_eq : RELAT_1.rng F = RELAT_1.rng G := th75 hF hG hfg
    have hfib : ∀ x, x ∈ RELAT_1.rng F →
        ∃ h, FUNCT_1.isFunction h ∧ FUNCT_1.isOneToOne h ∧
          RELAT_1.dom h = RELAT_1.Coim F x ∧ RELAT_1.rng h = RELAT_1.Coim G x := by
      intro x _
      exact (WELLORD2.are_equipotent_fun _ _).mp ((CARD_1.th5 _ _).mpr (hfg x))
    obtain ⟨W, hW, hdW, hWprop⟩ := sch_NonUniqFuncEx (RELAT_1.rng F)
      (fun x h => FUNCT_1.isFunction h ∧ FUNCT_1.isOneToOne h ∧
        RELAT_1.dom h = RELAT_1.Coim F x ∧ RELAT_1.rng h = RELAT_1.Coim G x) hfib
    obtain ⟨H, hH, hdH, happH⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom F)
      (fun y => FUNCT_1.apply (FUNCT_1.apply W (FUNCT_1.apply F y)) y)
    have hHval : ∀ y, y ∈ RELAT_1.dom F →
        FUNCT_1.apply H y ∈ RELAT_1.Coim G (FUNCT_1.apply F y) := by
      intro y hy
      have hFx : FUNCT_1.apply F y ∈ RELAT_1.rng F :=
        (FUNCT_1.def3 hF.2).mpr ⟨y, hy, rfl⟩
      obtain ⟨hWf, _, hWdom, hWrng⟩ := hWprop _ hFx
      rw [happH y hy, ← hWrng, FUNCT_1.def3 hWf.2]
      exact ⟨y, hWdom.symm ▸ (mem_coim_func hF).mpr ⟨hy, rfl⟩, rfl⟩
    have hrngH : RELAT_1.rng H = RELAT_1.dom G := by
      apply eq_of_mem; intro z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hH.2).mp hz
        rw [hdH] at hy
        exact ((mem_coim_func hG).mp (hHval y hy)).1
      · intro hz
        have hGz : FUNCT_1.apply G z ∈ RELAT_1.rng F := by
          rw [hrng_eq]; exact (FUNCT_1.def3 hG.2).mpr ⟨z, hz, rfl⟩
        obtain ⟨hWf, _, hWdom, hWrng⟩ := hWprop _ hGz
        have hzC : z ∈ RELAT_1.rng (FUNCT_1.apply W (FUNCT_1.apply G z)) :=
          hWrng.symm ▸ (mem_coim_func hG).mpr ⟨hz, rfl⟩
        obtain ⟨y, hyW, hyz⟩ := (FUNCT_1.def3 hWf.2).mp hzC
        rw [hWdom] at hyW
        have ⟨hyF, hFy⟩ := (mem_coim_func hF).mp hyW
        rw [FUNCT_1.def3 hH.2]
        refine ⟨y, hdH.symm ▸ hyF, ?_⟩
        rw [happH y hyF, hFy, ← hyz]
    have hinjH : FUNCT_1.isOneToOne H := by
      rw [FUNCT_1.def4 H]
      intro y₁ y₂ hy₁ hy₂ heq
      rw [hdH] at hy₁ hy₂
      have hv1 := (mem_coim_func hG).mp (hHval y₁ hy₁)
      have hv2 := (mem_coim_func hG).mp (hHval y₂ hy₂)
      have hFeq : FUNCT_1.apply F y₁ = FUNCT_1.apply F y₂ := by
        rw [← hv1.2, ← hv2.2, heq]
      have hFx : FUNCT_1.apply F y₁ ∈ RELAT_1.rng F :=
        (FUNCT_1.def3 hF.2).mpr ⟨y₁, hy₁, rfl⟩
      obtain ⟨hWf, hWinj, hWdom, _⟩ := hWprop _ hFx
      rw [happH y₁ hy₁, happH y₂ hy₂, ← hFeq] at heq
      exact ((FUNCT_1.def4 _).mp hWinj) y₁ y₂
        (hWdom.symm ▸ (mem_coim_func hF).mpr ⟨hy₁, rfl⟩)
        (hWdom.symm ▸ (mem_coim_func hF).mpr ⟨hy₂, hFeq.symm⟩) heq
    have hcomp : F = RELAT_1.comp H G := by
      have hHG := FUNCT_1.comp_isFunction hH hG
      have hdomHG : RELAT_1.dom (RELAT_1.comp H G) = RELAT_1.dom F := by
        rw [RELAT_1.th27 (hrngH ▸ TARSKI.subset_refl _), hdH]
      apply FUNCT_1.th2 hF hHG hdomHG.symm
      intro y hy
      rw [FUNCT_1.th13 hH.2 hG.2 (hdH.symm ▸ hy)]
      exact ((mem_coim_func hG).mp (hHval y hy)).2.symm
    exact ⟨H, hH, hdH, hrngH, hinjH, hcomp⟩
  · rintro ⟨H, hH, hdH, hrngH, hinjH, rfl⟩ x
    apply (CARD_1.th5 _ _).mp
    rw [WELLORD2.are_equipotent_fun]
    let h := RELAT_1.restrict H (RELAT_1.Coim (RELAT_1.comp H G) x)
    have hHG := FUNCT_1.comp_isFunction hH hG
    have hdomHG : RELAT_1.dom (RELAT_1.comp H G) = RELAT_1.dom H :=
      RELAT_1.th27 (hrngH ▸ TARSKI.subset_refl _)
    have hsub : RELAT_1.Coim (RELAT_1.comp H G) x ⊆ RELAT_1.dom H := by
      intro y hy
      rw [← hdomHG]
      exact ((mem_coim_func hHG).mp hy).1
    refine ⟨h, FUNCT_1.restrict_isFunction hH, FUNCT_1.th52 hH.2 hinjH,
      RELAT_1.th62 hsub, ?_⟩
    apply eq_of_mem; intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hH).2).mp hz
      rw [RELAT_1.th62 hsub] at hy
      rw [FUNCT_1.th49 hH.2 hy]
      have ⟨hyHG, hHGy⟩ := (mem_coim_func hHG).mp hy
      have hyH : y ∈ RELAT_1.dom H := hdomHG ▸ hyHG
      rw [FUNCT_1.th13 hH.2 hG.2 hyH] at hHGy
      refine (mem_coim_func hG).mpr ⟨?_, hHGy⟩
      rw [← hrngH, FUNCT_1.def3 hH.2]
      exact ⟨y, hyH, rfl⟩
    · intro hz
      have ⟨hzG, hGz⟩ := (mem_coim_func hG).mp hz
      rw [← hrngH, FUNCT_1.def3 hH.2] at hzG
      obtain ⟨y, hyH, rfl⟩ := hzG
      have hyC : y ∈ RELAT_1.Coim (RELAT_1.comp H G) x := by
        refine (mem_coim_func hHG).mpr ⟨hdomHG.symm ▸ hyH, ?_⟩
        rw [FUNCT_1.th13 hH.2 hG.2 hyH, hGz]
      rw [FUNCT_1.def3 (FUNCT_1.restrict_isFunction hH).2]
      exact ⟨y, (RELAT_1.th62 hsub).symm ▸ hyC, (FUNCT_1.th49 hH.2 hyC).symm⟩

/-- `CLASSES1:78` (`Th78`): `F, G are_fiberwise_equipotent ↔ ∀ X, card (F"X) = card (G"X)`. -/
theorem th78 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G) :
    areFiberwiseEquipotent F G ↔
      ∀ X, CARD_1.card (RELAT_1.invimage F X) = CARD_1.card (RELAT_1.invimage G X) := by
  constructor
  · intro hfg X
    obtain ⟨H, hH, hdH, hrngH, hinjH, rfl⟩ := (th77 hF hG).mp hfg
    apply (CARD_1.th5 _ _).mp
    rw [WELLORD2.are_equipotent_fun]
    have hHG := FUNCT_1.comp_isFunction hH hG
    have hdomHG : RELAT_1.dom (RELAT_1.comp H G) = RELAT_1.dom H :=
      RELAT_1.th27 (hrngH ▸ TARSKI.subset_refl _)
    have hsub : RELAT_1.invimage (RELAT_1.comp H G) X ⊆ RELAT_1.dom H := by
      intro y hy
      rw [← hdomHG]
      exact ((FUNCT_1.def7 hHG.2).mp hy).1
    refine ⟨RELAT_1.restrict H (RELAT_1.invimage (RELAT_1.comp H G) X),
      FUNCT_1.restrict_isFunction hH, FUNCT_1.th52 hH.2 hinjH,
      RELAT_1.th62 hsub, ?_⟩
    apply eq_of_mem; intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hH).2).mp hz
      rw [RELAT_1.th62 hsub] at hy
      rw [FUNCT_1.th49 hH.2 hy]
      have ⟨hyHG, hHGy⟩ := (FUNCT_1.def7 hHG.2).mp hy
      have hyH : y ∈ RELAT_1.dom H := hdomHG ▸ hyHG
      rw [FUNCT_1.th13 hH.2 hG.2 hyH] at hHGy
      refine (FUNCT_1.def7 hG.2).mpr ⟨?_, hHGy⟩
      rw [← hrngH, FUNCT_1.def3 hH.2]
      exact ⟨y, hyH, rfl⟩
    · intro hz
      have ⟨hzG, hGz⟩ := (FUNCT_1.def7 hG.2).mp hz
      rw [← hrngH, FUNCT_1.def3 hH.2] at hzG
      obtain ⟨y, hyH, rfl⟩ := hzG
      have hyP : y ∈ RELAT_1.invimage (RELAT_1.comp H G) X := by
        refine (FUNCT_1.def7 hHG.2).mpr ⟨hdomHG.symm ▸ hyH, ?_⟩
        rw [FUNCT_1.th13 hH.2 hG.2 hyH]; exact hGz
      rw [FUNCT_1.def3 (FUNCT_1.restrict_isFunction hH).2]
      exact ⟨y, (RELAT_1.th62 hsub).symm ▸ hyP, (FUNCT_1.th49 hH.2 hyP).symm⟩
  · intro hall x
    exact hall (TARSKI.singleton x)

/-- `CLASSES1:79` (`Th79`): checking fiberwise equipotence over a codomain `D`. -/
theorem th79 {D F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hrF : RELAT_1.rng F ⊆ D) (hrG : RELAT_1.rng G ⊆ D)
    (hD : ∀ d, d ∈ D → CARD_1.card (RELAT_1.Coim F d) = CARD_1.card (RELAT_1.Coim G d)) :
    areFiberwiseEquipotent F G := by
  intro x
  rcases Classical.em (x ∈ D) with hx | hnx
  · exact hD x hx
  · rw [lm3 hF (fun h => hnx (hrF x h)), lm3 hG (fun h => hnx (hrG x h))]

/-- `CLASSES1:80` (`Th80`): functions with equal domains are fiberwise equipotent iff
they differ by a permutation of their domain. -/
theorem th80 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hdom : RELAT_1.dom F = RELAT_1.dom G) :
    areFiberwiseEquipotent F G ↔
      ∃ P, FUNCT_2.isPermutation P (RELAT_1.dom F) ∧ F = RELAT_1.comp P G := by
  rw [th77 hF hG]
  constructor
  · rintro ⟨H, hH, hdH, hrngH, hinjH, hcomp⟩
    refine ⟨H, FUNCT_2.th57 ?_ hinjH (hrngH.trans hdom.symm), hcomp⟩
    refine ⟨⟨hH, ?_⟩, ⟨fun _ => hdH, fun h0 => ?_⟩⟩
    · intro p hp
      obtain ⟨x, y, rfl⟩ := hH.1 p hp
      have hx : x ∈ RELAT_1.dom F := hdH ▸ (RELAT_1.dom_iff H x).mpr ⟨y, hp⟩
      have hy : y ∈ RELAT_1.dom F :=
        hdom ▸ hrngH ▸ (RELAT_1.rng_iff H y).mpr ⟨x, hp⟩
      exact (ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hx, hy, rfl⟩
    · apply XBOOLE_0.empty_eq
      rintro ⟨p, hp⟩
      obtain ⟨x, y, rfl⟩ := hH.1 p hp
      have hx : x ∈ RELAT_1.dom F := hdH ▸ (RELAT_1.dom_iff H x).mpr ⟨y, hp⟩
      exact (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  · rintro ⟨P, hP, hcomp⟩
    rw [FUNCT_2.def4] at hP
    obtain ⟨⟨⟨hPfun, hPrel⟩, hPtot⟩, hPinj, hPrng⟩ := hP
    have hdP : RELAT_1.dom P = RELAT_1.dom F := by
      rcases Classical.em (RELAT_1.dom F = (∅ : TarskiSet.{u})) with hF0 | hFne
      · rw [hF0]
        apply XBOOLE_0.empty_eq
        rintro ⟨x, hx⟩
        obtain ⟨y, hp⟩ := (RELAT_1.dom_iff P x).mp hx
        obtain ⟨a, b, ha, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (hPrel _ hp)
        exact (XBOOLE_0.empty_iff a).mp (hF0 ▸ ha)
      · exact hPtot.1 hFne
    exact ⟨P, hPfun, hdP, hPrng.trans hdom, hPinj, hcomp⟩

/-- `CLASSES1:81` (`Th81`): fiberwise equipotent functions have equipotent domains. -/
theorem th81 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hfg : areFiberwiseEquipotent F G) :
    CARD_1.card (RELAT_1.dom F) = CARD_1.card (RELAT_1.dom G) := by
  obtain ⟨H, hH, hdH, hrngH, hinjH, _⟩ := (th77 hF hG).mp hfg
  exact (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨H, hH, hinjH, hdH, hrngH⟩)

/-- `CLASSES1:82` (`Th82`): `x ∈ rng p → the_rank_of x ∈ the_rank_of [p, f]`. -/
theorem th82 {f p x : TarskiSet.{u}}
    (_hp : RELAT_1.isRelation p) (hx : x ∈ RELAT_1.rng p) :
    theRankOf x ∈ theRankOf (TARSKI.pair p f) := by
  obtain ⟨y, hy⟩ := (RELAT_1.rng_iff p x).mp hx
  have h1 : theRankOf x ∈ theRankOf (TARSKI.upair y x) :=
    th68 ((TARSKI.def2 y x x).mpr (Or.inr rfl))
  have h2 : theRankOf (TARSKI.upair y x) ∈ theRankOf (TARSKI.pair y x) := by
    rw [TARSKI.pair_eq]
    exact th68 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
  have h3 : theRankOf (TARSKI.pair y x) ∈ theRankOf p := th68 hy
  have h4 : theRankOf p ∈ theRankOf (TARSKI.upair p f) :=
    th68 ((TARSKI.def2 p f p).mpr (Or.inl rfl))
  have h5 : theRankOf (TARSKI.upair p f) ∈ theRankOf (TARSKI.pair p f) := by
    rw [TARSKI.pair_eq]
    exact th68 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
  have htr := (theRankOf_isOrdinal (TARSKI.pair p f)).1
  have h45 := ORDINAL1.th10 htr h4 h5
  have h35 := ORDINAL1.th10 htr h3 h45
  have h25 := ORDINAL1.th10 htr h2 h35
  exact ORDINAL1.th10 htr h1 h25

/-- `CLASSES1:83` (`Th83`): post-composition preserves fiberwise equipotence. -/
theorem th83 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (_hdom : RELAT_1.dom f = RELAT_1.dom g)
    (_hrf : RELAT_1.rng f ⊆ RELAT_1.dom h) (_hrg : RELAT_1.rng g ⊆ RELAT_1.dom h)
    (hfg : areFiberwiseEquipotent f g) :
    areFiberwiseEquipotent (RELAT_1.comp f h) (RELAT_1.comp g h) := by
  obtain ⟨H, hH, hdH, hrngH, hinjH, hcomp⟩ := (th77 hf hg).mp hfg
  rw [th77 (FUNCT_1.comp_isFunction hf hh) (FUNCT_1.comp_isFunction hg hh)]
  have hdomfh : RELAT_1.dom (RELAT_1.comp f h) = RELAT_1.dom f :=
    RELAT_1.th27 _hrf
  have hdomgh : RELAT_1.dom (RELAT_1.comp g h) = RELAT_1.dom g :=
    RELAT_1.th27 _hrg
  refine ⟨H, hH, hdH.trans hdomfh.symm, hrngH.trans hdomgh.symm, hinjH, ?_⟩
  rw [hcomp, RELAT_1.th36]

end CLASSES1
