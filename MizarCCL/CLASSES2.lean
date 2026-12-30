/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/classes2.miz`.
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
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.PARTFUN1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CLASSES1
public import MizarCCL.CARD_3
public import MizarCCL.CARD_2

/-!
# Universal Classes

1–1 Lean rendering of Mizar article `CLASSES2`
(`vendor/mml/classes2.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 74 in `mizarccl_translation_order.yaml`).

Covers:
- All 7 local lemmas (`lm1`–`lm7`);
- All 5 definitions (`def1` `isUniversal` + mode `isUniverse`,
  `def2` `FinSETS`, `def3` `SETS`, `def4` `UniverseClosure`,
  `def5` `UNIVERSE`);
- All 73 theorems (`th1`–`th73`, zero canceled slots) and all cluster
  registrations / functor redefinitions.

## Axiom discipline

Following `TARSKI.lean` and `CLASSES1.lean`, `TarskiSet.{u}` carries no
extra Lean axioms. Theorems about `CLASSES1.TarskiClass X` carry
`CLASSES1.hasTarskiClass X` explicitly, and theorems about `SETS`,
`UniverseClosure`, and `UNIVERSE` carry `hasAllTarskiClasses` (or
`CLASSES1.hasTarskiClass FinSETS`) explicitly. Note that
`hasTarskiClass ∅` IS a theorem in ZFC (witnessed by `CLASSES1.Rank ω`,
via `th63`), so `FinSETS = CLASSES1.TarskiClass ∅ = CLASSES1.Rank ω`
needs no universe-axiom hypothesis at all.
-/

@[expose] public section

universe u

namespace CLASSES2

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

/-- Grothendieck's Axiom of Universes: every set lies in some Tarski class.
Carried explicitly as a hypothesis where needed so `CLASSES2` stays free of
extra Lean axioms. -/
def hasAllTarskiClasses : Prop :=
  ∀ X : TarskiSet.{u}, CLASSES1.hasTarskiClass X

/-! ## Local helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem def10_mp {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem singleton_iff (a x : TarskiSet.{u}) :
    x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem upair_iff (a b x : TarskiSet.{u}) :
    x ∈ TARSKI.upair a b ↔ x = a ∨ x = b :=
  TARSKI.def2 a b x

private theorem mem_bool_iff {X Y : TarskiSet.{u}} :
    Y ∈ ZFMISC_1.bool X ↔ Y ⊆ X :=
  ZFMISC_1.def1 X Y

private theorem card_lt_of_sub_ne {X Y : TarskiSet.{u}}
    (hsub : CARD_1.card X ⊆ CARD_1.card Y) (hne : CARD_1.card X ≠ CARD_1.card Y) :
    CARD_1.card X ∈ CARD_1.card Y :=
  ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)).1
    (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)) ⟨hsub, hne⟩

private theorem ord_sub_of_not_mem {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (h : B ∉ A) : A ⊆ B :=
  (ORDINAL1.th16 hA hB).elim id fun hBA => (h hBA).elim

private theorem ord_mem_of_not_sub {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (h : ¬ A ⊆ B) : B ∈ A :=
  (ORDINAL1.th16 hA hB).elim (fun hAB => (h hAB).elim) id

private theorem mem_asymm {x y : TarskiSet.{u}} (hxy : x ∈ y) (hyx : y ∈ x) : False := by
  obtain ⟨Z, hZ, hdisj⟩ := TARSKI.th2 ((upair_iff x y x).mpr (Or.inl rfl))
  rcases (upair_iff x y Z).mp hZ with hZx | hZy
  · rw [hZx] at hdisj; exact hdisj ⟨y, (upair_iff x y y).mpr (Or.inr rfl), hyx⟩
  · rw [hZy] at hdisj; exact hdisj ⟨x, (upair_iff x y x).mpr (Or.inl rfl), hxy⟩

private theorem card_sub_ord {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    CARD_1.card A ⊆ A := by
  obtain ⟨B, _, hBeq, hmin⟩ := CARD_1.card_isCardinal A
  rw [hBeq]
  exact hmin A hA (hBeq ▸ CARD_1.def2 A)

private theorem card_eq_empty_iff (W : TarskiSet.{u}) :
    CARD_1.card W = (∅ : TarskiSet.{u}) ↔ W = (∅ : TarskiSet.{u}) := by
  constructor
  · intro h0
    have heq : TARSKI.are_equipotent W ∅ := h0 ▸ CARD_1.def2 W
    obtain ⟨f, hf, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun W ∅).mp heq
    apply XBOOLE_0.empty_eq
    rintro ⟨x, hx⟩
    exact (XBOOLE_0.empty_iff _).mp (hrng ▸ FUNCT_1.th3 hf.2 (hdom.symm ▸ hx))
  · rintro rfl; exact CARD_1.th27

/-! ## Registrations & `Lm1` -/

/-- Cluster registration: every Tarski class is subset-closed. -/
theorem tarski_isSubsetClosed {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) :
    CLASSES1.isSubsetClosed W :=
  hW.1

/-- `CLASSES2:Lm1` — `Tarski-Class X` is Tarski (under `hasTarskiClass X`). -/
theorem lm1 {X : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass X) :
    CLASSES1.isTarski (CLASSES1.TarskiClass X) :=
  (CLASSES1.def4 hEx).1.2

/-! ## `Th1`–`Th23` — Basic properties of Tarski classes, `On W = card W`, and `Funcs` -/

private theorem not_equip_of_mem_subsetClosed {W X : TarskiSet.{u}}
    (hW : CLASSES1.isSubsetClosed W) (hX : X ∈ W) :
    ¬ TARSKI.are_equipotent X W := by
  intro heq
  obtain ⟨f, hf, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun X W).mp heq
  let Z := CLASSES1.sep X (fun x => x ∉ FUNCT_1.apply f x)
  have hZX : Z ⊆ X := fun z hz => ((Classical.choose_spec (CLASSES1.sep_exists X _) z).mp hz).1
  have hZW : Z ∈ W := hW X Z hX hZX
  have hZrng : Z ∈ RELAT_1.rng f := hrng.symm ▸ hZW
  obtain ⟨a, hadom, hfa⟩ := (FUNCT_1.def3 hf.2).mp hZrng
  have haX : a ∈ X := hdom ▸ hadom
  have hiff : a ∈ Z ↔ a ∈ X ∧ a ∉ FUNCT_1.apply f a :=
    Classical.choose_spec (CLASSES1.sep_exists X _) a
  rw [← hfa] at hiff
  by_cases haZ : a ∈ Z
  · exact (hiff.mp haZ).2 haZ
  · exact haZ (hiff.mpr ⟨haX, haZ⟩)

/-- `CLASSES2:1` — `W is subset-closed ∧ X ∈ W → ¬(X, W are_equipotent) ∧ card X ∈ card W`. -/
theorem th1 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isSubsetClosed W) (hX : X ∈ W) :
    ¬ TARSKI.are_equipotent X W ∧ CARD_1.card X ∈ CARD_1.card W := by
  have hneq := not_equip_of_mem_subsetClosed hW hX
  have hlt : CARD_1.card X ∈ CARD_1.card W := Classical.byContradiction fun hnot => by
    have hle : CARD_1.card W ⊆ CARD_1.card X :=
      ord_sub_of_not_mem (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hnot
    obtain ⟨f1, hf1, h11_1, hd1, hr1⟩ := (WELLORD2.are_equipotent_fun W (CARD_1.card W)).mp (CARD_1.def2 W)
    obtain ⟨f2, hf2, h11_2, hd2, hr2⟩ := (WELLORD2.are_equipotent_fun (CARD_1.card X) X).mp
      (WELLORD2.are_equipotent_symm (CARD_1.def2 X))
    let g := RELAT_1.comp f1 f2
    have hg_fun : FUNCT_1.isFunction g := FUNCT_1.comp_isFunction hf1 hf2
    have hg_11 : FUNCT_1.isOneToOne g := FUNCT_1.th24 hf1.2 hf2.2 h11_1 h11_2
    have hg_dom : RELAT_1.dom g = W := by
      rw [← hd1]; exact RELAT_1.th27 (hr1.symm ▸ (hd2.symm ▸ hle))
    have hg_rng_sub : RELAT_1.rng g ⊆ X := fun y hy => hr2 ▸ RELAT_1.th26 y hy
    have hrgW : RELAT_1.rng g ∈ W := hW X (RELAT_1.rng g) hX hg_rng_sub
    have heqW : TARSKI.are_equipotent (RELAT_1.rng g) W :=
      WELLORD2.are_equipotent_symm ((WELLORD2.are_equipotent_fun W (RELAT_1.rng g)).mpr
        ⟨g, hg_fun, hg_11, hg_dom, rfl⟩)
    exact not_equip_of_mem_subsetClosed hW hrgW heqW
  exact ⟨hneq, hlt⟩

/-- `CLASSES2:2` — `W is Tarski ∧ x ∈ W ∧ y ∈ W → {x} ∈ W ∧ {x, y} ∈ W`. -/
theorem th2 {W x y : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hx : x ∈ W) (hy : y ∈ W) :
    TARSKI.singleton x ∈ W ∧ TARSKI.upair x y ∈ W := by
  have hsx : TARSKI.singleton x ∈ W := by
    have hsub : TARSKI.singleton x ⊆ W := ZFMISC_1.th31.mpr hx
    rcases hW.2.2 (TARSKI.singleton x) hsub with heq | hmem
    · have h0W : (∅ : TarskiSet.{u}) ∈ W := hW.1 x ∅ hx XBOOLE_1.th2
      have h1W : ZFMISC_1.bool (∅ : TarskiSet.{u}) ∈ W := hW.2.1 ∅ h0W
      have h0ne1 : (∅ : TarskiSet.{u}) ≠ ZFMISC_1.bool ∅ := fun h0 => by
        have hm : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool ∅ := (mem_bool_iff (X := ∅) (Y := ∅)).mpr XBOOLE_1.th2
        rw [← h0] at hm; exact (XBOOLE_0.empty_iff ∅).mp hm
      obtain ⟨f, hf, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun (TARSKI.singleton x) W).mp heq
      obtain ⟨a0, ha0d, hfa0⟩ := (FUNCT_1.def3 hf.2).mp (hrng.symm ▸ h0W)
      obtain ⟨a1, ha1d, hfa1⟩ := (FUNCT_1.def3 hf.2).mp (hrng.symm ▸ h1W)
      have ha0x : a0 = x := (singleton_iff x a0).mp (hdom ▸ ha0d)
      have ha1x : a1 = x := (singleton_iff x a1).mp (hdom ▸ ha1d)
      rw [ha0x] at hfa0; rw [ha1x] at hfa1
      exact (h0ne1 (hfa0.trans hfa1.symm)).elim
    · exact hmem
  have hxy : TARSKI.upair x y ∈ W := by
    have hsub : TARSKI.upair x y ⊆ W := ZFMISC_1.th32.mpr ⟨hx, hy⟩
    rcases hW.2.2 (TARSKI.upair x y) hsub with heq | hmem
    · have h0W : (∅ : TarskiSet.{u}) ∈ W := hW.1 x ∅ hx XBOOLE_1.th2
      have h1W : ZFMISC_1.bool (∅ : TarskiSet.{u}) ∈ W := hW.2.1 ∅ h0W
      have h2W : ZFMISC_1.bool (ZFMISC_1.bool (∅ : TarskiSet.{u})) ∈ W := hW.2.1 _ h1W
      have h01 : (∅ : TarskiSet.{u}) ≠ ZFMISC_1.bool ∅ := fun h => by
        have hm : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool ∅ := (mem_bool_iff (X := ∅) (Y := ∅)).mpr XBOOLE_1.th2
        rw [← h] at hm; exact (XBOOLE_0.empty_iff ∅).mp hm
      have h02 : (∅ : TarskiSet.{u}) ≠ ZFMISC_1.bool (ZFMISC_1.bool ∅) := fun h => by
        have hm : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool (ZFMISC_1.bool ∅) := mem_bool_iff.mpr XBOOLE_1.th2
        rw [← h] at hm; exact (XBOOLE_0.empty_iff ∅).mp hm
      have h12 : ZFMISC_1.bool (∅ : TarskiSet.{u}) ≠ ZFMISC_1.bool (ZFMISC_1.bool ∅) := fun h => by
        have hmem : ZFMISC_1.bool (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool (ZFMISC_1.bool ∅) :=
          mem_bool_iff.mpr (fun _ hz => hz)
        rw [← h] at hmem
        have hsub0 : ZFMISC_1.bool (∅ : TarskiSet.{u}) ⊆ ∅ := mem_bool_iff.mp hmem
        exact (XBOOLE_0.empty_iff ∅).mp (hsub0 ∅ ((mem_bool_iff (X := ∅) (Y := ∅)).mpr XBOOLE_1.th2))
      obtain ⟨f, hf, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun (TARSKI.upair x y) W).mp heq
      obtain ⟨a0, ha0d, hfa0⟩ := (FUNCT_1.def3 hf.2).mp (hrng.symm ▸ h0W)
      obtain ⟨a1, ha1d, hfa1⟩ := (FUNCT_1.def3 hf.2).mp (hrng.symm ▸ h1W)
      obtain ⟨a2, ha2d, hfa2⟩ := (FUNCT_1.def3 hf.2).mp (hrng.symm ▸ h2W)
      rcases (upair_iff x y a0).mp (hdom ▸ ha0d) with ha0 | ha0 <;>
      rcases (upair_iff x y a1).mp (hdom ▸ ha1d) with ha1 | ha1 <;>
      rcases (upair_iff x y a2).mp (hdom ▸ ha2d) with ha2 | ha2 <;>
      rw [ha0] at hfa0 <;> rw [ha1] at hfa1 <;> rw [ha2] at hfa2
      · exact (h01 (hfa0.trans hfa1.symm)).elim
      · exact (h01 (hfa0.trans hfa1.symm)).elim
      · exact (h02 (hfa0.trans hfa2.symm)).elim
      · exact (h12 (hfa1.trans hfa2.symm)).elim
      · exact (h12 (hfa1.trans hfa2.symm)).elim
      · exact (h02 (hfa0.trans hfa2.symm)).elim
      · exact (h01 (hfa0.trans hfa1.symm)).elim
      · exact (h01 (hfa0.trans hfa1.symm)).elim
    · exact hmem
  exact ⟨hsx, hxy⟩

/-- `CLASSES2:3` — `W is Tarski ∧ x ∈ W ∧ y ∈ W → [x, y] ∈ W`. -/
theorem th3 {W x y : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hx : x ∈ W) (hy : y ∈ W) :
    TARSKI.pair x y ∈ W := by
  have ⟨hsx, hxy⟩ := th2 hW hx hy
  exact (th2 hW hxy hsx).2

/-- `CLASSES2:4` — `W is Tarski ∧ X ∈ W → Tarski-Class X ⊆ W`. -/
theorem th4 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hX : X ∈ W) :
    CLASSES1.TarskiClass X ⊆ W :=
  (CLASSES1.def4 ⟨W, hX, hW⟩).2 W ⟨hX, hW⟩

/-- `CLASSES2:5` — `W is Tarski ∧ A ∈ W → succ A ∈ W ∧ A ⊆ W`. -/
theorem th5 {W A : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hA : ORDINAL1.isOrdinal A) (hAW : A ∈ W) :
    ORDINAL1.succ A ∈ W ∧ A ⊆ W := by
  have hsub : A ⊆ W := fun x hx => hW.1 A x hAW (hA.1 x hx)
  have hsucc_bool : ORDINAL1.succ A ⊆ ZFMISC_1.bool A := fun x hx => by
    rcases (ORDINAL1.th8 x A).mp hx with hxA | rfl
    · exact mem_bool_iff.mpr (hA.1 x hxA)
    · exact mem_bool_iff.mpr (fun _ hz => hz)
  exact ⟨hW.1 (ZFMISC_1.bool A) (ORDINAL1.succ A) (hW.2.1 A hAW) hsucc_bool, hsub⟩

/-- `CLASSES2:6` — `A ∈ Tarski-Class W → succ A ∈ Tarski-Class W ∧ A ⊆ Tarski-Class W`. -/
theorem th6 {W A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hA : ORDINAL1.isOrdinal A)
    (hAW : A ∈ CLASSES1.TarskiClass W) :
    ORDINAL1.succ A ∈ CLASSES1.TarskiClass W ∧ A ⊆ CLASSES1.TarskiClass W :=
  th5 (lm1 hEx) hA hAW

/-- `CLASSES2:7` — `W is subset-closed ∧ X is epsilon-transitive ∧ X ∈ W → X ⊆ W`. -/
theorem th7 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isSubsetClosed W) (hXtr : ORDINAL1.isEpsilonTransitive X) (hXW : X ∈ W) :
    X ⊆ W :=
  fun x hx => hW X x hXW (hXtr x hx)

/-- `CLASSES2:8` — `X is epsilon-transitive ∧ X ∈ Tarski-Class W → X ⊆ Tarski-Class W`. -/
theorem th8 {W X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hXtr : ORDINAL1.isEpsilonTransitive X)
    (hXW : X ∈ CLASSES1.TarskiClass W) :
    X ⊆ CLASSES1.TarskiClass W :=
  th7 (lm1 hEx).1 hXtr hXW

/-- `CLASSES2:9` — `W is Tarski → On W = card W`. -/
theorem th9 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) :
    ORDINAL1.On W = CARD_1.card W := by
  have hOn_ord : ORDINAL1.isOrdinal (ORDINAL1.On W) := by
    refine ORDINAL1.th19 fun x hx => ?_
    have ⟨hxW, hxOrd⟩ := (ORDINAL1.def9 W x).mp hx
    refine ⟨hxOrd, fun y hy => ?_⟩
    exact (ORDINAL1.def9 W y).mpr ⟨(th5 hW hxOrd hxW).2 y hy, ORDINAL1.th13 hxOrd hy⟩
  have hsub1 : ORDINAL1.On W ⊆ CARD_1.card W := by
    refine ord_sub_of_not_mem hOn_ord (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)) ?_
    intro hmem
    have hcW : CARD_1.card W ∈ W := ((ORDINAL1.def9 W _).mp hmem).1
    have hlt := (th1 hW.1 hcW).2
    rw [CARD_1.card_of_cardinal (CARD_1.card_isCardinal W)] at hlt
    exact ORDINAL1.not_mem_self _ hlt
  have hsub2 : CARD_1.card W ⊆ ORDINAL1.On W := Classical.byContradiction fun hnot => by
    have hlt : ORDINAL1.On W ∈ CARD_1.card W :=
      ord_mem_of_not_sub (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)) hOn_ord hnot
    have hOn_sub : ORDINAL1.On W ⊆ W := ORDINAL2.th7 W
    rcases hW.2.2 (ORDINAL1.On W) hOn_sub with heq | hmem
    · have hceq : CARD_1.card (ORDINAL1.On W) = CARD_1.card W := (CARD_1.th5 _ _).mp heq
      have hcard_le : CARD_1.card (ORDINAL1.On W) ⊆ ORDINAL1.On W := card_sub_ord hOn_ord
      rw [hceq] at hcard_le
      exact ORDINAL1.not_mem_self _ (hcard_le _ hlt)
    · exact ORDINAL1.not_mem_self _ ((ORDINAL1.def9 W _).mpr ⟨hmem, hOn_ord⟩)
  exact def10_mp hsub1 hsub2

/-- `CLASSES2:10` — `On (Tarski-Class W) = card (Tarski-Class W)`. -/
theorem th10 {W : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass W) :
    ORDINAL1.On (CLASSES1.TarskiClass W) = CARD_1.card (CLASSES1.TarskiClass W) :=
  th9 (lm1 hEx)

/-- `CLASSES2:11` — `W is Tarski ∧ X ∈ W → card X ∈ W`. -/
theorem th11 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hX : X ∈ W) :
    CARD_1.card X ∈ W := by
  have hlt : CARD_1.card X ∈ CARD_1.card W := (th1 hW.1 hX).2
  rw [← th9 hW] at hlt
  exact ((ORDINAL1.def9 W _).mp hlt).1

/-- `CLASSES2:12` — `X ∈ Tarski-Class W → card X ∈ Tarski-Class W`. -/
theorem th12 {W X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hX : X ∈ CLASSES1.TarskiClass W) :
    CARD_1.card X ∈ CLASSES1.TarskiClass W :=
  th11 (lm1 hEx) hX

/-- `CLASSES2:13` — `W is Tarski ∧ x ∈ card W → x ∈ W`. -/
theorem th13 {W x : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hx : x ∈ CARD_1.card W) : x ∈ W := by
  rw [← th9 hW] at hx
  exact ((ORDINAL1.def9 W x).mp hx).1

/-- `CLASSES2:14` — `x ∈ card (Tarski-Class W) → x ∈ Tarski-Class W`. -/
theorem th14 {W x : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hx : x ∈ CARD_1.card (CLASSES1.TarskiClass W)) :
    x ∈ CLASSES1.TarskiClass W :=
  th13 (lm1 hEx) hx

/-- `CLASSES2:15` — `W is Tarski ∧ m ∈ card W → m ∈ W` (for cardinal `m`). -/
theorem th15 {W m : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (_hm : CARD_1.isCardinal m) (h : m ∈ CARD_1.card W) : m ∈ W :=
  th13 hW h

/-- `CLASSES2:16` — `m ∈ card (Tarski-Class W) → m ∈ Tarski-Class W` (for cardinal `m`). -/
theorem th16 {W m : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hm : CARD_1.isCardinal m)
    (h : m ∈ CARD_1.card (CLASSES1.TarskiClass W)) : m ∈ CLASSES1.TarskiClass W :=
  th15 (lm1 hEx) hm h

/-- `CLASSES2:17` — `W is Tarski ∧ m ∈ W → m ⊆ W` (for cardinal `m`). -/
theorem th17 {W m : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hm : CARD_1.isCardinal m) (h : m ∈ W) : m ⊆ W :=
  (th5 hW (CARD_1.cardinal_isOrdinal hm) h).2

/-- `CLASSES2:18` — `m ∈ Tarski-Class W → m ⊆ Tarski-Class W` (for cardinal `m`). -/
theorem th18 {W m : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hm : CARD_1.isCardinal m)
    (h : m ∈ CLASSES1.TarskiClass W) : m ⊆ CLASSES1.TarskiClass W :=
  th17 (lm1 hEx) hm h

/-- `CLASSES2:19` — `W is Tarski → card W is limit_ordinal`. -/
theorem th19 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) :
    ORDINAL1.isLimitOrdinal (CARD_1.card W) := by
  refine (ORDINAL1.th28 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W))).mpr ?_
  intro A hAW
  have hA : ORDINAL1.isOrdinal A :=
    ORDINAL1.th13 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)) hAW
  have hAW' : A ∈ W := th13 hW hAW
  have hsW : ORDINAL1.succ A ∈ W := (th5 hW hA hAW').1
  rw [← th9 hW]
  exact (ORDINAL1.def9 W _).mpr ⟨hsW, ORDINAL1.th17 hA⟩

/-- `CLASSES2:20` — `W is Tarski ∧ W ≠ ∅ → card W ≠ ∅ ∧ card W is limit_ordinal`. -/
theorem th20 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) (hne : W ≠ (∅ : TarskiSet.{u})) :
    CARD_1.card W ≠ (∅ : TarskiSet.{u}) ∧ ORDINAL1.isLimitOrdinal (CARD_1.card W) :=
  ⟨fun h0 => hne ((card_eq_empty_iff W).mp h0), th19 hW⟩

/-- `CLASSES2:21` — `card (Tarski-Class W) ≠ ∅ ∧ card (Tarski-Class W) is limit_ordinal`. -/
theorem th21 {W : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass W) :
    CARD_1.card (CLASSES1.TarskiClass W) ≠ (∅ : TarskiSet.{u}) ∧
      ORDINAL1.isLimitOrdinal (CARD_1.card (CLASSES1.TarskiClass W)) :=
  th20 (lm1 hEx) (CLASSES1.TarskiClass_nonempty hEx)

/-- `CLASSES2:22` — `W is Tarski ∧ (X ∈ W ∧ W is ε-transitive ∨ X ∈ W ∧ X ⊆ W ∨ card X ∈ card W ∧ X ⊆ W) → Funcs(X, W) ⊆ W`. -/
theorem th22 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W)
    (h : (X ∈ W ∧ ORDINAL1.isEpsilonTransitive W) ∨
         (X ∈ W ∧ X ⊆ W) ∨
         (CARD_1.card X ∈ CARD_1.card W ∧ X ⊆ W)) :
    FUNCT_2.Funcs X W ⊆ W := by
  have hcard : CARD_1.card X ∈ CARD_1.card W := by
    rcases h with ⟨hXW, _⟩ | ⟨hXW, _⟩ | ⟨hc, _⟩
    · exact (th1 hW.1 hXW).2
    · exact (th1 hW.1 hXW).2
    · exact hc
  have hXsub : X ⊆ W := by
    rcases h with ⟨hXW, hWtr⟩ | ⟨_, hsub⟩ | ⟨_, hsub⟩
    · exact hWtr X hXW
    · exact hsub
    · exact hsub
  intro z hz
  obtain ⟨f, hf, hzf, hdom, hrng⟩ := (FUNCT_2.def2 X W z).mp hz
  rw [hzf]
  have hfsub : f ⊆ W := fun p hp => by
    obtain ⟨a, b, rfl⟩ := hf.1 p hp
    have ha : a ∈ X := hdom ▸ (RELAT_1.dom_iff f a).mpr ⟨b, hp⟩
    have hb : b ∈ W := hrng b ((RELAT_1.rng_iff f b).mpr ⟨a, hp⟩)
    exact th3 hW (hXsub a ha) hb
  have hfcard : CARD_1.card f = CARD_1.card X := by
    obtain ⟨g, hg, hgd, hgv⟩ := FUNCT_1.sch_Lambda X (fun x => TARSKI.pair x (FUNCT_1.apply f x))
    have hg11 : FUNCT_1.isOneToOne g := by
      intro x1 x2 hx1 hx2 heq
      rw [hgv x1 (hgd ▸ hx1), hgv x2 (hgd ▸ hx2)] at heq
      exact (XTUPLE_0.th1 heq).1
    have hgrng : RELAT_1.rng g = f := by
      apply eq_of_mem; intro p
      constructor
      · intro hp
        obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hg.2).mp hp
        rw [hgv x (hgd ▸ hxd)]
        exact (FUNCT_1.th1 hf.2).mpr ⟨hdom.symm ▸ (hgd ▸ hxd), rfl⟩
      · intro hp
        obtain ⟨a, b, rfl⟩ := hf.1 p hp
        have ha : a ∈ RELAT_1.dom f := (RELAT_1.dom_iff f a).mpr ⟨b, hp⟩
        have hfa : FUNCT_1.apply f a = b := ((FUNCT_1.th1 hf.2).mp hp).2.symm
        exact (FUNCT_1.def3 hg.2).mpr ⟨a, hgd.symm ▸ (hdom ▸ ha), by rw [hgv a (hdom ▸ ha), hfa]⟩
    exact ((CARD_1.th5 f X).mp (WELLORD2.are_equipotent_symm
      ((WELLORD2.are_equipotent_fun X f).mpr ⟨g, hg, hg11, hgd, hgrng⟩)))
  rcases hW.2.2 f hfsub with heq | hmem
  · have : CARD_1.card X = CARD_1.card W := hfcard.symm.trans ((CARD_1.th5 f W).mp heq)
    rw [this] at hcard
    exact (ORDINAL1.not_mem_self _ hcard).elim
  · exact hmem

/-- `CLASSES2:23` — `Funcs(X, Tarski-Class W) ⊆ Tarski-Class W`. -/
theorem th23 {W X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W)
    (h : (X ∈ CLASSES1.TarskiClass W ∧ ORDINAL1.isEpsilonTransitive W) ∨
         (X ∈ CLASSES1.TarskiClass W ∧ X ⊆ CLASSES1.TarskiClass W) ∨
         (CARD_1.card X ∈ CARD_1.card (CLASSES1.TarskiClass W) ∧ X ⊆ CLASSES1.TarskiClass W)) :
    FUNCT_2.Funcs X (CLASSES1.TarskiClass W) ⊆ CLASSES1.TarskiClass W := by
  rcases h with ⟨hX, hWtr⟩ | h2 | h3
  · exact th22 (lm1 hEx) (Or.inl ⟨hX, CLASSES1.th23 hEx hWtr⟩)
  · exact th22 (lm1 hEx) (Or.inr (Or.inl h2))
  · exact th22 (lm1 hEx) (Or.inr (Or.inr h3))

/-! ## `Th24`–`Th45` — `Rank`, `the_rank_of`, and Tarski classes -/

/-- `CLASSES2:24` — If `dom L` is a limit ordinal and `L.A = Rank A` for all `A ∈ dom L`, then `Rank (dom L) = Union L`. -/
theorem th24 {L : TarskiSet.{u}}
    (hL : ORDINAL1.isTSequence L)
    (hlim : ORDINAL1.isLimitOrdinal (RELAT_1.dom L))
    (hval : ∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom L → FUNCT_1.apply L A = CLASSES1.Rank A) :
    CLASSES1.Rank (RELAT_1.dom L) = CARD_3.Union L := by
  have hdomOrd : ORDINAL1.isOrdinal (RELAT_1.dom L) := hL.2
  by_cases h0 : RELAT_1.dom L = (∅ : TarskiSet.{u})
  · rw [h0, CLASSES1.th29, CARD_3.def4]
    have hrng0 : RELAT_1.rng L = (∅ : TarskiSet.{u}) := (RELAT_1.th42 hL.1.1).mp h0
    rw [hrng0, ZFMISC_1.th2]
  · apply eq_of_mem; intro x
    rw [CLASSES1.th31 hdomOrd h0 hlim x, CARD_3.def4, TARSKI.def4]
    constructor
    · rintro ⟨A, hAOrd, hAdom, hxA⟩
      refine ⟨FUNCT_1.apply L A, ?_, FUNCT_1.th3 hL.1.2 hAdom⟩
      rw [hval A hAOrd hAdom]; exact hxA
    · rintro ⟨Y, hxY, hYrng⟩
      obtain ⟨A, hAdom, rfl⟩ := (FUNCT_1.def3 hL.1.2).mp hYrng
      have hAOrd : ORDINAL1.isOrdinal A := ORDINAL1.th13 hdomOrd hAdom
      refine ⟨A, hAOrd, hAdom, ?_⟩
      rw [← hval A hAOrd hAdom]; exact hxY

/-- `CLASSES2:Lm2` — Base case `A = ∅` for `Th25`. -/
theorem lm2 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W)
    (h0 : (∅ : TarskiSet.{u}) ∈ ORDINAL1.On W) :
    CARD_1.card (CLASSES1.Rank (∅ : TarskiSet.{u})) ∈ CARD_1.card W ∧
      CLASSES1.Rank (∅ : TarskiSet.{u}) ∈ W := by
  rw [CLASSES1.th29, CARD_1.th27]
  have h0W : (∅ : TarskiSet.{u}) ∈ W := ((ORDINAL1.def9 W ∅).mp h0).1
  rw [th9 hW] at h0
  exact ⟨h0, h0W⟩

/-- `CLASSES2:Lm3` — Successor step for `Th25`. -/
theorem lm3 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (ih : ∀ W, CLASSES1.isTarski W → A ∈ ORDINAL1.On W →
      CARD_1.card (CLASSES1.Rank A) ∈ CARD_1.card W ∧ CLASSES1.Rank A ∈ W) :
    ∀ W, CLASSES1.isTarski W → ORDINAL1.succ A ∈ ORDINAL1.On W →
      CARD_1.card (CLASSES1.Rank (ORDINAL1.succ A)) ∈ CARD_1.card W ∧
        CLASSES1.Rank (ORDINAL1.succ A) ∈ W := by
  intro W hW hsA
  have hAOn : A ∈ ORDINAL1.On W := by
    rw [th9 hW] at hsA ⊢
    exact ORDINAL1.th10 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)).1
      (ORDINAL1.th6 A) hsA
  have hRA : CLASSES1.Rank A ∈ W := (ih W hW hAOn).2
  have hbool : ZFMISC_1.bool (CLASSES1.Rank A) ∈ W := hW.2.1 _ hRA
  rw [CLASSES1.th30 hA]
  exact ⟨(th1 hW.1 hbool).2, hbool⟩

/-- `CLASSES2:Lm4` — Limit step for `Th25`. -/
theorem lm4 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (hne : A ≠ (∅ : TarskiSet.{u})) (hlim : ORDINAL1.isLimitOrdinal A)
    (ih : ∀ B, ORDINAL1.isOrdinal B → B ∈ A →
      ∀ W, CLASSES1.isTarski W → B ∈ ORDINAL1.On W →
        CARD_1.card (CLASSES1.Rank B) ∈ CARD_1.card W ∧ CLASSES1.Rank B ∈ W) :
    ∀ W, CLASSES1.isTarski W → A ∈ ORDINAL1.On W →
      CARD_1.card (CLASSES1.Rank A) ∈ CARD_1.card W ∧ CLASSES1.Rank A ∈ W := by
  intro W hW hAOn
  have hAW : A ∈ W := ((ORDINAL1.def9 W A).mp hAOn).1
  obtain ⟨L, hLfun, hLdom, hLval⟩ := FUNCT_1.sch_Lambda A CLASSES1.Rank
  have hLts : ORDINAL1.isTSequence L := ⟨hLfun, by show ORDINAL1.isOrdinal (RELAT_1.dom L); rw [hLdom]; exact hA⟩
  obtain ⟨F, hFfun, hFdom, hFval⟩ := FUNCT_1.sch_Lambda A (fun x => CARD_1.card (ZFMISC_1.bool (FUNCT_1.apply L x)))
  have hFcf : CARD_3.isCardinalFunction F := by
    refine ⟨hFfun, fun x hx => ?_⟩
    rw [hFval x (hFdom ▸ hx)]; exact CARD_1.card_isCardinal _
  have hprod_sub : CARD_3.product F ⊆ FUNCT_2.Funcs A W := by
    intro x hx
    obtain ⟨f, hffun, hxf, hfdom, hfval⟩ := (CARD_3.def5 hFfun x).mp hx
    rw [hxf]
    refine (FUNCT_2.def2 A W f).mpr ⟨f, hffun, rfl, hfdom.trans hFdom, ?_⟩
    intro z hz
    obtain ⟨y, hydom, rfl⟩ := (FUNCT_1.def3 hffun.2).mp hz
    have hyA : y ∈ A := hFdom ▸ (hfdom ▸ hydom)
    have hyOrd : ORDINAL1.isOrdinal y := ORDINAL1.th13 hA hyA
    have hyW : y ∈ W := hW.1 A y hAW (hA.1 y hyA)
    have hyOn : y ∈ ORDINAL1.On W := (ORDINAL1.def9 W y).mpr ⟨hyW, hyOrd⟩
    have hLy : FUNCT_1.apply L y ∈ W := by
      rw [hLval y hyA]; exact (ih y hyOrd hyA W hW hyOn).2
    have hcb_sub : CARD_1.card (ZFMISC_1.bool (FUNCT_1.apply L y)) ⊆ W :=
      th17 hW (CARD_1.card_isCardinal _) (th11 hW (hW.2.1 _ hLy))
    have hfy : FUNCT_1.apply f y ∈ FUNCT_1.apply F y := hfval y (hfdom ▸ hydom)
    rw [hFval y hyA] at hfy
    exact hcb_sub _ hfy
  have hAsubW : A ⊆ W := (th5 hW hA hAW).2
  have hPF_le : CARD_3.Product F ⊆ CARD_1.card W := by
    have h1 : CARD_3.product F ⊆ W := fun z hz => th22 hW (Or.inr (Or.inl ⟨hAW, hAsubW⟩)) z (hprod_sub z hz)
    exact CARD_1.th11 h1
  have hdomCL : RELAT_1.dom (CARD_3.Card L) = RELAT_1.dom F := by
    rw [(CARD_3.def2 L).1, hLdom, hFdom]
  have hsum_lt : CARD_3.Sum (CARD_3.Card L) ∈ CARD_3.Product F := by
    refine CARD_3.th41 (CARD_3.Card_isCardinalFunction L) hFcf hdomCL ?_
    intro x hx
    have hxL : x ∈ RELAT_1.dom L := (CARD_3.def2 L).1 ▸ hx
    have hxA : x ∈ A := hLdom ▸ hxL
    rw [(CARD_3.def2 L).2 x hxL, hFval x hxA]
    exact CARD_1.th14 (FUNCT_1.apply L x)
  have hRA_eq : CLASSES1.Rank A = CARD_3.Union L := by
    have h1 := th24 hLts (hLdom.symm ▸ hlim) (fun B _ hB => hLval B (hLdom ▸ hB))
    rwa [hLdom] at h1
  have hcard_le_sum : CARD_1.card (CLASSES1.Rank A) ⊆ CARD_3.Sum (CARD_3.Card L) := by
    rw [hRA_eq]; exact CARD_3.th39 hLfun
  have hcard_lt_PF : CARD_1.card (CLASSES1.Rank A) ∈ CARD_3.Product F :=
    ORDINAL1.th12 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)).1
      (CARD_1.cardinal_isOrdinal (CARD_3.Sum_isCardinal _))
      (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
      hcard_le_sum hsum_lt
  have hcard_lt_W : CARD_1.card (CLASSES1.Rank A) ∈ CARD_1.card W := hPF_le _ hcard_lt_PF
  have hRA_sub : CLASSES1.Rank A ⊆ W := by
    intro x hx
    obtain ⟨B, hBOrd, hBA, hxB⟩ := (CLASSES1.th31 hA hne hlim x).mp hx
    have hBW : B ∈ W := hW.1 A B hAW (hA.1 B hBA)
    have hRBW : CLASSES1.Rank B ∈ W := (ih B hBOrd hBA W hW ((ORDINAL1.def9 W B).mpr ⟨hBW, hBOrd⟩)).2
    exact th7 hW.1 (CLASSES1.Rank_isEpsilonTransitive hBOrd) hRBW x hxB
  have hRAW : CLASSES1.Rank A ∈ W := by
    rcases hW.2.2 (CLASSES1.Rank A) hRA_sub with heq | hmem
    · have : CARD_1.card (CLASSES1.Rank A) = CARD_1.card W := (CARD_1.th5 _ _).mp heq
      rw [this] at hcard_lt_W
      exact (ORDINAL1.not_mem_self _ hcard_lt_W).elim
    · exact hmem
  exact ⟨hcard_lt_W, hRAW⟩

/-- `CLASSES2:25` — `W is Tarski ∧ A ∈ On W → card (Rank A) ∈ card W ∧ Rank A ∈ W`. -/
theorem th25 {W A : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hA : ORDINAL1.isOrdinal A) (hAOn : A ∈ ORDINAL1.On W) :
    CARD_1.card (CLASSES1.Rank A) ∈ CARD_1.card W ∧ CLASSES1.Rank A ∈ W := by
  have hP : ∀ B, ORDINAL1.isOrdinal B →
      ∀ V, CLASSES1.isTarski V → B ∈ ORDINAL1.On V →
        CARD_1.card (CLASSES1.Rank B) ∈ CARD_1.card V ∧ CLASSES1.Rank B ∈ V := by
    refine fun B hB => ORDINAL2.sch_OrdinalInd
      (fun X => ∀ V, CLASSES1.isTarski V → X ∈ ORDINAL1.On V →
        CARD_1.card (CLASSES1.Rank X) ∈ CARD_1.card V ∧ CLASSES1.Rank X ∈ V)
      (fun V hV h0 => lm2 hV h0)
      (fun X hX ih => lm3 hX ih)
      (fun X hX hne hlim ih => lm4 hX hne hlim (fun B _ hBX => ih B hBX)) B hB
  exact hP A hA W hW hAOn

/-- `CLASSES2:26` — `A ∈ On (Tarski-Class W) → card (Rank A) ∈ card (Tarski-Class W) ∧ Rank A ∈ Tarski-Class W`. -/
theorem th26 {W A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hA : ORDINAL1.isOrdinal A)
    (hAOn : A ∈ ORDINAL1.On (CLASSES1.TarskiClass W)) :
    CARD_1.card (CLASSES1.Rank A) ∈ CARD_1.card (CLASSES1.TarskiClass W) ∧
      CLASSES1.Rank A ∈ CLASSES1.TarskiClass W :=
  th25 (lm1 hEx) hA hAOn

/-- `CLASSES2:27` — `W is Tarski → Rank (card W) ⊆ W`. -/
theorem th27 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) :
    CLASSES1.Rank (CARD_1.card W) ⊆ W := by
  by_cases h0 : W = (∅ : TarskiSet.{u})
  · rw [h0, CARD_1.th27, CLASSES1.th29]
  · have hcOrd : ORDINAL1.isOrdinal (CARD_1.card W) := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)
    have hlim : ORDINAL1.isLimitOrdinal (CARD_1.card W) := th19 hW
    have hcne : CARD_1.card W ≠ (∅ : TarskiSet.{u}) := (th20 hW h0).1
    intro x hx
    obtain ⟨A, hAOrd, hAcW, hxA⟩ := (CLASSES1.th31 hcOrd hcne hlim x).mp hx
    have hAOn : A ∈ ORDINAL1.On W := (th9 hW).symm ▸ hAcW
    have hRAW : CLASSES1.Rank A ∈ W := (th25 hW hAOrd hAOn).2
    exact th7 hW.1 (CLASSES1.Rank_isEpsilonTransitive hAOrd) hRAW x hxA

/-- `CLASSES2:28` — `Rank (card (Tarski-Class W)) ⊆ Tarski-Class W`. -/
theorem th28 {W : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass W) :
    CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W)) ⊆ CLASSES1.TarskiClass W :=
  th27 (lm1 hEx)

/-- Shared Koenig helper for `Th29` and `Th36`:
if `W` is Tarski, `LL ⊆ On W`, and `card LL ∈ card W`, then `union LL` is an ordinal and `union LL ∈ card W`. -/
private theorem union_on_in_card {W LL : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hLLsub : LL ⊆ ORDINAL1.On W)
    (hLLcard : CARD_1.card LL ∈ CARD_1.card W) :
    ORDINAL1.isOrdinal (TARSKI.union LL) ∧ TARSKI.union LL ∈ CARD_1.card W := by
  have hULL_ord : ORDINAL1.isOrdinal (TARSKI.union LL) := by
    refine ORDINAL1.th19 fun Z hZ => ?_
    obtain ⟨Y, hZY, hYLL⟩ := (TARSKI.def4 LL Z).mp hZ
    have hYOrd : ORDINAL1.isOrdinal Y := ((ORDINAL1.def9 W Y).mp (hLLsub Y hYLL)).2
    refine ⟨ORDINAL1.th13 hYOrd hZY, fun u hu => ?_⟩
    exact (TARSKI.def4 LL u).mpr ⟨Y, hYOrd.1 Z hZY u hu, hYLL⟩
  obtain ⟨ff, hff_fun, hff_dom, hff_val⟩ := FUNCT_1.sch_Lambda LL (fun x => CARD_1.card (ZFMISC_1.bool x))
  have hff_cf : CARD_3.isCardinalFunction ff := by
    refine ⟨hff_fun, fun x hx => ?_⟩
    rw [hff_val x (hff_dom ▸ hx)]; exact CARD_1.card_isCardinal _
  have hprod_sub : CARD_3.product ff ⊆ FUNCT_2.Funcs LL W := by
    intro x hx
    obtain ⟨g, hgfun, hxg, hgdom, hgval⟩ := (CARD_3.def5 hff_fun x).mp hx
    rw [hxg]
    refine (FUNCT_2.def2 LL W g).mpr ⟨g, hgfun, rfl, hgdom.trans hff_dom, ?_⟩
    intro y hy
    obtain ⟨a, hadom, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hy
    have haLL : a ∈ LL := hff_dom ▸ (hgdom ▸ hadom)
    have haW : a ∈ W := ((ORDINAL1.def9 W a).mp (hLLsub a haLL)).1
    have hcb_sub : CARD_1.card (ZFMISC_1.bool a) ⊆ W :=
      th17 hW (CARD_1.card_isCardinal _) (th11 hW (hW.2.1 a haW))
    have hga : FUNCT_1.apply g a ∈ FUNCT_1.apply ff a := hgval a (hgdom ▸ hadom)
    rw [hff_val a haLL] at hga
    exact hcb_sub _ hga
  have hLLW : LL ⊆ W := fun z hz => ORDINAL2.th7 W z (hLLsub z hz)
  have hPF_le : CARD_3.Product ff ⊆ CARD_1.card W := by
    have h1 : CARD_3.product ff ⊆ W := fun z hz =>
      th22 hW (Or.inr (Or.inr ⟨hLLcard, hLLW⟩)) z (hprod_sub z hz)
    exact CARD_1.th11 h1
  have hid_fun : FUNCT_1.isFunction (RELAT_1.id LL) := FUNCT_1.id_isFunction LL
  have hdomCL : RELAT_1.dom (CARD_3.Card (RELAT_1.id LL)) = RELAT_1.dom ff := by
    rw [(CARD_3.def2 _).1, RELAT_1.id_dom LL, hff_dom]
  have hsum_lt : CARD_3.Sum (CARD_3.Card (RELAT_1.id LL)) ∈ CARD_3.Product ff := by
    refine CARD_3.th41 (CARD_3.Card_isCardinalFunction _) hff_cf hdomCL ?_
    intro x hx
    have hxid : x ∈ RELAT_1.dom (RELAT_1.id LL) := (CARD_3.def2 _).1 ▸ hx
    have hxLL : x ∈ LL := RELAT_1.id_dom LL ▸ hxid
    rw [(CARD_3.def2 _).2 x hxid, FUNCT_1.th18 hxLL, hff_val x hxLL]
    exact CARD_1.th14 x
  have hUnion_id : CARD_3.Union (RELAT_1.id LL) = TARSKI.union LL := by
    rw [CARD_3.def4, RELAT_1.id_rng LL]
  have hcard_lt_W : CARD_1.card (TARSKI.union LL) ∈ CARD_1.card W := by
    have h1 : CARD_1.card (TARSKI.union LL) ⊆ CARD_3.Sum (CARD_3.Card (RELAT_1.id LL)) := by
      rw [← hUnion_id]; exact CARD_3.th39 hid_fun
    have h2 : CARD_1.card (TARSKI.union LL) ∈ CARD_3.Product ff :=
      ORDINAL1.th12 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)).1
        (CARD_1.cardinal_isOrdinal (CARD_3.Sum_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) h1 hsum_lt
    exact hPF_le _ h2
  have hULL_sub : TARSKI.union LL ⊆ CARD_1.card W := by
    intro z hz
    obtain ⟨Y, hZY, hYLL⟩ := (TARSKI.def4 LL z).mp hz
    have hYcW : Y ∈ CARD_1.card W := (th9 hW) ▸ hLLsub Y hYLL
    exact (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)).1 Y hYcW z hZY
  have hULL_ne : TARSKI.union LL ≠ CARD_1.card W := fun heq => by
    rw [heq, CARD_1.card_of_cardinal (CARD_1.card_isCardinal W)] at hcard_lt_W
    exact ORDINAL1.not_mem_self _ hcard_lt_W
  exact ⟨hULL_ord, ORDINAL1.th11 hULL_ord.1
    (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)) ⟨hULL_sub, hULL_ne⟩⟩

/-- `CLASSES2:29` — `W is Tarski ∧ W is ε-transitive ∧ X ∈ W → the_rank_of X ∈ W`. -/
theorem th29 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hWtr : ORDINAL1.isEpsilonTransitive W) (hXW : X ∈ W) :
    CLASSES1.theRankOf X ∈ W := Classical.byContradiction fun hnot => by
  let P : TarskiSet.{u} → Prop := fun A => ∃ X0, A = CLASSES1.theRankOf X0 ∧ X0 ∈ W ∧ A ∉ W
  obtain ⟨A, hAOrd, ⟨X0, hAeq, hX0W, hAnW⟩, hAmin⟩ :=
    ORDINAL1.sch_OrdinalMin P ⟨CLASSES1.theRankOf X, CLASSES1.theRankOf_isOrdinal X, X, rfl, hXW, hnot⟩
  let LL := CLASSES1.sep (ORDINAL1.On W) (fun α => ∃ Y, Y ∈ X0 ∧ α = CLASSES1.theRankOf Y)
  have hLLsub : LL ⊆ ORDINAL1.On W := fun z hz =>
    ((Classical.choose_spec (CLASSES1.sep_exists _ _) z).mp hz).1
  obtain ⟨f, hffun, hfdom, hfval⟩ := FUNCT_1.sch_Lambda X0 CLASSES1.theRankOf
  have hLLrng : LL ⊆ RELAT_1.rng f := fun α hα => by
    obtain ⟨_, Y, hYX0, rfl⟩ := (Classical.choose_spec (CLASSES1.sep_exists _ _) α).mp hα
    exact (FUNCT_1.def3 hffun.2).mpr ⟨Y, hfdom.symm ▸ hYX0, (hfval Y hYX0).symm⟩
  have hLLcard_le : CARD_1.card LL ⊆ CARD_1.card X0 :=
    (CARD_1.th12 LL X0).mpr ⟨f, hffun, hfdom, hLLrng⟩
  have hLLcard : CARD_1.card LL ∈ CARD_1.card W :=
    ORDINAL1.th12 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)).1
      (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
      (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) hLLcard_le (th1 hW.1 hX0W).2
  have ⟨hULL_ord, hULL_lt⟩ := union_on_in_card hW hLLsub hLLcard
  have hX0subW : X0 ⊆ W := hWtr X0 hX0W
  have hA_le : A ⊆ ORDINAL1.succ (TARSKI.union LL) := by
    rw [hAeq]
    refine (CLASSES1.th69 (ORDINAL1.th17 hULL_ord)).mpr ?_
    intro Y hYX0
    have hrY_lt_A : CLASSES1.theRankOf Y ∈ A := by
      rw [hAeq]; exact CLASSES1.th68 hYX0
    have hrY_in_W : CLASSES1.theRankOf Y ∈ W := Classical.byContradiction fun hrYnW => by
      have hAle : A ⊆ CLASSES1.theRankOf Y :=
        hAmin _ (CLASSES1.theRankOf_isOrdinal Y) ⟨Y, rfl, hX0subW Y hYX0, hrYnW⟩
      exact ORDINAL1.not_mem_self _ (hAle _ hrY_lt_A)
    have hrY_in_LL : CLASSES1.theRankOf Y ∈ LL :=
      (Classical.choose_spec (CLASSES1.sep_exists _ _) _).mpr
        ⟨(ORDINAL1.def9 W _).mpr ⟨hrY_in_W, CLASSES1.theRankOf_isOrdinal Y⟩, Y, hYX0, rfl⟩
    have hrY_sub : CLASSES1.theRankOf Y ⊆ TARSKI.union LL := ZFMISC_1.th74 hrY_in_LL
    exact (ORDINAL1.th22 (CLASSES1.theRankOf_isOrdinal Y) hULL_ord).mpr hrY_sub
  have hsULL_lt : ORDINAL1.succ (TARSKI.union LL) ∈ CARD_1.card W :=
    (ORDINAL1.th28 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W))).mp (th19 hW) _ hULL_lt
  have hA_lt : A ∈ CARD_1.card W :=
    ORDINAL1.th12 hAOrd.1 (ORDINAL1.th17 hULL_ord)
      (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)) hA_le hsULL_lt
  exact hAnW (th13 hW hA_lt)

/-- `CLASSES2:30` — `W is Tarski ∧ W is ε-transitive → W ⊆ Rank (card W)`. -/
theorem th30 {W : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hWtr : ORDINAL1.isEpsilonTransitive W) :
    W ⊆ CLASSES1.Rank (CARD_1.card W) := by
  intro X hXW
  have hrW : CLASSES1.theRankOf X ∈ W := th29 hW hWtr hXW
  have hrcW : CLASSES1.theRankOf X ∈ CARD_1.card W :=
    (th9 hW) ▸ (ORDINAL1.def9 W _).mpr ⟨hrW, CLASSES1.theRankOf_isOrdinal X⟩
  exact (CLASSES1.th66 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W))).mpr hrcW

/-- `CLASSES2:31` — `W is Tarski ∧ W is ε-transitive → Rank (card W) = W`. -/
theorem th31 {W : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hWtr : ORDINAL1.isEpsilonTransitive W) :
    CLASSES1.Rank (CARD_1.card W) = W :=
  def10_mp (th27 hW) (th30 hW hWtr)

/-- `CLASSES2:32` — `W is Tarski ∧ A ∈ On W → card (Rank A) ⊆ card W`. -/
theorem th32 {W A : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hA : ORDINAL1.isOrdinal A) (hAOn : A ∈ ORDINAL1.On W) :
    CARD_1.card (CLASSES1.Rank A) ⊆ CARD_1.card W :=
  (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)).1 _ (th25 hW hA hAOn).1

/-- `CLASSES2:33` — `A ∈ On (Tarski-Class W) → card (Rank A) ⊆ card (Tarski-Class W)`. -/
theorem th33 {W A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hA : ORDINAL1.isOrdinal A)
    (hAOn : A ∈ ORDINAL1.On (CLASSES1.TarskiClass W)) :
    CARD_1.card (CLASSES1.Rank A) ⊆ CARD_1.card (CLASSES1.TarskiClass W) :=
  th32 (lm1 hEx) hA hAOn

/-- `CLASSES2:34` — `W is Tarski → card W = card (Rank (card W))`. -/
theorem th34 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) :
    CARD_1.card W = CARD_1.card (CLASSES1.Rank (CARD_1.card W)) := by
  have h1 : CARD_1.card (CLASSES1.Rank (CARD_1.card W)) ⊆ CARD_1.card W :=
    CARD_1.th11 (th27 hW)
  have h2 : CARD_1.card W ⊆ CARD_1.card (CLASSES1.Rank (CARD_1.card W)) := by
    have hsub := CLASSES1.th38 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W))
    have hc := CARD_1.th11 hsub
    rw [CARD_1.card_of_cardinal (CARD_1.card_isCardinal W)] at hc
    exact hc
  exact def10_mp h2 h1

/-- `CLASSES2:35` — `card (Tarski-Class W) = card (Rank (card (Tarski-Class W)))`. -/
theorem th35 {W : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass W) :
    CARD_1.card (CLASSES1.TarskiClass W) =
      CARD_1.card (CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W))) :=
  th34 (lm1 hEx)

/-- `CLASSES2:36` — `W is Tarski ∧ X ⊆ Rank (card W) → X ≈ Rank (card W) ∨ X ∈ Rank (card W)`. -/
theorem th36 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hX : X ⊆ CLASSES1.Rank (CARD_1.card W)) :
    TARSKI.are_equipotent X (CLASSES1.Rank (CARD_1.card W)) ∨
      X ∈ CLASSES1.Rank (CARD_1.card W) := by
  by_cases heq : TARSKI.are_equipotent X (CLASSES1.Rank (CARD_1.card W))
  · exact Or.inl heq
  · right
    have hcW_eq : CARD_1.card W = CARD_1.card (CLASSES1.Rank (CARD_1.card W)) := th34 hW
    have hcardX_lt : CARD_1.card X ∈ CARD_1.card W := by
      have hle : CARD_1.card X ⊆ CARD_1.card W := hcW_eq ▸ CARD_1.th11 hX
      have hne : CARD_1.card X ≠ CARD_1.card W := fun h =>
        heq ((CARD_1.th5 _ _).mpr (h.trans hcW_eq))
      exact card_lt_of_sub_ne hle hne
    let LL := CLASSES1.sep (ORDINAL1.On W) (fun α => ∃ Y, Y ∈ X ∧ α = CLASSES1.theRankOf Y)
    have hLLsub : LL ⊆ ORDINAL1.On W := fun z hz =>
      ((Classical.choose_spec (CLASSES1.sep_exists _ _) z).mp hz).1
    obtain ⟨f, hffun, hfdom, hfval⟩ := FUNCT_1.sch_Lambda X CLASSES1.theRankOf
    have hLLrng : LL ⊆ RELAT_1.rng f := fun α hα => by
      obtain ⟨_, Y, hYX, rfl⟩ := (Classical.choose_spec (CLASSES1.sep_exists _ _) α).mp hα
      exact (FUNCT_1.def3 hffun.2).mpr ⟨Y, hfdom.symm ▸ hYX, (hfval Y hYX).symm⟩
    have hLLcard : CARD_1.card LL ∈ CARD_1.card W :=
      ORDINAL1.th12 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)).1
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        ((CARD_1.th12 LL X).mpr ⟨f, hffun, hfdom, hLLrng⟩) hcardX_lt
    have ⟨hULL_ord, hULL_lt⟩ := union_on_in_card hW hLLsub hLLcard
    have hcOrd : ORDINAL1.isOrdinal (CARD_1.card W) := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)
    have hrX_le : CLASSES1.theRankOf X ⊆ ORDINAL1.succ (TARSKI.union LL) := by
      refine (CLASSES1.th69 (ORDINAL1.th17 hULL_ord)).mpr ?_
      intro Y hYX
      have hrY_lt : CLASSES1.theRankOf Y ∈ CARD_1.card W :=
        (CLASSES1.th66 hcOrd).mp (hX Y hYX)
      have hrY_LL : CLASSES1.theRankOf Y ∈ LL :=
        (Classical.choose_spec (CLASSES1.sep_exists _ _) _).mpr
          ⟨(th9 hW).symm ▸ hrY_lt, Y, hYX, rfl⟩
      exact (ORDINAL1.th22 (CLASSES1.theRankOf_isOrdinal Y) hULL_ord).mpr (ZFMISC_1.th74 hrY_LL)
    have hsULL_lt : ORDINAL1.succ (TARSKI.union LL) ∈ CARD_1.card W :=
      (ORDINAL1.th28 hcOrd).mp (th19 hW) _ hULL_lt
    have hrX_lt : CLASSES1.theRankOf X ∈ CARD_1.card W :=
      ORDINAL1.th12 (CLASSES1.theRankOf_isOrdinal X).1 (ORDINAL1.th17 hULL_ord)
        hcOrd hrX_le hsULL_lt
    exact (CLASSES1.th66 hcOrd).mpr hrX_lt

/-- `CLASSES2:37` — `X ⊆ Rank (card (Tarski-Class W)) → X ≈ Rank (card (Tarski-Class W)) ∨ X ∈ Rank (card (Tarski-Class W))`. -/
theorem th37 {W X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hX : X ⊆ CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W))) :
    TARSKI.are_equipotent X (CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W))) ∨
      X ∈ CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W)) :=
  th36 (lm1 hEx) hX

/-- `CLASSES2:38` — `W is Tarski → Rank (card W) is Tarski`. -/
theorem th38 {W : TarskiSet.{u}} (hW : CLASSES1.isTarski W) :
    CLASSES1.isTarski (CLASSES1.Rank (CARD_1.card W)) := by
  have hcOrd : ORDINAL1.isOrdinal (CARD_1.card W) := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)
  refine ⟨fun X Y hX hYX => CLASSES1.th41 hcOrd hYX hX, ?_, fun X hX => th36 hW hX⟩
  intro X hX
  have hlim : ORDINAL1.isLimitOrdinal (CARD_1.card W) := th19 hW
  have hcne : CARD_1.card W ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    rw [h0, CLASSES1.th29] at hX; exact (XBOOLE_0.empty_iff X).mp hX
  obtain ⟨A, hAOrd, hAcW, hXA⟩ := (CLASSES1.th31 hcOrd hcne hlim X).mp hX
  have hsA : ORDINAL1.succ A ∈ CARD_1.card W := (ORDINAL1.th28 hcOrd).mp hlim A hAcW
  exact (CLASSES1.th31 hcOrd hcne hlim _).mpr
    ⟨ORDINAL1.succ A, ORDINAL1.th17 hAOrd, hsA, (CLASSES1.th42 hAOrd).mp hXA⟩

/-- `CLASSES2:39` — `Rank (card (Tarski-Class W)) is Tarski`. -/
theorem th39 {W : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass W) :
    CLASSES1.isTarski (CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W))) :=
  th38 (lm1 hEx)

/-- `CLASSES2:40` — `X is ε-transitive ∧ A ∈ the_rank_of X → ∃ Y ∈ X, the_rank_of Y = A`. -/
theorem th40 {X A : TarskiSet.{u}}
    (hXtr : ORDINAL1.isEpsilonTransitive X) (hA : ORDINAL1.isOrdinal A)
    (hAX : A ∈ CLASSES1.theRankOf X) :
    ∃ Y, Y ∈ X ∧ CLASSES1.theRankOf Y = A := by
  let P : TarskiSet.{u} → Prop := fun B => ∃ Y, Y ∈ X ∧ B = CLASSES1.theRankOf Y ∧ A ⊆ B
  have hPex : ∃ B, ORDINAL1.isOrdinal B ∧ P B := Classical.byContradiction fun hnone => by
    have hle : CLASSES1.theRankOf X ⊆ A := (CLASSES1.th69 hA).mpr fun Y hYX =>
      Classical.byContradiction fun hnot =>
        hnone ⟨CLASSES1.theRankOf Y, CLASSES1.theRankOf_isOrdinal Y, Y, hYX, rfl,
          ord_sub_of_not_mem hA (CLASSES1.theRankOf_isOrdinal Y) hnot⟩
    exact ORDINAL1.not_mem_self A (hle A hAX)
  obtain ⟨B, hBOrd, ⟨Y, hYX, hBeq, hAB⟩, hBmin⟩ := ORDINAL1.sch_OrdinalMin P hPex
  by_cases hABeq : B = A
  · exact ⟨Y, hYX, hBeq.symm.trans hABeq⟩
  · have hABlt : A ∈ B := ORDINAL1.th11 hA.1 hBOrd ⟨hAB, fun h => hABeq h.symm⟩
    have hnot_all : ¬ ∀ Z, Z ∈ Y → CLASSES1.theRankOf Z ∈ A := fun hall => by
      have hle : CLASSES1.theRankOf Y ⊆ A := (CLASSES1.th69 hA).mpr hall
      rw [← hBeq] at hle
      exact ORDINAL1.not_mem_self A (hle A hABlt)
    have ⟨Z, hZY, hZnot⟩ : ∃ Z, Z ∈ Y ∧ CLASSES1.theRankOf Z ∉ A :=
      Classical.byContradiction fun h => hnot_all fun Z hZY =>
        Classical.byContradiction fun hnot => h ⟨Z, hZY, hnot⟩
    have hAZ : A ⊆ CLASSES1.theRankOf Z :=
      ord_sub_of_not_mem hA (CLASSES1.theRankOf_isOrdinal Z) hZnot
    have hZX : Z ∈ X := hXtr Y hYX Z hZY
    have hB_le_Z : B ⊆ CLASSES1.theRankOf Z :=
      hBmin _ (CLASSES1.theRankOf_isOrdinal Z) ⟨Z, hZX, rfl, hAZ⟩
    have hrZ_lt_B : CLASSES1.theRankOf Z ∈ B := hBeq.symm ▸ CLASSES1.th68 hZY
    exact (ORDINAL1.not_mem_self _ (hB_le_Z _ hrZ_lt_B)).elim

/-- `CLASSES2:41` — `X is ε-transitive → card (the_rank_of X) ⊆ card X`. -/
theorem th41 {X : TarskiSet.{u}} (hXtr : ORDINAL1.isEpsilonTransitive X) :
    CARD_1.card (CLASSES1.theRankOf X) ⊆ CARD_1.card X := by
  obtain ⟨f, hffun, hfdom, hfval⟩ := FUNCT_1.sch_Lambda X CLASSES1.theRankOf
  have hsub : CLASSES1.theRankOf X ⊆ RELAT_1.rng f := fun A hA => by
    have hAOrd : ORDINAL1.isOrdinal A := ORDINAL1.th13 (CLASSES1.theRankOf_isOrdinal X) hA
    obtain ⟨Y, hYX, hYA⟩ := th40 hXtr hAOrd hA
    exact (FUNCT_1.def3 hffun.2).mpr ⟨Y, hfdom.symm ▸ hYX, by rw [hfval Y hYX, hYA]⟩
  exact (CARD_1.th12 (CLASSES1.theRankOf X) X).mpr ⟨f, hffun, hfdom, hsub⟩

/-- `CLASSES2:42` — `W is Tarski ∧ X is ε-transitive ∧ X ∈ W → X ∈ Rank (card W)`. -/
theorem th42 {W X : TarskiSet.{u}}
    (hW : CLASSES1.isTarski W) (hXtr : ORDINAL1.isEpsilonTransitive X) (hXW : X ∈ W) :
    X ∈ CLASSES1.Rank (CARD_1.card W) := by
  have hcOrd : ORDINAL1.isOrdinal (CARD_1.card W) := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal W)
  have hr_card : CARD_1.card (CLASSES1.theRankOf X) ∈ CARD_1.card W :=
    ORDINAL1.th12 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)).1
      (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) hcOrd
      (th41 hXtr) (th1 hW.1 hXW).2
  have hr_lt : CLASSES1.theRankOf X ∈ CARD_1.card W := Classical.byContradiction fun hnot => by
    have hle : CARD_1.card W ⊆ CLASSES1.theRankOf X :=
      ord_sub_of_not_mem hcOrd (CLASSES1.theRankOf_isOrdinal X) hnot
    have hcle : CARD_1.card W ⊆ CARD_1.card (CLASSES1.theRankOf X) := by
      have h1 := CARD_1.th11 hle
      rw [CARD_1.card_of_cardinal (CARD_1.card_isCardinal W)] at h1; exact h1
    exact ORDINAL1.not_mem_self _ (hcle _ hr_card)
  exact (CLASSES1.th66 hcOrd).mpr hr_lt

/-- `CLASSES2:43` — `X is ε-transitive ∧ X ∈ Tarski-Class W → X ∈ Rank (card (Tarski-Class W))`. -/
theorem th43 {W X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hXtr : ORDINAL1.isEpsilonTransitive X)
    (hXW : X ∈ CLASSES1.TarskiClass W) :
    X ∈ CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W)) :=
  th42 (lm1 hEx) hXtr hXW

/-- `CLASSES2:44` — `W is ε-transitive → Rank (card (Tarski-Class W)) is_Tarski-Class_of W`. -/
theorem th44 {W : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hWtr : ORDINAL1.isEpsilonTransitive W) :
    CLASSES1.isTarskiClassOf (CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W))) W :=
  ⟨th43 hEx hWtr (CLASSES1.th2 hEx), th39 hEx⟩

/-- `CLASSES2:45` — `W is ε-transitive → Rank (card (Tarski-Class W)) = Tarski-Class W`. -/
theorem th45 {W : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass W) (hWtr : ORDINAL1.isEpsilonTransitive W) :
    CLASSES1.Rank (CARD_1.card (CLASSES1.TarskiClass W)) = CLASSES1.TarskiClass W :=
  def10_mp (th28 hEx) ((CLASSES1.def4 hEx).2 _ (th44 hEx hWtr))

/-! ## `Def1` (`universal`, `Universe`) and `Th46`–`Th61` -/

/-- `CLASSES2:def 1` — `IT is universal` iff `IT` is ε-transitive and Tarski. -/
def isUniversal (IT : TarskiSet.{u}) : Prop :=
  ORDINAL1.isEpsilonTransitive IT ∧ CLASSES1.isTarski IT

theorem def1 (IT : TarskiSet.{u}) :
    isUniversal IT ↔ ORDINAL1.isEpsilonTransitive IT ∧ CLASSES1.isTarski IT :=
  Iff.rfl

/-- Mode `Universe`: a universal non-empty set. -/
def isUniverse (U : TarskiSet.{u}) : Prop :=
  isUniversal U ∧ U ≠ (∅ : TarskiSet.{u})

/-- `CLASSES2:46` — `On U is Ordinal` for any Universe `U`. -/
theorem th46 {U : TarskiSet.{u}} (hU : isUniverse U) :
    ORDINAL1.isOrdinal (ORDINAL1.On U) := by
  rw [th9 hU.1.2]
  exact CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal U)

/-- `CLASSES2:47` — `X is ε-transitive → Tarski-Class X is universal`. -/
theorem th47 {X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass X) (hXtr : ORDINAL1.isEpsilonTransitive X) :
    isUniversal (CLASSES1.TarskiClass X) :=
  ⟨CLASSES1.th23 hEx hXtr, lm1 hEx⟩

/-- `CLASSES2:48` — `Tarski-Class U is Universe` for any Universe `U`. -/
theorem th48 {U : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass U) (hU : isUniverse U) :
    isUniverse (CLASSES1.TarskiClass U) :=
  ⟨th47 hEx hU.1.1, CLASSES1.TarskiClass_nonempty hEx⟩

/-- `CLASSES2:49` — `Tarski-Class A is universal` for any ordinal `A`. -/
theorem th49 {A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass A) (hA : ORDINAL1.isOrdinal A) :
    isUniversal (CLASSES1.TarskiClass A) :=
  th47 hEx hA.1

/-- `CLASSES2:50` — `U = Rank (On U)` for any Universe `U`. -/
theorem th50 {U : TarskiSet.{u}} (hU : isUniverse U) :
    U = CLASSES1.Rank (ORDINAL1.On U) := by
  rw [th9 hU.1.2, th31 hU.1.2 hU.1.1]

/-- `CLASSES2:51` — `On U ≠ ∅ ∧ On U is limit_ordinal` for any Universe `U`. -/
theorem th51 {U : TarskiSet.{u}} (hU : isUniverse U) :
    ORDINAL1.On U ≠ (∅ : TarskiSet.{u}) ∧ ORDINAL1.isLimitOrdinal (ORDINAL1.On U) := by
  rw [th9 hU.1.2]
  exact th20 hU.1.2 hU.2

/-- `CLASSES2:52` — Trichotomy of Universes: `U1 ∈ U2 ∨ U1 = U2 ∨ U2 ∈ U1`. -/
theorem th52 {U1 U2 : TarskiSet.{u}} (h1 : isUniverse U1) (h2 : isUniverse U2) :
    U1 ∈ U2 ∨ U1 = U2 ∨ U2 ∈ U1 := by
  have ho1 := th46 h1
  have ho2 := th46 h2
  rcases ORDINAL1.th14 ho1 ho2 with hlt | heq | hgt
  · left; rw [th50 h1, th50 h2]; exact (CLASSES1.th36 ho1 ho2).mp hlt
  · right; left; rw [th50 h1, th50 h2, heq]
  · right; right; rw [th50 h1, th50 h2]; exact (CLASSES1.th36 ho2 ho1).mp hgt

/-- `CLASSES2:53` — `U1 ⊆ U2 ∨ U2 ∈ U1`. -/
theorem th53 {U1 U2 : TarskiSet.{u}} (h1 : isUniverse U1) (h2 : isUniverse U2) :
    U1 ⊆ U2 ∨ U2 ∈ U1 := by
  rcases th52 h1 h2 with h | rfl | h
  · exact Or.inl (h2.1.1 U1 h)
  · exact Or.inl (fun _ hz => hz)
  · exact Or.inr h

/-- `CLASSES2:54` — `U1, U2 are_c=-comparable`. -/
theorem th54 {U1 U2 : TarskiSet.{u}} (h1 : isUniverse U1) (h2 : isUniverse U2) :
    XBOOLE_0.are_ccomparable U1 U2 := by
  rcases th53 h1 h2 with h | h
  · exact Or.inl h
  · exact Or.inr (h1.1.1 U2 h)

/-- `CLASSES2:55` — `U1 ∪ U2 is Universe ∧ U1 ∩ U2 is Universe`. -/
theorem th55 {U1 U2 : TarskiSet.{u}} (h1 : isUniverse U1) (h2 : isUniverse U2) :
    isUniverse (U1 ∪ U2) ∧ isUniverse (U1 ∩ U2) := by
  rcases th54 h1 h2 with h | h
  · rw [XBOOLE_1.th12 h, XBOOLE_1.th28 h]; exact ⟨h2, h1⟩
  · rw [XBOOLE_0.union_comm, XBOOLE_1.th12 h, XBOOLE_0.inter_comm, XBOOLE_1.th28 h]; exact ⟨h1, h2⟩

/-- `CLASSES2:56` — `∅ ∈ U` for any Universe `U`. -/
theorem th56 {U : TarskiSet.{u}} (hU : isUniverse U) : (∅ : TarskiSet.{u}) ∈ U := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hU.2
  exact hU.1.2.1 x ∅ hx XBOOLE_1.th2

/-- `CLASSES2:57` — `x ∈ U → {x} ∈ U`. -/
theorem th57 {U x : TarskiSet.{u}} (hU : isUniverse U) (hx : x ∈ U) :
    TARSKI.singleton x ∈ U :=
  (th2 hU.1.2 hx hx).1

/-- `CLASSES2:58` — `x ∈ U ∧ y ∈ U → {x, y} ∈ U ∧ [x, y] ∈ U`. -/
theorem th58 {U x y : TarskiSet.{u}} (hU : isUniverse U) (hx : x ∈ U) (hy : y ∈ U) :
    TARSKI.upair x y ∈ U ∧ TARSKI.pair x y ∈ U :=
  ⟨(th2 hU.1.2 hx hy).2, th3 hU.1.2 hx hy⟩

/-- `CLASSES2:59` — `X ∈ U → bool X ∈ U ∧ union X ∈ U ∧ meet X ∈ U`. -/
theorem th59 {U X : TarskiSet.{u}} (hU : isUniverse U) (hX : X ∈ U) :
    ZFMISC_1.bool X ∈ U ∧ TARSKI.union X ∈ U ∧ SETFAM_1.meet X ∈ U := by
  have hbool : ZFMISC_1.bool X ∈ U := hU.1.2.2.1 X hX
  have hunion : TARSKI.union X ∈ U := by
    have hrX : CLASSES1.theRankOf X ∈ CARD_1.card U :=
      (th9 hU.1.2) ▸ (ORDINAL1.def9 U _).mpr ⟨th29 hU.1.2 hU.1.1 hX, CLASSES1.theRankOf_isOrdinal X⟩
    have hUX_sub : TARSKI.union X ⊆ CLASSES1.Rank (CLASSES1.theRankOf X) := fun z hz => by
      obtain ⟨Y, hzY, hYX⟩ := (TARSKI.def4 X z).mp hz
      exact CLASSES1.Rank_isEpsilonTransitive (CLASSES1.theRankOf_isOrdinal X) Y
        ((CLASSES1.def8 X).1 Y hYX) z hzY
    have hrU : CLASSES1.Rank (CLASSES1.theRankOf X) ∈ U :=
      (th25 hU.1.2 (CLASSES1.theRankOf_isOrdinal X) ((th9 hU.1.2).symm ▸ hrX)).2
    exact hU.1.2.1 _ _ hrU hUX_sub
  have hmeet : SETFAM_1.meet X ∈ U := by
    by_cases hX0 : X = (∅ : TarskiSet.{u})
    · rw [hX0, SETFAM_1.th1]; exact th56 hU
    · obtain ⟨Y, hYX⟩ := XBOOLE_0.th7 hX0
      have hYU : Y ∈ U := hU.1.1 X hX Y hYX
      exact hU.1.2.1 Y (SETFAM_1.meet X) hYU (SETFAM_1.th3 hYX)
  exact ⟨hbool, hunion, hmeet⟩

/-- `CLASSES2:60` — `X ∈ U ∧ Y ∈ U → X ∪ Y ∈ U ∧ X ∩ Y ∈ U ∧ X \ Y ∈ U ∧ X \+\ Y ∈ U`. -/
theorem th60 {U X Y : TarskiSet.{u}} (hU : isUniverse U) (hX : X ∈ U) (hY : Y ∈ U) :
    X ∪ Y ∈ U ∧ X ∩ Y ∈ U ∧ X \ Y ∈ U ∧ XBOOLE_0.symmdiff X Y ∈ U := by
  have hu : X ∪ Y ∈ U := by
    have hp : TARSKI.upair X Y ∈ U := (th2 hU.1.2 hX hY).2
    have hun : TARSKI.union (TARSKI.upair X Y) ∈ U := (th59 hU hp).2.1
    rw [ZFMISC_1.th75] at hun; exact hun
  have hi : X ∩ Y ∈ U := hU.1.2.1 X (X ∩ Y) hX XBOOLE_1.th17
  have hd : X \ Y ∈ U := hU.1.2.1 X (X \ Y) hX XBOOLE_1.th36
  have hs : XBOOLE_0.symmdiff X Y ∈ U := hU.1.2.1 (X ∪ Y) _ hu (fun z hz => by
    rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
    · exact (XBOOLE_0.def3 X Y z).mpr (Or.inl ((XBOOLE_0.def5 X Y z).mp h1).1)
    · exact (XBOOLE_0.def3 X Y z).mpr (Or.inr ((XBOOLE_0.def5 Y X z).mp h2).1))
  exact ⟨hu, hi, hd, hs⟩

/-- `CLASSES2:61` — `X ∈ U ∧ Y ∈ U → [:X, Y:] ∈ U ∧ Funcs(X, Y) ∈ U`. -/
theorem th61 {U X Y : TarskiSet.{u}} (hU : isUniverse U) (hX : X ∈ U) (hY : Y ∈ U) :
    ZFMISC_1.product X Y ∈ U ∧ FUNCT_2.Funcs X Y ∈ U := by
  have hXY : X ∪ Y ∈ U := (th60 hU hX hY).1
  have hbb : ZFMISC_1.bool (ZFMISC_1.bool (X ∪ Y)) ∈ U := (th59 hU (th59 hU hXY).1).1
  have hprod : ZFMISC_1.product X Y ∈ U := by
    refine hU.1.2.1 _ _ hbb ?_
    intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X Y p).mp hp
    refine mem_bool_iff.mpr fun q hq => mem_bool_iff.mpr fun z hz => ?_
    rcases (upair_iff _ _ q).mp hq with rfl | rfl
    · rcases (upair_iff a b z).mp hz with hza | hzb
      · rw [hza]; exact (XBOOLE_0.def3 X Y a).mpr (Or.inl ha)
      · rw [hzb]; exact (XBOOLE_0.def3 X Y b).mpr (Or.inr hb)
    · rw [(singleton_iff a z).mp hz]
      exact (XBOOLE_0.def3 X Y a).mpr (Or.inl ha)
  have hfuncs : FUNCT_2.Funcs X Y ∈ U := by
    refine hU.1.2.1 (ZFMISC_1.bool (ZFMISC_1.product X Y)) _ (th59 hU hprod).1 ?_
    intro z hz
    obtain ⟨f, hf, hzf, hdom, hrng⟩ := (FUNCT_2.def2 X Y z).mp hz
    rw [hzf]
    refine mem_bool_iff.mpr fun p hp => ?_
    obtain ⟨a, b, rfl⟩ := hf.1 p hp
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff f a).mpr ⟨b, hp⟩,
      hrng b ((RELAT_1.rng_iff f b).mpr ⟨a, hp⟩)⟩
  exact ⟨hprod, hfuncs⟩

/-- Cluster registration: every Universe has a non-empty element (`bool ∅`). -/
theorem universe_has_nonempty_elem {U : TarskiSet.{u}} (hU : isUniverse U) :
    ∃ x, x ∈ U ∧ x ≠ (∅ : TarskiSet.{u}) :=
  ⟨ZFMISC_1.bool ∅, (th59 hU (th56 hU)).1, fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool ∅ := (mem_bool_iff (X := ∅) (Y := ∅)).mpr XBOOLE_1.th2
    rw [h0] at hm; exact (XBOOLE_0.empty_iff ∅).mp hm⟩

/-! ## `Def2` (`FinSETS`), `Lm5`, and `Th62`–`Th64` -/

/-- `CLASSES2:Lm5` — `omega is limit_ordinal`. -/
theorem lm5 : ORDINAL1.isLimitOrdinal (ORDINAL1.omega : TarskiSet.{u}) :=
  ORDINAL1.def11.2.2.1

/-- `CLASSES2:62` — `card (Rank omega) = card omega`. -/
theorem th62 : CARD_1.card (CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u})) =
    CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) := by
  obtain ⟨L, hLfun, hLdom, hLval⟩ := FUNCT_1.sch_Lambda ORDINAL1.omega CLASSES1.Rank
  have hLts : ORDINAL1.isTSequence L := ⟨hLfun, by show ORDINAL1.isOrdinal (RELAT_1.dom L); rw [hLdom]; exact ORDINAL1.def11.1⟩
  have hlin : ORDINAL1.isCLinear (RELAT_1.rng L) := by
    intro X Y hX hY
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hLfun.2).mp hX
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hLfun.2).mp hY
    have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 ORDINAL1.def11.1 (hLdom ▸ hx)
    have hyO : ORDINAL1.isOrdinal y := ORDINAL1.th13 ORDINAL1.def11.1 (hLdom ▸ hy)
    rw [hLval x (hLdom ▸ hx), hLval y (hLdom ▸ hy)]
    rcases ORDINAL1.th14 hxO hyO with hlt | heq | hgt
    · exact Or.inl ((CLASSES1.th37 hxO hyO).mp (hyO.1 x hlt))
    · rw [heq]; exact Or.inl (fun _ hz => hz)
    · exact Or.inr ((CLASSES1.th37 hyO hxO).mp (hxO.1 y hgt))
  have hcard_lt : ∀ Z, Z ∈ RELAT_1.rng L → CARD_1.card Z ∈ CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) := by
    intro Z hZ
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hLfun.2).mp hZ
    have hxN : ORDINAL1.isNatural x := (ORDINAL1.def12 x).mpr (hLdom ▸ hx)
    rw [hLval x (hLdom ▸ hx)]
    exact CARD_3.th42 (CARD_2.th67 hxN)
  have hReq : CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u}) = TARSKI.union (RELAT_1.rng L) := by
    rw [← CARD_3.def4]
    have h1 := th24 hLts (hLdom.symm ▸ lm5) (fun A _ hA => hLval A (hLdom ▸ hA))
    rwa [hLdom] at h1
  have hle1 : CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) ⊆
      CARD_1.card (CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u})) :=
    CARD_1.th11 (CLASSES1.th38 ORDINAL1.def11.1)
  have hle2 : CARD_1.card (CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u})) ⊆
      CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) := by
    rw [hReq]
    exact CARD_3.th46 (CARD_1.card_isCardinal _) hcard_lt hlin
  exact def10_mp hle2 hle1

/-- `CLASSES2:63` — `Rank omega is Tarski`. -/
theorem th63 : CLASSES1.isTarski (CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u})) := by
  have hom_ne : (ORDINAL1.omega : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff ∅).mp (h0 ▸ ORDINAL1.def11.2.1)
  refine ⟨fun X Y hX hYX => CLASSES1.th41 ORDINAL1.def11.1 hYX hX, ?_, ?_⟩
  · intro X hX
    obtain ⟨A, hAOrd, hAom, hXA⟩ := (CLASSES1.th31 ORDINAL1.def11.1 hom_ne lm5 X).mp hX
    have hsA : ORDINAL1.succ A ∈ ORDINAL1.omega :=
      (ORDINAL1.th28 ORDINAL1.def11.1).mp lm5 A hAom
    exact (CLASSES1.th31 ORDINAL1.def11.1 hom_ne lm5 _).mpr
      ⟨ORDINAL1.succ A, ORDINAL1.th17 hAOrd, hsA, (CLASSES1.th42 hAOrd).mp hXA⟩
  · intro X hX
    by_cases heq : TARSKI.are_equipotent X (CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u}))
    · exact Or.inl heq
    · right
      by_cases hX0 : X = (∅ : TarskiSet.{u})
      · rw [hX0]; exact CLASSES1.th38 ORDINAL1.def11.1 ∅ ORDINAL1.def11.2.1
      · have hcard_lt : CARD_1.card X ∈ ORDINAL1.omega := by
          have hle : CARD_1.card X ⊆ CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) :=
            th62 ▸ CARD_1.th11 hX
          have hne : CARD_1.card X ≠ CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) := fun h =>
            heq ((CARD_1.th5 _ _).mpr (h.trans th62.symm))
          have hlt := card_lt_of_sub_ne hle hne
          rwa [CARD_1.th47] at hlt
        have hXfin : FINSET_1.isFinite X := by
          obtain ⟨f, hf, _, hdom, hrng⟩ :=
            (WELLORD2.are_equipotent_fun (CARD_1.card X) X).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 X))
          exact ⟨f, hf, hrng, hdom.symm ▸ ((ORDINAL1.def12 _).mpr hcard_lt)⟩
        let P : TarskiSet.{u} → TarskiSet.{u} → Prop :=
          fun x y => CLASSES1.theRankOf y ⊆ CLASSES1.theRankOf x
        have htot : ∀ x y, P x y ∨ P y x := fun x y => by
          rcases ORDINAL1.th14 (CLASSES1.theRankOf_isOrdinal x) (CLASSES1.theRankOf_isOrdinal y) with h | h | h
          · exact Or.inr ((CLASSES1.theRankOf_isOrdinal y).1 _ h)
          · exact Or.inl (fun _ hz => by rw [h]; exact hz)
          · exact Or.inl ((CLASSES1.theRankOf_isOrdinal x).1 _ h)
        have htrans : ∀ x y z, P x y → P y z → P x z := fun _ _ _ h1 h2 u hu => h1 u (h2 u hu)
        obtain ⟨x, hxX, hxmax⟩ := CARD_2.sch_MaxFinSetElem hXfin P hX0 htot htrans
        have hAOrd := CLASSES1.theRankOf_isOrdinal x
        have hAom : CLASSES1.theRankOf x ∈ ORDINAL1.omega :=
          (CLASSES1.th66 ORDINAL1.def11.1).mp (hX x hxX)
        have hrX_le : CLASSES1.theRankOf X ⊆ ORDINAL1.succ (CLASSES1.theRankOf x) :=
          (CLASSES1.th69 (ORDINAL1.th17 hAOrd)).mpr fun Y hYX =>
            (ORDINAL1.th22 (CLASSES1.theRankOf_isOrdinal Y) hAOrd).mpr (hxmax Y hYX)
        have hsA : ORDINAL1.succ (CLASSES1.theRankOf x) ∈ ORDINAL1.omega :=
          (ORDINAL1.th28 ORDINAL1.def11.1).mp lm5 _ hAom
        have hrX_om : CLASSES1.theRankOf X ∈ ORDINAL1.omega :=
          ORDINAL1.th12 (CLASSES1.theRankOf_isOrdinal X).1 (ORDINAL1.th17 hAOrd)
            ORDINAL1.def11.1 hrX_le hsA
        exact (CLASSES1.th66 ORDINAL1.def11.1).mpr hrX_om

/-- Unconditional ZFC theorem: `∅` has a Tarski class (namely `Rank omega`). -/
theorem hasTarskiClass_empty : CLASSES1.hasTarskiClass (∅ : TarskiSet.{u}) :=
  ⟨CLASSES1.Rank ORDINAL1.omega,
    CLASSES1.th38 ORDINAL1.def11.1 ∅ ORDINAL1.def11.2.1, th63⟩

/-- `CLASSES2:def 2` — `FinSETS = Tarski-Class ∅`. -/
noncomputable def FinSETS : TarskiSet.{u} :=
  CLASSES1.TarskiClass (∅ : TarskiSet.{u})

theorem def2 : (FinSETS : TarskiSet.{u}) = CLASSES1.TarskiClass (∅ : TarskiSet.{u}) := rfl

theorem FinSETS_isUniverse : isUniverse (FinSETS : TarskiSet.{u}) :=
  ⟨th49 hasTarskiClass_empty ORDINAL1.empty_isOrdinal,
    CLASSES1.TarskiClass_nonempty hasTarskiClass_empty⟩

/-- `CLASSES2:64` — `FinSETS = Rank omega`. -/
theorem th64 : (FinSETS : TarskiSet.{u}) = CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u}) := by
  have h1 : (FinSETS : TarskiSet.{u}) ⊆ CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u}) :=
    (CLASSES1.def4 hasTarskiClass_empty).2 _
      ⟨CLASSES1.th38 ORDINAL1.def11.1 ∅ ORDINAL1.def11.2.1, th63⟩
  have hU := FinSETS_isUniverse
  have h0in : (∅ : TarskiSet.{u}) ∈ ORDINAL1.On FinSETS :=
    ORDINAL3.th8 (th46 hU) (th51 hU).1
  have hom_sub : (ORDINAL1.omega : TarskiSet.{u}) ⊆ ORDINAL1.On FinSETS :=
    ORDINAL1.def11.2.2.2 (ORDINAL1.On FinSETS) (th46 hU) h0in (th51 hU).2
  have h2 : CLASSES1.Rank (ORDINAL1.omega : TarskiSet.{u}) ⊆ FinSETS := by
    rw [th50 hU]
    exact (CLASSES1.th37 ORDINAL1.def11.1 (th46 hU)).mp hom_sub
  exact def10_mp h1 h2

/-! ## `Def3` (`SETS`), `Def4` (`Universe_closure`), `Def5` (`UNIVERSE`), `Lm6`–`Lm7`, and `Th65`–`Th73` -/

/-- `CLASSES2:def 3` — `SETS = Tarski-Class FinSETS`. -/
noncomputable def SETS : TarskiSet.{u} :=
  CLASSES1.TarskiClass FinSETS

theorem def3 : (SETS : TarskiSet.{u}) = CLASSES1.TarskiClass FinSETS := rfl

theorem SETS_isUniverse (hEx : CLASSES1.hasTarskiClass (FinSETS : TarskiSet.{u})) :
    isUniverse (SETS : TarskiSet.{u}) :=
  th48 hEx FinSETS_isUniverse

/-- Existence of a smallest Universe containing `X` (under `hasAllTarskiClasses`). -/
theorem universeClosure_exists (hGUA : hasAllTarskiClasses.{u}) (X : TarskiSet.{u}) :
    ∃ R, isUniverse R ∧ X ⊆ R ∧ ∀ Y, isUniverse Y → X ⊆ Y → R ⊆ Y := by
  by_cases hR : isUniverse (CLASSES1.Rank (CLASSES1.theRankOf X))
  · refine ⟨CLASSES1.Rank (CLASSES1.theRankOf X), hR, (CLASSES1.def8 X).1, ?_⟩
    intro Y hY hXY
    have hle : CLASSES1.theRankOf X ⊆ CLASSES1.theRankOf Y := CLASSES1.th67 hXY
    have hRsub : CLASSES1.Rank (CLASSES1.theRankOf X) ⊆ CLASSES1.Rank (CLASSES1.theRankOf Y) :=
      (CLASSES1.th37 (CLASSES1.theRankOf_isOrdinal X) (CLASSES1.theRankOf_isOrdinal Y)).mp hle
    have hRY : CLASSES1.Rank (CARD_1.card Y) = Y := th31 hY.1.2 hY.1.1
    have hrY_le : CLASSES1.theRankOf Y ⊆ CARD_1.card Y :=
      (CLASSES1.def8 Y).2 (CARD_1.card Y) (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y))
        (hRY.symm ▸ fun _ hz => hz)
    have hRY_sub : CLASSES1.Rank (CLASSES1.theRankOf Y) ⊆ Y := by
      have h1 := (CLASSES1.th37 (CLASSES1.theRankOf_isOrdinal Y)
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y))).mp hrY_le
      rw [hRY] at h1; exact h1
    exact fun z hz => hRY_sub z (hRsub z hz)
  · let R0 := CLASSES1.Rank (CLASSES1.theRankOf X)
    let R := CLASSES1.TarskiClass R0
    have hEx : CLASSES1.hasTarskiClass R0 := hGUA R0
    have hR0tr : ORDINAL1.isEpsilonTransitive R0 := CLASSES1.Rank_isEpsilonTransitive (CLASSES1.theRankOf_isOrdinal X)
    have hRU : isUniverse R := ⟨th47 hEx hR0tr, CLASSES1.TarskiClass_nonempty hEx⟩
    have hR0inR : R0 ∈ R := CLASSES1.th2 hEx
    have hXinR : X ∈ R := hRU.1.2.1 R0 X hR0inR (CLASSES1.def8 X).1
    have hXsubR : X ⊆ R := hRU.1.1 X hXinR
    refine ⟨R, hRU, hXsubR, ?_⟩
    intro Y hY hXY
    have hle : CLASSES1.theRankOf X ⊆ CLASSES1.theRankOf Y := CLASSES1.th67 hXY
    have hRY : CLASSES1.Rank (CARD_1.card Y) = Y := th31 hY.1.2 hY.1.1
    have hcOrd : ORDINAL1.isOrdinal (CARD_1.card Y) := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)
    have hrY_le : CLASSES1.theRankOf Y ⊆ CARD_1.card Y :=
      (CLASSES1.def8 Y).2 (CARD_1.card Y) hcOrd (hRY.symm ▸ fun _ hz => hz)
    have hcY_le : CARD_1.card Y ⊆ CLASSES1.theRankOf Y :=
      (CLASSES1.th37 hcOrd (CLASSES1.theRankOf_isOrdinal Y)).mpr (hRY.symm ▸ (CLASSES1.def8 Y).1)
    have hreq : CARD_1.card Y = CLASSES1.theRankOf Y := def10_mp hcY_le hrY_le
    have hne : CLASSES1.theRankOf X ≠ CARD_1.card Y := fun heq => hR (heq ▸ hRY.symm ▸ hY)
    have hlt : CLASSES1.theRankOf X ∈ CARD_1.card Y :=
      ORDINAL1.th11 (CLASSES1.theRankOf_isOrdinal X).1 hcOrd ⟨hreq ▸ hle, hne⟩
    have hR0inY : R0 ∈ Y := hRY ▸ (CLASSES1.th36 (CLASSES1.theRankOf_isOrdinal X) hcOrd).mp hlt
    exact (CLASSES1.def4 hEx).2 Y ⟨hR0inY, hY.1.2⟩

/-- `CLASSES2:def 4` — `Universe_closure X`: the smallest Universe containing `X`. -/
noncomputable def UniverseClosure (X : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ R, isUniverse R ∧ X ⊆ R ∧ ∀ Y, isUniverse Y → X ⊆ Y → R ⊆ Y
  then Classical.choose h else ∅

theorem def4 (hGUA : hasAllTarskiClasses.{u}) (X : TarskiSet.{u}) :
    isUniverse (UniverseClosure X) ∧ X ⊆ UniverseClosure X ∧
      ∀ Y, isUniverse Y → X ⊆ Y → UniverseClosure X ⊆ Y := by
  have hex := universeClosure_exists hGUA X
  unfold UniverseClosure
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem def4_uniq {X R1 R2 : TarskiSet.{u}}
    (h1 : isUniverse R1 ∧ X ⊆ R1 ∧ ∀ Y, isUniverse Y → X ⊆ Y → R1 ⊆ Y)
    (h2 : isUniverse R2 ∧ X ⊆ R2 ∧ ∀ Y, isUniverse Y → X ⊆ Y → R2 ⊆ Y) :
    R1 = R2 :=
  def10_mp (h1.2.2 R2 h2.1 h2.2.1) (h2.2.2 R1 h1.1 h1.2.1)

/-- Step and limit operators for transfinite recursion defining `UNIVERSE A`. -/
noncomputable def universeStep (_ : TarskiSet.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.TarskiClass x

noncomputable def universeLim (_ : TarskiSet.{u}) (L : TarskiSet.{u}) : TarskiSet.{u} :=
  UniverseClosure (CARD_3.Union L)

/-- `CLASSES2:def 5` — `UNIVERSE A` by transfinite recursion on ordinal `A`. -/
noncomputable def UNIVERSE (A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isOrdinal A then
    Classical.choose (ORDINAL2.sch_TSDef h (B0 := FinSETS) universeStep universeLim).1
  else ∅

theorem def5 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ORDINAL2.RecWitness A (UNIVERSE A) FinSETS universeStep universeLim := by
  unfold UNIVERSE
  rw [dite_eq_left hA]
  exact Classical.choose_spec (ORDINAL2.sch_TSDef hA (B0 := FinSETS) universeStep universeLim).1

theorem def5_iff {A x : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    x = UNIVERSE A ↔ ORDINAL2.RecWitness A x FinSETS universeStep universeLim := by
  constructor
  · rintro rfl; exact def5 hA
  · intro hw
    exact (ORDINAL2.sch_TSDef hA (B0 := FinSETS) universeStep universeLim).2 x (UNIVERSE A) hw (def5 hA)

/-- `CLASSES2:Lm6` — Recursion equations for `UNIVERSE`. -/
theorem lm6_zero : (UNIVERSE (∅ : TarskiSet.{u}) : TarskiSet.{u}) = FinSETS :=
  ORDINAL2.sch_TSResult0 UNIVERSE universeStep universeLim (fun _ hA _ => def5_iff hA)

theorem lm6_succ {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    UNIVERSE (ORDINAL1.succ A) = CLASSES1.TarskiClass (UNIVERSE A) :=
  ORDINAL2.sch_TSResultS UNIVERSE universeStep universeLim (fun _ hB _ => def5_iff hB) A hA

theorem lm6_lim {A L : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A) (hL : ORDINAL1.isTSequence L)
    (hdom : RELAT_1.dom L = A)
    (hval : ∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply L B = UNIVERSE B) :
    UNIVERSE A = UniverseClosure (CARD_3.Union L) :=
  ORDINAL2.sch_TSResultL UNIVERSE universeStep universeLim (fun _ hB _ => def5_iff hB) hA hne hlim hL hdom hval

/-- Cluster registration: `UNIVERSE A` is a Universe for every ordinal `A` (under `hasAllTarskiClasses`). -/
theorem UNIVERSE_isUniverse (hGUA : hasAllTarskiClasses.{u}) {A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) : isUniverse (UNIVERSE A) := by
  refine ORDINAL2.sch_OrdinalInd (fun B => isUniverse (UNIVERSE B)) ?_ ?_ ?_ A hA
  · rw [lm6_zero]; exact FinSETS_isUniverse
  · intro B hB ih
    rw [lm6_succ hB]; exact th48 (hGUA _) ih
  · intro B hB hne hlim _
    obtain ⟨L, hLfun, hLdom, hLval⟩ := FUNCT_1.sch_Lambda B UNIVERSE
    have hLts : ORDINAL1.isTSequence L := ⟨hLfun, by show ORDINAL1.isOrdinal (RELAT_1.dom L); rw [hLdom]; exact hB⟩
    rw [lm6_lim hB hne hlim hLts hLdom (fun C _ hC => hLval C hC)]
    exact (def4 hGUA _).1

/-- `CLASSES2:65` — `UNIVERSE ∅ = FinSETS`. -/
theorem th65 : (UNIVERSE (∅ : TarskiSet.{u}) : TarskiSet.{u}) = FinSETS :=
  lm6_zero

/-- `CLASSES2:66` — `UNIVERSE (succ A) = Tarski-Class (UNIVERSE A)`. -/
theorem th66 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    UNIVERSE (ORDINAL1.succ A) = CLASSES1.TarskiClass (UNIVERSE A) :=
  lm6_succ hA

/-- `CLASSES2:Lm7` — `1 = succ 0`. -/
theorem lm7 : (CARD_1.num1 : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  rw [CARD_1.th49, ORDINAL1.succ_def]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, singleton_iff, singleton_iff]
  exact ⟨Or.inr, fun h => h.elim (fun he => ((XBOOLE_0.empty_iff x).mp he).elim) id⟩

/-- `CLASSES2:67` — `UNIVERSE 1 = SETS`. -/
theorem th67 : (UNIVERSE (CARD_1.num1 : TarskiSet.{u}) : TarskiSet.{u}) = SETS := by
  rw [lm7, th66 ORDINAL1.empty_isOrdinal, th65]; rfl

/-- `CLASSES2:68` — Limit formula for `UNIVERSE A`. -/
theorem th68 {A L : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A) (hL : ORDINAL1.isTSequence L)
    (hdom : RELAT_1.dom L = A)
    (hval : ∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply L B = UNIVERSE B) :
    UNIVERSE A = UniverseClosure (CARD_3.Union L) :=
  lm6_lim hA hne hlim hL hdom hval

/-- `CLASSES2:69` — `FinSETS ⊆ U ∧ Tarski-Class ∅ ⊆ U ∧ UNIVERSE ∅ ⊆ U` for any Universe `U`. -/
theorem th69 {U : TarskiSet.{u}} (hU : isUniverse U) :
    FinSETS ⊆ U ∧ CLASSES1.TarskiClass (∅ : TarskiSet.{u}) ⊆ U ∧
      UNIVERSE (∅ : TarskiSet.{u}) ⊆ U := by
  have h1 : CLASSES1.TarskiClass (∅ : TarskiSet.{u}) ⊆ U := th4 hU.1.2 (th56 hU)
  exact ⟨h1, h1, th65.symm ▸ h1⟩

/-- `CLASSES2:70` — `A ∈ B ↔ UNIVERSE A ∈ UNIVERSE B` (under `hasAllTarskiClasses`). -/
theorem th70 (hGUA : hasAllTarskiClasses.{u}) {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ∈ B ↔ UNIVERSE A ∈ UNIVERSE B := by
  have hfwd : ∀ C, ORDINAL1.isOrdinal C → ∀ D, ORDINAL1.isOrdinal D → D ∈ C → UNIVERSE D ∈ UNIVERSE C := by
    intro C hC
    refine ORDINAL2.sch_OrdinalInd
      (fun X => ∀ D, ORDINAL1.isOrdinal D → D ∈ X → UNIVERSE D ∈ UNIVERSE X) ?_ ?_ ?_ C hC
    · intro D _ hD; exact ((XBOOLE_0.empty_iff D).mp hD).elim
    · intro X hX ih D hD hDsX
      have hUsX : UNIVERSE (ORDINAL1.succ X) = CLASSES1.TarskiClass (UNIVERSE X) := th66 hX
      have hUX_in : UNIVERSE X ∈ UNIVERSE (ORDINAL1.succ X) := by
        rw [hUsX]; exact CLASSES1.th2 (hGUA _)
      have hUsX_tr : ORDINAL1.isEpsilonTransitive (UNIVERSE (ORDINAL1.succ X)) :=
        (UNIVERSE_isUniverse hGUA (ORDINAL1.th17 hX)).1.1
      rcases (ORDINAL1.th8 D X).mp hDsX with hDX | rfl
      · exact hUsX_tr (UNIVERSE X) hUX_in (UNIVERSE D) (ih D hD hDX)
      · exact hUX_in
    · intro X hX hne hlim _ D hD hDX
      obtain ⟨L, hLfun, hLdom, hLval⟩ := FUNCT_1.sch_Lambda X UNIVERSE
      have hLts : ORDINAL1.isTSequence L := ⟨hLfun, by show ORDINAL1.isOrdinal (RELAT_1.dom L); rw [hLdom]; exact hX⟩
      have hsD : ORDINAL1.succ D ∈ X := (ORDINAL1.th28 hX).mp hlim D hDX
      have hUsD_rng : UNIVERSE (ORDINAL1.succ D) ∈ RELAT_1.rng L :=
        (FUNCT_1.def3 hLfun.2).mpr ⟨ORDINAL1.succ D, hLdom.symm ▸ hsD, (hLval _ hsD).symm⟩
      have hUsD_sub : UNIVERSE (ORDINAL1.succ D) ⊆ CARD_3.Union L := by
        rw [CARD_3.def4]; exact ZFMISC_1.th74 hUsD_rng
      have hUX_eq : UNIVERSE X = UniverseClosure (CARD_3.Union L) :=
        th68 hX hne hlim hLts hLdom (fun E _ hE => hLval E hE)
      have hU_sub : CARD_3.Union L ⊆ UNIVERSE X := hUX_eq.symm ▸ (def4 hGUA _).2.1
      have hUD_in : UNIVERSE D ∈ UNIVERSE (ORDINAL1.succ D) := by
        rw [th66 hD]; exact CLASSES1.th2 (hGUA _)
      exact hU_sub _ (hUsD_sub _ hUD_in)
  constructor
  · exact hfwd B hB A hA
  · intro hUAB
    exact Classical.byContradiction fun hnot => by
      rcases ORDINAL1.th14 hA hB with hlt | rfl | hgt
      · exact hnot hlt
      · exact ORDINAL1.not_mem_self (UNIVERSE A) hUAB
      · exact mem_asymm hUAB (hfwd A hA B hB hgt)

/-- `CLASSES2:71` — `UNIVERSE A = UNIVERSE B → A = B` (under `hasAllTarskiClasses`). -/
theorem th71 (hGUA : hasAllTarskiClasses.{u}) {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (heq : UNIVERSE A = UNIVERSE B) : A = B := Classical.byContradiction fun hne => by
  rcases ORDINAL1.th14 hA hB with hlt | h | hgt
  · have h := (th70 hGUA hA hB).mp hlt; rw [heq] at h; exact ORDINAL1.not_mem_self _ h
  · exact hne h
  · have h := (th70 hGUA hB hA).mp hgt; rw [heq] at h; exact ORDINAL1.not_mem_self _ h

/-- `CLASSES2:72` — `A ⊆ B ↔ UNIVERSE A ⊆ UNIVERSE B` (under `hasAllTarskiClasses`). -/
theorem th72 (hGUA : hasAllTarskiClasses.{u}) {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ⊆ B ↔ UNIVERSE A ⊆ UNIVERSE B := by
  constructor
  · intro hAB
    exact Classical.byContradiction fun hnot => by
      rcases th53 (UNIVERSE_isUniverse hGUA hA) (UNIVERSE_isUniverse hGUA hB) with h | h
      · exact hnot h
      · exact ORDINAL1.not_mem_self B (hAB B ((th70 hGUA hB hA).mpr h))
  · intro hUAB
    exact Classical.byContradiction fun hnot => by
      have hBA : B ∈ A := ord_mem_of_not_sub hA hB hnot
      exact ORDINAL1.not_mem_self (UNIVERSE B) (hUAB _ ((th70 hGUA hB hA).mp hBA))

/-- `CLASSES2:73` — `Tarski-Class(X, ∅) ∈ Tarski-Class(X, 1) ∧ Tarski-Class(X, ∅) ≠ Tarski-Class(X, 1)`. -/
theorem th73 {X : TarskiSet.{u}} (hEx : CLASSES1.hasTarskiClass X) :
    CLASSES1.TarskiClassAt X (∅ : TarskiSet.{u}) ∈ CLASSES1.TarskiClassAt X (CARD_1.num1 : TarskiSet.{u}) ∧
      CLASSES1.TarskiClassAt X (∅ : TarskiSet.{u}) ≠ CLASSES1.TarskiClassAt X (CARD_1.num1 : TarskiSet.{u}) := by
  have h0 : CLASSES1.TarskiClassAt X (∅ : TarskiSet.{u}) = TARSKI.singleton X :=
    CLASSES1.th7 X
  have hbool : ZFMISC_1.bool X ∈ CLASSES1.TarskiClass X :=
    CLASSES1.th4 hEx (CLASSES1.th2 hEx)
  have hsing_sub : TARSKI.singleton X ⊆ ZFMISC_1.bool X := fun x hx => by
    rw [(singleton_iff X x).mp hx]; exact mem_bool_iff.mpr (fun _ hz => hz)
  have hsing_in : TARSKI.singleton X ∈ CLASSES1.TarskiClass X :=
    CLASSES1.th3 hEx hbool hsing_sub
  have hmem : CLASSES1.TarskiClassAt X (∅ : TarskiSet.{u}) ∈ CLASSES1.TarskiClassAt X (CARD_1.num1 : TarskiSet.{u}) := by
    rw [lm7]
    exact (CLASSES1.th10 hEx ORDINAL1.empty_isOrdinal).mpr (Or.inl ⟨h0.symm ▸ fun _ hz => hz, h0.symm ▸ hsing_in⟩)
  exact ⟨hmem, fun heq => ORDINAL1.not_mem_self _ (heq ▸ hmem)⟩

end CLASSES2
