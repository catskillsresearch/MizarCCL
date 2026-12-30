/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/ordinal4.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.GRFUNC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CLASSES1
public import MizarCCL.CARD_2
public import MizarCCL.CLASSES2

/-!
# Increasing and Continuous Ordinal Sequences

1–1 Lean rendering of Mizar article `ORDINAL4`
(`vendor/mml/ordinal4.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 75 in `mizarccl_translation_order.yaml`).

Covers:
- Concatenation of transfinite sequences `fi^psi` (`def1`) and its
  ordinal-yielding / `D`-valued cluster registrations;
- Limits, increasing/continuous ordinal sequences, and composition (`th1`–`th19`);
- Ordinal exponentiation laws (`th20`–`th32`);
- `CriticalNumber` fixed-point scheme (`sch_CriticalNumber`);
- Ordinals and ordinal sequences of a Universe (`OrdinalOf`,
  `OrdinalSequenceOf`, `zeroOf`, `oneOf`, `sch_UOSLambda`, closure under
  `succ`, `+^`, `*^`, `sup`, and `th33`–`th36`);
- Transitivity and limit-ordinal preservation of cofinality (`th37`–`th38`).
-/

@[expose] public section

universe u

namespace ORDINAL4

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᵒ " => ORDINAL2.ordinalAdd
local infixl:65 " -ᵒ " => ORDINAL3.ordinalSub
local infixl:70 " *ᵒ " => ORDINAL2.ordinalMul

/-! ## Local helpers -/

private theorem def10_mp {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem ord_sub_of_not_mem {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (h : B ∉ A) : A ⊆ B :=
  (ORDINAL1.th16 hA hB).elim id fun hBA => (h hBA).elim

private theorem ord_mem_of_not_sub {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (h : ¬ A ⊆ B) : B ∈ A :=
  (ORDINAL1.th16 hA hB).elim (fun hAB => (h hAB).elim) id

private theorem one_eq_succ_zero :
    (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) :=
  ORDINAL2.lm1

private theorem one_isOrdinal : ORDINAL1.isOrdinal (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]; exact ORDINAL1.th17 ORDINAL1.empty_isOrdinal

private theorem zero_in_one : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅

private theorem ord_trans {A B C : TarskiSet.{u}} (hC : ORDINAL1.isOrdinal C)
    (hBC : B ∈ C) (hAB : A ∈ B) : A ∈ C :=
  ORDINAL1.th10 hC.1 hAB hBC

private theorem mem_of_sub_mem {A B C : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (hC : ORDINAL1.isOrdinal C)
    (hAB : A ⊆ B) (hBC : B ∈ C) : A ∈ C :=
  ORDINAL1.th12 hA.1 hB hC hAB hBC

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem card_isOrdinal (X : TarskiSet.{u}) : ORDINAL1.isOrdinal (CARD_1.card X) := by
  obtain ⟨B, hB, hEq, _⟩ := CARD_1.card_isCardinal X
  exact hEq ▸ hB

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff ∅).mp (h ▸ zero_in_one)

private theorem apply_os_isOrdinal {fi A : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hA : A ∈ RELAT_1.dom fi) :
    ORDINAL1.isOrdinal (FUNCT_1.apply fi A) :=
  ORDINAL2.th48 hfi (FUNCT_1.th3 hfi.1.1.2 hA)

private theorem lim_eq_of_isLimesOf {A fi : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hA : ORDINAL1.isOrdinal A)
    (hlim : ORDINAL2.isLimesOf A fi) :
    ORDINAL2.lim fi = A :=
  ((ORDINAL2.def10 hfi ⟨A, hA, hlim⟩).2 A hA hlim).symm

private theorem common_upper_in_dom {fi B D : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi)
    (hB : B ∈ RELAT_1.dom fi) (hD : D ∈ RELAT_1.dom fi) :
    ∃ E, ORDINAL1.isOrdinal E ∧ E ∈ RELAT_1.dom fi ∧ B ⊆ E ∧ D ⊆ E := by
  have hBo := ORDINAL1.th13 hfi.1.2 hB
  have hDo := ORDINAL1.th13 hfi.1.2 hD
  rcases ORDINAL1.th15 hBo hDo with h | h
  · exact ⟨D, hDo, hD, h, fun _ hz => hz⟩
  · exact ⟨B, hBo, hB, fun _ hz => hz, h⟩

private theorem ord_exists_mem_of_ne_empty {A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u})) :
    (∅ : TarskiSet.{u}) ∈ A :=
  ORDINAL3.th8 hA hne

/-! ## Registration for `last L` and `Th1` -/

/-- Cluster registration: `last L` is an ordinal for any Ordinal-Sequence `L`. -/
theorem last_isOrdinal {L : TarskiSet.{u}} (hL : ORDINAL2.isOrdinalSequence L) :
    ORDINAL1.isOrdinal (ORDINAL2.last L) := by
  unfold ORDINAL2.last
  by_cases hmem : TARSKI.union (RELAT_1.dom L) ∈ RELAT_1.dom L
  · exact apply_os_isOrdinal hL hmem
  · rw [FUNCT_1.apply_of_not_mem hmem]
    exact ORDINAL1.empty_isOrdinal

/-- `ORDINAL4:1` — If `dom fi = succ A`, then `last fi is_limes_of fi` and `lim fi = last fi`. -/
theorem th1 {fi A : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hA : ORDINAL1.isOrdinal A)
    (hdom : RELAT_1.dom fi = ORDINAL1.succ A) :
    ORDINAL2.isLimesOf (ORDINAL2.last fi) fi ∧ ORDINAL2.lim fi = ORDINAL2.last fi := by
  have hlast : ORDINAL2.last fi = FUNCT_1.apply fi A := ORDINAL2.th6 hfi.1 hA hdom
  have hAdom : A ∈ RELAT_1.dom fi := hdom.symm ▸ ORDINAL1.th6 A
  have hlim : ORDINAL2.isLimesOf (ORDINAL2.last fi) fi := by
    constructor
    · intro h0
      refine ⟨A, hA, hAdom, fun C hC hAC hCdom => ?_⟩
      have hCA : C ⊆ A := (ORDINAL1.th22 hC hA).mp (hdom ▸ hCdom)
      have heq : C = A := def10_mp hCA hAC
      rw [heq, ← hlast, h0]
    · intro _ B C hB hC hBl hCl
      refine ⟨A, hA, hAdom, fun E hE hAE hEdom => ?_⟩
      have hEA : E ⊆ A := (ORDINAL1.th22 hE hA).mp (hdom ▸ hEdom)
      have heq : E = A := def10_mp hEA hAE
      rw [heq, ← hlast]
      exact ⟨hBl, hCl⟩
  exact ⟨hlim, lim_eq_of_isLimesOf hfi (last_isOrdinal hfi) hlim⟩

/-! ## `Def1` (`fi ^ psi`), `Th2`, and cluster registrations -/

/-- Existence of transfinite sequence concatenation `fi ^ psi`. -/
theorem concat_exists {fi psi : TarskiSet.{u}}
    (hfi : ORDINAL1.isTSequence fi) (hpsi : ORDINAL1.isTSequence psi) :
    ∃ f, ORDINAL1.isTSequence f ∧
      RELAT_1.dom f = RELAT_1.dom fi +ᵒ RELAT_1.dom psi ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply f A = FUNCT_1.apply fi A) ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom psi →
        FUNCT_1.apply f (RELAT_1.dom fi +ᵒ A) = FUNCT_1.apply psi A) := by
  let D := RELAT_1.dom fi +ᵒ RELAT_1.dom psi
  have hD : ORDINAL1.isOrdinal D := ORDINAL2.ordinalAdd_isOrdinal _ _
  let F : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if x ∈ RELAT_1.dom fi then FUNCT_1.apply fi x else FUNCT_1.apply psi (x -ᵒ RELAT_1.dom fi)
  obtain ⟨f, hffun, hfdom, hfval⟩ := FUNCT_1.sch_Lambda D F
  have hfts : ORDINAL1.isTSequence f := ⟨hffun, by show ORDINAL1.isOrdinal (RELAT_1.dom f); rw [hfdom]; exact hD⟩
  refine ⟨f, hfts, hfdom, ?_, ?_⟩
  · intro A _ hA
    have hAD : A ∈ D := (ORDINAL3.th24 hfi.2 hpsi.2).1 A hA
    rw [hfval A hAD]; exact ite_eq_left hA
  · intro A hA hAp
    have hadd_in : RELAT_1.dom fi +ᵒ A ∈ D := ORDINAL2.th32 hA hpsi.2 hfi.2 hAp
    have hnot : RELAT_1.dom fi +ᵒ A ∉ RELAT_1.dom fi := fun h =>
      ORDINAL1.th5 h (ORDINAL3.th24 hfi.2 hA).1
    rw [hfval _ hadd_in]; dsimp only [F]; rw [ite_eq_right hnot, ORDINAL3.th52 hfi.2 hA]

/-- `ORDINAL4:def 1` — Transfinite sequence concatenation `fi ^ psi`. -/
noncomputable def concat (fi psi : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isTSequence fi ∧ ORDINAL1.isTSequence psi
  then Classical.choose (concat_exists h.1 h.2)
  else ∅

theorem def1 {fi psi : TarskiSet.{u}}
    (hfi : ORDINAL1.isTSequence fi) (hpsi : ORDINAL1.isTSequence psi) :
    ORDINAL1.isTSequence (concat fi psi) ∧
      RELAT_1.dom (concat fi psi) = RELAT_1.dom fi +ᵒ RELAT_1.dom psi ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi →
        FUNCT_1.apply (concat fi psi) A = FUNCT_1.apply fi A) ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom psi →
        FUNCT_1.apply (concat fi psi) (RELAT_1.dom fi +ᵒ A) = FUNCT_1.apply psi A) := by
  unfold concat
  rw [dite_eq_left ⟨hfi, hpsi⟩]
  exact Classical.choose_spec (concat_exists hfi hpsi)

theorem def1_uniq {fi psi f1 f2 : TarskiSet.{u}}
    (hfi : ORDINAL1.isTSequence fi) (hpsi : ORDINAL1.isTSequence psi)
    (h1 : ORDINAL1.isTSequence f1 ∧ RELAT_1.dom f1 = RELAT_1.dom fi +ᵒ RELAT_1.dom psi ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply f1 A = FUNCT_1.apply fi A) ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom psi →
        FUNCT_1.apply f1 (RELAT_1.dom fi +ᵒ A) = FUNCT_1.apply psi A))
    (h2 : ORDINAL1.isTSequence f2 ∧ RELAT_1.dom f2 = RELAT_1.dom fi +ᵒ RELAT_1.dom psi ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply f2 A = FUNCT_1.apply fi A) ∧
      (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom psi →
        FUNCT_1.apply f2 (RELAT_1.dom fi +ᵒ A) = FUNCT_1.apply psi A)) :
    f1 = f2 := by
  refine FUNCT_1.th2 h1.1.1 h2.1.1 (h1.2.1.trans h2.2.1.symm) ?_
  intro x hx
  have hxD : x ∈ RELAT_1.dom fi +ᵒ RELAT_1.dom psi := h1.2.1 ▸ hx
  have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 (ORDINAL2.ordinalAdd_isOrdinal _ _) hxD
  by_cases hxfi : x ∈ RELAT_1.dom fi
  · rw [h1.2.2.1 x hxO hxfi, h2.2.2.1 x hxO hxfi]
  · have hle : RELAT_1.dom fi ⊆ x := ord_sub_of_not_mem hfi.2 hxO hxfi
    have hsub : x = RELAT_1.dom fi +ᵒ (x -ᵒ RELAT_1.dom fi) := (ORDINAL3.def5 hxO hfi.2).1 hle
    have hso : ORDINAL1.isOrdinal (x -ᵒ RELAT_1.dom fi) := ORDINAL3.ordinalSub_isOrdinal _ _
    have hsp : x -ᵒ RELAT_1.dom fi ∈ RELAT_1.dom psi :=
      ORDINAL3.th22 hfi.2 hso hpsi.2 (hsub ▸ hxD)
    rw [hsub, h1.2.2.2 _ hso hsp, h2.2.2.2 _ hso hsp]

/-- `ORDINAL4:2` — `rng (fi ^ psi) ⊆ rng fi ∪ rng psi`. -/
theorem th2 {fi psi : TarskiSet.{u}}
    (hfi : ORDINAL1.isTSequence fi) (hpsi : ORDINAL1.isTSequence psi) :
    RELAT_1.rng (concat fi psi) ⊆ RELAT_1.rng fi ∪ RELAT_1.rng psi := by
  have hc := def1 hfi hpsi
  intro y hy
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hc.1.1.2).mp hy
  have hxD : x ∈ RELAT_1.dom fi +ᵒ RELAT_1.dom psi := hc.2.1 ▸ hxdom
  have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 (ORDINAL2.ordinalAdd_isOrdinal _ _) hxD
  by_cases hxfi : x ∈ RELAT_1.dom fi
  · rw [hc.2.2.1 x hxO hxfi]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (FUNCT_1.th3 hfi.1.2 hxfi))
  · have hle : RELAT_1.dom fi ⊆ x := ord_sub_of_not_mem hfi.2 hxO hxfi
    have hsub : x = RELAT_1.dom fi +ᵒ (x -ᵒ RELAT_1.dom fi) := (ORDINAL3.def5 hxO hfi.2).1 hle
    have hso : ORDINAL1.isOrdinal (x -ᵒ RELAT_1.dom fi) := ORDINAL3.ordinalSub_isOrdinal _ _
    have hsp : x -ᵒ RELAT_1.dom fi ∈ RELAT_1.dom psi :=
      ORDINAL3.th22 hfi.2 hso hpsi.2 (hsub ▸ hxD)
    rw [hsub, hc.2.2.2 _ hso hsp]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (FUNCT_1.th3 hpsi.1.2 hsp))

/-- Cluster registration: `fi ^ psi` is an Ordinal-Sequence when `fi, psi` are. -/
theorem concat_isOrdinalSequence {fi psi : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hpsi : ORDINAL2.isOrdinalSequence psi) :
    ORDINAL2.isOrdinalSequence (concat fi psi) := by
  refine ⟨(def1 hfi.1 hpsi.1).1, ?_⟩
  obtain ⟨A1, hA1, hsub1⟩ := hfi.2
  obtain ⟨A2, hA2, hsub2⟩ := hpsi.2
  refine ⟨A1 +ᵒ A2, ORDINAL2.ordinalAdd_isOrdinal A1 A2, fun y hy => ?_⟩
  rcases (XBOOLE_0.def3 _ _ y).mp (th2 hfi.1 hpsi.1 y hy) with hy1 | hy2
  · exact (ORDINAL3.th24 hA1 hA2).1 y (hsub1 y hy1)
  · exact (ORDINAL3.th24 hA1 hA2).2 y (hsub2 y hy2)

/-- Cluster registration (end of article): `f ^ g` is `D`-valued when `f, g` are. -/
theorem concat_valued {D f g : TarskiSet.{u}}
    (hf : ORDINAL1.isTSequence f) (hg : ORDINAL1.isTSequence g)
    (hfD : RELAT_1.rng f ⊆ D) (hgD : RELAT_1.rng g ⊆ D) :
    RELAT_1.rng (concat f g) ⊆ D := fun y hy => by
  rcases (XBOOLE_0.def3 _ _ y).mp (th2 hf hg y hy) with h1 | h2
  · exact hfD y h1
  · exact hgD y h2

/-! ## `Th3`–`Th19` — Limits, monotonicity, composition, and continuity -/

/-- `ORDINAL4:3` — `A is_limes_of psi → A is_limes_of (fi ^ psi)`. -/
theorem th3 {A fi psi : TarskiSet.{u}}
    (_hA : ORDINAL1.isOrdinal A)
    (hfi : ORDINAL2.isOrdinalSequence fi) (hpsi : ORDINAL2.isOrdinalSequence psi)
    (hl : ORDINAL2.isLimesOf A psi) :
    ORDINAL2.isLimesOf A (concat fi psi) := by
  have hc := def1 hfi.1 hpsi.1
  constructor
  · intro hA0
    obtain ⟨B, hB, hBp, hBall⟩ := hl.1 hA0
    refine ⟨RELAT_1.dom fi +ᵒ B, ORDINAL2.ordinalAdd_isOrdinal _ _,
      hc.2.1.symm ▸ ORDINAL2.th32 hB hpsi.1.2 hfi.1.2 hBp, ?_⟩
    intro C hC hle hCdom
    have hfi_le : RELAT_1.dom fi ⊆ C := fun z hz => hle z ((ORDINAL3.th24 hfi.1.2 hB).1 z hz)
    have hsub : C = RELAT_1.dom fi +ᵒ (C -ᵒ RELAT_1.dom fi) := (ORDINAL3.def5 hC hfi.1.2).1 hfi_le
    have hso : ORDINAL1.isOrdinal (C -ᵒ RELAT_1.dom fi) := ORDINAL3.ordinalSub_isOrdinal _ _
    have hCp : C -ᵒ RELAT_1.dom fi ∈ RELAT_1.dom psi :=
      ORDINAL3.th22 hfi.1.2 hso hpsi.1.2 (hsub ▸ (hc.2.1 ▸ hCdom))
    have hB_le : B ⊆ C -ᵒ RELAT_1.dom fi := ord_sub_of_not_mem hB hso fun hlt =>
      ORDINAL1.th5 (ORDINAL2.th32 hso hB hfi.1.2 hlt) (hsub ▸ hle)
    rw [hsub, hc.2.2.2 _ hso hCp]
    exact hBall _ hso hB_le hCp
  · intro hAne B C hB hC hBA hAC
    obtain ⟨D, hD, hDp, hDall⟩ := hl.2 hAne B C hB hC hBA hAC
    refine ⟨RELAT_1.dom fi +ᵒ D, ORDINAL2.ordinalAdd_isOrdinal _ _,
      hc.2.1.symm ▸ ORDINAL2.th32 hD hpsi.1.2 hfi.1.2 hDp, ?_⟩
    intro E hE hle hEdom
    have hfi_le : RELAT_1.dom fi ⊆ E := fun z hz => hle z ((ORDINAL3.th24 hfi.1.2 hD).1 z hz)
    have hsub : E = RELAT_1.dom fi +ᵒ (E -ᵒ RELAT_1.dom fi) := (ORDINAL3.def5 hE hfi.1.2).1 hfi_le
    have hso : ORDINAL1.isOrdinal (E -ᵒ RELAT_1.dom fi) := ORDINAL3.ordinalSub_isOrdinal _ _
    have hEp : E -ᵒ RELAT_1.dom fi ∈ RELAT_1.dom psi :=
      ORDINAL3.th22 hfi.1.2 hso hpsi.1.2 (hsub ▸ (hc.2.1 ▸ hEdom))
    have hD_le : D ⊆ E -ᵒ RELAT_1.dom fi := ord_sub_of_not_mem hD hso fun hlt =>
      ORDINAL1.th5 (ORDINAL2.th32 hso hD hfi.1.2 hlt) (hsub ▸ hle)
    rw [hsub, hc.2.2.2 _ hso hEp]
    exact hDall _ hso hD_le hEp

/-- `ORDINAL4:4` — `A is_limes_of fi → B +^ A is_limes_of (B +^ fi)`. -/
theorem th4 {A B fi : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hfi : ORDINAL2.isOrdinalSequence fi)
    (hl : ORDINAL2.isLimesOf A fi) :
    ORDINAL2.isLimesOf (B +ᵒ A) (ORDINAL3.addLeftSequence B fi) := by
  have hdef := ORDINAL3.def1 B fi
  constructor
  · intro hBA0
    have hB0 : B = (∅ : TarskiSet.{u}) := XBOOLE_1.th3 (hBA0 ▸ (ORDINAL3.th24 hB hA).1)
    have hA0 : A = (∅ : TarskiSet.{u}) := XBOOLE_1.th3 (hBA0 ▸ (ORDINAL3.th24 hB hA).2)
    obtain ⟨D, hD, hDdom, hDall⟩ := hl.1 hA0
    refine ⟨D, hD, hdef.1.symm ▸ hDdom, fun E hE hDE hEdom => ?_⟩
    have hEfi : E ∈ RELAT_1.dom fi := hdef.1 ▸ hEdom
    rw [hdef.2 E hEfi, hB0, hDall E hE hDE hEfi, ORDINAL2.th27 ORDINAL1.empty_isOrdinal]
  · intro hBAne C D hC hD hCBA hBAD
    by_cases hA0 : A = (∅ : TarskiSet.{u})
    · obtain ⟨E0, hE0, hE0d, hE0all⟩ := hl.1 hA0
      refine ⟨E0, hE0, hdef.1.symm ▸ hE0d, fun E hE hE0E hEdom => ?_⟩
      have hEfi : E ∈ RELAT_1.dom fi := hdef.1 ▸ hEdom
      rw [hdef.2 E hEfi, hE0all E hE hE0E hEfi, ← hA0]
      exact ⟨hCBA, hBAD⟩
    · have hB_le_D : B ⊆ D := fun z hz => hD.1 _ hBAD z ((ORDINAL3.th24 hB hA).1 z hz)
      have hDsub : D = B +ᵒ (D -ᵒ B) := (ORDINAL3.def5 hD hB).1 hB_le_D
      have hADsub : A ∈ D -ᵒ B := ORDINAL3.th22 hB hA (ORDINAL3.ordinalSub_isOrdinal D B) (hDsub ▸ hBAD)
      by_cases hCB : C ∈ B
      · have h0A : (∅ : TarskiSet.{u}) ∈ A := ord_exists_mem_of_ne_empty hA hA0
        obtain ⟨E0, hE0, hE0d, hE0all⟩ :=
          hl.2 hA0 ∅ (D -ᵒ B) ORDINAL1.empty_isOrdinal (ORDINAL3.ordinalSub_isOrdinal D B) h0A hADsub
        refine ⟨E0, hE0, hdef.1.symm ▸ hE0d, fun E hE hE0E hEdom => ?_⟩
        have hEfi : E ∈ RELAT_1.dom fi := hdef.1 ▸ hEdom
        have h1 := hE0all E hE hE0E hEfi
        rw [hdef.2 E hEfi]
        exact ⟨(ORDINAL3.th24 hB (apply_os_isOrdinal hfi hEfi)).1 C hCB,
          hDsub ▸ ORDINAL2.th32 (apply_os_isOrdinal hfi hEfi) (ORDINAL3.ordinalSub_isOrdinal D B) hB h1.2⟩
      · have hBC : B ⊆ C := ord_sub_of_not_mem hB hC hCB
        have hCsub : C = B +ᵒ (C -ᵒ B) := (ORDINAL3.def5 hC hB).1 hBC
        have hCsubA : C -ᵒ B ∈ A := ORDINAL3.th22 hB (ORDINAL3.ordinalSub_isOrdinal C B) hA (hCsub ▸ hCBA)
        obtain ⟨E0, hE0, hE0d, hE0all⟩ :=
          hl.2 hA0 (C -ᵒ B) (D -ᵒ B) (ORDINAL3.ordinalSub_isOrdinal C B)
            (ORDINAL3.ordinalSub_isOrdinal D B) hCsubA hADsub
        refine ⟨E0, hE0, hdef.1.symm ▸ hE0d, fun E hE hE0E hEdom => ?_⟩
        have hEfi : E ∈ RELAT_1.dom fi := hdef.1 ▸ hEdom
        have h1 := hE0all E hE hE0E hEfi
        rw [hdef.2 E hEfi]
        exact ⟨hCsub ▸ ORDINAL2.th32 (ORDINAL3.ordinalSub_isOrdinal C B) (apply_os_isOrdinal hfi hEfi) hB h1.1,
          hDsub ▸ ORDINAL2.th32 (apply_os_isOrdinal hfi hEfi) (ORDINAL3.ordinalSub_isOrdinal D B) hB h1.2⟩

/-- `ORDINAL4:5` — `A is_limes_of fi → A *^ B is_limes_of (fi *^ B)`. -/
theorem th5 {A B fi : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hfi : ORDINAL2.isOrdinalSequence fi)
    (hl : ORDINAL2.isLimesOf A fi) :
    ORDINAL2.isLimesOf (A *ᵒ B) (ORDINAL3.mulRightSequence fi B) := by
  have hdef := ORDINAL3.def4 fi B
  by_cases hB0 : B = (∅ : TarskiSet.{u})
  · -- When B = ∅, A *ᵒ B = ∅ and (fi *^ ∅).E = ∅ for all E ∈ dom fi; wait: we need dom fi ≠ ∅ (which follows from hl!)
    have hdom_ne : RELAT_1.dom fi ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      by_cases hA0 : A = (∅ : TarskiSet.{u})
      · obtain ⟨D, _, hDd, _⟩ := hl.1 hA0
        exact (XBOOLE_0.empty_iff D).mp (h0 ▸ hDd)
      · obtain ⟨D, _, hDd, _⟩ := hl.2 hA0 ∅ (ORDINAL1.succ A) ORDINAL1.empty_isOrdinal
          (ORDINAL1.th17 hA) (ord_exists_mem_of_ne_empty hA hA0) (ORDINAL1.th6 A)
        exact (XBOOLE_0.empty_iff D).mp (h0 ▸ hDd)
    subst hB0
    have hdef0 := ORDINAL3.def4 fi ∅
    rw [ORDINAL2.th38 hA]
    refine ⟨fun _ => ?_, fun hne => (hne rfl).elim⟩
    obtain ⟨D, hDd⟩ := XBOOLE_0.th7 hdom_ne
    refine ⟨D, ORDINAL1.th13 hfi.1.2 hDd, hdef0.1.symm ▸ hDd, fun E _ _ hEd => ?_⟩
    have hEfi : E ∈ RELAT_1.dom fi := hdef0.1 ▸ hEd
    rw [hdef0.2 E hEfi, ORDINAL2.th38 (apply_os_isOrdinal hfi hEfi)]
  · constructor
    · intro hAB0
      rcases ORDINAL3.th31 hA hB hAB0 with hA0 | hB0'
      · obtain ⟨D, hD, hDd, hDall⟩ := hl.1 hA0
        refine ⟨D, hD, hdef.1.symm ▸ hDd, fun E hE hDE hEd => ?_⟩
        have hEfi : E ∈ RELAT_1.dom fi := hdef.1 ▸ hEd
        rw [hdef.2 E hEfi, hDall E hE hDE hEfi, ORDINAL2.th35 hB]
      · exact (hB0 hB0').elim
    · intro hABne C D hC hD hCAB hABD
      have hA0 : A ≠ (∅ : TarskiSet.{u}) := fun h => hABne (h ▸ ORDINAL2.th35 hB)
      -- Write C = C1 *ᵒ B +ᵒ R1 with R1 ∈ B
      obtain ⟨C1, R1, hC1, hR1, hCeq, hR1B⟩ := ORDINAL3.th47 hB hC hB0
      have hC1A : C1 ∈ A := by
        have hC1B_in : C1 *ᵒ B ∈ A *ᵒ B :=
          ORDINAL1.th12 (ORDINAL2.ordinalMul_isOrdinal C1 B).1 hC (ORDINAL2.ordinalMul_isOrdinal A B)
            (hCeq.symm ▸ (ORDINAL3.th24 (ORDINAL2.ordinalMul_isOrdinal C1 B) hR1).1) hCAB
        exact ORDINAL3.th34 hB hC1 hA hC1B_in
      -- Since C < (succ C1) *ᵒ B and A < succ A: wait, we need (succ C1) *ᵒ B ≤ A *ᵒ B (so C1 ∈ A → succ C1 ⊆ A)!
      -- Wait: if succ C1 = A, then C < A *ᵒ B and D > A *ᵒ B, so pick E0 with C1 ∈ fi.E ∈ succ A (so fi.E = A!).
      -- More simply: pick B1 = C1 and B2 = succ A (Wait: if fi.E ∈ succ A, then fi.E ≤ A, so fi.E *ᵒ B ≤ A *ᵒ B < D!).
      -- AND C1 ∈ fi.E → succ C1 ⊆ fi.E → C = C1*B + R1 < C1*B + B = (succ C1)*B ≤ fi.E * B!
      obtain ⟨E0, hE0, hE0d, hE0all⟩ :=
        hl.2 hA0 C1 (ORDINAL1.succ A) hC1 (ORDINAL1.th17 hA) hC1A (ORDINAL1.th6 A)
      refine ⟨E0, hE0, hdef.1.symm ▸ hE0d, fun E hE hE0E hEd => ?_⟩
      have hEfi : E ∈ RELAT_1.dom fi := hdef.1 ▸ hEd
      have hfiEo := apply_os_isOrdinal hfi hEfi
      have ⟨h1, h2⟩ := hE0all E hE hE0E hEfi
      rw [hdef.2 E hEfi]
      constructor
      · have hsC1_le : ORDINAL1.succ C1 ⊆ FUNCT_1.apply fi E :=
          (ORDINAL1.th21 hC1 hfiEo).mp h1
        have hC_lt_s : C ∈ ORDINAL1.succ C1 *ᵒ B := by
          rw [hCeq, ORDINAL2.th36 hB hC1]
          exact ORDINAL2.th32 hR1 hB (ORDINAL2.ordinalMul_isOrdinal C1 B) hR1B
        have hs_le_fi : ORDINAL1.succ C1 *ᵒ B ⊆ FUNCT_1.apply fi E *ᵒ B :=
          ORDINAL3.th20 (ORDINAL1.th17 hC1) hfiEo hB hB hsC1_le (fun _ hz => hz)
        exact hs_le_fi C hC_lt_s
      · have hfi_le_A : FUNCT_1.apply fi E ⊆ A := (ORDINAL1.th22 hfiEo hA).mp h2
        have hfiB_le : FUNCT_1.apply fi E *ᵒ B ⊆ A *ᵒ B :=
          ORDINAL3.th20 hfiEo hA hB hB hfi_le_A (fun _ hz => hz)
        exact ORDINAL1.th12 (ORDINAL2.ordinalMul_isOrdinal _ _).1 (ORDINAL2.ordinalMul_isOrdinal A B)
          hD hfiB_le hABD

/-- `ORDINAL4:6` — Monotonicity of limits: `fi.A ⊆ psi.A` (or `fi.A ∈ psi.A`) implies `lim fi ⊆ lim psi`. -/
theorem th6 {fi psi B C : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hpsi : ORDINAL2.isOrdinalSequence psi)
    (hB : ORDINAL1.isOrdinal B) (hC : ORDINAL1.isOrdinal C)
    (hdom : RELAT_1.dom fi = RELAT_1.dom psi)
    (hlB : ORDINAL2.isLimesOf B fi) (hlC : ORDINAL2.isLimesOf C psi)
    (hcmp : (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply fi A ⊆ FUNCT_1.apply psi A) ∨
            (∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply fi A ∈ FUNCT_1.apply psi A)) :
    B ⊆ C := by
  have hsub : ∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply fi A ⊆ FUNCT_1.apply psi A :=
    hcmp.elim id fun h A hA hAd => (apply_os_isOrdinal hpsi (hdom ▸ hAd)).1 _ (h A hA hAd)
  refine ord_sub_of_not_mem hB hC fun hCB => ?_
  have hBne : B ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff C).mp (h0 ▸ hCB)
  obtain ⟨D1, hD1, hD1d, hD1all⟩ :=
    hlB.2 hBne C (ORDINAL1.succ B) hC (ORDINAL1.th17 hB) hCB (ORDINAL1.th6 B)
  by_cases hC0 : C = (∅ : TarskiSet.{u})
  · obtain ⟨D2, _, hD2d, hD2all⟩ := hlC.1 hC0
    obtain ⟨E, hE, hEd, hD1E, hD2E⟩ := common_upper_in_dom hfi hD1d (hdom.symm ▸ hD2d)
    have h1 := (hD1all E hE hD1E hEd).1
    have h2 := hD2all E hE hD2E (hdom ▸ hEd)
    have h3 : C ∈ FUNCT_1.apply psi E := hsub E hE hEd C h1
    rw [h2] at h3; exact (XBOOLE_0.empty_iff C).mp h3
  · obtain ⟨D2, _, hD2d, hD2all⟩ :=
      hlC.2 hC0 ∅ (ORDINAL1.succ C) ORDINAL1.empty_isOrdinal (ORDINAL1.th17 hC)
        (ord_exists_mem_of_ne_empty hC hC0) (ORDINAL1.th6 C)
    obtain ⟨E, hE, hEd, hD1E, hD2E⟩ := common_upper_in_dom hfi hD1d (hdom.symm ▸ hD2d)
    have h1 := (hD1all E hE hD1E hEd).1
    have h2 := (hD2all E hE hD2E (hdom ▸ hEd)).2
    have hpsi_le : FUNCT_1.apply psi E ⊆ C :=
      (ORDINAL1.th22 (apply_os_isOrdinal hpsi (hdom ▸ hEd)) hC).mp h2
    exact ORDINAL1.not_mem_self C (hpsi_le C (hsub E hE hEd C h1))

/-- `ORDINAL4:7` — Squeeze theorem for ordinal limits. -/
theorem th7 {f1 fi f2 A : TarskiSet.{u}}
    (_hf1 : ORDINAL2.isOrdinalSequence f1) (hfi : ORDINAL2.isOrdinalSequence fi)
    (hf2 : ORDINAL2.isOrdinalSequence f2) (_hA : ORDINAL1.isOrdinal A)
    (hd1 : RELAT_1.dom f1 = RELAT_1.dom fi) (hd2 : RELAT_1.dom fi = RELAT_1.dom f2)
    (hl1 : ORDINAL2.isLimesOf A f1) (hl2 : ORDINAL2.isLimesOf A f2)
    (hsqueeze : ∀ B, ORDINAL1.isOrdinal B → B ∈ RELAT_1.dom fi →
      FUNCT_1.apply f1 B ⊆ FUNCT_1.apply fi B ∧ FUNCT_1.apply fi B ⊆ FUNCT_1.apply f2 B) :
    ORDINAL2.isLimesOf A fi := by
  constructor
  · intro hA0
    obtain ⟨D, hD, hDd, hDall⟩ := hl2.1 hA0
    refine ⟨D, hD, hd2.symm ▸ hDd, fun E hE hDE hEd => ?_⟩
    have h2 : FUNCT_1.apply f2 E = (∅ : TarskiSet.{u}) := hDall E hE hDE (hd2 ▸ hEd)
    exact XBOOLE_1.th3 (h2 ▸ (hsqueeze E hE hEd).2)
  · intro hAne B C hB hC hBA hAC
    obtain ⟨D1, _, hD1d, hD1all⟩ := hl1.2 hAne B C hB hC hBA hAC
    obtain ⟨D2, _, hD2d, hD2all⟩ := hl2.2 hAne B C hB hC hBA hAC
    obtain ⟨D, hD, hDd, hD1D, hD2D⟩ := common_upper_in_dom hfi (hd1 ▸ hD1d) (hd2.symm ▸ hD2d)
    refine ⟨D, hD, hDd, fun E hE hDE hEd => ?_⟩
    have hsq := hsqueeze E hE hEd
    have h1 := (hD1all E hE (fun z hz => hDE z (hD1D z hz)) (hd1.symm ▸ hEd)).1
    have h2 := (hD2all E hE (fun z hz => hDE z (hD2D z hz)) (hd2 ▸ hEd)).2
    exact ⟨hsq.1 B h1,
      ORDINAL1.th12 (apply_os_isOrdinal hfi hEd).1 (apply_os_isOrdinal hf2 (hd2 ▸ hEd)) hC hsq.2 h2⟩

/-- `ORDINAL4:8` — For a non-empty limit-domain increasing sequence `fi`, `sup fi is_limes_of fi` and `lim fi = sup fi`. -/
theorem th8 {fi : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi)
    (hne : RELAT_1.dom fi ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal (RELAT_1.dom fi))
    (hinc : ORDINAL2.isIncreasing fi) :
    ORDINAL2.isLimesOf (ORDINAL2.sequenceSup fi) fi ∧
      ORDINAL2.lim fi = ORDINAL2.sequenceSup fi := by
  have hsupO : ORDINAL1.isOrdinal (ORDINAL2.sequenceSup fi) := ORDINAL2.sup_isOrdinal _
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom fi := ord_exists_mem_of_ne_empty hfi.1.2 hne
  have h1dom : ORDINAL1.succ (∅ : TarskiSet.{u}) ∈ RELAT_1.dom fi :=
    (ORDINAL1.th28 hfi.1.2).mp hlim ∅ h0dom
  have hsup_ne : ORDINAL2.sequenceSup fi ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hmem : FUNCT_1.apply fi ∅ ∈ ORDINAL2.sequenceSup fi :=
      ORDINAL2.th19 (apply_os_isOrdinal hfi h0dom) (FUNCT_1.th3 hfi.1.1.2 h0dom)
    rw [h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  have hls : ORDINAL2.isLimesOf (ORDINAL2.sequenceSup fi) fi := by
    refine ⟨fun h0 => (hsup_ne h0).elim, fun _ B C hB hC hBsup hsupC => ?_⟩
    obtain ⟨Y, hYO, hYrng, hBY⟩ := ORDINAL2.th21 hB hBsup
    obtain ⟨D, hDd, hYD⟩ := (FUNCT_1.def3 hfi.1.1.2).mp hYrng
    have hDO : ORDINAL1.isOrdinal D := ORDINAL1.th13 hfi.1.2 hDd
    have hsDd : ORDINAL1.succ D ∈ RELAT_1.dom fi := (ORDINAL1.th28 hfi.1.2).mp hlim D hDd
    refine ⟨ORDINAL1.succ D, ORDINAL1.th17 hDO, hsDd, fun E hE hsDE hEd => ?_⟩
    have hDE : D ∈ E := hsDE D (ORDINAL1.th6 D)
    have hlt1 : FUNCT_1.apply fi D ∈ FUNCT_1.apply fi E := hinc D E hDO hE hDE hEd
    have hB_lt : B ∈ FUNCT_1.apply fi E :=
      ORDINAL1.th12 hB.1 hYO (apply_os_isOrdinal hfi hEd) hBY (hYD.symm ▸ hlt1)
    have hfiE_in : FUNCT_1.apply fi E ∈ ORDINAL2.sequenceSup fi :=
      ORDINAL2.th19 (apply_os_isOrdinal hfi hEd) (FUNCT_1.th3 hfi.1.1.2 hEd)
    exact ⟨hB_lt, hC.1 _ hsupC _ hfiE_in⟩
  exact ⟨hls, lim_eq_of_isLimesOf hfi hsupO hls⟩

/-- `ORDINAL4:9` — `fi is increasing ∧ A ⊆ B ∧ B ∈ dom fi → fi.A ⊆ fi.B`. -/
theorem th9 {fi A B : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hinc : ORDINAL2.isIncreasing fi)
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hAB : A ⊆ B) (hBd : B ∈ RELAT_1.dom fi) :
    FUNCT_1.apply fi A ⊆ FUNCT_1.apply fi B := by
  by_cases hEq : A = B
  · rw [hEq]
  · have hlt : A ∈ B := ORDINAL1.th11 hA.1 hB ⟨hAB, hEq⟩
    exact (apply_os_isOrdinal hfi hBd).1 _ (hinc A B hA hB hlt hBd)

/-- `ORDINAL4:10` — `fi is increasing ∧ A ∈ dom fi → A ⊆ fi.A`. -/
theorem th10 {fi A : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hinc : ORDINAL2.isIncreasing fi)
    (hA : ORDINAL1.isOrdinal A) (hAd : A ∈ RELAT_1.dom fi) :
    A ⊆ FUNCT_1.apply fi A := by
  revert hAd
  refine ORDINAL1.sch_TransfiniteInd (fun X => X ∈ RELAT_1.dom fi → X ⊆ FUNCT_1.apply fi X) ?_ A hA
  intro X hX ih hXd y hy
  have hyO : ORDINAL1.isOrdinal y := ORDINAL1.th13 hX hy
  have hyd : y ∈ RELAT_1.dom fi := hfi.1.2.1 X hXd y hy
  have hy_le : y ⊆ FUNCT_1.apply fi y := ih y hy hyd
  have hlt : FUNCT_1.apply fi y ∈ FUNCT_1.apply fi X := hinc y X hyO hX hy hXd
  exact ORDINAL1.th12 hyO.1 (apply_os_isOrdinal hfi hyd) (apply_os_isOrdinal hfi hXd) hy_le hlt

/-- `ORDINAL4:11` — `phi is increasing → phi " A is Ordinal`. -/
theorem th11 {phi A : TarskiSet.{u}}
    (hphi : ORDINAL2.isOrdinalSequence phi) (hinc : ORDINAL2.isIncreasing phi)
    (hA : ORDINAL1.isOrdinal A) :
    ORDINAL1.isOrdinal (RELAT_1.invimage phi A) := by
  refine ORDINAL1.th19 fun x hx => ?_
  have ⟨hxd, hfxA⟩ := (FUNCT_1.def7 hphi.1.1.2).mp hx
  have hxO : ORDINAL1.isOrdinal x := ORDINAL1.th13 hphi.1.2 hxd
  refine ⟨hxO, fun y hy => ?_⟩
  have hyO : ORDINAL1.isOrdinal y := ORDINAL1.th13 hxO hy
  have hyd : y ∈ RELAT_1.dom phi := hphi.1.2.1 x hxd y hy
  have hfy_lt : FUNCT_1.apply phi y ∈ FUNCT_1.apply phi x := hinc y x hyO hxO hy hxd
  exact (FUNCT_1.def7 hphi.1.1.2).mpr ⟨hyd, hA.1 _ hfxA _ hfy_lt⟩

/-- `ORDINAL4:12` — `f1 is increasing → f2 * f1 is Ordinal-Sequence` (Mizar `f2 * f1 = comp f1 f2`). -/
theorem th12 {f1 f2 : TarskiSet.{u}}
    (hf1 : ORDINAL2.isOrdinalSequence f1) (hf2 : ORDINAL2.isOrdinalSequence f2)
    (hinc : ORDINAL2.isIncreasing f1) :
    ORDINAL2.isOrdinalSequence (RELAT_1.comp f1 f2) := by
  have hfun : FUNCT_1.isFunction (RELAT_1.comp f1 f2) := FUNCT_1.comp_isFunction hf1.1.1 hf2.1.1
  have hdom_eq : RELAT_1.dom (RELAT_1.comp f1 f2) = RELAT_1.invimage f1 (RELAT_1.dom f2) :=
    RELAT_1.th147
  have hdomO : ORDINAL1.isOrdinal (RELAT_1.dom (RELAT_1.comp f1 f2)) :=
    hdom_eq.symm ▸ th11 hf1 hinc hf2.1.2
  refine ⟨⟨hfun, hdomO⟩, ?_⟩
  obtain ⟨B, hB, hsub⟩ := hf2.2
  exact ⟨B, hB, fun y hy => hsub y (RELAT_1.th26 y hy)⟩

/-- `ORDINAL4:13` — Composition of increasing ordinal sequences is increasing. -/
theorem th13 {f1 f2 : TarskiSet.{u}}
    (hf1 : ORDINAL2.isOrdinalSequence f1) (hf2 : ORDINAL2.isOrdinalSequence f2)
    (hi1 : ORDINAL2.isIncreasing f1) (hi2 : ORDINAL2.isIncreasing f2) :
    ∃ phi, ORDINAL2.isOrdinalSequence phi ∧ phi = RELAT_1.comp f2 f1 ∧ ORDINAL2.isIncreasing phi := by
  refine ⟨RELAT_1.comp f2 f1, th12 hf2 hf1 hi2, rfl, ?_⟩
  intro A B hA hB hAB hBd
  have hAd : A ∈ RELAT_1.dom (RELAT_1.comp f2 f1) := (th12 hf2 hf1 hi2).1.2.1 B hBd A hAB
  have hBf2 : B ∈ RELAT_1.dom f2 := ((FUNCT_1.th11 (f := f2) (g := f1) (x := B) hf2.1.1.2).mp hBd).1
  have hf2B_f1 : FUNCT_1.apply f2 B ∈ RELAT_1.dom f1 := ((FUNCT_1.th11 (f := f2) (g := f1) (x := B) hf2.1.1.2).mp hBd).2
  have hAf2 : A ∈ RELAT_1.dom f2 := ((FUNCT_1.th11 (f := f2) (g := f1) (x := A) hf2.1.1.2).mp hAd).1
  rw [FUNCT_1.th12 hf2.1.1.2 hf1.1.1.2 hAd, FUNCT_1.th12 hf2.1.1.2 hf1.1.1.2 hBd]
  exact hi1 _ _ (apply_os_isOrdinal hf2 hAf2) (apply_os_isOrdinal hf2 hBf2)
    (hi2 A B hA hB hAB hBf2) hf2B_f1

/-- `ORDINAL4:14` — Limit along an increasing cofinal subsequence. -/
theorem th14 {f1 f2 fi A : TarskiSet.{u}}
    (hf1 : ORDINAL2.isOrdinalSequence f1) (hf2 : ORDINAL2.isOrdinalSequence f2)
    (_hA : ORDINAL1.isOrdinal A)
    (hi1 : ORDINAL2.isIncreasing f1) (hl2 : ORDINAL2.isLimesOf A f2)
    (hsup : ORDINAL2.sequenceSup f1 = RELAT_1.dom f2)
    (hfi : fi = RELAT_1.comp f1 f2) :
    ORDINAL2.isLimesOf A fi := by
  subst hfi
  have hdom_eq : RELAT_1.dom (RELAT_1.comp f1 f2) = RELAT_1.dom f1 := by
    refine RELAT_1.th27 fun y hy => ?_
    rw [← hsup]
    exact ORDINAL2.th19 (ORDINAL2.th48 hf1 hy) hy
  constructor
  · intro hA0
    obtain ⟨B, hB, hBd2, hBall⟩ := hl2.1 hA0
    obtain ⟨Y, hYO, hYrng, hBY⟩ := ORDINAL2.th21 hB (hsup.symm ▸ hBd2)
    obtain ⟨D, hDd, hYD⟩ := (FUNCT_1.def3 hf1.1.1.2).mp hYrng
    have hDO : ORDINAL1.isOrdinal D := ORDINAL1.th13 hf1.1.2 hDd
    refine ⟨D, hDO, hdom_eq.symm ▸ hDd, fun E hE hDE hEd => ?_⟩
    have hEf1 : E ∈ RELAT_1.dom f1 := hdom_eq ▸ hEd
    have hf1E_d2 : FUNCT_1.apply f1 E ∈ RELAT_1.dom f2 :=
      hsup ▸ ORDINAL2.th19 (apply_os_isOrdinal hf1 hEf1) (FUNCT_1.th3 hf1.1.1.2 hEf1)
    have hB_le : B ⊆ FUNCT_1.apply f1 E := fun z hz =>
      th9 hf1 hi1 hDO hE hDE hEf1 z (hYD ▸ hBY z hz)
    rw [FUNCT_1.th12 hf1.1.1.2 hf2.1.1.2 hEd]
    exact hBall _ (apply_os_isOrdinal hf1 hEf1) hB_le hf1E_d2
  · intro hAne B C hB hC hBA hAC
    obtain ⟨D0, hD0, hD0d2, hD0all⟩ := hl2.2 hAne B C hB hC hBA hAC
    obtain ⟨Y, hYO, hYrng, hD0Y⟩ := ORDINAL2.th21 hD0 (hsup.symm ▸ hD0d2)
    obtain ⟨D, hDd, hYD⟩ := (FUNCT_1.def3 hf1.1.1.2).mp hYrng
    have hDO : ORDINAL1.isOrdinal D := ORDINAL1.th13 hf1.1.2 hDd
    refine ⟨D, hDO, hdom_eq.symm ▸ hDd, fun E hE hDE hEd => ?_⟩
    have hEf1 : E ∈ RELAT_1.dom f1 := hdom_eq ▸ hEd
    have hf1E_d2 : FUNCT_1.apply f1 E ∈ RELAT_1.dom f2 :=
      hsup ▸ ORDINAL2.th19 (apply_os_isOrdinal hf1 hEf1) (FUNCT_1.th3 hf1.1.1.2 hEf1)
    have hD0_le : D0 ⊆ FUNCT_1.apply f1 E := fun z hz =>
      th9 hf1 hi1 hDO hE hDE hEf1 z (hYD ▸ hD0Y z hz)
    rw [FUNCT_1.th12 hf1.1.1.2 hf2.1.1.2 hEd]
    exact hD0all _ (apply_os_isOrdinal hf1 hEf1) hD0_le hf1E_d2

/-- `ORDINAL4:15` — Restriction of an increasing ordinal sequence to an ordinal `A` is increasing. -/
theorem th15 {phi A : TarskiSet.{u}}
    (hphi : ORDINAL2.isOrdinalSequence phi) (hA : ORDINAL1.isOrdinal A)
    (hinc : ORDINAL2.isIncreasing phi) :
    ORDINAL2.isIncreasing (RELAT_1.restrict phi A) := by
  intro B C hB hC hBC hCd
  have ⟨hCphi, hCA⟩ := (XBOOLE_0.def4 (RELAT_1.dom phi) A C).mp ((RELAT_1.th61 (R := phi) (X := A)) ▸ hCd)
  have hBd : B ∈ RELAT_1.dom (RELAT_1.restrict phi A) :=
    (RELAT_1.th61 (R := phi) (X := A)).symm ▸
      (XBOOLE_0.def4 (RELAT_1.dom phi) A B).mpr ⟨hphi.1.2.1 C hCphi B hBC, hA.1 C hCA B hBC⟩
  rw [FUNCT_1.th47 hphi.1.1.2 hBd, FUNCT_1.th47 hphi.1.1.2 hCd]
  exact hinc B C hB hC hBC hCphi

/-- `ORDINAL4:16` — `phi is increasing ∧ dom phi is limit_ordinal → sup phi is limit_ordinal`. -/
theorem th16 {phi : TarskiSet.{u}}
    (hphi : ORDINAL2.isOrdinalSequence phi) (hinc : ORDINAL2.isIncreasing phi)
    (hlim : ORDINAL1.isLimitOrdinal (RELAT_1.dom phi)) :
    ORDINAL1.isLimitOrdinal (ORDINAL2.sequenceSup phi) := by
  refine (ORDINAL1.th28 (ORDINAL2.sup_isOrdinal _)).mpr fun A hAsup => ?_
  have hAO : ORDINAL1.isOrdinal A := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hAsup
  obtain ⟨Y, hYO, hYrng, hAY⟩ := ORDINAL2.th21 hAO hAsup
  obtain ⟨B, hBd, hYB⟩ := (FUNCT_1.def3 hphi.1.1.2).mp hYrng
  have hBO : ORDINAL1.isOrdinal B := ORDINAL1.th13 hphi.1.2 hBd
  have hsBd : ORDINAL1.succ B ∈ RELAT_1.dom phi := (ORDINAL1.th28 hphi.1.2).mp hlim B hBd
  have hlt : FUNCT_1.apply phi B ∈ FUNCT_1.apply phi (ORDINAL1.succ B) :=
    hinc B (ORDINAL1.succ B) hBO (ORDINAL1.th17 hBO) (ORDINAL1.th6 B) hsBd
  have hA_lt : A ∈ FUNCT_1.apply phi (ORDINAL1.succ B) :=
    ORDINAL1.th12 hAO.1 hYO (apply_os_isOrdinal hphi hsBd) hAY (hYB.symm ▸ hlt)
  have hsA_le : ORDINAL1.succ A ⊆ FUNCT_1.apply phi (ORDINAL1.succ B) :=
    (ORDINAL1.th21 hAO (apply_os_isOrdinal hphi hsBd)).mp hA_lt
  have hmem : FUNCT_1.apply phi (ORDINAL1.succ B) ∈ ORDINAL2.sequenceSup phi :=
    ORDINAL2.th19 (apply_os_isOrdinal hphi hsBd) (FUNCT_1.th3 hphi.1.1.2 hsBd)
  exact ORDINAL1.th12 (ORDINAL1.th17 hAO).1 (apply_os_isOrdinal hphi hsBd)
    (ORDINAL2.sup_isOrdinal _) hsA_le hmem

/-- `ORDINAL4:17` — Composition of continuous (with inner increasing) ordinal sequences is continuous. -/
theorem th17 {fi psi phi : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hpsi : ORDINAL2.isOrdinalSequence psi)
    (hinc : ORDINAL2.isIncreasing fi) (hc1 : ORDINAL2.isContinuous fi)
    (hc2 : ORDINAL2.isContinuous psi) (hphi : phi = RELAT_1.comp fi psi) :
    ORDINAL2.isContinuous phi := by
  subst hphi
  intro A hA hAd hAne hAlim
  have hAfi : A ∈ RELAT_1.dom fi := ((FUNCT_1.th11 (f := fi) (g := psi) (x := A) hfi.1.1.2).mp hAd).1
  have hfiA_psi : FUNCT_1.apply fi A ∈ RELAT_1.dom psi := ((FUNCT_1.th11 (f := fi) (g := psi) (x := A) hfi.1.1.2).mp hAd).2
  have hfiA_O : ORDINAL1.isOrdinal (FUNCT_1.apply fi A) := apply_os_isOrdinal hfi hAfi
  have hA_sub : A ⊆ RELAT_1.dom fi := hfi.1.2.1 A hAfi
  have hres_dom : RELAT_1.dom (RELAT_1.restrict fi A) = A := RELAT_1.th62 hA_sub
  have hres_os : ORDINAL2.isOrdinalSequence (RELAT_1.restrict fi A) := by
    refine ⟨⟨FUNCT_1.restrict_isFunction hfi.1.1, by show ORDINAL1.isOrdinal (RELAT_1.dom _); rw [hres_dom]; exact hA⟩, ?_⟩
    obtain ⟨B, hB, hsub⟩ := hfi.2
    exact ⟨B, hB, fun y hy => hsub y (RELAT_1.th70 y hy)⟩
  have hres_inc : ORDINAL2.isIncreasing (RELAT_1.restrict fi A) := by
    intro B C hB hC hBC hCd
    have hCA : C ∈ A := hres_dom ▸ hCd
    have hBA : B ∈ A := hA.1 C hCA B hBC
    have hBd : B ∈ RELAT_1.dom (RELAT_1.restrict fi A) := hres_dom.symm ▸ hBA
    rw [FUNCT_1.th47 hfi.1.1.2 hBd, FUNCT_1.th47 hfi.1.1.2 hCd]
    exact hinc B C hB hC hBC (hA_sub C hCA)
  -- By continuity of fi, fi.A is_limes_of (fi|A), and by th8, sup (fi|A) is_limes_of (fi|A), so fi.A = sup (fi|A)
  have hlim_fiA : ORDINAL2.isLimesOf (FUNCT_1.apply fi A) (RELAT_1.restrict fi A) :=
    hc1 A hA hAfi hAne hAlim
  have hlim_sup := (th8 hres_os (hres_dom.symm ▸ hAne) (hres_dom.symm ▸ hAlim) hres_inc).1
  have hfiA_eq_sup : FUNCT_1.apply fi A = ORDINAL2.sequenceSup (RELAT_1.restrict fi A) :=
    (lim_eq_of_isLimesOf hres_os hfiA_O hlim_fiA).symm.trans
      (lim_eq_of_isLimesOf hres_os (ORDINAL2.sup_isOrdinal _) hlim_sup)
  -- Since fi|A is increasing on limit A ≠ ∅, fi.A = sup (fi|A) is a nonzero limit ordinal
  have hfiA_lim : ORDINAL1.isLimitOrdinal (FUNCT_1.apply fi A) :=
    hfiA_eq_sup.symm ▸ th16 hres_os hres_inc (hres_dom.symm ▸ hAlim)
  have hfiA_ne : FUNCT_1.apply fi A ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h0A : (∅ : TarskiSet.{u}) ∈ A := ord_exists_mem_of_ne_empty hA hAne
    have hmem : FUNCT_1.apply (RELAT_1.restrict fi A) ∅ ∈ ORDINAL2.sequenceSup (RELAT_1.restrict fi A) :=
      ORDINAL2.th19 (apply_os_isOrdinal hres_os (hres_dom.symm ▸ h0A))
        (FUNCT_1.th3 hres_os.1.1.2 (hres_dom.symm ▸ h0A))
    rw [← hfiA_eq_sup, h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  -- By continuity of psi at fi.A, psi.(fi.A) is_limes_of (psi | fi.A)
  have hlim_psi : ORDINAL2.isLimesOf (FUNCT_1.apply psi (FUNCT_1.apply fi A))
      (RELAT_1.restrict psi (FUNCT_1.apply fi A)) :=
    hc2 (FUNCT_1.apply fi A) hfiA_O hfiA_psi hfiA_ne hfiA_lim
  have hpsi_res_dom : RELAT_1.dom (RELAT_1.restrict psi (FUNCT_1.apply fi A)) = FUNCT_1.apply fi A :=
    RELAT_1.th62 (hpsi.1.2.1 _ hfiA_psi)
  have hpsi_res_os : ORDINAL2.isOrdinalSequence (RELAT_1.restrict psi (FUNCT_1.apply fi A)) := by
    refine ⟨⟨FUNCT_1.restrict_isFunction hpsi.1.1, by show ORDINAL1.isOrdinal (RELAT_1.dom _); rw [hpsi_res_dom]; exact hfiA_O⟩, ?_⟩
    obtain ⟨B, hB, hsub⟩ := hpsi.2
    exact ⟨B, hB, fun y hy => hsub y (RELAT_1.th70 y hy)⟩
  -- Show (psi * fi)|A = (psi | fi.A) * (fi | A)
  have hcomp_eq : RELAT_1.restrict (RELAT_1.comp fi psi) A =
      RELAT_1.comp (RELAT_1.restrict fi A) (RELAT_1.restrict psi (FUNCT_1.apply fi A)) := by
    have hphi_os := th12 hfi hpsi hinc
    have hAsub_phi : A ⊆ RELAT_1.dom (RELAT_1.comp fi psi) := hphi_os.1.2.1 A hAd
    have hd_lhs : RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp fi psi) A) = A := RELAT_1.th62 hAsub_phi
    have hd_rhs : RELAT_1.dom (RELAT_1.comp (RELAT_1.restrict fi A) (RELAT_1.restrict psi (FUNCT_1.apply fi A))) = A := by
      have h1 : RELAT_1.dom (RELAT_1.comp (RELAT_1.restrict fi A) (RELAT_1.restrict psi (FUNCT_1.apply fi A))) =
          RELAT_1.dom (RELAT_1.restrict fi A) := RELAT_1.th27 fun y hy => by
        rw [hpsi_res_dom, hfiA_eq_sup]
        exact ORDINAL2.th19 (ORDINAL2.th48 hres_os hy) hy
      exact h1.trans hres_dom
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hphi_os.1.1)
      (FUNCT_1.comp_isFunction hres_os.1.1 hpsi_res_os.1.1) (hd_lhs.trans hd_rhs.symm) ?_
    intro x hx
    have hxA : x ∈ A := hd_lhs ▸ hx
    have hx_rhs : x ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.restrict fi A) (RELAT_1.restrict psi (FUNCT_1.apply fi A))) :=
      hd_rhs.symm ▸ hxA
    have hx_res : x ∈ RELAT_1.dom (RELAT_1.restrict fi A) := hres_dom.symm ▸ hxA
    rw [FUNCT_1.th47 hphi_os.1.1.2 hx, FUNCT_1.th12 hfi.1.1.2 hpsi.1.1.2 (hAsub_phi x hxA),
        FUNCT_1.th12 hres_os.1.1.2 hpsi_res_os.1.1.2 hx_rhs,
        FUNCT_1.th47 hfi.1.1.2 hx_res]
    have hfix_in : FUNCT_1.apply fi x ∈ RELAT_1.dom (RELAT_1.restrict psi (FUNCT_1.apply fi A)) := by
      rw [hpsi_res_dom]
      exact hinc x A (ORDINAL1.th13 hA hxA) hA hxA hAfi
    rw [FUNCT_1.th47 hpsi.1.1.2 hfix_in]
  rw [FUNCT_1.th12 hfi.1.1.2 hpsi.1.1.2 hAd]
  exact th14 hres_os hpsi_res_os (apply_os_isOrdinal hpsi hfiA_psi) hres_inc hlim_psi
    (hfiA_eq_sup.symm.trans hpsi_res_dom.symm) hcomp_eq

/-- `ORDINAL4:18` — `(∀ A ∈ dom fi, fi.A = C +^ A) → fi is increasing`. -/
theorem th18 {fi C : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hC : ORDINAL1.isOrdinal C)
    (hval : ∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply fi A = C +ᵒ A) :
    ORDINAL2.isIncreasing fi := by
  intro A B hA hB hAB hBd
  have hAd : A ∈ RELAT_1.dom fi := hfi.1.2.1 B hBd A hAB
  rw [hval A hA hAd, hval B hB hBd]
  exact ORDINAL2.th32 hA hB hC hAB

/-- `ORDINAL4:19` — `C ≠ ∅ ∧ (∀ A ∈ dom fi, fi.A = A *^ C) → fi is increasing`. -/
theorem th19 {fi C : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hC : ORDINAL1.isOrdinal C) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hval : ∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply fi A = A *ᵒ C) :
    ORDINAL2.isIncreasing fi := by
  intro A B hA hB hAB hBd
  have hAd : A ∈ RELAT_1.dom fi := hfi.1.2.1 B hBd A hAB
  rw [hval A hA hAd, hval B hB hBd]
  exact ORDINAL2.th40 hA hB hC hCne hAB

/-! ## `Th20`–`Th32` — Ordinal exponentiation laws -/

private theorem mk_exp_seq {C A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ∃ fi : TarskiSet.{u}, ORDINAL2.isOrdinalSequence fi ∧ RELAT_1.dom fi = A ∧
      ∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply fi B = ORDINAL2.ordinalExp C B := by
  obtain ⟨fi, hfi_fun, hfi_dom, hfi_val⟩ := FUNCT_1.sch_Lambda A (fun B => ORDINAL2.ordinalExp C B)
  refine ⟨fi, ⟨⟨hfi_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom fi); rw [hfi_dom]; exact hA⟩, ?_⟩,
    hfi_dom, fun B _ hB => hfi_val B hB⟩
  refine ⟨ORDINAL2.sup (RELAT_1.rng fi), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
  obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hfi_fun.2).mp hy
  exact ORDINAL2.th19 (by rw [hfi_val e (hfi_dom ▸ hed)]; exact ORDINAL2.ordinalExp_isOrdinal C e) hy

/-- `ORDINAL4:20` — `A ≠ ∅ → exp(∅, A) = ∅`. -/
theorem th20 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u})) :
    ORDINAL2.ordinalExp (∅ : TarskiSet.{u}) A = (∅ : TarskiSet.{u}) := by
  revert hne
  refine ORDINAL2.sch_OrdinalInd
    (fun X => X ≠ (∅ : TarskiSet.{u}) → ORDINAL2.ordinalExp (∅ : TarskiSet.{u}) X = (∅ : TarskiSet.{u}))
    (fun h => (h rfl).elim) ?_ ?_ A hA
  · intro B hB _ _
    rw [ORDINAL2.th44 ORDINAL1.empty_isOrdinal hB, ORDINAL2.th35 (ORDINAL2.ordinalExp_isOrdinal ∅ B)]
  · intro B hB hBne hBlim ih _
    obtain ⟨fi, hfi_os, hfi_dom, hfi_val⟩ := mk_exp_seq (C := (∅ : TarskiSet.{u})) hB
    rw [ORDINAL2.th45 ORDINAL1.empty_isOrdinal hB hBne hBlim hfi_os hfi_dom hfi_val]
    have h1B : FUNCT_3.one ∈ B := by
      rw [one_eq_succ_zero]; exact (ORDINAL1.th28 hB).mp hBlim ∅ (ord_exists_mem_of_ne_empty hB hBne)
    have hl0 : ORDINAL2.isLimesOf (∅ : TarskiSet.{u}) fi := by
      refine ⟨fun _ => ⟨FUNCT_3.one, one_isOrdinal, hfi_dom.symm ▸ h1B, fun C hC h1C hCd => ?_⟩,
        fun h => (h rfl).elim⟩
      have hCB : C ∈ B := hfi_dom ▸ hCd
      have hCne : C ≠ (∅ : TarskiSet.{u}) := fun h0 =>
        (XBOOLE_0.empty_iff ∅).mp (h0 ▸ h1C ∅ zero_in_one)
      rw [hfi_val C hC hCB]
      exact ih C hCB hCne
    exact lim_eq_of_isLimesOf hfi_os ORDINAL1.empty_isOrdinal hl0

private theorem lm8 {C A : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hAlim : ORDINAL1.isLimitOrdinal A) :
    ∃ fi : TarskiSet.{u}, ORDINAL2.isOrdinalSequence fi ∧ RELAT_1.dom fi = A ∧
      (∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply fi B = ORDINAL2.ordinalExp C B) ∧
      ∃ D, ORDINAL1.isOrdinal D ∧ ORDINAL2.isLimesOf D fi := by
  refine Classical.byContradiction fun hno => ?_
  let P : TarskiSet.{u} → Prop := fun X =>
    X ≠ (∅ : TarskiSet.{u}) ∧ ORDINAL1.isLimitOrdinal X ∧
    ∀ fi, ORDINAL2.isOrdinalSequence fi → RELAT_1.dom fi = X →
      (∀ B, ORDINAL1.isOrdinal B → B ∈ X → FUNCT_1.apply fi B = ORDINAL2.ordinalExp C B) →
      ∀ D, ORDINAL1.isOrdinal D → ¬ ORDINAL2.isLimesOf D fi
  have hexP : ∃ X, ORDINAL1.isOrdinal X ∧ P X :=
    ⟨A, hA, hAne, hAlim, fun fi hfi hd hv D hD hlim => hno ⟨fi, hfi, hd, hv, D, hD, hlim⟩⟩
  obtain ⟨M, hM, ⟨hMne, hMlim, hMno⟩, hMmin⟩ := ORDINAL1.sch_OrdinalMin P hexP
  obtain ⟨fi, hfi_os, hfi_dom, hfi_val⟩ := mk_exp_seq (C := C) hM
  have hCne0 : C ≠ (∅ : TarskiSet.{u}) := by
    intro h0; subst h0
    have h1M : FUNCT_3.one ∈ M := by
      rw [one_eq_succ_zero]; exact (ORDINAL1.th28 hM).mp hMlim ∅ (ord_exists_mem_of_ne_empty hM hMne)
    refine hMno fi hfi_os hfi_dom hfi_val ∅ ORDINAL1.empty_isOrdinal ?_
    refine ⟨fun _ => ⟨FUNCT_3.one, one_isOrdinal, hfi_dom.symm ▸ h1M, fun E hE h1E hEd => ?_⟩,
      fun h => (h rfl).elim⟩
    have hEne : E ≠ (∅ : TarskiSet.{u}) := fun h =>
      (XBOOLE_0.empty_iff ∅).mp (h ▸ h1E ∅ zero_in_one)
    rw [hfi_val E hE (hfi_dom ▸ hEd)]; exact th20 hE hEne
  have hCne1 : C ≠ FUNCT_3.one := by
    intro h1; subst h1
    refine hMno fi hfi_os hfi_dom hfi_val FUNCT_3.one one_isOrdinal ?_
    refine ⟨fun h => (one_ne_zero h).elim, fun _ D E _ _ hD1 h1E => ?_⟩
    refine ⟨∅, ORDINAL1.empty_isOrdinal, hfi_dom.symm ▸ ord_exists_mem_of_ne_empty hM hMne,
      fun X hX _ hXd => ?_⟩
    rw [hfi_val X hX (hfi_dom ▸ hXd), (ORDINAL2.th46 hX).2]; exact ⟨hD1, h1E⟩
  have h1inC : FUNCT_3.one ∈ C := by
    rcases ORDINAL1.th14 one_isOrdinal hC with h | h | h
    · exact h
    · exact (hCne1 h.symm).elim
    · rw [one_eq_succ_zero] at h
      rcases (ORDINAL1.th8 C ∅).mp h with h0 | h0
      · exact ((XBOOLE_0.empty_iff C).mp h0).elim
      · exact (hCne0 h0).elim
  have hmono : ∀ B, ORDINAL1.isOrdinal B → ∀ B1, ORDINAL1.isOrdinal B1 → B1 ∈ B → B ∈ M →
      ORDINAL2.ordinalExp C B1 ∈ ORDINAL2.ordinalExp C B := by
    intro B hB
    refine ORDINAL2.sch_OrdinalInd
      (fun X => ∀ B1, ORDINAL1.isOrdinal B1 → B1 ∈ X → X ∈ M →
        ORDINAL2.ordinalExp C B1 ∈ ORDINAL2.ordinalExp C X)
      (fun _ _ h => ((XBOOLE_0.empty_iff _).mp h).elim) ?_ ?_ B hB
    · intro X hX ih B1 hB1 hB1s hsM
      have hXM : X ∈ M := ord_trans hM hsM (ORDINAL1.th6 X)
      have hexpne : ORDINAL2.ordinalExp C X ≠ (∅ : TarskiSet.{u}) := by
        by_cases hX0 : X = (∅ : TarskiSet.{u})
        · subst hX0; rw [ORDINAL2.th43 hC]; exact one_ne_zero
        · have h0X : (∅ : TarskiSet.{u}) ∈ X := ord_exists_mem_of_ne_empty hX hX0
          have h0in := ih ∅ ORDINAL1.empty_isOrdinal h0X hXM
          exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h0in)
      have hstep : ORDINAL2.ordinalExp C X ∈ ORDINAL2.ordinalExp C (ORDINAL1.succ X) := by
        rw [ORDINAL2.th44 hC hX]
        have h1m := (ORDINAL2.th39 (ORDINAL2.ordinalExp_isOrdinal C X)).1
        have hlt := ORDINAL2.th40 one_isOrdinal hC (ORDINAL2.ordinalExp_isOrdinal C X) hexpne h1inC
        rwa [h1m] at hlt
      rcases (ORDINAL1.th8 B1 X).mp hB1s with hB1X | rfl
      · exact ord_trans (ORDINAL2.ordinalExp_isOrdinal C (ORDINAL1.succ X)) hstep (ih B1 hB1 hB1X hXM)
      · exact hstep
    · intro X hX hXne hXlim ih B1 hB1 hB1X hXM
      obtain ⟨psi, hpsi_os, hpsi_dom, hpsi_val⟩ := mk_exp_seq (C := C) hX
      have hpsi_inc : ORDINAL2.isIncreasing psi := by
        intro Y1 Y2 hY1 hY2 h12 h2d
        have hY2X : Y2 ∈ X := hpsi_dom ▸ h2d
        have hY1X : Y1 ∈ X := ord_trans hX hY2X h12
        rw [hpsi_val Y1 hY1 hY1X, hpsi_val Y2 hY2 hY2X]
        exact ih Y2 hY2X Y1 hY1 h12 (ord_trans hM hXM hY2X)
      have hlim : ORDINAL2.lim psi = ORDINAL2.sequenceSup psi :=
        (th8 hpsi_os (hpsi_dom.symm ▸ hXne) (hpsi_dom.symm ▸ hXlim) hpsi_inc).2
      rw [ORDINAL2.th45 hC hX hXne hXlim hpsi_os hpsi_dom hpsi_val, hlim]
      have hmem : ORDINAL2.ordinalExp C B1 ∈ RELAT_1.rng psi := by
        rw [← hpsi_val B1 hB1 hB1X]
        exact (FUNCT_1.def3 hpsi_os.1.1.2).mpr ⟨B1, hpsi_dom.symm ▸ hB1X, rfl⟩
      exact ORDINAL2.th19 (ORDINAL2.ordinalExp_isOrdinal C B1) hmem
  have hfi_inc : ORDINAL2.isIncreasing fi := by
    intro B1 B2 hB1 hB2 h12 h2d
    have hB2M : B2 ∈ M := hfi_dom ▸ h2d
    have hB1M : B1 ∈ M := ord_trans hM hB2M h12
    rw [hfi_val B1 hB1 hB1M, hfi_val B2 hB2 hB2M]
    exact hmono B2 hB2 B1 hB1 h12 hB2M
  exact hMno fi hfi_os hfi_dom hfi_val (ORDINAL2.sequenceSup fi) (ORDINAL2.sup_isOrdinal _)
    (th8 hfi_os (hfi_dom.symm ▸ hMne) (hfi_dom.symm ▸ hMlim) hfi_inc).1

/-- `ORDINAL4:21` — At a non-empty limit ordinal `A`, `exp(C, A)` is the limit of `B ↦ exp(C, B)`. -/
theorem th21 {C A fi : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hAlim : ORDINAL1.isLimitOrdinal A)
    (hfi : ORDINAL2.isOrdinalSequence fi) (hdom : RELAT_1.dom fi = A)
    (hval : ∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply fi B = ORDINAL2.ordinalExp C B) :
    ORDINAL2.isLimesOf (ORDINAL2.ordinalExp C A) fi := by
  obtain ⟨psi, hpsi_os, hpsi_dom, hpsi_val, D, hD, hDlim⟩ := lm8 hC hA hAne hAlim
  have heq : fi = psi := FUNCT_1.th2 hfi.1.1 hpsi_os.1.1 (hdom.trans hpsi_dom.symm) fun x hx => by
    have hxA : x ∈ A := hdom ▸ hx
    have hxord : ORDINAL1.isOrdinal x := ORDINAL1.th13 hA hxA
    rw [hval x hxord hxA, hpsi_val x hxord hxA]
  rw [heq]
  have hD_eq : D = ORDINAL2.ordinalExp C A := by
    rw [ORDINAL2.th45 hC hA hAne hAlim hpsi_os hpsi_dom hpsi_val]
    exact (lim_eq_of_isLimesOf hpsi_os hD hDlim).symm
  rwa [← hD_eq]

/-- `ORDINAL4:22` — `C ≠ ∅ → exp(C, A) ≠ ∅`. -/
theorem th22 {C A : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (hCne : C ≠ (∅ : TarskiSet.{u})) :
    ORDINAL2.ordinalExp C A ≠ (∅ : TarskiSet.{u}) := by
  refine ORDINAL2.sch_OrdinalInd (fun X => ORDINAL2.ordinalExp C X ≠ (∅ : TarskiSet.{u}))
    (by rw [ORDINAL2.th43 hC]; exact one_ne_zero) ?_ ?_ A hA
  · intro B hB ih
    rw [ORDINAL2.th44 hC hB]
    intro h; rcases ORDINAL3.th31 hC (ORDINAL2.ordinalExp_isOrdinal C B) h with h1 | h2
    · exact hCne h1
    · exact ih h2
  · intro B hB hBne hBlim ih h0
    obtain ⟨fi, hfi_os, hfi_dom, hfi_val⟩ := mk_exp_seq (C := C) hB
    have hlim := th21 hC hB hBne hBlim hfi_os hfi_dom hfi_val
    rw [h0] at hlim
    obtain ⟨D, hD, hDd, hD0⟩ := hlim.1 rfl
    have hDB : D ∈ B := hfi_dom ▸ hDd
    have h := hD0 D hD (fun _ hz => hz) hDd
    rw [hfi_val D hD hDB] at h
    exact ih D hDB h

/-- `ORDINAL4:23` — `1 ∈ C → exp(C, A) ∈ exp(C, succ A)`. -/
theorem th23 {C A : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (h1C : FUNCT_3.one ∈ C) :
    ORDINAL2.ordinalExp C A ∈ ORDINAL2.ordinalExp C (ORDINAL1.succ A) := by
  have hCne : C ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h1C)
  rw [ORDINAL2.th44 hC hA]
  have hlt := ORDINAL2.th40 one_isOrdinal hC (ORDINAL2.ordinalExp_isOrdinal C A) (th22 hC hA hCne) h1C
  rwa [(ORDINAL2.th39 (ORDINAL2.ordinalExp_isOrdinal C A)).1] at hlt

/-- `ORDINAL4:24` — `1 ∈ C ∧ A ∈ B → exp(C, A) ∈ exp(C, B)`. -/
theorem th24 {C A B : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (h1C : FUNCT_3.one ∈ C) (hAB : A ∈ B) :
    ORDINAL2.ordinalExp C A ∈ ORDINAL2.ordinalExp C B := by
  suffices h : ∀ A, ORDINAL1.isOrdinal A → A ∈ B → ORDINAL2.ordinalExp C A ∈ ORDINAL2.ordinalExp C B from h A hA hAB
  refine ORDINAL2.sch_OrdinalInd
    (fun X => ∀ A, ORDINAL1.isOrdinal A → A ∈ X → ORDINAL2.ordinalExp C A ∈ ORDINAL2.ordinalExp C X)
    (fun _ _ h => ((XBOOLE_0.empty_iff _).mp h).elim) ?_ ?_ B hB
  · intro X hX ih A hA hAs
    rcases (ORDINAL1.th8 A X).mp hAs with hAX | rfl
    · exact ord_trans (ORDINAL2.ordinalExp_isOrdinal C (ORDINAL1.succ X)) (th23 hC hX h1C) (ih A hA hAX)
    · exact th23 hC hX h1C
  · intro X hX hXne hXlim ih A hA hAX
    obtain ⟨fi, hfi_os, hfi_dom, hfi_val⟩ := mk_exp_seq (C := C) hX
    have hfi_inc : ORDINAL2.isIncreasing fi := by
      intro Y1 Y2 hY1 hY2 h12 h2d
      have hY2X : Y2 ∈ X := hfi_dom ▸ h2d
      have hY1X : Y1 ∈ X := ord_trans hX hY2X h12
      rw [hfi_val Y1 hY1 hY1X, hfi_val Y2 hY2 hY2X]
      exact ih Y2 hY2X Y1 hY1 h12
    rw [ORDINAL2.th45 hC hX hXne hXlim hfi_os hfi_dom hfi_val,
      (th8 hfi_os (hfi_dom.symm ▸ hXne) (hfi_dom.symm ▸ hXlim) hfi_inc).2]
    have hmem : ORDINAL2.ordinalExp C A ∈ RELAT_1.rng fi := by
      rw [← hfi_val A hA hAX]
      exact (FUNCT_1.def3 hfi_os.1.1.2).mpr ⟨A, hfi_dom.symm ▸ hAX, rfl⟩
    exact ORDINAL2.th19 (ORDINAL2.ordinalExp_isOrdinal C A) hmem

/-- `ORDINAL4:25` — `1 ∈ C ∧ (∀ A ∈ dom fi, fi.A = exp(C, A)) → fi is increasing`. -/
theorem th25 {fi C : TarskiSet.{u}}
    (hfi : ORDINAL2.isOrdinalSequence fi) (hC : ORDINAL1.isOrdinal C) (h1C : FUNCT_3.one ∈ C)
    (hval : ∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom fi → FUNCT_1.apply fi A = ORDINAL2.ordinalExp C A) :
    ORDINAL2.isIncreasing fi := by
  intro A B hA hB hAB hBd
  have hAd : A ∈ RELAT_1.dom fi := hfi.1.2.1 B hBd A hAB
  rw [hval A hA hAd, hval B hB hBd]
  exact th24 hC hA hB h1C hAB

/-- `ORDINAL4:26` — At a non-empty limit ordinal `A`, for `1 ∈ C`, `exp(C, A) = sup fi`. -/
theorem th26 {C A fi : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (h1C : FUNCT_3.one ∈ C)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hAlim : ORDINAL1.isLimitOrdinal A)
    (hfi : ORDINAL2.isOrdinalSequence fi) (hdom : RELAT_1.dom fi = A)
    (hval : ∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply fi B = ORDINAL2.ordinalExp C B) :
    ORDINAL2.ordinalExp C A = ORDINAL2.sequenceSup fi := by
  have hinc : ORDINAL2.isIncreasing fi :=
    th25 hfi hC h1C (fun B hB hBd => hval B hB (hdom ▸ hBd))
  rw [ORDINAL2.th45 hC hA hAne hAlim hfi hdom hval]
  exact (th8 hfi (hdom.symm ▸ hAne) (hdom.symm ▸ hAlim) hinc).2

/-- `ORDINAL4:27` — `C ≠ ∅ ∧ A ⊆ B → exp(C, A) ⊆ exp(C, B)`. -/
theorem th27 {C A B : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hCne : C ≠ (∅ : TarskiSet.{u})) (hAB : A ⊆ B) :
    ORDINAL2.ordinalExp C A ⊆ ORDINAL2.ordinalExp C B := by
  by_cases hC1 : C = FUNCT_3.one
  · subst hC1; rw [(ORDINAL2.th46 hA).2, (ORDINAL2.th46 hB).2]
  · have h1C : FUNCT_3.one ∈ C := by
      rcases ORDINAL1.th14 one_isOrdinal hC with h | h | h
      · exact h
      · exact (hC1 h.symm).elim
      · rw [one_eq_succ_zero] at h
        rcases (ORDINAL1.th8 C ∅).mp h with h0 | h0
        · exact ((XBOOLE_0.empty_iff C).mp h0).elim
        · exact (hCne h0).elim
    by_cases hEq : A = B
    · subst hEq; exact fun _ hz => hz
    · have hlt : A ∈ B := ORDINAL1.th11 hA.1 hB ⟨hAB, hEq⟩
      exact (ORDINAL2.ordinalExp_isOrdinal C B).1 _ (th24 hC hA hB h1C hlt)

/-- `ORDINAL4:28` — `A ⊆ B → exp(A, C) ⊆ exp(B, C)`. -/
theorem th28 {A B C : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (hC : ORDINAL1.isOrdinal C)
    (hAB : A ⊆ B) :
    ORDINAL2.ordinalExp A C ⊆ ORDINAL2.ordinalExp B C := by
  refine ORDINAL2.sch_OrdinalInd (fun X => ORDINAL2.ordinalExp A X ⊆ ORDINAL2.ordinalExp B X)
    (by rw [ORDINAL2.th43 hA, ORDINAL2.th43 hB]) ?_ ?_ C hC
  · intro X hX ih
    rw [ORDINAL2.th44 hA hX, ORDINAL2.th44 hB hX]
    exact ORDINAL3.th20 hA hB (ORDINAL2.ordinalExp_isOrdinal A X) (ORDINAL2.ordinalExp_isOrdinal B X) hAB ih
  · intro X hX hXne hXlim ih
    obtain ⟨fA, hfA_os, hfA_dom, hfA_val⟩ := mk_exp_seq (C := A) hX
    obtain ⟨fB, hfB_os, hfB_dom, hfB_val⟩ := mk_exp_seq (C := B) hX
    have hlA := th21 hA hX hXne hXlim hfA_os hfA_dom hfA_val
    have hlB := th21 hB hX hXne hXlim hfB_os hfB_dom hfB_val
    refine Classical.byContradiction fun hnsub => ?_
    have hlt : ORDINAL2.ordinalExp B X ∈ ORDINAL2.ordinalExp A X := by
      rcases ORDINAL1.th14 (ORDINAL2.ordinalExp_isOrdinal A X) (ORDINAL2.ordinalExp_isOrdinal B X) with h | h | h
      · exact (hnsub ((ORDINAL2.ordinalExp_isOrdinal B X).1 _ h)).elim
      · exact (hnsub (h ▸ fun _ hz => hz)).elim
      · exact h
    have hAne : ORDINAL2.ordinalExp A X ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hlt)
    have hBne_or : ORDINAL2.ordinalExp B X = (∅ : TarskiSet.{u}) ∨ ORDINAL2.ordinalExp B X ≠ (∅ : TarskiSet.{u}) :=
      Classical.em _
    rcases hBne_or with hB0 | hBne
    · obtain ⟨D1, hD1, hD1d, hD1v⟩ := hlB.1 hB0
      obtain ⟨D2, hD2, hD2d, hD2v⟩ := hlA.2 hAne (ORDINAL2.ordinalExp B X) (ORDINAL1.succ (ORDINAL2.ordinalExp A X))
        (ORDINAL2.ordinalExp_isOrdinal B X) (ORDINAL1.th17 (ORDINAL2.ordinalExp_isOrdinal A X))
        hlt (ORDINAL1.th6 _)
      have hD : ∃ D, ORDINAL1.isOrdinal D ∧ D ∈ X ∧ D1 ⊆ D ∧ D2 ⊆ D := by
        rcases ORDINAL1.th14 hD1 hD2 with h | h | h
        · exact ⟨D2, hD2, hfA_dom ▸ hD2d, hD2.1 _ h, fun _ hz => hz⟩
        · exact ⟨D1, hD1, hfB_dom ▸ hD1d, fun _ hz => hz, h ▸ fun _ hz => hz⟩
        · exact ⟨D1, hD1, hfB_dom ▸ hD1d, fun _ hz => hz, hD1.1 _ h⟩
      obtain ⟨D, hD, hDX, h1D, h2D⟩ := hD
      have hBv := hD1v D hD h1D (hfB_dom.symm ▸ hDX)
      have hAv := (hD2v D hD h2D (hfA_dom.symm ▸ hDX)).1
      rw [hfB_val D hD hDX] at hBv
      rw [hfA_val D hD hDX] at hAv
      have hsub := ih D hDX
      rw [hBv] at hsub
      exact (XBOOLE_0.empty_iff _).mp (hsub _ hAv)
    · obtain ⟨D1, hD1, hD1d, hD1v⟩ := hlB.2 hBne (∅ : TarskiSet.{u}) (ORDINAL2.ordinalExp A X)
        ORDINAL1.empty_isOrdinal (ORDINAL2.ordinalExp_isOrdinal A X)
        (ord_exists_mem_of_ne_empty (ORDINAL2.ordinalExp_isOrdinal B X) hBne) hlt
      obtain ⟨D2, hD2, hD2d, hD2v⟩ := hlA.2 hAne (ORDINAL2.ordinalExp B X) (ORDINAL1.succ (ORDINAL2.ordinalExp A X))
        (ORDINAL2.ordinalExp_isOrdinal B X) (ORDINAL1.th17 (ORDINAL2.ordinalExp_isOrdinal A X))
        hlt (ORDINAL1.th6 _)
      have hD : ∃ D, ORDINAL1.isOrdinal D ∧ D ∈ X ∧ D1 ⊆ D ∧ D2 ⊆ D := by
        rcases ORDINAL1.th14 hD1 hD2 with h | h | h
        · exact ⟨D2, hD2, hfA_dom ▸ hD2d, hD2.1 _ h, fun _ hz => hz⟩
        · exact ⟨D1, hD1, hfB_dom ▸ hD1d, fun _ hz => hz, h ▸ fun _ hz => hz⟩
        · exact ⟨D1, hD1, hfB_dom ▸ hD1d, fun _ hz => hz, hD1.1 _ h⟩
      obtain ⟨D, hD, hDX, h1D, h2D⟩ := hD
      have hBv := (hD1v D hD h1D (hfB_dom.symm ▸ hDX)).2
      have hAv := (hD2v D hD h2D (hfA_dom.symm ▸ hDX)).1
      rw [hfB_val D hD hDX] at hBv
      rw [hfA_val D hD hDX] at hAv
      -- Wait: hBv gives exp(B, D) ∈ exp(A, X), hAv gives exp(B, X) ∈ exp(A, D), not a direct contradiction!
      -- Instead, use (ORDINAL2.ordinalExp B X) directly as upper bound? No, exp(B, D) ≤ exp(B, X)!
      -- Even better: for C = B, if B = ∅ then A = ∅ (done); if B = 1 then A ⊆ 1 so A = ∅ or A = 1 (done);
      -- if 1 ∈ B then exp(B, D) ∈ exp(B, X) for all D ∈ X by th24!
      -- So exp(A, D) ⊆ exp(B, D) ∈ exp(B, X), hence exp(A, D) ∈ exp(B, X) (since exp(B, X) is transitive & ordinal)!
      -- Contradicts hAv : exp(B, X) ∈ exp(A, D)!
      have hB1 : FUNCT_3.one ∈ B := by
        rcases ORDINAL1.th14 one_isOrdinal hB with h | h | h
        · exact h
        · -- B = 1 → exp(B, X) = 1; A ⊆ 1 → A = ∅ or A = 1 → exp(A, X) = ∅ or 1 ⊆ 1
          subst h; rw [(ORDINAL2.th46 hX).2] at hlt
          have hA1 : A = (∅ : TarskiSet.{u}) ∨ A = FUNCT_3.one := by
            by_cases h0 : A = (∅ : TarskiSet.{u})
            · exact Or.inl h0
            · right; exact eq_of_sub (fun x hx => hAB x hx) (fun x hx => by
                rw [one_eq_succ_zero] at hx
                rcases (ORDINAL1.th8 x ∅).mp hx with h' | rfl
                · exact ((XBOOLE_0.empty_iff x).mp h').elim
                · exact ord_exists_mem_of_ne_empty hA h0)
          rcases hA1 with rfl | rfl
          · rw [th20 hX hXne] at hlt; exact ((XBOOLE_0.empty_iff _).mp hlt).elim
          · rw [(ORDINAL2.th46 hX).2] at hlt; exact (ORDINAL1.not_mem_self _ hlt).elim
        · rw [one_eq_succ_zero] at h
          rcases (ORDINAL1.th8 B ∅).mp h with h0 | h0
          · exact ((XBOOLE_0.empty_iff B).mp h0).elim
          · subst h0; rw [th20 hX hXne] at hBne; exact (hBne rfl).elim
      have hBD_lt : ORDINAL2.ordinalExp B D ∈ ORDINAL2.ordinalExp B X := th24 hB hD hX hB1 hDX
      have hAD_sub : ORDINAL2.ordinalExp A D ⊆ ORDINAL2.ordinalExp B D := ih D hDX
      have hcontra : ORDINAL2.ordinalExp B X ∈ ORDINAL2.ordinalExp B D := hAD_sub _ hAv
      exact ORDINAL1.not_mem_self _ (ord_trans (ORDINAL2.ordinalExp_isOrdinal B X) hBD_lt hcontra)

/-- `ORDINAL4:29` — `1 ∈ C ∧ A ≠ ∅ → 1 ∈ exp(C, A)`. -/
theorem th29 {C A : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A)
    (h1C : FUNCT_3.one ∈ C) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    FUNCT_3.one ∈ ORDINAL2.ordinalExp C A := by
  have h := th24 hC ORDINAL1.empty_isOrdinal hA h1C (ord_exists_mem_of_ne_empty hA hAne)
  rwa [ORDINAL2.th43 hC] at h


private theorem mul_limit_eq_sup {A B fi : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u})) (hBlim : ORDINAL1.isLimitOrdinal B)
    (hfi : ORDINAL2.isOrdinalSequence fi) (hdom : RELAT_1.dom fi = B)
    (hv : ∀ E, ORDINAL1.isOrdinal E → E ∈ B → FUNCT_1.apply fi E = E *ᵒ A) :
    B *ᵒ A = ORDINAL2.sequenceSup fi := by
  refine eq_of_sub ?_ ?_
  · rw [ORDINAL2.th37 hA hB hBne hBlim hfi hdom hv]
    intro z hz
    obtain ⟨Y, hzY, hY⟩ := (TARSKI.def4 (ORDINAL2.sequenceSup fi) z).mp hz
    exact ord_trans (ORDINAL2.sup_isOrdinal _) hY hzY
  · intro z hz
    have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
    obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
    obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hfi.1.1.2).mp hyrng
    have hEB : E ∈ B := hdom ▸ hEd
    have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hB hEB
    rw [hv E hE hEB] at hzy hyord
    exact mem_of_sub_mem hzord hyord (ORDINAL2.ordinalMul_isOrdinal B A) hzy (ORDINAL2.th40 hE hB hA hAne hEB)

/-- `ORDINAL4:30` — `exp(C, A +^ B) = exp(C, B) *^ exp(C, A)`. -/
theorem th30 {C A B : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    ORDINAL2.ordinalExp C (A +ᵒ B) = ORDINAL2.ordinalExp C B *ᵒ ORDINAL2.ordinalExp C A := by
  refine ORDINAL2.sch_OrdinalInd
    (fun X => ORDINAL2.ordinalExp C (A +ᵒ X) = ORDINAL2.ordinalExp C X *ᵒ ORDINAL2.ordinalExp C A)
    ?_ ?_ ?_ B hB
  · rw [ORDINAL2.th27 hA, ORDINAL2.th43 hC, (ORDINAL2.th39 (ORDINAL2.ordinalExp_isOrdinal C A)).1]
  · intro X hX ih
    rw [ORDINAL2.th28 hA hX, ORDINAL2.th44 hC (ORDINAL2.ordinalAdd_isOrdinal A X), ih,
      ORDINAL2.th44 hC hX, ORDINAL3.th50 hC (ORDINAL2.ordinalExp_isOrdinal C X) (ORDINAL2.ordinalExp_isOrdinal C A)]
  · intro X hX hXne hXlim ih
    by_cases hC0 : C = (∅ : TarskiSet.{u})
    · subst hC0
      have hAXne : (A +ᵒ X) ≠ (∅ : TarskiSet.{u}) := fun h => hXne (ORDINAL3.th26 hA hX h).2
      rw [th20 (ORDINAL2.ordinalAdd_isOrdinal A X) hAXne, th20 hX hXne,
        ORDINAL2.th35 (ORDINAL2.ordinalExp_isOrdinal ∅ A)]
    · by_cases hC1 : C = FUNCT_3.one
      · subst hC1
        rw [(ORDINAL2.th46 (ORDINAL2.ordinalAdd_isOrdinal A X)).2, (ORDINAL2.th46 hX).2, (ORDINAL2.th46 hA).2,
          (ORDINAL2.th39 one_isOrdinal).1]
      · have h1C : FUNCT_3.one ∈ C := by
          rcases ORDINAL1.th14 one_isOrdinal hC with h | h | h
          · exact h
          · exact (hC1 h.symm).elim
          · rw [one_eq_succ_zero] at h
            rcases (ORDINAL1.th8 C ∅).mp h with h0 | h0
            · exact ((XBOOLE_0.empty_iff C).mp h0).elim
            · exact (hC0 h0).elim
        obtain ⟨fi, hfi_os, hfi_dom, hfi_val⟩ := mk_exp_seq (C := C) (ORDINAL2.ordinalAdd_isOrdinal A X)
        obtain ⟨psi, hpsi_os, hpsi_dom, hpsi_val⟩ := mk_exp_seq (C := C) hX
        obtain ⟨xi, hxi_fun, hxi_dom, hxi_val⟩ :=
          FUNCT_1.sch_Lambda X (fun E => ORDINAL2.ordinalExp C E *ᵒ ORDINAL2.ordinalExp C A)
        have hxi_os : ORDINAL2.isOrdinalSequence xi := by
          refine ⟨⟨hxi_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom xi); rw [hxi_dom]; exact hX⟩, ?_⟩
          refine ⟨ORDINAL2.sup (RELAT_1.rng xi), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
          obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hxi_fun.2).mp hy
          exact ORDINAL2.th19 (by rw [hxi_val e (hxi_dom ▸ hed)]; exact ORDINAL2.ordinalMul_isOrdinal _ _) hy
        have hAXne : (A +ᵒ X) ≠ (∅ : TarskiSet.{u}) := fun h => hXne (ORDINAL3.th26 hA hX h).2
        have hAXlim : ORDINAL1.isLimitOrdinal (A +ᵒ X) := ORDINAL3.th29 hX hA hXne hXlim
        rw [th26 hC (ORDINAL2.ordinalAdd_isOrdinal A X) h1C hAXne hAXlim hfi_os hfi_dom hfi_val]
        have hmul_eq : ORDINAL2.ordinalExp C X *ᵒ ORDINAL2.ordinalExp C A = ORDINAL2.sequenceSup xi := by
          rw [th26 hC hX h1C hXne hXlim hpsi_os hpsi_dom hpsi_val]
          have hpsi_inc : ORDINAL2.isIncreasing psi := th25 hpsi_os hC h1C (fun E hE hEd => hpsi_val E hE (hpsi_dom ▸ hEd))
          refine eq_of_sub ?_ ?_
          · intro z hz
            have hL := ORDINAL2.sup_isOrdinal (RELAT_1.rng psi)
            have hLne : ORDINAL2.sequenceSup psi ≠ (∅ : TarskiSet.{u}) := by
              rw [← th26 hC hX h1C hXne hXlim hpsi_os hpsi_dom hpsi_val]; exact th22 hC hX hC0
            have hLlim : ORDINAL1.isLimitOrdinal (ORDINAL2.sequenceSup psi) := by
              refine (ORDINAL1.th28 hL).mpr fun B hBL => ?_
              have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 hL hBL
              obtain ⟨y, hyord, hyrng, hBy⟩ := ORDINAL2.th21 hB hBL
              obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hpsi_os.1.1.2).mp hyrng
              have hEX : E ∈ X := hpsi_dom ▸ hEd
              have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hX hEX
              have hsEX : ORDINAL1.succ E ∈ X := (ORDINAL1.th28 hX).mp hXlim E hEX
              have hlt : FUNCT_1.apply psi E ∈ FUNCT_1.apply psi (ORDINAL1.succ E) :=
                hpsi_inc E (ORDINAL1.succ E) hE (ORDINAL1.th17 hE) (ORDINAL1.th6 E) (hpsi_dom.symm ▸ hsEX)
              have hsEo : ORDINAL1.isOrdinal (FUNCT_1.apply psi (ORDINAL1.succ E)) := by
                rw [hpsi_val _ (ORDINAL1.th17 hE) hsEX]; exact ORDINAL2.ordinalExp_isOrdinal C _
              have h1 : B ∈ FUNCT_1.apply psi (ORDINAL1.succ E) := mem_of_sub_mem hB hyord hsEo hBy hlt
              have h2 : ORDINAL1.succ B ⊆ FUNCT_1.apply psi (ORDINAL1.succ E) := (ORDINAL1.th21 hB hsEo).mp h1
              have h3 : FUNCT_1.apply psi (ORDINAL1.succ E) ∈ ORDINAL2.sequenceSup psi :=
                ORDINAL2.th19 hsEo ((FUNCT_1.def3 hpsi_os.1.1.2).mpr ⟨ORDINAL1.succ E, hpsi_dom.symm ▸ hsEX, rfl⟩)
              exact mem_of_sub_mem (ORDINAL1.th17 hB) hsEo hL h2 h3
            obtain ⟨mul_seq, hms_fun, hms_dom, hms_val⟩ :=
              FUNCT_1.sch_Lambda (ORDINAL2.sequenceSup psi) (fun B => B *ᵒ ORDINAL2.ordinalExp C A)
            have hms_os : ORDINAL2.isOrdinalSequence mul_seq := by
              refine ⟨⟨hms_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom mul_seq); rw [hms_dom]; exact hL⟩, ?_⟩
              refine ⟨ORDINAL2.sup (RELAT_1.rng mul_seq), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
              obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hms_fun.2).mp hy
              exact ORDINAL2.th19 (by rw [hms_val e (hms_dom ▸ hed)]; exact ORDINAL2.ordinalMul_isOrdinal _ _) hy
            have hmul_sup : ORDINAL2.sequenceSup psi *ᵒ ORDINAL2.ordinalExp C A = ORDINAL2.sequenceSup mul_seq :=
              mul_limit_eq_sup (ORDINAL2.ordinalExp_isOrdinal C A) hL (th22 hC hA hC0) hLne hLlim hms_os hms_dom
                (fun B _ hBL => hms_val B hBL)
            rw [hmul_sup] at hz
            have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
            obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
            obtain ⟨B, hBd, rfl⟩ := (FUNCT_1.def3 hms_fun.2).mp hyrng
            have hBL : B ∈ ORDINAL2.sequenceSup psi := hms_dom ▸ hBd
            have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 hL hBL
            obtain ⟨w, hword, hwrng, hBw⟩ := ORDINAL2.th21 hB hBL
            obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hpsi_os.1.1.2).mp hwrng
            have hEX : E ∈ X := hpsi_dom ▸ hEd
            have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hX hEX
            rw [hms_val B hBL] at hzy hyord
            rw [hpsi_val E hE hEX] at hBw hword
            have hle : B *ᵒ ORDINAL2.ordinalExp C A ⊆ ORDINAL2.ordinalExp C E *ᵒ ORDINAL2.ordinalExp C A :=
              ORDINAL3.th20 hB (ORDINAL2.ordinalExp_isOrdinal C E) (ORDINAL2.ordinalExp_isOrdinal C A)
                (ORDINAL2.ordinalExp_isOrdinal C A) hBw (fun _ u => u)
            have hmem : ORDINAL2.ordinalExp C E *ᵒ ORDINAL2.ordinalExp C A ∈ RELAT_1.rng xi := by
              rw [← hxi_val E hEX]; exact (FUNCT_1.def3 hxi_fun.2).mpr ⟨E, hxi_dom.symm ▸ hEX, rfl⟩
            exact mem_of_sub_mem hzord (ORDINAL2.ordinalMul_isOrdinal _ _) (ORDINAL2.sup_isOrdinal _)
              (fun u hu => hle u (hzy u hu)) (ORDINAL2.th19 (ORDINAL2.ordinalMul_isOrdinal _ _) hmem)
          · intro z hz
            have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
            obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
            obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hxi_fun.2).mp hyrng
            have hEX : E ∈ X := hxi_dom ▸ hEd
            have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hX hEX
            rw [hxi_val E hEX] at hzy hyord
            have hpsiE : ORDINAL2.ordinalExp C E ∈ ORDINAL2.sequenceSup psi := by
              have hmem : ORDINAL2.ordinalExp C E ∈ RELAT_1.rng psi := by
                rw [← hpsi_val E hE hEX]; exact (FUNCT_1.def3 hpsi_os.1.1.2).mpr ⟨E, hpsi_dom.symm ▸ hEX, rfl⟩
              exact ORDINAL2.th19 (ORDINAL2.ordinalExp_isOrdinal C E) hmem
            have hlt := ORDINAL2.th40 (ORDINAL2.ordinalExp_isOrdinal C E) (ORDINAL2.sup_isOrdinal _)
              (ORDINAL2.ordinalExp_isOrdinal C A) (th22 hC hA hC0) hpsiE
            exact mem_of_sub_mem hzord hyord (ORDINAL2.ordinalMul_isOrdinal _ _) hzy hlt
        rw [hmul_eq]
        refine eq_of_sub ?_ ?_
        · intro z hz
          have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
          obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
          obtain ⟨B, hBd, rfl⟩ := (FUNCT_1.def3 hfi_os.1.1.2).mp hyrng
          have hB_AX : B ∈ A +ᵒ X := hfi_dom ▸ hBd
          have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 (ORDINAL2.ordinalAdd_isOrdinal A X) hB_AX
          rw [hfi_val B hB hB_AX] at hzy hyord
          have hEex : ∃ E, ORDINAL1.isOrdinal E ∧ E ∈ X ∧ B ⊆ A +ᵒ E := by
            rcases ORDINAL1.th14 hB hA with hBA | hBA | hAB
            · exact ⟨∅, ORDINAL1.empty_isOrdinal, ord_exists_mem_of_ne_empty hX hXne,
                by rw [ORDINAL2.th27 hA]; exact hA.1 _ hBA⟩
            · exact ⟨∅, ORDINAL1.empty_isOrdinal, ord_exists_mem_of_ne_empty hX hXne,
                by rw [ORDINAL2.th27 hA, hBA]⟩
            · have hsub : A ⊆ B := hB.1 _ hAB
              have hBA_eq := (ORDINAL3.def5 hB hA).1 hsub
              have hEX : ORDINAL3.ordinalSub B A ∈ X := by
                have hlt : A +ᵒ ORDINAL3.ordinalSub B A ∈ A +ᵒ X := hBA_eq ▸ hB_AX
                exact ORDINAL3.th22 hA (ORDINAL3.ordinalSub_isOrdinal B A) hX hlt
              exact ⟨ORDINAL3.ordinalSub B A, ORDINAL3.ordinalSub_isOrdinal B A, hEX,
                hBA_eq ▸ fun _ w => w⟩
          obtain ⟨E, hE, hEX, hBAE⟩ := hEex
          have hexp_sub := th27 hC hB (ORDINAL2.ordinalAdd_isOrdinal A E) hC0 hBAE
          rw [ih E hEX] at hexp_sub
          have hmem : ORDINAL2.ordinalExp C E *ᵒ ORDINAL2.ordinalExp C A ∈ RELAT_1.rng xi := by
            rw [← hxi_val E hEX]; exact (FUNCT_1.def3 hxi_fun.2).mpr ⟨E, hxi_dom.symm ▸ hEX, rfl⟩
          exact mem_of_sub_mem hzord (ORDINAL2.ordinalMul_isOrdinal _ _) (ORDINAL2.sup_isOrdinal _)
            (fun u hu => hexp_sub u (hzy u hu)) (ORDINAL2.th19 (ORDINAL2.ordinalMul_isOrdinal _ _) hmem)
        · intro z hz
          have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
          obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
          obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hxi_fun.2).mp hyrng
          have hEX : E ∈ X := hxi_dom ▸ hEd
          have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hX hEX
          rw [hxi_val E hEX, ← ih E hEX] at hzy hyord
          have hAE_in : (A +ᵒ E) ∈ (A +ᵒ X) := ORDINAL2.th32 hE hX hA hEX
          have hmem : ORDINAL2.ordinalExp C (A +ᵒ E) ∈ RELAT_1.rng fi := by
            rw [← hfi_val (A +ᵒ E) (ORDINAL2.ordinalAdd_isOrdinal A E) hAE_in]
            exact (FUNCT_1.def3 hfi_os.1.1.2).mpr ⟨A +ᵒ E, hfi_dom.symm ▸ hAE_in, rfl⟩
          exact mem_of_sub_mem hzord hyord (ORDINAL2.sup_isOrdinal _) hzy
            (ORDINAL2.th19 (ORDINAL2.ordinalExp_isOrdinal C _) hmem)

/-- `ORDINAL4:31` — `exp(exp(C, A), B) = exp(C, B *^ A)`. -/
theorem th31 {C A B : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    ORDINAL2.ordinalExp (ORDINAL2.ordinalExp C A) B = ORDINAL2.ordinalExp C (B *ᵒ A) := by
  refine ORDINAL2.sch_OrdinalInd
    (fun X => ORDINAL2.ordinalExp (ORDINAL2.ordinalExp C A) X = ORDINAL2.ordinalExp C (X *ᵒ A))
    ?_ ?_ ?_ B hB
  · rw [ORDINAL2.th43 (ORDINAL2.ordinalExp_isOrdinal C A), ORDINAL2.th35 hA, ORDINAL2.th43 hC]
  · intro X hX ih
    rw [ORDINAL2.th44 (ORDINAL2.ordinalExp_isOrdinal C A) hX, ih,
      ORDINAL2.th36 hA hX, th30 hC (ORDINAL2.ordinalMul_isOrdinal X A) hA]
  · intro X hX hXne hXlim ih
    by_cases hA0 : A = (∅ : TarskiSet.{u})
    · subst hA0
      rw [ORDINAL2.th43 hC, (ORDINAL2.th46 hX).2, ORDINAL2.th38 hX, ORDINAL2.th43 hC]
    · by_cases hC0 : C = (∅ : TarskiSet.{u})
      · subst hC0
        have hXAne : (X *ᵒ A) ≠ (∅ : TarskiSet.{u}) := fun h => (ORDINAL3.th31 hX hA h).elim hXne hA0
        rw [th20 hA hA0, th20 hX hXne, th20 (ORDINAL2.ordinalMul_isOrdinal X A) hXAne]
      · by_cases hC1 : C = FUNCT_3.one
        · subst hC1
          rw [(ORDINAL2.th46 hA).2, (ORDINAL2.th46 hX).2, (ORDINAL2.th46 (ORDINAL2.ordinalMul_isOrdinal X A)).2]
        · have h1C : FUNCT_3.one ∈ C := by
            rcases ORDINAL1.th14 one_isOrdinal hC with h | h | h
            · exact h
            · exact (hC1 h.symm).elim
            · rw [one_eq_succ_zero] at h
              rcases (ORDINAL1.th8 C ∅).mp h with h0 | h0
              · exact ((XBOOLE_0.empty_iff C).mp h0).elim
              · exact (hC0 h0).elim
          have h1CA : FUNCT_3.one ∈ ORDINAL2.ordinalExp C A := th29 hC hA h1C hA0
          have hXAne : (X *ᵒ A) ≠ (∅ : TarskiSet.{u}) := fun h => (ORDINAL3.th31 hX hA h).elim hXne hA0
          have hXAlim : ORDINAL1.isLimitOrdinal (X *ᵒ A) := ORDINAL3.th40 hX hA hXlim
          obtain ⟨fL, hfL_os, hfL_dom, hfL_val⟩ := mk_exp_seq (C := ORDINAL2.ordinalExp C A) hX
          obtain ⟨fR, hfR_os, hfR_dom, hfR_val⟩ := mk_exp_seq (C := C) (ORDINAL2.ordinalMul_isOrdinal X A)
          rw [th26 (ORDINAL2.ordinalExp_isOrdinal C A) hX h1CA hXne hXlim hfL_os hfL_dom hfL_val,
            th26 hC (ORDINAL2.ordinalMul_isOrdinal X A) h1C hXAne hXAlim hfR_os hfR_dom hfR_val]
          refine eq_of_sub ?_ ?_
          · intro z hz
            have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
            obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
            obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hfL_os.1.1.2).mp hyrng
            have hEX : E ∈ X := hfL_dom ▸ hEd
            have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hX hEX
            rw [hfL_val E hE hEX, ih E hEX] at hzy hyord
            have hEA_in : (E *ᵒ A) ∈ (X *ᵒ A) := ORDINAL2.th40 hE hX hA hA0 hEX
            have hmem : ORDINAL2.ordinalExp C (E *ᵒ A) ∈ RELAT_1.rng fR := by
              rw [← hfR_val (E *ᵒ A) (ORDINAL2.ordinalMul_isOrdinal E A) hEA_in]
              exact (FUNCT_1.def3 hfR_os.1.1.2).mpr ⟨E *ᵒ A, hfR_dom.symm ▸ hEA_in, rfl⟩
            exact mem_of_sub_mem hzord hyord (ORDINAL2.sup_isOrdinal _) hzy
              (ORDINAL2.th19 (ORDINAL2.ordinalExp_isOrdinal C _) hmem)
          · intro z hz
            have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
            obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
            obtain ⟨D, hDd, rfl⟩ := (FUNCT_1.def3 hfR_os.1.1.2).mp hyrng
            have hD_XA : D ∈ X *ᵒ A := hfR_dom ▸ hDd
            have hD : ORDINAL1.isOrdinal D := ORDINAL1.th13 (ORDINAL2.ordinalMul_isOrdinal X A) hD_XA
            rw [hfR_val D hD hD_XA] at hzy hyord
            obtain ⟨ms, hms_fun, hms_dom, hms_val⟩ := FUNCT_1.sch_Lambda X (fun E => E *ᵒ A)
            have hms_os : ORDINAL2.isOrdinalSequence ms := by
              refine ⟨⟨hms_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom ms); rw [hms_dom]; exact hX⟩, ?_⟩
              refine ⟨ORDINAL2.sup (RELAT_1.rng ms), ORDINAL2.sup_isOrdinal _, fun w hw => ?_⟩
              obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hms_fun.2).mp hw
              exact ORDINAL2.th19 (by rw [hms_val e (hms_dom ▸ hed)]; exact ORDINAL2.ordinalMul_isOrdinal _ _) hw
            have hXA_sup : X *ᵒ A = ORDINAL2.sequenceSup ms :=
              mul_limit_eq_sup hA hX hA0 hXne hXlim hms_os hms_dom (fun E _ hEX => hms_val E hEX)
            rw [hXA_sup] at hD_XA
            obtain ⟨w, hword, hwrng, hDw⟩ := ORDINAL2.th21 hD hD_XA
            obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hms_fun.2).mp hwrng
            have hEX : E ∈ X := hms_dom ▸ hEd
            have hE : ORDINAL1.isOrdinal E := ORDINAL1.th13 hX hEX
            rw [hms_val E hEX] at hDw hword
            have hle : ORDINAL2.ordinalExp C D ⊆ ORDINAL2.ordinalExp C (E *ᵒ A) :=
              th27 hC hD (ORDINAL2.ordinalMul_isOrdinal E A) hC0 hDw
            rw [← ih E hEX] at hle
            have hmem : ORDINAL2.ordinalExp (ORDINAL2.ordinalExp C A) E ∈ RELAT_1.rng fL := by
              rw [← hfL_val E hE hEX]
              exact (FUNCT_1.def3 hfL_os.1.1.2).mpr ⟨E, hfL_dom.symm ▸ hEX, rfl⟩
            exact mem_of_sub_mem hzord (ORDINAL2.ordinalExp_isOrdinal _ _) (ORDINAL2.sup_isOrdinal _)
              (fun u hu => hle u (hzy u hu)) (ORDINAL2.th19 (ORDINAL2.ordinalExp_isOrdinal _ _) hmem)

/-- `ORDINAL4:32` — `1 ∈ C → A ⊆ exp(C, A)`. -/
theorem th32 {C A : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hA : ORDINAL1.isOrdinal A) (h1C : FUNCT_3.one ∈ C) :
    A ⊆ ORDINAL2.ordinalExp C A := by
  refine ORDINAL2.sch_OrdinalInd (fun X => X ⊆ ORDINAL2.ordinalExp C X)
    (fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim) ?_ ?_ A hA
  · intro X hX ih
    have hlt := th23 hC hX h1C
    have hXin : X ∈ ORDINAL2.ordinalExp C (ORDINAL1.succ X) := by
      rcases ORDINAL1.th14 hX (ORDINAL2.ordinalExp_isOrdinal C X) with h | h | h
      · exact ord_trans (ORDINAL2.ordinalExp_isOrdinal C (ORDINAL1.succ X)) hlt h
      · exact Eq.subst (motive := fun t => t ∈ ORDINAL2.ordinalExp C (ORDINAL1.succ X)) h.symm hlt
      · exact (ORDINAL1.not_mem_self _ (ih _ h)).elim
    exact (ORDINAL1.th21 hX (ORDINAL2.ordinalExp_isOrdinal C (ORDINAL1.succ X))).mp hXin
  · intro X hX hXne hXlim ih z hz
    have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 hX hz
    have hsz : ORDINAL1.succ z ∈ X := (ORDINAL1.th28 hX).mp hXlim z hz
    have h1 : z ∈ ORDINAL2.ordinalExp C (ORDINAL1.succ z) := ih (ORDINAL1.succ z) hsz z (ORDINAL1.th6 z)
    exact ord_trans (ORDINAL2.ordinalExp_isOrdinal C X) (th24 hC (ORDINAL1.th17 hzord) hX h1C hsz) h1

/-! ## `sch_CriticalNumber` — Fixed point of a normal ordinal operation -/

/-- `ORDINAL4:sch 1` (`CriticalNumber`) — Every strictly increasing continuous class function
    on ordinals has a fixed point `A` with `phi A = A`. -/
theorem sch_CriticalNumber
    (phi : TarskiSet.{u} → TarskiSet.{u})
    (hord : ∀ A, ORDINAL1.isOrdinal A → ORDINAL1.isOrdinal (phi A))
    (hinc : ∀ A B, ORDINAL1.isOrdinal A → ORDINAL1.isOrdinal B → A ∈ B → phi A ∈ phi B)
    (hcont : ∀ A, ORDINAL1.isOrdinal A → A ≠ (∅ : TarskiSet.{u}) → ORDINAL1.isLimitOrdinal A →
      ∀ f, ORDINAL2.isOrdinalSequence f → RELAT_1.dom f = A →
      (∀ B, ORDINAL1.isOrdinal B → B ∈ A → FUNCT_1.apply f B = phi B) →
      ORDINAL2.isLimesOf (phi A) f) :
    ∃ A, ORDINAL1.isOrdinal A ∧ phi A = A := by
  let H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun _ x => phi x
  let D : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun _ _ => (∅ : TarskiSet.{u})
  obtain ⟨L, hL_ts, hL_dom, hL0_fn, hLs, _⟩ :=
    ORDINAL2.sch_TSExist1 (A := ORDINAL1.omega) (B0 := (∅ : TarskiSet.{u})) ORDINAL1.def11.1 H D
  have hL_fun : FUNCT_1.isFunction L := hL_ts.1
  have hL0 : FUNCT_1.apply L (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := hL0_fn ORDINAL1.def11.2.1
  have hL_ord : ∀ n, ORDINAL1.isOrdinal n → n ∈ ORDINAL1.omega → ORDINAL1.isOrdinal (FUNCT_1.apply L n) := by
    intro n hn
    refine ORDINAL2.sch_OrdinalInd (fun X => X ∈ ORDINAL1.omega → ORDINAL1.isOrdinal (FUNCT_1.apply L X))
      (fun _ => by rw [hL0]; exact ORDINAL1.empty_isOrdinal) ?_ ?_ n hn
    · intro k hk ih hsk
      have hkω : k ∈ ORDINAL1.omega := ord_trans ORDINAL1.def11.1 hsk (ORDINAL1.th6 k)
      rw [hLs k hk hsk]
      exact hord _ (ih hkω)
    · intro k hk hkne hklim _ hkω
      have hsub : ORDINAL1.omega ⊆ k := ORDINAL1.def11.2.2.2 k hk (ord_exists_mem_of_ne_empty hk hkne) hklim
      exact (ORDINAL1.not_mem_self _ (hsub _ hkω)).elim
  have hle : ∀ A, ORDINAL1.isOrdinal A → A ⊆ phi A := by
    intro A hA
    refine ORDINAL1.sch_TransfiniteInd (fun X => X ⊆ phi X) (fun X hX ih z hz => ?_) A hA
    have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 hX hz
    have hlt : phi z ∈ phi X := hinc z X hzord hX hz
    have hzle : z ⊆ phi z := ih z hz
    rcases ORDINAL1.th14 hzord (hord z hzord) with h | h | h
    · exact ord_trans (hord X hX) hlt h
    · rw [h]; exact hlt
    · exact (ORDINAL1.not_mem_self _ (hzle _ h)).elim
  by_cases hfix : ∃ n, ORDINAL1.isOrdinal n ∧ n ∈ ORDINAL1.omega ∧ phi (FUNCT_1.apply L n) = FUNCT_1.apply L n
  · obtain ⟨n, hn, hnω, heq⟩ := hfix
    exact ⟨FUNCT_1.apply L n, hL_ord n hn hnω, heq⟩
  · have hstep : ∀ n, ORDINAL1.isOrdinal n → n ∈ ORDINAL1.omega →
        FUNCT_1.apply L n ∈ FUNCT_1.apply L (ORDINAL1.succ n) := by
      intro n hn hnω
      have hsnω : ORDINAL1.succ n ∈ ORDINAL1.omega := (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n hnω
      rw [hLs n hn hsnω]
      have hsub := hle (FUNCT_1.apply L n) (hL_ord n hn hnω)
      have hne : phi (FUNCT_1.apply L n) ≠ FUNCT_1.apply L n := fun h => hfix ⟨n, hn, hnω, h⟩
      exact ORDINAL1.th11 (hL_ord n hn hnω).1 (hord _ (hL_ord n hn hnω)) ⟨hsub, fun h => hne h.symm⟩
    let A := ORDINAL2.sequenceSup L
    have hA : ORDINAL1.isOrdinal A := ORDINAL2.sup_isOrdinal _
    have hAne : A ≠ (∅ : TarskiSet.{u}) := by
      have h0in : FUNCT_1.apply L ∅ ∈ A :=
        ORDINAL2.th19 (hL_ord ∅ ORDINAL1.empty_isOrdinal ORDINAL1.def11.2.1)
          ((FUNCT_1.def3 hL_fun.2).mpr ⟨∅, hL_dom.symm ▸ ORDINAL1.def11.2.1, rfl⟩)
      exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ h0in)
    have hAlim : ORDINAL1.isLimitOrdinal A := by
      refine (ORDINAL1.th28 hA).mpr fun B hBA => ?_
      have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 hA hBA
      obtain ⟨y, hyord, hyrng, hBy⟩ := ORDINAL2.th21 hB hBA
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hL_fun.2).mp hyrng
      have hnω : n ∈ ORDINAL1.omega := hL_dom ▸ hnd
      have hn : ORDINAL1.isOrdinal n := ORDINAL1.th13 ORDINAL1.def11.1 hnω
      have hsnω : ORDINAL1.succ n ∈ ORDINAL1.omega := (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n hnω
      have h1 : B ∈ FUNCT_1.apply L (ORDINAL1.succ n) :=
        mem_of_sub_mem hB hyord (hL_ord _ (ORDINAL1.th17 hn) hsnω) hBy (hstep n hn hnω)
      have h2 : ORDINAL1.succ B ⊆ FUNCT_1.apply L (ORDINAL1.succ n) :=
        (ORDINAL1.th21 hB (hL_ord _ (ORDINAL1.th17 hn) hsnω)).mp h1
      have h3 : FUNCT_1.apply L (ORDINAL1.succ n) ∈ A :=
        ORDINAL2.th19 (hL_ord _ (ORDINAL1.th17 hn) hsnω)
          ((FUNCT_1.def3 hL_fun.2).mpr ⟨ORDINAL1.succ n, hL_dom.symm ▸ hsnω, rfl⟩)
      exact mem_of_sub_mem (ORDINAL1.th17 hB) (hL_ord _ (ORDINAL1.th17 hn) hsnω) hA h2 h3
    obtain ⟨f, hf_fun, hf_dom, hf_val⟩ := FUNCT_1.sch_Lambda A phi
    have hf_os : ORDINAL2.isOrdinalSequence f := by
      refine ⟨⟨hf_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom f); rw [hf_dom]; exact hA⟩, ?_⟩
      refine ⟨ORDINAL2.sup (RELAT_1.rng f), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
      obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hf_fun.2).mp hy
      have heA : e ∈ A := hf_dom ▸ hed
      exact ORDINAL2.th19 (by rw [hf_val e heA]; exact hord e (ORDINAL1.th13 hA heA)) hy
    have hf_inc : ORDINAL2.isIncreasing f := by
      intro B1 B2 hB1 hB2 h12 h2d
      have hB2A : B2 ∈ A := hf_dom ▸ h2d
      have hB1A : B1 ∈ A := ord_trans hA hB2A h12
      rw [hf_val B1 hB1A, hf_val B2 hB2A]; exact hinc B1 B2 hB1 hB2 h12
    have hphiA_eq : phi A = ORDINAL2.sequenceSup f := by
      have h1 := lim_eq_of_isLimesOf hf_os (hord A hA) (hcont A hA hAne hAlim f hf_os hf_dom (fun B _ hB => hf_val B hB))
      have h2 := (th8 hf_os (hf_dom.symm ▸ hAne) (hf_dom.symm ▸ hAlim) hf_inc).2
      exact h1.symm.trans h2
    refine ⟨A, hA, ?_⟩
    rw [hphiA_eq]
    refine eq_of_sub ?_ ?_
    · intro z hz
      have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
      obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
      obtain ⟨B, hBd, rfl⟩ := (FUNCT_1.def3 hf_fun.2).mp hyrng
      have hBA : B ∈ A := hf_dom ▸ hBd
      have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 hA hBA
      rw [hf_val B hBA] at hzy hyord
      obtain ⟨w, hword, hwrng, hBw⟩ := ORDINAL2.th21 hB hBA
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hL_fun.2).mp hwrng
      have hnω : n ∈ ORDINAL1.omega := hL_dom ▸ hnd
      have hn : ORDINAL1.isOrdinal n := ORDINAL1.th13 ORDINAL1.def11.1 hnω
      have hsnω : ORDINAL1.succ n ∈ ORDINAL1.omega := (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n hnω
      have hsn1ω : ORDINAL1.succ (ORDINAL1.succ n) ∈ ORDINAL1.omega :=
        (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ hsnω
      have hB_lt : B ∈ FUNCT_1.apply L (ORDINAL1.succ n) :=
        mem_of_sub_mem hB hword (hL_ord _ (ORDINAL1.th17 hn) hsnω) hBw (hstep n hn hnω)
      have hphiB : phi B ∈ phi (FUNCT_1.apply L (ORDINAL1.succ n)) :=
        hinc B _ hB (hL_ord _ (ORDINAL1.th17 hn) hsnω) hB_lt
      have hstep_n1 : FUNCT_1.apply L (ORDINAL1.succ (ORDINAL1.succ n)) = phi (FUNCT_1.apply L (ORDINAL1.succ n)) :=
        hLs (ORDINAL1.succ n) (ORDINAL1.th17 hn) hsn1ω
      rw [← hstep_n1] at hphiB
      have hLsn1 : FUNCT_1.apply L (ORDINAL1.succ (ORDINAL1.succ n)) ∈ A :=
        ORDINAL2.th19 (hL_ord _ (ORDINAL1.th17 (ORDINAL1.th17 hn)) hsn1ω)
          ((FUNCT_1.def3 hL_fun.2).mpr ⟨ORDINAL1.succ (ORDINAL1.succ n), hL_dom.symm ▸ hsn1ω, rfl⟩)
      exact ord_trans hA hLsn1 (mem_of_sub_mem hzord hyord (hL_ord _ (ORDINAL1.th17 (ORDINAL1.th17 hn)) hsn1ω) hzy hphiB)
    · rw [← hphiA_eq]; exact hle A hA

/-! ## Universe ordinals, `Ordinal of W`, `Ordinal-Sequence of W`, `Th33`–`Th38` -/

/-- Mizar mode `Ordinal of W` (`ORDINAL4`): an ordinal element of a universe `W`. -/
def isOrdinalOf (W A : TarskiSet.{u}) : Prop :=
  ORDINAL1.isOrdinal A ∧ A ∈ W

/-- Mizar mode `Ordinal-Sequence of W` (`ORDINAL4`): a total function from `On W` to `On W`. -/
def isOrdinalSequenceOf (W phi : TarskiSet.{u}) : Prop :=
  FUNCT_2.isQuasiTotal phi (ORDINAL1.On W) (ORDINAL1.On W) ∧
  RELSET_1.isRelationOf phi (ORDINAL1.On W) (ORDINAL1.On W) ∧
  FUNCT_1.isFunction phi

private theorem on_isOrdinal {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ORDINAL1.isOrdinal (ORDINAL1.On W) := by
  rw [CLASSES2.th9 hW.1.2]
  exact card_isOrdinal W

/-- Cluster: `On W` is non-empty for any universe `W`. -/
theorem on_nonempty {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    ORDINAL1.On W ≠ (∅ : TarskiSet.{u}) :=
  (CLASSES2.th51 hW).1

private theorem osOf_dom {W phi : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : isOrdinalSequenceOf W phi) :
    RELAT_1.dom phi = ORDINAL1.On W :=
  ((FUNCT_2.def1 phi (ORDINAL1.On W) (ORDINAL1.On W)).mp hphi.1).1 (on_nonempty hW)

private theorem osOf_rng {W phi : TarskiSet.{u}}
    (hphi : isOrdinalSequenceOf W phi) :
    RELAT_1.rng phi ⊆ ORDINAL1.On W := by
  intro y hy
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff phi y).mp hy
  exact (ZFMISC_1.th87.mp (hphi.2.1 _ hx)).2

/-- Cluster: every `Ordinal-Sequence of W` is an `Ordinal-Sequence`. -/
theorem isOrdinalSequence_of_isOrdinalSequenceOf {W phi : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : isOrdinalSequenceOf W phi) :
    ORDINAL2.isOrdinalSequence phi := by
  have hdom := osOf_dom hW hphi
  refine ⟨⟨hphi.2.2, ?_⟩, ⟨ORDINAL1.On W, on_isOrdinal hW, osOf_rng hphi⟩⟩
  show ORDINAL1.isOrdinal (RELAT_1.dom phi)
  rw [hdom]; exact on_isOrdinal hW

/-- `ORDINAL4:sch 2` (`UOSLambda`) — Lambda construction of an `Ordinal-Sequence of W`. -/
theorem sch_UOSLambda {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ a, isOrdinalOf W a → isOrdinalOf W (F a)) :
    ∃ phi : TarskiSet.{u}, isOrdinalSequenceOf W phi ∧
      ∀ a, isOrdinalOf W a → FUNCT_1.apply phi a = F a := by
  obtain ⟨psi, hpsi_fun, hpsi_dom, hpsi_val⟩ := FUNCT_1.sch_Lambda (ORDINAL1.On W) F
  have hrng : RELAT_1.rng psi ⊆ ORDINAL1.On W := by
    intro y hy
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hpsi_fun.2).mp hy
    have hxOn : x ∈ ORDINAL1.On W := hpsi_dom ▸ hxd
    have ⟨hxW, hxord⟩ := (ORDINAL1.def9 W x).mp hxOn
    rw [hpsi_val x hxOn]
    have ⟨hFord, hFW⟩ := hF x ⟨hxord, hxW⟩
    exact (ORDINAL1.def9 W (F x)).mpr ⟨hFW, hFord⟩
  have hrel : RELSET_1.isRelationOf psi (ORDINAL1.On W) (ORDINAL1.On W) := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := hpsi_fun.1 p hp
    have hx : x ∈ ORDINAL1.On W := hpsi_dom ▸ (RELAT_1.dom_iff psi x).mpr ⟨y, hp⟩
    have hy : y ∈ ORDINAL1.On W := hrng y ((RELAT_1.rng_iff psi y).mpr ⟨x, hp⟩)
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hqt : FUNCT_2.isQuasiTotal psi (ORDINAL1.On W) (ORDINAL1.On W) :=
    (FUNCT_2.def1 psi _ _).mpr ⟨fun _ => hpsi_dom, fun h => (on_nonempty hW h).elim⟩
  refine ⟨psi, ⟨hqt, hrel, hpsi_fun⟩, fun a ⟨haord, haW⟩ => ?_⟩
  exact hpsi_val a ((ORDINAL1.def9 W a).mpr ⟨haW, haord⟩)

/-- `0-element_of W` (`ORDINAL4`) — the zero ordinal of universe `W`. -/
noncomputable def zeroOf (_W : TarskiSet.{u}) : TarskiSet.{u} := (∅ : TarskiSet.{u})

/-- `1-element_of W` (`ORDINAL4`) — the ordinal `1` of universe `W`. -/
noncomputable def oneOf (_W : TarskiSet.{u}) : TarskiSet.{u} := FUNCT_3.one

theorem zeroOf_isOrdinalOf {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    isOrdinalOf W (zeroOf W) :=
  ⟨ORDINAL1.empty_isOrdinal, CLASSES2.th56 hW⟩

theorem oneOf_isOrdinalOf {W : TarskiSet.{u}} (hW : CLASSES2.isUniverse W) :
    isOrdinalOf W (oneOf W) := by
  refine ⟨one_isOrdinal, ?_⟩
  show FUNCT_3.one ∈ W
  rw [one_eq_succ_zero]
  exact (CLASSES2.th5 hW.1.2 ORDINAL1.empty_isOrdinal (CLASSES2.th56 hW)).1

/-- `ORDINAL4:33` — `0-element_of W = ∅ ∧ 1-element_of W = 1`. -/
theorem th33 (W : TarskiSet.{u}) :
    zeroOf W = (∅ : TarskiSet.{u}) ∧ oneOf W = FUNCT_3.one :=
  ⟨rfl, rfl⟩

/-- Redefinition: `phi.A1` is an `Ordinal of W`. -/
theorem apply_isOrdinalOf {W phi A : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : isOrdinalSequenceOf W phi) (hA : isOrdinalOf W A) :
    isOrdinalOf W (FUNCT_1.apply phi A) := by
  have hdom := osOf_dom hW hphi
  have hAd : A ∈ RELAT_1.dom phi := hdom.symm ▸ (ORDINAL1.def9 W A).mpr ⟨hA.2, hA.1⟩
  have hmem : FUNCT_1.apply phi A ∈ ORDINAL1.On W :=
    osOf_rng hphi _ ((FUNCT_1.def3 hphi.2.2.2).mpr ⟨A, hAd, rfl⟩)
  have ⟨h1, h2⟩ := (ORDINAL1.def9 W _).mp hmem
  exact ⟨h2, h1⟩

/-- Redefinition: composition `p1 * p2` of two `Ordinal-Sequence of W` is an `Ordinal-Sequence of W`. -/
theorem comp_isOrdinalSequenceOf {W p1 p2 : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hp1 : isOrdinalSequenceOf W p1) (hp2 : isOrdinalSequenceOf W p2) :
    isOrdinalSequenceOf W (RELAT_1.comp p1 p2) := by
  have hd1 := osOf_dom hW hp1
  have hd2 := osOf_dom hW hp2
  have hr1 := osOf_rng hp1
  have hr2 := osOf_rng hp2
  have hd : RELAT_1.dom (RELAT_1.comp p1 p2) = ORDINAL1.On W := by
    rw [RELAT_1.th27 (R := p1) (P := p2) (hd2.symm ▸ hr1), hd1]
  have hr : RELAT_1.rng (RELAT_1.comp p1 p2) ⊆ ORDINAL1.On W :=
    fun y hy => hr2 y (RELAT_1.th26 (P := p1) (R := p2) y hy)
  have hfun := FUNCT_1.comp_isFunction hp1.2.2 hp2.2.2
  have hrel : RELSET_1.isRelationOf (RELAT_1.comp p1 p2) (ORDINAL1.On W) (ORDINAL1.On W) := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := hfun.1 p hp
    have hx : x ∈ ORDINAL1.On W := hd ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
    have hy : y ∈ ORDINAL1.On W := hr y ((RELAT_1.rng_iff _ y).mpr ⟨x, hp⟩)
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hqt : FUNCT_2.isQuasiTotal (RELAT_1.comp p1 p2) (ORDINAL1.On W) (ORDINAL1.On W) :=
    (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hd, fun h => (on_nonempty hW h).elim⟩
  exact ⟨hqt, hrel, hfun⟩

/-- Redefinition: `succ A1` is an `Ordinal of W`. -/
theorem succ_isOrdinalOf {W A : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hA : isOrdinalOf W A) :
    isOrdinalOf W (ORDINAL1.succ A) :=
  ⟨ORDINAL1.th17 hA.1, (CLASSES2.th5 hW.1.2 hA.1 hA.2).1⟩

/-- `ORDINAL4:34` — Every `Ordinal of W` is in `dom phi` for any `Ordinal-Sequence of W`. -/
theorem th34 {W phi A : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : isOrdinalSequenceOf W phi) (hA : isOrdinalOf W A) :
    A ∈ RELAT_1.dom phi := by
  rw [osOf_dom hW hphi]
  exact (ORDINAL1.def9 W A).mpr ⟨hA.2, hA.1⟩

/-- `ORDINAL4:35` — `dom fi ∈ W ∧ rng fi ⊆ W → sup fi ∈ W`. -/
theorem th35 {W fi : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hfi : ORDINAL2.isOrdinalSequence fi)
    (hdom : RELAT_1.dom fi ∈ W) (hrng : RELAT_1.rng fi ⊆ W) :
    ORDINAL2.sequenceSup fi ∈ W := by
  have hcard : CARD_1.card (RELAT_1.rng fi) ⊆ CARD_1.card (RELAT_1.dom fi) :=
    (CARD_1.th12 (RELAT_1.rng fi) (RELAT_1.dom fi)).mpr ⟨fi, hfi.1.1, rfl, fun _ hz => hz⟩
  have hcard_in : CARD_1.card (RELAT_1.rng fi) ∈ CARD_1.card W := by
    have hd_lt : CARD_1.card (RELAT_1.dom fi) ∈ CARD_1.card W := (CLASSES2.th1 hW.1.2.1 hdom).2
    have h1 := card_isOrdinal (RELAT_1.rng fi)
    have h2 := card_isOrdinal (RELAT_1.dom fi)
    have h3 := card_isOrdinal W
    rcases ORDINAL1.th14 h1 h2 with hlt | heq | hgt
    · exact ord_trans h3 hd_lt hlt
    · rwa [heq]
    · exact (ORDINAL1.not_mem_self _ (hcard _ hgt)).elim
  have hneq : ¬ TARSKI.are_equipotent (RELAT_1.rng fi) W := by
    intro heq
    have hce : CARD_1.card (RELAT_1.rng fi) = CARD_1.card W := (CARD_1.th5 _ _).mp heq
    exact ORDINAL1.not_mem_self _ (hce ▸ hcard_in)
  have hrng_in : RELAT_1.rng fi ∈ W :=
    (hW.1.2.2.2 (RELAT_1.rng fi) hrng).resolve_left hneq
  have hunion_in : TARSKI.union (RELAT_1.rng fi) ∈ W := (CLASSES2.th59 hW hrng_in).2.1
  have hu_ord : ORDINAL1.isOrdinal (TARSKI.union (RELAT_1.rng fi)) := by
    obtain ⟨U, hU, hsub⟩ := hfi.2
    exact ORDINAL3.th4 hU hsub
  have hsup_sub : ORDINAL2.sequenceSup fi ⊆ ORDINAL1.succ (TARSKI.union (RELAT_1.rng fi)) := by
    intro x hx
    have hxord : ORDINAL1.isOrdinal x := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hx
    obtain ⟨Y, hYord, hY, hxY⟩ := ORDINAL2.th21 hxord hx
    have hYsub : Y ⊆ TARSKI.union (RELAT_1.rng fi) :=
      fun z hz => (TARSKI.def4 (RELAT_1.rng fi) z).mpr ⟨Y, hz, hY⟩
    exact mem_of_sub_mem hxord hu_ord (ORDINAL1.th17 hu_ord) (fun z hz => hYsub z (hxY z hz)) (ORDINAL1.th6 _)
  have hs_in : ORDINAL1.succ (TARSKI.union (RELAT_1.rng fi)) ∈ W :=
    (CLASSES2.th5 hW.1.2 hu_ord hunion_in).1
  exact hW.1.2.1 _ _ hs_in hsup_sub

/-- Redefinition: `A1 +^ B1` is an `Ordinal of W`. -/
theorem add_isOrdinalOf {W A B : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hA : isOrdinalOf W A) (hB : isOrdinalOf W B) :
    isOrdinalOf W (A +ᵒ B) := by
  refine ⟨ORDINAL2.ordinalAdd_isOrdinal A B, ?_⟩
  have hB1 : ORDINAL1.isOrdinal B := hB.1
  revert hB
  refine ORDINAL2.sch_OrdinalInd (fun X => isOrdinalOf W X → (A +ᵒ X) ∈ W)
    (fun _ => by rw [ORDINAL2.th27 hA.1]; exact hA.2) ?_ ?_ B hB1
  · intro X hX ih hsX
    have hXW : X ∈ W := (CLASSES2.th5 hW.1.2 (ORDINAL1.th17 hX) hsX.2).2 X (ORDINAL1.th6 X)
    rw [ORDINAL2.th28 hA.1 hX]
    exact (CLASSES2.th5 hW.1.2 (ORDINAL2.ordinalAdd_isOrdinal A X) (ih ⟨hX, hXW⟩)).1
  · intro X hX hXne hXlim ih hXW
    obtain ⟨fi, hfi_fun, hfi_dom, hfi_val⟩ := FUNCT_1.sch_Lambda X (fun E => A +ᵒ E)
    have hfi_os : ORDINAL2.isOrdinalSequence fi := by
      refine ⟨⟨hfi_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom fi); rw [hfi_dom]; exact hX⟩, ?_⟩
      refine ⟨ORDINAL2.sup (RELAT_1.rng fi), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
      obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hfi_fun.2).mp hy
      exact ORDINAL2.th19 (by rw [hfi_val e (hfi_dom ▸ hed)]; exact ORDINAL2.ordinalAdd_isOrdinal A e) hy
    have heq : A +ᵒ X = ORDINAL2.sequenceSup fi :=
      ORDINAL2.th29 hA.1 hX hXne hXlim hfi_os hfi_dom (fun E _ hEX => hfi_val E hEX)
    rw [heq]
    refine th35 hW hfi_os (hfi_dom.symm ▸ hXW.2) ?_
    intro y hy
    obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hfi_fun.2).mp hy
    have hEX : E ∈ X := hfi_dom ▸ hEd
    rw [hfi_val E hEX]
    exact ih E hEX ⟨ORDINAL1.th13 hX hEX, (CLASSES2.th5 hW.1.2 hX hXW.2).2 E hEX⟩

/-- Redefinition: `A1 *^ B1` is an `Ordinal of W`. -/
theorem mul_isOrdinalOf {W A B : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hA : isOrdinalOf W A) (hB : isOrdinalOf W B) :
    isOrdinalOf W (A *ᵒ B) := by
  refine ⟨ORDINAL2.ordinalMul_isOrdinal A B, ?_⟩
  by_cases hB0 : B = (∅ : TarskiSet.{u})
  · subst hB0; rw [ORDINAL2.th38 hA.1]; exact CLASSES2.th56 hW
  · have hA1 : ORDINAL1.isOrdinal A := hA.1
    revert hA
    refine ORDINAL2.sch_OrdinalInd (fun X => isOrdinalOf W X → (X *ᵒ B) ∈ W)
      (fun _ => by rw [ORDINAL2.th35 hB.1]; exact CLASSES2.th56 hW) ?_ ?_ A hA1
    · intro X hX ih hsX
      have hXW : X ∈ W := (CLASSES2.th5 hW.1.2 (ORDINAL1.th17 hX) hsX.2).2 X (ORDINAL1.th6 X)
      rw [ORDINAL2.th36 hB.1 hX]
      exact (add_isOrdinalOf hW ⟨ORDINAL2.ordinalMul_isOrdinal X B, ih ⟨hX, hXW⟩⟩ hB).2
    · intro X hX hXne hXlim ih hXW
      obtain ⟨fi, hfi_fun, hfi_dom, hfi_val⟩ := FUNCT_1.sch_Lambda X (fun E => E *ᵒ B)
      have hfi_os : ORDINAL2.isOrdinalSequence fi := by
        refine ⟨⟨hfi_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom fi); rw [hfi_dom]; exact hX⟩, ?_⟩
        refine ⟨ORDINAL2.sup (RELAT_1.rng fi), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
        obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hfi_fun.2).mp hy
        exact ORDINAL2.th19 (by rw [hfi_val e (hfi_dom ▸ hed)]; exact ORDINAL2.ordinalMul_isOrdinal e B) hy
      have heq : X *ᵒ B = ORDINAL2.sequenceSup fi :=
        mul_limit_eq_sup hB.1 hX hB0 hXne hXlim hfi_os hfi_dom (fun E _ hEX => hfi_val E hEX)
      rw [heq]
      refine th35 hW hfi_os (hfi_dom.symm ▸ hXW.2) ?_
      intro y hy
      obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 hfi_fun.2).mp hy
      have hEX : E ∈ X := hfi_dom ▸ hEd
      rw [hfi_val E hEX]
      exact ih E hEX ⟨ORDINAL1.th13 hX hEX, (CLASSES2.th5 hW.1.2 hX hXW.2).2 E hEX⟩

/-- `ORDINAL4:36` — If `phi` is an increasing continuous `Ordinal-Sequence of W` and `ω ∈ W`,
    then `phi` has a fixed point `A ∈ dom phi`. -/
theorem th36 {W phi : TarskiSet.{u}}
    (hW : CLASSES2.isUniverse W) (hphi : isOrdinalSequenceOf W phi)
    (hinc : ORDINAL2.isIncreasing phi) (hcont : ORDINAL2.isContinuous phi)
    (hω : ORDINAL1.omega ∈ W) :
    ∃ A, ORDINAL1.isOrdinal A ∧ A ∈ RELAT_1.dom phi ∧ FUNCT_1.apply phi A = A := by
  have hphi_os := isOrdinalSequence_of_isOrdinalSequenceOf hW hphi
  have hdom := osOf_dom hW hphi
  let H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun _ x => FUNCT_1.apply phi x
  let D : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun _ _ => (∅ : TarskiSet.{u})
  obtain ⟨L, hL_ts, hL_dom, hL0_fn, hLs, _⟩ :=
    ORDINAL2.sch_TSExist1 (A := ORDINAL1.omega) (B0 := (∅ : TarskiSet.{u})) ORDINAL1.def11.1 H D
  have hL_fun : FUNCT_1.isFunction L := hL_ts.1
  have hL0 : FUNCT_1.apply L (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := hL0_fn ORDINAL1.def11.2.1
  have hL_inW : ∀ n, ORDINAL1.isOrdinal n → n ∈ ORDINAL1.omega → isOrdinalOf W (FUNCT_1.apply L n) := by
    intro n hn
    refine ORDINAL2.sch_OrdinalInd (fun X => X ∈ ORDINAL1.omega → isOrdinalOf W (FUNCT_1.apply L X))
      (fun _ => by rw [hL0]; exact zeroOf_isOrdinalOf hW) ?_ ?_ n hn
    · intro k hk ih hskω
      have hkω : k ∈ ORDINAL1.omega := ord_trans ORDINAL1.def11.1 hskω (ORDINAL1.th6 k)
      rw [hLs k hk hskω]
      exact apply_isOrdinalOf hW hphi (ih hkω)
    · intro k hk hkne hklim _ hkω
      have hsub := ORDINAL1.def11.2.2.2 k hk (ord_exists_mem_of_ne_empty hk hkne) hklim
      exact (ORDINAL1.not_mem_self _ (hsub _ hkω)).elim
  have hle : ∀ A, ORDINAL1.isOrdinal A → A ∈ RELAT_1.dom phi → A ⊆ FUNCT_1.apply phi A := by
    intro A hA
    refine ORDINAL1.sch_TransfiniteInd (fun X => X ∈ RELAT_1.dom phi → X ⊆ FUNCT_1.apply phi X)
      (fun X hX ih hXd z hz => ?_) A hA
    have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 hX hz
    have hzd : z ∈ RELAT_1.dom phi := hphi_os.1.2.1 X hXd z hz
    have hlt : FUNCT_1.apply phi z ∈ FUNCT_1.apply phi X := hinc z X hzord hX hz hXd
    have hzle : z ⊆ FUNCT_1.apply phi z := ih z hz hzd
    have hphiX_ord : ORDINAL1.isOrdinal (FUNCT_1.apply phi X) :=
      (apply_isOrdinalOf hW hphi ⟨hX, ((ORDINAL1.def9 W X).mp (hdom ▸ hXd)).1⟩).1
    have hphiz_ord : ORDINAL1.isOrdinal (FUNCT_1.apply phi z) :=
      (apply_isOrdinalOf hW hphi ⟨hzord, ((ORDINAL1.def9 W z).mp (hdom ▸ hzd)).1⟩).1
    rcases ORDINAL1.th14 hzord hphiz_ord with h | h | h
    · exact ord_trans hphiX_ord hlt h
    · rw [h]; exact hlt
    · exact (ORDINAL1.not_mem_self _ (hzle _ h)).elim
  by_cases hfix : ∃ n, ORDINAL1.isOrdinal n ∧ n ∈ ORDINAL1.omega ∧
      FUNCT_1.apply phi (FUNCT_1.apply L n) = FUNCT_1.apply L n
  · obtain ⟨n, hn, hnω, heq⟩ := hfix
    have hLn := hL_inW n hn hnω
    exact ⟨FUNCT_1.apply L n, hLn.1, th34 hW hphi hLn, heq⟩
  · have hL_os : ORDINAL2.isOrdinalSequence L := by
      refine ⟨⟨hL_fun, by show ORDINAL1.isOrdinal (RELAT_1.dom L); rw [hL_dom]; exact ORDINAL1.def11.1⟩, ?_⟩
      refine ⟨ORDINAL2.sup (RELAT_1.rng L), ORDINAL2.sup_isOrdinal _, fun y hy => ?_⟩
      obtain ⟨e, hed, rfl⟩ := (FUNCT_1.def3 hL_fun.2).mp hy
      have heω : e ∈ ORDINAL1.omega := hL_dom ▸ hed
      exact ORDINAL2.th19 (hL_inW e (ORDINAL1.th13 ORDINAL1.def11.1 heω) heω).1 hy
    have hstep : ∀ n, ORDINAL1.isOrdinal n → n ∈ ORDINAL1.omega →
        FUNCT_1.apply L n ∈ FUNCT_1.apply L (ORDINAL1.succ n) := by
      intro n hn hnω
      have hsnω : ORDINAL1.succ n ∈ ORDINAL1.omega := (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n hnω
      rw [hLs n hn hsnω]
      have hLn := hL_inW n hn hnω
      have hsub := hle _ hLn.1 (th34 hW hphi hLn)
      have hne : FUNCT_1.apply phi (FUNCT_1.apply L n) ≠ FUNCT_1.apply L n := fun h => hfix ⟨n, hn, hnω, h⟩
      exact ORDINAL1.th11 hLn.1.1 (apply_isOrdinalOf hW hphi hLn).1 ⟨hsub, fun h => hne h.symm⟩
    let A := ORDINAL2.sequenceSup L
    have hA : ORDINAL1.isOrdinal A := ORDINAL2.sup_isOrdinal _
    have hAW : A ∈ W := by
      refine th35 hW hL_os (hL_dom.symm ▸ hω) ?_
      intro y hy
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hL_fun.2).mp hy
      have hnω : n ∈ ORDINAL1.omega := hL_dom ▸ hnd
      exact (hL_inW n (ORDINAL1.th13 ORDINAL1.def11.1 hnω) hnω).2
    have hAd : A ∈ RELAT_1.dom phi := th34 hW hphi ⟨hA, hAW⟩
    have hAne : A ≠ (∅ : TarskiSet.{u}) := by
      have h0in : FUNCT_1.apply L ∅ ∈ A :=
        ORDINAL2.th19 (hL_inW ∅ ORDINAL1.empty_isOrdinal ORDINAL1.def11.2.1).1
          ((FUNCT_1.def3 hL_fun.2).mpr ⟨∅, hL_dom.symm ▸ ORDINAL1.def11.2.1, rfl⟩)
      exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ h0in)
    have hAlim : ORDINAL1.isLimitOrdinal A := by
      refine (ORDINAL1.th28 hA).mpr fun B hBA => ?_
      have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 hA hBA
      obtain ⟨y, hyord, hyrng, hBy⟩ := ORDINAL2.th21 hB hBA
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hL_fun.2).mp hyrng
      have hnω : n ∈ ORDINAL1.omega := hL_dom ▸ hnd
      have hn : ORDINAL1.isOrdinal n := ORDINAL1.th13 ORDINAL1.def11.1 hnω
      have hsnω : ORDINAL1.succ n ∈ ORDINAL1.omega := (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n hnω
      have hLsn := hL_inW _ (ORDINAL1.th17 hn) hsnω
      have h1 : B ∈ FUNCT_1.apply L (ORDINAL1.succ n) := mem_of_sub_mem hB hyord hLsn.1 hBy (hstep n hn hnω)
      have h2 : ORDINAL1.succ B ⊆ FUNCT_1.apply L (ORDINAL1.succ n) := (ORDINAL1.th21 hB hLsn.1).mp h1
      have h3 : FUNCT_1.apply L (ORDINAL1.succ n) ∈ A :=
        ORDINAL2.th19 hLsn.1 ((FUNCT_1.def3 hL_fun.2).mpr ⟨ORDINAL1.succ n, hL_dom.symm ▸ hsnω, rfl⟩)
      exact mem_of_sub_mem (ORDINAL1.th17 hB) hLsn.1 hA h2 h3
    have hsubA : A ⊆ RELAT_1.dom phi := hphi_os.1.2.1 A hAd
    have hr_dom : RELAT_1.dom (RELAT_1.restrict phi A) = A := RELAT_1.th62 hsubA
    have hr_os : ORDINAL2.isOrdinalSequence (RELAT_1.restrict phi A) := by
      refine ⟨⟨FUNCT_1.restrict_isFunction hphi_os.1.1, ?_⟩, ?_⟩
      · show ORDINAL1.isOrdinal (RELAT_1.dom (RELAT_1.restrict phi A)); rw [hr_dom]; exact hA
      · obtain ⟨U, hU, hUrng⟩ := hphi_os.2
        exact ⟨U, hU, fun y hy => hUrng y (RELAT_1.th70 y hy)⟩
    have hr_inc := th15 hphi_os hA hinc
    have hphiA_eq : FUNCT_1.apply phi A = ORDINAL2.sequenceSup (RELAT_1.restrict phi A) := by
      have hlim := hcont A hA hAd hAne hAlim
      have h1 := lim_eq_of_isLimesOf hr_os (apply_isOrdinalOf hW hphi ⟨hA, hAW⟩).1 hlim
      have h2 := (th8 hr_os (hr_dom.symm ▸ hAne) (hr_dom.symm ▸ hAlim) hr_inc).2
      exact h1.symm.trans h2
    refine ⟨A, hA, hAd, ?_⟩
    rw [hphiA_eq]
    refine eq_of_sub ?_ ?_
    · intro z hz
      have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
      obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
      obtain ⟨B, hBd, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hphi_os.1.1).2).mp hyrng
      have hBA : B ∈ A := hr_dom ▸ hBd
      have hB : ORDINAL1.isOrdinal B := ORDINAL1.th13 hA hBA
      rw [FUNCT_1.th47 hphi_os.1.1.2 hBd] at hzy hyord
      obtain ⟨w, hword, hwrng, hBw⟩ := ORDINAL2.th21 hB hBA
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hL_fun.2).mp hwrng
      have hnω : n ∈ ORDINAL1.omega := hL_dom ▸ hnd
      have hn : ORDINAL1.isOrdinal n := ORDINAL1.th13 ORDINAL1.def11.1 hnω
      have hsnω : ORDINAL1.succ n ∈ ORDINAL1.omega := (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n hnω
      have hsn1ω : ORDINAL1.succ (ORDINAL1.succ n) ∈ ORDINAL1.omega :=
        (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ hsnω
      have hLsn := hL_inW _ (ORDINAL1.th17 hn) hsnω
      have hLsn1 := hL_inW _ (ORDINAL1.th17 (ORDINAL1.th17 hn)) hsn1ω
      have hB_lt : B ∈ FUNCT_1.apply L (ORDINAL1.succ n) := mem_of_sub_mem hB hword hLsn.1 hBw (hstep n hn hnω)
      have hphiB : FUNCT_1.apply phi B ∈ FUNCT_1.apply phi (FUNCT_1.apply L (ORDINAL1.succ n)) :=
        hinc B _ hB hLsn.1 hB_lt (th34 hW hphi hLsn)
      have hstep_n1 : FUNCT_1.apply L (ORDINAL1.succ (ORDINAL1.succ n)) = FUNCT_1.apply phi (FUNCT_1.apply L (ORDINAL1.succ n)) :=
        hLs (ORDINAL1.succ n) (ORDINAL1.th17 hn) hsn1ω
      rw [← hstep_n1] at hphiB
      have hLsn1_in : FUNCT_1.apply L (ORDINAL1.succ (ORDINAL1.succ n)) ∈ A :=
        ORDINAL2.th19 hLsn1.1 ((FUNCT_1.def3 hL_fun.2).mpr ⟨ORDINAL1.succ (ORDINAL1.succ n), hL_dom.symm ▸ hsn1ω, rfl⟩)
      exact ord_trans hA hLsn1_in (mem_of_sub_mem hzord hyord hLsn1.1 hzy hphiB)
    · rw [← hphiA_eq]; exact hle A hA hAd

/-- `ORDINAL4:37` — Transitivity of `is_cofinal_with`. -/
theorem th37 {A B C : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (hC : ORDINAL1.isOrdinal C)
    (hAB : ORDINAL2.isCofinalWith A B) (hBC : ORDINAL2.isCofinalWith B C) :
    ORDINAL2.isCofinalWith A C := by
  obtain ⟨xi1, h1_os, h1_dom, h1_rng, h1_inc, h1_sup⟩ := hAB
  obtain ⟨xi2, h2_os, h2_dom, h2_rng, h2_inc, h2_sup⟩ := hBC
  let xi := RELAT_1.comp xi2 xi1
  have hdom : RELAT_1.dom xi = C := by
    rw [RELAT_1.th27 (R := xi2) (P := xi1) (h1_dom.symm ▸ h2_rng), h2_dom]
  have hrng : RELAT_1.rng xi ⊆ A :=
    fun y hy => h1_rng y (RELAT_1.th26 (P := xi2) (R := xi1) y hy)
  have h_os : ORDINAL2.isOrdinalSequence xi :=
    ⟨⟨FUNCT_1.comp_isFunction h2_os.1.1 h1_os.1.1,
      by show ORDINAL1.isOrdinal (RELAT_1.dom xi); rw [hdom]; exact hC⟩, ⟨A, hA, hrng⟩⟩
  have h_inc : ORDINAL2.isIncreasing xi := by
    intro D E hD hE hDE hEd
    have hEC : E ∈ C := hdom ▸ hEd
    have hDC : D ∈ C := ord_trans hC hEC hDE
    have hEd2 : E ∈ RELAT_1.dom xi2 := h2_dom.symm ▸ hEC
    have hDd2 : D ∈ RELAT_1.dom xi2 := h2_dom.symm ▸ hDC
    rw [FUNCT_1.th13 h2_os.1.1.2 h1_os.1.1.2 hDd2, FUNCT_1.th13 h2_os.1.1.2 h1_os.1.1.2 hEd2]
    have hlt2 : FUNCT_1.apply xi2 D ∈ FUNCT_1.apply xi2 E := h2_inc D E hD hE hDE hEd2
    have hE2B : FUNCT_1.apply xi2 E ∈ B := h2_rng _ ((FUNCT_1.def3 h2_os.1.1.2).mpr ⟨E, hEd2, rfl⟩)
    have hD2B : FUNCT_1.apply xi2 D ∈ B := h2_rng _ ((FUNCT_1.def3 h2_os.1.1.2).mpr ⟨D, hDd2, rfl⟩)
    exact h1_inc _ _ (ORDINAL1.th13 hB hD2B) (ORDINAL1.th13 hB hE2B) hlt2 (h1_dom.symm ▸ hE2B)
  refine ⟨xi, h_os, hdom, hrng, h_inc, eq_of_sub ?_ ?_⟩
  · intro z hz
    rw [h1_sup] at hz
    have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
    obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
    obtain ⟨D, hDd, rfl⟩ := (FUNCT_1.def3 h1_os.1.1.2).mp hyrng
    have hDB : D ∈ B := h1_dom ▸ hDd
    have hD : ORDINAL1.isOrdinal D := ORDINAL1.th13 hB hDB
    rw [h2_sup] at hDB
    obtain ⟨w, hword, hwrng, hDw⟩ := ORDINAL2.th21 hD hDB
    obtain ⟨E, hEd, rfl⟩ := (FUNCT_1.def3 h2_os.1.1.2).mp hwrng
    have hE2B : FUNCT_1.apply xi2 E ∈ B := h2_rng _ ((FUNCT_1.def3 h2_os.1.1.2).mpr ⟨E, hEd, rfl⟩)
    have hD_le_E2 : FUNCT_1.apply xi1 D ⊆ FUNCT_1.apply xi1 (FUNCT_1.apply xi2 E) :=
      th9 h1_os h1_inc hD hword hDw (h1_dom.symm ▸ hE2B)
    have hval : FUNCT_1.apply xi E = FUNCT_1.apply xi1 (FUNCT_1.apply xi2 E) :=
      FUNCT_1.th13 h2_os.1.1.2 h1_os.1.1.2 hEd
    have hmem : FUNCT_1.apply xi E ∈ RELAT_1.rng xi :=
      (FUNCT_1.def3 h_os.1.1.2).mpr ⟨E, hdom.symm ▸ (h2_dom ▸ hEd), rfl⟩
    have hxiE_ord : ORDINAL1.isOrdinal (FUNCT_1.apply xi E) := ORDINAL1.th13 hA (hrng _ hmem)
    exact mem_of_sub_mem hzord hxiE_ord (ORDINAL2.sup_isOrdinal _)
      (fun u hu => hval ▸ hD_le_E2 u (hzy u hu)) (ORDINAL2.th19 hxiE_ord hmem)
  · intro z hz
    have hzord : ORDINAL1.isOrdinal z := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hz
    obtain ⟨y, hyord, hyrng, hzy⟩ := ORDINAL2.th21 hzord hz
    exact mem_of_sub_mem hzord hyord hA hzy (hrng y hyrng)

/-- `ORDINAL4:38` — `A is_cofinal_with B → (A is limit_ordinal ↔ B is limit_ordinal)`. -/
theorem th38 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hAB : ORDINAL2.isCofinalWith A B) :
    ORDINAL1.isLimitOrdinal A ↔ ORDINAL1.isLimitOrdinal B := by
  obtain ⟨psi, hpsi_os, hpsi_dom, hpsi_rng, hpsi_inc, hpsi_sup⟩ := hAB
  constructor
  · intro hAlim
    refine (ORDINAL1.th28 hB).mpr fun C hCB => ?_
    have hC : ORDINAL1.isOrdinal C := ORDINAL1.th13 hB hCB
    have hCval : FUNCT_1.apply psi C ∈ A :=
      hpsi_rng _ ((FUNCT_1.def3 hpsi_os.1.1.2).mpr ⟨C, hpsi_dom.symm ▸ hCB, rfl⟩)
    have hsCval : ORDINAL1.succ (FUNCT_1.apply psi C) ∈ A := (ORDINAL1.th28 hA).mp hAlim _ hCval
    rw [hpsi_sup] at hsCval
    have hord_s := ORDINAL1.th17 (ORDINAL1.th13 hA hCval)
    obtain ⟨y, hyord, hyrng, hle⟩ := ORDINAL2.th21 hord_s hsCval
    obtain ⟨D, hDd, rfl⟩ := (FUNCT_1.def3 hpsi_os.1.1.2).mp hyrng
    have hDB : D ∈ B := hpsi_dom ▸ hDd
    have hD : ORDINAL1.isOrdinal D := ORDINAL1.th13 hB hDB
    have hlt : FUNCT_1.apply psi C ∈ FUNCT_1.apply psi D := hle _ (ORDINAL1.th6 _)
    have hCD : C ∈ D := by
      rcases ORDINAL1.th14 hC hD with h | h | h
      · exact h
      · subst h; exact (ORDINAL1.not_mem_self _ hlt).elim
      · exact (ORDINAL1.not_mem_self _ (ord_trans (ORDINAL1.th13 hA hCval)
          (hpsi_inc D C hD hC h (hpsi_dom.symm ▸ hCB)) hlt)).elim
    exact mem_of_sub_mem (ORDINAL1.th17 hC) hD hB ((ORDINAL1.th21 hC hD).mp hCD) hDB
  · intro hBlim
    refine (ORDINAL1.th28 hA).mpr fun C hCA => ?_
    have hC : ORDINAL1.isOrdinal C := ORDINAL1.th13 hA hCA
    rw [hpsi_sup] at hCA
    obtain ⟨y, hyord, hyrng, hCy⟩ := ORDINAL2.th21 hC hCA
    obtain ⟨D, hDd, rfl⟩ := (FUNCT_1.def3 hpsi_os.1.1.2).mp hyrng
    have hDB : D ∈ B := hpsi_dom ▸ hDd
    have hD : ORDINAL1.isOrdinal D := ORDINAL1.th13 hB hDB
    have hsDB : ORDINAL1.succ D ∈ B := (ORDINAL1.th28 hB).mp hBlim D hDB
    have hlt : FUNCT_1.apply psi D ∈ FUNCT_1.apply psi (ORDINAL1.succ D) :=
      hpsi_inc D (ORDINAL1.succ D) hD (ORDINAL1.th17 hD) (ORDINAL1.th6 D) (hpsi_dom.symm ▸ hsDB)
    have hps_inA : FUNCT_1.apply psi (ORDINAL1.succ D) ∈ A :=
      hpsi_rng _ ((FUNCT_1.def3 hpsi_os.1.1.2).mpr ⟨ORDINAL1.succ D, hpsi_dom.symm ▸ hsDB, rfl⟩)
    have h1 : C ∈ FUNCT_1.apply psi (ORDINAL1.succ D) :=
      mem_of_sub_mem hC hyord (ORDINAL1.th13 hA hps_inA) hCy hlt
    exact mem_of_sub_mem (ORDINAL1.th17 hC) (ORDINAL1.th13 hA hps_inA) hA
      ((ORDINAL1.th21 hC (ORDINAL1.th13 hA hps_inA)).mp h1) hps_inA

/-- Cluster: `f ^ g` of two `D`-valued transfinite sequences is `D`-valued. -/
theorem concat_rng_subset {D f g : TarskiSet.{u}}
    (hf : ORDINAL1.isTSequence f) (hg : ORDINAL1.isTSequence g)
    (hfD : RELAT_1.rng f ⊆ D) (hgD : RELAT_1.rng g ⊆ D) :
    RELAT_1.rng (concat f g) ⊆ D := by
  intro y hy
  have hmem := th2 hf hg y hy
  rcases (XBOOLE_0.def3 (RELAT_1.rng f) (RELAT_1.rng g) y).mp hmem with h | h
  · exact hfD y h
  · exact hgD y h

end ORDINAL4
