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
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSET_1
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.CONNSP_1

/-!
# TOPS_2 — Families of Subsets, Subspaces and Mappings in Topological Spaces

1–1 translation of Mizar's `TOPS_2` (`vendor/mml/tops_2.miz`,
*Families of Subsets, Subspaces and Mappings in Topological Spaces*,
by Agata Darmochwał).

Covers:
- Subset families and `COMPLEMENT(F)` (`th1`–`th8`)
- Open and closed families (`Def1`–`Def2`, `th9`–`th22`, `th64`–`th65`)
- Subspaces and restricted families `F|P` (`Def3`, `th23`–`th40`)
- Continuous mappings & preimage families (`th41`–`th48`)
- Inverse functions `f/"` and homeomorphisms (`Def4`–`Def5`, `th49`–`th63`).
-/

@[expose] public section

namespace TOPS_2

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 SETFAM_1 RELAT_1 FUNCT_1 FUNCT_2
open FINSET_1 STRUCT_0 PRE_TOPC TOPS_1 CONNSP_1

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem nonempty_exists {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

private theorem compl_eq_sub {T : STRUCT_0.OneSorted.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.compl T A = SUBSET_1.compl T.carrier A :=
  rfl

private theorem sub_compl_iff {D A x : TarskiSet.{u}} :
    x ∈ SUBSET_1.compl D A ↔ x ∈ D ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff D A x

private theorem pre_compl_iff {T : STRUCT_0.OneSorted.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T A ↔ x ∈ T.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff T.carrier A x

private theorem sub_compl_invol {D A : TarskiSet.{u}} (hA : A ⊆ D) :
    SUBSET_1.compl D (SUBSET_1.compl D A) = A := by
  apply TARSKI.extensionality; intro x
  rw [sub_compl_iff, sub_compl_iff]
  exact ⟨fun ⟨hxD, hnot⟩ => Classical.byContradiction fun h => hnot ⟨hxD, h⟩,
         fun hxA => ⟨hA x hxA, fun h => h.2 hxA⟩⟩

-- ============================================================================
-- Subset Families & COMPLEMENT(F) (Th1–Th8)
-- ============================================================================

/-- Mizar `TOPS_2:1`: every subset-family of `T` is contained in `bool [#]T`. -/
theorem th1 {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hF : STRUCT_0.isSubsetFamily F T) :
    F ⊆ ZFMISC_1.bool T.carrier :=
  hF

/-- Mizar `TOPS_2:2`: any subset of a subset-family of `T` is a subset-family of `T`. -/
theorem th2 {T : STRUCT_0.OneSorted.{u}} {F X : TarskiSet.{u}}
    (hF : STRUCT_0.isSubsetFamily F T) (hXF : X ⊆ F) :
    STRUCT_0.isSubsetFamily X T :=
  fun A hA => hF A (hXF A hA)

/-- Mizar `TOPS_2:3`: a cover of a nonempty 1-sorted structure is nonempty. -/
theorem th3 {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {F : TarskiSet.{u}} (hcov : T.carrier ⊆ TARSKI.union F) :
    F ≠ (∅ : TarskiSet.{u}) := by
  intro hF0
  rcases nonempty_exists hTne with ⟨x, hx⟩
  have hxu : x ∈ TARSKI.union F := hcov x hx
  rcases (TARSKI.def4 F x).mp hxu with ⟨A, _, hAF⟩
  exact not_mem_empty A (hF0 ▸ hAF)

/-- Mizar `TOPS_2:4`: `union F \ union G c= union (F \ G)`. -/
theorem th4 {F G : TarskiSet.{u}} :
    XBOOLE_0.sdiffSet (TARSKI.union F) (TARSKI.union G) ⊆
    TARSKI.union (XBOOLE_0.sdiffSet F G) := by
  intro x hx
  have hx' := (XBOOLE_0.sdiffSet_iff _ _ x).mp hx
  rcases (TARSKI.def4 F x).mp hx'.1 with ⟨A, hxA, hAF⟩
  have hnAG : A ∉ G := fun hAG => hx'.2 ((TARSKI.def4 G x).mpr ⟨A, hxA, hAG⟩)
  exact (TARSKI.def4 _ x).mpr ⟨A, hxA, (XBOOLE_0.sdiffSet_iff F G A).mpr ⟨hAF, hnAG⟩⟩

/-- Mizar `TOPS_2:5`: `F <> {} iff COMPLEMENT(F) <> {}`. -/
theorem th5 {D F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F D) :
    F ≠ (∅ : TarskiSet.{u}) ↔ SETFAM_1.complement D F ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hFne hC0
    rcases nonempty_exists hFne with ⟨A, hAF⟩
    have hAsub : A ⊆ D := (ZFMISC_1.def1 D A).mp (hF A hAF)
    have hAcsub : SUBSET_1.compl D A ⊆ D :=
      fun x hx => ((XBOOLE_0.sdiffSet_iff D A x).mp hx).1
    have hAcC : SUBSET_1.compl D A ∈ SETFAM_1.complement D F := by
      rw [SETFAM_1.def7 hAcsub]
      rw [sub_compl_invol hAsub]
      exact hAF
    exact not_mem_empty _ (hC0 ▸ hAcC)
  · intro hCne hF0
    rcases nonempty_exists hCne with ⟨A, hAC⟩
    have hA' := ((SETFAM_1.complement_sep D F).2 A).mp hAC
    exact not_mem_empty _ (hF0 ▸ hA'.2)

/-- Mizar `TOPS_2:6`: `F <> {} -> meet COMPLEMENT(F) = (union F)``. -/
theorem th6 {D F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F D)
    (hFne : F ≠ (∅ : TarskiSet.{u})) :
    SETFAM_1.meet (SETFAM_1.complement D F) = SUBSET_1.compl D (TARSKI.union F) := by
  have hCne : SETFAM_1.complement D F ≠ (∅ : TarskiSet.{u}) := (th5 hF).mp hFne
  apply TARSKI.extensionality; intro x
  rw [SETFAM_1.def1 hCne, sub_compl_iff]
  constructor
  · intro hall
    rcases nonempty_exists hFne with ⟨A0, hA0F⟩
    have hA0sub : A0 ⊆ D := (ZFMISC_1.def1 D A0).mp (hF A0 hA0F)
    have hA0csub : SUBSET_1.compl D A0 ⊆ D :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff D A0 z).mp hz).1
    have hA0cC : SUBSET_1.compl D A0 ∈ SETFAM_1.complement D F := by
      rw [SETFAM_1.def7 hA0csub]
      rw [sub_compl_invol hA0sub]; exact hA0F
    have hxD : x ∈ D := hA0csub x (hall _ hA0cC)
    refine ⟨hxD, fun hxu => ?_⟩
    rcases (TARSKI.def4 F x).mp hxu with ⟨A, hxA, hAF⟩
    have hAsub : A ⊆ D := (ZFMISC_1.def1 D A).mp (hF A hAF)
    have hAcsub : SUBSET_1.compl D A ⊆ D :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff D A z).mp hz).1
    have hAcC : SUBSET_1.compl D A ∈ SETFAM_1.complement D F := by
      rw [SETFAM_1.def7 hAcsub]
      rw [sub_compl_invol hAsub]; exact hAF
    exact ((XBOOLE_0.sdiffSet_iff D A x).mp (hall _ hAcC)).2 hxA
  · rintro ⟨hxD, hnxu⟩ B hBC
    have hB' := ((SETFAM_1.complement_sep D F).2 B).mp hBC
    exact Classical.byContradiction fun hnxB =>
      hnxu ((TARSKI.def4 F x).mpr ⟨SUBSET_1.compl D B,
        (XBOOLE_0.sdiffSet_iff D B x).mpr ⟨hxD, hnxB⟩, hB'.2⟩)

/-- Mizar `TOPS_2:7`: `F <> {} -> union COMPLEMENT(F) = (meet F)``. -/
theorem th7 {D F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F D)
    (hFne : F ≠ (∅ : TarskiSet.{u})) :
    TARSKI.union (SETFAM_1.complement D F) = SUBSET_1.compl D (SETFAM_1.meet F) := by
  have hCfam := SETFAM_1.complement_isSubsetFamily D F
  have hCne : SETFAM_1.complement D F ≠ (∅ : TarskiSet.{u}) := (th5 hF).mp hFne
  have h6 := th6 hCfam hCne
  rw [SETFAM_1.complement_involutive hF] at h6
  have hUsub : TARSKI.union (SETFAM_1.complement D F) ⊆ D := by
    intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨A, hxA, hAC⟩
    exact ((ZFMISC_1.def1 D A).mp (hCfam A hAC)) x hxA
  rw [h6, sub_compl_invol hUsub]

/-- Mizar `TOPS_2:8`: `COMPLEMENT(F) is finite iff F is finite`. -/
theorem th8 {D F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F D) :
    FINSET_1.isFinite (SETFAM_1.complement D F) ↔ FINSET_1.isFinite F := by
  have hAux : ∀ {G : TarskiSet.{u}}, SETFAM_1.isSubsetFamily G D →
      FINSET_1.isFinite G → FINSET_1.isFinite (SETFAM_1.complement D G) := by
    intro G hG hGfin
    rcases FUNCT_2.sch_Lambda1 (ZFMISC_1.bool D) (ZFMISC_1.bool D)
      (fun A => SUBSET_1.compl D A)
      (fun A _ => (ZFMISC_1.def1 D _).mpr fun x hx => ((XBOOLE_0.sdiffSet_iff D A x).mp hx).1) with
      ⟨f, hf, hfval⟩
    have hffun := FUNCT_2.functionOf_isFunction hf
    have hBne : ZFMISC_1.bool D ≠ (∅ : TarskiSet.{u}) :=
      fun h => not_mem_empty ∅ (h ▸ (ZFMISC_1.def1 D ∅).mpr (XBOOLE_1.th2 (X := D)))
    have hfdom : RELAT_1.dom f = ZFMISC_1.bool D := FUNCT_2.functionOf_dom_eq hf hBne
    have hEq : SETFAM_1.complement D G = RELAT_1.image f G := by
      apply TARSKI.extensionality; intro B
      constructor
      · intro hB
        have hB' := ((SETFAM_1.complement_sep D G).2 B).mp hB
        have hBsub : B ⊆ D := (ZFMISC_1.def1 D B).mp hB'.1
        have hBcB : SUBSET_1.compl D B ∈ ZFMISC_1.bool D :=
          (ZFMISC_1.def1 D _).mpr fun x hx => ((XBOOLE_0.sdiffSet_iff D B x).mp hx).1
        have hval : FUNCT_1.apply f (SUBSET_1.compl D B) = B := by
          rw [hfval _ hBcB, sub_compl_invol hBsub]
        exact RELAT_1.th110.mpr
          ⟨SUBSET_1.compl D B, hfdom.symm ▸ hBcB,
           (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hBcB, hval.symm⟩, hB'.2⟩
      · intro hB
        rcases RELAT_1.th110.mp hB with ⟨A, hAdom, hAB, hAG⟩
        have hAb : A ∈ ZFMISC_1.bool D := hfdom ▸ hAdom
        have hAsub : A ⊆ D := (ZFMISC_1.def1 D A).mp hAb
        have hBeq : B = SUBSET_1.compl D A :=
          ((FUNCT_1.th1 hffun.2).mp hAB).2.trans (hfval A hAb)
        have hBsub : B ⊆ D := hBeq ▸ fun x hx => ((XBOOLE_0.sdiffSet_iff D A x).mp hx).1
        rw [SETFAM_1.def7 hBsub, hBeq]
        rw [sub_compl_invol hAsub]; exact hAG
    rw [hEq]
    exact FINSET_1.image_isFinite hffun hGfin
  exact ⟨fun h => SETFAM_1.complement_involutive hF ▸ hAux (SETFAM_1.complement_isSubsetFamily D F) h,
         hAux hF⟩

-- ============================================================================
-- Open and Closed Families (Def1–Def2, Th9–Th22)
-- ============================================================================

/-- Mizar `TOPS_2:def 1`: `F is open` (every member is open in `T`). -/
def isOpenFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ P, P ∈ F → PRE_TOPC.isOpen T P

/-- Mizar `TOPS_2:def 2`: `F is closed` (every member is closed in `T`). -/
def isClosedFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ P, P ∈ F → PRE_TOPC.isClosed T P

/-- Mizar `TOPS_2:9`: `F is closed iff COMPLEMENT(F) is open`. -/
theorem th9 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : STRUCT_0.isSubsetFamily F T.toOneSorted) :
    isClosedFamily T F ↔ isOpenFamily T (SETFAM_1.complement T.carrier F) := by
  constructor
  · intro hFcl P hPC
    have hP' := ((SETFAM_1.complement_sep T.carrier F).2 P).mp hPC
    have hPsub : P ⊆ T.carrier := (ZFMISC_1.def1 T.carrier P).mp hP'.1
    have hcl : PRE_TOPC.isClosed T (SUBSET_1.compl T.carrier P) := hFcl _ hP'.2
    exact (TOPS_1.th4 hPsub).mpr hcl
  · intro hCop P hPF
    have hPsub : P ⊆ T.carrier := (ZFMISC_1.def1 T.carrier P).mp (hF P hPF)
    have hPcsub : SUBSET_1.compl T.carrier P ⊆ T.carrier :=
      fun x hx => ((XBOOLE_0.sdiffSet_iff T.carrier P x).mp hx).1
    have hPcC : SUBSET_1.compl T.carrier P ∈ SETFAM_1.complement T.carrier F := by
      rw [SETFAM_1.def7 hPcsub, ← compl_eq_sub, ← compl_eq_sub, PRE_TOPC.th3 hPsub]
      exact hPF
    exact hCop _ hPcC

/-- Mizar `TOPS_2:10`: `F is open iff COMPLEMENT(F) is closed`. -/
theorem th10 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : STRUCT_0.isSubsetFamily F T.toOneSorted) :
    isOpenFamily T F ↔ isClosedFamily T (SETFAM_1.complement T.carrier F) := by
  rw [th9 (SETFAM_1.complement_isSubsetFamily T.carrier F), SETFAM_1.complement_involutive hF]

/-- Mizar `TOPS_2:11`: subfamily of an open family is open. -/
theorem th11 {T : TopStruct.{u}} {F G : TarskiSet.{u}}
    (hFG : F ⊆ G) (hGop : isOpenFamily T G) :
    isOpenFamily T F :=
  fun P hPF => hGop P (hFG P hPF)

/-- Mizar `TOPS_2:12`: subfamily of a closed family is closed. -/
theorem th12 {T : TopStruct.{u}} {F G : TarskiSet.{u}}
    (hFG : F ⊆ G) (hGcl : isClosedFamily T G) :
    isClosedFamily T F :=
  fun P hPF => hGcl P (hFG P hPF)

/-- Mizar `TOPS_2:13`: union of two open families is open. -/
theorem th13 {T : TopStruct.{u}} {F G : TarskiSet.{u}}
    (hFop : isOpenFamily T F) (hGop : isOpenFamily T G) :
    isOpenFamily T (F ∪ G) :=
  fun P hP => ((XBOOLE_0.def3 F G P).mp hP).elim (hFop P) (hGop P)

/-- Mizar `TOPS_2:14`: intersection of an open family with any family is open. -/
theorem th14 {T : TopStruct.{u}} {F G : TarskiSet.{u}} (hFop : isOpenFamily T F) :
    isOpenFamily T (F ∩ G) :=
  fun P hP => hFop P ((XBOOLE_0.def4 F G P).mp hP).1

/-- Mizar `TOPS_2:15`: difference of an open family by any family is open. -/
theorem th15 {T : TopStruct.{u}} {F G : TarskiSet.{u}} (hFop : isOpenFamily T F) :
    isOpenFamily T (XBOOLE_0.sdiffSet F G) :=
  fun P hP => hFop P ((XBOOLE_0.sdiffSet_iff F G P).mp hP).1

/-- Mizar `TOPS_2:16`: union of two closed families is closed. -/
theorem th16 {T : TopStruct.{u}} {F G : TarskiSet.{u}}
    (hFcl : isClosedFamily T F) (hGcl : isClosedFamily T G) :
    isClosedFamily T (F ∪ G) :=
  fun P hP => ((XBOOLE_0.def3 F G P).mp hP).elim (hFcl P) (hGcl P)

/-- Mizar `TOPS_2:17`: intersection of a closed family with any family is closed. -/
theorem th17 {T : TopStruct.{u}} {F G : TarskiSet.{u}} (hFcl : isClosedFamily T F) :
    isClosedFamily T (F ∩ G) :=
  fun P hP => hFcl P ((XBOOLE_0.def4 F G P).mp hP).1

/-- Mizar `TOPS_2:18`: difference of a closed family by any family is closed. -/
theorem th18 {T : TopStruct.{u}} {F G : TarskiSet.{u}} (hFcl : isClosedFamily T F) :
    isClosedFamily T (XBOOLE_0.sdiffSet F G) :=
  fun P hP => hFcl P ((XBOOLE_0.sdiffSet_iff F G P).mp hP).1

/-- Mizar `TOPS_2:19`: union of an open family is open. -/
theorem th19 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {W : TarskiSet.{u}}
    (hWfam : STRUCT_0.isSubsetFamily W T.toOneSorted) (hWop : isOpenFamily T W) :
    PRE_TOPC.isOpen T (TARSKI.union W) :=
  hT.2.1 W hWfam hWop

/-- Mizar `TOPS_2:20`: meet of a finite open family is open (with `meet ∅ = ∅` open in Mizar). -/
theorem th20 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {W : TarskiSet.{u}}
    (hWfam : STRUCT_0.isSubsetFamily W T.toOneSorted)
    (hWop : isOpenFamily T W) (hWfin : FINSET_1.isFinite W) :
    PRE_TOPC.isOpen T (SETFAM_1.meet W) := by
  apply FINSET_1.sch_Finite (A := W)
    (fun B => PRE_TOPC.isOpen T (SETFAM_1.meet B)) hWfin
  · rw [SETFAM_1.def1_empty]
    exact PRE_TOPC.th1 hT
  · intro x B hxW hBW ih
    have hxsub : x ⊆ T.carrier := (ZFMISC_1.def1 T.carrier x).mp (hWfam x hxW)
    have hxop : PRE_TOPC.isOpen T x := hWop x hxW
    by_cases hB0 : B = (∅ : TarskiSet.{u})
    · have hU : B ∪ TARSKI.singleton x = TARSKI.singleton x := by
        rw [hB0]
        apply TARSKI.extensionality; intro z
        rw [XBOOLE_0.def3]
        exact ⟨fun h => h.elim (fun h0 => False.elim (not_mem_empty z h0)) id, Or.inr⟩
      rw [hU, SETFAM_1.th10]
      exact hxop
    · have hBsub : SETFAM_1.meet B ⊆ T.carrier := by
        intro z hz
        rcases nonempty_exists hB0 with ⟨Y, hYB⟩
        exact ((ZFMISC_1.def1 T.carrier Y).mp (hWfam Y (hBW Y hYB))) z
          ((SETFAM_1.def1 hB0).mp hz Y hYB)
      have hSne : TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) :=
        fun h => not_mem_empty x (h ▸ (TARSKI.def1 x x).mpr rfl)
      rw [SETFAM_1.th9 hB0 hSne, SETFAM_1.th10]
      exact hT.2.2 _ _ hBsub hxsub ih hxop

/-- Mizar `TOPS_2:21`: union of a finite closed family is closed. -/
theorem th21 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {W : TarskiSet.{u}}
    (hWfam : STRUCT_0.isSubsetFamily W T.toOneSorted)
    (hWcl : isClosedFamily T W) (hWfin : FINSET_1.isFinite W) :
    PRE_TOPC.isClosed T (TARSKI.union W) := by
  by_cases hW0 : W = (∅ : TarskiSet.{u})
  · rw [hW0, ZFMISC_1.th2]
    exact PRE_TOPC.emptySubset_isClosed hT
  · have hCop : isOpenFamily T (SETFAM_1.complement T.carrier W) := (th9 hWfam).mp hWcl
    have hCfin : FINSET_1.isFinite (SETFAM_1.complement T.carrier W) := (th8 hWfam).mpr hWfin
    have hCfam := SETFAM_1.complement_isSubsetFamily T.carrier W
    have hopen := th20 hT hCfam hCop hCfin
    rw [th6 hWfam hW0] at hopen
    exact hopen

/-- Mizar `TOPS_2:22`: meet of a closed family is closed. -/
theorem th22 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {W : TarskiSet.{u}}
    (hWfam : STRUCT_0.isSubsetFamily W T.toOneSorted) (hWcl : isClosedFamily T W) :
    PRE_TOPC.isClosed T (SETFAM_1.meet W) :=
  PRE_TOPC.th14 hT hWfam hWcl

-- ============================================================================
-- Subspaces & Restricted Families `F|P` (Def3, Th23–Th40)
-- ============================================================================

/-- Mizar `TOPS_2:23`: every subset-family of a subspace `A` is a subset-family of `T`. -/
theorem th23 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T) {F : TarskiSet.{u}}
    (hF : STRUCT_0.isSubsetFamily F A.toOneSorted) :
    STRUCT_0.isSubsetFamily F T.toOneSorted :=
  fun P hPF => (ZFMISC_1.def1 T.carrier P).mpr
    (PRE_TOPC.th11 hsub ((ZFMISC_1.def1 A.carrier P).mp (hF P hPF)))

/-- Mizar `TOPS_2:24`: subspace open characterization. -/
theorem th24 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T)
    {B : TarskiSet.{u}} (hB : B ⊆ A.carrier) :
    PRE_TOPC.isOpen A B ↔
    ∃ C, C ⊆ T.carrier ∧ PRE_TOPC.isOpen T C ∧ C ∩ A.carrier = B := by
  rw [PRE_TOPC.isOpen, hsub.2 B hB]
  exact ⟨fun ⟨C, hC, hCop, hEq⟩ => ⟨C, hC, hCop, hEq.symm⟩,
         fun ⟨C, hC, hCop, hEq⟩ => ⟨C, hC, hCop, hEq.symm⟩⟩

/-- Mizar `TOPS_2:25`: an open subset of `T` contained in subspace `A` is open in `A`. -/
theorem th25 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T)
    {Q : TarskiSet.{u}} (hQA : Q ⊆ A.carrier) (hQop : PRE_TOPC.isOpen T Q) :
    PRE_TOPC.isOpen A Q :=
  (th24 hsub hQA).mpr ⟨Q, PRE_TOPC.th11 hsub hQA, hQop, XBOOLE_1.th28 hQA⟩

/-- Mizar `TOPS_2:26`: a closed subset of `T` contained in subspace `A` is closed in `A`. -/
theorem th26 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T)
    {Q : TarskiSet.{u}} (hQA : Q ⊆ A.carrier) (hQcl : PRE_TOPC.isClosed T Q) :
    PRE_TOPC.isClosed A Q := by
  have hQsubT : Q ⊆ T.carrier := PRE_TOPC.th11 hsub hQA
  have hEq : PRE_TOPC.compl A.toOneSorted Q = PRE_TOPC.compl T.toOneSorted Q ∩ A.carrier := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, PRE_TOPC.compl, PRE_TOPC.compl, STRUCT_0.wholeSubset, STRUCT_0.wholeSubset,
        XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun ⟨hxA, hnxQ⟩ => ⟨⟨hsub.1 x hxA, hnxQ⟩, hxA⟩, fun ⟨⟨_, hnxQ⟩, hxA⟩ => ⟨hxA, hnxQ⟩⟩
  rw [PRE_TOPC.isClosed, hEq]
  have hsubA : PRE_TOPC.compl T.toOneSorted Q ∩ A.carrier ⊆ A.carrier :=
    fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
  exact (th24 hsub hsubA).mpr
    ⟨PRE_TOPC.compl T.toOneSorted Q,
     fun x hx => ((XBOOLE_0.sdiffSet_iff T.carrier Q x).mp hx).1, hQcl, rfl⟩

/-- Mizar `TOPS_2:27`: an open family in `T` whose members lie in `A` is open in `A`. -/
theorem th27 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T) {F : TarskiSet.{u}}
    (hFA : STRUCT_0.isSubsetFamily F A.toOneSorted) (hFop : isOpenFamily T F) :
    isOpenFamily A F :=
  fun P hPF => th25 hsub ((ZFMISC_1.def1 A.carrier P).mp (hFA P hPF)) (hFop P hPF)

/-- Mizar `TOPS_2:28`: a closed family in `T` whose members lie in `A` is closed in `A`. -/
theorem th28 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T) {F : TarskiSet.{u}}
    (hFA : STRUCT_0.isSubsetFamily F A.toOneSorted) (hFcl : isClosedFamily T F) :
    isClosedFamily A F :=
  fun P hPF => th26 hsub ((ZFMISC_1.def1 A.carrier P).mp (hFA P hPF)) (hFcl P hPF)

/-- Mizar `TOPS_2:29`: `M /\ N` is a subset of `T|N`. -/
theorem th29 (T : TopStruct.{u}) (M N : TarskiSet.{u}) :
    M ∩ N ⊆ (PRE_TOPC.restrictTop T N).carrier :=
  fun x hx => ((XBOOLE_0.def4 M N x).mp hx).2

/-- Mizar `TOPS_2:def 3`: `F|P = { R /\ P | R in F }`, restricted subset-family on `T|P`. -/
noncomputable def restrictFamily (P F : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool P) (fun Q => ∃ R, R ∈ F ∧ R ∩ P = Q)

theorem restrictFamily_isSubsetFamily (T : TopStruct.{u}) (P F : TarskiSet.{u}) :
    STRUCT_0.isSubsetFamily (restrictFamily P F) (PRE_TOPC.restrictTop T P).toOneSorted :=
  fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp hQ).1

theorem mem_restrictFamily {P F Q : TarskiSet.{u}} :
    Q ∈ restrictFamily P F ↔ ∃ R, R ∈ F ∧ R ∩ P = Q := by
  unfold restrictFamily
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨R, hRF, rfl⟩
    exact ⟨(ZFMISC_1.def1 P (R ∩ P)).mpr fun x hx => ((XBOOLE_0.def4 R P x).mp hx).2, R, hRF, rfl⟩

/-- Mizar `TOPS_2:30`: `F c= G -> F|M c= G|M`. -/
theorem th30 {F G M : TarskiSet.{u}} (hFG : F ⊆ G) :
    restrictFamily M F ⊆ restrictFamily M G := by
  intro Q hQ
  rcases mem_restrictFamily.mp hQ with ⟨R, hRF, rfl⟩
  exact mem_restrictFamily.mpr ⟨R, hFG R hRF, rfl⟩

/-- Mizar `TOPS_2:31`: `Q in F -> Q /\ M in F|M`. -/
theorem th31 {F M Q : TarskiSet.{u}} (hQF : Q ∈ F) :
    Q ∩ M ∈ restrictFamily M F :=
  mem_restrictFamily.mpr ⟨Q, hQF, rfl⟩

/-- Mizar `TOPS_2:32`: `Q c= union F -> Q /\ M c= union (F|M)`. -/
theorem th32 {F M Q : TarskiSet.{u}} (hQF : Q ⊆ TARSKI.union F) :
    Q ∩ M ⊆ TARSKI.union (restrictFamily M F) := by
  intro x hx
  have hx' := (XBOOLE_0.def4 Q M x).mp hx
  rcases (TARSKI.def4 F x).mp (hQF x hx'.1) with ⟨R, hxR, hRF⟩
  exact (TARSKI.def4 _ x).mpr ⟨R ∩ M, (XBOOLE_0.def4 R M x).mpr ⟨hxR, hx'.2⟩, th31 hRF⟩

/-- Mizar `TOPS_2:33`: `M c= union F -> M = union (F|M)`. -/
theorem th33 {F M : TarskiSet.{u}} (hMF : M ⊆ TARSKI.union F) :
    M = TARSKI.union (restrictFamily M F) := by
  apply subset_antisymm
  · intro x hxM
    have h1 := th32 hMF x ((XBOOLE_0.def4 M M x).mpr ⟨hxM, hxM⟩)
    exact h1
  · intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨Q, hxQ, hQ⟩
    rcases mem_restrictFamily.mp hQ with ⟨R, _, rfl⟩
    exact ((XBOOLE_0.def4 R M x).mp hxQ).2

/-- Mizar `TOPS_2:34`: `union (F|M) c= union F`. -/
theorem th34 {F M : TarskiSet.{u}} :
    TARSKI.union (restrictFamily M F) ⊆ TARSKI.union F := by
  intro x hx
  rcases (TARSKI.def4 _ x).mp hx with ⟨Q, hxQ, hQ⟩
  rcases mem_restrictFamily.mp hQ with ⟨R, hRF, rfl⟩
  exact (TARSKI.def4 F x).mpr ⟨R, ((XBOOLE_0.def4 R M x).mp hxQ).1, hRF⟩

/-- Mizar `TOPS_2:35`: `M c= union (F|M) -> M c= union F`. -/
theorem th35 {F M : TarskiSet.{u}} (h : M ⊆ TARSKI.union (restrictFamily M F)) :
    M ⊆ TARSKI.union F :=
  fun x hx => th34 x (h x hx)

/-- Mizar `TOPS_2:36`: `F is finite -> F|M is finite`. -/
theorem th36 {F M : TarskiSet.{u}} (hFfin : FINSET_1.isFinite F) :
    FINSET_1.isFinite (restrictFamily M F) := by
  rcases FUNCT_2.sch_Lambda1 F (ZFMISC_1.bool M)
    (fun R => R ∩ M)
    (fun R _ => (ZFMISC_1.def1 M _).mpr fun x hx => ((XBOOLE_0.def4 R M x).mp hx).2) with
    ⟨f, hf, hfval⟩
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hBne : ZFMISC_1.bool M ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty ∅ (h ▸ (ZFMISC_1.def1 M ∅).mpr (XBOOLE_1.th2 (X := M)))
  have hfdom : RELAT_1.dom f = F := FUNCT_2.functionOf_dom_eq hf hBne
  have hEq : restrictFamily M F = RELAT_1.image f F := by
    apply TARSKI.extensionality; intro Q
    rw [mem_restrictFamily]
    constructor
    · rintro ⟨R, hRF, rfl⟩
      exact RELAT_1.th110.mpr
        ⟨R, hfdom.symm ▸ hRF, (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hRF, (hfval R hRF).symm⟩, hRF⟩
    · intro hQ
      rcases RELAT_1.th110.mp hQ with ⟨R, _, hRQ, hRF⟩
      exact ⟨R, hRF, ((FUNCT_1.th1 hffun.2).mp hRQ).2.trans (hfval R hRF) |>.symm⟩
  rw [hEq]
  exact FINSET_1.image_isFinite hffun hFfin

/-- Mizar `TOPS_2:37`: `F is open -> F|M is open` (in `T|M`). -/
theorem th37 {T : TopStruct.{u}} {F M : TarskiSet.{u}}
    (hM : M ⊆ T.carrier) (hFfam : STRUCT_0.isSubsetFamily F T.toOneSorted)
    (hFop : isOpenFamily T F) :
    isOpenFamily (PRE_TOPC.restrictTop T M) (restrictFamily M F) := by
  intro Q hQ
  rcases mem_restrictFamily.mp hQ with ⟨R, hRF, rfl⟩
  have hRsub : R ⊆ T.carrier := (ZFMISC_1.def1 T.carrier R).mp (hFfam R hRF)
  exact (th24 (PRE_TOPC.restrictTop_isSubSpace hM) (th29 T R M)).mpr ⟨R, hRsub, hFop R hRF, rfl⟩

/-- Mizar `TOPS_2:38`: `F is closed -> F|M is closed` (in `T|M`). -/
theorem th38 {T : TopStruct.{u}} {F M : TarskiSet.{u}}
    (hM : M ⊆ T.carrier) (_hFfam : STRUCT_0.isSubsetFamily F T.toOneSorted)
    (hFcl : isClosedFamily T F) :
    isClosedFamily (PRE_TOPC.restrictTop T M) (restrictFamily M F) := by
  intro Q hQ
  rcases mem_restrictFamily.mp hQ with ⟨R, hRF, rfl⟩
  have hEq : PRE_TOPC.compl (PRE_TOPC.restrictTop T M).toOneSorted (R ∩ M) =
      PRE_TOPC.compl T.toOneSorted R ∩ M := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, PRE_TOPC.compl, PRE_TOPC.compl, STRUCT_0.wholeSubset, STRUCT_0.wholeSubset,
        XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff, XBOOLE_0.def4]
    exact ⟨fun ⟨hxM, hnot⟩ => ⟨⟨hM x hxM, fun hxR => hnot ⟨hxR, hxM⟩⟩, hxM⟩,
           fun ⟨⟨_, hnxR⟩, hxM⟩ => ⟨hxM, fun h => hnxR h.1⟩⟩
  rw [PRE_TOPC.isClosed, hEq]
  have hsubM : PRE_TOPC.compl T.toOneSorted R ∩ M ⊆ M :=
    fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
  exact (th24 (PRE_TOPC.restrictTop_isSubSpace hM) hsubM).mpr
    ⟨PRE_TOPC.compl T.toOneSorted R,
     fun x hx => ((XBOOLE_0.sdiffSet_iff T.carrier R x).mp hx).1, hFcl R hRF, rfl⟩

/-- Mizar `TOPS_2:39`: every open family `F` in subspace `A` is the restriction `G|[#]A` of an open family `G` in `T`. -/
theorem th39 {T A : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace A T) {F : TarskiSet.{u}}
    (hFfam : STRUCT_0.isSubsetFamily F A.toOneSorted) (hFop : isOpenFamily A F) :
    ∃ G, STRUCT_0.isSubsetFamily G T.toOneSorted ∧ isOpenFamily T G ∧
      F = restrictFamily A.carrier G := by
  let G := AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun C => PRE_TOPC.isOpen T C ∧ C ∩ A.carrier ∈ F)
  refine ⟨G, fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).1,
    fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).2.1, ?_⟩
  apply TARSKI.extensionality; intro Q
  rw [mem_restrictFamily]
  constructor
  · intro hQF
    have hQsub : Q ⊆ A.carrier := (ZFMISC_1.def1 A.carrier Q).mp (hFfam Q hQF)
    rcases (th24 hsub hQsub).mp (hFop Q hQF) with ⟨C, hCsub, hCop, hCeq⟩
    exact ⟨C, (AXIOMS.sep_iff _ _ C).mpr
      ⟨(ZFMISC_1.def1 T.carrier C).mpr hCsub, hCop, hCeq.symm ▸ hQF⟩, hCeq⟩
  · rintro ⟨C, hCG, rfl⟩
    exact ((AXIOMS.sep_iff _ _ C).mp hCG).2.2

/-- Mizar `TOPS_2:40`: surjection `f : F -> F|P` given by `f.Q = Q /\ P`. -/
theorem th40 {F P : TarskiSet.{u}} :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = F ∧ RELAT_1.rng f = restrictFamily P F ∧
      ∀ Q, Q ∈ F → FUNCT_1.apply f Q = Q ∩ P := by
  rcases FUNCT_2.sch_Lambda1 F (ZFMISC_1.bool P)
    (fun Q => Q ∩ P)
    (fun Q _ => (ZFMISC_1.def1 P _).mpr fun x hx => ((XBOOLE_0.def4 Q P x).mp hx).2) with
    ⟨f, hf, hfval⟩
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hBne : ZFMISC_1.bool P ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty ∅ (h ▸ (ZFMISC_1.def1 P ∅).mpr (XBOOLE_1.th2 (X := P)))
  have hfdom : RELAT_1.dom f = F := FUNCT_2.functionOf_dom_eq hf hBne
  refine ⟨f, hffun, hfdom, ?_, hfval⟩
  apply TARSKI.extensionality; intro R
  rw [mem_restrictFamily, FUNCT_1.def3 hffun.2]
  constructor
  · rintro ⟨Q, hQdom, rfl⟩
    exact ⟨Q, hfdom ▸ hQdom, (hfval Q (hfdom ▸ hQdom)).symm⟩
  · rintro ⟨Q, hQF, rfl⟩
    exact ⟨Q, hfdom.symm ▸ hQF, (hfval Q hQF).symm⟩

-- ============================================================================
-- Continuous Mappings & Preimage Families (Th41–Th48)
-- ============================================================================

/-- Mizar `TOPS_2:41`: `f"([#]Y) = [#]X`. -/
theorem th41 {X Y : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hXY : Y.carrier = (∅ : TarskiSet.{u}) → X.carrier = (∅ : TarskiSet.{u})) :
    RELAT_1.invimage f Y.carrier = X.carrier := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  by_cases hY0 : Y.carrier = (∅ : TarskiSet.{u})
  · rw [hXY hY0, hY0]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.empty_iff]
    exact ⟨fun hx => by rcases RELAT_1.th131.mp hx with ⟨y, _, _, hy⟩; exact not_mem_empty y hy, False.elim⟩
  · have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hY0
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, _⟩
      exact hfdom ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ Y.carrier := FUNCT_2.th5 hf hY0 hx
      have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
        (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hx, rfl⟩
      have hfxr : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
        (FUNCT_1.def3 hffun.2).mpr ⟨x, hfdom.symm ▸ hx, rfl⟩
      exact RELAT_1.th131.mpr ⟨FUNCT_1.apply f x, hfxr, hpair, hfx⟩

/-- Preimage family `("f).:H = { f"P | P in H }`. -/
noncomputable def preimageFamily (T : STRUCT_0.OneSorted.{u}) (f H : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun Q => ∃ P, P ∈ H ∧ Q = RELAT_1.invimage f P)

/-- Mizar `TOPS_2:42`: `("f).:H` is a subset-family of `T`. -/
theorem th42 (T : STRUCT_0.OneSorted.{u}) (f H : TarskiSet.{u}) :
    STRUCT_0.isSubsetFamily (preimageFamily T f H) T :=
  fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp hQ).1

/-- Mizar `TOPS_2:43`: continuity iff preimages of open sets are open. -/
theorem th43 {X Y : TopStruct.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.toOneSorted.carrier Y.toOneSorted.carrier)
    (hXY : Y.carrier = (∅ : TarskiSet.{u}) → X.carrier = (∅ : TarskiSet.{u})) :
    PRE_TOPC.isContinuous X Y f ↔
    ∀ P, P ⊆ Y.carrier → PRE_TOPC.isOpen Y P → PRE_TOPC.isOpen X (RELAT_1.invimage f P) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hInvCompl : ∀ Q, Q ⊆ Y.carrier →
      RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted Q) =
      PRE_TOPC.compl X.toOneSorted (RELAT_1.invimage f Q) := by
    intro Q _
    by_cases hY0 : Y.carrier = (∅ : TarskiSet.{u})
    · have hX0 := hXY hY0
      apply TARSKI.extensionality; intro x
      rw [pre_compl_iff, hX0]
      constructor
      · intro hx
        rcases RELAT_1.th131.mp hx with ⟨y, _, _, hy⟩
        exact absurd (((XBOOLE_0.sdiffSet_iff Y.carrier Q y).mp hy).1) (hY0 ▸ not_mem_empty y)
      · rintro ⟨hx, _⟩; exact absurd hx (not_mem_empty x)
    · have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hY0
      apply TARSKI.extensionality; intro x
      rw [pre_compl_iff]
      constructor
      · intro hx
        rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, hy⟩
        have hy' := (XBOOLE_0.sdiffSet_iff Y.carrier Q y).mp hy
        have hxX : x ∈ X.carrier := hfdom ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
        refine ⟨hxX, fun hxQ => ?_⟩
        rcases RELAT_1.th131.mp hxQ with ⟨y2, _, hxy2, hy2Q⟩
        exact hy'.2 ((hffun.2 x y y2 hxy hxy2) ▸ hy2Q)
      · rintro ⟨hxX, hnxQ⟩
        have hfx : FUNCT_1.apply f x ∈ Y.carrier := FUNCT_2.th5 hf hY0 hxX
        have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
          (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hxX, rfl⟩
        have hfxr : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
          (FUNCT_1.def3 hffun.2).mpr ⟨x, hfdom.symm ▸ hxX, rfl⟩
        have hnfQ : FUNCT_1.apply f x ∉ Q := fun h =>
          hnxQ (RELAT_1.th131.mpr ⟨FUNCT_1.apply f x, hfxr, hpair, h⟩)
        exact RELAT_1.th131.mpr ⟨FUNCT_1.apply f x, hfxr, hpair,
          (XBOOLE_0.sdiffSet_iff Y.carrier Q _).mpr ⟨hfx, hnfQ⟩⟩
  constructor
  · intro hcont P hP hPop
    have hPcl : PRE_TOPC.isClosed Y (PRE_TOPC.compl Y.toOneSorted P) := (TOPS_1.th4 hP).mp hPop
    have hInvCl : PRE_TOPC.isClosed X (RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted P)) :=
      hcont _ (fun y hy => ((XBOOLE_0.sdiffSet_iff Y.carrier P y).mp hy).1) hPcl
    rw [hInvCompl P hP] at hInvCl
    have hInvSub : RELAT_1.invimage f P ⊆ X.carrier := by
      intro x hx
      by_cases hY0 : Y.carrier = (∅ : TarskiSet.{u})
      · rcases RELAT_1.th131.mp hx with ⟨y, _, _, hy⟩
        exact absurd (hP y hy) (hY0 ▸ not_mem_empty y)
      · rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, _⟩
        exact FUNCT_2.functionOf_dom_eq hf hY0 ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
    exact (TOPS_1.th4 hInvSub).mpr hInvCl
  · intro hall P hP hPcl
    have hPcsub : PRE_TOPC.compl Y.toOneSorted P ⊆ Y.carrier :=
      fun y hy => ((XBOOLE_0.sdiffSet_iff Y.carrier P y).mp hy).1
    have hInvOp : PRE_TOPC.isOpen X (RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted P)) :=
      hall _ hPcsub hPcl
    rw [hInvCompl P hP] at hInvOp
    exact hInvOp

/-- Mizar `TOPS_2:44`: continuity iff `Cl (f"P1) c= f" (Cl P1)`. -/
theorem th44 {T S : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hS : PRE_TOPC.isTopSpace S)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) :
    PRE_TOPC.isContinuous T S f ↔
    ∀ P1, P1 ⊆ S.carrier →
      PRE_TOPC.Cl T (RELAT_1.invimage f P1) ⊆ RELAT_1.invimage f (PRE_TOPC.Cl S P1) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  constructor
  · intro hcont P1 hP1
    have hClcl : PRE_TOPC.isClosed S (PRE_TOPC.Cl S P1) :=
      (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset S P1)).2 hS PRE_TOPC.Cl_idempotent
    have hInvCl : PRE_TOPC.isClosed T (RELAT_1.invimage f (PRE_TOPC.Cl S P1)) :=
      hcont _ (PRE_TOPC.Cl_isSubset S P1) hClcl
    have hInvSub : RELAT_1.invimage f (PRE_TOPC.Cl S P1) ⊆ T.carrier := by
      intro x hx
      rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, hy⟩
      have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) :=
        fun h => not_mem_empty y (h ▸ PRE_TOPC.Cl_isSubset S P1 y hy)
      exact FUNCT_2.functionOf_dom_eq hf hSne ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
    have hmono : RELAT_1.invimage f P1 ⊆ RELAT_1.invimage f (PRE_TOPC.Cl S P1) := by
      intro x hx
      rcases RELAT_1.th131.mp hx with ⟨y, hyr, hxy, hyP1⟩
      exact RELAT_1.th131.mpr ⟨y, hyr, hxy, PRE_TOPC.th18 hP1 y hyP1⟩
    exact TOPS_1.th5 hInvSub hInvCl hmono
  · intro hall P1 hP1 hP1cl
    have hInvSub : RELAT_1.invimage f P1 ⊆ T.carrier := by
      intro x hx
      rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, hy⟩
      have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty y (h ▸ hP1 y hy)
      exact FUNCT_2.functionOf_dom_eq hf hSne ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
    apply (PRE_TOPC.th22 hInvSub).2 hT
    apply subset_antisymm _ (PRE_TOPC.th18 hInvSub)
    have h1 := hall P1 hP1
    rw [(PRE_TOPC.th22 hP1).1 hP1cl] at h1
    exact h1

/-- Mizar `TOPS_2:45`: continuity iff `f .: (Cl P) c= Cl (f .: P)`. -/
theorem th45 {T S : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hS : PRE_TOPC.isTopSpace S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) :
    PRE_TOPC.isContinuous T S f ↔
    ∀ P, P ⊆ T.carrier →
      RELAT_1.image f (PRE_TOPC.Cl T P) ⊆ PRE_TOPC.Cl S (RELAT_1.image f P) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hfdom : RELAT_1.dom f = T.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  rw [th44 hT hS hf]
  constructor
  · intro hall P hP y hy
    rcases RELAT_1.th110.mp hy with ⟨x, _, hxy, hxCl⟩
    have hImSub : RELAT_1.image f P ⊆ S.carrier := by
      intro z hz
      rcases RELAT_1.th110.mp hz with ⟨w, _, hwz, hwP⟩
      have hw : FUNCT_1.apply f w = z := ((FUNCT_1.th1 hffun.2).mp hwz).2.symm
      rw [← hw]
      exact FUNCT_2.th5 hf hSne (hP w hwP)
    have hPsubInv : P ⊆ RELAT_1.invimage f (RELAT_1.image f P) := by
      intro w hwP
      have hpair : TARSKI.pair w (FUNCT_1.apply f w) ∈ f :=
        (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hP w hwP, rfl⟩
      have hwr : FUNCT_1.apply f w ∈ RELAT_1.rng f :=
        (FUNCT_1.def3 hffun.2).mpr ⟨w, hfdom.symm ▸ hP w hwP, rfl⟩
      exact RELAT_1.th131.mpr ⟨FUNCT_1.apply f w, hwr, hpair,
        RELAT_1.th110.mpr ⟨w, hfdom.symm ▸ hP w hwP, hpair, hwP⟩⟩
    have hxInvCl : x ∈ RELAT_1.invimage f (PRE_TOPC.Cl S (RELAT_1.image f P)) :=
      hall (RELAT_1.image f P) hImSub x (PRE_TOPC.th19 hPsubInv x hxCl)
    rcases RELAT_1.th131.mp hxInvCl with ⟨y2, _, hxy2, hy2Cl⟩
    exact (hffun.2 x y2 y hxy2 hxy) ▸ hy2Cl
  · intro hall P1 hP1 x hxCl
    have hInvSub : RELAT_1.invimage f P1 ⊆ T.carrier := by
      intro w hw
      rcases RELAT_1.th131.mp hw with ⟨_, _, hwz, _⟩
      exact hfdom ▸ ((FUNCT_1.th1 hffun.2).mp hwz).1
    have hxT : x ∈ T.carrier := PRE_TOPC.Cl_isSubset T _ x hxCl
    have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
      (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hxT, rfl⟩
    have hxr : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hffun.2).mpr ⟨x, hfdom.symm ▸ hxT, rfl⟩
    have hfxIm : FUNCT_1.apply f x ∈ RELAT_1.image f (PRE_TOPC.Cl T (RELAT_1.invimage f P1)) :=
      RELAT_1.th110.mpr ⟨x, hfdom.symm ▸ hxT, hpair, hxCl⟩
    have hfxCl1 := hall (RELAT_1.invimage f P1) hInvSub _ hfxIm
    have hImSubP1 : RELAT_1.image f (RELAT_1.invimage f P1) ⊆ P1 := by
      intro z hz
      rcases RELAT_1.th110.mp hz with ⟨w, _, hwz, hwInv⟩
      rcases RELAT_1.th131.mp hwInv with ⟨z2, _, hwz2, hz2P1⟩
      exact (hffun.2 w z2 z hwz2 hwz) ▸ hz2P1
    exact RELAT_1.th131.mpr ⟨FUNCT_1.apply f x, hxr, hpair, PRE_TOPC.th19 hImSubP1 _ hfxCl1⟩

/-- Mizar `TOPS_2:46`: composition of continuous functions is continuous. -/
theorem th46 {T S V : TopStruct.{u}} (_hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier V.carrier)
    (hfcont : PRE_TOPC.isContinuous T S f) (hgcont : PRE_TOPC.isContinuous S V g) :
    PRE_TOPC.isContinuous T V (RELAT_1.comp f g) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  intro P hP hPcl
  have hInvEq : RELAT_1.invimage (RELAT_1.comp f g) P = RELAT_1.invimage f (RELAT_1.invimage g P) := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases RELAT_1.th131.mp hx with ⟨z, _, hxz, hzP⟩
      rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, hxy, hyz⟩
      have hyr : y ∈ RELAT_1.rng f :=
        (FUNCT_1.def3 hffun.2).mpr ⟨x, ((FUNCT_1.th1 hffun.2).mp hxy).1, ((FUNCT_1.th1 hffun.2).mp hxy).2⟩
      have hzr : z ∈ RELAT_1.rng g :=
        (FUNCT_1.def3 hgfun.2).mpr ⟨y, ((FUNCT_1.th1 hgfun.2).mp hyz).1, ((FUNCT_1.th1 hgfun.2).mp hyz).2⟩
      exact RELAT_1.th131.mpr ⟨y, hyr, hxy, RELAT_1.th131.mpr ⟨z, hzr, hyz, hzP⟩⟩
    · intro hx
      rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, hyInv⟩
      rcases RELAT_1.th131.mp hyInv with ⟨z, _, hyz, hzP⟩
      have hxz : TARSKI.pair x z ∈ RELAT_1.comp f g := (RELAT_1.def8 f g x z).mpr ⟨y, hxy, hyz⟩
      have hcompfun := FUNCT_1.comp_isFunction hffun hgfun
      have hzr : z ∈ RELAT_1.rng (RELAT_1.comp f g) :=
        (FUNCT_1.def3 hcompfun.2).mpr ⟨x, ((FUNCT_1.th1 hcompfun.2).mp hxz).1, ((FUNCT_1.th1 hcompfun.2).mp hxz).2⟩
      exact RELAT_1.th131.mpr ⟨z, hzr, hxz, hzP⟩
  rw [hInvEq]
  have hgPsub : RELAT_1.invimage g P ⊆ S.carrier := by
    intro y hy
    rcases RELAT_1.th131.mp hy with ⟨z, _, hyz, hzP⟩
    have hVne : V.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty z (h ▸ hP z hzP)
    exact FUNCT_2.functionOf_dom_eq hg hVne ▸ ((FUNCT_1.th1 hgfun.2).mp hyz).1
  exact hfcont _ hgPsub (hgcont P hP hPcl)

/-- Mizar `TOPS_2:47`: continuous preimage of an open family is open. -/
theorem th47 {T S : TopStruct.{u}} {f H : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hTS : S.carrier = (∅ : TarskiSet.{u}) → T.carrier = (∅ : TarskiSet.{u}))
    (hcont : PRE_TOPC.isContinuous T S f)
    (hHfam : STRUCT_0.isSubsetFamily H S.toOneSorted) (hHop : isOpenFamily S H) :
    isOpenFamily T (preimageFamily T.toOneSorted f H) := by
  intro Q hQ
  rcases ((AXIOMS.sep_iff _ _ Q).mp hQ).2 with ⟨P, hPH, rfl⟩
  have hPsub : P ⊆ S.carrier := (ZFMISC_1.def1 S.carrier P).mp (hHfam P hPH)
  exact (th43 hf hTS).mp hcont P hPsub (hHop P hPH)

/-- Mizar `TOPS_2:48`: continuous preimage of a closed family is closed. -/
theorem th48 {T S : TopStruct.{u}} {f H : TarskiSet.{u}}
    (hcont : PRE_TOPC.isContinuous T S f)
    (hHfam : STRUCT_0.isSubsetFamily H S.toOneSorted) (hHcl : isClosedFamily S H) :
    isClosedFamily T (preimageFamily T.toOneSorted f H) := by
  intro Q hQ
  rcases ((AXIOMS.sep_iff _ _ Q).mp hQ).2 with ⟨P, hPH, rfl⟩
  have hPsub : P ⊆ S.carrier := (ZFMISC_1.def1 S.carrier P).mp (hHfam P hPH)
  exact hcont P hPsub (hHcl P hPH)

-- ============================================================================
-- Inverse Functions & Homeomorphisms (Def4–Def5, Th49–Th65)
-- ============================================================================

/-- Mizar `TOPS_2:def 4`: `f/" = f"` for a bijective function `f`. -/
noncomputable def invFun (f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.inv f

/-- Mizar `TOPS_2:49`: `dom (f") = [#]S & rng (f") = [#]T`. -/
theorem th49 {T S : STRUCT_0.OneSorted.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hsurj : RELAT_1.rng f = S.carrier) (hinj : FUNCT_1.isOneToOne f) :
    RELAT_1.dom (FUNCT_1.inv f) = S.carrier ∧ RELAT_1.rng (FUNCT_1.inv f) = T.carrier := by
  have h33 := FUNCT_1.th33 hinj
  exact ⟨h33.1.symm.trans hsurj, h33.2.symm.trans (FUNCT_2.functionOf_dom_eq hf hSne)⟩

/-- Mizar `TOPS_2:50`: `f"` is one-to-one. -/
theorem th50 {T S : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) (hinj : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (FUNCT_1.inv f) :=
  FUNCT_1.th40 (FUNCT_2.functionOf_isFunction hf) hinj

/-- Mizar `TOPS_2:51`: `(f")" = f`. -/
theorem th51 {T S : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) (hinj : FUNCT_1.isOneToOne f) :
    FUNCT_1.inv (FUNCT_1.inv f) = f :=
  FUNCT_1.th43 (FUNCT_2.functionOf_isFunction hf) hinj

/-- Mizar `TOPS_2:52`: `f" * f = id (dom f) & f * f" = id (rng f)`. -/
theorem th52 {T S : STRUCT_0.OneSorted.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) (hinj : FUNCT_1.isOneToOne f) :
    RELAT_1.comp f (FUNCT_1.inv f) = RELAT_1.id (RELAT_1.dom f) ∧
    RELAT_1.comp (FUNCT_1.inv f) f = RELAT_1.id (RELAT_1.rng f) :=
  FUNCT_1.th39 (FUNCT_2.functionOf_isFunction hf) hinj

/-- Mizar `TOPS_2:53`: `(g * f)" = f" * g"`. -/
theorem th53 {T S V : STRUCT_0.OneSorted.{u}} {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g S.carrier V.carrier)
    (hinjf : FUNCT_1.isOneToOne f) (hinjg : FUNCT_1.isOneToOne g) :
    FUNCT_1.inv (RELAT_1.comp f g) = RELAT_1.comp (FUNCT_1.inv g) (FUNCT_1.inv f) :=
  FUNCT_1.th44 (FUNCT_2.functionOf_isFunction hf) (FUNCT_2.functionOf_isFunction hg) hinjf hinjg

/-- Mizar `TOPS_2:54`: `f .: P = (f") " P`. -/
theorem th54 {T S : STRUCT_0.OneSorted.{u}} {f P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) (hinj : FUNCT_1.isOneToOne f) :
    RELAT_1.image f P = RELAT_1.invimage (FUNCT_1.inv f) P :=
  FUNCT_1.th84 (FUNCT_2.functionOf_isFunction hf) hinj

/-- Mizar `TOPS_2:55`: `f " P1 = (f") .: P1`. -/
theorem th55 {T S : STRUCT_0.OneSorted.{u}} {f P1 : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier) (hinj : FUNCT_1.isOneToOne f) :
    RELAT_1.invimage f P1 = RELAT_1.image (FUNCT_1.inv f) P1 :=
  FUNCT_1.th85 (FUNCT_2.functionOf_isFunction hf) hinj

/-- Mizar `TOPS_2:def 5`: `f is being_homeomorphism`. -/
def isHomeomorphism (S T : TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f S.carrier T.carrier ∧
  RELAT_1.dom f = S.carrier ∧
  RELAT_1.rng f = T.carrier ∧
  FUNCT_1.isOneToOne f ∧
  PRE_TOPC.isContinuous S T f ∧
  PRE_TOPC.isContinuous T S (FUNCT_1.inv f)

/-- Mizar `TOPS_2:56`: inverse of a homeomorphism is a homeomorphism. -/
theorem th56 {S T : TopStruct.{u}} {f : TarskiSet.{u}}
    (hf : isHomeomorphism S T f) :
    isHomeomorphism T S (FUNCT_1.inv f) := by
  rcases hf with ⟨hfn, hdom, hrng, hinj, hcont, hinvcont⟩
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have h33 := FUNCT_1.th33 hinj
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hffun hinj)
      (h33.1.symm.trans hrng) (by rw [← h33.2, hdom])
  refine ⟨hinv_fn, h33.1.symm.trans hrng, h33.2.symm.trans hdom,
    FUNCT_1.th40 hffun hinj, hinvcont, ?_⟩
  rw [FUNCT_1.th43 hffun hinj]
  exact hcont

/-- Mizar `TOPS_2:57`: composition of homeomorphisms is a homeomorphism. -/
theorem th57 {T S V : TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : isHomeomorphism T S f) (hg : isHomeomorphism S V g) :
    isHomeomorphism T V (RELAT_1.comp f g) := by
  rcases hf with ⟨hffn, hfdom, hfrng, hfinj, hfcont, hfinvcont⟩
  rcases hg with ⟨hgfn, hgdom, hgrng, hginj, hgcont, hginvcont⟩
  have hffun := FUNCT_2.functionOf_isFunction hffn
  have hgfun := FUNCT_2.functionOf_isFunction hgfn
  have hcompfun := FUNCT_1.comp_isFunction hffun hgfun
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = T.carrier := by
    rw [← hfdom]
    apply RELAT_1.th27
    rw [hfrng, hgdom]
  have hrng : RELAT_1.rng (RELAT_1.comp f g) = V.carrier := by
    rw [← hgrng]
    apply RELAT_1.th28
    rw [hgdom, hfrng]
  have hcompfn : FUNCT_2.isFunctionOf (RELAT_1.comp f g) T.carrier V.carrier :=
    FUNCT_2.functionOf_of hcompfun hdom (by rw [hrng])
  have hcompinj : FUNCT_1.isOneToOne (RELAT_1.comp f g) := by
    intro x1 x2 hx1 hx2 heq
    have hx1f : x1 ∈ RELAT_1.dom f := hfdom.symm ▸ (hdom ▸ hx1)
    have hx2f : x2 ∈ RELAT_1.dom f := hfdom.symm ▸ (hdom ▸ hx2)
    rw [FUNCT_1.th13 hffun.2 hgfun.2 hx1f, FUNCT_1.th13 hffun.2 hgfun.2 hx2f] at heq
    have hfx1 : FUNCT_1.apply f x1 ∈ RELAT_1.dom g :=
      hgdom.symm ▸ (hfrng ▸ (FUNCT_1.def3 hffun.2).mpr ⟨x1, hx1f, rfl⟩)
    have hfx2 : FUNCT_1.apply f x2 ∈ RELAT_1.dom g :=
      hgdom.symm ▸ (hfrng ▸ (FUNCT_1.def3 hffun.2).mpr ⟨x2, hx2f, rfl⟩)
    exact hfinj x1 x2 hx1f hx2f (hginj _ _ hfx1 hfx2 heq)
  have hcompcont : PRE_TOPC.isContinuous T V (RELAT_1.comp f g) :=
    th46 hSne hffn hgfn hfcont hgcont
  have hcompinv : PRE_TOPC.isContinuous V T (FUNCT_1.inv (RELAT_1.comp f g)) := by
    rw [FUNCT_1.th44 hffun hgfun hfinj hginj]
    have hfinv := th56 ⟨hffn, hfdom, hfrng, hfinj, hfcont, hfinvcont⟩
    have hginv := th56 ⟨hgfn, hgdom, hgrng, hginj, hgcont, hginvcont⟩
    exact th46 hSne hginv.1 hfinv.1 hginv.2.2.2.2.1 hfinv.2.2.2.2.1
  have _ := hTne
  exact ⟨hcompfn, hdom, hrng, hcompinj, hcompcont, hcompinv⟩

/-- Mizar `TOPS_2:58`: homeomorphism iff bijection preserving closed sets in both directions. -/
theorem th58 {T S : TopStruct.{u}} {f : TarskiSet.{u}}
    (hfn : FUNCT_2.isFunctionOf f T.carrier S.carrier) :
    isHomeomorphism T S f ↔
    RELAT_1.dom f = T.carrier ∧ RELAT_1.rng f = S.carrier ∧ FUNCT_1.isOneToOne f ∧
    ∀ P, P ⊆ T.carrier → (PRE_TOPC.isClosed T P ↔ PRE_TOPC.isClosed S (RELAT_1.image f P)) := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  constructor
  · rintro ⟨_, hdom, hrng, hinj, hcont, hinvcont⟩
    refine ⟨hdom, hrng, hinj, fun P hP => ⟨fun hPcl => ?_, fun hImCl => ?_⟩⟩
    · rw [FUNCT_1.th84 hffun hinj]
      exact hinvcont P hP hPcl
    · have hImSub : RELAT_1.image f P ⊆ S.carrier := by
        intro y hy
        rcases RELAT_1.th110.mp hy with ⟨x, hxdom, hxy, _⟩
        rw [← hrng]
        exact (FUNCT_1.def3 hffun.2).mpr ⟨x, hxdom, ((FUNCT_1.th1 hffun.2).mp hxy).2⟩
      have hInvIm : RELAT_1.invimage f (RELAT_1.image f P) = P := by
        apply TARSKI.extensionality; intro x
        constructor
        · intro hx
          rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, hyIm⟩
          rcases RELAT_1.th110.mp hyIm with ⟨x2, hx2dom, hx2y, hx2P⟩
          have hxdom : x ∈ RELAT_1.dom f := ((FUNCT_1.th1 hffun.2).mp hxy).1
          have heq : FUNCT_1.apply f x = FUNCT_1.apply f x2 :=
            ((FUNCT_1.th1 hffun.2).mp hxy).2.symm.trans ((FUNCT_1.th1 hffun.2).mp hx2y).2
          exact (hinj x x2 hxdom hx2dom heq) ▸ hx2P
        · intro hxP
          have hxdom : x ∈ RELAT_1.dom f := hdom.symm ▸ hP x hxP
          have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.th1 hffun.2).mpr ⟨hxdom, rfl⟩
          have hxr : FUNCT_1.apply f x ∈ RELAT_1.rng f := (FUNCT_1.def3 hffun.2).mpr ⟨x, hxdom, rfl⟩
          exact RELAT_1.th131.mpr ⟨FUNCT_1.apply f x, hxr, hpair,
            RELAT_1.th110.mpr ⟨x, hxdom, hpair, hxP⟩⟩
      rw [← hInvIm]
      exact hcont _ hImSub hImCl
  · rintro ⟨hdom, hrng, hinj, hcl⟩
    refine ⟨hfn, hdom, hrng, hinj, ?_, ?_⟩
    · intro Q hQ hQcl
      have hInvSub : RELAT_1.invimage f Q ⊆ T.carrier := by
        intro x hx
        rcases RELAT_1.th131.mp hx with ⟨_, _, hxy, _⟩
        exact hdom ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
      apply (hcl _ hInvSub).mpr
      have hImInv : RELAT_1.image f (RELAT_1.invimage f Q) = Q := by
        apply TARSKI.extensionality; intro y
        constructor
        · intro hy
          rcases RELAT_1.th110.mp hy with ⟨x, _, hxy, hxInv⟩
          rcases RELAT_1.th131.mp hxInv with ⟨y2, _, hxy2, hy2Q⟩
          exact (hffun.2 x y2 y hxy2 hxy) ▸ hy2Q
        · intro hyQ
          have hyr : y ∈ RELAT_1.rng f := hrng.symm ▸ hQ y hyQ
          rcases (FUNCT_1.def3 hffun.2).mp hyr with ⟨x, hxdom, hyx⟩
          have hpair : TARSKI.pair x y ∈ f := (FUNCT_1.th1 hffun.2).mpr ⟨hxdom, hyx⟩
          exact RELAT_1.th110.mpr ⟨x, hxdom, hpair, RELAT_1.th131.mpr ⟨y, hyr, hpair, hyQ⟩⟩
      rw [hImInv]
      exact hQcl
    · intro P hP hPcl
      rw [← FUNCT_1.th84 hffun hinj]
      exact (hcl P hP).mp hPcl

/-- Mizar `TOPS_2:59`: homeomorphism iff bijection commuting with preimage and closure. -/
theorem th59 {T S : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hS : PRE_TOPC.isTopSpace S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hfn : FUNCT_2.isFunctionOf f T.carrier S.carrier) :
    isHomeomorphism T S f ↔
    RELAT_1.dom f = T.carrier ∧ RELAT_1.rng f = S.carrier ∧ FUNCT_1.isOneToOne f ∧
    ∀ P1, P1 ⊆ S.carrier →
      RELAT_1.invimage f (PRE_TOPC.Cl S P1) = PRE_TOPC.Cl T (RELAT_1.invimage f P1) := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  constructor
  · intro hhom
    have hinv := th56 hhom
    rcases hhom with ⟨_, hdom, hrng, hinj, hcont, _⟩
    refine ⟨hdom, hrng, hinj, fun P1 hP1 => subset_antisymm ?_ ((th44 hT hS hfn).mp hcont P1 hP1)⟩
    have h1 := (th45 hS hT hTne hinv.1).mp hinv.2.2.2.2.1 P1 hP1
    rw [← FUNCT_1.th85 hffun hinj, ← FUNCT_1.th85 hffun hinj] at h1
    exact h1
  · rintro ⟨hdom, hrng, hinj, hcomm⟩
    have hcont : PRE_TOPC.isContinuous T S f :=
      (th44 hT hS hfn).mpr fun P1 hP1 => (hcomm P1 hP1) ▸ TARSKI.subset_refl _
    have h33 := FUNCT_1.th33 hinj
    have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) S.carrier T.carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hffun hinj)
        (h33.1.symm.trans hrng) (by rw [← h33.2, hdom])
    have hinvcont : PRE_TOPC.isContinuous S T (FUNCT_1.inv f) := by
      apply (th45 hS hT hTne hinv_fn).mpr
      intro P1 hP1
      rw [← FUNCT_1.th85 hffun hinj, ← FUNCT_1.th85 hffun hinj, hcomm P1 hP1]
    have _ := hSne
    exact ⟨hfn, hdom, hrng, hinj, hcont, hinvcont⟩

/-- Mizar `TOPS_2:60`: homeomorphism iff bijection commuting with image and closure. -/
theorem th60 {T S : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hS : PRE_TOPC.isTopSpace S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hfn : FUNCT_2.isFunctionOf f T.carrier S.carrier) :
    isHomeomorphism T S f ↔
    RELAT_1.dom f = T.carrier ∧ RELAT_1.rng f = S.carrier ∧ FUNCT_1.isOneToOne f ∧
    ∀ P, P ⊆ T.carrier →
      RELAT_1.image f (PRE_TOPC.Cl T P) = PRE_TOPC.Cl S (RELAT_1.image f P) := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  constructor
  · intro hhom
    have hinv := th56 hhom
    rcases hhom with ⟨_, hdom, hrng, hinj, hcont, _⟩
    refine ⟨hdom, hrng, hinj, fun P hP => subset_antisymm ((th45 hT hS hSne hfn).mp hcont P hP) ?_⟩
    have h1 := (th44 hS hT hinv.1).mp hinv.2.2.2.2.1 P hP
    rw [← FUNCT_1.th84 hffun hinj, ← FUNCT_1.th84 hffun hinj] at h1
    exact h1
  · rintro ⟨hdom, hrng, hinj, hcomm⟩
    have hcont : PRE_TOPC.isContinuous T S f :=
      (th45 hT hS hSne hfn).mpr fun P hP => (hcomm P hP) ▸ TARSKI.subset_refl _
    have h33 := FUNCT_1.th33 hinj
    have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) S.carrier T.carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hffun hinj)
        (h33.1.symm.trans hrng) (by rw [← h33.2, hdom])
    have hinvcont : PRE_TOPC.isContinuous S T (FUNCT_1.inv f) := by
      apply (th44 hS hT hinv_fn).mpr
      intro P hP
      rw [← FUNCT_1.th84 hffun hinj, ← FUNCT_1.th84 hffun hinj, hcomm P hP]
    have _ := hTne
    exact ⟨hfn, hdom, hrng, hinj, hcont, hinvcont⟩

/-- Mizar `TOPS_2:61`: continuous image of a connected subset is connected. -/
theorem th61 {X Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f A : TarskiSet.{u}} (hfn : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hcont : PRE_TOPC.isContinuous X Y f)
    (hA : A ⊆ X.carrier) (hAc : CONNSP_1.isConnected X A) :
    CONNSP_1.isConnected Y (RELAT_1.image f A) := by
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hfn hYne
  have hImSub : RELAT_1.image f A ⊆ Y.carrier := by
    intro y hy
    rcases RELAT_1.th110.mp hy with ⟨x, _, hxy, hxA⟩
    rw [((FUNCT_1.th1 hffun.2).mp hxy).2]
    exact FUNCT_2.th5 hfn hYne (hA x hxA)
  let XA := PRE_TOPC.restrictTop X A
  let YfA := PRE_TOPC.restrictTop Y (RELAT_1.image f A)
  let g := RELAT_1.restrict f A
  have hgfun : FUNCT_1.isFunction g := FUNCT_1.restrict_isFunction hffun
  have hgdom : RELAT_1.dom g = A := by
    rw [RELAT_1.th61, hfdom, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 hA
  have hgrng : RELAT_1.rng g = RELAT_1.image f A := by
    apply TARSKI.extensionality; intro y
    rw [FUNCT_1.def3 hgfun.2]
    constructor
    · rintro ⟨x, hxdom, rfl⟩
      have hxA : x ∈ A := hgdom ▸ hxdom
      rw [FUNCT_1.th47 hffun.2 (hgdom.symm ▸ hxA)]
      exact RELAT_1.th110.mpr ⟨x, hfdom.symm ▸ hA x hxA,
        (FUNCT_1.th1 hffun.2).mpr ⟨hfdom.symm ▸ hA x hxA, rfl⟩, hxA⟩
    · intro hy
      rcases RELAT_1.th110.mp hy with ⟨x, _, hxy, hxA⟩
      refine ⟨x, hgdom.symm ▸ hxA, ?_⟩
      rw [FUNCT_1.th47 hffun.2 (hgdom.symm ▸ hxA)]
      exact ((FUNCT_1.th1 hffun.2).mp hxy).2
  have hgfn : FUNCT_2.isFunctionOf g XA.carrier YfA.carrier :=
    FUNCT_2.functionOf_of hgfun hgdom (by rw [hgrng]; exact TARSKI.subset_refl _)
  have hgcont : PRE_TOPC.isContinuous XA YfA g := by
    intro B hB hBcl
    have hSubY := PRE_TOPC.restrictTop_isSubSpace hImSub
    have hSubX := PRE_TOPC.restrictTop_isSubSpace hA
    rcases (PRE_TOPC.th13 hSubY hB).mp hBcl with ⟨C, hC, hCcl, hBeq⟩
    have hInvEq : RELAT_1.invimage g B = RELAT_1.invimage f C ∩ A := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4]
      constructor
      · intro hx
        rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, hyB⟩
        have hxy' := (RELAT_1.def11 f A x y).mp hxy
        have hyC : y ∈ C := ((XBOOLE_0.def4 C _ y).mp (hBeq ▸ hyB)).1
        have hyrf : y ∈ RELAT_1.rng f :=
          (FUNCT_1.def3 hffun.2).mpr ⟨x, ((FUNCT_1.th1 hffun.2).mp hxy'.2).1, ((FUNCT_1.th1 hffun.2).mp hxy'.2).2⟩
        exact ⟨RELAT_1.th131.mpr ⟨y, hyrf, hxy'.2, hyC⟩, hxy'.1⟩
      · rintro ⟨hxInv, hxA⟩
        rcases RELAT_1.th131.mp hxInv with ⟨y, _, hxy, hyC⟩
        have hxyg : TARSKI.pair x y ∈ g := (RELAT_1.def11 f A x y).mpr ⟨hxA, hxy⟩
        have hyIm : y ∈ RELAT_1.image f A :=
          RELAT_1.th110.mpr ⟨x, ((FUNCT_1.th1 hffun.2).mp hxy).1, hxy, hxA⟩
        have hyB : y ∈ B := hBeq.symm ▸ (XBOOLE_0.def4 C _ y).mpr ⟨hyC, hyIm⟩
        have hyrg : y ∈ RELAT_1.rng g :=
          (FUNCT_1.def3 hgfun.2).mpr ⟨x, ((FUNCT_1.th1 hgfun.2).mp hxyg).1, ((FUNCT_1.th1 hgfun.2).mp hxyg).2⟩
        exact RELAT_1.th131.mpr ⟨y, hyrg, hxyg, hyB⟩
    rw [hInvEq]
    have hInvCsub : RELAT_1.invimage f C ⊆ X.carrier := by
      intro x hx
      rcases RELAT_1.th131.mp hx with ⟨_, _, hxy, _⟩
      exact hfdom ▸ ((FUNCT_1.th1 hffun.2).mp hxy).1
    have hSubA : RELAT_1.invimage f C ∩ A ⊆ XA.carrier := fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
    exact (PRE_TOPC.th13 hSubX hSubA).mpr ⟨RELAT_1.invimage f C, hInvCsub, hcont C hC hCcl, rfl⟩
  have hgsurj : RELAT_1.image g XA.carrier = YfA.carrier := by
    change RELAT_1.image g A = RELAT_1.image f A
    rw [← hgdom, RELAT_1.th113, hgdom]
    exact hgrng
  exact CONNSP_1.th14 (PRE_TOPC.restrictTop_isTopSpace hX hA)
    (PRE_TOPC.restrictTop_isTopSpace hY hImSub) hgfn hgcont hgsurj hAc

/-- Mizar `TOPS_2:62`: homeomorphic preimage of a connected subset is connected. -/
theorem th62 {S T : TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f A : TarskiSet.{u}} (hhom : isHomeomorphism S T f)
    (hA : A ⊆ T.carrier) (hAc : CONNSP_1.isConnected T A) :
    CONNSP_1.isConnected S (RELAT_1.invimage f A) := by
  have hinv := th56 hhom
  rw [FUNCT_1.th85 (FUNCT_2.functionOf_isFunction hhom.1) hhom.2.2.2.1]
  exact th61 hT hS hSne hinv.1 hinv.2.2.2.2.1 hA hAc

/-- Mizar `TOPS_2:63`: if every two points of `GX` lie in the range of a continuous map from a connected space, then `GX` is connected. -/
theorem th63 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX)
    (hGXne : GX.carrier ≠ (∅ : TarskiSet.{u}))
    (h : ∀ x y, x ∈ GX.carrier → y ∈ GX.carrier →
      ∃ GY : TopStruct.{u}, PRE_TOPC.isTopSpace GY ∧ CONNSP_1.isConnectedSpace GY ∧
        ∃ f, FUNCT_2.isFunctionOf f GY.carrier GX.carrier ∧
          PRE_TOPC.isContinuous GY GX f ∧ x ∈ RELAT_1.rng f ∧ y ∈ RELAT_1.rng f) :
    CONNSP_1.isConnectedSpace GX := by
  apply CONNSP_1.th30 hGXne
  intro x y hx hy
  rcases h x y hx hy with ⟨GY, hGY, hGYc, f, hfn, hcont, hxrf, hyrf⟩
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hfdom : RELAT_1.dom f = GY.carrier := FUNCT_2.functionOf_dom_eq hfn hGXne
  have hImEq : RELAT_1.image f GY.carrier = RELAT_1.rng f := by
    rw [← hfdom, RELAT_1.th113]
  have hRsub : RELAT_1.rng f ⊆ GX.carrier := RELSET_1.relationOf_valued hfn.1.2
  have hRconn : CONNSP_1.isConnected GX (RELAT_1.rng f) := by
    rw [← hImEq]
    exact th61 hGY hGX hGXne hfn hcont (TARSKI.subset_refl GY.carrier) (CONNSP_1.th27.mpr hGYc)
  exact ⟨RELAT_1.rng f, hRsub, hRconn, hxrf, hyrf⟩

/-- Mizar `TOPS_2:64`: `F is open iff F c= the topology of X`. -/
theorem th64 {X : TopStruct.{u}} {F : TarskiSet.{u}} :
    isOpenFamily X F ↔ F ⊆ X.topology :=
  Iff.rfl

/-- Mizar `TOPS_2:65`: `F is closed iff F c= COMPLEMENT (the topology of X)`. -/
theorem th65 {X : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : STRUCT_0.isSubsetFamily F X.toOneSorted) :
    isClosedFamily X F ↔ F ⊆ SETFAM_1.complement X.carrier X.topology := by
  constructor
  · intro hFcl P hPF
    have hPsub : P ⊆ X.carrier := (ZFMISC_1.def1 X.carrier P).mp (hF P hPF)
    exact (SETFAM_1.def7 hPsub).mpr (hFcl P hPF)
  · intro hsub P hPF
    have hPsub : P ⊆ X.carrier := (ZFMISC_1.def1 X.carrier P).mp (hF P hPF)
    exact (SETFAM_1.def7 hPsub).mp (hsub P hPF)

end TOPS_2
