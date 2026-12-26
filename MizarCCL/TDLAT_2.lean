module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.FINSET_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.PCOMPS_1
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.TDLAT_1

/-!
# MizarCCL.TDLAT_2 — Complete Lattices of Topological Domains

Translation of Mizar MML article `TDLAT_2` (Zbigniew Karno, 1992).
Covers:
- `IntFam` (`Def1`) and `ClFam` (synonym for `PCOMPS_1.clf`)
- `isDomainsFamily` (`Def2`), `isClosedDomainsFamily` (`Def3`), `isOpenDomainsFamily` (`Def4`)
- All 110 non-canceled theorems (`th1`–`th16`, `th18`–`th111`; `Th17` is canceled in MML):
  closure/interior operations on subset families, condensed/closed-condensed/open-condensed families,
  and completeness + explicit supremum/infimum formulas for `DomainsLattice T`,
  `ClosedDomainsLattice T`, and `OpenDomainsLattice T`.
-/

@[expose] public section

namespace TDLAT_2

open TarskiSet PRE_TOPC TOPS_1

universe u

-- =========================================================================
-- Private helpers
-- =========================================================================

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h =>
    hne (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem union_empty_left (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∪ A = A :=
  TARSKI.extensionality fun x =>
    ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim (fun h0 => absurd h0 (not_mem_empty x)) id,
     fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inr h)⟩

private theorem inter_empty_right (A : TarskiSet.{u}) : A ∩ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun x =>
    ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).2, fun h => absurd h (not_mem_empty x)⟩

private theorem Cl_mono {T : TopStruct.{u}} {A B : TarskiSet.{u}} (h : A ⊆ B) :
    PRE_TOPC.Cl T A ⊆ PRE_TOPC.Cl T B :=
  PRE_TOPC.th19 h

private theorem Int_mono {T : TopStruct.{u}} {A B : TarskiSet.{u}} (h : A ⊆ B) :
    TOPS_1.Int T A ⊆ TOPS_1.Int T B :=
  TOPS_1.th19 h

private theorem Int_subset_carrier {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.Int T A ⊆ T.carrier := by
  intro x hx
  unfold TOPS_1.Int at hx
  exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1

private theorem Cl_subset_carrier {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.Cl T A ⊆ T.carrier :=
  PRE_TOPC.Cl_isSubset T A

private theorem union_sub_carrier {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    TARSKI.union F ⊆ T.carrier := by
  intro x hx
  rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
  exact (ZFMISC_1.def1 T.carrier A).mp (hF A hAF) x hxA

private theorem meet_sub_carrier {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    SETFAM_1.meet F ⊆ T.carrier := by
  intro x hx
  by_cases hne : F = (∅ : TarskiSet.{u})
  · rw [hne, SETFAM_1.def1_empty] at hx
    exact absurd hx (not_mem_empty x)
  · rcases exists_mem_of_ne_empty hne with ⟨A, hAF⟩
    have hxA := ((SETFAM_1.def1 hne).mp hx) A hAF
    exact (ZFMISC_1.def1 T.carrier A).mp (hF A hAF) x hxA

private theorem Cl_idemp {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}} :
    PRE_TOPC.Cl T (PRE_TOPC.Cl T A) = PRE_TOPC.Cl T A :=
  PRE_TOPC.Cl_idempotent

private theorem Int_idemp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}} :
    TOPS_1.Int T (TOPS_1.Int T A) = TOPS_1.Int T A :=
  (TOPS_1.th23 hT Int_subset_carrier).1 (TOPS_1.Int_isOpen hT A)

private theorem Int_Cl_Int_Cl {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}} :
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T A))) = TOPS_1.Int T (PRE_TOPC.Cl T A) := by
  apply subset_antisymm
  · exact TOPS_1.th19 (by
      have h1 : TOPS_1.Int T (PRE_TOPC.Cl T A) ⊆ PRE_TOPC.Cl T A :=
        TOPS_1.th16 Cl_subset_carrier
      have h2 := Cl_mono (T := T) h1
      rw [Cl_idemp hT] at h2
      exact h2)
  · have hopen : PRE_TOPC.isOpen T (TOPS_1.Int T (PRE_TOPC.Cl T A)) := TOPS_1.Int_isOpen hT _
    exact TOPS_1.th24 hT Int_subset_carrier hopen (PRE_TOPC.th18 Int_subset_carrier)

private theorem Cl_empty {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.Cl T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (PRE_TOPC.th22 XBOOLE_1.th2).1 (by
    unfold PRE_TOPC.isClosed PRE_TOPC.compl
    have heq : T.carrier \ (∅ : TarskiSet.{u}) = T.carrier :=
      TARSKI.extensionality fun x =>
        ⟨fun h => ((XBOOLE_0.sdiffSet_iff _ _ x).mp h).1,
         fun h => (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨h, not_mem_empty x⟩⟩
    change PRE_TOPC.isOpen T (T.carrier \ (∅ : TarskiSet.{u}))
    rw [heq]; exact hT.1)

private theorem Int_empty {T : TopStruct.{u}} :
    TOPS_1.Int T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  subset_antisymm (TOPS_1.th16 XBOOLE_1.th2) XBOOLE_1.th2

private theorem Cl_carrier {T : TopStruct.{u}} :
    PRE_TOPC.Cl T T.carrier = T.carrier :=
  subset_antisymm Cl_subset_carrier (PRE_TOPC.th18 (fun _ h => h))

private theorem Int_carrier {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.Int T T.carrier = T.carrier :=
  (TOPS_1.th23 hT (fun _ h => h)).1 hT.1

private theorem Cl_union_eq {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}} :
    PRE_TOPC.Cl T (A ∪ B) = PRE_TOPC.Cl T A ∪ PRE_TOPC.Cl T B :=
  PRE_TOPC.th20 hT

private theorem Int_inter_eq {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}} :
    TOPS_1.Int T (A ∩ B) = TOPS_1.Int T A ∩ TOPS_1.Int T B :=
  (TOPS_1.th17 hT).symm

-- =========================================================================
-- Section 1: Basic closure/interior inequalities (Th1–Th6)
-- =========================================================================

/-- Mizar `TDLAT_2:1`: `Int Cl Int A ⊆ Int Cl A ∧ Int Cl Int A ⊆ Cl Int A`. -/
theorem th1 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T A)) ⊆ TOPS_1.Int T (PRE_TOPC.Cl T A) ∧
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T A)) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T A) :=
  ⟨TOPS_1.th19 (PRE_TOPC.th19 (TOPS_1.th16 hA)), TOPS_1.th16 Cl_subset_carrier⟩

/-- Mizar `TDLAT_2:2`: `Cl Int A ⊆ Cl Int Cl A ∧ Int Cl A ⊆ Cl Int Cl A`. -/
theorem th2 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T A) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T A)) ∧
    TOPS_1.Int T (PRE_TOPC.Cl T A) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T A)) :=
  ⟨PRE_TOPC.th19 (TOPS_1.th19 (PRE_TOPC.th18 hA)), PRE_TOPC.th18 Int_subset_carrier⟩

/-- Mizar `TDLAT_2:3`: if `B` is closed and `Cl(Int(A ∩ B)) = A`, then `A ⊆ B`. -/
theorem th3 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hB : B ⊆ T.carrier) (hBcl : PRE_TOPC.isClosed T B)
    (heq : PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) = A) : A ⊆ B := by
  rw [← heq]
  have h1 : TOPS_1.Int T (A ∩ B) ⊆ B := fun x hx =>
    ((XBOOLE_0.def4 A B x).mp (TOPS_1.th16 (fun y hy => hB y ((XBOOLE_0.def4 A B y).mp hy).2) x hx)).2
  have h2 := Cl_mono (T := T) h1
  rwa [(PRE_TOPC.th22 hB).1 hBcl] at h2

/-- Mizar `TDLAT_2:4`: if `A` is open and `Int(Cl(A ∪ B)) = B`, then `A ⊆ B`. -/
theorem th4 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (hAop : PRE_TOPC.isOpen T A)
    (heq : TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) = B) : A ⊆ B := by
  rw [← heq]
  have h1 : A ⊆ PRE_TOPC.Cl T (A ∪ B) := fun x hx =>
    PRE_TOPC.th18 (fun y hy => ((XBOOLE_0.def3 A B y).mp hy).elim (hA y) (hB y)) x
      ((XBOOLE_0.def3 A B x).mpr (Or.inl hx))
  exact TOPS_1.th24 hT hA hAop h1

/-- Mizar `TDLAT_2:5`: `A ⊆ Cl Int A → A ∪ Int Cl A ⊆ Cl Int(A ∪ Int Cl A)`. -/
theorem th5 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ PRE_TOPC.Cl T (TOPS_1.Int T A)) :
    A ∪ TOPS_1.Int T (PRE_TOPC.Cl T A) ⊆
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∪ TOPS_1.Int T (PRE_TOPC.Cl T A))) := by
  intro x hx
  rcases (XBOOLE_0.def3 _ _ x).mp hx with hxA | hxIC
  · exact PRE_TOPC.th19 (TOPS_1.th19 XBOOLE_1.th7) x (hA x hxA)
  · have hsub : TOPS_1.Int T (PRE_TOPC.Cl T A) ⊆
        TOPS_1.Int T (A ∪ TOPS_1.Int T (PRE_TOPC.Cl T A)) := by
      have h1 := Int_mono (T := T) (B := TOPS_1.Int T (PRE_TOPC.Cl T A) ∪ A) XBOOLE_1.th7
      rw [Int_idemp hT] at h1
      intro y hy
      exact TOPS_1.th19 (fun z hz => ((XBOOLE_0.def3 _ _ z).mp hz).elim
        (fun h => (XBOOLE_0.def3 _ _ z).mpr (Or.inr h))
        (fun h => (XBOOLE_0.def3 _ _ z).mpr (Or.inl h))) y (h1 y hy)
    exact PRE_TOPC.th18 Int_subset_carrier x (hsub x hxIC)

/-- Mizar `TDLAT_2:6`: `Int Cl A ⊆ A → Int Cl(A ∩ Cl Int A) ⊆ A ∩ Cl Int A`. -/
theorem th6 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : TOPS_1.Int T (PRE_TOPC.Cl T A) ⊆ A) :
    TOPS_1.Int T (PRE_TOPC.Cl T (A ∩ PRE_TOPC.Cl T (TOPS_1.Int T A))) ⊆
      A ∩ PRE_TOPC.Cl T (TOPS_1.Int T A) := by
  intro x hx
  apply (XBOOLE_0.def4 _ _ x).mpr
  refine ⟨hA x (TOPS_1.th19 (PRE_TOPC.th19 XBOOLE_1.th17) x hx), ?_⟩
  have h1 : A ∩ PRE_TOPC.Cl T (TOPS_1.Int T A) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T A) :=
    fun y hy => ((XBOOLE_0.def4 _ _ y).mp hy).2
  have h2 := Cl_mono (T := T) h1
  rw [Cl_idemp hT] at h2
  exact h2 x (TOPS_1.th16 Cl_subset_carrier x hx)

-- =========================================================================
-- Section 2: Closure of a subset family (ClFam = PCOMPS_1.clf, Th7–Th15)
-- =========================================================================

/-- Mizar `TDLAT_2` notation: `Cl F` is a synonym for `PCOMPS_1.clf T F`. -/
noncomputable abbrev ClFam (T : TopStruct.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} := PCOMPS_1.clf T F

/-- Mizar `TDLAT_2:7`: `Cl F = {A ⊆ T | ∃ B ⊆ T, A = Cl B ∧ B ∈ F}`. -/
theorem th7 {T : TopStruct.{u}} (F : TarskiSet.{u}) :
    ClFam T F = AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = PRE_TOPC.Cl T B ∧ B ∈ F) := rfl

/-- Mizar `TDLAT_2:8`: `Cl F = Cl (Cl F)`. -/
theorem th8 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    ClFam T F = ClFam T (ClFam T F) := by
  apply TARSKI.extensionality; intro X
  rw [PCOMPS_1.mem_clf_iff, PCOMPS_1.mem_clf_iff]
  constructor
  · rintro ⟨B, hB, rfl, hBF⟩
    exact ⟨PRE_TOPC.Cl T B, Cl_subset_carrier, (Cl_idemp hT).symm,
      PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, hBF⟩⟩
  · rintro ⟨B, _, rfl, hBclf⟩
    rcases PCOMPS_1.mem_clf_iff.mp hBclf with ⟨R, hR, rfl, hRF⟩
    exact ⟨R, hR, Cl_idemp hT, hRF⟩

/-- Mizar `TDLAT_2:9`: `F = ∅ ↔ Cl F = ∅` (for a subset family `F`). -/
theorem th9 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    F = (∅ : TarskiSet.{u}) ↔ ClFam T F = (∅ : TarskiSet.{u}) := by
  constructor
  · rintro rfl; exact PCOMPS_1.th12
  · intro h
    apply Classical.byContradiction; intro hne
    rcases exists_mem_of_ne_empty hne with ⟨A, hAF⟩
    have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    have hmem : PRE_TOPC.Cl T A ∈ ClFam T F := PCOMPS_1.mem_clf_iff.mpr ⟨A, hAsub, rfl, hAF⟩
    rw [h] at hmem
    exact not_mem_empty _ hmem

/-- Mizar `TDLAT_2:10`: `Cl (F ∩ G) ⊆ Cl F ∩ Cl G`. -/
theorem th10 {T : TopStruct.{u}} {F G : TarskiSet.{u}} :
    ClFam T (F ∩ G) ⊆ ClFam T F ∩ ClFam T G := by
  intro X hX
  rcases PCOMPS_1.mem_clf_iff.mp hX with ⟨B, hB, rfl, hBFG⟩
  rcases (XBOOLE_0.def4 F G B).mp hBFG with ⟨hBF, hBG⟩
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, hBF⟩,
     PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, hBG⟩⟩

/-- Mizar `TDLAT_2:11`: `Cl F \ Cl G ⊆ Cl (F \ G)`. -/
theorem th11 {T : TopStruct.{u}} {F G : TarskiSet.{u}} :
    ClFam T F \ ClFam T G ⊆ ClFam T (F \ G) := by
  intro X hX
  rcases (XBOOLE_0.sdiffSet_iff _ _ X).mp hX with ⟨hXF, hXG⟩
  rcases PCOMPS_1.mem_clf_iff.mp hXF with ⟨B, hB, rfl, hBF⟩
  have hBG : B ∉ G := fun h => hXG (PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, h⟩)
  exact PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, (XBOOLE_0.sdiffSet_iff F G B).mpr ⟨hBF, hBG⟩⟩

/-- Mizar `TDLAT_2:12`: `A ∈ F → meet (Cl F) ⊆ Cl A ∧ Cl A ⊆ union (Cl F)`. -/
theorem th12 {T : TopStruct.{u}} {F A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAF : A ∈ F) :
    SETFAM_1.meet (ClFam T F) ⊆ PRE_TOPC.Cl T A ∧
    PRE_TOPC.Cl T A ⊆ TARSKI.union (ClFam T F) := by
  have hmem : PRE_TOPC.Cl T A ∈ ClFam T F := PCOMPS_1.mem_clf_iff.mpr ⟨A, hA, rfl, hAF⟩
  exact ⟨SETFAM_1.th3 hmem, fun x hx => (TARSKI.def4 _ x).mpr ⟨PRE_TOPC.Cl T A, hx, hmem⟩⟩

/-- Mizar `TDLAT_2:13`: `meet F ⊆ meet (Cl F)`. -/
theorem th13 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    SETFAM_1.meet F ⊆ SETFAM_1.meet (ClFam T F) := by
  by_cases hne : F = (∅ : TarskiSet.{u})
  · rw [(th9 hF).mp hne, hne]
  · have hclne : ClFam T F ≠ (∅ : TarskiSet.{u}) := fun h => hne ((th9 hF).mpr h)
    intro x hx
    apply (SETFAM_1.def1 hclne).mpr
    intro Y hY
    rcases PCOMPS_1.mem_clf_iff.mp hY with ⟨B, hB, rfl, hBF⟩
    exact PRE_TOPC.th18 hB x (((SETFAM_1.def1 hne).mp hx) B hBF)

/-- Mizar `TDLAT_2:14`: `Cl (meet F) ⊆ meet (Cl F)`. -/
theorem th14 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    PRE_TOPC.Cl T (SETFAM_1.meet F) ⊆ SETFAM_1.meet (ClFam T F) := by
  by_cases hne : F = (∅ : TarskiSet.{u})
  · rw [(th9 hF).mp hne, hne, SETFAM_1.def1_empty, Cl_empty hT]
  · have hclne : ClFam T F ≠ (∅ : TarskiSet.{u}) := fun h => hne ((th9 hF).mpr h)
    intro x hx
    apply (SETFAM_1.def1 hclne).mpr
    intro Y hY
    rcases PCOMPS_1.mem_clf_iff.mp hY with ⟨B, _, rfl, hBF⟩
    exact PRE_TOPC.th19 (SETFAM_1.th3 hBF) x hx

/-- Mizar `TDLAT_2:15`: `union (Cl F) ⊆ Cl (union F)`. -/
theorem th15 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (ClFam T F) ⊆ PRE_TOPC.Cl T (TARSKI.union F) := by
  intro x hx
  rcases (TARSKI.def4 _ x).mp hx with ⟨Y, hxY, hY⟩
  rcases PCOMPS_1.mem_clf_iff.mp hY with ⟨B, _, rfl, hBF⟩
  exact PRE_TOPC.th19 (fun y hy => (TARSKI.def4 F y).mpr ⟨B, hy, hBF⟩) x hxY

-- =========================================================================
-- Section 3: Interior of a subset family (Def1, Th16, Th18–Th30)
-- =========================================================================

/-- Mizar `TDLAT_2:def 1`: `Int F = {A ⊆ T | ∃ B ⊆ T, A = Int B ∧ B ∈ F}`. -/
noncomputable def IntFam (T : TopStruct.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun A => ∃ B, B ⊆ T.carrier ∧ A = TOPS_1.Int T B ∧ B ∈ F)

theorem IntFam_isSubsetFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) :
    SETFAM_1.isSubsetFamily (IntFam T F) T.carrier :=
  fun Z hZ => ((AXIOMS.sep_iff _ _ Z).mp hZ).1

theorem mem_IntFam_iff {T : TopStruct.{u}} {F Z : TarskiSet.{u}} :
    Z ∈ IntFam T F ↔ ∃ B, B ⊆ T.carrier ∧ Z = TOPS_1.Int T B ∧ B ∈ F := by
  unfold IntFam; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨B, hB, hZ, hBF⟩ => ⟨?_, B, hB, hZ, hBF⟩⟩
  rw [hZ]; exact (ZFMISC_1.def1 T.carrier _).mpr Int_subset_carrier

/-- Mizar `TDLAT_2:16`: set-builder form of `Int F`. -/
theorem th16 {T : TopStruct.{u}} (F : TarskiSet.{u}) :
    IntFam T F = AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = TOPS_1.Int T B ∧ B ∈ F) := rfl

-- Note: Mizar `TDLAT_2:17` is `canceled;` in MML.

/-- Mizar `TDLAT_2:18`: `Int F` is an open family. -/
theorem th18 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    TOPS_2.isOpenFamily T (IntFam T F) := by
  intro A hA
  rcases mem_IntFam_iff.mp hA with ⟨B, _, rfl, _⟩
  exact TOPS_1.Int_isOpen hT B

/-- Mizar `TDLAT_2:19`: `F = ∅ ↔ Int F = ∅` (for a subset family `F`). -/
theorem th19 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    F = (∅ : TarskiSet.{u}) ↔ IntFam T F = (∅ : TarskiSet.{u}) := by
  constructor
  · rintro rfl
    apply TARSKI.extensionality; intro Z
    constructor
    · intro hZ
      rcases mem_IntFam_iff.mp hZ with ⟨_, _, _, h⟩
      exact absurd h (not_mem_empty _)
    · intro h; exact absurd h (not_mem_empty _)
  · intro h
    apply Classical.byContradiction; intro hne
    rcases exists_mem_of_ne_empty hne with ⟨A, hAF⟩
    have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    have hmem : TOPS_1.Int T A ∈ IntFam T F := mem_IntFam_iff.mpr ⟨A, hAsub, rfl, hAF⟩
    rw [h] at hmem
    exact not_mem_empty _ hmem

/-- Mizar `TDLAT_2:20`: `Int {A} = {Int A}`. -/
theorem th20 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    IntFam T (TARSKI.singleton A) = TARSKI.singleton (TOPS_1.Int T A) := by
  apply TARSKI.extensionality; intro Z
  rw [mem_IntFam_iff, TARSKI.def1]
  constructor
  · rintro ⟨B, _, rfl, hB⟩
    rw [(TARSKI.def1 A B).mp hB]
  · rintro rfl
    exact ⟨A, hA, rfl, (TARSKI.def1 A A).mpr rfl⟩

/-- Mizar `TDLAT_2:21`: `F ⊆ G → Int F ⊆ Int G`. -/
theorem th21 {T : TopStruct.{u}} {F G : TarskiSet.{u}} (hFG : F ⊆ G) :
    IntFam T F ⊆ IntFam T G := by
  intro Z hZ
  rcases mem_IntFam_iff.mp hZ with ⟨B, hB, rfl, hBF⟩
  exact mem_IntFam_iff.mpr ⟨B, hB, rfl, hFG B hBF⟩

/-- Mizar `TDLAT_2:22`: `Int (F ∪ G) = Int F ∪ Int G`. -/
theorem th22 {T : TopStruct.{u}} {F G : TarskiSet.{u}} :
    IntFam T (F ∪ G) = IntFam T F ∪ IntFam T G := by
  apply TARSKI.extensionality; intro Z
  rw [mem_IntFam_iff, XBOOLE_0.def3, mem_IntFam_iff, mem_IntFam_iff]
  constructor
  · rintro ⟨B, hB, rfl, hBFG⟩
    rcases (XBOOLE_0.def3 F G B).mp hBFG with hBF | hBG
    · exact Or.inl ⟨B, hB, rfl, hBF⟩
    · exact Or.inr ⟨B, hB, rfl, hBG⟩
  · rintro (⟨B, hB, rfl, hBF⟩ | ⟨B, hB, rfl, hBG⟩)
    · exact ⟨B, hB, rfl, (XBOOLE_0.def3 F G B).mpr (Or.inl hBF)⟩
    · exact ⟨B, hB, rfl, (XBOOLE_0.def3 F G B).mpr (Or.inr hBG)⟩

/-- Mizar `TDLAT_2:23`: `Int (F ∩ G) ⊆ Int F ∩ Int G`. -/
theorem th23 {T : TopStruct.{u}} {F G : TarskiSet.{u}} :
    IntFam T (F ∩ G) ⊆ IntFam T F ∩ IntFam T G := by
  intro Z hZ
  rcases mem_IntFam_iff.mp hZ with ⟨B, hB, rfl, hBFG⟩
  rcases (XBOOLE_0.def4 F G B).mp hBFG with ⟨hBF, hBG⟩
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨mem_IntFam_iff.mpr ⟨B, hB, rfl, hBF⟩, mem_IntFam_iff.mpr ⟨B, hB, rfl, hBG⟩⟩

/-- Mizar `TDLAT_2:24`: `Int F \ Int G ⊆ Int (F \ G)`. -/
theorem th24 {T : TopStruct.{u}} {F G : TarskiSet.{u}} :
    IntFam T F \ IntFam T G ⊆ IntFam T (F \ G) := by
  intro Z hZ
  rcases (XBOOLE_0.sdiffSet_iff _ _ Z).mp hZ with ⟨hZF, hZG⟩
  rcases mem_IntFam_iff.mp hZF with ⟨B, hB, rfl, hBF⟩
  have hBG : B ∉ G := fun h => hZG (mem_IntFam_iff.mpr ⟨B, hB, rfl, h⟩)
  exact mem_IntFam_iff.mpr ⟨B, hB, rfl, (XBOOLE_0.sdiffSet_iff F G B).mpr ⟨hBF, hBG⟩⟩

/-- Mizar `TDLAT_2:25`: `A ∈ F → Int A ⊆ union (Int F) ∧ meet (Int F) ⊆ Int A`. -/
theorem th25 {T : TopStruct.{u}} {F A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAF : A ∈ F) :
    TOPS_1.Int T A ⊆ TARSKI.union (IntFam T F) ∧
    SETFAM_1.meet (IntFam T F) ⊆ TOPS_1.Int T A := by
  have hmem : TOPS_1.Int T A ∈ IntFam T F := mem_IntFam_iff.mpr ⟨A, hA, rfl, hAF⟩
  exact ⟨fun x hx => (TARSKI.def4 _ x).mpr ⟨TOPS_1.Int T A, hx, hmem⟩, SETFAM_1.th3 hmem⟩

/-- Mizar `TDLAT_2:26`: `union (Int F) ⊆ union F`. -/
theorem th26 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T F) ⊆ TARSKI.union F := by
  intro x hx
  rcases (TARSKI.def4 _ x).mp hx with ⟨Y, hxY, hY⟩
  rcases mem_IntFam_iff.mp hY with ⟨B, hB, rfl, hBF⟩
  exact (TARSKI.def4 F x).mpr ⟨B, TOPS_1.th16 hB x hxY, hBF⟩

/-- Mizar `TDLAT_2:27`: `meet (Int F) ⊆ meet F`. -/
theorem th27 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    SETFAM_1.meet (IntFam T F) ⊆ SETFAM_1.meet F := by
  by_cases hne : F = (∅ : TarskiSet.{u})
  · rw [(th19 hF).mp hne, hne]
  · have hine : IntFam T F ≠ (∅ : TarskiSet.{u}) := fun h => hne ((th19 hF).mpr h)
    intro x hx
    apply (SETFAM_1.def1 hne).mpr
    intro B hBF
    have hB : B ⊆ T.carrier := (ZFMISC_1.def1 T.carrier B).mp (hF B hBF)
    have hmem : TOPS_1.Int T B ∈ IntFam T F := mem_IntFam_iff.mpr ⟨B, hB, rfl, hBF⟩
    exact TOPS_1.th16 hB x (((SETFAM_1.def1 hine).mp hx) _ hmem)

/-- Mizar `TDLAT_2:28`: `union (Int F) ⊆ Int (union F)`. -/
theorem th28 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T F) ⊆ TOPS_1.Int T (TARSKI.union F) := by
  intro x hx
  rcases (TARSKI.def4 _ x).mp hx with ⟨Y, hxY, hY⟩
  rcases mem_IntFam_iff.mp hY with ⟨B, _, rfl, hBF⟩
  exact TOPS_1.th19 (fun y hy => (TARSKI.def4 F y).mpr ⟨B, hy, hBF⟩) x hxY

/-- Mizar `TDLAT_2:29`: `Int (meet F) ⊆ meet (Int F)`. -/
theorem th29 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    TOPS_1.Int T (SETFAM_1.meet F) ⊆ SETFAM_1.meet (IntFam T F) := by
  by_cases hne : F = (∅ : TarskiSet.{u})
  · rw [(th19 hF).mp hne, hne, SETFAM_1.def1_empty, Int_empty]
  · have hine : IntFam T F ≠ (∅ : TarskiSet.{u}) := fun h => hne ((th19 hF).mpr h)
    intro x hx
    apply (SETFAM_1.def1 hine).mpr
    intro Y hY
    rcases mem_IntFam_iff.mp hY with ⟨B, _, rfl, hBF⟩
    exact TOPS_1.th19 (SETFAM_1.th3 hBF) x hx

/-- Mizar `TDLAT_2:30`: for a finite subset family `F`, `Int (meet F) = meet (Int F)`. -/
theorem th30 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hfin : FINSET_1.isFinite F) :
    TOPS_1.Int T (SETFAM_1.meet F) = SETFAM_1.meet (IntFam T F) := by
  apply FINSET_1.sch_Finite (fun G => G ⊆ F → TOPS_1.Int T (SETFAM_1.meet G) = SETFAM_1.meet (IntFam T G)) hfin
  · intro _
    have h0 : SETFAM_1.isSubsetFamily (∅ : TarskiSet.{u}) T.carrier := XBOOLE_1.th2
    rw [SETFAM_1.def1_empty, Int_empty, (th19 h0).mp rfl, SETFAM_1.def1_empty]
  · intro A B hAF hBF ih hsub
    have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    have hBfam : SETFAM_1.isSubsetFamily B T.carrier := fun Y hY => hF Y (hBF Y hY)
    by_cases hBe : B = (∅ : TarskiSet.{u})
    · rw [hBe, union_empty_left, th20 hA]
      have hms1 : SETFAM_1.meet (TARSKI.singleton A) = A := by
        apply TARSKI.extensionality; intro x
        rw [SETFAM_1.def1 ((fun h => not_mem_empty A (h ▸ (TARSKI.def1 A A).mpr rfl)))]
        exact ⟨fun h => h A ((TARSKI.def1 A A).mpr rfl),
               fun hx Y hY => ((TARSKI.def1 A Y).mp hY) ▸ hx⟩
      have hms2 : SETFAM_1.meet (TARSKI.singleton (TOPS_1.Int T A)) = TOPS_1.Int T A := by
        apply TARSKI.extensionality; intro x
        rw [SETFAM_1.def1 ((fun h => not_mem_empty (TOPS_1.Int T A) (h ▸ (TARSKI.def1 _ _).mpr rfl)))]
        exact ⟨fun h => h _ ((TARSKI.def1 _ _).mpr rfl),
               fun hx Y hY => ((TARSKI.def1 _ Y).mp hY) ▸ hx⟩
      rw [hms1, hms2]
    · have hBine : IntFam T B ≠ (∅ : TarskiSet.{u}) := fun h => hBe ((th19 hBfam).mpr h)
      have hms1 : SETFAM_1.meet (B ∪ TARSKI.singleton A) = SETFAM_1.meet B ∩ A := by
        apply TARSKI.extensionality; intro x
        have hne1 : B ∪ TARSKI.singleton A ≠ (∅ : TarskiSet.{u}) := fun h =>
          not_mem_empty A (h ▸ (XBOOLE_0.def3 B _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))
        rw [SETFAM_1.def1 hne1, XBOOLE_0.def4, SETFAM_1.def1 hBe]
        constructor
        · intro h
          exact ⟨fun Y hY => h Y ((XBOOLE_0.def3 _ _ Y).mpr (Or.inl hY)),
                 h A ((XBOOLE_0.def3 _ _ A).mpr (Or.inr ((TARSKI.def1 A A).mpr rfl)))⟩
        · rintro ⟨h1, h2⟩ Y hY
          rcases (XBOOLE_0.def3 _ _ Y).mp hY with hYB | hYA
          · exact h1 Y hYB
          · exact ((TARSKI.def1 A Y).mp hYA) ▸ h2
      have hms2 : SETFAM_1.meet (IntFam T (B ∪ TARSKI.singleton A)) =
          SETFAM_1.meet (IntFam T B) ∩ TOPS_1.Int T A := by
        rw [th22, th20 hA]
        apply TARSKI.extensionality; intro x
        have hne2 : IntFam T B ∪ TARSKI.singleton (TOPS_1.Int T A) ≠ (∅ : TarskiSet.{u}) := fun h =>
          not_mem_empty (TOPS_1.Int T A)
            (h ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
        rw [SETFAM_1.def1 hne2, XBOOLE_0.def4, SETFAM_1.def1 hBine]
        constructor
        · intro h
          exact ⟨fun Y hY => h Y ((XBOOLE_0.def3 _ _ Y).mpr (Or.inl hY)),
                 h _ ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))⟩
        · rintro ⟨h1, h2⟩ Y hY
          rcases (XBOOLE_0.def3 _ _ Y).mp hY with hYB | hYA
          · exact h1 Y hYB
          · exact ((TARSKI.def1 _ Y).mp hYA) ▸ h2
      rw [hms1, hms2, Int_inter_eq hT, ih hBF]
  · exact fun _ h => h

-- =========================================================================
-- Section 4: Iterated Cl/Int on subset families (Th31–Th58)
-- =========================================================================

/-- Mizar `TDLAT_2:31`: `Cl (Int F) = {A ⊆ T | ∃ B ⊆ T, A = Cl Int B ∧ B ∈ F}`. -/
theorem th31 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    ClFam T (IntFam T F) = AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = PRE_TOPC.Cl T (TOPS_1.Int T B) ∧ B ∈ F) := by
  apply TARSKI.extensionality; intro A
  rw [PCOMPS_1.mem_clf_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨C, _, rfl, hC⟩
    rcases mem_IntFam_iff.mp hC with ⟨B, hB, rfl, hBF⟩
    exact ⟨(ZFMISC_1.def1 T.carrier _).mpr Cl_subset_carrier, B, hB, rfl, hBF⟩
  · rintro ⟨_, B, hB, rfl, hBF⟩
    exact ⟨TOPS_1.Int T B, Int_subset_carrier, rfl, mem_IntFam_iff.mpr ⟨B, hB, rfl, hBF⟩⟩

/-- Mizar `TDLAT_2:32`: `Int (Cl F) = {A ⊆ T | ∃ B ⊆ T, A = Int Cl B ∧ B ∈ F}`. -/
theorem th32 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    IntFam T (ClFam T F) = AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = TOPS_1.Int T (PRE_TOPC.Cl T B) ∧ B ∈ F) := by
  apply TARSKI.extensionality; intro A
  rw [mem_IntFam_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨C, _, rfl, hC⟩
    rcases PCOMPS_1.mem_clf_iff.mp hC with ⟨B, hB, rfl, hBF⟩
    exact ⟨(ZFMISC_1.def1 T.carrier _).mpr Int_subset_carrier, B, hB, rfl, hBF⟩
  · rintro ⟨_, B, hB, rfl, hBF⟩
    exact ⟨PRE_TOPC.Cl T B, Cl_subset_carrier, rfl, PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, hBF⟩⟩

/-- Mizar `TDLAT_2:33`: `Cl Int Cl F = {A ⊆ T | ∃ B ⊆ T, A = Cl Int Cl B ∧ B ∈ F}`. -/
theorem th33 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    ClFam T (IntFam T (ClFam T F)) = AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T B)) ∧ B ∈ F) := by
  apply TARSKI.extensionality; intro A
  rw [PCOMPS_1.mem_clf_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨C, _, rfl, hC⟩
    rw [th32] at hC
    rcases ((AXIOMS.sep_iff _ _ C).mp hC).2 with ⟨B, hB, rfl, hBF⟩
    exact ⟨(ZFMISC_1.def1 T.carrier _).mpr Cl_subset_carrier, B, hB, rfl, hBF⟩
  · rintro ⟨_, B, hB, rfl, hBF⟩
    refine ⟨TOPS_1.Int T (PRE_TOPC.Cl T B), Int_subset_carrier, rfl, ?_⟩
    rw [th32]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr Int_subset_carrier, B, hB, rfl, hBF⟩

/-- Mizar `TDLAT_2:34`: `Int Cl Int F = {A ⊆ T | ∃ B ⊆ T, A = Int Cl Int B ∧ B ∈ F}`. -/
theorem th34 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    IntFam T (ClFam T (IntFam T F)) = AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T B)) ∧ B ∈ F) := by
  apply TARSKI.extensionality; intro A
  rw [mem_IntFam_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨C, _, rfl, hC⟩
    rw [th31] at hC
    rcases ((AXIOMS.sep_iff _ _ C).mp hC).2 with ⟨B, hB, rfl, hBF⟩
    exact ⟨(ZFMISC_1.def1 T.carrier _).mpr Int_subset_carrier, B, hB, rfl, hBF⟩
  · rintro ⟨_, B, hB, rfl, hBF⟩
    refine ⟨PRE_TOPC.Cl T (TOPS_1.Int T B), Cl_subset_carrier, rfl, ?_⟩
    rw [th31]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr Cl_subset_carrier, B, hB, rfl, hBF⟩

/-- Mizar `TDLAT_2:35`: `Cl Int Cl Int F = Cl Int F`. -/
theorem th35 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    ClFam T (IntFam T (ClFam T (IntFam T F))) = ClFam T (IntFam T F) := by
  apply TARSKI.extensionality; intro A
  rw [th33, th31, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hAb, C, _, rfl, hC⟩
    rcases mem_IntFam_iff.mp hC with ⟨B, hB, rfl, hBF⟩
    exact ⟨hAb, B, hB, (TOPS_1.th26 hT).symm, hBF⟩
  · rintro ⟨hAb, B, hB, rfl, hBF⟩
    exact ⟨hAb, TOPS_1.Int T B, Int_subset_carrier, TOPS_1.th26 hT,
      mem_IntFam_iff.mpr ⟨B, hB, rfl, hBF⟩⟩

/-- Mizar `TDLAT_2:36`: `Int Cl Int Cl F = Int Cl F`. -/
theorem th36 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    IntFam T (ClFam T (IntFam T (ClFam T F))) = IntFam T (ClFam T F) := by
  apply TARSKI.extensionality; intro A
  rw [th34, th32, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hAb, C, _, rfl, hC⟩
    rcases PCOMPS_1.mem_clf_iff.mp hC with ⟨B, hB, rfl, hBF⟩
    exact ⟨hAb, B, hB, Int_Cl_Int_Cl hT, hBF⟩
  · rintro ⟨hAb, B, hB, rfl, hBF⟩
    exact ⟨hAb, PRE_TOPC.Cl T B, Cl_subset_carrier, (Int_Cl_Int_Cl hT).symm,
      PCOMPS_1.mem_clf_iff.mpr ⟨B, hB, rfl, hBF⟩⟩

private theorem union_img_mono {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (op1 op2 : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ B, B ⊆ T.carrier → op1 B ⊆ op2 B)
    (hsub2 : ∀ B, B ⊆ T.carrier → op2 B ⊆ T.carrier) :
    TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = op1 B ∧ B ∈ F)) ⊆
    TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = op2 B ∧ B ∈ F)) := by
  intro x hx
  rcases (TARSKI.def4 _ x).mp hx with ⟨Y, hxY, hY⟩
  rcases ((AXIOMS.sep_iff _ _ Y).mp hY).2 with ⟨B, hB, rfl, hBF⟩
  exact (TARSKI.def4 _ x).mpr ⟨op2 B, h1 B hB x hxY,
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr (hsub2 B hB), B, hB, rfl, hBF⟩⟩

private theorem meet_img_mono {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (op1 op2 : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ B, B ⊆ T.carrier → op1 B ⊆ op2 B)
    (hsub1 : ∀ B, B ⊆ T.carrier → op1 B ⊆ T.carrier)
    (hsub2 : ∀ B, B ⊆ T.carrier → op2 B ⊆ T.carrier) :
    SETFAM_1.meet (AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = op1 B ∧ B ∈ F)) ⊆
    SETFAM_1.meet (AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun A => ∃ B, B ⊆ T.carrier ∧ A = op2 B ∧ B ∈ F)) := by
  let S1 := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => ∃ B, B ⊆ T.carrier ∧ A = op1 B ∧ B ∈ F)
  let S2 := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => ∃ B, B ⊆ T.carrier ∧ A = op2 B ∧ B ∈ F)
  change SETFAM_1.meet S1 ⊆ SETFAM_1.meet S2
  by_cases h1e : S1 = (∅ : TarskiSet.{u})
  · rw [h1e, SETFAM_1.def1_empty]; exact XBOOLE_1.th2
  · have h2ne : S2 ≠ (∅ : TarskiSet.{u}) := by
      intro h2e
      rcases exists_mem_of_ne_empty h1e with ⟨Y, hY⟩
      rcases ((AXIOMS.sep_iff _ _ Y).mp hY).2 with ⟨B, hB, _, hBF⟩
      have hm : op2 B ∈ S2 :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr (hsub2 B hB), B, hB, rfl, hBF⟩
      rw [h2e] at hm
      exact not_mem_empty _ hm
    intro x hx
    apply (SETFAM_1.def1 h2ne).mpr
    intro Y hY
    rcases ((AXIOMS.sep_iff _ _ Y).mp hY).2 with ⟨B, hB, rfl, hBF⟩
    have hm1 : op1 B ∈ S1 :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr (hsub1 B hB), B, hB, rfl, hBF⟩
    exact h1 B hB x (((SETFAM_1.def1 h1e).mp hx) _ hm1)

/-- Mizar `TDLAT_2:37`: `union (Int Cl F) ⊆ union (Cl Int Cl F)`. -/
theorem th37 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T (ClFam T F)) ⊆ TARSKI.union (ClFam T (IntFam T (ClFam T F))) := by
  rw [th33, th32]
  exact union_img_mono _ _ (fun _ hB => (th2 hB).2) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:38`: `meet (Int Cl F) ⊆ meet (Cl Int Cl F)`. -/
theorem th38 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    SETFAM_1.meet (IntFam T (ClFam T F)) ⊆ SETFAM_1.meet (ClFam T (IntFam T (ClFam T F))) := by
  rw [th33, th32]
  exact meet_img_mono _ _ (fun _ hB => (th2 hB).2) (fun _ _ => Int_subset_carrier) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:39`: `union (Cl Int F) ⊆ union (Cl Int Cl F)`. -/
theorem th39 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (ClFam T (IntFam T F)) ⊆ TARSKI.union (ClFam T (IntFam T (ClFam T F))) := by
  rw [th31, th33]
  exact union_img_mono _ _ (fun _ hB => (th2 hB).1) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:40`: `meet (Cl Int F) ⊆ meet (Cl Int Cl F)`. -/
theorem th40 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    SETFAM_1.meet (ClFam T (IntFam T F)) ⊆ SETFAM_1.meet (ClFam T (IntFam T (ClFam T F))) := by
  rw [th31, th33]
  exact meet_img_mono _ _ (fun _ hB => (th2 hB).1) (fun _ _ => Cl_subset_carrier) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:41`: `union (Int Cl Int F) ⊆ union (Int Cl F)`. -/
theorem th41 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T (ClFam T (IntFam T F))) ⊆ TARSKI.union (IntFam T (ClFam T F)) := by
  rw [th34, th32]
  exact union_img_mono _ _ (fun _ hB => (th1 hB).1) (fun _ _ => Int_subset_carrier)

/-- Mizar `TDLAT_2:42`: `meet (Int Cl Int F) ⊆ meet (Int Cl F)`. -/
theorem th42 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    SETFAM_1.meet (IntFam T (ClFam T (IntFam T F))) ⊆ SETFAM_1.meet (IntFam T (ClFam T F)) := by
  rw [th34, th32]
  exact meet_img_mono _ _ (fun _ hB => (th1 hB).1) (fun _ _ => Int_subset_carrier) (fun _ _ => Int_subset_carrier)

/-- Mizar `TDLAT_2:43`: `union (Int Cl Int F) ⊆ union (Cl Int F)`. -/
theorem th43 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T (ClFam T (IntFam T F))) ⊆ TARSKI.union (ClFam T (IntFam T F)) := by
  rw [th34, th31]
  exact union_img_mono _ _ (fun _ hB => (th1 hB).2) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:44`: `meet (Int Cl Int F) ⊆ meet (Cl Int F)`. -/
theorem th44 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    SETFAM_1.meet (IntFam T (ClFam T (IntFam T F))) ⊆ SETFAM_1.meet (ClFam T (IntFam T F)) := by
  rw [th34, th31]
  exact meet_img_mono _ _ (fun _ hB => (th1 hB).2) (fun _ _ => Int_subset_carrier) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:45`: `union (Cl Int Cl F) ⊆ union (Cl F)`. -/
theorem th45 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    TARSKI.union (ClFam T (IntFam T (ClFam T F))) ⊆ TARSKI.union (ClFam T F) := by
  rw [th33, th7]
  exact union_img_mono _ _ (fun B _ => by
    have h1 := Cl_mono (T := T) (TOPS_1.th16 (T := PRE_TOPC.Cl T B) Cl_subset_carrier)
    rwa [Cl_idemp hT] at h1) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:46`: `meet (Cl Int Cl F) ⊆ meet (Cl F)`. -/
theorem th46 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    SETFAM_1.meet (ClFam T (IntFam T (ClFam T F))) ⊆ SETFAM_1.meet (ClFam T F) := by
  rw [th33, th7]
  exact meet_img_mono _ _ (fun B _ => by
    have h1 := Cl_mono (T := T) (TOPS_1.th16 (T := PRE_TOPC.Cl T B) Cl_subset_carrier)
    rwa [Cl_idemp hT] at h1) (fun _ _ => Cl_subset_carrier) (fun _ _ => Cl_subset_carrier)

/-- Mizar `TDLAT_2:47`: `union (Int F) ⊆ union (Int Cl Int F)`. -/
theorem th47 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T F) ⊆ TARSKI.union (IntFam T (ClFam T (IntFam T F))) := by
  rw [th34, th16]
  exact union_img_mono _ _ (fun B _ =>
    TOPS_1.th24 hT Int_subset_carrier (TOPS_1.Int_isOpen hT B) (PRE_TOPC.th18 Int_subset_carrier))
    (fun _ _ => Int_subset_carrier)

/-- Mizar `TDLAT_2:48`: `meet (Int F) ⊆ meet (Int Cl Int F)`. -/
theorem th48 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}} :
    SETFAM_1.meet (IntFam T F) ⊆ SETFAM_1.meet (IntFam T (ClFam T (IntFam T F))) := by
  rw [th34, th16]
  exact meet_img_mono _ _ (fun B _ =>
    TOPS_1.th24 hT Int_subset_carrier (TOPS_1.Int_isOpen hT B) (PRE_TOPC.th18 Int_subset_carrier))
    (fun _ _ => Int_subset_carrier) (fun _ _ => Int_subset_carrier)

/-- Mizar `TDLAT_2:49`: `union (Cl Int F) ⊆ Cl Int (union F)`. -/
theorem th49 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (ClFam T (IntFam T F)) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (TARSKI.union F)) :=
  fun x hx => PRE_TOPC.th19 th28 x (th15 x hx)

/-- Mizar `TDLAT_2:50`: `Cl Int (meet F) ⊆ meet (Cl Int F)`. -/
theorem th50 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F)) ⊆ SETFAM_1.meet (ClFam T (IntFam T F)) :=
  fun x hx => th14 hT (IntFam_isSubsetFamily T F) x (PRE_TOPC.th19 (th29 hT hF) x hx)

/-- Mizar `TDLAT_2:51`: `union (Int Cl F) ⊆ Int Cl (union F)`. -/
theorem th51 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T (ClFam T F)) ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) :=
  fun x hx => TOPS_1.th19 th15 x (th28 x hx)

/-- Mizar `TDLAT_2:52`: `Int Cl (meet F) ⊆ meet (Int Cl F)`. -/
theorem th52 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T (SETFAM_1.meet F)) ⊆ SETFAM_1.meet (IntFam T (ClFam T F)) :=
  fun x hx => th29 hT (PCOMPS_1.clf_isSubsetFamily T F) x (TOPS_1.th19 (th14 hT hF) x hx)

/-- Mizar `TDLAT_2:53`: `union (Cl Int Cl F) ⊆ Cl Int Cl (union F)`. -/
theorem th53 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (ClFam T (IntFam T (ClFam T F))) ⊆
      PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) :=
  fun x hx => PRE_TOPC.th19 th51 x (th15 x hx)

/-- Mizar `TDLAT_2:54`: `Cl Int Cl (meet F) ⊆ meet (Cl Int Cl F)`. -/
theorem th54 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (SETFAM_1.meet F))) ⊆
      SETFAM_1.meet (ClFam T (IntFam T (ClFam T F))) :=
  fun x hx => th14 hT (IntFam_isSubsetFamily T (ClFam T F)) x (PRE_TOPC.th19 (th52 hT hF) x hx)

/-- Mizar `TDLAT_2:55`: `union (Int Cl Int F) ⊆ Int Cl Int (union F)`. -/
theorem th55 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    TARSKI.union (IntFam T (ClFam T (IntFam T F))) ⊆
      TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (TARSKI.union F))) :=
  fun x hx => TOPS_1.th19 th49 x (th28 x hx)

/-- Mizar `TDLAT_2:56`: `Int Cl Int (meet F) ⊆ meet (Int Cl Int F)`. -/
theorem th56 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) ⊆
      SETFAM_1.meet (IntFam T (ClFam T (IntFam T F))) :=
  fun x hx => th29 hT (PCOMPS_1.clf_isSubsetFamily T (IntFam T F)) x (TOPS_1.th19 (th50 hT hF) x hx)

/-- Mizar `TDLAT_2:57`: if every `A ∈ F` satisfies `A ⊆ Cl Int A`, then
`union F ⊆ Cl Int (union F)` and `Cl (union F) = Cl Int Cl (union F)`. -/
theorem th57 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier)
    (hcond : ∀ A, A ⊆ T.carrier → A ∈ F → A ⊆ PRE_TOPC.Cl T (TOPS_1.Int T A)) :
    TARSKI.union F ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (TARSKI.union F)) ∧
    PRE_TOPC.Cl T (TARSKI.union F) = PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) := by
  have h1 : TARSKI.union F ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (TARSKI.union F)) := by
    intro x hx
    rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
    have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    have hmem : PRE_TOPC.Cl T (TOPS_1.Int T A) ∈ ClFam T (IntFam T F) := by
      rw [th31]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr Cl_subset_carrier, A, hA, rfl, hAF⟩
    exact th49 x ((TARSKI.def4 _ x).mpr ⟨_, hcond A hA hAF x hxA, hmem⟩)
  refine ⟨h1, subset_antisymm ?_ ?_⟩
  · have h2 := Cl_mono (T := T) h1
    rw [Cl_idemp hT] at h2
    exact fun x hx => (th2 (union_sub_carrier hF)).1 x (h2 x hx)
  · have h3 := Cl_mono (T := T) (TOPS_1.th16 (T := PRE_TOPC.Cl T (TARSKI.union F)) Cl_subset_carrier)
    rwa [Cl_idemp hT] at h3

/-- Mizar `TDLAT_2:58`: if every `A ∈ F` satisfies `Int Cl A ⊆ A`, then
`Int Cl (meet F) ⊆ meet F` and `Int Cl Int (meet F) = Int (meet F)`. -/
theorem th58 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier)
    (hcond : ∀ A, A ⊆ T.carrier → A ∈ F → TOPS_1.Int T (PRE_TOPC.Cl T A) ⊆ A) :
    TOPS_1.Int T (PRE_TOPC.Cl T (SETFAM_1.meet F)) ⊆ SETFAM_1.meet F ∧
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) = TOPS_1.Int T (SETFAM_1.meet F) := by
  have h1 : TOPS_1.Int T (PRE_TOPC.Cl T (SETFAM_1.meet F)) ⊆ SETFAM_1.meet F := by
    by_cases hne : F = (∅ : TarskiSet.{u})
    · rw [hne, SETFAM_1.def1_empty, Cl_empty hT, Int_empty]
    · intro x hx
      apply (SETFAM_1.def1 hne).mpr
      intro A hAF
      have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
      have hmem : TOPS_1.Int T (PRE_TOPC.Cl T A) ∈ IntFam T (ClFam T F) := by
        rw [th32]
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 T.carrier _).mpr Int_subset_carrier, A, hA, rfl, hAF⟩
      exact hcond A hA hAF x (SETFAM_1.th3 hmem x (th52 hT hF x hx))
  refine ⟨h1, subset_antisymm ?_ ?_⟩
  · have h2 := Int_mono (T := T) h1
    rw [Int_idemp hT] at h2
    exact fun x hx => h2 x ((th1 (meet_sub_carrier hF)).1 x hx)
  · exact TOPS_1.th24 hT Int_subset_carrier (TOPS_1.Int_isOpen hT _) (PRE_TOPC.th18 Int_subset_carrier)



-- =========================================================================
-- Section 5: Condensed, closed-condensed, and open-condensed characterizations (Th59–Th64)
-- =========================================================================

/-- Mizar `TDLAT_2:59`: for condensed `B`, `Int(Cl(A ∪ B)) ∪ (A ∪ B) = B ↔ A ⊆ B`. -/
theorem th59 {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hBcond : TOPS_1.isCondensed T B) :
    TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B) = B ↔ A ⊆ B := by
  constructor
  · intro h x hxA
    rw [← h]
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 A B x).mpr (Or.inl hxA)))
  · intro hAB
    have hun : A ∪ B = B := XBOOLE_1.th12 hAB
    rw [hun]
    exact XBOOLE_1.th12 hBcond.1

/-- Mizar `TDLAT_2:60`: for condensed `A`, `Cl(Int(A ∩ B)) ∩ (A ∩ B) = A ↔ A ⊆ B`. -/
theorem th60 {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hAcond : TOPS_1.isCondensed T A) :
    PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B) = A ↔ A ⊆ B := by
  constructor
  · intro h x hxA
    rw [← h] at hxA
    exact ((XBOOLE_0.def4 A B x).mp ((XBOOLE_0.def4 _ _ x).mp hxA).2).2
  · intro hAB
    have hin : A ∩ B = A := XBOOLE_1.th28 hAB
    rw [hin]
    apply subset_antisymm
    · exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
    · exact fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hAcond.2 x hx, hx⟩

/-- Mizar `TDLAT_2:61`: for closed-condensed `A, B`, `Int A ⊆ Int B ↔ A ⊆ B`. -/
theorem th61 {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hAcc : TOPS_1.isClosedCondensed T A) (hBcc : TOPS_1.isClosedCondensed T B) :
    TOPS_1.Int T A ⊆ TOPS_1.Int T B ↔ A ⊆ B := by
  constructor
  · intro h
    have h1 := Cl_mono (T := T) h
    rwa [← hAcc, ← hBcc] at h1
  · exact TOPS_1.th19

/-- Mizar `TDLAT_2:62`: for open-condensed `A, B`, `Cl A ⊆ Cl B ↔ A ⊆ B`. -/
theorem th62 {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hAoc : TOPS_1.isOpenCondensed T A) (hBoc : TOPS_1.isOpenCondensed T B) :
    PRE_TOPC.Cl T A ⊆ PRE_TOPC.Cl T B ↔ A ⊆ B := by
  constructor
  · intro h
    have h1 := Int_mono (T := T) h
    rwa [← hAoc, ← hBoc] at h1
  · exact PRE_TOPC.th19

/-- Mizar `TDLAT_2:63`: for closed-condensed `A`, `A ⊆ B → Cl(Int(A ∩ B)) = A`. -/
theorem th63 {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hAcc : TOPS_1.isClosedCondensed T A) (hAB : A ⊆ B) :
    PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) = A := by
  rw [XBOOLE_1.th28 hAB]; exact hAcc.symm

/-- Mizar `TDLAT_2:64`: for open-condensed `B`, `A ⊆ B → Int(Cl(A ∪ B)) = B`. -/
theorem th64 {T : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hBoc : TOPS_1.isOpenCondensed T B) (hAB : A ⊆ B) :
    TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) = B := by
  rw [XBOOLE_1.th12 hAB]; exact hBoc.symm

-- =========================================================================
-- Section 6: Families of domains (Def2, Th65–Th71)
-- =========================================================================

/-- Mizar `TDLAT_2:def 2`: `F is domains-family` iff every `A ∈ F` is condensed. -/
def isDomainsFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → A ∈ F → TOPS_1.isCondensed T A

/-- Mizar `TDLAT_2:65`: `F ⊆ Domains_of T ↔ F is domains-family`. -/
theorem th65 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    F ⊆ TDLAT_1.DomainsOf T ↔ isDomainsFamily T F := by
  constructor
  · intro h A _ hAF
    exact (TDLAT_1.mem_DomainsOf.mp (h A hAF)).2
  · intro h A hAF
    have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    exact TDLAT_1.mem_DomainsOf.mpr ⟨hA, h A hA hAF⟩

/-- Mizar `TDLAT_2:66`: for a domains-family `F`,
`union F ⊆ Cl Int (union F)` and `Cl (union F) = Cl Int Cl (union F)`. -/
theorem th66 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hdom : isDomainsFamily T F) :
    TARSKI.union F ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (TARSKI.union F)) ∧
    PRE_TOPC.Cl T (TARSKI.union F) = PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) :=
  th57 hT hF fun A hA hAF => (hdom A hA hAF).2

/-- Mizar `TDLAT_2:67`: for a domains-family `F`,
`Int Cl (meet F) ⊆ meet F` and `Int Cl Int (meet F) = Int (meet F)`. -/
theorem th67 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hdom : isDomainsFamily T F) :
    TOPS_1.Int T (PRE_TOPC.Cl T (SETFAM_1.meet F)) ⊆ SETFAM_1.meet F ∧
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) = TOPS_1.Int T (SETFAM_1.meet F) :=
  th58 hT hF fun A hA hAF => (hdom A hA hAF).1

/-- Mizar `TDLAT_2:68`: for a domains-family `F`, `(union F) ∪ Int Cl (union F)` is condensed. -/
theorem th68 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hdom : isDomainsFamily T F) :
    TOPS_1.isCondensed T (TARSKI.union F ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) := by
  have hun : TARSKI.union F ⊆ T.carrier := union_sub_carrier hF
  have hcl_eq : PRE_TOPC.Cl T (TARSKI.union F ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) =
      PRE_TOPC.Cl T (TARSKI.union F) := by
    rw [Cl_union_eq hT]
    have h1 := Cl_mono (T := T) (TOPS_1.th16 (T := PRE_TOPC.Cl T (TARSKI.union F)) Cl_subset_carrier)
    rw [Cl_idemp hT] at h1
    exact subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id (h1 x))
      (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  refine ⟨?_, th5 hT (th66 hT hF hdom).1⟩
  rw [hcl_eq]
  exact fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)

/-- Mizar `TDLAT_2:69`: `(union F) ∪ Int Cl (union F)` is the least condensed upper bound of `F`. -/
theorem th69 {T : TopStruct.{u}} {F : TarskiSet.{u}} :
    (∀ B, B ⊆ T.carrier → B ∈ F → B ⊆ TARSKI.union F ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) ∧
    (∀ A, A ⊆ T.carrier → TOPS_1.isCondensed T A →
      (∀ B, B ⊆ T.carrier → B ∈ F → B ⊆ A) →
      SETFAM_1.isSubsetFamily F T.carrier →
      TARSKI.union F ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) ⊆ A) := by
  constructor
  · intro B _ hBF x hxB
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((TARSKI.def4 F x).mpr ⟨B, hxB, hBF⟩))
  · intro A _ hAcond hub hF x hx
    have hunA : TARSKI.union F ⊆ A := by
      intro y hy
      rcases (TARSKI.def4 F y).mp hy with ⟨B, hyB, hBF⟩
      exact hub B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF y hyB
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hxU | hxIC
    · exact hunA x hxU
    · exact hAcond.1 x (TOPS_1.th19 (PRE_TOPC.th19 hunA) x hxIC)

/-- Mizar `TDLAT_2:70`: for a domains-family `F`, `(meet F) ∩ Cl Int (meet F)` is condensed. -/
theorem th70 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hdom : isDomainsFamily T F) :
    TOPS_1.isCondensed T (SETFAM_1.meet F ∩ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) := by
  have hint_eq : TOPS_1.Int T (SETFAM_1.meet F ∩ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) =
      TOPS_1.Int T (SETFAM_1.meet F) := by
    rw [Int_inter_eq hT]
    apply XBOOLE_1.th28
    exact TOPS_1.th24 hT Int_subset_carrier (TOPS_1.Int_isOpen hT _) (PRE_TOPC.th18 Int_subset_carrier)
  refine ⟨th6 hT (th67 hT hF hdom).1, ?_⟩
  rw [hint_eq]
  exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2

/-- Mizar `TDLAT_2:71`: `(meet F) ∩ Cl Int (meet F)` is the greatest condensed lower bound of non-empty `F`. -/
theorem th71 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    (∀ B, B ⊆ T.carrier → B ∈ F → SETFAM_1.meet F ∩ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F)) ⊆ B) ∧
    (F = (∅ : TarskiSet.{u}) ∨
      ∀ A, A ⊆ T.carrier → TOPS_1.isCondensed T A →
        (∀ B, B ⊆ T.carrier → B ∈ F → A ⊆ B) →
        A ⊆ SETFAM_1.meet F ∩ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) := by
  constructor
  · intro B _ hBF x hx
    exact SETFAM_1.th3 hBF x ((XBOOLE_0.def4 _ _ x).mp hx).1
  · by_cases hne : F = (∅ : TarskiSet.{u})
    · exact Or.inl hne
    · right
      intro A _ hAcond hlb x hxA
      have hAm : A ⊆ SETFAM_1.meet F := by
        intro y hyA
        apply (SETFAM_1.def1 hne).mpr
        intro B hBF
        exact hlb B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF y hyA
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨hAm x hxA, PRE_TOPC.th19 (TOPS_1.th19 hAm) x (hAcond.2 x hxA)⟩

-- =========================================================================
-- Section 7: Families of closed domains (Def3, Th72–Th78)
-- =========================================================================

/-- Mizar `TDLAT_2:def 3`: `F is closed-domains-family` iff every `A ∈ F` is closed-condensed. -/
def isClosedDomainsFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → A ∈ F → TOPS_1.isClosedCondensed T A

/-- Mizar `TDLAT_2:72`: `F ⊆ Closed_Domains_of T ↔ F is closed-domains-family`. -/
theorem th72 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    F ⊆ TDLAT_1.ClosedDomainsOf T ↔ isClosedDomainsFamily T F := by
  constructor
  · intro h A _ hAF
    exact (TDLAT_1.mem_ClosedDomainsOf.mp (h A hAF)).2
  · intro h A hAF
    have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    exact TDLAT_1.mem_ClosedDomainsOf.mpr ⟨hA, h A hA hAF⟩

/-- Mizar `TDLAT_2:73`: every closed-domains-family is a domains-family. -/
theorem th73 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hcd : isClosedDomainsFamily T F) : isDomainsFamily T F :=
  fun A hA hAF => ((TOPS_1.th66 hT hA).2 (hcd A hA hAF)).2

/-- Mizar `TDLAT_2:74`: every closed-domains-family is a closed family. -/
theorem th74 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hcd : isClosedDomainsFamily T F) :
    TOPS_2.isClosedFamily T F := fun A hAF =>
  have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
  ((TOPS_1.th66 hT hA).2 (hcd A hA hAF)).1

/-- Mizar `TDLAT_2:75`: if `F` is a domains-family, then `Cl F` is a closed-domains-family. -/
theorem th75 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hdom : isDomainsFamily T F) : isClosedDomainsFamily T (ClFam T F) := by
  intro A _ hA
  rcases PCOMPS_1.mem_clf_iff.mp hA with ⟨B, hB, rfl, hBF⟩
  have hBc := hdom B hB hBF
  apply subset_antisymm
  · have h1 := Cl_mono (T := T) hBc.2
    rw [Cl_idemp hT] at h1
    exact fun x hx => (th2 hB).1 x (h1 x hx)
  · have h2 := Cl_mono (T := T) (TOPS_1.th16 (T := PRE_TOPC.Cl T B) Cl_subset_carrier)
    rwa [Cl_idemp hT] at h2

/-- Mizar `TDLAT_2:76`: for a closed-domains-family `F`,
`Cl (union F)` and `Cl Int (meet F)` are closed-condensed. -/
theorem th76 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hcd : isClosedDomainsFamily T F) :
    TOPS_1.isClosedCondensed T (PRE_TOPC.Cl T (TARSKI.union F)) ∧
    TOPS_1.isClosedCondensed T (PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) :=
  ⟨(th66 hT hF (th73 hT hcd)).2, TOPS_1.th26 hT⟩

/-- Mizar `TDLAT_2:77`: `Cl (union F)` is the least closed-condensed upper bound of `F`. -/
theorem th77 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    (∀ B, B ⊆ T.carrier → B ∈ F → B ⊆ PRE_TOPC.Cl T (TARSKI.union F)) ∧
    (∀ A, A ⊆ T.carrier → TOPS_1.isClosedCondensed T A →
      (∀ B, B ⊆ T.carrier → B ∈ F → B ⊆ A) →
      PRE_TOPC.Cl T (TARSKI.union F) ⊆ A) := by
  constructor
  · intro B _ hBF x hxB
    exact PRE_TOPC.th18 (union_sub_carrier hF) x ((TARSKI.def4 F x).mpr ⟨B, hxB, hBF⟩)
  · intro A hA hAcc hub
    have hunA : TARSKI.union F ⊆ A := by
      intro x hx
      rcases (TARSKI.def4 F x).mp hx with ⟨B, hxB, hBF⟩
      exact hub B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF x hxB
    have hcl := Cl_mono (T := T) hunA
    have hAcl : PRE_TOPC.isClosed T A := ((TOPS_1.th66 hT hA).2 hAcc).1
    rwa [(PRE_TOPC.th22 hA).1 hAcl] at hcl

/-- Mizar `TDLAT_2:78`: `Cl Int (meet F)` is the greatest closed-condensed lower bound of non-empty closed `F`. -/
theorem th78 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    (TOPS_2.isClosedFamily T F → ∀ B, B ⊆ T.carrier → B ∈ F →
      PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F)) ⊆ B) ∧
    (F = (∅ : TarskiSet.{u}) ∨
      ∀ A, A ⊆ T.carrier → TOPS_1.isClosedCondensed T A →
        (∀ B, B ⊆ T.carrier → B ∈ F → A ⊆ B) →
        A ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) := by
  constructor
  · intro hFcl B hB hBF
    have h1 : TOPS_1.Int T (SETFAM_1.meet F) ⊆ B :=
      fun x hx => SETFAM_1.th3 hBF x (TOPS_1.th16 (meet_sub_carrier hF) x hx)
    have h2 := Cl_mono (T := T) h1
    rwa [(PRE_TOPC.th22 hB).1 (hFcl B hBF)] at h2
  · by_cases hne : F = (∅ : TarskiSet.{u})
    · exact Or.inl hne
    · right
      intro A _ hAcc hlb
      have hAm : A ⊆ SETFAM_1.meet F := by
        intro x hxA
        apply (SETFAM_1.def1 hne).mpr
        intro B hBF
        exact hlb B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF x hxA
      have h1 := Cl_mono (T := T) (Int_mono (T := T) hAm)
      rwa [← hAcc] at h1

-- =========================================================================
-- Section 8: Families of open domains (Def4, Th79–Th85)
-- =========================================================================

/-- Mizar `TDLAT_2:def 4`: `F is open-domains-family` iff every `A ∈ F` is open-condensed. -/
def isOpenDomainsFamily (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → A ∈ F → TOPS_1.isOpenCondensed T A

/-- Mizar `TDLAT_2:79`: `F ⊆ Open_Domains_of T ↔ F is open-domains-family`. -/
theorem th79 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    F ⊆ TDLAT_1.OpenDomainsOf T ↔ isOpenDomainsFamily T F := by
  constructor
  · intro h A _ hAF
    exact (TDLAT_1.mem_OpenDomainsOf.mp (h A hAF)).2
  · intro h A hAF
    have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
    exact TDLAT_1.mem_OpenDomainsOf.mpr ⟨hA, h A hA hAF⟩

/-- Mizar `TDLAT_2:80`: every open-domains-family is a domains-family. -/
theorem th80 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hod : isOpenDomainsFamily T F) : isDomainsFamily T F :=
  fun A hA hAF => ((TOPS_1.th67 hT hA).2 (hod A hA hAF)).2

/-- Mizar `TDLAT_2:81`: every open-domains-family is an open family. -/
theorem th81 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hod : isOpenDomainsFamily T F) :
    TOPS_2.isOpenFamily T F := fun A hAF =>
  have hA : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hF A hAF)
  ((TOPS_1.th67 hT hA).2 (hod A hA hAF)).1

/-- Mizar `TDLAT_2:82`: if `F` is a domains-family, then `Int F` is an open-domains-family. -/
theorem th82 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hdom : isDomainsFamily T F) : isOpenDomainsFamily T (IntFam T F) := by
  intro A _ hA
  rcases mem_IntFam_iff.mp hA with ⟨B, hB, rfl, hBF⟩
  have hBc := hdom B hB hBF
  apply subset_antisymm
  · exact TOPS_1.th24 hT Int_subset_carrier (TOPS_1.Int_isOpen hT B) (PRE_TOPC.th18 Int_subset_carrier)
  · have h1 := Int_mono (T := T) hBc.1
    rw [Int_idemp hT] at h1
    exact fun x hx => h1 x ((th1 hB).1 x hx)

/-- Mizar `TDLAT_2:83`: for an open-domains-family `F`,
`Int (meet F)` and `Int Cl (union F)` are open-condensed. -/
theorem th83 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hod : isOpenDomainsFamily T F) :
    TOPS_1.isOpenCondensed T (TOPS_1.Int T (SETFAM_1.meet F)) ∧
    TOPS_1.isOpenCondensed T (TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) :=
  ⟨(th67 hT hF (th80 hT hod)).2.symm, (Int_Cl_Int_Cl hT).symm⟩

/-- Mizar `TDLAT_2:84`: `Int Cl (union F)` is the least open-condensed upper bound of open `F`. -/
theorem th84 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    (TOPS_2.isOpenFamily T F → ∀ B, B ⊆ T.carrier → B ∈ F →
      B ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))) ∧
    (∀ A, A ⊆ T.carrier → TOPS_1.isOpenCondensed T A →
      (∀ B, B ⊆ T.carrier → B ∈ F → B ⊆ A) →
      TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) ⊆ A) := by
  constructor
  · intro hFop B hB hBF
    have h1 : B ⊆ PRE_TOPC.Cl T (TARSKI.union F) := fun x hxB =>
      PRE_TOPC.th18 (union_sub_carrier hF) x ((TARSKI.def4 F x).mpr ⟨B, hxB, hBF⟩)
    exact TOPS_1.th24 hT hB (hFop B hBF) h1
  · intro A _ hAoc hub
    have hunA : TARSKI.union F ⊆ A := by
      intro x hx
      rcases (TARSKI.def4 F x).mp hx with ⟨B, hxB, hBF⟩
      exact hub B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF x hxB
    have h1 := Int_mono (T := T) (Cl_mono (T := T) hunA)
    rwa [← hAoc] at h1

/-- Mizar `TDLAT_2:85`: `Int (meet F)` is the greatest open-condensed lower bound of non-empty `F`. -/
theorem th85 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) :
    (∀ B, B ⊆ T.carrier → B ∈ F → TOPS_1.Int T (SETFAM_1.meet F) ⊆ B) ∧
    (F = (∅ : TarskiSet.{u}) ∨
      ∀ A, A ⊆ T.carrier → TOPS_1.isOpenCondensed T A →
        (∀ B, B ⊆ T.carrier → B ∈ F → A ⊆ B) →
        A ⊆ TOPS_1.Int T (SETFAM_1.meet F)) := by
  constructor
  · intro B _ hBF x hx
    exact SETFAM_1.th3 hBF x (TOPS_1.th16 (meet_sub_carrier hF) x hx)
  · by_cases hne : F = (∅ : TarskiSet.{u})
    · exact Or.inl hne
    · right
      intro A hA hAoc hlb
      have hAm : A ⊆ SETFAM_1.meet F := by
        intro x hxA
        apply (SETFAM_1.def1 hne).mpr
        intro B hBF
        exact hlb B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF x hxA
      exact TOPS_1.th24 hT hA ((TOPS_1.th67 hT hA).2 hAoc).1 hAm

-- =========================================================================
-- Section 9: Complete lattice of domains (Th86–Th93)
-- =========================================================================

/-- Mizar `TDLAT_2:86`: `the carrier of Domains_Lattice T = Domains_of T`. -/
theorem th86 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    (TDLAT_1.DomainsLattice hT).carrier = TDLAT_1.DomainsOf T := rfl

/-- Mizar `TDLAT_2:87`: join and meet in `Domains_Lattice T`. -/
theorem th87 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.DomainsOf T) (hB : B ∈ TDLAT_1.DomainsOf T) :
    LATTICES.join (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr A B =
      TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B) ∧
    LATTICES.meet (TDLAT_1.DomainsLattice hT).toMeetSemiLattStr A B =
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B) :=
  ⟨TDLAT_1.def2 hT hA hB, TDLAT_1.def3 hT hA hB⟩

/-- Mizar `TDLAT_2:88`: `Bottom (Domains_Lattice T) = ∅` and `Top (Domains_Lattice T) = [#]T`. -/
theorem th88 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.Bottom (TDLAT_1.DomainsLattice hT).toMeetSemiLattStr = (∅ : TarskiSet.{u}) ∧
    LATTICES.Top (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr = T.carrier := by
  have hBnd := (TDLAT_1.th30 hT).2.1
  have hempty : (∅ : TarskiSet.{u}) ∈ TDLAT_1.DomainsOf T :=
    TDLAT_1.mem_DomainsOf.mpr ⟨XBOOLE_1.th2, by unfold TOPS_1.isCondensed; rw [Cl_empty hT, Int_empty]; exact ⟨XBOOLE_1.th2, XBOOLE_1.th2⟩⟩
  have hcar : T.carrier ∈ TDLAT_1.DomainsOf T :=
    TDLAT_1.mem_DomainsOf.mpr ⟨fun _ h => h, by unfold TOPS_1.isCondensed; rw [Cl_carrier, Int_carrier hT, Cl_carrier]; exact ⟨fun _ h => h, fun _ h => h⟩⟩
  constructor
  · have hbot := LATTICES.Bottom_spec hBnd.1
    have h1 := (hbot.2 (∅ : TarskiSet.{u}) hempty).1
    have h2 : LATTICES.meet (TDLAT_1.DomainsLattice hT).toMeetSemiLattStr
        (LATTICES.Bottom (TDLAT_1.DomainsLattice hT).toMeetSemiLattStr) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      rw [(th87 hT hbot.1 hempty).2, inter_empty_right]
      exact inter_empty_right _
    exact h1.symm.trans h2
  · have htop := LATTICES.Top_spec hBnd.2
    have h1 := (htop.2 T.carrier hcar).1
    have h2 : LATTICES.join (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr
        (LATTICES.Top (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr) T.carrier = T.carrier := by
      rw [(th87 hT htop.1 hcar).1]
      have hsub : LATTICES.Top (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr ⊆ T.carrier :=
        (TDLAT_1.mem_DomainsOf.mp htop.1).1
      rw [XBOOLE_1.th12 hsub, Cl_carrier, Int_carrier hT]
      exact XBOOLE_1.th12 (fun _ h => h)
    exact h1.symm.trans h2

/-- Mizar `TDLAT_2:89`: `a [= b ↔ A ⊆ B` in `Domains_Lattice T`. -/
theorem th89 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.DomainsOf T) (hB : B ∈ TDLAT_1.DomainsOf T) :
    LATTICES.le (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr A B ↔ A ⊆ B := by
  unfold LATTICES.le
  rw [(th87 hT hA hB).1]
  exact th59 (TDLAT_1.mem_DomainsOf.mp hB).2

/-- Mizar `TDLAT_2:90`: every subset `X` of `Domains_Lattice T` has a least upper bound. -/
theorem th90 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {X : TarskiSet.{u}}
    (hX : X ⊆ TDLAT_1.DomainsOf T) :
    ∃ a, a ∈ (TDLAT_1.DomainsLattice hT).carrier ∧
      LATTICE3.isSetLessThan (TDLAT_1.DomainsLattice hT) X a ∧
      ∀ b, b ∈ (TDLAT_1.DomainsLattice hT).carrier →
        LATTICE3.isSetLessThan (TDLAT_1.DomainsLattice hT) X b →
        LATTICES.le (TDLAT_1.DomainsLattice hT).toJoinSemiLattStr a b := by
  have hF : SETFAM_1.isSubsetFamily X T.carrier := fun A hAX =>
    (ZFMISC_1.def1 T.carrier A).mpr (TDLAT_1.mem_DomainsOf.mp (hX A hAX)).1
  have hdom : isDomainsFamily T X := (th65 hF).mp hX
  let a := TARSKI.union X ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union X))
  have ha_sub : a ⊆ T.carrier := fun x hx =>
    ((XBOOLE_0.def3 _ _ x).mp hx).elim (union_sub_carrier hF x) (Int_subset_carrier x)
  have ha : a ∈ TDLAT_1.DomainsOf T := TDLAT_1.mem_DomainsOf.mpr ⟨ha_sub, th68 hT hF hdom⟩
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq hqX
    exact (th89 hT hq ha).mpr (th69.1 q (TDLAT_1.mem_DomainsOf.mp hq).1 hqX)
  · intro b hb hXb
    rcases TDLAT_1.mem_DomainsOf.mp hb with ⟨hb_sub, hb_cond⟩
    exact (th89 hT ha hb).mpr (th69.2 b hb_sub hb_cond (fun B _ hBX =>
      (th89 hT (hX B hBX) hb).mp (hXb B (hX B hBX) hBX)) hF)

/-- Mizar `TDLAT_2:91`: `Domains_Lattice T` is a complete lattice. -/
theorem th91 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICE3.isCompleteLattice (TDLAT_1.DomainsLattice hT) := by
  intro X
  let X' := X ∩ TDLAT_1.DomainsOf T
  have hX' : X' ⊆ TDLAT_1.DomainsOf T := fun q hq => ((XBOOLE_0.def4 _ _ q).mp hq).2
  rcases th90 hT hX' with ⟨a, ha, hub, hleast⟩
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq hqX
    exact hub q hq ((XBOOLE_0.def4 _ _ q).mpr ⟨hqX, hq⟩)
  · intro b hb hXb
    exact hleast b hb fun q hq hqX' => hXb q hq ((XBOOLE_0.def4 _ _ q).mp hqX').1

/-- Mizar `TDLAT_2:92`: for a domains-family `F`,
`"\/"(F, Domains_Lattice T) = (union F) ∪ Int Cl (union F)`. -/
theorem th92 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hdom : isDomainsFamily T F) :
    LATTICE3.Sup F (TDLAT_1.DomainsLattice hT) =
      TARSKI.union F ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) := by
  have hsub : F ⊆ TDLAT_1.DomainsOf T := (th65 hF).mpr hdom
  let a := TARSKI.union F ∪ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))
  have ha_sub : a ⊆ T.carrier := fun x hx =>
    ((XBOOLE_0.def3 _ _ x).mp hx).elim (union_sub_carrier hF x) (Int_subset_carrier x)
  have ha : a ∈ TDLAT_1.DomainsOf T := TDLAT_1.mem_DomainsOf.mpr ⟨ha_sub, th68 hT hF hdom⟩
  exact LATTICE3.Sup_unique (TDLAT_1.th30 hT).1 (th91 hT) ha
    (fun q hq hqF => (th89 hT hq ha).mpr (th69.1 q (TDLAT_1.mem_DomainsOf.mp hq).1 hqF))
    (fun b hb hFb => (th89 hT ha hb).mpr (th69.2 b (TDLAT_1.mem_DomainsOf.mp hb).1
      (TDLAT_1.mem_DomainsOf.mp hb).2 (fun B _ hBF =>
        (th89 hT (hsub B hBF) hb).mp (hFb B (hsub B hBF) hBF)) hF))

/-- Mizar `TDLAT_2:93`: for a domains-family `F`,
`F ≠ ∅ → "/\"(F, Domains_Lattice T) = (meet F) ∩ Cl Int (meet F)`, and
`F = ∅ → "/\"(F, Domains_Lattice T) = [#]T`. -/
theorem th93 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hdom : isDomainsFamily T F) :
    (F ≠ (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.DomainsLattice hT) =
        SETFAM_1.meet F ∩ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) ∧
    (F = (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.DomainsLattice hT) = T.carrier) := by
  have hsub : F ⊆ TDLAT_1.DomainsOf T := (th65 hF).mpr hdom
  have hL := (TDLAT_1.th30 hT).1
  have hC := th91 hT
  constructor
  · intro hne
    let a := SETFAM_1.meet F ∩ PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))
    have ha_sub : a ⊆ T.carrier := fun x hx => meet_sub_carrier hF x ((XBOOLE_0.def4 _ _ x).mp hx).1
    have ha : a ∈ TDLAT_1.DomainsOf T := TDLAT_1.mem_DomainsOf.mpr ⟨ha_sub, th70 hT hF hdom⟩
    have hgl := (th71 hF).2.resolve_left hne
    exact ((LATTICE3.th34 hL hC ha).mpr
      ⟨fun q hq hqF => (th89 hT ha hq).mpr ((th71 hF).1 q (TDLAT_1.mem_DomainsOf.mp hq).1 hqF),
       fun b hb hbF => (th89 hT hb ha).mpr (hgl b (TDLAT_1.mem_DomainsOf.mp hb).1
         (TDLAT_1.mem_DomainsOf.mp hb).2 fun B _ hBF =>
           (th89 hT hb (hsub B hBF)).mp (hbF B (hsub B hBF) hBF))⟩).symm
  · rintro rfl
    have hcar : T.carrier ∈ TDLAT_1.DomainsOf T :=
      TDLAT_1.mem_DomainsOf.mpr ⟨fun _ h => h, by unfold TOPS_1.isCondensed; rw [Cl_carrier, Int_carrier hT, Cl_carrier]; exact ⟨fun _ h => h, fun _ h => h⟩⟩
    exact ((LATTICE3.th34 hL hC hcar).mpr
      ⟨fun _ _ h => absurd h (not_mem_empty _),
       fun b hb _ => (th89 hT hb hcar).mpr (TDLAT_1.mem_DomainsOf.mp hb).1⟩).symm

-- =========================================================================
-- Section 10: Complete lattice of closed domains (Th94–Th102)
-- =========================================================================

/-- Mizar `TDLAT_2:94`: `the carrier of Closed_Domains_Lattice T = Closed_Domains_of T`. -/
theorem th94 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    (TDLAT_1.ClosedDomainsLattice hT).carrier = TDLAT_1.ClosedDomainsOf T := rfl

/-- Mizar `TDLAT_2:95`: join and meet in `Closed_Domains_Lattice T`. -/
theorem th95 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.ClosedDomainsOf T) (hB : B ∈ TDLAT_1.ClosedDomainsOf T) :
    LATTICES.join (TDLAT_1.ClosedDomainsLattice hT).toJoinSemiLattStr A B = A ∪ B ∧
    LATTICES.meet (TDLAT_1.ClosedDomainsLattice hT).toMeetSemiLattStr A B =
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) :=
  ⟨TDLAT_1.def6 hT hA hB, TDLAT_1.def7 hT hA hB⟩

/-- Mizar `TDLAT_2:96`: `Bottom (Closed_Domains_Lattice T) = ∅` and `Top = [#]T`. -/
theorem th96 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.Bottom (TDLAT_1.ClosedDomainsLattice hT).toMeetSemiLattStr = (∅ : TarskiSet.{u}) ∧
    LATTICES.Top (TDLAT_1.ClosedDomainsLattice hT).toJoinSemiLattStr = T.carrier := by
  have hBnd := (TDLAT_1.th34 hT).2.1
  have hempty : (∅ : TarskiSet.{u}) ∈ TDLAT_1.ClosedDomainsOf T :=
    TDLAT_1.mem_ClosedDomainsOf.mpr ⟨XBOOLE_1.th2, by unfold TOPS_1.isClosedCondensed; rw [Int_empty, Cl_empty hT]⟩
  have hcar : T.carrier ∈ TDLAT_1.ClosedDomainsOf T :=
    TDLAT_1.mem_ClosedDomainsOf.mpr ⟨fun _ h => h, by unfold TOPS_1.isClosedCondensed; rw [Int_carrier hT, Cl_carrier]⟩
  constructor
  · have hbot := LATTICES.Bottom_spec hBnd.1
    have h1 := (hbot.2 (∅ : TarskiSet.{u}) hempty).1
    have h2 : LATTICES.meet (TDLAT_1.ClosedDomainsLattice hT).toMeetSemiLattStr
        (LATTICES.Bottom (TDLAT_1.ClosedDomainsLattice hT).toMeetSemiLattStr) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      rw [(th95 hT hbot.1 hempty).2, inter_empty_right, Int_empty, Cl_empty hT]
    exact h1.symm.trans h2
  · have htop := LATTICES.Top_spec hBnd.2
    have h1 := (htop.2 T.carrier hcar).1
    have h2 : LATTICES.join (TDLAT_1.ClosedDomainsLattice hT).toJoinSemiLattStr
        (LATTICES.Top (TDLAT_1.ClosedDomainsLattice hT).toJoinSemiLattStr) T.carrier = T.carrier := by
      rw [(th95 hT htop.1 hcar).1]
      exact XBOOLE_1.th12 (TDLAT_1.mem_ClosedDomainsOf.mp htop.1).1
    exact h1.symm.trans h2

/-- Mizar `TDLAT_2:97`: `a [= b ↔ A ⊆ B` in `Closed_Domains_Lattice T`. -/
theorem th97 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.ClosedDomainsOf T) (hB : B ∈ TDLAT_1.ClosedDomainsOf T) :
    LATTICES.le (TDLAT_1.ClosedDomainsLattice hT).toJoinSemiLattStr A B ↔ A ⊆ B := by
  unfold LATTICES.le
  rw [(th95 hT hA hB).1]
  exact ⟨fun h x hxA => h ▸ (XBOOLE_0.def3 A B x).mpr (Or.inl hxA), XBOOLE_1.th12⟩

/-- Mizar `TDLAT_2:98`: every subset `X` of `Closed_Domains_Lattice T` has a least upper bound. -/
theorem th98 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {X : TarskiSet.{u}}
    (hX : X ⊆ TDLAT_1.ClosedDomainsOf T) :
    ∃ a, a ∈ (TDLAT_1.ClosedDomainsLattice hT).carrier ∧
      LATTICE3.isSetLessThan (TDLAT_1.ClosedDomainsLattice hT) X a ∧
      ∀ b, b ∈ (TDLAT_1.ClosedDomainsLattice hT).carrier →
        LATTICE3.isSetLessThan (TDLAT_1.ClosedDomainsLattice hT) X b →
        LATTICES.le (TDLAT_1.ClosedDomainsLattice hT).toJoinSemiLattStr a b := by
  have hF : SETFAM_1.isSubsetFamily X T.carrier := fun A hAX =>
    (ZFMISC_1.def1 T.carrier A).mpr (TDLAT_1.mem_ClosedDomainsOf.mp (hX A hAX)).1
  have hcd : isClosedDomainsFamily T X := (th72 hF).mp hX
  let a := PRE_TOPC.Cl T (TARSKI.union X)
  have ha : a ∈ TDLAT_1.ClosedDomainsOf T :=
    TDLAT_1.mem_ClosedDomainsOf.mpr ⟨Cl_subset_carrier, (th76 hT hF hcd).1⟩
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq hqX
    exact (th97 hT hq ha).mpr ((th77 hT hF).1 q (TDLAT_1.mem_ClosedDomainsOf.mp hq).1 hqX)
  · intro b hb hXb
    rcases TDLAT_1.mem_ClosedDomainsOf.mp hb with ⟨hb_sub, hb_cc⟩
    exact (th97 hT ha hb).mpr ((th77 hT hF).2 b hb_sub hb_cc fun B _ hBX =>
      (th97 hT (hX B hBX) hb).mp (hXb B (hX B hBX) hBX))

/-- Mizar `TDLAT_2:99`: `Closed_Domains_Lattice T` is a complete lattice. -/
theorem th99 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICE3.isCompleteLattice (TDLAT_1.ClosedDomainsLattice hT) := by
  intro X
  let X' := X ∩ TDLAT_1.ClosedDomainsOf T
  have hX' : X' ⊆ TDLAT_1.ClosedDomainsOf T := fun q hq => ((XBOOLE_0.def4 _ _ q).mp hq).2
  rcases th98 hT hX' with ⟨a, ha, hub, hleast⟩
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq hqX
    exact hub q hq ((XBOOLE_0.def4 _ _ q).mpr ⟨hqX, hq⟩)
  · intro b hb hXb
    exact hleast b hb fun q hq hqX' => hXb q hq ((XBOOLE_0.def4 _ _ q).mp hqX').1

/-- Mizar `TDLAT_2:100`: for a closed-domains-family `F`,
`"\/"(F, Closed_Domains_Lattice T) = Cl (union F)`. -/
theorem th100 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hcd : isClosedDomainsFamily T F) :
    LATTICE3.Sup F (TDLAT_1.ClosedDomainsLattice hT) = PRE_TOPC.Cl T (TARSKI.union F) := by
  have hsub : F ⊆ TDLAT_1.ClosedDomainsOf T := (th72 hF).mpr hcd
  let a := PRE_TOPC.Cl T (TARSKI.union F)
  have ha : a ∈ TDLAT_1.ClosedDomainsOf T :=
    TDLAT_1.mem_ClosedDomainsOf.mpr ⟨Cl_subset_carrier, (th76 hT hF hcd).1⟩
  exact LATTICE3.Sup_unique (TDLAT_1.th34 hT).1 (th99 hT) ha
    (fun q hq hqF => (th97 hT hq ha).mpr ((th77 hT hF).1 q (TDLAT_1.mem_ClosedDomainsOf.mp hq).1 hqF))
    (fun b hb hFb => (th97 hT ha hb).mpr ((th77 hT hF).2 b (TDLAT_1.mem_ClosedDomainsOf.mp hb).1
      (TDLAT_1.mem_ClosedDomainsOf.mp hb).2 fun B _ hBF =>
        (th97 hT (hsub B hBF) hb).mp (hFb B (hsub B hBF) hBF)))

/-- Mizar `TDLAT_2:101`: for a closed-domains-family `F`,
`F ≠ ∅ → "/\"(F, Closed_Domains_Lattice T) = Cl (Int (meet F))`, and
`F = ∅ → "/\"(F, Closed_Domains_Lattice T) = [#]T`. -/
theorem th101 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hcd : isClosedDomainsFamily T F) :
    (F ≠ (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.ClosedDomainsLattice hT) =
        PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) ∧
    (F = (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.ClosedDomainsLattice hT) = T.carrier) := by
  have hsub : F ⊆ TDLAT_1.ClosedDomainsOf T := (th72 hF).mpr hcd
  have hL := (TDLAT_1.th34 hT).1
  have hC := th99 hT
  constructor
  · intro hne
    let a := PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))
    have ha : a ∈ TDLAT_1.ClosedDomainsOf T :=
      TDLAT_1.mem_ClosedDomainsOf.mpr ⟨Cl_subset_carrier, (th76 hT hF hcd).2⟩
    have hFcl : TOPS_2.isClosedFamily T F := th74 hT hF hcd
    have hgl := (th78 hT hF).2.resolve_left hne
    exact ((LATTICE3.th34 hL hC ha).mpr
      ⟨fun q hq hqF => (th97 hT ha hq).mpr ((th78 hT hF).1 hFcl q (TDLAT_1.mem_ClosedDomainsOf.mp hq).1 hqF),
       fun b hb hbF => (th97 hT hb ha).mpr (hgl b (TDLAT_1.mem_ClosedDomainsOf.mp hb).1
         (TDLAT_1.mem_ClosedDomainsOf.mp hb).2 fun B _ hBF =>
           (th97 hT hb (hsub B hBF)).mp (hbF B (hsub B hBF) hBF))⟩).symm
  · rintro rfl
    have hcar : T.carrier ∈ TDLAT_1.ClosedDomainsOf T :=
      TDLAT_1.mem_ClosedDomainsOf.mpr ⟨fun _ h => h, by unfold TOPS_1.isClosedCondensed; rw [Int_carrier hT, Cl_carrier]⟩
    exact ((LATTICE3.th34 hL hC hcar).mpr
      ⟨fun _ _ h => absurd h (not_mem_empty _),
       fun b hb _ => (th97 hT hb hcar).mpr (TDLAT_1.mem_ClosedDomainsOf.mp hb).1⟩).symm

/-- Mizar `TDLAT_2:102`: for a closed-domains-family `F`,
`F ≠ ∅ → "/\"(F, Domains_Lattice T) = Cl (Int (meet F))` and `F = ∅ → "/\"(F, Domains_Lattice T) = [#]T`. -/
theorem th102 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hcd : isClosedDomainsFamily T F) :
    (F ≠ (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.DomainsLattice hT) =
        PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F))) ∧
    (F = (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.DomainsLattice hT) = T.carrier) := by
  have hdom := th73 hT hcd
  have h93 := th93 hT hF hdom
  refine ⟨fun hne => ?_, h93.2⟩
  rw [h93.1 hne]
  have hFcl : TOPS_2.isClosedFamily T F := th74 hT hF hcd
  have hsub : PRE_TOPC.Cl T (TOPS_1.Int T (SETFAM_1.meet F)) ⊆ SETFAM_1.meet F := by
    intro x hx
    apply (SETFAM_1.def1 hne).mpr
    intro B hBF
    exact (th78 hT hF).1 hFcl B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF x hx
  apply subset_antisymm
  · exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
  · exact fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub x hx, hx⟩

-- =========================================================================
-- Section 11: Complete lattice of open domains (Th103–Th111)
-- =========================================================================

/-- Mizar `TDLAT_2:103`: `the carrier of Open_Domains_Lattice T = Open_Domains_of T`. -/
theorem th103 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    (TDLAT_1.OpenDomainsLattice hT).carrier = TDLAT_1.OpenDomainsOf T := rfl

/-- Mizar `TDLAT_2:104`: join and meet in `Open_Domains_Lattice T`. -/
theorem th104 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.OpenDomainsOf T) (hB : B ∈ TDLAT_1.OpenDomainsOf T) :
    LATTICES.join (TDLAT_1.OpenDomainsLattice hT).toJoinSemiLattStr A B =
      TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∧
    LATTICES.meet (TDLAT_1.OpenDomainsLattice hT).toMeetSemiLattStr A B = A ∩ B :=
  ⟨TDLAT_1.def10 hT hA hB, TDLAT_1.def11 hT hA hB⟩

/-- Mizar `TDLAT_2:105`: `Bottom (Open_Domains_Lattice T) = ∅` and `Top = [#]T`. -/
theorem th105 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.Bottom (TDLAT_1.OpenDomainsLattice hT).toMeetSemiLattStr = (∅ : TarskiSet.{u}) ∧
    LATTICES.Top (TDLAT_1.OpenDomainsLattice hT).toJoinSemiLattStr = T.carrier := by
  have hBnd := (TDLAT_1.th38 hT).2.1
  have hempty : (∅ : TarskiSet.{u}) ∈ TDLAT_1.OpenDomainsOf T :=
    TDLAT_1.mem_OpenDomainsOf.mpr ⟨XBOOLE_1.th2, by unfold TOPS_1.isOpenCondensed; rw [Cl_empty hT, Int_empty]⟩
  have hcar : T.carrier ∈ TDLAT_1.OpenDomainsOf T :=
    TDLAT_1.mem_OpenDomainsOf.mpr ⟨fun _ h => h, by unfold TOPS_1.isOpenCondensed; rw [Cl_carrier, Int_carrier hT]⟩
  constructor
  · have hbot := LATTICES.Bottom_spec hBnd.1
    have h1 := (hbot.2 (∅ : TarskiSet.{u}) hempty).1
    have h2 : LATTICES.meet (TDLAT_1.OpenDomainsLattice hT).toMeetSemiLattStr
        (LATTICES.Bottom (TDLAT_1.OpenDomainsLattice hT).toMeetSemiLattStr) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      rw [(th104 hT hbot.1 hempty).2, inter_empty_right]
    exact h1.symm.trans h2
  · have htop := LATTICES.Top_spec hBnd.2
    have h1 := (htop.2 T.carrier hcar).1
    have h2 : LATTICES.join (TDLAT_1.OpenDomainsLattice hT).toJoinSemiLattStr
        (LATTICES.Top (TDLAT_1.OpenDomainsLattice hT).toJoinSemiLattStr) T.carrier = T.carrier := by
      rw [(th104 hT htop.1 hcar).1, XBOOLE_1.th12 (TDLAT_1.mem_OpenDomainsOf.mp htop.1).1,
        Cl_carrier, Int_carrier hT]
    exact h1.symm.trans h2

/-- Mizar `TDLAT_2:106`: `a [= b ↔ A ⊆ B` in `Open_Domains_Lattice T`. -/
theorem th106 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.OpenDomainsOf T) (hB : B ∈ TDLAT_1.OpenDomainsOf T) :
    LATTICES.le (TDLAT_1.OpenDomainsLattice hT).toJoinSemiLattStr A B ↔ A ⊆ B := by
  unfold LATTICES.le
  rw [(th104 hT hA hB).1]
  rcases TDLAT_1.mem_OpenDomainsOf.mp hA with ⟨hAs, hAoc⟩
  rcases TDLAT_1.mem_OpenDomainsOf.mp hB with ⟨hBs, hBoc⟩
  exact ⟨th4 hT hAs hBs ((TOPS_1.th67 hT hAs).2 hAoc).1, th64 hBoc⟩

/-- Mizar `TDLAT_2:107`: every subset `X` of `Open_Domains_Lattice T` has a least upper bound. -/
theorem th107 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {X : TarskiSet.{u}}
    (hX : X ⊆ TDLAT_1.OpenDomainsOf T) :
    ∃ a, a ∈ (TDLAT_1.OpenDomainsLattice hT).carrier ∧
      LATTICE3.isSetLessThan (TDLAT_1.OpenDomainsLattice hT) X a ∧
      ∀ b, b ∈ (TDLAT_1.OpenDomainsLattice hT).carrier →
        LATTICE3.isSetLessThan (TDLAT_1.OpenDomainsLattice hT) X b →
        LATTICES.le (TDLAT_1.OpenDomainsLattice hT).toJoinSemiLattStr a b := by
  have hF : SETFAM_1.isSubsetFamily X T.carrier := fun A hAX =>
    (ZFMISC_1.def1 T.carrier A).mpr (TDLAT_1.mem_OpenDomainsOf.mp (hX A hAX)).1
  have hod : isOpenDomainsFamily T X := (th79 hF).mp hX
  have hFop : TOPS_2.isOpenFamily T X := th81 hT hF hod
  let a := TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union X))
  have ha : a ∈ TDLAT_1.OpenDomainsOf T :=
    TDLAT_1.mem_OpenDomainsOf.mpr ⟨Int_subset_carrier, (th83 hT hF hod).2⟩
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq hqX
    exact (th106 hT hq ha).mpr ((th84 hT hF).1 hFop q (TDLAT_1.mem_OpenDomainsOf.mp hq).1 hqX)
  · intro b hb hXb
    rcases TDLAT_1.mem_OpenDomainsOf.mp hb with ⟨hb_sub, hb_oc⟩
    exact (th106 hT ha hb).mpr ((th84 hT hF).2 b hb_sub hb_oc fun B _ hBX =>
      (th106 hT (hX B hBX) hb).mp (hXb B (hX B hBX) hBX))

/-- Mizar `TDLAT_2:108`: `Open_Domains_Lattice T` is a complete lattice. -/
theorem th108 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICE3.isCompleteLattice (TDLAT_1.OpenDomainsLattice hT) := by
  intro X
  let X' := X ∩ TDLAT_1.OpenDomainsOf T
  have hX' : X' ⊆ TDLAT_1.OpenDomainsOf T := fun q hq => ((XBOOLE_0.def4 _ _ q).mp hq).2
  rcases th107 hT hX' with ⟨a, ha, hub, hleast⟩
  refine ⟨a, ha, ?_, ?_⟩
  · intro q hq hqX
    exact hub q hq ((XBOOLE_0.def4 _ _ q).mpr ⟨hqX, hq⟩)
  · intro b hb hXb
    exact hleast b hb fun q hq hqX' => hXb q hq ((XBOOLE_0.def4 _ _ q).mp hqX').1

/-- Mizar `TDLAT_2:109`: for an open-domains-family `F`,
`"\/"(F, Open_Domains_Lattice T) = Int Cl (union F)`. -/
theorem th109 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hod : isOpenDomainsFamily T F) :
    LATTICE3.Sup F (TDLAT_1.OpenDomainsLattice hT) =
      TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) := by
  have hsub : F ⊆ TDLAT_1.OpenDomainsOf T := (th79 hF).mpr hod
  have hFop : TOPS_2.isOpenFamily T F := th81 hT hF hod
  let a := TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F))
  have ha : a ∈ TDLAT_1.OpenDomainsOf T :=
    TDLAT_1.mem_OpenDomainsOf.mpr ⟨Int_subset_carrier, (th83 hT hF hod).2⟩
  exact LATTICE3.Sup_unique (TDLAT_1.th38 hT).1 (th108 hT) ha
    (fun q hq hqF => (th106 hT hq ha).mpr ((th84 hT hF).1 hFop q (TDLAT_1.mem_OpenDomainsOf.mp hq).1 hqF))
    (fun b hb hFb => (th106 hT ha hb).mpr ((th84 hT hF).2 b (TDLAT_1.mem_OpenDomainsOf.mp hb).1
      (TDLAT_1.mem_OpenDomainsOf.mp hb).2 fun B _ hBF =>
        (th106 hT (hsub B hBF) hb).mp (hFb B (hsub B hBF) hBF)))

/-- Mizar `TDLAT_2:110`: for an open-domains-family `F`,
`F ≠ ∅ → "/\"(F, Open_Domains_Lattice T) = Int (meet F)`, and
`F = ∅ → "/\"(F, Open_Domains_Lattice T) = [#]T`. -/
theorem th110 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hod : isOpenDomainsFamily T F) :
    (F ≠ (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.OpenDomainsLattice hT) =
        TOPS_1.Int T (SETFAM_1.meet F)) ∧
    (F = (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.OpenDomainsLattice hT) = T.carrier) := by
  have hsub : F ⊆ TDLAT_1.OpenDomainsOf T := (th79 hF).mpr hod
  have hL := (TDLAT_1.th38 hT).1
  have hC := th108 hT
  constructor
  · intro hne
    let a := TOPS_1.Int T (SETFAM_1.meet F)
    have ha : a ∈ TDLAT_1.OpenDomainsOf T :=
      TDLAT_1.mem_OpenDomainsOf.mpr ⟨Int_subset_carrier, (th83 hT hF hod).1⟩
    have hgl := (th85 hT hF).2.resolve_left hne
    exact ((LATTICE3.th34 hL hC ha).mpr
      ⟨fun q hq hqF => (th106 hT ha hq).mpr ((th85 hT hF).1 q (TDLAT_1.mem_OpenDomainsOf.mp hq).1 hqF),
       fun b hb hbF => (th106 hT hb ha).mpr (hgl b (TDLAT_1.mem_OpenDomainsOf.mp hb).1
         (TDLAT_1.mem_OpenDomainsOf.mp hb).2 fun B _ hBF =>
           (th106 hT hb (hsub B hBF)).mp (hbF B (hsub B hBF) hBF))⟩).symm
  · rintro rfl
    have hcar : T.carrier ∈ TDLAT_1.OpenDomainsOf T :=
      TDLAT_1.mem_OpenDomainsOf.mpr ⟨fun _ h => h, by unfold TOPS_1.isOpenCondensed; rw [Cl_carrier, Int_carrier hT]⟩
    exact ((LATTICE3.th34 hL hC hcar).mpr
      ⟨fun _ _ h => absurd h (not_mem_empty _),
       fun b hb _ => (th106 hT hb hcar).mpr (TDLAT_1.mem_OpenDomainsOf.mp hb).1⟩).symm

/-- Mizar `TDLAT_2:111`: for an open-domains-family `F`,
`"\/"(F, Domains_Lattice T) = Int Cl (union F)`. -/
theorem th111 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F T.carrier) (hod : isOpenDomainsFamily T F) :
    LATTICE3.Sup F (TDLAT_1.DomainsLattice hT) =
      TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) := by
  rw [th92 hT hF (th80 hT hod)]
  have hFop : TOPS_2.isOpenFamily T F := th81 hT hF hod
  have hsub : TARSKI.union F ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (TARSKI.union F)) := by
    intro x hx
    rcases (TARSKI.def4 F x).mp hx with ⟨B, hxB, hBF⟩
    exact (th84 hT hF).1 hFop B ((ZFMISC_1.def1 T.carrier B).mp (hF B hBF)) hBF x hxB
  exact XBOOLE_1.th12 hsub

end TDLAT_2

