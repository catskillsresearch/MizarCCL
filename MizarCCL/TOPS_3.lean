module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TSEP_1
public import MizarCCL.TDLAT_3

/-!
# MizarCCL.TOPS_3 — Remarks on Special Subsets of Topological Spaces

Translation of Mizar MML article `TOPS_3` (Zbigniew Karno, 1993).
Covers:
- Redefinition characterizations of `isBoundary` (`Def1`), `isDense` (`Def2`),
  `isNowhereDense` (`Def3`), and new definition `isEverywhereDense` (`Def4`)
- All 85 theorems (`th1`–`th85`): closure/interior inequalities, boundary/dense/nowhere-dense/
  everywhere-dense subsets and decompositions, subspace preservation, and `TopStruct`
  extensionality from open/closed/interior/closure operators.
-/

@[expose] public section

namespace TOPS_3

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

private theorem compl_iff {T : TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T.toOneSorted A ↔ x ∈ T.carrier ∧ x ∉ A := by
  unfold PRE_TOPC.compl STRUCT_0.wholeSubset
  exact XBOOLE_0.sdiffSet_iff T.carrier A x

private theorem compl_sub {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.compl T.toOneSorted A ⊆ T.carrier :=
  fun _ hx => (compl_iff.mp hx).1

private theorem compl_compl {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted A) = A := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, compl_iff]
  exact ⟨fun ⟨hxT, hna⟩ => Classical.byContradiction fun h => hna ⟨hxT, h⟩,
         fun hxA => ⟨hA x hxA, fun h => h.2 hxA⟩⟩

private theorem compl_empty {T : TopStruct.{u}} :
    PRE_TOPC.compl T.toOneSorted (∅ : TarskiSet.{u}) = T.carrier := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩

private theorem compl_carrier {T : TopStruct.{u}} :
    PRE_TOPC.compl T.toOneSorted T.carrier = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff]
  exact ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun h => absurd h (not_mem_empty x)⟩

private theorem compl_union {T : TopStruct.{u}} {A B : TarskiSet.{u}} :
    PRE_TOPC.compl T.toOneSorted (A ∪ B) =
      PRE_TOPC.compl T.toOneSorted A ∩ PRE_TOPC.compl T.toOneSorted B := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, XBOOLE_0.def4, compl_iff, compl_iff, XBOOLE_0.def3]
  exact ⟨fun ⟨hx, h⟩ => ⟨⟨hx, fun ha => h (Or.inl ha)⟩, ⟨hx, fun hb => h (Or.inr hb)⟩⟩,
         fun ⟨⟨hx, hna⟩, ⟨_, hnb⟩⟩ => ⟨hx, fun hab => hab.elim hna hnb⟩⟩

private theorem compl_inter {T : TopStruct.{u}} {A B : TarskiSet.{u}} :
    PRE_TOPC.compl T.toOneSorted (A ∩ B) =
      PRE_TOPC.compl T.toOneSorted A ∪ PRE_TOPC.compl T.toOneSorted B := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, XBOOLE_0.def3, compl_iff, compl_iff, XBOOLE_0.def4]
  constructor
  · rintro ⟨hx, h⟩
    by_cases ha : x ∈ A
    · exact Or.inr ⟨hx, fun hb => h ⟨ha, hb⟩⟩
    · exact Or.inl ⟨hx, ha⟩
  · rintro (⟨hx, hna⟩ | ⟨hx, hnb⟩)
    · exact ⟨hx, fun hab => hna hab.1⟩
    · exact ⟨hx, fun hab => hnb hab.2⟩

private theorem Int_sub {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.Int T A ⊆ T.carrier := compl_sub

private theorem Cl_sub {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.Cl T A ⊆ T.carrier := PRE_TOPC.Cl_isSubset T A

private theorem Cl_mono {T : TopStruct.{u}} {A B : TarskiSet.{u}} (h : A ⊆ B) :
    PRE_TOPC.Cl T A ⊆ PRE_TOPC.Cl T B := PRE_TOPC.th19 h

private theorem Int_mono {T : TopStruct.{u}} {A B : TarskiSet.{u}} (h : A ⊆ B) :
    TOPS_1.Int T A ⊆ TOPS_1.Int T B := TOPS_1.th19 h

private theorem Cl_empty {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.Cl T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (PRE_TOPC.th22 XBOOLE_1.th2).1 (by unfold PRE_TOPC.isClosed; rw [compl_empty]; exact hT.1)

private theorem Int_empty {T : TopStruct.{u}} :
    TOPS_1.Int T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  subset_antisymm (TOPS_1.th16 XBOOLE_1.th2) XBOOLE_1.th2

private theorem Cl_carrier {T : TopStruct.{u}} :
    PRE_TOPC.Cl T T.carrier = T.carrier :=
  subset_antisymm Cl_sub (PRE_TOPC.th18 (fun _ h => h))

private theorem Int_carrier {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.Int T T.carrier = T.carrier :=
  (TOPS_1.th23 hT (fun _ h => h)).1 hT.1

private theorem Cl_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}} :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) :=
  (PRE_TOPC.th22 Cl_sub).2 hT PRE_TOPC.Cl_idempotent

private theorem isClosed_compl_iff {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted A) ↔ PRE_TOPC.isOpen T A := by
  unfold PRE_TOPC.isClosed; rw [compl_compl hA]

private theorem sub_eq_empty {A : TarskiSet.{u}} (h : A ⊆ (∅ : TarskiSet.{u})) :
    A = (∅ : TarskiSet.{u}) :=
  subset_antisymm h XBOOLE_1.th2

private theorem sdiff_eq_inter_compl {T : TopStruct.{u}} {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    A \ B = A ∩ PRE_TOPC.compl T.toOneSorted B := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def5, XBOOLE_0.def4, compl_iff]
  exact ⟨fun ⟨hxA, hnxB⟩ => ⟨hxA, hA x hxA, hnxB⟩, fun ⟨hxA, _, hnxB⟩ => ⟨hxA, hnxB⟩⟩

-- =========================================================================
-- Section 1: Basic closure/interior identities (Th1–Th8)
-- =========================================================================

/-- Mizar `TOPS_3:1`: `A = ∅ ↔ A` = X.carrier`. -/
theorem th1 {X : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    A = (∅ : TarskiSet.{u}) ↔ PRE_TOPC.compl X.toOneSorted A = X.carrier := by
  constructor
  · rintro rfl; exact compl_empty
  · intro h
    have := congrArg (PRE_TOPC.compl X.toOneSorted) h
    rwa [compl_compl hA, compl_carrier] at this

/-- Mizar `TOPS_3:2`: `A = X.carrier ↔ A` = ∅`. -/
theorem th2 {X : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    A = X.carrier ↔ PRE_TOPC.compl X.toOneSorted A = (∅ : TarskiSet.{u}) := by
  constructor
  · rintro rfl; exact compl_carrier
  · intro h
    have := congrArg (PRE_TOPC.compl X.toOneSorted) h
    rwa [compl_compl hA, compl_empty] at this

/-- Mizar `TOPS_3:3`: `Int A ∩ Cl B ⊆ Cl (A ∩ B)`. -/
theorem th3 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) :
    TOPS_1.Int X A ∩ PRE_TOPC.Cl X B ⊆ PRE_TOPC.Cl X (A ∩ B) := by
  intro x hx
  rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxIA, hxClB⟩
  apply Classical.byContradiction; intro hnx
  let U := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (A ∩ B))
  have hUop : PRE_TOPC.isOpen X U := Cl_isClosed hX
  have hxU : x ∈ U := compl_iff.mpr ⟨Int_sub x hxIA, hnx⟩
  let V := U ∩ TOPS_1.Int X A
  have hVop : PRE_TOPC.isOpen X V := hX.2.2 U (TOPS_1.Int X A) compl_sub Int_sub hUop (TOPS_1.Int_isOpen hX A)
  have hVsub : V ⊆ X.carrier := fun y hy => compl_sub y ((XBOOLE_0.def4 _ _ y).mp hy).1
  have hBsub : B ⊆ PRE_TOPC.compl X.toOneSorted V := by
    intro y hyB
    refine compl_iff.mpr ⟨hB y hyB, fun hyV => ?_⟩
    rcases (XBOOLE_0.def4 U (TOPS_1.Int X A) y).mp hyV with ⟨hyU, hyIA⟩
    have hyAB : y ∈ A ∩ B := (XBOOLE_0.def4 A B y).mpr ⟨TOPS_1.th16 hA y hyIA, hyB⟩
    have hABsub : A ∩ B ⊆ X.carrier := fun z hz => hA z ((XBOOLE_0.def4 A B z).mp hz).1
    exact (compl_iff.mp hyU).2 (PRE_TOPC.th18 hABsub y hyAB)
  have hcl := Cl_mono (T := X) hBsub
  rw [(PRE_TOPC.th22 compl_sub).1 ((isClosed_compl_iff hVsub).mpr hVop)] at hcl
  exact (compl_iff.mp (hcl x hxClB)).2 ((XBOOLE_0.def4 U _ x).mpr ⟨hxU, hxIA⟩)

/-- Mizar `TOPS_3:4`: `Int (A ∪ B) ⊆ Cl A ∪ Int B`. -/
theorem th4 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) :
    TOPS_1.Int X (A ∪ B) ⊆ PRE_TOPC.Cl X A ∪ TOPS_1.Int X B := by
  have h1 := th3 hX (A := PRE_TOPC.compl X.toOneSorted A) (B := PRE_TOPC.compl X.toOneSorted B) compl_sub compl_sub
  rw [TDLAT_3.th3 hA, TDLAT_3.th2, ← compl_union, ← compl_union] at h1
  have hAB : A ∪ B ⊆ X.carrier := fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
  rw [TDLAT_3.th2] at h1
  intro x hx
  apply Classical.byContradiction; intro hnx
  have hx1 : x ∈ PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A ∪ TOPS_1.Int X B) :=
    compl_iff.mpr ⟨Int_sub x hx, hnx⟩
  exact (compl_iff.mp (h1 x hx1)).2 hx

/-- Mizar `TOPS_3:5`: if `A` is closed, `Int (A ∪ B) ⊆ A ∪ Int B`. -/
theorem th5 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) (hAcl : PRE_TOPC.isClosed X A) :
    TOPS_1.Int X (A ∪ B) ⊆ A ∪ TOPS_1.Int X B := by
  have h := th4 hX hA hB
  rwa [(PRE_TOPC.th22 hA).1 hAcl] at h

/-- Mizar `TOPS_3:6`: if `A` is closed, `Int (A ∪ B) = Int (A ∪ Int B)`. -/
theorem th6 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) (hAcl : PRE_TOPC.isClosed X A) :
    TOPS_1.Int X (A ∪ B) = TOPS_1.Int X (A ∪ TOPS_1.Int X B) := by
  apply subset_antisymm
  · exact TOPS_1.th24 hX Int_sub (TOPS_1.Int_isOpen hX _) (th5 hX hA hB hAcl)
  · exact Int_mono fun x hx =>
      ((XBOOLE_0.def3 _ _ x).mp hx).elim
        (fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h))
        (fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inr (TOPS_1.th16 hB x h)))

/-- Mizar `TOPS_3:7`: `A misses Int Cl A → Int Cl A = ∅`. -/
theorem th7 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hmiss : XBOOLE_0.misses A (TOPS_1.Int X (PRE_TOPC.Cl X A))) :
    TOPS_1.Int X (PRE_TOPC.Cl X A) = (∅ : TarskiSet.{u}) := by
  have hsub : A ⊆ PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X (PRE_TOPC.Cl X A)) := by
    intro x hxA
    refine compl_iff.mpr ⟨hA x hxA, fun hxI => ?_⟩
    exact not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hxI⟩)
  have hcl := Cl_mono (T := X) hsub
  rw [(PRE_TOPC.th22 compl_sub).1 ((isClosed_compl_iff Int_sub).mpr (TOPS_1.Int_isOpen hX _))] at hcl
  apply sub_eq_empty; intro x hxI
  exact False.elim ((compl_iff.mp (hcl x (TOPS_1.th16 Cl_sub x hxI))).2 hxI)

/-- Mizar `TOPS_3:8`: `A ∪ Cl Int A = X.carrier → Cl Int A = X.carrier`. -/
theorem th8 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (_hA : A ⊆ X.carrier) (hun : A ∪ PRE_TOPC.Cl X (TOPS_1.Int X A) = X.carrier) :
    PRE_TOPC.Cl X (TOPS_1.Int X A) = X.carrier := by
  have hmiss : XBOOLE_0.misses (PRE_TOPC.compl X.toOneSorted A)
      (TOPS_1.Int X (PRE_TOPC.Cl X (PRE_TOPC.compl X.toOneSorted A))) := by
    rw [TDLAT_3.th2, TDLAT_3.th3 Int_sub]
    change PRE_TOPC.compl X.toOneSorted A ∩ PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (TOPS_1.Int X A)) = (∅ : TarskiSet.{u})
    rw [← compl_union, hun, compl_carrier]
  have h0 := th7 hX compl_sub hmiss
  rw [TDLAT_3.th2, TDLAT_3.th3 Int_sub] at h0
  exact (th2 Cl_sub).mpr h0

-- =========================================================================
-- Section 2: Boundary subsets (Def1, Th9–Th15)
-- =========================================================================

/-- Mizar `TOPS_3:def 1`: `A is boundary ↔ Int A = ∅`. -/
theorem def1 {X : TopStruct.{u}} {A : TarskiSet.{u}} (_hA : A ⊆ X.carrier) :
    TOPS_1.isBoundary X A ↔ TOPS_1.Int X A = (∅ : TarskiSet.{u}) := by
  unfold TOPS_1.isBoundary TOPS_1.isDense
  rw [TDLAT_3.th2]
  exact (th1 Int_sub).symm

/-- Mizar `TOPS_3:9`: `∅` is boundary. -/
theorem th9 {X : TopStruct.{u}} : TOPS_1.isBoundary X (∅ : TarskiSet.{u}) :=
  (def1 XBOOLE_1.th2).mpr Int_empty

/-- Mizar `TOPS_3:10`: in a nonempty space, a boundary subset is not `X.carrier`. -/
theorem th10 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hb : TOPS_1.isBoundary X A) : A ≠ X.carrier := by
  rintro rfl
  have h0 := (def1 hA).mp hb
  rw [Int_carrier hX] at h0
  exact hne h0

/-- Mizar `TOPS_3:11`: a subset of a boundary set is boundary. -/
theorem th11 {X : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) (hBb : TOPS_1.isBoundary X B) (hAB : A ⊆ B) :
    TOPS_1.isBoundary X A := by
  rw [def1 hA]
  exact sub_eq_empty ((def1 hB).mp hBb ▸ Int_mono hAB)

/-- Mizar `TOPS_3:12`: `A is boundary ↔ ∀ closed C, A` ⊆ C → C = X.carrier`. -/
theorem th12 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (_hA : A ⊆ X.carrier) :
    TOPS_1.isBoundary X A ↔
      ∀ C, C ⊆ X.carrier → PRE_TOPC.compl X.toOneSorted A ⊆ C → PRE_TOPC.isClosed X C → C = X.carrier := by
  constructor
  · intro hb C hC hAC hCcl
    have h1 := Cl_mono (T := X) hAC
    rw [(PRE_TOPC.th22 hC).1 hCcl, hb] at h1
    exact subset_antisymm hC h1
  · intro h
    exact h (PRE_TOPC.Cl X (PRE_TOPC.compl X.toOneSorted A)) Cl_sub (PRE_TOPC.th18 compl_sub) (Cl_isClosed hX)

/-- Mizar `TOPS_3:13`: `A is boundary ↔ ∀ nonempty open G, A` meets G`. -/
theorem th13 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    TOPS_1.isBoundary X A ↔
      ∀ G, G ⊆ X.carrier → G ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isOpen X G →
        XBOOLE_0.meets (PRE_TOPC.compl X.toOneSorted A) G := by
  rw [def1 hA]
  constructor
  · intro h0 G hG hGne hGop hmiss
    have hGA : G ⊆ A := by
      intro x hxG
      apply Classical.byContradiction; intro hnxA
      exact not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ G x).mpr ⟨compl_iff.mpr ⟨hG x hxG, hnxA⟩, hxG⟩)
    have h1 := TOPS_1.th24 hX hG hGop hGA
    rw [h0] at h1
    exact hGne (sub_eq_empty h1)
  · intro h
    apply Classical.byContradiction; intro hne
    have hm := h (TOPS_1.Int X A) Int_sub hne (TOPS_1.Int_isOpen hX A)
    apply hm
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨h1, h2⟩
    exact False.elim ((compl_iff.mp h1).2 (TOPS_1.th16 hA x h2))

/-- Mizar `TOPS_3:14`: `A is boundary ↔ ∀ closed F, Int F = Int (F ∪ A)`. -/
theorem th14 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    TOPS_1.isBoundary X A ↔
      ∀ F, F ⊆ X.carrier → PRE_TOPC.isClosed X F → TOPS_1.Int X F = TOPS_1.Int X (F ∪ A) := by
  rw [def1 hA]
  constructor
  · intro h0 F hF hFcl
    rw [th6 hX hF hA hFcl, h0]
    have hF0 : F ∪ (∅ : TarskiSet.{u}) = F :=
      TARSKI.extensionality fun x =>
        ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim id (fun h0 => absurd h0 (not_mem_empty x)),
         fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h)⟩
    rw [hF0]
  · intro h
    have h0cl : PRE_TOPC.isClosed X (∅ : TarskiSet.{u}) := by
      unfold PRE_TOPC.isClosed; rw [compl_empty]; exact hX.1
    have h1 := h (∅ : TarskiSet.{u}) XBOOLE_1.th2 h0cl
    rw [Int_empty, XBOOLE_1.th12 XBOOLE_1.th2] at h1
    exact h1.symm

/-- Mizar `TOPS_3:15`: `A is boundary → A ∩ B is boundary`. -/
theorem th15 {X : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hAb : TOPS_1.isBoundary X A) :
    TOPS_1.isBoundary X (A ∩ B) :=
  th11 (fun x hx => hA x ((XBOOLE_0.def4 A B x).mp hx).1) hA hAb XBOOLE_1.th17

-- =========================================================================
-- Section 3: Dense subsets (Def2, Th16–Th21)
-- =========================================================================

/-- Mizar `TOPS_3:def 2`: `A is dense ↔ Cl A = X.carrier`. -/
theorem def2 {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.isDense X A ↔ PRE_TOPC.Cl X A = X.carrier := Iff.rfl

/-- Mizar `TOPS_3:16`: `[#]X` is dense. -/
theorem th16 {X : TopStruct.{u}} : TOPS_1.isDense X X.carrier := Cl_carrier

/-- Mizar `TOPS_3:17`: in a nonempty space, a dense subset is nonempty. -/
theorem th17 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}} (hd : TOPS_1.isDense X A) :
    A ≠ (∅ : TarskiSet.{u}) := by
  rintro rfl
  have h1 : PRE_TOPC.Cl X (∅ : TarskiSet.{u}) = X.carrier := hd
  rw [Cl_empty hX] at h1
  exact hne h1.symm

/-- Mizar `TOPS_3:18`: `A is dense ↔ A` is boundary`. -/
theorem th18 {X : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    TOPS_1.isDense X A ↔ TOPS_1.isBoundary X (PRE_TOPC.compl X.toOneSorted A) := by
  unfold TOPS_1.isBoundary
  rw [compl_compl hA]

/-- Mizar `TOPS_3:19`: `A is dense ↔ ∀ closed C, A ⊆ C → C = X.carrier`. -/
theorem th19 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    TOPS_1.isDense X A ↔
      ∀ C, C ⊆ X.carrier → A ⊆ C → PRE_TOPC.isClosed X C → C = X.carrier := by
  rw [th18 hA, th12 hX compl_sub, compl_compl hA]

/-- Mizar `TOPS_3:20`: `A is dense ↔ ∀ open G, Cl G = Cl (G ∩ A)`. -/
theorem th20 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    TOPS_1.isDense X A ↔
      ∀ G, G ⊆ X.carrier → PRE_TOPC.isOpen X G → PRE_TOPC.Cl X G = PRE_TOPC.Cl X (G ∩ A) := by
  constructor
  · intro hd G hG hGop
    apply subset_antisymm
    · have h1 := th3 hX hG hA
      rw [(TOPS_1.th23 hX hG).1 hGop, hd] at h1
      have hGX : G ∩ X.carrier = G := XBOOLE_1.th28 hG
      rw [hGX] at h1
      have h2 := Cl_mono (T := X) h1
      rwa [PRE_TOPC.Cl_idempotent] at h2
    · exact Cl_mono XBOOLE_1.th17
  · intro h
    have h1 := h X.carrier (fun _ hx => hx) hX.1
    rw [Cl_carrier] at h1
    have hXA : X.carrier ∩ A = A :=
      TARSKI.extensionality fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ x).mp hx).2,
        fun hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hA x hx, hx⟩⟩
    rw [hXA] at h1
    exact h1.symm

/-- Mizar `TOPS_3:21`: `A is dense → A ∪ B is dense`. -/
theorem th21 {X : TopStruct.{u}} {A B : TarskiSet.{u}} (hd : TOPS_1.isDense X A) :
    TOPS_1.isDense X (A ∪ B) :=
  subset_antisymm Cl_sub (hd ▸ Cl_mono XBOOLE_1.th7)

-- =========================================================================
-- Section 4: Nowhere dense subsets (Def3, Th22–Th30)
-- =========================================================================

/-- Mizar `TOPS_3:def 3`: `A is nowhere_dense ↔ Int (Cl A) = ∅`. -/
theorem def3 {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.isNowhereDense X A ↔ TOPS_1.Int X (PRE_TOPC.Cl X A) = (∅ : TarskiSet.{u}) :=
  def1 Cl_sub

/-- Mizar `TOPS_3:22`: `∅` is nowhere_dense. -/
theorem th22 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TOPS_1.isNowhereDense X (∅ : TarskiSet.{u}) := by
  rw [def3, Cl_empty hX, Int_empty]

/-- Mizar `TOPS_3:23`: in a nonempty space, a nowhere_dense set is not `X.carrier`. -/
theorem th23 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}}
    (hnd : TOPS_1.isNowhereDense X A) : A ≠ X.carrier := by
  rintro rfl
  have h0 := def3.mp hnd
  rw [Cl_carrier, Int_carrier hX] at h0
  exact hne h0

/-- Mizar `TOPS_3:24`: `A is nowhere_dense → Cl A is nowhere_dense`. -/
theorem th24 {X : TopStruct.{u}} {A : TarskiSet.{u}} (hnd : TOPS_1.isNowhereDense X A) :
    TOPS_1.isNowhereDense X (PRE_TOPC.Cl X A) := by
  rw [def3, PRE_TOPC.Cl_idempotent]; exact def3.mp hnd

/-- Mizar `TOPS_3:25`: in a nonempty space, a nowhere_dense set is not dense. -/
theorem th25 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}}
    (hnd : TOPS_1.isNowhereDense X A) : ¬ TOPS_1.isDense X A := by
  intro hd
  have h0 := def3.mp hnd
  rw [hd, Int_carrier hX] at h0
  exact hne h0

/-- Mizar `TOPS_3:26`: a subset of a nowhere_dense set is nowhere_dense. -/
theorem th26 {X : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hBnd : TOPS_1.isNowhereDense X B) (hAB : A ⊆ B) :
    TOPS_1.isNowhereDense X A :=
  th11 Cl_sub Cl_sub hBnd (Cl_mono hAB)

/-- Mizar `TOPS_3:27`: `A is nowhere_dense ↔ ∃ closed boundary C, A ⊆ C`. -/
theorem th27 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    TOPS_1.isNowhereDense X A ↔
      ∃ C, C ⊆ X.carrier ∧ A ⊆ C ∧ PRE_TOPC.isClosed X C ∧ TOPS_1.isBoundary X C := by
  constructor
  · intro hnd
    exact ⟨PRE_TOPC.Cl X A, Cl_sub, PRE_TOPC.th18 hA, Cl_isClosed hX, hnd⟩
  · rintro ⟨C, hC, hAC, hCcl, hCb⟩
    have hcl := Cl_mono (T := X) hAC
    rw [(PRE_TOPC.th22 hC).1 hCcl] at hcl
    exact th11 Cl_sub hC hCb hcl

/-- Mizar `TOPS_3:28`: `A is nowhere_dense ↔ ∀ nonempty open G, ∃ nonempty open H ⊆ G, A misses H`. -/
theorem th28 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    TOPS_1.isNowhereDense X A ↔
      ∀ G, G ⊆ X.carrier → G ≠ (∅ : TarskiSet.{u}) → PRE_TOPC.isOpen X G →
        ∃ H, H ⊆ X.carrier ∧ H ⊆ G ∧ H ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isOpen X H ∧ XBOOLE_0.misses A H := by
  constructor
  · intro hnd G hG hGne hGop
    have hm := (th13 hX Cl_sub).mp hnd G hG hGne hGop
    let H := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A) ∩ G
    have hHop : PRE_TOPC.isOpen X H := hX.2.2 _ G compl_sub hG (Cl_isClosed hX) hGop
    have hHsub : H ⊆ X.carrier := fun x hx => hG x ((XBOOLE_0.def4 _ G x).mp hx).2
    have hHG : H ⊆ G := fun x hx => ((XBOOLE_0.def4 _ G x).mp hx).2
    have hmiss : XBOOLE_0.misses A H := by
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
      rcases (XBOOLE_0.def4 A H x).mp hx with ⟨hxA, hxH⟩
      exact False.elim ((compl_iff.mp ((XBOOLE_0.def4 _ G x).mp hxH).1).2 (PRE_TOPC.th18 hA x hxA))
    exact ⟨H, hHsub, hHG, hm, hHop, hmiss⟩
  · intro h
    rw [def3]
    apply Classical.byContradiction; intro hne
    rcases h (TOPS_1.Int X (PRE_TOPC.Cl X A)) Int_sub hne (TOPS_1.Int_isOpen hX _) with
      ⟨H, hH, hHG, hHne, hHop, hmiss⟩
    have hAsub : A ⊆ PRE_TOPC.compl X.toOneSorted H := by
      intro x hxA
      refine compl_iff.mpr ⟨hA x hxA, fun hxH => ?_⟩
      exact not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 A H x).mpr ⟨hxA, hxH⟩)
    have hcl := Cl_mono (T := X) hAsub
    rw [(PRE_TOPC.th22 compl_sub).1 ((isClosed_compl_iff hH).mpr hHop)] at hcl
    rcases exists_mem_of_ne_empty hHne with ⟨x, hxH⟩
    exact (compl_iff.mp (hcl x (TOPS_1.th16 Cl_sub x (hHG x hxH)))).2 hxH

/-- Mizar `TOPS_3:29`: `A is nowhere_dense → A ∩ B is nowhere_dense`. -/
theorem th29 {X : TopStruct.{u}} {A B : TarskiSet.{u}} (hAnd : TOPS_1.isNowhereDense X A) :
    TOPS_1.isNowhereDense X (A ∩ B) :=
  th26 hAnd XBOOLE_1.th17

/-- Mizar `TOPS_3:30`: `A is nowhere_dense ∧ B is boundary → A ∪ B is boundary`. -/
theorem th30 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAnd : TOPS_1.isNowhereDense X A) (hBb : TOPS_1.isBoundary X B) :
    TOPS_1.isBoundary X (A ∪ B) := by
  have hAB : A ∪ B ⊆ X.carrier := fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
  rw [def1 hAB]
  have h1 := th4 hX hA hB
  rw [(def1 hB).mp hBb] at h1
  have hCl0 : PRE_TOPC.Cl X A ∪ (∅ : TarskiSet.{u}) = PRE_TOPC.Cl X A :=
    TARSKI.extensionality fun x =>
      ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim id (fun h0 => absurd h0 (not_mem_empty x)),
       fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h)⟩
  rw [hCl0] at h1
  have h2 := TOPS_1.th24 hX Int_sub (TOPS_1.Int_isOpen hX _) h1
  rw [def3.mp hAnd] at h2
  exact sub_eq_empty h2

-- =========================================================================
-- Section 5: Everywhere dense subsets and decompositions (Def4, Th31–Th52)
-- =========================================================================

/-- Mizar `TOPS_3:def 4`: `A is everywhere_dense` iff `Cl (Int A) = X.carrier`. -/
def isEverywhereDense (X : TopStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  PRE_TOPC.Cl X (TOPS_1.Int X A) = X.carrier

/-- Mizar `TOPS_3:31`: `[#]X` is everywhere_dense. -/
theorem th31 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isEverywhereDense X X.carrier := by
  unfold isEverywhereDense; rw [Int_carrier hX, Cl_carrier]

/-- Mizar `TOPS_3:32`: `A is everywhere_dense → Int A is everywhere_dense`. -/
theorem th32 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hed : isEverywhereDense X A) : isEverywhereDense X (TOPS_1.Int X A) := by
  unfold isEverywhereDense
  rw [(TOPS_1.th23 hX Int_sub).1 (TOPS_1.Int_isOpen hX A)]
  exact hed

/-- Mizar `TOPS_3:33`: every everywhere_dense subset is dense. -/
theorem th33 {X : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ X.carrier)
    (hed : isEverywhereDense X A) : TOPS_1.isDense X A :=
  subset_antisymm Cl_sub (hed ▸ Cl_mono (TOPS_1.th16 hA))

/-- Mizar `TOPS_3:34`: in a nonempty space, an everywhere_dense subset is nonempty. -/
theorem th34 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}} (hA : A ⊆ X.carrier)
    (hed : isEverywhereDense X A) : A ≠ (∅ : TarskiSet.{u}) :=
  th17 hX hne (th33 hA hed)

/-- Mizar `TOPS_3:35`: `A is everywhere_dense ↔ Int A is dense`. -/
theorem th35 {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    isEverywhereDense X A ↔ TOPS_1.isDense X (TOPS_1.Int X A) := Iff.rfl

/-- Mizar `TOPS_3:36`: open and dense implies everywhere_dense. -/
theorem th36 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hAop : PRE_TOPC.isOpen X A) (hAd : TOPS_1.isDense X A) :
    isEverywhereDense X A := by
  unfold isEverywhereDense; rw [(TOPS_1.th23 hX hA).1 hAop]; exact hAd

/-- Mizar `TOPS_3:37`: in a nonempty space, an everywhere_dense subset is not boundary. -/
theorem th37 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}} (hA : A ⊆ X.carrier)
    (hed : isEverywhereDense X A) : ¬ TOPS_1.isBoundary X A := by
  intro hb
  have h0 := (def1 hA).mp hb
  have h1 : PRE_TOPC.Cl X (TOPS_1.Int X A) = X.carrier := hed
  rw [h0, Cl_empty hX] at h1
  exact hne h1.symm

/-- Mizar `TOPS_3:38`: a superset of an everywhere_dense subset is everywhere_dense. -/
theorem th38 {X : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hed : isEverywhereDense X A) (hAB : A ⊆ B) : isEverywhereDense X B :=
  subset_antisymm Cl_sub (hed ▸ Cl_mono (Int_mono hAB))

/-- Mizar `TOPS_3:39`: `A is everywhere_dense ↔ A` is nowhere_dense`. -/
theorem th39 {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    isEverywhereDense X A ↔ TOPS_1.isNowhereDense X (PRE_TOPC.compl X.toOneSorted A) := by
  unfold isEverywhereDense
  rw [def3, TDLAT_3.th2, TDLAT_3.th3 Int_sub]
  exact th2 Cl_sub

/-- Mizar `TOPS_3:40`: `A is nowhere_dense ↔ A` is everywhere_dense`. -/
theorem th40 {X : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    TOPS_1.isNowhereDense X A ↔ isEverywhereDense X (PRE_TOPC.compl X.toOneSorted A) := by
  rw [th39, compl_compl hA]

/-- Mizar `TOPS_3:41`: `A is everywhere_dense ↔ ∃ open dense C, C ⊆ A`. -/
theorem th41 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    isEverywhereDense X A ↔
      ∃ C, C ⊆ X.carrier ∧ C ⊆ A ∧ PRE_TOPC.isOpen X C ∧ TOPS_1.isDense X C := by
  constructor
  · intro hed
    exact ⟨TOPS_1.Int X A, Int_sub, TOPS_1.th16 hA, TOPS_1.Int_isOpen hX A, hed⟩
  · rintro ⟨C, hC, hCA, hCop, hCd⟩
    exact th38 (th36 hX hC hCop hCd) hCA

/-- Mizar `TOPS_3:42`: `A is everywhere_dense ↔ ∀ proper closed F, ∃ proper closed H ⊇ F, A ∪ H = X`. -/
theorem th42 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    isEverywhereDense X A ↔
      ∀ F, F ⊆ X.carrier → F ≠ X.carrier → PRE_TOPC.isClosed X F →
        ∃ H, H ⊆ X.carrier ∧ F ⊆ H ∧ H ≠ X.carrier ∧ PRE_TOPC.isClosed X H ∧ A ∪ H = X.carrier := by
  rw [th39, th28 hX compl_sub]
  constructor
  · intro h F hF hFne hFcl
    have hGc : PRE_TOPC.compl X.toOneSorted F ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => hFne ((th2 hF).mpr h0)
    rcases h (PRE_TOPC.compl X.toOneSorted F) compl_sub hGc hFcl with ⟨K, hK, hKG, hKne, hKop, hmiss⟩
    let H := PRE_TOPC.compl X.toOneSorted K
    refine ⟨H, compl_sub, ?_, fun hHX => hKne ((th1 hK).mpr hHX), (isClosed_compl_iff hK).mpr hKop, ?_⟩
    · intro x hxF
      exact compl_iff.mpr ⟨hF x hxF, fun hxK => (compl_iff.mp (hKG x hxK)).2 hxF⟩
    · apply subset_antisymm
      · intro x hx; exact ((XBOOLE_0.def3 A H x).mp hx).elim (hA x) (compl_sub x)
      · intro x hx
        by_cases hxK : x ∈ K
        · apply (XBOOLE_0.def3 A H x).mpr; left
          apply Classical.byContradiction; intro hnxA
          exact not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ K x).mpr ⟨compl_iff.mpr ⟨hx, hnxA⟩, hxK⟩)
        · exact (XBOOLE_0.def3 A H x).mpr (Or.inr (compl_iff.mpr ⟨hx, hxK⟩))
  · intro h G hG hGne hGop
    have hFc : PRE_TOPC.compl X.toOneSorted G ≠ X.carrier :=
      fun hXeq => hGne ((th1 hG).mpr hXeq)
    rcases h (PRE_TOPC.compl X.toOneSorted G) compl_sub hFc ((isClosed_compl_iff hG).mpr hGop) with
      ⟨H, hH, hFH, hHne, hHcl, hun⟩
    let K := PRE_TOPC.compl X.toOneSorted H
    refine ⟨K, compl_sub, ?_, fun hK0 => hHne ((th2 hH).mpr hK0), hHcl, ?_⟩
    · intro x hxK
      apply Classical.byContradiction; intro hnxG
      exact (compl_iff.mp hxK).2 (hFH x (compl_iff.mpr ⟨compl_sub x hxK, hnxG⟩))
    · apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
      rcases (XBOOLE_0.def4 _ K x).mp hx with ⟨hxAc, hxK⟩
      have hxX : x ∈ X.carrier := compl_sub x hxK
      rw [← hun] at hxX
      exact False.elim (((XBOOLE_0.def3 A H x).mp hxX).elim (compl_iff.mp hxAc).2 (compl_iff.mp hxK).2)

/-- Mizar `TOPS_3:43`: `A is everywhere_dense → A ∪ B is everywhere_dense`. -/
theorem th43 {X : TopStruct.{u}} {A B : TarskiSet.{u}} (hed : isEverywhereDense X A) :
    isEverywhereDense X (A ∪ B) :=
  th38 hed XBOOLE_1.th7

/-- Mizar `TOPS_3:44`: intersection of two everywhere_dense sets is everywhere_dense. -/
theorem th44 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hAed : isEverywhereDense X A) (hBed : isEverywhereDense X B) :
    isEverywhereDense X (A ∩ B) := by
  unfold isEverywhereDense
  rw [← TOPS_1.th17 hX]
  have h1 := (th20 hX Int_sub).mp hBed (TOPS_1.Int X A) Int_sub (TOPS_1.Int_isOpen hX A)
  rw [← h1]
  exact hAed

/-- Mizar `TOPS_3:45`: `A is everywhere_dense ∧ B is dense → A ∩ B is dense`. -/
theorem th45 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAed : isEverywhereDense X A) (hBd : TOPS_1.isDense X B) :
    TOPS_1.isDense X (A ∩ B) := by
  have h1 := (th20 hX hB).mp hBd (TOPS_1.Int X A) Int_sub (TOPS_1.Int_isOpen hX A)
  rw [hAed] at h1
  apply subset_antisymm Cl_sub
  rw [h1]
  exact Cl_mono fun x hx =>
    (XBOOLE_0.def4 A B x).mpr ⟨TOPS_1.th16 hA x ((XBOOLE_0.def4 _ B x).mp hx).1, ((XBOOLE_0.def4 _ B x).mp hx).2⟩

/-- Mizar `TOPS_3:46`: `A is dense ∧ B is nowhere_dense → A \ B is dense`. -/
theorem th46 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAd : TOPS_1.isDense X A) (hBnd : TOPS_1.isNowhereDense X B) :
    TOPS_1.isDense X (A \ B) := by
  rw [sdiff_eq_inter_compl hA]
  have h1 := th45 hX compl_sub hA ((th40 hB).mp hBnd) hAd
  have hcomm : PRE_TOPC.compl X.toOneSorted B ∩ A = A ∩ PRE_TOPC.compl X.toOneSorted B :=
    TARSKI.extensionality fun x => by rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact And.comm
  rwa [hcomm] at h1

/-- Mizar `TOPS_3:47`: `A is everywhere_dense ∧ B is boundary → A \ B is dense`. -/
theorem th47 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAed : isEverywhereDense X A) (hBb : TOPS_1.isBoundary X B) :
    TOPS_1.isDense X (A \ B) := by
  rw [sdiff_eq_inter_compl hA]
  exact th45 hX hA compl_sub hAed ((th18 compl_sub).mpr (by rw [compl_compl hB]; exact hBb))

/-- Mizar `TOPS_3:48`: `A is everywhere_dense ∧ B is nowhere_dense → A \ B is everywhere_dense`. -/
theorem th48 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAed : isEverywhereDense X A) (hBnd : TOPS_1.isNowhereDense X B) :
    isEverywhereDense X (A \ B) := by
  rw [sdiff_eq_inter_compl hA]
  exact th44 hX hAed ((th40 hB).mp hBnd)

/-- Mizar `TOPS_3:49`: every everywhere_dense `D` decomposes as `C ∪ B` with `C` open dense, `B` nowhere_dense, `C misses B`. -/
theorem th49 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hDed : isEverywhereDense X D) :
    ∃ C B, C ⊆ X.carrier ∧ B ⊆ X.carrier ∧ PRE_TOPC.isOpen X C ∧ TOPS_1.isDense X C ∧
      TOPS_1.isNowhereDense X B ∧ C ∪ B = D ∧ XBOOLE_0.misses C B := by
  let C := TOPS_1.Int X D
  let B := D \ C
  have hBsub : B ⊆ X.carrier := fun x hx => hD x ((XBOOLE_0.sdiffSet_iff D C x).mp hx).1
  have hBnd : TOPS_1.isNowhereDense X B := by
    have hBC : B ⊆ PRE_TOPC.compl X.toOneSorted C := fun x hx =>
      compl_iff.mpr ⟨hBsub x hx, ((XBOOLE_0.sdiffSet_iff D C x).mp hx).2⟩
    exact th26 (th39.mp (th32 hX hDed)) hBC
  have hun : C ∪ B = D := by
    apply TARSKI.extensionality; intro x
    change x ∈ C ∪ (D \ C) ↔ x ∈ D
    rw [XBOOLE_0.def3, XBOOLE_0.def5]
    constructor
    · rintro (hxC | ⟨hxD, _⟩)
      · exact TOPS_1.th16 hD x hxC
      · exact hxD
    · intro hxD
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exact Or.inr ⟨hxD, hxC⟩
  have hmiss : XBOOLE_0.misses C B := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 C B x).mp hx with ⟨hxC, hxB⟩
    exact False.elim (((XBOOLE_0.sdiffSet_iff D C x).mp hxB).2 hxC)
  exact ⟨C, B, Int_sub, hBsub, TOPS_1.Int_isOpen hX D, hDed, hBnd, hun, hmiss⟩

/-- Mizar `TOPS_3:50`: every everywhere_dense `D` decomposes via open dense `C` and closed boundary `B`
with `C ∪ (D ∩ B) = D`, `C misses B`, `C ∪ B = X`. -/
theorem th50 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hDed : isEverywhereDense X D) :
    ∃ C B, C ⊆ X.carrier ∧ B ⊆ X.carrier ∧ PRE_TOPC.isOpen X C ∧ TOPS_1.isDense X C ∧
      PRE_TOPC.isClosed X B ∧ TOPS_1.isBoundary X B ∧ C ∪ (D ∩ B) = D ∧
      XBOOLE_0.misses C B ∧ C ∪ B = X.carrier := by
  let C := TOPS_1.Int X D
  let B := PRE_TOPC.compl X.toOneSorted C
  have hBcl : PRE_TOPC.isClosed X B := (isClosed_compl_iff Int_sub).mpr (TOPS_1.Int_isOpen hX D)
  have hBb : TOPS_1.isBoundary X B := (th18 Int_sub).mp hDed
  have hunD : C ∪ (D ∩ B) = D := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def4, compl_iff]
    constructor
    · rintro (hxC | ⟨hxD, _, _⟩)
      · exact TOPS_1.th16 hD x hxC
      · exact hxD
    · intro hxD
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exact Or.inr ⟨hxD, hD x hxD, hxC⟩
  have hmiss : XBOOLE_0.misses C B := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 C B x).mp hx with ⟨hxC, hxB⟩
    exact False.elim ((compl_iff.mp hxB).2 hxC)
  have hunX : C ∪ B = X.carrier := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, compl_iff]
    exact ⟨fun h => h.elim (Int_sub x) (fun h => h.1),
           fun hx => (Classical.em (x ∈ C)).elim Or.inl (fun hC => Or.inr ⟨hx, hC⟩)⟩
  exact ⟨C, B, Int_sub, compl_sub, TOPS_1.Int_isOpen hX D, hDed, hBcl, hBb, hunD, hmiss, hunX⟩

/-- Mizar `TOPS_3:51`: every nowhere_dense `D` decomposes as `C ∩ B` with `C` closed boundary,
`B` everywhere_dense, `C ∪ B = X`. -/
theorem th51 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hDnd : TOPS_1.isNowhereDense X D) :
    ∃ C B, C ⊆ X.carrier ∧ B ⊆ X.carrier ∧ PRE_TOPC.isClosed X C ∧ TOPS_1.isBoundary X C ∧
      isEverywhereDense X B ∧ C ∩ B = D ∧ C ∪ B = X.carrier := by
  let C := PRE_TOPC.Cl X D
  let B := D ∪ PRE_TOPC.compl X.toOneSorted C
  have hBsub : B ⊆ X.carrier := fun x hx => ((XBOOLE_0.def3 D _ x).mp hx).elim (hD x) (compl_sub x)
  have hBed : isEverywhereDense X B := by
    have h1 : isEverywhereDense X (PRE_TOPC.compl X.toOneSorted C) := (th40 Cl_sub).mp (th24 hDnd)
    exact th38 h1 fun x hx => (XBOOLE_0.def3 D _ x).mpr (Or.inr hx)
  have hin : C ∩ B = D := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def3, compl_iff]
    constructor
    · rintro ⟨hxC, hxD | ⟨_, hnxC⟩⟩
      · exact hxD
      · exact absurd hxC hnxC
    · intro hxD
      exact ⟨PRE_TOPC.th18 hD x hxD, Or.inl hxD⟩
  have hun : C ∪ B = X.carrier := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def3, compl_iff]
    exact ⟨fun h => h.elim (Cl_sub x) (fun h => h.elim (hD x) (fun h => h.1)),
           fun hx => (Classical.em (x ∈ C)).elim Or.inl (fun hC => Or.inr (Or.inr ⟨hx, hC⟩))⟩
  exact ⟨C, B, Cl_sub, hBsub, Cl_isClosed hX, hDnd, hBed, hin, hun⟩

/-- Mizar `TOPS_3:52`: every nowhere_dense `D` decomposes via closed boundary `C` and open dense `B`
with `C ∩ (D ∪ B) = D`, `C misses B`, `C ∪ B = X`. -/
theorem th52 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {D : TarskiSet.{u}}
    (hD : D ⊆ X.carrier) (hDnd : TOPS_1.isNowhereDense X D) :
    ∃ C B, C ⊆ X.carrier ∧ B ⊆ X.carrier ∧ PRE_TOPC.isClosed X C ∧ TOPS_1.isBoundary X C ∧
      PRE_TOPC.isOpen X B ∧ TOPS_1.isDense X B ∧ C ∩ (D ∪ B) = D ∧
      XBOOLE_0.misses C B ∧ C ∪ B = X.carrier := by
  let C := PRE_TOPC.Cl X D
  let B := PRE_TOPC.compl X.toOneSorted C
  have hBop : PRE_TOPC.isOpen X B := Cl_isClosed hX
  have hBd : TOPS_1.isDense X B := (th18 compl_sub).mpr (by rw [compl_compl Cl_sub]; exact hDnd)
  have hin : C ∩ (D ∪ B) = D := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def3, compl_iff]
    constructor
    · rintro ⟨hxC, hxD | ⟨_, hnxC⟩⟩
      · exact hxD
      · exact absurd hxC hnxC
    · intro hxD
      exact ⟨PRE_TOPC.th18 hD x hxD, Or.inl hxD⟩
  have hmiss : XBOOLE_0.misses C B := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 C B x).mp hx with ⟨hxC, hxB⟩
    exact False.elim ((compl_iff.mp hxB).2 hxC)
  have hun : C ∪ B = X.carrier := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, compl_iff]
    exact ⟨fun h => h.elim (Cl_sub x) (fun h => h.1),
           fun hx => (Classical.em (x ∈ C)).elim Or.inl (fun hC => Or.inr ⟨hx, hC⟩)⟩
  exact ⟨C, B, Cl_sub, compl_sub, Cl_isClosed hX, hDnd, hBop, hBd, hin, hmiss, hun⟩


-- =========================================================================
-- Section 6: Subspaces and preservation of special subsets (Th53–Th70)
-- =========================================================================

/-- Mizar `TOPS_3:53`: for a subspace `Y0` of `X`, `B ⊆ A → Cl_{Y0} B ⊆ Cl_X A`. -/
theorem th53 {X Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 X)
    {A B : TarskiSet.{u}} (hB : B ⊆ Y0.carrier) (hBA : B ⊆ A) :
    PRE_TOPC.Cl Y0 B ⊆ PRE_TOPC.Cl X A := by
  rw [PRE_TOPC.th17 hsub hB]
  exact fun x hx => Cl_mono hBA x ((XBOOLE_0.def4 _ _ x).mp hx).1

/-- Mizar `TOPS_3:54`: if `C` is closed in `X`, `C ⊆ Y0.carrier`, and `A ⊆ C`, then `Cl_X A = Cl_{Y0} A`. -/
theorem th54 {X Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 X)
    {C A : TarskiSet.{u}} (hC : C ⊆ X.carrier) (hCcl : PRE_TOPC.isClosed X C)
    (hCY : C ⊆ Y0.carrier) (hAC : A ⊆ C) :
    PRE_TOPC.Cl X A = PRE_TOPC.Cl Y0 A := by
  have hAY : A ⊆ Y0.carrier := fun x hx => hCY x (hAC x hx)
  rw [PRE_TOPC.th17 hsub hAY]
  have hcl : PRE_TOPC.Cl X A ⊆ C := by
    have h1 := Cl_mono (T := X) hAC
    rwa [(PRE_TOPC.th22 hC).1 hCcl] at h1
  exact (XBOOLE_1.th28 fun x hx => hCY x (hcl x hx)).symm

/-- Mizar `TOPS_3:55`: in a closed subspace `Y0`, `Cl_X A = Cl_{Y0} A` for `A ⊆ Y0`. -/
theorem th55 {X Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 X)
    (hYcl : PRE_TOPC.isClosed X Y0.carrier) {A : TarskiSet.{u}} (hA : A ⊆ Y0.carrier) :
    PRE_TOPC.Cl X A = PRE_TOPC.Cl Y0 A :=
  th54 hsub hsub.1 hYcl (fun _ h => h) hA

/-- Mizar `TOPS_3:56`: for a subspace `Y0` of `X`, `A ⊆ B → Int_X A ⊆ Int_{Y0} B`. -/
theorem th56 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace Y0 X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ Y0.carrier) (hAB : A ⊆ B) :
    TOPS_1.Int X A ⊆ TOPS_1.Int Y0 B := by
  have hIY : TOPS_1.Int X A ⊆ Y0.carrier := fun x hx => hB x (hAB x (TOPS_1.th16 hA x hx))
  have hIop : PRE_TOPC.isOpen Y0 (TOPS_1.Int X A) := by
    have heq : TOPS_1.Int X A ∩ Y0.carrier = TOPS_1.Int X A := XBOOLE_1.th28 hIY
    exact (hsub.2 _ hIY).mpr ⟨TOPS_1.Int X A, Int_sub, TOPS_1.Int_isOpen hX A, heq.symm⟩
  exact TOPS_1.th24 (PRE_TOPC.subSpace_isTopSpace hX hsub) hIY hIop
    fun x hx => hAB x (TOPS_1.th16 hA x hx)

/-- Mizar `TOPS_3:57`: if `C` is open in `X`, `C ⊆ Y0.carrier`, and `A ⊆ C`, then `Int_X A = Int_{Y0} A`. -/
theorem th57 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace Y0 X) {C A : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hCop : PRE_TOPC.isOpen X C) (hCY : C ⊆ Y0.carrier) (hAC : A ⊆ C) :
    TOPS_1.Int X A = TOPS_1.Int Y0 A := by
  have hAY : A ⊆ Y0.carrier := fun x hx => hCY x (hAC x hx)
  have hAX : A ⊆ X.carrier := fun x hx => hC x (hAC x hx)
  apply subset_antisymm (th56 hX hsub hAX hAY fun _ h => h)
  have hY0 := PRE_TOPC.subSpace_isTopSpace hX hsub
  have hIYop : PRE_TOPC.isOpen Y0 (TOPS_1.Int Y0 A) := TOPS_1.Int_isOpen hY0 A
  rcases (hsub.2 _ Int_sub).mp hIYop with ⟨U, hUsub, hUop, hUeq⟩
  have hIsubC : TOPS_1.Int Y0 A ⊆ C := fun x hx => hAC x (TOPS_1.th16 hAY x hx)
  have heq : TOPS_1.Int Y0 A = U ∩ C := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    constructor
    · intro hx
      have hx' : x ∈ U ∩ Y0.carrier := hUeq ▸ hx
      exact ⟨((XBOOLE_0.def4 U Y0.carrier x).mp hx').1, hIsubC x hx⟩
    · rintro ⟨hxU, hxC⟩
      rw [hUeq]; exact (XBOOLE_0.def4 U Y0.carrier x).mpr ⟨hxU, hCY x hxC⟩
  have hIXop : PRE_TOPC.isOpen X (TOPS_1.Int Y0 A) := by
    rw [heq]; exact hX.2.2 U C hUsub hC hUop hCop
  exact TOPS_1.th24 hX (fun x hx => hsub.1 x (Int_sub x hx)) hIXop (TOPS_1.th16 hAY)

/-- Mizar `TOPS_3:58`: in an open subspace `Y0`, `Int_X A = Int_{Y0} A` for `A ⊆ Y0`. -/
theorem th58 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace Y0 X) (hYop : TSEP_1.isOpenSubSpace X Y0)
    {A : TarskiSet.{u}} (hA : A ⊆ Y0.carrier) :
    TOPS_1.Int X A = TOPS_1.Int Y0 A :=
  th57 hX hsub hsub.1 ((TSEP_1.th16 hsub rfl).mp hYop) (fun _ h => h) hA

/-- Mizar `TOPS_3:59`: for a subspace `X0`, `A ⊆ B` and `A` dense in `X` implies `B` dense in `X0`. -/
theorem th59 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    {A B : TarskiSet.{u}} (hB : B ⊆ X0.carrier) (hAB : A ⊆ B) (hAd : TOPS_1.isDense X A) :
    TOPS_1.isDense X0 B := by
  unfold TOPS_1.isDense
  rw [PRE_TOPC.th17 hsub hB]
  have hBd : PRE_TOPC.Cl X B = X.carrier := subset_antisymm Cl_sub (hAd ▸ Cl_mono hAB)
  rw [hBd]
  exact TARSKI.extensionality fun x =>
    ⟨fun hx => ((XBOOLE_0.def4 _ _ x).mp hx).2,
     fun hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub.1 x hx, hx⟩⟩

/-- Mizar `TOPS_3:60`: if `A ⊆ C ⊆ X0.carrier`, then (`C` dense in `X` ∧ `A` dense in `X0`) ↔ `A` dense in `X`. -/
theorem th60 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X)
    {C A : TarskiSet.{u}} (hCX : C ⊆ X0.carrier) (hAC : A ⊆ C) :
    (TOPS_1.isDense X C ∧ TOPS_1.isDense X0 A) ↔ TOPS_1.isDense X A := by
  have hAX0 : A ⊆ X0.carrier := fun x hx => hCX x (hAC x hx)
  constructor
  · rintro ⟨hCd, hAd0⟩
    rw [TOPS_1.isDense, PRE_TOPC.th17 hsub hAX0] at hAd0
    have hX0sub : X0.carrier ⊆ PRE_TOPC.Cl X A := by
      intro x hx
      rw [← hAd0] at hx
      exact ((XBOOLE_0.def4 _ _ x).mp hx).1
    have hCsub : C ⊆ PRE_TOPC.Cl X A := fun x hx => hX0sub x (hCX x hx)
    have hcl := Cl_mono (T := X) hCsub
    rw [PRE_TOPC.Cl_idempotent, hCd] at hcl
    exact subset_antisymm Cl_sub hcl
  · intro hAd
    exact ⟨subset_antisymm Cl_sub (hAd ▸ Cl_mono hAC), th59 hsub hAX0 (fun _ h => h) hAd⟩

/-- Mizar `TOPS_3:61`: if `A ⊆ B ⊆ X0` and `A` is everywhere_dense in `X`, then `B` is everywhere_dense in `X0`. -/
theorem th61 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier) (hAB : A ⊆ B) (hAed : isEverywhereDense X A) :
    isEverywhereDense X0 B :=
  th59 hsub Int_sub (th56 hX hsub hA hB hAB) hAed

/-- Mizar `TOPS_3:62`: if `C` is open in `X`, `C ⊆ X0`, and `A ⊆ C`, then
(`C` dense in `X` ∧ `A` everywhere_dense in `X0`) ↔ `A` everywhere_dense in `X`. -/
theorem th62 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {C A : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hCop : PRE_TOPC.isOpen X C) (hCX : C ⊆ X0.carrier) (hAC : A ⊆ C) :
    (TOPS_1.isDense X C ∧ isEverywhereDense X0 A) ↔ isEverywhereDense X A := by
  have hint := th57 hX hsub hC hCop hCX hAC
  have hIA : TOPS_1.Int X A ⊆ C := fun x hx => hAC x (TOPS_1.th16 (fun y hy => hC y (hAC y hy)) x hx)
  unfold isEverywhereDense
  rw [← hint]
  exact th60 hsub hCX hIA

/-- Mizar `TOPS_3:63`: for an open subspace `X0` and `A ⊆ X0`,
(`X0.carrier` dense in `X` ∧ `A` everywhere_dense in `X0`) ↔ `A` everywhere_dense in `X`. -/
theorem th63 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hX0op : TSEP_1.isOpenSubSpace X X0)
    {A : TarskiSet.{u}} (hA : A ⊆ X0.carrier) :
    (TOPS_1.isDense X X0.carrier ∧ isEverywhereDense X0 A) ↔ isEverywhereDense X A :=
  th62 hX hsub hsub.1 ((TSEP_1.th16 hsub rfl).mp hX0op) (fun _ h => h) hA

/-- Mizar `TOPS_3:64`: if `A ⊆ C ⊆ X0`, then
(`C` everywhere_dense in `X` ∧ `A` everywhere_dense in `X0`) ↔ `A` everywhere_dense in `X`. -/
theorem th64 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {C A : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hCX : C ⊆ X0.carrier) (hAC : A ⊆ C) :
    (isEverywhereDense X C ∧ isEverywhereDense X0 A) ↔ isEverywhereDense X A := by
  have hAX0 : A ⊆ X0.carrier := fun x hx => hCX x (hAC x hx)
  have hAX : A ⊆ X.carrier := fun x hx => hC x (hAC x hx)
  constructor
  · rintro ⟨hCed, hAed0⟩
    have hIC : TOPS_1.Int X C ⊆ X0.carrier := fun x hx => hCX x (TOPS_1.th16 hC x hx)
    have hIA : TOPS_1.Int X0 A ∩ TOPS_1.Int X C ⊆ A := fun x hx =>
      TOPS_1.th16 hAX0 x ((XBOOLE_0.def4 _ _ x).mp hx).1
    have hY0 := PRE_TOPC.subSpace_isTopSpace hX hsub
    rcases (hsub.2 _ Int_sub).mp (TOPS_1.Int_isOpen hY0 A) with ⟨U, hUsub, hUop, hUeq⟩
    have heq : TOPS_1.Int X0 A ∩ TOPS_1.Int X C = U ∩ TOPS_1.Int X C := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def4]
      constructor
      · rintro ⟨hxI, hxC⟩
        have hx' : x ∈ U ∩ X0.carrier := hUeq ▸ hxI
        exact ⟨((XBOOLE_0.def4 U X0.carrier x).mp hx').1, hxC⟩
      · rintro ⟨hxU, hxC⟩
        exact ⟨hUeq.symm ▸ (XBOOLE_0.def4 U X0.carrier x).mpr ⟨hxU, hIC x hxC⟩, hxC⟩
    have hopen : PRE_TOPC.isOpen X (TOPS_1.Int X0 A ∩ TOPS_1.Int X C) := by
      rw [heq]; exact hX.2.2 U (TOPS_1.Int X C) hUsub Int_sub hUop (TOPS_1.Int_isOpen hX C)
    have hsubX : TOPS_1.Int X0 A ∩ TOPS_1.Int X C ⊆ X.carrier := fun x hx =>
      Int_sub x ((XBOOLE_0.def4 _ _ x).mp hx).2
    have hsubIA : TOPS_1.Int X0 A ∩ TOPS_1.Int X C ⊆ TOPS_1.Int X A :=
      TOPS_1.th24 hX hsubX hopen hIA
    have hdense : TOPS_1.isDense X (TOPS_1.Int X0 A ∩ TOPS_1.Int X C) := by
      have hX0d : TOPS_1.isDense X X0.carrier := subset_antisymm Cl_sub ((th33 hC hCed) ▸ Cl_mono hCX)
      have hI0d : TOPS_1.isDense X (TOPS_1.Int X0 A) := (th60 hsub (fun _ h => h) Int_sub).mp ⟨hX0d, hAed0⟩
      have h2 := th45 hX Int_sub (fun x hx => hsub.1 x (Int_sub x hx)) (th32 hX hCed) hI0d
      have hcomm : TOPS_1.Int X C ∩ TOPS_1.Int X0 A = TOPS_1.Int X0 A ∩ TOPS_1.Int X C :=
        TARSKI.extensionality fun x => by rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact And.comm
      rwa [hcomm] at h2
    exact subset_antisymm Cl_sub (hdense ▸ Cl_mono hsubIA)
  · intro hAed
    exact ⟨th38 hAed hAC, th61 hX hsub hAX hAX0 (fun _ h => h) hAed⟩

/-- Mizar `TOPS_3:65`: if `A ⊆ B ⊆ X0` and `B` is boundary in `X0`, then `A` is boundary in `X`. -/
theorem th65 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier) (hAB : A ⊆ B) (hBb : TOPS_1.isBoundary X0 B) :
    TOPS_1.isBoundary X A := by
  rw [def1 hA]
  exact sub_eq_empty ((def1 hB).mp hBb ▸ th56 hX hsub hA hB hAB)

/-- Mizar `TOPS_3:66`: if `C` is open in `X`, `C ⊆ X0`, `A ⊆ C`, and `A` is boundary in `X`,
then `A` is boundary in `X0`. -/
theorem th66 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {C A : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hCop : PRE_TOPC.isOpen X C) (hCX : C ⊆ X0.carrier)
    (hAC : A ⊆ C) (hAb : TOPS_1.isBoundary X A) :
    TOPS_1.isBoundary X0 A := by
  have hAX0 : A ⊆ X0.carrier := fun x hx => hCX x (hAC x hx)
  have hAX : A ⊆ X.carrier := fun x hx => hC x (hAC x hx)
  rw [def1 hAX0, ← th57 hX hsub hC hCop hCX hAC]
  exact (def1 hAX).mp hAb

/-- Mizar `TOPS_3:67`: in an open subspace `X0`, `A` is boundary in `X` ↔ `A` is boundary in `X0`. -/
theorem th67 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hX0op : TSEP_1.isOpenSubSpace X X0)
    {A : TarskiSet.{u}} (hA : A ⊆ X0.carrier) :
    TOPS_1.isBoundary X A ↔ TOPS_1.isBoundary X0 A :=
  ⟨th66 hX hsub hsub.1 ((TSEP_1.th16 hsub rfl).mp hX0op) (fun _ h => h) hA,
   th65 hX hsub (fun x hx => hsub.1 x (hA x hx)) hA (fun _ h => h)⟩

/-- Mizar `TOPS_3:68`: if `A ⊆ B ⊆ X0` and `B` is nowhere_dense in `X0`, then `A` is nowhere_dense in `X`. -/
theorem th68 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier) (hAB : A ⊆ B) (hBnd : TOPS_1.isNowhereDense X0 B) :
    TOPS_1.isNowhereDense X A := by
  rw [def3]
  have h1 : TOPS_1.Int X (PRE_TOPC.Cl X A) ∩ X0.carrier ⊆ TOPS_1.Int X0 (PRE_TOPC.Cl X0 B) := by
    have hsub1 : TOPS_1.Int X (PRE_TOPC.Cl X A) ∩ X0.carrier ⊆ PRE_TOPC.Cl X0 B := by
      intro x hx
      rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxI, hx0⟩
      rw [PRE_TOPC.th17 hsub hB]
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨Cl_mono hAB x (TOPS_1.th16 Cl_sub x hxI), hx0⟩
    have hsub0 : TOPS_1.Int X (PRE_TOPC.Cl X A) ∩ X0.carrier ⊆ X0.carrier :=
      fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
    have hop0 : PRE_TOPC.isOpen X0 (TOPS_1.Int X (PRE_TOPC.Cl X A) ∩ X0.carrier) :=
      (hsub.2 _ hsub0).mpr ⟨TOPS_1.Int X (PRE_TOPC.Cl X A), Int_sub, TOPS_1.Int_isOpen hX _, rfl⟩
    exact TOPS_1.th24 (PRE_TOPC.subSpace_isTopSpace hX hsub) hsub0 hop0 hsub1
  rw [def3.mp hBnd] at h1
  have hmiss : XBOOLE_0.misses A (TOPS_1.Int X (PRE_TOPC.Cl X A)) := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 A _ x).mp hx with ⟨hxA, hxI⟩
    exact h1 x ((XBOOLE_0.def4 _ _ x).mpr ⟨hxI, hB x (hAB x hxA)⟩)
  exact th7 hX hA hmiss

/-- Mizar `TOPS_3:69`: if `C` is open in `X`, `C ⊆ X0`, `A ⊆ C`, and `A` is nowhere_dense in `X`,
then `A` is nowhere_dense in `X0`. -/
theorem th69 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {C A : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hCop : PRE_TOPC.isOpen X C) (hCX : C ⊆ X0.carrier)
    (hAC : A ⊆ C) (hAnd : TOPS_1.isNowhereDense X A) :
    TOPS_1.isNowhereDense X0 A := by
  have hAX0 : A ⊆ X0.carrier := fun x hx => hCX x (hAC x hx)
  have hAX : A ⊆ X.carrier := fun x hx => hC x (hAC x hx)
  have hY0 := PRE_TOPC.subSpace_isTopSpace hX hsub
  rw [th28 hY0 hAX0]
  intro G hG hGne hGop
  rcases (hsub.2 G hG).mp hGop with ⟨U, hUsub, hUop, rfl⟩
  by_cases hhit : U ∩ C = (∅ : TarskiSet.{u})
  · refine ⟨U ∩ X0.carrier, hG, fun _ h => h, hGne, hGop, ?_⟩
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 A _ x).mp hx with ⟨hxA, hxUX0⟩
    exact hhit ▸ (XBOOLE_0.def4 U C x).mpr ⟨((XBOOLE_0.def4 U X0.carrier x).mp hxUX0).1, hAC x hxA⟩
  · have hUCop : PRE_TOPC.isOpen X (U ∩ C) := hX.2.2 U C hUsub hC hUop hCop
    have hUCsub : U ∩ C ⊆ X.carrier := fun x hx => hC x ((XBOOLE_0.def4 U C x).mp hx).2
    rcases (th28 hX hAX).mp hAnd (U ∩ C) hUCsub hhit hUCop with ⟨H, hH, hHUC, hHne, hHop, hmiss⟩
    have hHX0 : H ⊆ X0.carrier := fun x hx => hCX x ((XBOOLE_0.def4 U C x).mp (hHUC x hx)).2
    have hHUX0 : H ⊆ U ∩ X0.carrier := fun x hx =>
      (XBOOLE_0.def4 U X0.carrier x).mpr ⟨((XBOOLE_0.def4 U C x).mp (hHUC x hx)).1, hHX0 x hx⟩
    have hHop0 : PRE_TOPC.isOpen X0 H :=
      (hsub.2 H hHX0).mpr ⟨H, hH, hHop, (XBOOLE_1.th28 hHX0).symm⟩
    exact ⟨H, hHX0, hHUX0, hHne, hHop0, hmiss⟩

/-- Mizar `TOPS_3:70`: in an open subspace `X0`, `A` is nowhere_dense in `X` ↔ `A` is nowhere_dense in `X0`. -/
theorem th70 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hX0op : TSEP_1.isOpenSubSpace X X0)
    {A : TarskiSet.{u}} (hA : A ⊆ X0.carrier) :
    TOPS_1.isNowhereDense X A ↔ TOPS_1.isNowhereDense X0 A :=
  ⟨th69 hX hsub hsub.1 ((TSEP_1.th16 hsub rfl).mp hX0op) (fun _ h => h) hA,
   th68 hX hsub (fun x hx => hsub.1 x (hA x hx)) hA (fun _ h => h)⟩

-- =========================================================================
-- Section 7: TopStruct extensionality and transport (Th71–Th85)
-- =========================================================================

/-- Mizar `TOPS_3:71`: if `X1.carrier = X2.carrier`, then `C1 = C2 ↔ C1` = C2``. -/
theorem th71 {X1 X2 : STRUCT_0.OneSorted.{u}} (hcar : X1.carrier = X2.carrier)
    {C1 C2 : TarskiSet.{u}} (h1 : C1 ⊆ X1.carrier) (h2 : C2 ⊆ X2.carrier) :
    C1 = C2 ↔ PRE_TOPC.compl X1 C1 = PRE_TOPC.compl X2 C2 := by
  constructor
  · rintro rfl; unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [hcar]
  · intro heq
    apply TARSKI.extensionality; intro x
    have hmem : x ∈ PRE_TOPC.compl X1 C1 ↔ x ∈ PRE_TOPC.compl X2 C2 := by rw [heq]
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset at hmem
    rw [XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff, hcar] at hmem
    constructor
    · intro hx1
      apply Classical.byContradiction; intro hnx2
      exact (hmem.mpr ⟨hcar ▸ h1 x hx1, hnx2⟩).2 hx1
    · intro hx2
      apply Classical.byContradiction; intro hnx1
      exact (hmem.mp ⟨h2 x hx2, hnx1⟩).2 hx2

private theorem TopStruct_ext {X1 X2 : TopStruct.{u}}
    (hc : X1.carrier = X2.carrier) (ht : X1.topology = X2.topology) : X1 = X2 := by
  rcases X1 with ⟨⟨c1⟩, t1, _⟩
  rcases X2 with ⟨⟨c2⟩, t2, _⟩
  dsimp only at hc ht
  subst hc; subst ht; rfl

/-- Mizar `TOPS_3:72`: equal carriers and equal open sets imply `X1 = X2`. -/
theorem th72 {X1 X2 : TopStruct.{u}} (hcar : X1.carrier = X2.carrier)
    (hop : ∀ C, C ⊆ X1.carrier → (PRE_TOPC.isOpen X1 C ↔ PRE_TOPC.isOpen X2 C)) :
    X1 = X2 := by
  apply TopStruct_ext hcar
  apply TARSKI.extensionality; intro C
  constructor
  · intro hC
    exact (hop C ((ZFMISC_1.def1 X1.carrier C).mp (X1.topology_family C hC))).mp hC
  · intro hC
    have hCsub : C ⊆ X1.carrier := hcar ▸ (ZFMISC_1.def1 X2.carrier C).mp (X2.topology_family C hC)
    exact (hop C hCsub).mpr hC

/-- Mizar `TOPS_3:73`: equal carriers and equal closed sets imply `X1 = X2`. -/
theorem th73 {X1 X2 : TopStruct.{u}} (hcar : X1.carrier = X2.carrier)
    (hcl : ∀ C, C ⊆ X1.carrier → (PRE_TOPC.isClosed X1 C ↔ PRE_TOPC.isClosed X2 C)) :
    X1 = X2 := by
  apply th72 hcar
  intro C hC
  have hC2 : C ⊆ X2.carrier := hcar ▸ hC
  have hcEq : PRE_TOPC.compl X1.toOneSorted C = PRE_TOPC.compl X2.toOneSorted C := by
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [hcar]
  rw [← isClosed_compl_iff hC, ← isClosed_compl_iff hC2, ← hcEq]
  exact hcl (PRE_TOPC.compl X1.toOneSorted C) compl_sub

/-- Mizar `TOPS_3:74`: equal carriers and equal `Int` operators imply `X1 = X2`. -/
theorem th74 {X1 X2 : TopStruct.{u}} (hX1 : PRE_TOPC.isTopSpace X1) (hX2 : PRE_TOPC.isTopSpace X2)
    (hcar : X1.carrier = X2.carrier)
    (hint : ∀ C, C ⊆ X1.carrier → TOPS_1.Int X1 C = TOPS_1.Int X2 C) :
    X1 = X2 := by
  apply th72 hcar
  intro C hC
  have hC2 : C ⊆ X2.carrier := hcar ▸ hC
  constructor
  · intro h1
    exact (TOPS_1.th23 hX2 hC2).2 ((hint C hC).symm.trans ((TOPS_1.th23 hX1 hC).1 h1))
  · intro h2
    exact (TOPS_1.th23 hX1 hC).2 ((hint C hC).trans ((TOPS_1.th23 hX2 hC2).1 h2))

/-- Mizar `TOPS_3:75`: equal carriers and equal `Cl` operators imply `X1 = X2`. -/
theorem th75 {X1 X2 : TopStruct.{u}} (hX1 : PRE_TOPC.isTopSpace X1) (hX2 : PRE_TOPC.isTopSpace X2)
    (hcar : X1.carrier = X2.carrier)
    (hcl : ∀ C, C ⊆ X1.carrier → PRE_TOPC.Cl X1 C = PRE_TOPC.Cl X2 C) :
    X1 = X2 := by
  apply th73 hcar
  intro C hC
  have hC2 : C ⊆ X2.carrier := hcar ▸ hC
  constructor
  · intro h1
    exact (PRE_TOPC.th22 hC2).2 hX2 ((hcl C hC).symm.trans ((PRE_TOPC.th22 hC).1 h1))
  · intro h2
    exact (PRE_TOPC.th22 hC).2 hX1 ((hcl C hC).trans ((PRE_TOPC.th22 hC2).1 h2))

/-- Mizar `TOPS_3:76`: `D1 = D2 ∧ X1 = X2 → (D1 is open → D2 is open)`. -/
theorem th76 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 = D2) (hX : X1 = X2) (h : PRE_TOPC.isOpen X1 D1) : PRE_TOPC.isOpen X2 D2 := by
  cases hD; cases hX; exact h

/-- Mizar `TOPS_3:77`: `D1 = D2 ∧ X1 = X2 → Int X1 D1 = Int X2 D2`. -/
theorem th77 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 = D2) (hX : X1 = X2) : TOPS_1.Int X1 D1 = TOPS_1.Int X2 D2 := by
  cases hD; cases hX; rfl

/-- Mizar `TOPS_3:78`: `D1 ⊆ D2 ∧ X1 = X2 → Int X1 D1 ⊆ Int X2 D2`. -/
theorem th78 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 ⊆ D2) (hX : X1 = X2) : TOPS_1.Int X1 D1 ⊆ TOPS_1.Int X2 D2 := by
  cases hX; exact Int_mono hD

/-- Mizar `TOPS_3:79`: `D1 = D2 ∧ X1 = X2 → (D1 is closed → D2 is closed)`. -/
theorem th79 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 = D2) (hX : X1 = X2) (h : PRE_TOPC.isClosed X1 D1) : PRE_TOPC.isClosed X2 D2 := by
  cases hD; cases hX; exact h

/-- Mizar `TOPS_3:80`: `D1 = D2 ∧ X1 = X2 → Cl X1 D1 = Cl X2 D2`. -/
theorem th80 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 = D2) (hX : X1 = X2) : PRE_TOPC.Cl X1 D1 = PRE_TOPC.Cl X2 D2 := by
  cases hD; cases hX; rfl

/-- Mizar `TOPS_3:81`: `D1 ⊆ D2 ∧ X1 = X2 → Cl X1 D1 ⊆ Cl X2 D2`. -/
theorem th81 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 ⊆ D2) (hX : X1 = X2) : PRE_TOPC.Cl X1 D1 ⊆ PRE_TOPC.Cl X2 D2 := by
  cases hX; exact Cl_mono hD

/-- Mizar `TOPS_3:82`: `D2 ⊆ D1 ∧ X1 = X2 → (D1 is boundary → D2 is boundary)`. -/
theorem th82 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ X1.carrier) (hD : D2 ⊆ D1) (hX : X1 = X2) (hb : TOPS_1.isBoundary X1 D1) :
    TOPS_1.isBoundary X2 D2 := by
  cases hX; exact th11 (fun x hx => h1 x (hD x hx)) h1 hb hD

/-- Mizar `TOPS_3:83`: `D1 ⊆ D2 ∧ X1 = X2 → (D1 is dense → D2 is dense)`. -/
theorem th83 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 ⊆ D2) (hX : X1 = X2) (hd : TOPS_1.isDense X1 D1) :
    TOPS_1.isDense X2 D2 := by
  cases hX; exact subset_antisymm Cl_sub (hd ▸ Cl_mono hD)

/-- Mizar `TOPS_3:84`: `D2 ⊆ D1 ∧ X1 = X2 → (D1 is nowhere_dense → D2 is nowhere_dense)`. -/
theorem th84 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D2 ⊆ D1) (hX : X1 = X2) (hnd : TOPS_1.isNowhereDense X1 D1) :
    TOPS_1.isNowhereDense X2 D2 := by
  cases hX; exact th26 hnd hD

/-- Mizar `TOPS_3:85`: `D1 ⊆ D2 ∧ X1 = X2 → (D1 is everywhere_dense → D2 is everywhere_dense)`. -/
theorem th85 {X1 X2 : TopStruct.{u}} {D1 D2 : TarskiSet.{u}}
    (hD : D1 ⊆ D2) (hX : X1 = X2) (hed : isEverywhereDense X1 D1) :
    isEverywhereDense X2 D2 := by
  cases hX; exact th38 hed hD

end TOPS_3

