/-
Copyright (c) 1991-2012 Association of Mizar Users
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
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CONNSP_1

/-!
# CONNSP_2 — Locally Connected Spaces

1–1 translation of Mizar's `CONNSP_2` (`vendor/mml/connsp_2.miz`,
*Locally Connected Spaces*, by Beata Padlewska).

Covers:
- Definitions `Def1`–`Def7`: `isNeighborhoodOfPoint`, `isNeighborhoodOfSet`,
  `isLocallyConnectedIn`, `isLocallyConnected`, `isSubsetLocallyConnectedIn`,
  `isSubsetLocallyConnected`, `qComponentOf`.
- All 29 theorems (`th1`–`th29`).
-/

@[expose] public section

namespace CONNSP_2

open XBOOLE_0
open PRE_TOPC (TopStruct)

/-! ## Private Helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ A := by
  refine Classical.byContradiction fun hno => h ?_
  apply eq_of_sub _ XBOOLE_1.th2
  intro x hx; exact False.elim (hno ⟨x, hx⟩)

private theorem misses_iff {A B : TarskiSet.{u}} :
    XBOOLE_0.misses A B ↔ ∀ x, x ∈ A → x ∉ B := by
  constructor
  · intro hm x hxA hxB
    exact (XBOOLE_0.empty_iff x).mp (hm ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩)
  · intro hall
    apply eq_of_sub _ XBOOLE_1.th2
    intro x hx
    rcases (XBOOLE_0.def4 A B x).mp hx with ⟨hxA, hxB⟩
    exact False.elim (hall x hxA hxB)

private theorem meets_iff {A B : TarskiSet.{u}} :
    XBOOLE_0.meets A B ↔ ∃ x, x ∈ A ∧ x ∈ B := by
  unfold XBOOLE_0.meets
  constructor
  · intro h
    rcases nonempty_exists h with ⟨x, hx⟩
    exact ⟨x, (XBOOLE_0.def4 A B x).mp hx⟩
  · rintro ⟨x, hxA, hxB⟩ h
    exact (XBOOLE_0.empty_iff x).mp (h ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩)

private theorem compl_sub {X A : TarskiSet.{u}} :
    XBOOLE_0.sdiffSet X A ⊆ X :=
  fun x hx => ((XBOOLE_0.def5 X A x).mp hx).1

private theorem compl_invol {X A : TarskiSet.{u}} (hA : A ⊆ X) :
    XBOOLE_0.sdiffSet X (XBOOLE_0.sdiffSet X A) = A := by
  apply eq_of_sub
  · intro x hx
    rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxX, hnot⟩
    exact Classical.byContradiction fun hxA => hnot ((XBOOLE_0.def5 _ _ x).mpr ⟨hxX, hxA⟩)
  · intro x hxA
    exact (XBOOLE_0.def5 _ _ x).mpr ⟨hA x hxA, fun h => ((XBOOLE_0.def5 _ _ x).mp h).2 hxA⟩

private theorem isOpen_in_open_subSpace {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {B A : TarskiSet.{u}} (hB : B ⊆ X.carrier) (hBop : PRE_TOPC.isOpen X B)
    (hAB : A ⊆ B) (hAop : PRE_TOPC.isOpen (PRE_TOPC.restrictTop X B) A) :
    PRE_TOPC.isOpen X A := by
  have hsub := PRE_TOPC.restrictTop_isSubSpace (T := X) hB
  rcases (TOPS_2.th24 hsub hAB).mp hAop with ⟨G, hGsub, hGop, hAGB⟩
  have hAeq : A = G ∩ B := hAGB.symm
  rw [hAeq]
  exact hX.2.2 G B hGsub hB hGop hBop

private theorem isOpen_of_sub_open_subSpace {X : TopStruct.{u}}
    {B A : TarskiSet.{u}} (hB : B ⊆ X.carrier)
    (hAB : A ⊆ B) (hAop : PRE_TOPC.isOpen X A) :
    PRE_TOPC.isOpen (PRE_TOPC.restrictTop X B) A :=
  TOPS_2.th25 (PRE_TOPC.restrictTop_isSubSpace (T := X) hB) hAB hAop

private theorem whole_isOpen {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isOpen X X.carrier :=
  hX.1

private theorem whole_isClosed {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isClosed X X.carrier := by
  unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
  have h0 : XBOOLE_0.sdiffSet X.carrier X.carrier = (∅ : TarskiSet.{u}) :=
    XBOOLE_1.th37.mpr (fun _ hz => hz)
  rw [h0]
  exact PRE_TOPC.th1 hX

private theorem Int_whole {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    TOPS_1.Int X X.carrier = X.carrier :=
  (TOPS_1.th23 hX (fun _ hx => hx)).1 (whole_isOpen hX)

private theorem Cl_isClosed {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (_hA : A ⊆ X.carrier) :
    PRE_TOPC.isClosed X (PRE_TOPC.Cl X A) := by
  have hsub : PRE_TOPC.Cl X A ⊆ X.carrier := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  refine (PRE_TOPC.th22 hsub).2 hX (eq_of_sub ?_ (PRE_TOPC.th18 hsub))
  intro x hx
  have hxX : x ∈ X.carrier := ((AXIOMS.sep_iff _ _ x).mp hx).1
  refine (PRE_TOPC.th24 (SUBSET_1.isElement_of hxX)).mpr ⟨fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxX), fun G hGsub hGop hxG => ?_⟩
  have hGmeetsCl := ((PRE_TOPC.th24 (SUBSET_1.isElement_of hxX)).mp hx).2 G hGsub hGop hxG
  rcases meets_iff.mp hGmeetsCl with ⟨y, hyCl, hyG⟩
  have hyX : y ∈ X.carrier := hGsub y hyG
  exact ((PRE_TOPC.th24 (SUBSET_1.isElement_of hyX)).mp hyCl).2 G hGsub hGop hyG

private theorem Cl_sub {X : TopStruct.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.Cl X A ⊆ X.carrier :=
  fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1

/-! ## Neighborhoods (`Def1`–`Def2`, `Th1`–`Th10`, `Th27`–`Th29`) -/

/-- Mizar `CONNSP_2:def 1`: `A is a_neighborhood of x` iff `A ⊆ [#]X ∧ x ∈ Int A`. -/
def isNeighborhoodOfPoint (X : TopStruct.{u}) (x A : TarskiSet.{u}) : Prop :=
  A ⊆ X.carrier ∧ x ∈ TOPS_1.Int X A

theorem def1 (X : TopStruct.{u}) (x A : TarskiSet.{u}) :
    isNeighborhoodOfPoint X x A ↔ A ⊆ X.carrier ∧ x ∈ TOPS_1.Int X A :=
  Iff.rfl

theorem neighborhoodOfPoint_exists {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    ∃ A, isNeighborhoodOfPoint X x A :=
  ⟨X.carrier, fun _ hz => hz, by rw [Int_whole hX]; exact hx⟩

/-- Mizar `CONNSP_2:def 2`: `U is a_neighborhood of A` iff `U ⊆ [#]X ∧ A ⊆ Int U`. -/
def isNeighborhoodOfSet (X : TopStruct.{u}) (A U : TarskiSet.{u}) : Prop :=
  U ⊆ X.carrier ∧ A ⊆ TOPS_1.Int X U

theorem def2 (X : TopStruct.{u}) (A U : TarskiSet.{u}) :
    isNeighborhoodOfSet X A U ↔ U ⊆ X.carrier ∧ A ⊆ TOPS_1.Int X U :=
  Iff.rfl

theorem neighborhoodOfSet_exists {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    ∃ U, isNeighborhoodOfSet X A U :=
  ⟨X.carrier, fun _ hz => hz, by rw [Int_whole hX]; exact hA⟩

/-- Mizar `CONNSP_2:1`: if `A` and `B` are neighborhoods of `x`, so is `A ∪ B`. -/
theorem th1 {X : TopStruct.{u}} {x A B : TarskiSet.{u}}
    (hA : isNeighborhoodOfPoint X x A) (hB : isNeighborhoodOfPoint X x B) :
    isNeighborhoodOfPoint X x (A ∪ B) := by
  refine ⟨fun z hz => ((XBOOLE_0.def3 A B z).mp hz).elim (hA.1 z) (hB.1 z), ?_⟩
  exact TOPS_1.th19 (fun z hz => (XBOOLE_0.def3 A B z).mpr (Or.inl hz)) x hA.2

/-- Mizar `CONNSP_2:2`: `A` and `B` are neighborhoods of `x` iff `A ∩ B` is. -/
theorem th2 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) :
    (isNeighborhoodOfPoint X x A ∧ isNeighborhoodOfPoint X x B) ↔
      isNeighborhoodOfPoint X x (A ∩ B) := by
  constructor
  · rintro ⟨⟨_, hxA⟩, ⟨_, hxB⟩⟩
    refine ⟨fun z hz => hA z ((XBOOLE_0.def4 A B z).mp hz).1, ?_⟩
    rw [← TOPS_1.th17 hX]
    exact (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hxB⟩
  · rintro ⟨_, hxAB⟩
    rw [← TOPS_1.th17 hX] at hxAB
    rcases (XBOOLE_0.def4 _ _ x).mp hxAB with ⟨hxA, hxB⟩
    exact ⟨⟨hA, hxA⟩, ⟨hB, hxB⟩⟩

/-- Mizar `CONNSP_2:3`: an open set containing `x` is a neighborhood of `x`. -/
theorem th3 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {U1 x : TarskiSet.{u}}
    (hU1 : U1 ⊆ X.carrier) (hop : PRE_TOPC.isOpen X U1) (hx : x ∈ U1) :
    isNeighborhoodOfPoint X x U1 :=
  ⟨hU1, by rw [(TOPS_1.th23 hX hU1).1 hop]; exact hx⟩

/-- Mizar `CONNSP_2:4`: if `U1` is a neighborhood of `x`, then `x ∈ U1`. -/
theorem th4 {X : TopStruct.{u}} {U1 x : TarskiSet.{u}}
    (hU1 : isNeighborhoodOfPoint X x U1) :
    x ∈ U1 :=
  TOPS_1.th16 hU1.1 x hU1.2

/-- Mizar `CONNSP_2:5`: every neighborhood of `x` contains an open nonempty neighborhood of `x`. -/
theorem th5 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {U1 x : TarskiSet.{u}}
    (hU1 : isNeighborhoodOfPoint X x U1) :
    ∃ V, V ≠ (∅ : TarskiSet.{u}) ∧ isNeighborhoodOfPoint X x V ∧ PRE_TOPC.isOpen X V ∧ V ⊆ U1 := by
  rcases (TOPS_1.th22 hX hU1.1).mp hU1.2 with ⟨V, hVsub, hVop, hVU, hxV⟩
  exact ⟨V, fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxV), th3 hX hVsub hVop hxV, hVop, hVU⟩

/-- Mizar `CONNSP_2:6`: `U1` is a neighborhood of `x` iff `∃ open V ⊆ U1, x ∈ V`. -/
theorem th6 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {U1 x : TarskiSet.{u}}
    (hU1 : U1 ⊆ X.carrier) :
    isNeighborhoodOfPoint X x U1 ↔
      ∃ V, V ⊆ X.carrier ∧ PRE_TOPC.isOpen X V ∧ V ⊆ U1 ∧ x ∈ V := by
  constructor
  · intro h
    exact (TOPS_1.th22 hX hU1).mp h.2
  · rintro ⟨V, hVsub, hVop, hVU, hxV⟩
    exact ⟨hU1, (TOPS_1.th22 hX hU1).mpr ⟨V, hVsub, hVop, hVU, hxV⟩⟩

/-- Mizar `CONNSP_2:7`: `U1` is open iff every `x ∈ U1` has a neighborhood contained in `U1`. -/
theorem th7 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {U1 : TarskiSet.{u}}
    (hU1 : U1 ⊆ X.carrier) :
    PRE_TOPC.isOpen X U1 ↔
      ∀ x, x ∈ U1 → ∃ A, isNeighborhoodOfPoint X x A ∧ A ⊆ U1 := by
  constructor
  · intro hop x hx
    exact ⟨U1, th3 hX hU1 hop hx, fun _ hz => hz⟩
  · intro hall
    refine (TOPS_1.th23 hX hU1).2 (eq_of_sub (TOPS_1.th16 hU1) fun x hx => ?_)
    rcases hall x hx with ⟨A, hAnbd, hAU⟩
    exact TOPS_1.th19 hAU x hAnbd.2

/-- Mizar `CONNSP_2:8`: `V` is a neighborhood of `{x}` iff `V` is a neighborhood of `x`. -/
theorem th8 {X : TopStruct.{u}} {x V : TarskiSet.{u}} :
    isNeighborhoodOfSet X (TARSKI.singleton x) V ↔ isNeighborhoodOfPoint X x V := by
  constructor
  · rintro ⟨hV, hsub⟩
    exact ⟨hV, hsub x ((TARSKI.def1 x x).mpr rfl)⟩
  · rintro ⟨hV, hx⟩
    exact ⟨hV, fun z hz => (TARSKI.def1 x z).mp hz ▸ hx⟩

/-- Mizar `CONNSP_2:9`: a neighborhood in an open subspace `X|B` is a neighborhood in `X`. -/
theorem th9 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {B x A : TarskiSet.{u}} (hB : B ⊆ X.carrier) (hBop : PRE_TOPC.isOpen X B)
    (hA : isNeighborhoodOfPoint (PRE_TOPC.restrictTop X B) x A) :
    isNeighborhoodOfPoint X x A := by
  have hXB := PRE_TOPC.restrictTop_isTopSpace hX hB
  rcases (th6 hXB hA.1).mp hA with ⟨V, hVsub, hVop, hVA, hxV⟩
  have hVopX : PRE_TOPC.isOpen X V := isOpen_in_open_subSpace hX hB hBop hVsub hVop
  exact (th6 hX (fun z hz => hB z (hA.1 z hz))).mpr
    ⟨V, fun z hz => hB z (hVsub z hz), hVopX, hVA, hxV⟩

/-- Mizar `CONNSP_2:10`: a neighborhood in `X` contained in `B` is a neighborhood in `X|B`. -/
theorem th10 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {B x A : TarskiSet.{u}} (hB : B ⊆ X.carrier) (hAB : A ⊆ B)
    (hA : isNeighborhoodOfPoint X x A) :
    isNeighborhoodOfPoint (PRE_TOPC.restrictTop X B) x A := by
  have hXB := PRE_TOPC.restrictTop_isTopSpace hX hB
  rcases (th6 hX hA.1).mp hA with ⟨V, _, hVop, hVA, hxV⟩
  have hVB : V ⊆ B := fun z hz => hAB z (hVA z hz)
  have hVopB : PRE_TOPC.isOpen (PRE_TOPC.restrictTop X B) V :=
    isOpen_of_sub_open_subSpace hB hVB hVop
  exact (th6 hXB hAB).mpr ⟨V, hVB, hVopB, hVA, hxV⟩

/-! ## Components in Subspaces (`Th11`–`Th12`) -/

/-- Mizar `CONNSP_2:11`: if `A` is a component of `X` and `A ⊆ B`, then `A` is a component of `B`. -/
theorem th11 {X : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hB : B ⊆ X.carrier) (hAc : CONNSP_1.isComponent X A) (hAB : A ⊆ B) :
    CONNSP_1.isComponentOf X B A := by
  have hsub := PRE_TOPC.restrictTop_isSubSpace (T := X) hB
  refine ⟨hAB, (CONNSP_1.th23 hsub hAB).mp hAc.1, fun C hCB hCc hAC => ?_⟩
  have hCX : C ⊆ X.carrier := fun z hz => hB z (hCB z hz)
  have hCcX : CONNSP_1.isConnected X C := (CONNSP_1.th23 hsub hCB).mpr hCc
  exact hAc.2 C hCX hCcX hAC

/-- Mizar `CONNSP_2:12`: for a subspace `X1` of `X` and `x ∈ X1`, `Component_of x (in X1) ⊆ Component_of x (in X)`. -/
theorem th12 {X X1 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X1 X)
    {x : TarskiSet.{u}} (hx1 : x ∈ X1.carrier) :
    CONNSP_1.ComponentOf X1 x ⊆ CONNSP_1.ComponentOf X x := by
  have hx : x ∈ X.carrier := PRE_TOPC.th11 hsub (fun _ hz => hz) x hx1
  have hC1sub : CONNSP_1.ComponentOf X1 x ⊆ X1.carrier := CONNSP_1.ComponentOf_isSubset X1 x
  have hC1subX : CONNSP_1.ComponentOf X1 x ⊆ X.carrier := PRE_TOPC.th11 hsub hC1sub
  have hC1connX : CONNSP_1.isConnected X (CONNSP_1.ComponentOf X1 x) :=
    (CONNSP_1.th23 hsub hC1sub).mpr (CONNSP_1.ComponentOf_isConnected hx1)
  have hCcomp : CONNSP_1.isComponent X (CONNSP_1.ComponentOf X x) :=
    CONNSP_1.ComponentOf_isComponent hx
  rcases CONNSP_1.th36 hC1subX (CONNSP_1.ComponentOf_isSubset X x) hC1connX hCcomp with hmiss | hle
  · exact False.elim (misses_iff.mp hmiss x (CONNSP_1.th38 hx1) (CONNSP_1.th38 hx))
  · exact hle

/-! ## Local Connectedness (`Def3`–`Def6`, `Th13`–`Th19`) -/

/-- Mizar `CONNSP_2:def 3`: `X is_locally_connected_in x`. -/
def isLocallyConnectedIn (X : TopStruct.{u}) (x : TarskiSet.{u}) : Prop :=
  ∀ U1, isNeighborhoodOfPoint X x U1 →
    ∃ V, isNeighborhoodOfPoint X x V ∧ CONNSP_1.isConnected X V ∧ V ⊆ U1

theorem def3 (X : TopStruct.{u}) (x : TarskiSet.{u}) :
    isLocallyConnectedIn X x ↔
      ∀ U1, isNeighborhoodOfPoint X x U1 →
        ∃ V, isNeighborhoodOfPoint X x V ∧ CONNSP_1.isConnected X V ∧ V ⊆ U1 :=
  Iff.rfl

/-- Mizar `CONNSP_2:def 4`: `X is locally_connected`. -/
def isLocallyConnected (X : TopStruct.{u}) : Prop :=
  ∀ x, x ∈ X.carrier → isLocallyConnectedIn X x

theorem def4 (X : TopStruct.{u}) :
    isLocallyConnected X ↔ ∀ x, x ∈ X.carrier → isLocallyConnectedIn X x :=
  Iff.rfl

/-- Mizar `CONNSP_2:def 5`: `A is_locally_connected_in x`. -/
def isSubsetLocallyConnectedIn (X : TopStruct.{u}) (A x : TarskiSet.{u}) : Prop :=
  ∀ B, A = B → B ≠ (∅ : TarskiSet.{u}) → B ⊆ X.carrier →
    x ∈ B ∧ isLocallyConnectedIn (PRE_TOPC.restrictTop X B) x

theorem def5 (X : TopStruct.{u}) (A x : TarskiSet.{u}) :
    isSubsetLocallyConnectedIn X A x ↔
      ∀ B, A = B → B ≠ (∅ : TarskiSet.{u}) → B ⊆ X.carrier →
        x ∈ B ∧ isLocallyConnectedIn (PRE_TOPC.restrictTop X B) x :=
  Iff.rfl

/-- Mizar `CONNSP_2:def 6`: `A is locally_connected` iff `X|A is locally_connected`. -/
def isSubsetLocallyConnected (X : TopStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  isLocallyConnected (PRE_TOPC.restrictTop X A)

theorem def6 (X : TopStruct.{u}) (A : TarskiSet.{u}) :
    isSubsetLocallyConnected X A ↔ isLocallyConnected (PRE_TOPC.restrictTop X A) :=
  Iff.rfl

/-- Mizar `CONNSP_2:13`: `X` is locally connected at `x` iff for every neighborhood `V` of `x`,
the component `S` of `V` containing `x` is a neighborhood of `x`. -/
theorem th13 {X : TopStruct.{u}} (_hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}} :
    isLocallyConnectedIn X x ↔
      ∀ V S, isNeighborhoodOfPoint X x V → CONNSP_1.isComponentOf X V S → x ∈ S →
        isNeighborhoodOfPoint X x S := by
  constructor
  · intro hlc V S hVnbd hScomp hxS
    rcases hlc V hVnbd with ⟨W, hWnbd, hWconn, hWV⟩
    have hsub := PRE_TOPC.restrictTop_isSubSpace (T := X) hVnbd.1
    have hWconnV : CONNSP_1.isConnected (PRE_TOPC.restrictTop X V) W :=
      (CONNSP_1.th23 hsub hWV).mp hWconn
    rcases CONNSP_1.th36 hWV hScomp.1 hWconnV hScomp.2 with hmiss | hWS
    · exact False.elim (misses_iff.mp hmiss x (th4 hWnbd) hxS)
    · exact ⟨fun z hz => hVnbd.1 z (hScomp.1 z hz), TOPS_1.th19 hWS x hWnbd.2⟩
  · intro hall U1 hU1
    have hsub := PRE_TOPC.restrictTop_isSubSpace (T := X) hU1.1
    have hxU1 : x ∈ U1 := th4 hU1
    let S := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X U1) x
    have hSsub : S ⊆ U1 := CONNSP_1.ComponentOf_isSubset (PRE_TOPC.restrictTop X U1) x
    have hScomp : CONNSP_1.isComponentOf X U1 S :=
      ⟨hSsub, CONNSP_1.ComponentOf_isComponent hxU1⟩
    have hxS : x ∈ S := CONNSP_1.th38 hxU1
    have hSnbd : isNeighborhoodOfPoint X x S := hall U1 S hU1 hScomp hxS
    have hSconn : CONNSP_1.isConnected X S :=
      (CONNSP_1.th23 hsub hSsub).mpr (CONNSP_1.ComponentOf_isConnected hxU1)
    exact ⟨S, hSnbd, hSconn, hSsub⟩

/-- Mizar `CONNSP_2:14`: `X` is locally connected at `x` iff for every open `U1 ∋ x`,
`x ∈ Int (Component_of x in X|U1)`. -/
theorem th14 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}} :
    isLocallyConnectedIn X x ↔
      ∀ U1, U1 ≠ (∅ : TarskiSet.{u}) → U1 ⊆ X.carrier → PRE_TOPC.isOpen X U1 → x ∈ U1 →
        x ∈ TOPS_1.Int X (CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X U1) x) := by
  constructor
  · intro hlc U1 _ hU1 hU1op hxU1
    let S := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X U1) x
    have hScomp : CONNSP_1.isComponentOf X U1 S :=
      ⟨CONNSP_1.ComponentOf_isSubset _ x, CONNSP_1.ComponentOf_isComponent hxU1⟩
    exact ((th13 hX).mp hlc U1 S (th3 hX hU1 hU1op hxU1) hScomp (CONNSP_1.th38 hxU1)).2
  · intro hall U1 hU1
    rcases th5 hX hU1 with ⟨W, hWne, hWnbd, hWop, hWU1⟩
    have hxW : x ∈ W := th4 hWnbd
    have hsub := PRE_TOPC.restrictTop_isSubSpace (T := X) hWnbd.1
    let S := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X W) x
    have hSsubW : S ⊆ W := CONNSP_1.ComponentOf_isSubset _ x
    have hSsubX : S ⊆ X.carrier := fun z hz => hWnbd.1 z (hSsubW z hz)
    have hxIntS : x ∈ TOPS_1.Int X S := hall W hWne hWnbd.1 hWop hxW
    have hSconn : CONNSP_1.isConnected X S :=
      (CONNSP_1.th23 hsub hSsubW).mpr (CONNSP_1.ComponentOf_isConnected hxW)
    exact ⟨S, ⟨hSsubX, hxIntS⟩, hSconn, fun z hz => hWU1 z (hSsubW z hz)⟩

/-- Mizar `CONNSP_2:15`: in a locally connected space, every component is open. -/
theorem th15 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hlc : isLocallyConnected X) {S : TarskiSet.{u}}
    (hS : S ⊆ X.carrier) (hSc : CONNSP_1.isComponent X S) :
    PRE_TOPC.isOpen X S := by
  refine (th7 hX hS).mpr fun x hxS => ?_
  have hxX : x ∈ X.carrier := hS x hxS
  have hWnbd : isNeighborhoodOfPoint X x X.carrier :=
    th3 hX (fun _ hz => hz) (whole_isOpen hX) hxX
  have hScompW : CONNSP_1.isComponentOf X X.carrier S :=
    th11 (fun _ hz => hz) hSc hS
  exact ⟨S, (th13 hX).mp (hlc x hxX) X.carrier S hWnbd hScompW hxS, fun _ hz => hz⟩

/-- Mizar `CONNSP_2:16`: if `X` is locally connected at `x` and `A` is open with `x ∈ A`,
then `A` is locally connected at `x`. -/
theorem th16 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x A : TarskiSet.{u}}
    (hlc : isLocallyConnectedIn X x) (hA : A ⊆ X.carrier)
    (hAop : PRE_TOPC.isOpen X A) (hxA : x ∈ A) :
    isSubsetLocallyConnectedIn X A x := by
  intro B hAB _ _
  subst hAB
  refine ⟨hxA, fun U1 hU1 => ?_⟩
  have hU1X : isNeighborhoodOfPoint X x U1 := th9 hX hA hAop hU1
  rcases hlc U1 hU1X with ⟨V, hVnbdX, hVconnX, hVU1⟩
  have hVA : V ⊆ A := fun z hz => hU1.1 z (hVU1 z hz)
  have hVnbdA : isNeighborhoodOfPoint (PRE_TOPC.restrictTop X A) x V :=
    th10 hX hA hVA hVnbdX
  have hVconnA : CONNSP_1.isConnected (PRE_TOPC.restrictTop X A) V :=
    (CONNSP_1.th23 (PRE_TOPC.restrictTop_isSubSpace (T := X) hA) hVA).mp hVconnX
  exact ⟨V, hVnbdA, hVconnA, hVU1⟩

/-- Mizar `CONNSP_2:17`: every open subset of a locally connected space is locally connected. -/
theorem th17 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hlc : isLocallyConnected X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hAop : PRE_TOPC.isOpen X A) :
    isSubsetLocallyConnected X A := by
  intro x hxA
  by_cases hAne : A = (∅ : TarskiSet.{u})
  · exact False.elim ((XBOOLE_0.empty_iff x).mp (hAne ▸ hxA))
  · exact (th16 hX (hlc x (hA x hxA)) hA hAop hxA A rfl hAne hA).2

/-- Mizar `CONNSP_2:18`: `X` is locally connected iff every component of every open set is open. -/
theorem th18 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isLocallyConnected X ↔
      ∀ A B, A ≠ (∅ : TarskiSet.{u}) → A ⊆ X.carrier → PRE_TOPC.isOpen X A →
        CONNSP_1.isComponentOf X A B → PRE_TOPC.isOpen X B := by
  constructor
  · intro hlc A B _ hA hAop hBcomp
    have hXA := PRE_TOPC.restrictTop_isTopSpace hX hA
    have hAlc : isLocallyConnected (PRE_TOPC.restrictTop X A) := th17 hX hlc hA hAop
    have hBopA : PRE_TOPC.isOpen (PRE_TOPC.restrictTop X A) B :=
      th15 hXA hAlc hBcomp.1 hBcomp.2
    exact isOpen_in_open_subSpace hX hA hAop hBcomp.1 hBopA
  · intro hall x _
    refine (th14 hX).mpr fun U1 hU1ne hU1 hU1op hxU1 => ?_
    let S := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X U1) x
    have hSsubU1 : S ⊆ U1 := CONNSP_1.ComponentOf_isSubset _ x
    have hSsubX : S ⊆ X.carrier := fun z hz => hU1 z (hSsubU1 z hz)
    have hScomp : CONNSP_1.isComponentOf X U1 S :=
      ⟨hSsubU1, CONNSP_1.ComponentOf_isComponent hxU1⟩
    have hSop : PRE_TOPC.isOpen X S := hall U1 S hU1ne hU1 hU1op hScomp
    rw [(TOPS_1.th23 hX hSsubX).1 hSop]
    exact CONNSP_1.th38 hxU1

/-- Mizar `CONNSP_2:19`: in a locally connected space, every nonempty connected open subset `C`
of `X|E` has the form `E ∩ H` for a connected open subset `H` of `X`. -/
theorem th19 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hlc : isLocallyConnected X) {E C : TarskiSet.{u}}
    (_hEne : E ≠ (∅ : TarskiSet.{u})) (hE : E ⊆ X.carrier)
    (hCne : C ≠ (∅ : TarskiSet.{u})) (hCE : C ⊆ E)
    (hCconn : CONNSP_1.isConnected (PRE_TOPC.restrictTop X E) C)
    (hCop : PRE_TOPC.isOpen (PRE_TOPC.restrictTop X E) C) :
    ∃ H, H ⊆ X.carrier ∧ PRE_TOPC.isOpen X H ∧ CONNSP_1.isConnected X H ∧ C = E ∩ H := by
  have hsubE := PRE_TOPC.restrictTop_isSubSpace (T := X) hE
  rcases (TOPS_2.th24 hsubE hCE).mp hCop with ⟨G, hGsub, hGop, hCGE⟩
  rcases nonempty_exists hCne with ⟨x, hxC⟩
  have hxG : x ∈ G := ((XBOOLE_0.def4 G E x).mp (hCGE ▸ hxC)).1
  have hGne : G ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxG)
  have hsubG := PRE_TOPC.restrictTop_isSubSpace (T := X) hGsub
  let H := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X G) x
  have hHG : H ⊆ G := CONNSP_1.ComponentOf_isSubset _ x
  have hHX : H ⊆ X.carrier := fun z hz => hGsub z (hHG z hz)
  have hHcomp : CONNSP_1.isComponentOf X G H := ⟨hHG, CONNSP_1.ComponentOf_isComponent hxG⟩
  have hHop : PRE_TOPC.isOpen X H := (th18 hX).mp hlc G H hGne hGsub hGop hHcomp
  have hHconn : CONNSP_1.isConnected X H :=
    (CONNSP_1.th23 hsubG hHG).mpr (CONNSP_1.ComponentOf_isConnected hxG)
  have hCG : C ⊆ G := fun z hz => ((XBOOLE_0.def4 G E z).mp (hCGE ▸ hz)).1
  have hCconnX : CONNSP_1.isConnected X C := (CONNSP_1.th23 hsubE hCE).mpr hCconn
  have hCconnG : CONNSP_1.isConnected (PRE_TOPC.restrictTop X G) C :=
    (CONNSP_1.th23 hsubG hCG).mp hCconnX
  have hCH : C ⊆ H := by
    rcases CONNSP_1.th36 hCG hHG hCconnG hHcomp.2 with hmiss | hle
    · exact False.elim (misses_iff.mp hmiss x hxC (CONNSP_1.th38 hxG))
    · exact hle
  refine ⟨H, hHX, hHop, hHconn, eq_of_sub ?_ ?_⟩
  · intro z hzC
    exact (XBOOLE_0.def4 E H z).mpr ⟨hCE z hzC, hCH z hzC⟩
  · intro z hzEH
    rcases (XBOOLE_0.def4 E H z).mp hzEH with ⟨hzE, hzH⟩
    rw [← hCGE]
    exact (XBOOLE_0.def4 G E z).mpr ⟨hHG z hzH, hzE⟩

/-! ## Normality and Separation by Connected Open Sets (`Th20`–`Th21`) -/

/-- Mizar `CONNSP_2:20`: characterization of normal spaces via `A ⊆ G ∧ Cl G ⊆ C`. -/
theorem th20 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isNormal X ↔
      ∀ A C, A ≠ (∅ : TarskiSet.{u}) → C ≠ X.carrier → A ⊆ X.carrier → C ⊆ X.carrier →
        A ⊆ C → PRE_TOPC.isClosed X A → PRE_TOPC.isOpen X C →
        ∃ G, G ⊆ X.carrier ∧ PRE_TOPC.isOpen X G ∧ A ⊆ G ∧ PRE_TOPC.Cl X G ⊆ C := by
  constructor
  · intro hnorm A C _ _ hA hC hAC hAcl hCop
    let B := XBOOLE_0.sdiffSet X.carrier C
    have hBsub : B ⊆ X.carrier := compl_sub
    have hBcl : PRE_TOPC.isClosed X B := by
      unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
      rw [compl_invol hC]; exact hCop
    have hAB : XBOOLE_0.misses A B := misses_iff.mpr fun z hzA hzB =>
      ((XBOOLE_0.def5 _ _ z).mp hzB).2 (hAC z hzA)
    rcases hnorm A B hA hBsub hAcl hBcl hAB with ⟨G1, G2, hG1, hG2, hG1op, hG2op, hAG1, hBG2, hmiss⟩
    refine ⟨G1, hG1, hG1op, hAG1, ?_⟩
    have hG1sub : G1 ⊆ XBOOLE_0.sdiffSet X.carrier G2 := fun z hzG1 =>
      (XBOOLE_0.def5 _ _ z).mpr ⟨hG1 z hzG1, fun hzG2 => misses_iff.mp hmiss z hzG1 hzG2⟩
    have hcG2cl : PRE_TOPC.isClosed X (XBOOLE_0.sdiffSet X.carrier G2) := by
      unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
      rw [compl_invol hG2]; exact hG2op
    have hClG1 : PRE_TOPC.Cl X G1 ⊆ XBOOLE_0.sdiffSet X.carrier G2 := by
      have h1 := PRE_TOPC.th19 (T := X) hG1sub
      rw [(PRE_TOPC.th22 compl_sub).1 hcG2cl] at h1
      exact h1
    intro z hzCl
    have hzNotG2 := ((XBOOLE_0.def5 _ _ z).mp (hClG1 z hzCl)).2
    have hzX := Cl_sub z hzCl
    exact Classical.byContradiction fun hzC =>
      hzNotG2 (hBG2 z ((XBOOLE_0.def5 _ _ z).mpr ⟨hzX, hzC⟩))
  · intro hall F1 F2 hF1 hF2 hF1cl hF2cl hmiss
    by_cases hF1e : F1 = (∅ : TarskiSet.{u})
    · subst hF1e
      exact ⟨∅, X.carrier, XBOOLE_1.th2, fun _ hz => hz,
        PRE_TOPC.th1 hX, whole_isOpen hX, XBOOLE_1.th2, hF2,
        misses_iff.mpr fun z hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩
    · by_cases hF2e : F2 = (∅ : TarskiSet.{u})
      · subst hF2e
        exact ⟨X.carrier, ∅, fun _ hz => hz, XBOOLE_1.th2,
          whole_isOpen hX, PRE_TOPC.th1 hX, hF1, XBOOLE_1.th2,
          misses_iff.mpr fun z _ hz => (XBOOLE_0.empty_iff z).mp hz⟩
      · let C := XBOOLE_0.sdiffSet X.carrier F2
        have hCsub : C ⊆ X.carrier := compl_sub
        have hCop : PRE_TOPC.isOpen X C := hF2cl
        have hCne : C ≠ X.carrier := by
          intro hEq
          rcases nonempty_exists hF2e with ⟨z, hzF2⟩
          have hzC : z ∈ C := hEq.symm ▸ hF2 z hzF2
          exact ((XBOOLE_0.def5 _ _ z).mp hzC).2 hzF2
        have hF1C : F1 ⊆ C := fun z hz =>
          (XBOOLE_0.def5 _ _ z).mpr ⟨hF1 z hz, fun hzF2 => misses_iff.mp hmiss z hz hzF2⟩
        rcases hall F1 C hF1e hCne hF1 hCsub hF1C hF1cl hCop with ⟨G, hGsub, hGop, hF1G, hClGC⟩
        let G2 := XBOOLE_0.sdiffSet X.carrier (PRE_TOPC.Cl X G)
        have hG2sub : G2 ⊆ X.carrier := compl_sub
        have hG2op : PRE_TOPC.isOpen X G2 := Cl_isClosed hX hGsub
        have hF2G2 : F2 ⊆ G2 := fun z hzF2 =>
          (XBOOLE_0.def5 _ _ z).mpr ⟨hF2 z hzF2, fun hzCl =>
            ((XBOOLE_0.def5 _ _ z).mp (hClGC z hzCl)).2 hzF2⟩
        have hGG2 : XBOOLE_0.misses G G2 := misses_iff.mpr fun z hzG hzG2 =>
          ((XBOOLE_0.def5 _ _ z).mp hzG2).2 (PRE_TOPC.th18 hGsub z hzG)
        exact ⟨G, G2, hGsub, hG2sub, hGop, hG2op, hF1G, hF2G2, hGG2⟩

/-- Mizar `CONNSP_2:21`: in a locally connected normal space, disjoint nonempty closed connected
sets can be separated by disjoint open connected sets. -/
theorem th21 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hlc : isLocallyConnected X) (hnorm : PRE_TOPC.isNormal X)
    {A B : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u}))
    (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAcl : PRE_TOPC.isClosed X A) (hBcl : PRE_TOPC.isClosed X B)
    (hAB : XBOOLE_0.misses A B)
    (hAconn : CONNSP_1.isConnected X A) (hBconn : CONNSP_1.isConnected X B) :
    ∃ R S, R ⊆ X.carrier ∧ S ⊆ X.carrier ∧
      CONNSP_1.isConnected X R ∧ CONNSP_1.isConnected X S ∧
      PRE_TOPC.isOpen X R ∧ PRE_TOPC.isOpen X S ∧
      A ⊆ R ∧ B ⊆ S ∧ XBOOLE_0.misses R S := by
  let Bc := XBOOLE_0.sdiffSet X.carrier B
  have hBcsub : Bc ⊆ X.carrier := compl_sub
  have hBcop : PRE_TOPC.isOpen X Bc := hBcl
  have hBcne : Bc ≠ X.carrier := by
    intro hEq
    rcases nonempty_exists hBne with ⟨z, hzB⟩
    exact ((XBOOLE_0.def5 _ _ z).mp (hEq.symm ▸ hB z hzB)).2 hzB
  have hABc : A ⊆ Bc := fun z hzA =>
    (XBOOLE_0.def5 _ _ z).mpr ⟨hA z hzA, fun hzB => misses_iff.mp hAB z hzA hzB⟩
  rcases (th20 hX).mp hnorm A Bc hAne hBcne hA hBcsub hABc hAcl hBcop with
    ⟨G, hGsub, hGop, hAG, hClGBc⟩
  rcases nonempty_exists hAne with ⟨x, hxA⟩
  have hxG : x ∈ G := hAG x hxA
  have hGne : G ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hxG)
  have hsubG := PRE_TOPC.restrictTop_isSubSpace (T := X) hGsub
  let R := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X G) x
  have hRG : R ⊆ G := CONNSP_1.ComponentOf_isSubset _ x
  have hRX : R ⊆ X.carrier := fun z hz => hGsub z (hRG z hz)
  have hRcomp : CONNSP_1.isComponentOf X G R := ⟨hRG, CONNSP_1.ComponentOf_isComponent hxG⟩
  have hRop : PRE_TOPC.isOpen X R := (th18 hX).mp hlc G R hGne hGsub hGop hRcomp
  have hRconn : CONNSP_1.isConnected X R :=
    (CONNSP_1.th23 hsubG hRG).mpr (CONNSP_1.ComponentOf_isConnected hxG)
  have hAR : A ⊆ R := by
    have hAconnG : CONNSP_1.isConnected (PRE_TOPC.restrictTop X G) A :=
      (CONNSP_1.th23 hsubG hAG).mp hAconn
    rcases CONNSP_1.th36 hAG hRG hAconnG hRcomp.2 with hmiss | hle
    · exact False.elim (misses_iff.mp hmiss x hxA (CONNSP_1.th38 hxG))
    · exact hle
  have hRClG : R ⊆ PRE_TOPC.Cl X G := fun z hz => PRE_TOPC.th18 hGsub z (hRG z hz)
  -- Now take component of B inside (Cl G)`
  let C := XBOOLE_0.sdiffSet X.carrier (PRE_TOPC.Cl X G)
  have hCsub : C ⊆ X.carrier := compl_sub
  have hCop : PRE_TOPC.isOpen X C := Cl_isClosed hX hGsub
  have hBC : B ⊆ C := fun z hzB =>
    (XBOOLE_0.def5 _ _ z).mpr ⟨hB z hzB, fun hzCl =>
      ((XBOOLE_0.def5 _ _ z).mp (hClGBc z hzCl)).2 hzB⟩
  rcases nonempty_exists hBne with ⟨w, hwB⟩
  have hwC : w ∈ C := hBC w hwB
  have hCne : C ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff w).mp (h ▸ hwC)
  have hsubC := PRE_TOPC.restrictTop_isSubSpace (T := X) hCsub
  let S := CONNSP_1.ComponentOf (PRE_TOPC.restrictTop X C) w
  have hSC : S ⊆ C := CONNSP_1.ComponentOf_isSubset _ w
  have hSX : S ⊆ X.carrier := fun z hz => hCsub z (hSC z hz)
  have hScomp : CONNSP_1.isComponentOf X C S := ⟨hSC, CONNSP_1.ComponentOf_isComponent hwC⟩
  have hSop : PRE_TOPC.isOpen X S := (th18 hX).mp hlc C S hCne hCsub hCop hScomp
  have hSconn : CONNSP_1.isConnected X S :=
    (CONNSP_1.th23 hsubC hSC).mpr (CONNSP_1.ComponentOf_isConnected hwC)
  have hBS : B ⊆ S := by
    have hBconnC : CONNSP_1.isConnected (PRE_TOPC.restrictTop X C) B :=
      (CONNSP_1.th23 hsubC hBC).mp hBconn
    rcases CONNSP_1.th36 hBC hSC hBconnC hScomp.2 with hmiss | hle
    · exact False.elim (misses_iff.mp hmiss w hwB (CONNSP_1.th38 hwC))
    · exact hle
  have hRS : XBOOLE_0.misses R S := misses_iff.mpr fun z hzR hzS =>
    ((XBOOLE_0.def5 _ _ z).mp (hSC z hzS)).2 (hRClG z hzR)
  exact ⟨R, S, hRX, hSX, hRconn, hSconn, hRop, hSop, hAR, hBS, hRS⟩

/-! ## Quasi-Components (`Th22`, `Def7`, `Th23`–`Th26`) -/

/-- Mizar `CONNSP_2:22`: the family of all clopen subsets containing `x` is nonempty. -/
theorem th22 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x F : TarskiSet.{u}} (hx : x ∈ X.carrier)
    (hF : ∀ A, A ⊆ X.carrier → (A ∈ F ↔ PRE_TOPC.isOpen X A ∧ PRE_TOPC.isClosed X A ∧ x ∈ A)) :
    F ≠ (∅ : TarskiSet.{u}) := by
  intro hEmpty
  have hW : X.carrier ∈ F :=
    (hF X.carrier (fun _ hz => hz)).mpr ⟨whole_isOpen hX, whole_isClosed hX, hx⟩
  exact (XBOOLE_0.empty_iff _).mp (hEmpty ▸ hW)

/-- Helper: the family of all clopen subsets of `X` containing `x`. -/
noncomputable def clopenFamily (X : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun A => PRE_TOPC.isOpen X A ∧ PRE_TOPC.isClosed X A ∧ x ∈ A)

/-- Mizar `CONNSP_2:def 7`: `qComponent_of x = meet { A ⊆ X | A is open ∧ A is closed ∧ x ∈ A }`. -/
noncomputable def qComponentOf (X : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (clopenFamily X x)

theorem def7 {X : TopStruct.{u}} (_hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (_hx : x ∈ X.carrier) :
    ∃ F, STRUCT_0.isSubsetFamily F X.toOneSorted ∧
      (∀ A, A ⊆ X.carrier → (A ∈ F ↔ PRE_TOPC.isOpen X A ∧ PRE_TOPC.isClosed X A ∧ x ∈ A)) ∧
      SETFAM_1.meet F = qComponentOf X x := by
  refine ⟨clopenFamily X x, fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1, ?_, rfl⟩
  intro A hA
  unfold clopenFamily
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 X.carrier A).mpr hA, h⟩⟩

theorem qComponentOf_isSubset {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    qComponentOf X x ⊆ X.carrier := by
  have hFne : clopenFamily X x ≠ (∅ : TarskiSet.{u}) :=
    th22 hX hx fun A hA => by
      unfold clopenFamily; rw [AXIOMS.sep_iff]
      exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 X.carrier A).mpr hA, h⟩⟩
  have hWin : X.carrier ∈ clopenFamily X x :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 X.carrier _).mpr (fun _ hz => hz), whole_isOpen hX, whole_isClosed hX, hx⟩
  intro z hz
  exact (SETFAM_1.def1 hFne).mp hz X.carrier hWin

/-- Mizar `CONNSP_2:23`: `x ∈ qComponent_of x`. -/
theorem th23 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    x ∈ qComponentOf X x := by
  have hFne : clopenFamily X x ≠ (∅ : TarskiSet.{u}) :=
    th22 hX hx fun A hA => by
      unfold clopenFamily; rw [AXIOMS.sep_iff]
      exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 X.carrier A).mpr hA, h⟩⟩
  exact (SETFAM_1.def1 hFne).mpr fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).2.2.2

/-- Mizar `CONNSP_2:24`: if `A` is clopen, `x ∈ A`, and `A ⊆ qComponent_of x`, then `A = qComponent_of x`. -/
theorem th24 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x A : TarskiSet.{u}} (hx : x ∈ X.carrier) (hA : A ⊆ X.carrier)
    (hAop : PRE_TOPC.isOpen X A) (hAcl : PRE_TOPC.isClosed X A) (hxA : x ∈ A)
    (hsub : A ⊆ qComponentOf X x) :
    A = qComponentOf X x := by
  have hFne : clopenFamily X x ≠ (∅ : TarskiSet.{u}) :=
    th22 hX hx fun B hB => by
      unfold clopenFamily; rw [AXIOMS.sep_iff]
      exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 X.carrier B).mpr hB, h⟩⟩
  have hAin : A ∈ clopenFamily X x :=
    (AXIOMS.sep_iff _ _ A).mpr ⟨(ZFMISC_1.def1 X.carrier A).mpr hA, hAop, hAcl, hxA⟩
  exact eq_of_sub hsub fun z hz => (SETFAM_1.def1 hFne).mp hz A hAin

/-- Mizar `CONNSP_2:25`: `qComponent_of x` is closed. -/
theorem th25 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (_hx : x ∈ X.carrier) :
    PRE_TOPC.isClosed X (qComponentOf X x) := by
  have hFfam : STRUCT_0.isSubsetFamily (clopenFamily X x) X.toOneSorted :=
    fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1
  have hFcl : TOPS_2.isClosedFamily X (clopenFamily X x) :=
    fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).2.2.1
  exact TOPS_2.th22 hX hFfam hFcl

/-- Mizar `CONNSP_2:26`: `Component_of x ⊆ qComponent_of x`. -/
theorem th26 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    CONNSP_1.ComponentOf X x ⊆ qComponentOf X x := by
  have hFne : clopenFamily X x ≠ (∅ : TarskiSet.{u}) :=
    th22 hX hx fun A hA => by
      unfold clopenFamily; rw [AXIOMS.sep_iff]
      exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 X.carrier A).mpr hA, h⟩⟩
  intro z hz
  refine (SETFAM_1.def1 hFne).mpr fun A hAF => ?_
  rcases (AXIOMS.sep_iff _ _ A).mp hAF with ⟨hAbool, hAop, hAcl, hxA⟩
  have hAsub : A ⊆ X.carrier := (ZFMISC_1.def1 X.carrier A).mp hAbool
  let Ac := XBOOLE_0.sdiffSet X.carrier A
  have hAcsub : Ac ⊆ X.carrier := compl_sub
  have hAccl : PRE_TOPC.isClosed X Ac := by
    unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
    rw [compl_invol hAsub]; exact hAop
  have hsep : CONNSP_1.areSeparated X A Ac := by
    refine ⟨?_, ?_⟩
    · rw [(PRE_TOPC.th22 hAsub).1 hAcl]
      exact misses_iff.mpr fun w hwA hwAc => ((XBOOLE_0.def5 _ _ w).mp hwAc).2 hwA
    · rw [(PRE_TOPC.th22 hAcsub).1 hAccl]
      exact misses_iff.mpr fun w hwA hwAc => ((XBOOLE_0.def5 _ _ w).mp hwAc).2 hwA
  have hCsub : CONNSP_1.ComponentOf X x ⊆ A ∪ Ac := fun w hw => by
    have hwX := CONNSP_1.ComponentOf_isSubset X x w hw
    by_cases hwA : w ∈ A
    · exact (XBOOLE_0.def3 A Ac w).mpr (Or.inl hwA)
    · exact (XBOOLE_0.def3 A Ac w).mpr (Or.inr ((XBOOLE_0.def5 _ _ w).mpr ⟨hwX, hwA⟩))
  rcases CONNSP_1.th16 (CONNSP_1.ComponentOf_isSubset X x) (CONNSP_1.ComponentOf_isConnected hx) hCsub hsep with hCA | hCAc
  · exact hCA z hz
  · exact False.elim (((XBOOLE_0.def5 _ _ x).mp (hCAc x (CONNSP_1.th38 hx))).2 hxA)

/-! ## Closure and Whole-Space Neighborhoods (`Th27`–`Th29`) -/

/-- Mizar `CONNSP_2:27`: `p ∈ Cl A ↔ ∀ G : a_neighborhood of p, G meets A`. -/
theorem th27 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A p : TarskiSet.{u}} (_hA : A ⊆ T.carrier) (hp : p ∈ T.carrier) :
    p ∈ PRE_TOPC.Cl T A ↔
      ∀ G, isNeighborhoodOfPoint T p G → XBOOLE_0.meets G A := by
  constructor
  · intro hpCl G hGnbd
    rcases (th6 hT hGnbd.1).mp hGnbd with ⟨V, hVsub, hVop, hVG, hpV⟩
    have hmeets : ¬ XBOOLE_0.misses A V :=
      ((PRE_TOPC.th24 (SUBSET_1.isElement_of hp)).mp hpCl).2 V hVsub hVop hpV
    rcases meets_iff.mp hmeets with ⟨w, hwA, hwV⟩
    exact meets_iff.mpr ⟨w, hVG w hwV, hwA⟩
  · intro hall
    refine (PRE_TOPC.th24 (SUBSET_1.isElement_of hp)).mpr
      ⟨fun h => (XBOOLE_0.empty_iff p).mp (h ▸ hp), fun G hGsub hGop hpG => ?_⟩
    rcases meets_iff.mp (hall G (th3 hT hGsub hGop hpG)) with ⟨w, hwG, hwA⟩
    exact meets_iff.mpr ⟨w, hwA, hwG⟩

/-- Mizar `CONNSP_2:28`: `[#]X` is a neighborhood of every subset `A` of `X`. -/
theorem th28 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    isNeighborhoodOfSet X A X.carrier :=
  ⟨fun _ hz => hz, by rw [Int_whole hX]; exact hA⟩

/-- Mizar `CONNSP_2:29`: if `Y` is a neighborhood of `A`, then `A ⊆ Y`. -/
theorem th29 {X : TopStruct.{u}} {A Y : TarskiSet.{u}}
    (hY : isNeighborhoodOfSet X A Y) :
    A ⊆ Y :=
  fun z hz => TOPS_1.th16 hY.1 z (hY.2 z hz)

end CONNSP_2
