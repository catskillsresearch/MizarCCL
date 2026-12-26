module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.TSEP_1
public import MizarCCL.TDLAT_1
public import MizarCCL.TDLAT_2

/-!
# MizarCCL.TDLAT_3 — Discrete, Almost Discrete, and Extremally Disconnected Spaces

Translation of Mizar MML article `TDLAT_3` (Zbigniew Karno, 1992).
Covers:
- `isDiscrete` (`Def1`), `isAntiDiscrete` (`Def2`), `isAlmostDiscrete` (`Def3`),
  `isExtremallyDisconnected` (`Def4`), `isHereditarilyExtremallyDisconnected` (`Def5`)
- Registrations for discrete, anti-discrete, almost-discrete, extremally disconnected,
  and hereditarily extremally disconnected spaces and subspaces
- All 53 theorems (`th1`–`th53`), culminating in the lattice-theoretic characterizations
  of extremally disconnected spaces (`DomainsLattice X` modular / Boolean / equal to
  `ClosedDomainsLattice X` and `OpenDomainsLattice X`).
-/

@[expose] public section

namespace TDLAT_3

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

private theorem Int_sub_carrier {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.Int T A ⊆ T.carrier := compl_sub

private theorem Cl_sub_carrier {T : TopStruct.{u}} {A : TarskiSet.{u}} :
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
  subset_antisymm Cl_sub_carrier (PRE_TOPC.th18 (fun _ h => h))

private theorem Int_carrier {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.Int T T.carrier = T.carrier :=
  (TOPS_1.th23 hT (fun _ h => h)).1 hT.1

private theorem empty_isOpen {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isOpen T (∅ : TarskiSet.{u}) := by
  have h1 := hT.2.1 (∅ : TarskiSet.{u}) XBOOLE_1.th2 XBOOLE_1.th2
  have hun : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
    TARSKI.extensionality fun x =>
      ⟨fun hx => by rcases (TARSKI.def4 _ x).mp hx with ⟨_, _, h⟩; exact absurd h (not_mem_empty _),
       fun hx => absurd hx (not_mem_empty x)⟩
  rw [hun] at h1
  exact h1

private theorem Cl_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}} :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) :=
  (PRE_TOPC.th22 Cl_sub_carrier).2 hT PRE_TOPC.Cl_idempotent

private theorem isClosed_compl_iff {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted A) ↔ PRE_TOPC.isOpen T A := by
  unfold PRE_TOPC.isClosed
  rw [compl_compl hA]

-- =========================================================================
-- Section 1: Duality of Cl/Int and clopen/condensed subsets (Th1–Th9)
-- =========================================================================

/-- Mizar `TDLAT_3:1`: `Cl C = (Int C`) ``. -/
theorem th1 {T : TopStruct.{u}} {C : TarskiSet.{u}} (hC : C ⊆ T.carrier) :
    PRE_TOPC.Cl T C = PRE_TOPC.compl T.toOneSorted (TOPS_1.Int T (PRE_TOPC.compl T.toOneSorted C)) := by
  unfold TOPS_1.Int
  rw [compl_compl hC, compl_compl Cl_sub_carrier]

/-- Mizar `TDLAT_3:2`: `Cl C` = (Int C)``. -/
theorem th2 {T : TopStruct.{u}} {C : TarskiSet.{u}} :
    PRE_TOPC.Cl T (PRE_TOPC.compl T.toOneSorted C) = PRE_TOPC.compl T.toOneSorted (TOPS_1.Int T C) := by
  unfold TOPS_1.Int
  rw [compl_compl Cl_sub_carrier]

/-- Mizar `TDLAT_3:3`: `Int C` = (Cl C)``. -/
theorem th3 {T : TopStruct.{u}} {C : TarskiSet.{u}} (hC : C ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.compl T.toOneSorted C) = PRE_TOPC.compl T.toOneSorted (PRE_TOPC.Cl T C) := by
  unfold TOPS_1.Int
  rw [compl_compl hC]

/-- Mizar `TDLAT_3:4`: if `A ∪ B = X` and `A` is closed, then `A ∪ Int B = X`. -/
theorem th4 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (_hB : B ⊆ X.carrier) (hun : A ∪ B = X.carrier)
    (hAcl : PRE_TOPC.isClosed X A) :
    A ∪ TOPS_1.Int X B = X.carrier := by
  apply subset_antisymm
  · intro x hx
    exact ((XBOOLE_0.def3 _ _ x).mp hx).elim (hA x) (Int_sub_carrier x)
  · intro x hx
    by_cases hxA : x ∈ A
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxA)
    · apply (XBOOLE_0.def3 _ _ x).mpr; right
      have hsub : PRE_TOPC.compl X.toOneSorted A ⊆ B := by
        intro y hy
        rcases compl_iff.mp hy with ⟨hyX, hnyA⟩
        rw [← hun] at hyX
        exact ((XBOOLE_0.def3 A B y).mp hyX).resolve_left hnyA
      exact TOPS_1.th24 hX compl_sub hAcl hsub x (compl_iff.mpr ⟨hx, hxA⟩)

/-- Mizar `TDLAT_3:5`: `A` is open and closed iff `Cl A = Int A`. -/
theorem th5 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) :
    (PRE_TOPC.isOpen X A ∧ PRE_TOPC.isClosed X A) ↔ PRE_TOPC.Cl X A = TOPS_1.Int X A := by
  constructor
  · rintro ⟨hop, hcl⟩
    rw [(PRE_TOPC.th22 hA).1 hcl, (TOPS_1.th23 hX hA).1 hop]
  · intro heq
    have hclA : PRE_TOPC.Cl X A = A :=
      subset_antisymm (heq ▸ TOPS_1.th16 hA) (PRE_TOPC.th18 hA)
    have hintA : TOPS_1.Int X A = A := heq.symm.trans hclA
    exact ⟨(TOPS_1.th23 hX hA).2 hintA, (PRE_TOPC.th22 hA).2 hX hclA⟩

/-- Mizar `TDLAT_3:6`: if `A` is open and closed, then `Int Cl A = Cl Int A`. -/
theorem th6 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hop : PRE_TOPC.isOpen X A) (hcl : PRE_TOPC.isClosed X A) :
    TOPS_1.Int X (PRE_TOPC.Cl X A) = PRE_TOPC.Cl X (TOPS_1.Int X A) := by
  rw [(PRE_TOPC.th22 hA).1 hcl, (TOPS_1.th23 hX hA).1 hop, (PRE_TOPC.th22 hA).1 hcl]

/-- Mizar `TDLAT_3:7`: if `A` is condensed and `Cl Int A ⊆ Int Cl A`, then `A` is both open-condensed and closed-condensed. -/
theorem th7 {X : TopStruct.{u}} {A : TarskiSet.{u}}
    (hcond : TOPS_1.isCondensed X A)
    (hsub : PRE_TOPC.Cl X (TOPS_1.Int X A) ⊆ TOPS_1.Int X (PRE_TOPC.Cl X A)) :
    TOPS_1.isOpenCondensed X A ∧ TOPS_1.isClosedCondensed X A :=
  ⟨subset_antisymm (fun x hx => hsub x (hcond.2 x hx)) hcond.1,
   subset_antisymm hcond.2 (fun x hx => hcond.1 x (hsub x hx))⟩

/-- Mizar `TDLAT_3:8`: if `A` is condensed and `Cl Int A ⊆ Int Cl A`, then `A` is open and closed. -/
theorem th8 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hcond : TOPS_1.isCondensed X A)
    (hsub : PRE_TOPC.Cl X (TOPS_1.Int X A) ⊆ TOPS_1.Int X (PRE_TOPC.Cl X A)) :
    PRE_TOPC.isOpen X A ∧ PRE_TOPC.isClosed X A :=
  ⟨((TOPS_1.th67 hX hA).2 (th7 hcond hsub).1).1,
   ((TOPS_1.th66 hX hA).2 (th7 hcond hsub).2).1⟩

/-- Mizar `TDLAT_3:9`: if `A` is condensed, then `Int Cl A = Int A` and `Cl A = Cl Int A`. -/
theorem th9 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hcond : TOPS_1.isCondensed X A) :
    TOPS_1.Int X (PRE_TOPC.Cl X A) = TOPS_1.Int X A ∧
    PRE_TOPC.Cl X A = PRE_TOPC.Cl X (TOPS_1.Int X A) := by
  constructor
  · apply subset_antisymm
    · exact TOPS_1.th24 hX Int_sub_carrier (TOPS_1.Int_isOpen hX _) hcond.1
    · exact Int_mono (PRE_TOPC.th18 hA)
  · apply subset_antisymm
    · have h1 := Cl_mono (T := X) hcond.2
      rwa [PRE_TOPC.Cl_idempotent] at h1
    · exact Cl_mono (TOPS_1.th16 hA)

-- =========================================================================
-- Section 2: Discrete, anti-discrete, and almost-discrete spaces (Def1–Def3, Th10–Th26)
-- =========================================================================

/-- Mizar `TDLAT_3:def 1`: `Y is discrete` iff `the topology of Y = bool the carrier of Y`. -/
def isDiscrete (Y : TopStruct.{u}) : Prop :=
  Y.topology = ZFMISC_1.bool Y.carrier

/-- Mizar `TDLAT_3:def 2`: `Y is anti-discrete` iff `the topology of Y = {∅, the carrier of Y}`. -/
def isAntiDiscrete (Y : TopStruct.{u}) : Prop :=
  Y.topology = TARSKI.upair (∅ : TarskiSet.{u}) Y.carrier

/-- Mizar `TDLAT_3:10`: discrete and anti-discrete implies `bool Y.carrier = {∅, Y.carrier}`. -/
theorem th10 {Y : TopStruct.{u}} (hd : isDiscrete Y) (ha : isAntiDiscrete Y) :
    ZFMISC_1.bool Y.carrier = TARSKI.upair (∅ : TarskiSet.{u}) Y.carrier :=
  hd.symm.trans ha

/-- Mizar `TDLAT_3:11`: if `∅, Y.carrier ∈ Y.topology` and `bool Y.carrier = {∅, Y.carrier}`,
then `Y` is both discrete and anti-discrete. -/
theorem th11 {Y : TopStruct.{u}}
    (h0 : (∅ : TarskiSet.{u}) ∈ Y.topology) (h1 : Y.carrier ∈ Y.topology)
    (heq : ZFMISC_1.bool Y.carrier = TARSKI.upair (∅ : TarskiSet.{u}) Y.carrier) :
    isDiscrete Y ∧ isAntiDiscrete Y := by
  have htop : Y.topology = TARSKI.upair (∅ : TarskiSet.{u}) Y.carrier := by
    apply subset_antisymm
    · intro A hA
      rw [← heq]
      exact Y.topology_family A hA
    · intro A hA
      rcases (TARSKI.def2 _ _ A).mp hA with rfl | rfl
      · exact h0
      · exact h1
  exact ⟨htop.trans heq.symm, htop⟩

/-- Mizar `TDLAT_3:12`: in a discrete TopStruct, `Y.carrier \ A ∈ Y.topology`. -/
theorem th12 {Y : TopStruct.{u}} (hd : isDiscrete Y) (A : TarskiSet.{u}) :
    Y.carrier \ A ∈ Y.topology := by
  rw [hd]
  exact (ZFMISC_1.def1 Y.carrier _).mpr fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1

/-- Mizar `TDLAT_3:13`: in an anti-discrete TopStruct, `A ∈ Y.topology → Y.carrier \ A ∈ Y.topology`. -/
theorem th13 {Y : TopStruct.{u}} (ha : isAntiDiscrete Y) {A : TarskiSet.{u}}
    (hA : A ∈ Y.topology) :
    Y.carrier \ A ∈ Y.topology := by
  rw [ha] at hA ⊢
  rcases (TARSKI.def2 _ _ A).mp hA with rfl | rfl
  · have h : Y.carrier \ (∅ : TarskiSet.{u}) = Y.carrier := compl_empty (T := Y)
    rw [h]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  · have h : Y.carrier \ Y.carrier = (∅ : TarskiSet.{u}) := compl_carrier (T := Y)
    rw [h]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)

/-- Registration: every discrete `TopStruct` is a `TopSpace`. -/
theorem discrete_isTopSpace {Y : TopStruct.{u}} (hd : isDiscrete Y) :
    PRE_TOPC.isTopSpace Y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]; exact (ZFMISC_1.def1 Y.carrier Y.carrier).mpr fun _ h => h
  · intro F _ hF
    rw [hd] at hF ⊢
    exact (ZFMISC_1.def1 Y.carrier _).mpr fun x hx => by
      rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
      exact (ZFMISC_1.def1 Y.carrier A).mp (hF A hAF) x hxA
  · intro A B _ _ hA _
    rw [hd] at hA ⊢
    exact (ZFMISC_1.def1 Y.carrier _).mpr fun x hx =>
      (ZFMISC_1.def1 Y.carrier A).mp hA x ((XBOOLE_0.def4 A B x).mp hx).1

/-- Registration: every anti-discrete `TopStruct` is a `TopSpace`. -/
theorem antiDiscrete_isTopSpace {Y : TopStruct.{u}} (ha : isAntiDiscrete Y) :
    PRE_TOPC.isTopSpace Y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  · intro F _ hF
    rw [ha] at hF ⊢
    by_cases hmem : Y.carrier ∈ F
    · have hun : TARSKI.union F = Y.carrier := by
        apply subset_antisymm
        · intro x hx
          rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
          rcases (TARSKI.def2 _ _ A).mp (hF A hAF) with rfl | rfl
          · exact absurd hxA (not_mem_empty x)
          · exact hxA
        · intro x hx; exact (TARSKI.def4 F x).mpr ⟨Y.carrier, hx, hmem⟩
      rw [hun]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    · have hun : TARSKI.union F = (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality; intro x
        refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
        rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
        rcases (TARSKI.def2 _ _ A).mp (hF A hAF) with rfl | rfl
        · exact absurd hxA (not_mem_empty x)
        · exact absurd hAF hmem
      rw [hun]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  · intro A B _ _ hA hB
    rw [ha] at hA hB ⊢
    rcases (TARSKI.def2 _ _ A).mp hA with rfl | rfl
    · have h : (∅ : TarskiSet.{u}) ∩ B = (∅ : TarskiSet.{u}) :=
        TARSKI.extensionality fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).1, fun h => absurd h (not_mem_empty x)⟩
      rw [h]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    · rcases (TARSKI.def2 _ _ B).mp hB with rfl | rfl
      · have h : Y.carrier ∩ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
          TARSKI.extensionality fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).2, fun h => absurd h (not_mem_empty x)⟩
        rw [h]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      · have h : Y.carrier ∩ Y.carrier = Y.carrier := XBOOLE_1.th28 (fun _ h => h)
        rw [h]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)

/-- Mizar `TDLAT_3:14`: in a TopSpace `Y`, `bool Y.carrier = {∅, Y.carrier}` implies `Y` is discrete and anti-discrete. -/
theorem th14 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (heq : ZFMISC_1.bool Y.carrier = TARSKI.upair (∅ : TarskiSet.{u}) Y.carrier) :
    isDiscrete Y ∧ isAntiDiscrete Y :=
  th11 (empty_isOpen hY) hY.1 heq

/-- Mizar `TDLAT_3:def 3`: `Y is almost_discrete` iff `A ∈ Y.topology → Y.carrier \ A ∈ Y.topology`. -/
def isAlmostDiscrete (Y : TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ Y.carrier → A ∈ Y.topology → Y.carrier \ A ∈ Y.topology

/-- Registration: discrete implies almost_discrete. -/
theorem discrete_isAlmostDiscrete {Y : TopStruct.{u}} (hd : isDiscrete Y) :
    isAlmostDiscrete Y := fun A _ _ => th12 hd A

/-- Registration: anti-discrete implies almost_discrete. -/
theorem antiDiscrete_isAlmostDiscrete {Y : TopStruct.{u}} (ha : isAntiDiscrete Y) :
    isAlmostDiscrete Y := fun _ _ hA => th13 ha hA

/-- Mizar `TDLAT_3:15`: `X is discrete ↔ ∀ A ⊆ X, A is open`. -/
theorem th15 {X : TopStruct.{u}} :
    isDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isOpen X A := by
  constructor
  · intro hd A hA
    unfold PRE_TOPC.isOpen; rw [hd]
    exact (ZFMISC_1.def1 X.carrier A).mpr hA
  · intro h
    unfold isDiscrete
    apply subset_antisymm X.topology_family
    intro A hA
    exact h A ((ZFMISC_1.def1 X.carrier A).mp hA)

/-- Mizar `TDLAT_3:16`: `X is discrete ↔ ∀ A ⊆ X, A is closed`. -/
theorem th16 {X : TopStruct.{u}} :
    isDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isClosed X A := by
  rw [th15]
  constructor
  · intro h A _
    exact h (PRE_TOPC.compl X.toOneSorted A) compl_sub
  · intro h A hA
    exact (isClosed_compl_iff hA).mp (h (PRE_TOPC.compl X.toOneSorted A) compl_sub)

/-- Mizar `TDLAT_3:17`: if every singleton `{x}` is open, then `X` is discrete. -/
theorem th17 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h : ∀ x, x ∈ X.carrier → PRE_TOPC.isOpen X (TARSKI.singleton x)) :
    isDiscrete X := by
  rw [th15]
  intro A hA
  let F := AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun S => ∃ x, x ∈ A ∧ S = TARSKI.singleton x)
  have hFsub : F ⊆ X.topology := by
    intro S hS
    rcases ((AXIOMS.sep_iff _ _ S).mp hS).2 with ⟨x, hxA, rfl⟩
    exact h x (hA x hxA)
  have hun : TARSKI.union F = A := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    constructor
    · rintro ⟨S, hxS, hSF⟩
      rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨y, hyA, rfl⟩
      exact ((TARSKI.def1 y x).mp hxS) ▸ hyA
    · intro hxA
      have hsb : TARSKI.singleton x ∈ ZFMISC_1.bool X.carrier :=
        (ZFMISC_1.def1 X.carrier _).mpr fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hA x hxA
      exact ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hsb, x, hxA, rfl⟩⟩
  have hFbool : F ⊆ ZFMISC_1.bool X.carrier := fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
  rw [← hun]
  exact hX.2.1 F hFbool hFsub

/-- Registration: every subspace of a discrete space is discrete. -/
theorem subSpace_of_discrete {X X0 : TopStruct.{u}} (hd : isDiscrete X)
    (hsub : PRE_TOPC.isSubSpace X0 X) : isDiscrete X0 := by
  rw [th15]
  intro A hA
  have hAX : A ⊆ X.carrier := fun x hx => hsub.1 x (hA x hx)
  have hAop : PRE_TOPC.isOpen X A := th15.mp hd A hAX
  have heq : A ∩ X0.carrier = A := XBOOLE_1.th28 hA
  exact (hsub.2 A hA).mpr ⟨A, hAX, hAop, heq.symm⟩

/-- Mizar `TDLAT_3:18`: `X is anti-discrete ↔ ∀ A ⊆ X, A is open → A = ∅ ∨ A = X.carrier`. -/
theorem th18 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isAntiDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isOpen X A →
      A = (∅ : TarskiSet.{u}) ∨ A = X.carrier := by
  constructor
  · intro ha A _ hAop
    unfold PRE_TOPC.isOpen at hAop; rw [ha] at hAop
    exact (TARSKI.def2 _ _ A).mp hAop
  · intro h
    unfold isAntiDiscrete
    apply subset_antisymm
    · intro A hA
      exact (TARSKI.def2 _ _ A).mpr (h A ((ZFMISC_1.def1 X.carrier A).mp (X.topology_family A hA)) hA)
    · intro A hA
      rcases (TARSKI.def2 _ _ A).mp hA with rfl | rfl
      · exact empty_isOpen hX
      · exact hX.1

/-- Mizar `TDLAT_3:19`: `X is anti-discrete ↔ ∀ A ⊆ X, A is closed → A = ∅ ∨ A = X.carrier`. -/
theorem th19 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isAntiDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isClosed X A →
      A = (∅ : TarskiSet.{u}) ∨ A = X.carrier := by
  rw [th18 hX]
  constructor
  · intro h A hA hAcl
    rcases h (PRE_TOPC.compl X.toOneSorted A) compl_sub hAcl with h0 | h1
    · right
      have := congrArg (PRE_TOPC.compl X.toOneSorted) h0
      rw [compl_compl hA, compl_empty] at this
      exact this
    · left
      have := congrArg (PRE_TOPC.compl X.toOneSorted) h1
      rw [compl_compl hA, compl_carrier] at this
      exact this
  · intro h A hA hAop
    rcases h (PRE_TOPC.compl X.toOneSorted A) compl_sub ((isClosed_compl_iff hA).mpr hAop) with h0 | h1
    · right
      have := congrArg (PRE_TOPC.compl X.toOneSorted) h0
      rw [compl_compl hA, compl_empty] at this
      exact this
    · left
      have := congrArg (PRE_TOPC.compl X.toOneSorted) h1
      rw [compl_compl hA, compl_carrier] at this
      exact this

/-- Mizar `TDLAT_3:20`: if `Cl {x} = X.carrier` for every `x ∈ X`, then `X` is anti-discrete. -/
theorem th20 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h : ∀ x, x ∈ X.carrier → PRE_TOPC.Cl X (TARSKI.singleton x) = X.carrier) :
    isAntiDiscrete X := by
  rw [th19 hX]
  intro A hA hAcl
  by_cases hne : A = (∅ : TarskiSet.{u})
  · exact Or.inl hne
  · right
    rcases exists_mem_of_ne_empty hne with ⟨x, hxA⟩
    have hsub : TARSKI.singleton x ⊆ A := fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hxA
    have hcl := Cl_mono (T := X) hsub
    rw [h x (hA x hxA), (PRE_TOPC.th22 hA).1 hAcl] at hcl
    exact subset_antisymm hA hcl

/-- Registration: every subspace of an anti-discrete space is anti-discrete. -/
theorem subSpace_of_antiDiscrete {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (ha : isAntiDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X) : isAntiDiscrete X0 := by
  rw [th18 (PRE_TOPC.subSpace_isTopSpace hX hsub)]
  intro A hA hAop
  rcases (hsub.2 A hA).mp hAop with ⟨U, hUsub, hUop, rfl⟩
  rcases (th18 hX).mp ha U hUsub hUop with rfl | rfl
  · left
    exact TARSKI.extensionality fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).1, fun h => absurd h (not_mem_empty x)⟩
  · right
    exact TARSKI.extensionality fun x =>
      ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).2, fun h => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub.1 x h, h⟩⟩

/-- Mizar `TDLAT_3:21`: `X is almost_discrete ↔ ∀ A ⊆ X, A is open → A is closed`. -/
theorem th21 {X : TopStruct.{u}} :
    isAlmostDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isOpen X A → PRE_TOPC.isClosed X A := Iff.rfl

/-- Mizar `TDLAT_3:22`: `X is almost_discrete ↔ ∀ A ⊆ X, A is closed → A is open`. -/
theorem th22 {X : TopStruct.{u}} :
    isAlmostDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isClosed X A → PRE_TOPC.isOpen X A := by
  rw [th21]
  constructor
  · intro h A hA hAcl
    exact (isClosed_compl_iff hA).mp (h (PRE_TOPC.compl X.toOneSorted A) compl_sub hAcl)
  · intro h A hA hAop
    exact h (PRE_TOPC.compl X.toOneSorted A) compl_sub ((isClosed_compl_iff hA).mpr hAop)

/-- Mizar `TDLAT_3:23`: `X is almost_discrete ↔ ∀ A ⊆ X, A is open → Cl A = A`. -/
theorem th23 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isAlmostDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isOpen X A → PRE_TOPC.Cl X A = A := by
  rw [th21]
  constructor
  · intro h A hA hAop; exact (PRE_TOPC.th22 hA).1 (h A hA hAop)
  · intro h A hA hAop; exact (PRE_TOPC.th22 hA).2 hX (h A hA hAop)

/-- Mizar `TDLAT_3:24`: `X is almost_discrete ↔ ∀ A ⊆ X, A is closed → Int A = A`. -/
theorem th24 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isAlmostDiscrete X ↔ ∀ A, A ⊆ X.carrier → PRE_TOPC.isClosed X A → TOPS_1.Int X A = A := by
  rw [th22]
  constructor
  · intro h A hA hAcl; exact (TOPS_1.th23 hX hA).1 (h A hA hAcl)
  · intro h A hA hAcl; exact (TOPS_1.th23 hX hA).2 (h A hA hAcl)

/-- Mizar `TDLAT_3:25`: if `Cl {x}` is open for every `x ∈ X`, then `X` is almost_discrete. -/
theorem th25 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h : ∀ x, x ∈ X.carrier → PRE_TOPC.isOpen X (PRE_TOPC.Cl X (TARSKI.singleton x))) :
    isAlmostDiscrete X := by
  rw [th22]
  intro A hA hAcl
  let F := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun S => ∃ x, x ∈ A ∧ S = PRE_TOPC.Cl X (TARSKI.singleton x))
  have hFsub : F ⊆ X.topology := by
    intro S hS
    rcases ((AXIOMS.sep_iff _ _ S).mp hS).2 with ⟨x, hxA, rfl⟩
    exact h x (hA x hxA)
  have hun : TARSKI.union F = A := by
    apply TARSKI.extensionality; intro y
    rw [TARSKI.def4]
    constructor
    · rintro ⟨S, hyS, hSF⟩
      rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨x, hxA, rfl⟩
      have hsub : TARSKI.singleton x ⊆ A := fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hxA
      have hcl := Cl_mono (T := X) hsub
      rw [(PRE_TOPC.th22 hA).1 hAcl] at hcl
      exact hcl y hyS
    · intro hyA
      have hs : TARSKI.singleton y ⊆ X.carrier := fun z hz => ((TARSKI.def1 y z).mp hz) ▸ hA y hyA
      exact ⟨PRE_TOPC.Cl X (TARSKI.singleton y),
        PRE_TOPC.th18 hs y ((TARSKI.def1 y y).mpr rfl),
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr Cl_sub_carrier, y, hyA, rfl⟩⟩
  have hFbool : F ⊆ ZFMISC_1.bool X.carrier := fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
  rw [← hun]
  exact hX.2.1 F hFbool hFsub

/-- Mizar `TDLAT_3:26`: `X is discrete ↔ X is almost_discrete ∧ ∀ x ∈ X, {x} is closed`. -/
theorem th26 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isDiscrete X ↔ isAlmostDiscrete X ∧ ∀ x, x ∈ X.carrier → PRE_TOPC.isClosed X (TARSKI.singleton x) := by
  constructor
  · intro hd
    refine ⟨discrete_isAlmostDiscrete hd, fun x hx => ?_⟩
    exact th16.mp hd (TARSKI.singleton x) fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hx
  · rintro ⟨had, hcl⟩
    apply th17 hX
    intro x hx
    have hs : TARSKI.singleton x ⊆ X.carrier := fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hx
    exact th22.mp had (TARSKI.singleton x) hs (hcl x hx)

/-- Registration: every subspace of an almost_discrete space is almost_discrete. -/
theorem subSpace_of_almostDiscrete {X X0 : TopStruct.{u}}
    (had : isAlmostDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X) : isAlmostDiscrete X0 := by
  rw [th21]
  intro A hA hAop
  rcases (hsub.2 A hA).mp hAop with ⟨U, hUsub, hUop, rfl⟩
  have hUc : PRE_TOPC.isOpen X (PRE_TOPC.compl X.toOneSorted U) := th21.mp had U hUsub hUop
  have heq : PRE_TOPC.compl X0.toOneSorted (U ∩ X0.carrier) =
      PRE_TOPC.compl X.toOneSorted U ∩ X0.carrier := by
    apply TARSKI.extensionality; intro x
    rw [compl_iff, XBOOLE_0.def4, XBOOLE_0.def4, compl_iff]
    exact ⟨fun ⟨hx0, hnu⟩ => ⟨⟨hsub.1 x hx0, fun hu => hnu ⟨hu, hx0⟩⟩, hx0⟩,
           fun ⟨⟨_, hnu⟩, hx0⟩ => ⟨hx0, fun h => hnu h.1⟩⟩
  unfold PRE_TOPC.isClosed
  have hcs : PRE_TOPC.compl X.toOneSorted U ∩ X0.carrier ⊆ X0.carrier := fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  rw [heq]
  exact (hsub.2 _ hcs).mpr ⟨PRE_TOPC.compl X.toOneSorted U, compl_sub, hUc, rfl⟩


-- =========================================================================
-- Section 3: Extremally disconnected spaces (Def4, Th27–Th36)
-- =========================================================================

/-- Mizar `TDLAT_3:def 4`: `X is extremally_disconnected` iff the closure of every open set is open. -/
def isExtremallyDisconnected (X : TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ X.carrier → PRE_TOPC.isOpen X A → PRE_TOPC.isOpen X (PRE_TOPC.Cl X A)

/-- Registration: every almost_discrete space is extremally_disconnected. -/
theorem almostDiscrete_isExtremallyDisconnected {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : isAlmostDiscrete X) : isExtremallyDisconnected X :=
  fun A hA hAop => ((th23 hX).mp had A hA hAop).symm ▸ hAop

/-- Mizar `TDLAT_3:27`: `X is extremally_disconnected ↔ ∀ A ⊆ X, A is closed → Int A is closed`. -/
theorem th27 {X : TopStruct.{u}} :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → PRE_TOPC.isClosed X A → PRE_TOPC.isClosed X (TOPS_1.Int X A) := by
  constructor
  · intro hed A _ hAcl
    have h1 := hed (PRE_TOPC.compl X.toOneSorted A) compl_sub hAcl
    rw [th2] at h1
    exact h1
  · intro h A hA hAop
    have h1 := h (PRE_TOPC.compl X.toOneSorted A) compl_sub ((isClosed_compl_iff hA).mpr hAop)
    rw [th3 hA] at h1
    exact (isClosed_compl_iff Cl_sub_carrier).mp h1

/-- Mizar `TDLAT_3:28`: `X is extremally_disconnected ↔ ∀ open A B, A misses B → Cl A misses Cl B`. -/
theorem th28 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A B, A ⊆ X.carrier → B ⊆ X.carrier → PRE_TOPC.isOpen X A → PRE_TOPC.isOpen X B →
        XBOOLE_0.misses A B → XBOOLE_0.misses (PRE_TOPC.Cl X A) (PRE_TOPC.Cl X B) := by
  constructor
  · intro hed A B hA hB hAop hBop hmiss
    apply Classical.byContradiction; intro hnm
    have hne : PRE_TOPC.Cl X A ∩ PRE_TOPC.Cl X B ≠ (∅ : TarskiSet.{u}) := hnm
    rcases exists_mem_of_ne_empty hne with ⟨x, hx⟩
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxClA, hxClB⟩
    have hClAop : PRE_TOPC.isOpen X (PRE_TOPC.Cl X A) := hed A hA hAop
    have hinter1 : PRE_TOPC.Cl X A ∩ B ≠ (∅ : TarskiSet.{u}) := by
      intro heq
      have hsub : B ⊆ PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A) := by
        intro y hyB
        refine compl_iff.mpr ⟨hB y hyB, fun hyClA => ?_⟩
        exact not_mem_empty y (heq ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hyClA, hyB⟩)
      have hcl := Cl_mono (T := X) hsub
      have hclC : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A)) :=
        (isClosed_compl_iff Cl_sub_carrier).mpr hClAop
      rw [(PRE_TOPC.th22 compl_sub).1 hclC] at hcl
      exact (compl_iff.mp (hcl x hxClB)).2 hxClA
    rcases exists_mem_of_ne_empty hinter1 with ⟨y, hy⟩
    rcases (XBOOLE_0.def4 _ _ y).mp hy with ⟨hyClA, hyB⟩
    have hsubA : A ⊆ PRE_TOPC.compl X.toOneSorted B := by
      intro z hzA
      refine compl_iff.mpr ⟨hA z hzA, fun hzB => ?_⟩
      exact not_mem_empty z (hmiss ▸ (XBOOLE_0.def4 A B z).mpr ⟨hzA, hzB⟩)
    have hclA := Cl_mono (T := X) hsubA
    have hBclC : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted B) :=
      (isClosed_compl_iff hB).mpr hBop
    rw [(PRE_TOPC.th22 compl_sub).1 hBclC] at hclA
    exact (compl_iff.mp (hclA y hyClA)).2 hyB
  · intro h A hA hAop
    let B := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A)
    have hBop : PRE_TOPC.isOpen X B := Cl_isClosed hX
    have hmiss : XBOOLE_0.misses A B := by
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
      rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxA, hxB⟩
      exact absurd (PRE_TOPC.th18 hA x hxA) (compl_iff.mp hxB).2
    have hclmiss := h A B hA compl_sub hAop hBop hmiss
    have hBsub : B ⊆ PRE_TOPC.Cl X B := PRE_TOPC.th18 compl_sub
    have hClBsub : PRE_TOPC.Cl X B ⊆ B := by
      intro x hxClB
      refine compl_iff.mpr ⟨Cl_sub_carrier x hxClB, fun hxClA => ?_⟩
      exact not_mem_empty x (hclmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxClA, hxClB⟩)
    have hBcl : PRE_TOPC.isClosed X B :=
      (PRE_TOPC.th22 compl_sub).2 hX (subset_antisymm hClBsub hBsub)
    exact (isClosed_compl_iff Cl_sub_carrier).mp hBcl

/-- Mizar `TDLAT_3:29`: `X is extremally_disconnected ↔ ∀ closed A B, A ∪ B = X → Int A ∪ Int B = X`. -/
theorem th29 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A B, A ⊆ X.carrier → B ⊆ X.carrier → PRE_TOPC.isClosed X A → PRE_TOPC.isClosed X B →
        A ∪ B = X.carrier → TOPS_1.Int X A ∪ TOPS_1.Int X B = X.carrier := by
  rw [th28 hX]
  constructor
  · intro h A B hA hB hAcl hBcl hun
    have hmiss : XBOOLE_0.misses (PRE_TOPC.compl X.toOneSorted A) (PRE_TOPC.compl X.toOneSorted B) := by
      change PRE_TOPC.compl X.toOneSorted A ∩ PRE_TOPC.compl X.toOneSorted B = (∅ : TarskiSet.{u})
      rw [← compl_union, hun, compl_carrier]
    have hcm := h _ _ compl_sub compl_sub hAcl hBcl hmiss
    rw [th2, th2] at hcm
    change PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X A) ∩ PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X B) = (∅ : TarskiSet.{u}) at hcm
    rw [← compl_union] at hcm
    have := congrArg (PRE_TOPC.compl X.toOneSorted) hcm
    have hsub : TOPS_1.Int X A ∪ TOPS_1.Int X B ⊆ X.carrier := fun x hx =>
      ((XBOOLE_0.def3 _ _ x).mp hx).elim (Int_sub_carrier x) (Int_sub_carrier x)
    rw [compl_compl hsub, compl_empty] at this
    exact this
  · intro h A B hA hB hAop hBop hmiss
    have hun : PRE_TOPC.compl X.toOneSorted A ∪ PRE_TOPC.compl X.toOneSorted B = X.carrier := by
      rw [← compl_inter]
      change PRE_TOPC.compl X.toOneSorted (A ∩ B) = X.carrier
      rw [hmiss, compl_empty]
    have hi := h _ _ compl_sub compl_sub ((isClosed_compl_iff hA).mpr hAop) ((isClosed_compl_iff hB).mpr hBop) hun
    rw [th3 hA, th3 hB, ← compl_inter] at hi
    have := congrArg (PRE_TOPC.compl X.toOneSorted) hi
    have hsub : PRE_TOPC.Cl X A ∩ PRE_TOPC.Cl X B ⊆ X.carrier := fun x hx =>
      Cl_sub_carrier x ((XBOOLE_0.def4 _ _ x).mp hx).1
    rw [compl_compl hsub, compl_carrier] at this
    exact this

/-- Mizar `TDLAT_3:30`: `X is extremally_disconnected ↔ ∀ open A, Cl A = Int Cl A`. -/
theorem th30 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → PRE_TOPC.isOpen X A → PRE_TOPC.Cl X A = TOPS_1.Int X (PRE_TOPC.Cl X A) := by
  constructor
  · intro hed A hA hAop; exact ((TOPS_1.th23 hX Cl_sub_carrier).1 (hed A hA hAop)).symm
  · intro h A hA hAop; exact (TOPS_1.th23 hX Cl_sub_carrier).2 (h A hA hAop).symm

/-- Mizar `TDLAT_3:31`: `X is extremally_disconnected ↔ ∀ closed A, Int A = Cl Int A`. -/
theorem th31 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → PRE_TOPC.isClosed X A → TOPS_1.Int X A = PRE_TOPC.Cl X (TOPS_1.Int X A) := by
  rw [th27]
  constructor
  · intro h A hA hAcl; exact ((PRE_TOPC.th22 Int_sub_carrier).1 (h A hA hAcl)).symm
  · intro h A hA hAcl; exact (PRE_TOPC.th22 Int_sub_carrier).2 hX (h A hA hAcl).symm

/-- Mizar `TDLAT_3:32`: `X is extremally_disconnected ↔ ∀ condensed A, A is closed ∧ A is open`. -/
theorem th32 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → TOPS_1.isCondensed X A → PRE_TOPC.isClosed X A ∧ PRE_TOPC.isOpen X A := by
  constructor
  · intro hed A hA hcond
    have h1 := hed (TOPS_1.Int X A) Int_sub_carrier (TOPS_1.Int_isOpen hX A)
    have hsub : PRE_TOPC.Cl X (TOPS_1.Int X A) ⊆ TOPS_1.Int X (PRE_TOPC.Cl X A) := by
      have h2 := TOPS_1.th24 hX Cl_sub_carrier h1 (Cl_mono (TOPS_1.th16 hA))
      exact h2
    have h8 := th8 hX hA hcond hsub
    exact ⟨h8.2, h8.1⟩
  · intro h A hA hAop
    have hcc : TOPS_1.isClosedCondensed X (PRE_TOPC.Cl X A) := by
      unfold TOPS_1.isClosedCondensed
      apply subset_antisymm
      · exact Cl_mono (TOPS_1.th24 hX hA hAop (PRE_TOPC.th18 hA))
      · have h1 := Cl_mono (T := X) (TOPS_1.th16 (T := PRE_TOPC.Cl X A) Cl_sub_carrier)
        rwa [PRE_TOPC.Cl_idempotent] at h1
    have hcond : TOPS_1.isCondensed X (PRE_TOPC.Cl X A) :=
      ((TOPS_1.th66 hX Cl_sub_carrier).2 hcc).2
    exact (h (PRE_TOPC.Cl X A) Cl_sub_carrier hcond).2

/-- Mizar `TDLAT_3:33`: `X is extremally_disconnected ↔ ∀ condensed A, A is closed_condensed ∧ A is open_condensed`. -/
theorem th33 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → TOPS_1.isCondensed X A →
        TOPS_1.isClosedCondensed X A ∧ TOPS_1.isOpenCondensed X A := by
  rw [th32 hX]
  constructor
  · intro h A hA hcond
    rcases h A hA hcond with ⟨hcl, hop⟩
    exact ⟨(TOPS_1.th66 hX hA).1 ⟨hcl, hcond⟩, (TOPS_1.th67 hX hA).1 ⟨hop, hcond⟩⟩
  · intro h A hA hcond
    rcases h A hA hcond with ⟨hcc, hoc⟩
    exact ⟨((TOPS_1.th66 hX hA).2 hcc).1, ((TOPS_1.th67 hX hA).2 hoc).1⟩

/-- Mizar `TDLAT_3:34`: `X is extremally_disconnected ↔ ∀ condensed A, Int Cl A = Cl Int A`. -/
theorem th34 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → TOPS_1.isCondensed X A →
        TOPS_1.Int X (PRE_TOPC.Cl X A) = PRE_TOPC.Cl X (TOPS_1.Int X A) := by
  rw [th33 hX]
  constructor
  · intro h A hA hcond
    rcases h A hA hcond with ⟨hcc, hoc⟩
    exact hoc.symm.trans hcc
  · intro h A hA hcond
    have heq := h A hA hcond
    have h7 := th7 hcond (heq ▸ fun _ hx => hx)
    exact ⟨h7.2, h7.1⟩

/-- Mizar `TDLAT_3:35`: `X is extremally_disconnected ↔ ∀ condensed A, Int A = Cl A`. -/
theorem th35 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier → TOPS_1.isCondensed X A → TOPS_1.Int X A = PRE_TOPC.Cl X A := by
  rw [th34 hX]
  constructor
  · intro h A hA hcond
    rcases th9 hX hA hcond with ⟨h1, h2⟩
    exact h1.symm.trans ((h A hA hcond).trans h2.symm)
  · intro h A hA hcond
    rcases th9 hX hA hcond with ⟨h1, h2⟩
    exact h1.trans ((h A hA hcond).trans h2)

/-- Mizar `TDLAT_3:36`: `X is extremally_disconnected ↔ ∀ A, (A is open_condensed ↔ A is closed_condensed)`. -/
theorem th36 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔
      ∀ A, A ⊆ X.carrier →
        (TOPS_1.isOpenCondensed X A → TOPS_1.isClosedCondensed X A) ∧
        (TOPS_1.isClosedCondensed X A → TOPS_1.isOpenCondensed X A) := by
  constructor
  · intro hed A hA
    have h33 := (th33 hX).mp hed
    exact ⟨fun hoc => (h33 A hA ((TOPS_1.th67 hX hA).2 hoc).2).1,
           fun hcc => (h33 A hA ((TOPS_1.th66 hX hA).2 hcc).2).2⟩
  · intro h A hA hAop
    have hcc : TOPS_1.isClosedCondensed X (PRE_TOPC.Cl X A) := by
      unfold TOPS_1.isClosedCondensed
      apply subset_antisymm
      · exact Cl_mono (TOPS_1.th24 hX hA hAop (PRE_TOPC.th18 hA))
      · have h1 := Cl_mono (T := X) (TOPS_1.th16 (T := PRE_TOPC.Cl X A) Cl_sub_carrier)
        rwa [PRE_TOPC.Cl_idempotent] at h1
    have hoc := (h (PRE_TOPC.Cl X A) Cl_sub_carrier).2 hcc
    exact ((TOPS_1.th67 hX Cl_sub_carrier).2 hoc).1

-- =========================================================================
-- Section 4: Hereditarily extremally disconnected spaces (Def5, Th37–Th38)
-- =========================================================================

/-- Mizar `TDLAT_3:def 5`: `X is hereditarily_extremally_disconnected` iff every nonempty subspace is extremally disconnected. -/
def isHereditarilyExtremallyDisconnected (X : TopStruct.{u}) : Prop :=
  ∀ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X → X0.carrier ≠ (∅ : TarskiSet.{u}) →
    isExtremallyDisconnected X0

/-- Registration: hereditarily_extremally_disconnected implies extremally_disconnected (for nonempty `X`). -/
theorem heredExtremallyDisconnected_isExtremallyDisconnected {X : TopStruct.{u}}
    (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hhed : isHereditarilyExtremallyDisconnected X) :
    isExtremallyDisconnected X :=
  hhed X (TSEP_1.th2 X) hne

/-- Mizar `TDLAT_3:37`: every dense subspace of an extremally disconnected space is extremally disconnected. -/
theorem th37 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hed : isExtremallyDisconnected X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hdense : TOPS_1.isDense X X0.carrier) :
    isExtremallyDisconnected X0 := by
  intro A hA hAop
  rcases (hsub.2 A hA).mp hAop with ⟨U, hUsub, hUop, rfl⟩
  have hCl_eq : PRE_TOPC.Cl X (U ∩ X0.carrier) = PRE_TOPC.Cl X U := by
    apply subset_antisymm
    · exact Cl_mono XBOOLE_1.th17
    · intro x hxClU
      apply Classical.byContradiction; intro hnx
      let V := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (U ∩ X0.carrier))
      have hVop : PRE_TOPC.isOpen X V := Cl_isClosed hX
      have hxV : x ∈ V := compl_iff.mpr ⟨Cl_sub_carrier x hxClU, hnx⟩
      have hVU_ne : V ∩ U ≠ (∅ : TarskiSet.{u}) := by
        intro heq
        have hUsubV : U ⊆ PRE_TOPC.compl X.toOneSorted V := by
          intro y hyU
          refine compl_iff.mpr ⟨hUsub y hyU, fun hyV => ?_⟩
          exact not_mem_empty y (heq ▸ (XBOOLE_0.def4 V U y).mpr ⟨hyV, hyU⟩)
        have hcl := Cl_mono (T := X) hUsubV
        have hclV : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted V) :=
          (isClosed_compl_iff compl_sub).mpr hVop
        rw [(PRE_TOPC.th22 compl_sub).1 hclV] at hcl
        exact (compl_iff.mp (hcl x hxClU)).2 hxV
      rcases exists_mem_of_ne_empty hVU_ne with ⟨y, hyVU⟩
      have hVUop : PRE_TOPC.isOpen X (V ∩ U) := hX.2.2 V U compl_sub hUsub hVop hUop
      have hVUsub : V ∩ U ⊆ X.carrier := fun z hz => hUsub z ((XBOOLE_0.def4 V U z).mp hz).2
      have hhit : (V ∩ U) ∩ X0.carrier ≠ (∅ : TarskiSet.{u}) := by
        intro heq
        have hX0sub : X0.carrier ⊆ PRE_TOPC.compl X.toOneSorted (V ∩ U) := by
          intro z hz0
          refine compl_iff.mpr ⟨hsub.1 z hz0, fun hzVU => ?_⟩
          exact not_mem_empty z (heq ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzVU, hz0⟩)
        have hcl := Cl_mono (T := X) hX0sub
        have hclVU : PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted (V ∩ U)) :=
          (isClosed_compl_iff hVUsub).mpr hVUop
        rw [hdense, (PRE_TOPC.th22 compl_sub).1 hclVU] at hcl
        exact (compl_iff.mp (hcl y (hVUsub y hyVU))).2 hyVU
      rcases exists_mem_of_ne_empty hhit with ⟨z, hz⟩
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzVU, hz0⟩
      rcases (XBOOLE_0.def4 V U z).mp hzVU with ⟨hzV, hzU⟩
      have hzUX0 : z ∈ U ∩ X0.carrier := (XBOOLE_0.def4 U X0.carrier z).mpr ⟨hzU, hz0⟩
      have hUX0sub : U ∩ X0.carrier ⊆ X.carrier := fun w hw => hsub.1 w ((XBOOLE_0.def4 U X0.carrier w).mp hw).2
      exact (compl_iff.mp hzV).2 (PRE_TOPC.th18 hUX0sub z hzUX0)
  have hsubCl : PRE_TOPC.Cl X0 (U ∩ X0.carrier) = PRE_TOPC.Cl X (U ∩ X0.carrier) ∩ X0.carrier :=
    PRE_TOPC.th17 hsub hA
  have hcs : PRE_TOPC.Cl X U ∩ X0.carrier ⊆ X0.carrier := fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  rw [hsubCl, hCl_eq]
  exact (hsub.2 _ hcs).mpr ⟨PRE_TOPC.Cl X U, Cl_sub_carrier, hed U hUsub hUop, rfl⟩

/-- Registration: every open subspace of an extremally disconnected space is extremally disconnected. -/
theorem openSubSpace_isExtremallyDisconnected {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hed : isExtremallyDisconnected X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hop : TSEP_1.isOpenSubSpace X X0) :
    isExtremallyDisconnected X0 := by
  intro A hA hAop
  rcases (hsub.2 A hA).mp hAop with ⟨U, hUsub, hUop, rfl⟩
  have hX0op : PRE_TOPC.isOpen X X0.carrier := (TSEP_1.th16 hsub rfl).mp hop
  have hAXop : PRE_TOPC.isOpen X (U ∩ X0.carrier) := hX.2.2 U X0.carrier hUsub hsub.1 hUop hX0op
  have hAX : U ∩ X0.carrier ⊆ X.carrier := fun x hx => hsub.1 x (hA x hx)
  have hsubCl : PRE_TOPC.Cl X0 (U ∩ X0.carrier) = PRE_TOPC.Cl X (U ∩ X0.carrier) ∩ X0.carrier :=
    PRE_TOPC.th17 hsub hA
  have hcs : PRE_TOPC.Cl X (U ∩ X0.carrier) ∩ X0.carrier ⊆ X0.carrier :=
    fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  rw [hsubCl]
  exact (hsub.2 _ hcs).mpr ⟨PRE_TOPC.Cl X (U ∩ X0.carrier), Cl_sub_carrier, hed _ hAX hAXop, rfl⟩

/-- Registration: every subspace of a hereditarily extremally disconnected space is hereditarily extremally disconnected. -/
theorem subSpace_of_heredExtremallyDisconnected {X X0 : TopStruct.{u}}
    (hhed : isHereditarilyExtremallyDisconnected X) (hsub : PRE_TOPC.isSubSpace X0 X) :
    isHereditarilyExtremallyDisconnected X0 := by
  intro X1 hsub1 hne1
  have hsub1X : PRE_TOPC.isSubSpace X1 X := TSEP_1.th7 hsub hsub1
  exact hhed X1 hsub1X hne1

/-- Mizar `TDLAT_3:38`: if every closed nonempty subspace of `X` is extremally disconnected,
then `X` is hereditarily extremally disconnected. -/
theorem th38 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h : ∀ Y : TopStruct.{u}, PRE_TOPC.isSubSpace Y X → PRE_TOPC.isClosed X Y.carrier →
      Y.carrier ≠ (∅ : TarskiSet.{u}) → isExtremallyDisconnected Y) :
    isHereditarilyExtremallyDisconnected X := by
  intro X0 hsub0 hne0
  let A := PRE_TOPC.Cl X X0.carrier
  let Y := PRE_TOPC.restrictTop X A
  have hYsub : PRE_TOPC.isSubSpace Y X := PRE_TOPC.restrictTop_isSubSpace Cl_sub_carrier
  have hYcl : PRE_TOPC.isClosed X Y.carrier := Cl_isClosed hX
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro heq
    rcases exists_mem_of_ne_empty hne0 with ⟨x, hx0⟩
    exact not_mem_empty x (heq ▸ PRE_TOPC.th18 hsub0.1 x hx0)
  have hYed : isExtremallyDisconnected Y := h Y hYsub hYcl hYne
  have hX0Y : X0.carrier ⊆ Y.carrier := PRE_TOPC.th18 hsub0.1
  have hsub0Y : PRE_TOPC.isSubSpace X0 Y := (TSEP_1.th4 hsub0 hYsub).mp hX0Y
  have hdense : TOPS_1.isDense Y X0.carrier := by
    unfold TOPS_1.isDense
    rw [PRE_TOPC.th17 hYsub hX0Y]
    exact XBOOLE_1.th28 (fun _ hx => hx)
  exact th37 (PRE_TOPC.subSpace_isTopSpace hX hYsub) hYed hsub0Y hdense

-- =========================================================================
-- Section 5: Lattice of domains of extremally disconnected spaces (Th39–Th53)
-- =========================================================================

/-- Mizar `TDLAT_3:39`: in an extremally disconnected space, `Domains_of Y = Closed_Domains_of Y`. -/
theorem th39 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) :
    TDLAT_1.DomainsOf Y = TDLAT_1.ClosedDomainsOf Y := by
  apply TARSKI.extensionality; intro A
  rw [TDLAT_1.mem_DomainsOf, TDLAT_1.mem_ClosedDomainsOf]
  exact ⟨fun ⟨hA, hcond⟩ => ⟨hA, ((th33 hY).mp hed A hA hcond).1⟩,
         fun ⟨hA, hcc⟩ => ⟨hA, ((TOPS_1.th66 hY hA).2 hcc).2⟩⟩

/-- Mizar `TDLAT_3:40`: in an extremally disconnected space,
`D-Union Y = CLD-Union Y` and `D-Meet Y = CLD-Meet Y`. -/
theorem th40 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) :
    TDLAT_1.DomainsUnion Y = TDLAT_1.ClosedDomainsUnion Y ∧
    TDLAT_1.DomainsMeet Y = TDLAT_1.ClosedDomainsMeet Y := by
  have heq := th39 hY hed
  have hfun_eq : ∀ f g : TarskiSet.{u},
      BINOP_1.isBinOp f (TDLAT_1.DomainsOf Y) →
      BINOP_1.isBinOp g (TDLAT_1.ClosedDomainsOf Y) →
      (∀ A B, A ∈ TDLAT_1.ClosedDomainsOf Y → B ∈ TDLAT_1.ClosedDomainsOf Y →
        BINOP_1.apply2 f A B = BINOP_1.apply2 g A B) → f = g := by
    intro f g hf hg hpt
    have hdomf : RELAT_1.dom f = ZFMISC_1.product (TDLAT_1.DomainsOf Y) (TDLAT_1.DomainsOf Y) :=
      hf.2.1 (TDLAT_1.DomainsOf_nonempty hY)
    have hdomg : RELAT_1.dom g = ZFMISC_1.product (TDLAT_1.ClosedDomainsOf Y) (TDLAT_1.ClosedDomainsOf Y) :=
      hg.2.1 (TDLAT_1.ClosedDomainsOf_nonempty hY)
    apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      have hpair := hf.1.2 p hp
      rcases (ZFMISC_1.def2 _ _ _).mp hpair with ⟨ab, v, hab, _, rfl⟩
      rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
      have ha' : a ∈ TDLAT_1.ClosedDomainsOf Y := heq ▸ ha
      have hb' : b ∈ TDLAT_1.ClosedDomainsOf Y := heq ▸ hb
      have hv : v = BINOP_1.apply2 f a b := ((FUNCT_1.th1 hf.1.1.2).mp hp).2
      rw [hv, hpt a b ha' hb']
      exact (FUNCT_1.th1 hg.1.1.2).mpr
        ⟨hdomg.symm ▸ (ZFMISC_1.th87).mpr ⟨ha', hb'⟩, rfl⟩
    · intro hp
      have hpair := hg.1.2 p hp
      rcases (ZFMISC_1.def2 _ _ _).mp hpair with ⟨ab, v, hab, _, rfl⟩
      rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha', hb', rfl⟩
      have ha : a ∈ TDLAT_1.DomainsOf Y := heq.symm ▸ ha'
      have hb : b ∈ TDLAT_1.DomainsOf Y := heq.symm ▸ hb'
      have hv : v = BINOP_1.apply2 g a b := ((FUNCT_1.th1 hg.1.1.2).mp hp).2
      rw [hv, ← hpt a b ha' hb']
      exact (FUNCT_1.th1 hf.1.1.2).mpr
        ⟨hdomf.symm ▸ (ZFMISC_1.th87).mpr ⟨ha, hb⟩, rfl⟩
  exact ⟨hfun_eq _ _ (TDLAT_1.DomainsUnion_isBinOp hY) (TDLAT_1.ClosedDomainsUnion_isBinOp hY)
           (fun _ _ ha hb => (TDLAT_1.th32 hY ha hb).symm),
         hfun_eq _ _ (TDLAT_1.DomainsMeet_isBinOp hY) (TDLAT_1.ClosedDomainsMeet_isBinOp hY)
           (fun _ _ ha hb => (TDLAT_1.th33 hY ha hb).symm)⟩

/-- Mizar `TDLAT_3:41`: in an extremally disconnected space,
`Domains_Lattice Y = Closed_Domains_Lattice Y`. -/
theorem th41 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) :
    TDLAT_1.DomainsLattice hY = TDLAT_1.ClosedDomainsLattice hY := by
  have h39 := th39 hY hed
  have h40 := th40 hY hed
  have hmk : ∀ (L1 L2 : LATTICES.LattStr.{u}),
      L1.carrier = L2.carrier → L1.L_join = L2.L_join → L1.L_meet = L2.L_meet → L1 = L2 := by
    rintro ⟨⟨⟨_⟩, _, _⟩, _, _⟩ ⟨⟨⟨_⟩, _, _⟩, _, _⟩ rfl rfl rfl; rfl
  exact hmk _ _ h39 h40.1 h40.2

/-- Mizar `TDLAT_3:42`: in an extremally disconnected space, `Domains_of Y = Open_Domains_of Y`. -/
theorem th42 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) :
    TDLAT_1.DomainsOf Y = TDLAT_1.OpenDomainsOf Y := by
  apply TARSKI.extensionality; intro A
  rw [TDLAT_1.mem_DomainsOf, TDLAT_1.mem_OpenDomainsOf]
  exact ⟨fun ⟨hA, hcond⟩ => ⟨hA, ((th33 hY).mp hed A hA hcond).2⟩,
         fun ⟨hA, hoc⟩ => ⟨hA, ((TOPS_1.th67 hY hA).2 hoc).2⟩⟩

/-- Mizar `TDLAT_3:43`: in an extremally disconnected space,
`D-Union Y = OPD-Union Y` and `D-Meet Y = OPD-Meet Y`. -/
theorem th43 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) :
    TDLAT_1.DomainsUnion Y = TDLAT_1.OpenDomainsUnion Y ∧
    TDLAT_1.DomainsMeet Y = TDLAT_1.OpenDomainsMeet Y := by
  have heq := th42 hY hed
  have hfun_eq : ∀ f g : TarskiSet.{u},
      BINOP_1.isBinOp f (TDLAT_1.DomainsOf Y) →
      BINOP_1.isBinOp g (TDLAT_1.OpenDomainsOf Y) →
      (∀ A B, A ∈ TDLAT_1.OpenDomainsOf Y → B ∈ TDLAT_1.OpenDomainsOf Y →
        BINOP_1.apply2 f A B = BINOP_1.apply2 g A B) → f = g := by
    intro f g hf hg hpt
    have hdomf : RELAT_1.dom f = ZFMISC_1.product (TDLAT_1.DomainsOf Y) (TDLAT_1.DomainsOf Y) :=
      hf.2.1 (TDLAT_1.DomainsOf_nonempty hY)
    have hdomg : RELAT_1.dom g = ZFMISC_1.product (TDLAT_1.OpenDomainsOf Y) (TDLAT_1.OpenDomainsOf Y) :=
      hg.2.1 (TDLAT_1.OpenDomainsOf_nonempty hY)
    apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      have hpair := hf.1.2 p hp
      rcases (ZFMISC_1.def2 _ _ _).mp hpair with ⟨ab, v, hab, _, rfl⟩
      rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
      have ha' : a ∈ TDLAT_1.OpenDomainsOf Y := heq ▸ ha
      have hb' : b ∈ TDLAT_1.OpenDomainsOf Y := heq ▸ hb
      have hv : v = BINOP_1.apply2 f a b := ((FUNCT_1.th1 hf.1.1.2).mp hp).2
      rw [hv, hpt a b ha' hb']
      exact (FUNCT_1.th1 hg.1.1.2).mpr
        ⟨hdomg.symm ▸ (ZFMISC_1.th87).mpr ⟨ha', hb'⟩, rfl⟩
    · intro hp
      have hpair := hg.1.2 p hp
      rcases (ZFMISC_1.def2 _ _ _).mp hpair with ⟨ab, v, hab, _, rfl⟩
      rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha', hb', rfl⟩
      have ha : a ∈ TDLAT_1.DomainsOf Y := heq.symm ▸ ha'
      have hb : b ∈ TDLAT_1.DomainsOf Y := heq.symm ▸ hb'
      have hv : v = BINOP_1.apply2 g a b := ((FUNCT_1.th1 hg.1.1.2).mp hp).2
      rw [hv, ← hpt a b ha' hb']
      exact (FUNCT_1.th1 hf.1.1.2).mpr
        ⟨hdomf.symm ▸ (ZFMISC_1.th87).mpr ⟨ha, hb⟩, rfl⟩
  exact ⟨hfun_eq _ _ (TDLAT_1.DomainsUnion_isBinOp hY) (TDLAT_1.OpenDomainsUnion_isBinOp hY)
           (fun _ _ ha hb => (TDLAT_1.th36 hY ha hb).symm),
         hfun_eq _ _ (TDLAT_1.DomainsMeet_isBinOp hY) (TDLAT_1.OpenDomainsMeet_isBinOp hY)
           (fun _ _ ha hb => (TDLAT_1.th37 hY ha hb).symm)⟩

/-- Mizar `TDLAT_3:44`: in an extremally disconnected space,
`Domains_Lattice Y = Open_Domains_Lattice Y`. -/
theorem th44 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) :
    TDLAT_1.DomainsLattice hY = TDLAT_1.OpenDomainsLattice hY := by
  have h42 := th42 hY hed
  have h43 := th43 hY hed
  have hmk : ∀ (L1 L2 : LATTICES.LattStr.{u}),
      L1.carrier = L2.carrier → L1.L_join = L2.L_join → L1.L_meet = L2.L_meet → L1 = L2 := by
    rintro ⟨⟨⟨_⟩, _, _⟩, _, _⟩ ⟨⟨⟨_⟩, _, _⟩, _, _⟩ rfl rfl rfl; rfl
  exact hmk _ _ h42 h43.1 h43.2

/-- Mizar `TDLAT_3:45`: in an extremally disconnected space,
`(D-Union Y).(A, B) = A ∪ B` and `(D-Meet Y).(A, B) = A ∩ B`. -/
theorem th45 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.DomainsOf Y) (hB : B ∈ TDLAT_1.DomainsOf Y) :
    BINOP_1.apply2 (TDLAT_1.DomainsUnion Y) A B = A ∪ B ∧
    BINOP_1.apply2 (TDLAT_1.DomainsMeet Y) A B = A ∩ B := by
  have hAcd : A ∈ TDLAT_1.ClosedDomainsOf Y := th39 hY hed ▸ hA
  have hBcd : B ∈ TDLAT_1.ClosedDomainsOf Y := th39 hY hed ▸ hB
  have hAod : A ∈ TDLAT_1.OpenDomainsOf Y := th42 hY hed ▸ hA
  have hBod : B ∈ TDLAT_1.OpenDomainsOf Y := th42 hY hed ▸ hB
  exact ⟨(TDLAT_1.th32 hY hAcd hBcd).symm.trans (TDLAT_1.def6 hY hAcd hBcd),
         (TDLAT_1.th37 hY hAod hBod).symm.trans (TDLAT_1.def11 hY hAod hBod)⟩

/-- Mizar `TDLAT_3:46`: in `Domains_Lattice Y` for extremally disconnected `Y`,
`a "\/" b = A ∪ B` and `a "/\" b = A ∩ B`. -/
theorem th46 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) {A B : TarskiSet.{u}}
    (hA : A ∈ TDLAT_1.DomainsOf Y) (hB : B ∈ TDLAT_1.DomainsOf Y) :
    LATTICES.join (TDLAT_1.DomainsLattice hY).toJoinSemiLattStr A B = A ∪ B ∧
    LATTICES.meet (TDLAT_1.DomainsLattice hY).toMeetSemiLattStr A B = A ∩ B :=
  th45 hY hed hA hB

/-- Mizar `TDLAT_3:47`: in an extremally disconnected space,
`"\/"(F, Domains_Lattice Y) = Cl (union F)` for any domains-family `F`. -/
theorem th47 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F Y.carrier) (hdom : TDLAT_2.isDomainsFamily Y F) :
    LATTICE3.Sup F (TDLAT_1.DomainsLattice hY) = PRE_TOPC.Cl Y (TARSKI.union F) := by
  rw [th41 hY hed]
  have hcd : TDLAT_2.isClosedDomainsFamily Y F :=
    fun A hA hAF => ((th33 hY).mp hed A hA (hdom A hA hAF)).1
  exact TDLAT_2.th100 hY hF hcd

/-- Mizar `TDLAT_3:48`: in an extremally disconnected space,
`F ≠ ∅ → "/\"(F, Domains_Lattice Y) = Int (meet F)` and `F = ∅ → "/\"(F, Domains_Lattice Y) = [#]Y`. -/
theorem th48 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hed : isExtremallyDisconnected Y) {F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F Y.carrier) (hdom : TDLAT_2.isDomainsFamily Y F) :
    (F ≠ (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.DomainsLattice hY) = TOPS_1.Int Y (SETFAM_1.meet F)) ∧
    (F = (∅ : TarskiSet.{u}) →
      LATTICE3.Inf F (TDLAT_1.DomainsLattice hY) = Y.carrier) := by
  rw [th44 hY hed]
  have hod : TDLAT_2.isOpenDomainsFamily Y F :=
    fun A hA hAF => ((th33 hY).mp hed A hA (hdom A hA hAF)).2
  exact TDLAT_2.th110 hY hF hod

/-- Mizar `TDLAT_3:49`: `X is extremally_disconnected ↔ Domains_Lattice X is M_Lattice` (modular). -/
theorem th49 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔ LATTICES.isModular (TDLAT_1.DomainsLattice hX) := by
  constructor
  · intro hed
    rw [th44 hX hed]
    exact LATTICES.distributive_isModular (TDLAT_1.th38 hX).1 (TDLAT_1.th38 hX).2.2.2
  · intro hmod
    rw [th34 hX]
    intro D hD hDcond
    apply Classical.byContradiction; intro hneq
    let A := TOPS_1.Int X (PRE_TOPC.Cl X D)
    let C := PRE_TOPC.Cl X (TOPS_1.Int X D)
    let B := PRE_TOPC.compl X.toOneSorted C
    have hAC : A ⊆ C := fun x hx => hDcond.2 x (hDcond.1 x hx)
    have hAoc : TOPS_1.isOpenCondensed X A := TDLAT_1.th23 hX hD
    have hCcc : TOPS_1.isClosedCondensed X C := TDLAT_1.th22 hX hD
    have hAdom : A ∈ TDLAT_1.DomainsOf X :=
      TDLAT_1.mem_DomainsOf.mpr ⟨Int_sub_carrier, ((TOPS_1.th67 hX Int_sub_carrier).2 hAoc).2⟩
    have hCdom : C ∈ TDLAT_1.DomainsOf X :=
      TDLAT_1.mem_DomainsOf.mpr ⟨Cl_sub_carrier, ((TOPS_1.th66 hX Cl_sub_carrier).2 hCcc).2⟩
    have hBoc : TOPS_1.isOpenCondensed X B := by
      have hBc : PRE_TOPC.compl X.toOneSorted B = C := compl_compl Cl_sub_carrier
      exact (TOPS_1.th61 compl_sub).mpr (hBc.symm ▸ hCcc)
    have hBdom : B ∈ TDLAT_1.DomainsOf X :=
      TDLAT_1.mem_DomainsOf.mpr ⟨compl_sub, ((TOPS_1.th67 hX compl_sub).2 hBoc).2⟩
    have hBC : B ∩ C = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
      rcases (XBOOLE_0.def4 B C x).mp hx with ⟨hxB, hxC⟩
      exact False.elim ((compl_iff.mp hxB).2 hxC)
    have hClAB : PRE_TOPC.Cl X (A ∪ B) = X.carrier := by
      rw [PRE_TOPC.th20 hX]
      apply subset_antisymm
      · intro x hx; exact ((XBOOLE_0.def3 _ _ x).mp hx).elim (Cl_sub_carrier x) (Cl_sub_carrier x)
      · intro x hx
        by_cases hxC : x ∈ C
        · apply (XBOOLE_0.def3 _ _ x).mpr; left
          exact Cl_mono (Int_mono (PRE_TOPC.th18 hD)) x hxC
        · apply (XBOOLE_0.def3 _ _ x).mpr; right
          exact PRE_TOPC.th18 compl_sub x (compl_iff.mpr ⟨hx, hxC⟩)
    have hjoinAB : LATTICES.join (TDLAT_1.DomainsLattice hX).toJoinSemiLattStr A B = X.carrier := by
      rw [(TDLAT_2.th87 hX hAdom hBdom).1, hClAB, Int_carrier hX]
      apply subset_antisymm
      · intro x hx
        exact ((XBOOLE_0.def3 _ _ x).mp hx).elim id
          (fun h => ((XBOOLE_0.def3 A B x).mp h).elim (Int_sub_carrier x) (compl_sub x))
      · exact XBOOLE_1.th7
    have hcarDom : X.carrier ∈ TDLAT_1.DomainsOf X :=
      TDLAT_1.mem_DomainsOf.mpr ⟨fun _ h => h, by
        unfold TOPS_1.isCondensed; rw [Cl_carrier, Int_carrier hX, Cl_carrier]
        exact ⟨fun _ h => h, fun _ h => h⟩⟩
    have hlhs : LATTICES.meet (TDLAT_1.DomainsLattice hX).toMeetSemiLattStr
        (LATTICES.join (TDLAT_1.DomainsLattice hX).toJoinSemiLattStr A B) C = C := by
      rw [hjoinAB, (TDLAT_2.th87 hX hcarDom hCdom).2]
      have hXC : X.carrier ∩ C = C := by
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.def4]
        exact ⟨fun h => h.2, fun h => ⟨Cl_sub_carrier x h, h⟩⟩
      rw [hXC, ← hCcc]
      exact XBOOLE_1.th28 (fun _ h => h)
    have hmeetBC : LATTICES.meet (TDLAT_1.DomainsLattice hX).toMeetSemiLattStr B C = (∅ : TarskiSet.{u}) := by
      rw [(TDLAT_2.th87 hX hBdom hCdom).2, hBC]
      exact TARSKI.extensionality fun x =>
        ⟨fun hx => ((XBOOLE_0.def4 _ _ x).mp hx).2, fun hx => absurd hx (not_mem_empty x)⟩
    have hemptyDom : (∅ : TarskiSet.{u}) ∈ TDLAT_1.DomainsOf X :=
      TDLAT_1.mem_DomainsOf.mpr ⟨XBOOLE_1.th2, by
        unfold TOPS_1.isCondensed; rw [Cl_empty hX, Int_empty]; exact ⟨XBOOLE_1.th2, XBOOLE_1.th2⟩⟩
    have hrhs : LATTICES.join (TDLAT_1.DomainsLattice hX).toJoinSemiLattStr A
        (LATTICES.meet (TDLAT_1.DomainsLattice hX).toMeetSemiLattStr B C) = A := by
      rw [hmeetBC, (TDLAT_2.th87 hX hAdom hemptyDom).1]
      have hA0 : A ∪ (∅ : TarskiSet.{u}) = A := TARSKI.extensionality fun x => ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim id (fun h0 => absurd h0 (not_mem_empty x)), fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h)⟩
      rw [hA0, ← hAoc]
      exact XBOOLE_1.th12 (fun _ h => h)
    have hleAC : LATTICES.le (TDLAT_1.DomainsLattice hX).toJoinSemiLattStr A C :=
      (TDLAT_2.th89 hX hAdom hCdom).mpr hAC
    have hmeq := hmod A B C hAdom hBdom hCdom hleAC
    -- isModular: a [= c → a / (b / c) = (a / b) / c
    rw [hrhs, hlhs] at hmeq
    exact hneq hmeq

/-- Mizar `TDLAT_3:50`: `Domains_Lattice X = Closed_Domains_Lattice X → X is extremally_disconnected`. -/
theorem th50 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (heq : TDLAT_1.DomainsLattice hX = TDLAT_1.ClosedDomainsLattice hX) :
    isExtremallyDisconnected X := by
  rw [th49 hX, heq]
  exact LATTICES.distributive_isModular (TDLAT_1.th34 hX).1 (TDLAT_1.th34 hX).2.2.2

/-- Mizar `TDLAT_3:51`: `Domains_Lattice X = Open_Domains_Lattice X → X is extremally_disconnected`. -/
theorem th51 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (heq : TDLAT_1.DomainsLattice hX = TDLAT_1.OpenDomainsLattice hX) :
    isExtremallyDisconnected X := by
  rw [th49 hX, heq]
  exact LATTICES.distributive_isModular (TDLAT_1.th38 hX).1 (TDLAT_1.th38 hX).2.2.2

/-- Mizar `TDLAT_3:52`: `Open_Domains_of X = Closed_Domains_of X → X is extremally_disconnected`. -/
theorem th52 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (heq : TDLAT_1.OpenDomainsOf X = TDLAT_1.ClosedDomainsOf X) :
    isExtremallyDisconnected X := by
  rw [th36 hX]
  intro A hA
  constructor
  · intro hoc
    have hmem : A ∈ TDLAT_1.OpenDomainsOf X := TDLAT_1.mem_OpenDomainsOf.mpr ⟨hA, hoc⟩
    rw [heq] at hmem
    exact (TDLAT_1.mem_ClosedDomainsOf.mp hmem).2
  · intro hcc
    have hmem : A ∈ TDLAT_1.ClosedDomainsOf X := TDLAT_1.mem_ClosedDomainsOf.mpr ⟨hA, hcc⟩
    rw [← heq] at hmem
    exact (TDLAT_1.mem_OpenDomainsOf.mp hmem).2

/-- Mizar `TDLAT_3:53`: `X is extremally_disconnected ↔ Domains_Lattice X is B_Lattice` (Boolean). -/
theorem th53 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isExtremallyDisconnected X ↔ LATTICES.isBoolean (TDLAT_1.DomainsLattice hX) := by
  constructor
  · intro hed
    rw [th44 hX hed]
    exact (TDLAT_1.th38 hX).2
  · intro hB
    rw [th49 hX]
    exact LATTICES.distributive_isModular (TDLAT_1.th30 hX).1 hB.2.2

end TDLAT_3

