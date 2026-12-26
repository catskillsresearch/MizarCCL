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
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.LATTICES
public import MizarCCL.REALSET1
public import MizarCCL.NAT_LAT

/-!
# TDLAT_1 — The Lattice of Domains of a Topological Space

1–1 translation of Mizar's `TDLAT_1` (`vendor/mml/tdlat_1.miz`,
*The Lattice of Domains of a Topological Space*, by Zbigniew Karno and Toshihiko Watanabe, 1992).

Covers:
1. Preliminary theorems on `Cl` and `Int` (`th1`–`th13`).
2. Properties of condensed, closed-condensed, and open-condensed subsets (`th14`–`th29`).
3. The lattice of domains `DomainsLattice T` (`Def1`–`Def4`, registration, `th30`).
4. The Boolean lattice of closed domains `ClosedDomainsLattice T` (`Def5`–`Def8`, registration, `th31`–`th34`).
5. The Boolean lattice of open domains `OpenDomainsLattice T` (`Def9`–`Def12`, registration, `th35`–`th38`).
6. Connections between lattices of domains (`th39`–`th44`).
-/

@[expose] public section

namespace TDLAT_1

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 FUNCT_2 BINOP_1 AXIOMS
open STRUCT_0 PRE_TOPC TOPS_1 LATTICES REALSET1 NAT_LAT

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem compl_iff {T : STRUCT_0.OneSorted.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T A ↔ x ∈ T.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff T.carrier A x

private theorem compl_subset {T : STRUCT_0.OneSorted.{u}} (A : TarskiSet.{u}) :
    PRE_TOPC.compl T A ⊆ T.carrier :=
  fun _ hx => (compl_iff.mp hx).1

private theorem compl_union {T : STRUCT_0.OneSorted.{u}} (A B : TarskiSet.{u}) :
    PRE_TOPC.compl T (A ∪ B) = PRE_TOPC.compl T A ∩ PRE_TOPC.compl T B := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, XBOOLE_0.def4, compl_iff, compl_iff, XBOOLE_0.def3]
  exact ⟨fun ⟨hx, hn⟩ => ⟨⟨hx, fun h => hn (Or.inl h)⟩, ⟨hx, fun h => hn (Or.inr h)⟩⟩,
    fun ⟨⟨hx, ha⟩, ⟨_, hb⟩⟩ => ⟨hx, fun h => h.elim ha hb⟩⟩

private theorem compl_inter {T : STRUCT_0.OneSorted.{u}} (A B : TarskiSet.{u}) :
    PRE_TOPC.compl T (A ∩ B) = PRE_TOPC.compl T A ∪ PRE_TOPC.compl T B := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, XBOOLE_0.def3, compl_iff, compl_iff, XBOOLE_0.def4]
  constructor
  · rintro ⟨hx, hn⟩
    by_cases ha : x ∈ A
    · exact Or.inr ⟨hx, fun hb => hn ⟨ha, hb⟩⟩
    · exact Or.inl ⟨hx, ha⟩
  · rintro (⟨hx, ha⟩ | ⟨hx, hb⟩)
    · exact ⟨hx, fun h => ha h.1⟩
    · exact ⟨hx, fun h => hb h.2⟩

private theorem compl_mono {T : STRUCT_0.OneSorted.{u}} {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    PRE_TOPC.compl T B ⊆ PRE_TOPC.compl T A :=
  fun x hx => compl_iff.mpr ⟨(compl_iff.mp hx).1, fun ha => (compl_iff.mp hx).2 (hAB x ha)⟩

private theorem compl_empty (T : STRUCT_0.OneSorted.{u}) :
    PRE_TOPC.compl T (∅ : TarskiSet.{u}) = T.carrier := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩

private theorem compl_carrier (T : STRUCT_0.OneSorted.{u}) :
    PRE_TOPC.compl T T.carrier = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨hx, hn⟩ => hn hx, False.elim⟩

private theorem cl_compl {T : TopStruct.{u}} {A : TarskiSet.{u}} (_hA : A ⊆ T.carrier) :
    PRE_TOPC.Cl T (PRE_TOPC.compl T.toOneSorted A) = PRE_TOPC.compl T.toOneSorted (TOPS_1.Int T A) := by
  unfold TOPS_1.Int
  rw [PRE_TOPC.th3 (PRE_TOPC.Cl_isSubset T _)]

private theorem int_compl {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.compl T.toOneSorted A) = PRE_TOPC.compl T.toOneSorted (PRE_TOPC.Cl T A) := by
  unfold TOPS_1.Int
  rw [PRE_TOPC.th3 hA]

private theorem isClosed_cl {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) := by
  rcases PRE_TOPC.th16 hT hA with ⟨F, hFfam, hFspec, hCleq⟩
  rw [hCleq]
  exact PRE_TOPC.th14 hT hFfam fun C hCF =>
    ((hFspec C ((ZFMISC_1.def1 T.carrier C).mp (hFfam C hCF))).mp hCF).1

private theorem isClosed_union {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hAc : PRE_TOPC.isClosed T A) (hBc : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isClosed T (A ∪ B) := by
  unfold PRE_TOPC.isClosed
  rw [compl_union]
  exact hT.2.2 _ _ (compl_subset A) (compl_subset B) hAc hBc

private theorem isOpen_sdiff_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier)
    (hAo : PRE_TOPC.isOpen T A) (hBc : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isOpen T (A \ B) := by
  have heq : A \ B = A ∩ PRE_TOPC.compl T.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def4, compl_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hA x h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [heq]
  exact hT.2.2 _ _ hA (compl_subset B) hAo hBc

private theorem cl_empty {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.Cl T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (PRE_TOPC.th22 (fun _ h => False.elim (not_mem_empty _ h))).1
    (by unfold PRE_TOPC.isClosed; rw [compl_empty]; exact hT.1)

private theorem cl_carrier {T : TopStruct.{u}} :
    PRE_TOPC.Cl T T.carrier = T.carrier :=
  subset_antisymm (PRE_TOPC.Cl_isSubset T T.carrier) (PRE_TOPC.th18 (TARSKI.subset_refl T.carrier))

private theorem int_empty {T : TopStruct.{u}} :
    TOPS_1.Int T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  subset_antisymm (TOPS_1.th16 (fun _ h => False.elim (not_mem_empty _ h)))
    (fun _ h => False.elim (not_mem_empty _ h))

private theorem int_carrier {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.Int T T.carrier = T.carrier := by
  unfold TOPS_1.Int
  rw [compl_carrier, cl_empty hT, compl_empty]

private theorem open_inter_cl_subset_cl_inter {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {U V : TarskiSet.{u}} (hU : U ⊆ T.carrier) (_hV : V ⊆ T.carrier)
    (hUop : PRE_TOPC.isOpen T U) :
    U ∩ PRE_TOPC.Cl T V ⊆ PRE_TOPC.Cl T (U ∩ V) := by
  intro x hx
  rcases (XBOOLE_0.def4 U (PRE_TOPC.Cl T V) x).mp hx with ⟨hxU, hxClV⟩
  have hneT : ¬ XBOOLE_0.isEmpty T.carrier := fun h => h ⟨x, hU x hxU⟩
  have hneT' : STRUCT_0.isNonEmpty T.toOneSorted := fun h => not_mem_empty x (h ▸ hU x hxU)
  have hpt : PRE_TOPC.isPoint x T.toOneSorted := Or.inr ⟨hneT, hU x hxU⟩
  apply (PRE_TOPC.th24 hpt).mpr
  refine ⟨hneT', fun G hGX hGop hxG => ?_⟩
  have hUGop : PRE_TOPC.isOpen T (U ∩ G) := hT.2.2 U G hU hGX hUop hGop
  have hUGX : U ∩ G ⊆ T.carrier := fun y hy => hU y ((XBOOLE_0.def4 U G y).mp hy).1
  have hxUG : x ∈ U ∩ G := (XBOOLE_0.def4 U G x).mpr ⟨hxU, hxG⟩
  have hne := ((PRE_TOPC.th24 hpt).mp hxClV).2 (U ∩ G) hUGX hUGop hxUG
  intro hem
  apply hne
  apply TARSKI.extensionality; intro y
  rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
  constructor
  · rintro ⟨hyV, hyUG⟩
    rcases (XBOOLE_0.def4 U G y).mp hyUG with ⟨hyU, hyG⟩
    have hy : y ∈ (U ∩ V) ∩ G :=
      (XBOOLE_0.def4 (U ∩ V) G y).mpr ⟨(XBOOLE_0.def4 U V y).mpr ⟨hyU, hyV⟩, hyG⟩
    rw [hem] at hy
    exact not_mem_empty y hy
  · exact False.elim

private theorem cl_int_cl_int {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (_hA : A ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T A))) =
      PRE_TOPC.Cl T (TOPS_1.Int T A) := by
  apply subset_antisymm
  · have h1 : TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T A)) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T A) :=
      TOPS_1.th16 (PRE_TOPC.Cl_isSubset T _)
    have h2 := PRE_TOPC.th19 h1 (T := T)
    rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T _)).1 (isClosed_cl hT (TOPS_1.Int_isSubset T A))] at h2
    exact h2
  · have h1 : TOPS_1.Int T A ⊆ PRE_TOPC.Cl T (TOPS_1.Int T A) :=
      PRE_TOPC.th18 (TOPS_1.Int_isSubset T A)
    have h2 : TOPS_1.Int T A ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T A)) := by
      have hi := TOPS_1.th19 h1 (GX := T)
      rw [TOPS_1.Int_idempotent T A] at hi
      exact hi
    exact PRE_TOPC.th19 h2

private theorem int_cl_int_cl {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T A))) =
      TOPS_1.Int T (PRE_TOPC.Cl T A) := by
  have h := congrArg (PRE_TOPC.compl T.toOneSorted) (cl_int_cl_int hT (compl_subset A))
  rw [int_compl hA, cl_compl (PRE_TOPC.Cl_isSubset T _),
      int_compl (TOPS_1.Int_isSubset T _), cl_compl (PRE_TOPC.Cl_isSubset T _),
      PRE_TOPC.th3 (TOPS_1.Int_isSubset T _), PRE_TOPC.th3 (TOPS_1.Int_isSubset T _)] at h
  exact h

-- ============================================================================
-- 1. Preliminary Theorems on Subsets of Topological Spaces (Th1–Th13)
-- ============================================================================

/-- Mizar `TDLAT_1:1`: `A ∪ B = [#]T ↔ A` ⊆ B`. -/
theorem th1 {T : STRUCT_0.OneSorted.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) :
    A ∪ B = T.carrier ↔ PRE_TOPC.compl T A ⊆ B := by
  constructor
  · intro heq x hx
    rcases compl_iff.mp hx with ⟨hxT, hnxA⟩
    rw [← heq] at hxT
    rcases (XBOOLE_0.def3 A B x).mp hxT with h | h
    · exact False.elim (hnxA h)
    · exact h
  · intro hsub
    apply subset_antisymm
    · intro x hx; exact ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
    · intro x hx
      by_cases ha : x ∈ A
      · exact (XBOOLE_0.def3 A B x).mpr (Or.inl ha)
      · exact (XBOOLE_0.def3 A B x).mpr (Or.inr (hsub x (compl_iff.mpr ⟨hx, ha⟩)))

/-- Mizar `TDLAT_1:2`: `A misses B ↔ B ⊆ A``. -/
theorem th2 {T : STRUCT_0.OneSorted.{u}} {A B : TarskiSet.{u}} (hB : B ⊆ T.carrier) :
    XBOOLE_0.misses A B ↔ B ⊆ PRE_TOPC.compl T A := by
  constructor
  · intro hm x hxB
    refine compl_iff.mpr ⟨hB x hxB, fun hxA => ?_⟩
    have hmem : x ∈ A ∩ B := (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩
    rw [hm] at hmem
    exact not_mem_empty x hmem
  · intro hsub
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hxA, hxB⟩ => (compl_iff.mp (hsub x hxB)).2 hxA, False.elim⟩

/-- Mizar `TDLAT_1:3`: `Cl Int Cl A ⊆ Cl A`. -/
theorem th3 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T A)) ⊆ PRE_TOPC.Cl T A := by
  have h1 := PRE_TOPC.th19 (TOPS_1.th16 (PRE_TOPC.Cl_isSubset T A)) (T := T)
  rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T A)).1 (isClosed_cl hT hA)] at h1
  exact h1

/-- Mizar `TDLAT_1:4`: `Int A ⊆ Int Cl Int A`. -/
theorem th4 {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    TOPS_1.Int T A ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T A)) := by
  have h1 := TOPS_1.th19 (PRE_TOPC.th18 (TOPS_1.Int_isSubset T A)) (GX := T)
  rw [TOPS_1.Int_idempotent T A] at h1
  exact h1

/-- Mizar `TDLAT_1:5`: `Int Cl A = Int Cl Int Cl A`. -/
theorem th5 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T A) =
      TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T A))) :=
  (int_cl_int_cl hT hA).symm

/-- Mizar `TDLAT_1:6`: if `A` or `B` is closed, `Cl Int A ∪ Cl Int B = Cl Int (A ∪ B)`. -/
theorem th6 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier)
    (hcl : PRE_TOPC.isClosed T A ∨ PRE_TOPC.isClosed T B) :
    PRE_TOPC.Cl T (TOPS_1.Int T A) ∪ PRE_TOPC.Cl T (TOPS_1.Int T B) =
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∪ B)) := by
  have hle : PRE_TOPC.Cl T (TOPS_1.Int T A) ∪ PRE_TOPC.Cl T (TOPS_1.Int T B) ⊆
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∪ B)) := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact PRE_TOPC.th19 (TOPS_1.th19 fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inl hy)) x h1
    · exact PRE_TOPC.th19 (TOPS_1.th19 fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inr hy)) x h2
  have haux : ∀ X Y : TarskiSet.{u}, X ⊆ T.carrier → Y ⊆ T.carrier → PRE_TOPC.isClosed T Y →
      PRE_TOPC.Cl T (TOPS_1.Int T (X ∪ Y)) ⊆
        PRE_TOPC.Cl T (TOPS_1.Int T X) ∪ PRE_TOPC.Cl T (TOPS_1.Int T Y) := by
    intro X Y hX hY hYcl
    have hXY : X ∪ Y ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)
    have hUop : PRE_TOPC.isOpen T (TOPS_1.Int T (X ∪ Y) \ Y) :=
      isOpen_sdiff_isClosed hT (TOPS_1.Int_isSubset T _) (TOPS_1.Int_isOpen hT _) hYcl
    have hUsubX : TOPS_1.Int T (X ∪ Y) \ Y ⊆ X := by
      intro x hx
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxi, hnY⟩
      rcases (XBOOLE_0.def3 X Y x).mp (TOPS_1.th16 hXY x hxi) with h | h
      · exact h
      · exact False.elim (hnY h)
    have hUsubIntX : TOPS_1.Int T (X ∪ Y) \ Y ⊆ TOPS_1.Int T X := by
      have h1 := TOPS_1.th19 hUsubX (GX := T)
      rw [(TOPS_1.th23 hT (fun x hx => hX x (hUsubX x hx))).1 hUop] at h1
      exact h1
    have hVop : PRE_TOPC.isOpen T (TOPS_1.Int T (X ∪ Y) \ PRE_TOPC.Cl T (TOPS_1.Int T X)) :=
      isOpen_sdiff_isClosed hT (TOPS_1.Int_isSubset T _) (TOPS_1.Int_isOpen hT _)
        (isClosed_cl hT (TOPS_1.Int_isSubset T X))
    have hVsubY : TOPS_1.Int T (X ∪ Y) \ PRE_TOPC.Cl T (TOPS_1.Int T X) ⊆ Y := by
      intro x hx
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxi, hnCl⟩
      by_cases hxY : x ∈ Y
      · exact hxY
      · exact False.elim (hnCl (PRE_TOPC.th18 (TOPS_1.Int_isSubset T X) x
          (hUsubIntX x ((XBOOLE_0.def5 _ _ x).mpr ⟨hxi, hxY⟩))))
    have hVsubIntY : TOPS_1.Int T (X ∪ Y) \ PRE_TOPC.Cl T (TOPS_1.Int T X) ⊆ TOPS_1.Int T Y := by
      have h1 := TOPS_1.th19 hVsubY (GX := T)
      rw [(TOPS_1.th23 hT (fun x hx => hY x (hVsubY x hx))).1 hVop] at h1
      exact h1
    have hIntSub : TOPS_1.Int T (X ∪ Y) ⊆
        PRE_TOPC.Cl T (TOPS_1.Int T X) ∪ PRE_TOPC.Cl T (TOPS_1.Int T Y) := by
      intro x hxi
      by_cases hxCl : x ∈ PRE_TOPC.Cl T (TOPS_1.Int T X)
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxCl)
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr
          (PRE_TOPC.th18 (TOPS_1.Int_isSubset T Y) x
            (hVsubIntY x ((XBOOLE_0.def5 _ _ x).mpr ⟨hxi, hxCl⟩))))
    have hclU : PRE_TOPC.isClosed T (PRE_TOPC.Cl T (TOPS_1.Int T X) ∪ PRE_TOPC.Cl T (TOPS_1.Int T Y)) :=
      isClosed_union hT (isClosed_cl hT (TOPS_1.Int_isSubset T X))
        (isClosed_cl hT (TOPS_1.Int_isSubset T Y))
    have hsubU : PRE_TOPC.Cl T (TOPS_1.Int T X) ∪ PRE_TOPC.Cl T (TOPS_1.Int T Y) ⊆ T.carrier :=
      fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim
        (PRE_TOPC.Cl_isSubset T _ x) (PRE_TOPC.Cl_isSubset T _ x)
    have hfin := PRE_TOPC.th19 hIntSub (T := T)
    rw [(PRE_TOPC.th22 hsubU).1 hclU] at hfin
    exact hfin
  apply subset_antisymm hle
  rcases hcl with hAcl | hBcl
  · rw [XBOOLE_0.union_comm A B, XBOOLE_0.union_comm (PRE_TOPC.Cl T (TOPS_1.Int T A))]
    exact haux B A hB hA hAcl
  · exact haux A B hA hB hBcl

/-- Mizar `TDLAT_1:7`: if `A` or `B` is open, `Int Cl A ∩ Int Cl B = Int Cl (A ∩ B)`. -/
theorem th7 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier)
    (hop : PRE_TOPC.isOpen T A ∨ PRE_TOPC.isOpen T B) :
    TOPS_1.Int T (PRE_TOPC.Cl T A) ∩ TOPS_1.Int T (PRE_TOPC.Cl T B) =
      TOPS_1.Int T (PRE_TOPC.Cl T (A ∩ B)) := by
  have hcl : PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted A) ∨
      PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted B) :=
    hop.elim
      (fun h => Or.inl (by unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hA]; exact h))
      (fun h => Or.inr (by unfold PRE_TOPC.isClosed; rw [PRE_TOPC.th3 hB]; exact h))
  have h6 := congrArg (PRE_TOPC.compl T.toOneSorted) (th6 hT (compl_subset A) (compl_subset B) hcl)
  rw [compl_union, ← compl_inter,
      int_compl hA, int_compl hB,
      cl_compl (PRE_TOPC.Cl_isSubset T A), cl_compl (PRE_TOPC.Cl_isSubset T B),
      PRE_TOPC.th3 (TOPS_1.Int_isSubset T _), PRE_TOPC.th3 (TOPS_1.Int_isSubset T _),
      int_compl (fun x hx => hA x ((XBOOLE_0.def4 A B x).mp hx).1),
      cl_compl (PRE_TOPC.Cl_isSubset T _),
      PRE_TOPC.th3 (TOPS_1.Int_isSubset T _)] at h6
  exact h6

/-- Mizar `TDLAT_1:8`: `Int (A ∩ Cl A`) = ∅`. -/
theorem th8 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    TOPS_1.Int T (A ∩ PRE_TOPC.Cl T (PRE_TOPC.compl T.toOneSorted A)) = (∅ : TarskiSet.{u}) := by
  rw [← TOPS_1.th17 hT, cl_compl hA]
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    exact (compl_iff.mp (TOPS_1.th16 (compl_subset _) x hx2)).2 hx1
  · exact False.elim

/-- Mizar `TDLAT_1:9`: `Cl (A ∪ Int A`) = [#]T`. -/
theorem th9 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.Cl T (A ∪ TOPS_1.Int T (PRE_TOPC.compl T.toOneSorted A)) = T.carrier := by
  rw [PRE_TOPC.th20 hT, int_compl hA]
  apply subset_antisymm
  · intro x hx; exact ((XBOOLE_0.def3 _ _ x).mp hx).elim (PRE_TOPC.Cl_isSubset T _ x) (PRE_TOPC.Cl_isSubset T _ x)
  · intro x hx
    by_cases hcl : x ∈ PRE_TOPC.Cl T A
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hcl)
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr
        (PRE_TOPC.th18 (compl_subset _) x (compl_iff.mpr ⟨hx, hcl⟩)))

/-- Mizar `TDLAT_1:10`: `Int Cl (A ∪ (Int Cl B ∪ B)) ∪ (A ∪ (Int Cl B ∪ B)) = Int Cl (A ∪ B) ∪ (A ∪ B)`. -/
theorem th10 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ (TOPS_1.Int T (PRE_TOPC.Cl T B) ∪ B))) ∪
        (A ∪ (TOPS_1.Int T (PRE_TOPC.Cl T B) ∪ B)) =
      TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B) := by
  have hcl : PRE_TOPC.Cl T (A ∪ (TOPS_1.Int T (PRE_TOPC.Cl T B) ∪ B)) = PRE_TOPC.Cl T (A ∪ B) := by
    apply subset_antisymm
    · have hsub : A ∪ (TOPS_1.Int T (PRE_TOPC.Cl T B) ∪ B) ⊆ PRE_TOPC.Cl T (A ∪ B) := by
        intro x hx
        rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
        · exact PRE_TOPC.th18 (fun y hy => ((XBOOLE_0.def3 A B y).mp hy).elim (hA y) (hB y)) x
            ((XBOOLE_0.def3 A B x).mpr (Or.inl h1))
        · rcases (XBOOLE_0.def3 _ _ x).mp h2 with h2a | h2b
          · exact PRE_TOPC.th19 (fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inr hy)) x
              (TOPS_1.th16 (PRE_TOPC.Cl_isSubset T B) x h2a)
          · exact PRE_TOPC.th18 (fun y hy => ((XBOOLE_0.def3 A B y).mp hy).elim (hA y) (hB y)) x
              ((XBOOLE_0.def3 A B x).mpr (Or.inr h2b))
      have h1 := PRE_TOPC.th19 hsub (T := T)
      rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T _)).1 (isClosed_cl hT (fun y hy => ((XBOOLE_0.def3 A B y).mp hy).elim (hA y) (hB y)))] at h1
      exact h1
    · exact PRE_TOPC.th19 fun x hx =>
        ((XBOOLE_0.def3 A B x).mp hx).elim
          (fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h))
          (fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 _ _ x).mpr (Or.inr h))))
  rw [hcl]
  apply subset_antisymm
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl h1)
    · rcases (XBOOLE_0.def3 _ _ x).mp h2 with h2a | h2b
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 A B x).mpr (Or.inl h2a)))
      · rcases (XBOOLE_0.def3 _ _ x).mp h2b with h3a | h3b
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl
            (TOPS_1.th19 (PRE_TOPC.th19 fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inr hy)) x h3a))
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 A B x).mpr (Or.inr h3b)))
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl h1)
    · rcases (XBOOLE_0.def3 A B x).mp h2 with h2a | h2b
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 _ _ x).mpr (Or.inl h2a)))
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 _ _ x).mpr (Or.inr h2b)))))

/-- Mizar `TDLAT_1:11`: left-symmetric form of `TDLAT_1:10`. -/
theorem th11 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A C : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hC : C ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T ((TOPS_1.Int T (PRE_TOPC.Cl T A) ∪ A) ∪ C)) ∪
        ((TOPS_1.Int T (PRE_TOPC.Cl T A) ∪ A) ∪ C) =
      TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ C)) ∪ (A ∪ C) := by
  rw [XBOOLE_0.union_comm _ C, XBOOLE_0.union_comm A C]
  exact th10 hT hC hA

/-- Mizar `TDLAT_1:12`: `Cl Int (A ∩ (Cl Int B ∩ B)) ∩ (A ∩ (Cl Int B ∩ B)) = Cl Int (A ∩ B) ∩ (A ∩ B)`. -/
theorem th12 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (_hB : B ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ (PRE_TOPC.Cl T (TOPS_1.Int T B) ∩ B))) ∩
        (A ∩ (PRE_TOPC.Cl T (TOPS_1.Int T B) ∩ B)) =
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B) := by
  have hint : TOPS_1.Int T (A ∩ (PRE_TOPC.Cl T (TOPS_1.Int T B) ∩ B)) = TOPS_1.Int T (A ∩ B) := by
    apply subset_antisymm
    · exact TOPS_1.th19 fun x hx =>
        (XBOOLE_0.def4 A B x).mpr
          ⟨((XBOOLE_0.def4 _ _ x).mp hx).1, ((XBOOLE_0.def4 _ _ x).mp ((XBOOLE_0.def4 _ _ x).mp hx).2).2⟩
    · have hsub : TOPS_1.Int T (A ∩ B) ⊆ A ∩ (PRE_TOPC.Cl T (TOPS_1.Int T B) ∩ B) := by
        intro x hx
        have hAB := TOPS_1.th16 (fun y hy => hA y ((XBOOLE_0.def4 A B y).mp hy).1) x hx
        rcases (XBOOLE_0.def4 A B x).mp hAB with ⟨hxA, hxB⟩
        have hxIntB : x ∈ TOPS_1.Int T B :=
          TOPS_1.th19 (fun y hy => ((XBOOLE_0.def4 A B y).mp hy).2) x hx
        exact (XBOOLE_0.def4 _ _ x).mpr
          ⟨hxA, (XBOOLE_0.def4 _ _ x).mpr ⟨PRE_TOPC.th18 (TOPS_1.Int_isSubset T B) x hxIntB, hxB⟩⟩
      have h1 := TOPS_1.th19 hsub (GX := T)
      rw [TOPS_1.Int_idempotent T (A ∩ B)] at h1
      exact h1
  rw [hint]
  apply subset_antisymm
  · intro x hx
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hcl, hrest⟩
    rcases (XBOOLE_0.def4 _ _ x).mp hrest with ⟨hxA, hrest2⟩
    exact (XBOOLE_0.def4 _ _ x).mpr ⟨hcl, (XBOOLE_0.def4 A B x).mpr ⟨hxA, ((XBOOLE_0.def4 _ _ x).mp hrest2).2⟩⟩
  · intro x hx
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hcl, hAB⟩
    rcases (XBOOLE_0.def4 A B x).mp hAB with ⟨hxA, hxB⟩
    have hclB : x ∈ PRE_TOPC.Cl T (TOPS_1.Int T B) :=
      PRE_TOPC.th19 (TOPS_1.th19 fun y hy => ((XBOOLE_0.def4 A B y).mp hy).2) x hcl
    exact (XBOOLE_0.def4 _ _ x).mpr
      ⟨hcl, (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, (XBOOLE_0.def4 _ _ x).mpr ⟨hclB, hxB⟩⟩⟩

/-- Mizar `TDLAT_1:13`: left-symmetric form of `TDLAT_1:12`. -/
theorem th13 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A C : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hC : C ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T ((PRE_TOPC.Cl T (TOPS_1.Int T A) ∩ A) ∩ C)) ∩
        ((PRE_TOPC.Cl T (TOPS_1.Int T A) ∩ A) ∩ C) =
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ C)) ∩ (A ∩ C) := by
  rw [XBOOLE_0.inter_comm _ C, XBOOLE_0.inter_comm A C]
  exact th12 hT hC hA

-- ============================================================================
-- 2. Properties of Domains of Topological Spaces (Th14–Th29)
-- ============================================================================

/-- Mizar `TDLAT_1:14`: `∅` is condensed. -/
theorem th14 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.isCondensed T (∅ : TarskiSet.{u}) := by
  unfold TOPS_1.isCondensed
  rw [cl_empty hT, int_empty, cl_empty hT]
  exact ⟨TARSKI.subset_refl _, TARSKI.subset_refl _⟩

/-- Mizar `TDLAT_1:15`: `[#]T` is condensed. -/
theorem th15 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.isCondensed T T.carrier := by
  unfold TOPS_1.isCondensed
  rw [cl_carrier, int_carrier hT, cl_carrier]
  exact ⟨TARSKI.subset_refl _, TARSKI.subset_refl _⟩

/-- Mizar `TDLAT_1:16`: complement of a condensed set is condensed. -/
theorem th16 {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier)
    (hAc : TOPS_1.isCondensed T A) :
    TOPS_1.isCondensed T (PRE_TOPC.compl T.toOneSorted A) := by
  unfold TOPS_1.isCondensed at hAc ⊢
  rw [cl_compl hA, int_compl hA, int_compl (TOPS_1.Int_isSubset T A), cl_compl (PRE_TOPC.Cl_isSubset T A)]
  exact ⟨compl_mono hAc.2, compl_mono hAc.1⟩

/-- Mizar `TDLAT_1:17`: join and meet of condensed sets are condensed. -/
theorem th17 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier)
    (hAc : TOPS_1.isCondensed T A) (hBc : TOPS_1.isCondensed T B) :
    TOPS_1.isCondensed T (TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B)) ∧
    TOPS_1.isCondensed T (PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B)) := by
  have hAB : A ∪ B ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
  have hABi : A ∩ B ⊆ T.carrier := fun x hx => hA x ((XBOOLE_0.def4 A B x).mp hx).1
  constructor
  · have hclU : PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B)) = PRE_TOPC.Cl T (A ∪ B) := by
      apply subset_antisymm
      · have hsub : TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B) ⊆ PRE_TOPC.Cl T (A ∪ B) := by
          intro x hx
          rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
          · exact TOPS_1.th16 (PRE_TOPC.Cl_isSubset T _) x h1
          · exact PRE_TOPC.th18 hAB x h2
        have h1 := PRE_TOPC.th19 hsub (T := T)
        rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T _)).1 (isClosed_cl hT hAB)] at h1
        exact h1
      · exact PRE_TOPC.th19 fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
    refine ⟨?_, ?_⟩
    · rw [hclU]; exact fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)
    · intro x hx
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
      · have h3 : TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ⊆
            TOPS_1.Int T (TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B)) := by
          have hsub : TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B) :=
            fun y hy => (XBOOLE_0.def3 _ _ y).mpr (Or.inl hy)
          have hi := TOPS_1.th19 hsub (GX := T)
          rw [TOPS_1.Int_idempotent T _] at hi; exact hi
        exact PRE_TOPC.th18 (TOPS_1.Int_isSubset T _) x (h3 x h1)
      · rcases (XBOOLE_0.def3 A B x).mp h2 with hxA | hxB
        · exact PRE_TOPC.th19 (TOPS_1.th19 fun y hy => (XBOOLE_0.def3 _ _ y).mpr (Or.inr ((XBOOLE_0.def3 A B y).mpr (Or.inl hy)))) x (hAc.2 x hxA)
        · exact PRE_TOPC.th19 (TOPS_1.th19 fun y hy => (XBOOLE_0.def3 _ _ y).mpr (Or.inr ((XBOOLE_0.def3 A B y).mpr (Or.inr hy)))) x (hBc.2 x hxB)
  · have hintI : TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B)) = TOPS_1.Int T (A ∩ B) := by
      apply subset_antisymm
      · exact TOPS_1.th19 fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
      · have hsub : TOPS_1.Int T (A ∩ B) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B) :=
          fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨PRE_TOPC.th18 (TOPS_1.Int_isSubset T _) x hx, TOPS_1.th16 hABi x hx⟩
        have h1 := TOPS_1.th19 hsub (GX := T)
        rw [TOPS_1.Int_idempotent T _] at h1; exact h1
    refine ⟨?_, ?_⟩
    · intro x hx
      have h1 : x ∈ PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) := by
        have hsub : PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B) ⊆ PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) :=
          fun y hy => ((XBOOLE_0.def4 _ _ y).mp hy).1
        have hcl := PRE_TOPC.th19 hsub (T := T)
        rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T _)).1 (isClosed_cl hT (TOPS_1.Int_isSubset T _))] at hcl
        exact hcl x (TOPS_1.th16 (PRE_TOPC.Cl_isSubset T _) x hx)
      have h2A : x ∈ A := hAc.1 x (TOPS_1.th19 (PRE_TOPC.th19 fun y hy => ((XBOOLE_0.def4 A B y).mp ((XBOOLE_0.def4 _ _ y).mp hy).2).1) x hx)
      have h2B : x ∈ B := hBc.1 x (TOPS_1.th19 (PRE_TOPC.th19 fun y hy => ((XBOOLE_0.def4 A B y).mp ((XBOOLE_0.def4 _ _ y).mp hy).2).2) x hx)
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨h1, (XBOOLE_0.def4 A B x).mpr ⟨h2A, h2B⟩⟩
    · rw [hintI]; exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1

/-- Mizar `TDLAT_1:18`: `∅` is closed-condensed. -/
theorem th18 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.isClosedCondensed T (∅ : TarskiSet.{u}) := by
  unfold TOPS_1.isClosedCondensed; rw [int_empty, cl_empty hT]

/-- Mizar `TDLAT_1:19`: `[#]T` is closed-condensed. -/
theorem th19 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.isClosedCondensed T T.carrier := by
  unfold TOPS_1.isClosedCondensed; rw [int_carrier hT, cl_carrier]

/-- Mizar `TDLAT_1:20`: `∅` is open-condensed. -/
theorem th20 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.isOpenCondensed T (∅ : TarskiSet.{u}) := by
  unfold TOPS_1.isOpenCondensed; rw [cl_empty hT, int_empty]

/-- Mizar `TDLAT_1:21`: `[#]T` is open-condensed. -/
theorem th21 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    TOPS_1.isOpenCondensed T T.carrier := by
  unfold TOPS_1.isOpenCondensed; rw [cl_carrier, int_carrier hT]

/-- Mizar `TDLAT_1:22`: `Cl Int A` is closed-condensed. -/
theorem th22 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    TOPS_1.isClosedCondensed T (PRE_TOPC.Cl T (TOPS_1.Int T A)) :=
  (cl_int_cl_int hT hA).symm

/-- Mizar `TDLAT_1:23`: `Int Cl A` is open-condensed. -/
theorem th23 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    TOPS_1.isOpenCondensed T (TOPS_1.Int T (PRE_TOPC.Cl T A)) :=
  (int_cl_int_cl hT hA).symm

/-- Mizar `TDLAT_1:24`: if `A` is condensed then `Cl A` is closed-condensed. -/
theorem th24 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAc : TOPS_1.isCondensed T A) :
    TOPS_1.isClosedCondensed T (PRE_TOPC.Cl T A) := by
  unfold TOPS_1.isClosedCondensed
  apply subset_antisymm
  · have h1 := PRE_TOPC.th19 hAc.2 (T := T)
    rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T _)).1 (isClosed_cl hT (TOPS_1.Int_isSubset T A))] at h1
    exact fun x hx => PRE_TOPC.th19 (TOPS_1.th19 (PRE_TOPC.th18 hA)) x (h1 x hx)
  · exact th3 hT hA

/-- Mizar `TDLAT_1:25`: if `A` is condensed then `Int A` is open-condensed. -/
theorem th25 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAc : TOPS_1.isCondensed T A) :
    TOPS_1.isOpenCondensed T (TOPS_1.Int T A) := by
  unfold TOPS_1.isOpenCondensed
  apply subset_antisymm th4
  have h1 := TOPS_1.th19 hAc.1 (GX := T)
  rw [TOPS_1.Int_idempotent T _] at h1
  exact fun x hx => h1 x (TOPS_1.th19 (PRE_TOPC.th19 (TOPS_1.th16 hA)) x hx)

/-- Mizar `TDLAT_1:26`: if `A` is condensed then `Cl A`` is closed-condensed. -/
theorem th26 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAc : TOPS_1.isCondensed T A) :
    TOPS_1.isClosedCondensed T (PRE_TOPC.Cl T (PRE_TOPC.compl T.toOneSorted A)) :=
  th24 hT (compl_subset A) (th16 hA hAc)

/-- Mizar `TDLAT_1:27`: if `A` is condensed then `Int A`` is open-condensed. -/
theorem th27 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAc : TOPS_1.isCondensed T A) :
    TOPS_1.isOpenCondensed T (TOPS_1.Int T (PRE_TOPC.compl T.toOneSorted A)) :=
  th25 hT (compl_subset A) (th16 hA hAc)

private theorem cl_int_inter_cl_int {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B C : TarskiSet.{u}} (_hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (_hC : C ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C)))) =
      PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ (B ∩ C))) := by
  have hBC : B ∩ C ⊆ T.carrier := fun x hx => hB x ((XBOOLE_0.def4 B C x).mp hx).1
  apply subset_antisymm
  · have hsub : TOPS_1.Int T (A ∩ PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C))) ⊆
        PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ (B ∩ C))) := by
      intro x hx
      have heq1 : TOPS_1.Int T (A ∩ PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C))) =
          TOPS_1.Int T A ∩ TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C))) :=
        (TOPS_1.th17 hT).symm
      have hx' : x ∈ TOPS_1.Int T A ∩ TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C))) :=
        heq1 ▸ hx
      rcases (XBOOLE_0.def4 _ _ x).mp hx' with ⟨hxIA, hxICl⟩
      have hxCl : x ∈ PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C)) :=
        TOPS_1.th16 (PRE_TOPC.Cl_isSubset T _) x hxICl
      have hres := open_inter_cl_subset_cl_inter hT (TOPS_1.Int_isSubset T A) (TOPS_1.Int_isSubset T (B ∩ C))
        (TOPS_1.Int_isOpen hT A) x ((XBOOLE_0.def4 _ _ x).mpr ⟨hxIA, hxCl⟩)
      have heq2 : TOPS_1.Int T A ∩ TOPS_1.Int T (B ∩ C) = TOPS_1.Int T (A ∩ (B ∩ C)) :=
        TOPS_1.th17 hT
      exact heq2 ▸ hres
    have h1 := PRE_TOPC.th19 hsub (T := T)
    rw [(PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T _)).1 (isClosed_cl hT (TOPS_1.Int_isSubset T _))] at h1
    exact h1
  · apply PRE_TOPC.th19
    rw [← TOPS_1.th17 hT (K := A) (L := B ∩ C),
        ← TOPS_1.th17 hT (K := A) (L := PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C)))]
    intro x hx
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxIA, hxIBC⟩
    exact (XBOOLE_0.def4 _ _ x).mpr ⟨hxIA, th4 x hxIBC⟩

/-- Mizar `TDLAT_1:28`: associativity of regular-closed meet. -/
theorem th28 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B C : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (hC : C ⊆ T.carrier) :
    PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ PRE_TOPC.Cl T (TOPS_1.Int T (B ∩ C)))) =
      PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ C)) := by
  rw [cl_int_inter_cl_int hT hA hB hC,
      XBOOLE_0.inter_comm (PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B))) C, cl_int_inter_cl_int hT hC hA hB,
      XBOOLE_0.inter_comm C (A ∩ B), XBOOLE_1.th16]

/-- Mizar `TDLAT_1:29`: associativity of regular-open join. -/
theorem th29 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B C : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (hC : C ⊆ T.carrier) :
    TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ TOPS_1.Int T (PRE_TOPC.Cl T (B ∪ C)))) =
      TOPS_1.Int T (PRE_TOPC.Cl T (TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ C)) := by
  have h := congrArg (PRE_TOPC.compl T.toOneSorted)
    (th28 hT (compl_subset A) (compl_subset B) (compl_subset C))
  have hAB : A ∪ B ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
  have hBC : B ∪ C ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 B C x).mp hx).elim (hB x) (hC x)
  rw [← compl_union B C, ← compl_union A B,
      int_compl hBC, int_compl hAB,
      cl_compl (PRE_TOPC.Cl_isSubset T (B ∪ C)), cl_compl (PRE_TOPC.Cl_isSubset T (A ∪ B)),
      ← compl_union A _, ← compl_union _ C,
      int_compl (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (hA x) (TOPS_1.Int_isSubset T _ x)),
      int_compl (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (TOPS_1.Int_isSubset T _ x) (hC x)),
      cl_compl (PRE_TOPC.Cl_isSubset T _), cl_compl (PRE_TOPC.Cl_isSubset T _),
      PRE_TOPC.th3 (TOPS_1.Int_isSubset T _), PRE_TOPC.th3 (TOPS_1.Int_isSubset T _)] at h
  exact h


-- ============================================================================
-- Binary Operation Builder Helpers
-- ============================================================================

noncomputable def mkBinOp (X : TarskiSet.{u})
    (f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product X X) X)
    (fun z => ∃ a b, a ∈ X ∧ b ∈ X ∧ z = TARSKI.pair (TARSKI.pair a b) (f a b))

private theorem mkBinOp_isBinOp {X : TarskiSet.{u}}
    {f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hf : ∀ a b, a ∈ X → b ∈ X → f a b ∈ X) :
    BINOP_1.isBinOp (mkBinOp X f) X := by
  have hsub : mkBinOp X f ⊆ ZFMISC_1.product (ZFMISC_1.product X X) X :=
    fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hrel : RELAT_1.isRelation (mkBinOp X f) := fun z hz => by
    rcases ((AXIOMS.sep_iff _ _ z).mp hz).2 with ⟨a, b, _, _, rfl⟩
    exact ⟨TARSKI.pair a b, f a b, rfl⟩
  have hfun : FUNCT_1.isFunction (mkBinOp X f) := ⟨hrel, fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨a1, b1, _, _, he1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨a2, b2, _, _, he2⟩
    have hp1 := TARSKI.pair_inj.mp he1
    have hp2 := TARSKI.pair_inj.mp he2
    have hab := TARSKI.pair_inj.mp (hp1.1.symm.trans hp2.1)
    rw [hp1.2, hp2.2, hab.1, hab.2]⟩
  have hdom : RELAT_1.dom (mkBinOp X f) = ZFMISC_1.product X X := by
    apply TARSKI.extensionality; intro p
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp (hsub _ hy)).1
    · intro hp
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      refine ⟨f a b, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hp, hf a b ha hb⟩, a, b, ha, hb, rfl⟩⟩
  exact ⟨⟨hfun, hsub⟩, fun _ => hdom, fun h => by
    subst h
    have hp0 : ZFMISC_1.product (ZFMISC_1.product (∅ : TarskiSet.{u}) ∅) (∅ : TarskiSet.{u}) = ∅ :=
      (ZFMISC_1.th90 (X := _) (Y := ∅)).mpr (Or.inr rfl)
    rw [hp0] at hsub
    exact subset_antisymm hsub (fun _ hx => False.elim (not_mem_empty _ hx))⟩

private theorem mkBinOp_apply {X : TarskiSet.{u}}
    {f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hf : ∀ a b, a ∈ X → b ∈ X → f a b ∈ X)
    {a b : TarskiSet.{u}} (ha : a ∈ X) (hb : b ∈ X) :
    BINOP_1.apply2 (mkBinOp X f) a b = f a b := by
  have hbo := mkBinOp_isBinOp hf
  have hmem : TARSKI.pair (TARSKI.pair a b) (f a b) ∈ mkBinOp X f :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, hf a b ha hb⟩, a, b, ha, hb, rfl⟩
  exact ((FUNCT_1.th1 hbo.1.1.2).mp hmem).2.symm

private theorem binop_ext {X F G : TarskiSet.{u}}
    (hF : BINOP_1.isBinOp F X) (hG : BINOP_1.isBinOp G X)
    (heq : ∀ a b, a ∈ X → b ∈ X → BINOP_1.apply2 F a b = BINOP_1.apply2 G a b) :
    F = G := by
  by_cases hX : X = (∅ : TarskiSet.{u})
  · subst hX
    have h0 : ZFMISC_1.product (ZFMISC_1.product (∅ : TarskiSet.{u}) ∅) ∅ = ∅ :=
      (ZFMISC_1.th90 (X := _) (Y := ∅)).mpr (Or.inr rfl)
    have hF0 : F = ∅ := subset_antisymm (h0 ▸ hF.1.2) (fun _ h => False.elim (not_mem_empty _ h))
    have hG0 : G = ∅ := subset_antisymm (h0 ▸ hG.1.2) (fun _ h => False.elim (not_mem_empty _ h))
    exact hF0.trans hG0.symm
  · apply FUNCT_1.th2 hF.1.1 hG.1.1
    · exact (hF.2.1 hX).trans (hG.2.1 hX).symm
    · intro p hp
      rw [hF.2.1 hX] at hp
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact heq a b ha hb

-- ============================================================================
-- 3. The Lattice of Domains (Def1–Def4, Th30)
-- ============================================================================

/-- Mizar `TDLAT_1:def 1`: `Domains_of T = { A ∈ bool [#]T | A is condensed }`. -/
noncomputable def DomainsOf (T : TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => TOPS_1.isCondensed T A)

theorem mem_DomainsOf {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    A ∈ DomainsOf T ↔ A ⊆ T.carrier ∧ TOPS_1.isCondensed T A := by
  unfold DomainsOf
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]

/-- Registration: `Domains_of T` is nonempty. -/
theorem DomainsOf_nonempty {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    DomainsOf T ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ DomainsOf T :=
    mem_DomainsOf.mpr ⟨fun _ hx => False.elim (not_mem_empty _ hx), th14 hT⟩
  rw [h] at hm
  exact not_mem_empty _ hm

/-- Mizar `TDLAT_1:def 2`: `Domains_Union T`. -/
noncomputable def DomainsUnion (T : TopStruct.{u}) : TarskiSet.{u} :=
  mkBinOp (DomainsOf T) (fun A B => TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B))

theorem DomainsUnion_isBinOp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    BINOP_1.isBinOp (DomainsUnion T) (DomainsOf T) :=
  mkBinOp_isBinOp fun A B hA hB => by
    rcases mem_DomainsOf.mp hA with ⟨hAs, hAc⟩
    rcases mem_DomainsOf.mp hB with ⟨hBs, hBc⟩
    exact mem_DomainsOf.mpr ⟨fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim
      (TOPS_1.Int_isSubset T _ x) (fun h => ((XBOOLE_0.def3 A B x).mp h).elim (hAs x) (hBs x)),
      (th17 hT hAs hBs hAc hBc).1⟩

theorem def2 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ DomainsOf T) (hB : B ∈ DomainsOf T) :
    BINOP_1.apply2 (DomainsUnion T) A B = TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∪ (A ∪ B) :=
  mkBinOp_apply (fun X Y hX hY => by
    rcases mem_DomainsOf.mp hX with ⟨hXs, hXc⟩
    rcases mem_DomainsOf.mp hY with ⟨hYs, hYc⟩
    exact mem_DomainsOf.mpr ⟨fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim
      (TOPS_1.Int_isSubset T _ x) (fun h => ((XBOOLE_0.def3 X Y x).mp h).elim (hXs x) (hYs x)),
      (th17 hT hXs hYs hXc hYc).1⟩) hA hB

/-- Mizar `TDLAT_1:def 3`: `Domains_Meet T`. -/
noncomputable def DomainsMeet (T : TopStruct.{u}) : TarskiSet.{u} :=
  mkBinOp (DomainsOf T) (fun A B => PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B))

theorem DomainsMeet_isBinOp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    BINOP_1.isBinOp (DomainsMeet T) (DomainsOf T) :=
  mkBinOp_isBinOp fun A B hA hB => by
    rcases mem_DomainsOf.mp hA with ⟨hAs, hAc⟩
    rcases mem_DomainsOf.mp hB with ⟨hBs, hBc⟩
    exact mem_DomainsOf.mpr ⟨fun x hx => PRE_TOPC.Cl_isSubset T _ x ((XBOOLE_0.def4 _ _ x).mp hx).1,
      (th17 hT hAs hBs hAc hBc).2⟩

theorem def3 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ DomainsOf T) (hB : B ∈ DomainsOf T) :
    BINOP_1.apply2 (DomainsMeet T) A B = PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∩ (A ∩ B) :=
  mkBinOp_apply (fun X Y hX hY => by
    rcases mem_DomainsOf.mp hX with ⟨hXs, hXc⟩
    rcases mem_DomainsOf.mp hY with ⟨hYs, hYc⟩
    exact mem_DomainsOf.mpr ⟨fun x hx => PRE_TOPC.Cl_isSubset T _ x ((XBOOLE_0.def4 _ _ x).mp hx).1,
      (th17 hT hXs hYs hXc hYc).2⟩) hA hB

/-- Mizar `TDLAT_1:def 4`: `Domains_Lattice T`. -/
noncomputable def DomainsLattice {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.LattStr.{u} :=
  { carrier := DomainsOf T
    L_meet := DomainsMeet T
    hMeet := DomainsMeet_isBinOp hT
    L_join := DomainsUnion T
    hJoin := DomainsUnion_isBinOp hT }

/-- Mizar `TDLAT_1:30`: `Domains_Lattice T` is a complemented bounded lattice (`C_Lattice`). -/
theorem th30 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.isLattice (DomainsLattice hT) ∧
    LATTICES.isBounded (DomainsLattice hT) ∧
    LATTICES.isComplemented (DomainsLattice hT) := by
  have hJ : ∀ a b, a ∈ DomainsOf T → b ∈ DomainsOf T →
      LATTICES.join (DomainsLattice hT).toJoinSemiLattStr a b =
        TOPS_1.Int T (PRE_TOPC.Cl T (a ∪ b)) ∪ (a ∪ b) :=
    fun a b ha hb => def2 hT ha hb
  have hM : ∀ a b, a ∈ DomainsOf T → b ∈ DomainsOf T →
      LATTICES.meet (DomainsLattice hT).toMeetSemiLattStr a b =
        PRE_TOPC.Cl T (TOPS_1.Int T (a ∩ b)) ∩ (a ∩ b) :=
    fun a b ha hb => def3 hT ha hb
  have h0 : (∅ : TarskiSet.{u}) ∈ DomainsOf T :=
    mem_DomainsOf.mpr ⟨fun _ h => False.elim (not_mem_empty _ h), th14 hT⟩
  have h1 : T.carrier ∈ DomainsOf T :=
    mem_DomainsOf.mpr ⟨TARSKI.subset_refl T.carrier, th15 hT⟩
  have hLat : LATTICES.isLattice (DomainsLattice hT) := by
    refine ⟨DomainsOf_nonempty hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [hJ a b ha hb, hJ b a hb ha, XBOOLE_0.union_comm a b]
    · intro a b c ha hb hc
      have hab : LATTICES.join (DomainsLattice hT).toJoinSemiLattStr a b ∈ DomainsOf T := by
        rw [hJ a b ha hb]
        rcases mem_DomainsOf.mp ha with ⟨has, hac⟩
        rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
        exact mem_DomainsOf.mpr ⟨fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim
          (TOPS_1.Int_isSubset T _ x) (fun h => ((XBOOLE_0.def3 a b x).mp h).elim (has x) (hbs x)),
          (th17 hT has hbs hac hbc).1⟩
      have hbcM : LATTICES.join (DomainsLattice hT).toJoinSemiLattStr b c ∈ DomainsOf T := by
        rw [hJ b c hb hc]
        rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
        rcases mem_DomainsOf.mp hc with ⟨hcs, hcc⟩
        exact mem_DomainsOf.mpr ⟨fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim
          (TOPS_1.Int_isSubset T _ x) (fun h => ((XBOOLE_0.def3 b c x).mp h).elim (hbs x) (hcs x)),
          (th17 hT hbs hcs hbc hcc).1⟩
      rw [hJ _ c hab hc, hJ a _ ha hbcM, hJ a b ha hb, hJ b c hb hc]
      have hAs := (mem_DomainsOf.mp ha).1
      have hBs := (mem_DomainsOf.mp hb).1
      have hCs := (mem_DomainsOf.mp hc).1
      rw [th11 hT (fun x hx => ((XBOOLE_0.def3 a b x).mp hx).elim (hAs x) (hBs x)) hCs,
          th10 hT hAs (fun x hx => ((XBOOLE_0.def3 b c x).mp hx).elim (hBs x) (hCs x)),
          XBOOLE_1.th4]
    · intro a b ha hb
      have hab : LATTICES.meet (DomainsLattice hT).toMeetSemiLattStr a b ∈ DomainsOf T := by
        rw [hM a b ha hb]
        rcases mem_DomainsOf.mp ha with ⟨has, hac⟩
        rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
        exact mem_DomainsOf.mpr ⟨fun x hx => PRE_TOPC.Cl_isSubset T _ x ((XBOOLE_0.def4 _ _ x).mp hx).1,
          (th17 hT has hbs hac hbc).2⟩
      rw [hJ _ b hab hb, hM a b ha hb]
      have hsub : PRE_TOPC.Cl T (TOPS_1.Int T (a ∩ b)) ∩ (a ∩ b) ∪ b = b := by
        apply subset_antisymm
        · intro x hx
          rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
          · exact ((XBOOLE_0.def4 a b x).mp ((XBOOLE_0.def4 _ _ x).mp h).2).2
          · exact h
        · intro x hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
      rw [hsub]
      apply subset_antisymm
      · intro x hx
        exact ((XBOOLE_0.def3 _ _ x).mp hx).elim ((mem_DomainsOf.mp hb).2.1 x) id
      · intro x hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
    · intro a b ha hb
      rw [hM a b ha hb, hM b a hb ha, XBOOLE_0.inter_comm a b]
    · intro a b c ha hb hc
      have hab : LATTICES.meet (DomainsLattice hT).toMeetSemiLattStr a b ∈ DomainsOf T := by
        rw [hM a b ha hb]
        rcases mem_DomainsOf.mp ha with ⟨has, hac⟩
        rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
        exact mem_DomainsOf.mpr ⟨fun x hx => PRE_TOPC.Cl_isSubset T _ x ((XBOOLE_0.def4 _ _ x).mp hx).1,
          (th17 hT has hbs hac hbc).2⟩
      have hbcM : LATTICES.meet (DomainsLattice hT).toMeetSemiLattStr b c ∈ DomainsOf T := by
        rw [hM b c hb hc]
        rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
        rcases mem_DomainsOf.mp hc with ⟨hcs, hcc⟩
        exact mem_DomainsOf.mpr ⟨fun x hx => PRE_TOPC.Cl_isSubset T _ x ((XBOOLE_0.def4 _ _ x).mp hx).1,
          (th17 hT hbs hcs hbc hcc).2⟩
      rw [hM _ c hab hc, hM a _ ha hbcM, hM a b ha hb, hM b c hb hc]
      have hAs := (mem_DomainsOf.mp ha).1
      have hBs := (mem_DomainsOf.mp hb).1
      have hCs := (mem_DomainsOf.mp hc).1
      rw [th13 hT (fun x hx => hAs x ((XBOOLE_0.def4 a b x).mp hx).1) hCs,
          th12 hT hAs (fun x hx => hBs x ((XBOOLE_0.def4 b c x).mp hx).1),
          XBOOLE_1.th16]
    · intro a b ha hb
      have hab : LATTICES.join (DomainsLattice hT).toJoinSemiLattStr a b ∈ DomainsOf T := by
        rw [hJ a b ha hb]
        rcases mem_DomainsOf.mp ha with ⟨has, hac⟩
        rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
        exact mem_DomainsOf.mpr ⟨fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim
          (TOPS_1.Int_isSubset T _ x) (fun h => ((XBOOLE_0.def3 a b x).mp h).elim (has x) (hbs x)),
          (th17 hT has hbs hac hbc).1⟩
      rw [hM a _ ha hab, hJ a b ha hb]
      have hsub : a ∩ (TOPS_1.Int T (PRE_TOPC.Cl T (a ∪ b)) ∪ (a ∪ b)) = a := by
        apply subset_antisymm
        · intro x hx; exact ((XBOOLE_0.def4 _ _ x).mp hx).1
        · intro x hx; exact (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def3 a b x).mpr (Or.inl hx)))⟩
      rw [hsub]
      apply subset_antisymm
      · intro x hx; exact ((XBOOLE_0.def4 _ _ x).mp hx).2
      · intro x hx; exact (XBOOLE_0.def4 _ _ x).mpr ⟨(mem_DomainsOf.mp ha).2.2 x hx, hx⟩
  have hLB : LATTICES.isLowerBounded (DomainsLattice hT).toMeetSemiLattStr := by
    refine ⟨∅, h0, fun a ha => ?_⟩
    have h0a : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun h => h.1, False.elim⟩
    have ha0 : a ∩ (∅ : TarskiSet.{u}) = ∅ := (XBOOLE_0.inter_comm a ∅).trans h0a
    have h00 : (∅ : TarskiSet.{u}) ∩ ∅ = ∅ := by apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]; exact ⟨fun h => h.1, False.elim⟩
    rw [hM ∅ a h0 ha, hM a ∅ ha h0, h0a, ha0, int_empty, cl_empty hT, h00]
    exact ⟨rfl, rfl⟩
  have hUB : LATTICES.isUpperBounded (DomainsLattice hT).toJoinSemiLattStr := by
    refine ⟨T.carrier, h1, fun a ha => ?_⟩
    have h1a : T.carrier ∪ a = T.carrier := by
      apply subset_antisymm
      · intro x hx; exact ((XBOOLE_0.def3 _ _ x).mp hx).elim id ((mem_DomainsOf.mp ha).1 x)
      · intro x hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)
    have ha1 : a ∪ T.carrier = T.carrier := (XBOOLE_0.union_comm a T.carrier).trans h1a
    have h11 : T.carrier ∪ T.carrier = T.carrier := by apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id id) (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
    rw [hJ T.carrier a h1 ha, hJ a T.carrier ha h1, h1a, ha1, cl_carrier, int_carrier hT, h11]
    exact ⟨rfl, rfl⟩
  have hBot : LATTICES.Bottom (DomainsLattice hT).toMeetSemiLattStr = (∅ : TarskiSet.{u}) :=
    (LATTICES.Bottom_unique hLB h0 fun a ha => by
      have h0a : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
        exact ⟨fun h => h.1, False.elim⟩
      have ha0 : a ∩ (∅ : TarskiSet.{u}) = ∅ := (XBOOLE_0.inter_comm a ∅).trans h0a
      have h00 : (∅ : TarskiSet.{u}) ∩ ∅ = ∅ := by apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]; exact ⟨fun h => h.1, False.elim⟩
      rw [hM ∅ a h0 ha, hM a ∅ ha h0, h0a, ha0, int_empty, cl_empty hT, h00]
      exact ⟨rfl, rfl⟩).symm
  have hTop : LATTICES.Top (DomainsLattice hT).toJoinSemiLattStr = T.carrier :=
    (LATTICES.Top_unique hUB h1 fun a ha => by
      have h1a : T.carrier ∪ a = T.carrier := by
        apply subset_antisymm
        · intro x hx; exact ((XBOOLE_0.def3 _ _ x).mp hx).elim id ((mem_DomainsOf.mp ha).1 x)
        · intro x hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)
      have ha1 : a ∪ T.carrier = T.carrier := (XBOOLE_0.union_comm a T.carrier).trans h1a
      have h11 : T.carrier ∪ T.carrier = T.carrier := by apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id id) (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
      rw [hJ T.carrier a h1 ha, hJ a T.carrier ha h1, h1a, ha1, cl_carrier, int_carrier hT, h11]
      exact ⟨rfl, rfl⟩).symm
  have hComp : LATTICES.isComplemented (DomainsLattice hT) := by
    intro b hb
    rcases mem_DomainsOf.mp hb with ⟨hbs, hbc⟩
    let a := PRE_TOPC.compl T.toOneSorted b
    have ha : a ∈ DomainsOf T := mem_DomainsOf.mpr ⟨compl_subset b, th16 hbs hbc⟩
    have habU : a ∪ b = T.carrier := (th1 (compl_subset b) hbs).mpr (by change PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted b) ⊆ b; rw [PRE_TOPC.th3 hbs])
    have hbaU : b ∪ a = T.carrier := (XBOOLE_0.union_comm b a).trans habU
    have habI : a ∩ b = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, compl_iff, XBOOLE_0.empty_iff]
      exact ⟨fun ⟨⟨_, hnb⟩, hxb⟩ => hnb hxb, False.elim⟩
    have hbaI : b ∩ a = (∅ : TarskiSet.{u}) := (XBOOLE_0.inter_comm b a).trans habI
    refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
    · rw [hJ a b ha hb, habU, cl_carrier, int_carrier hT, hTop]
      apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id id)
        (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
    · rw [hJ b a hb ha, hbaU, cl_carrier, int_carrier hT, hTop]
      apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id id)
        (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
    · rw [hM a b ha hb, habI, int_empty, cl_empty hT, hBot]
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun h => h.1, False.elim⟩
    · rw [hM b a hb ha, hbaI, int_empty, cl_empty hT, hBot]
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun h => h.1, False.elim⟩
  exact ⟨hLat, ⟨hLB, hUB⟩, hComp⟩

-- ============================================================================
-- 4. The Lattice of Closed Domains (Def5–Def8, Th31–Th34)
-- ============================================================================

/-- Mizar `TDLAT_1:def 5`: `Closed_Domains_of T = { A ∈ bool [#]T | A is closed_condensed }`. -/
noncomputable def ClosedDomainsOf (T : TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => TOPS_1.isClosedCondensed T A)

theorem mem_ClosedDomainsOf {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    A ∈ ClosedDomainsOf T ↔ A ⊆ T.carrier ∧ TOPS_1.isClosedCondensed T A := by
  unfold ClosedDomainsOf
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]

/-- Registration: `Closed_Domains_of T` is nonempty. -/
theorem ClosedDomainsOf_nonempty {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    ClosedDomainsOf T ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ ClosedDomainsOf T :=
    mem_ClosedDomainsOf.mpr ⟨fun _ hx => False.elim (not_mem_empty _ hx), th18 hT⟩
  rw [h] at hm
  exact not_mem_empty _ hm

private theorem closedCondensed_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (hAcc : TOPS_1.isClosedCondensed T A) : PRE_TOPC.isClosed T A := by
  rw [hAcc]
  exact isClosed_cl hT (TOPS_1.Int_isSubset T A)

/-- Mizar `TDLAT_1:31`: `Closed_Domains_of T ⊆ Domains_of T`. -/
theorem th31 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    ClosedDomainsOf T ⊆ DomainsOf T := by
  intro A hA
  rcases mem_ClosedDomainsOf.mp hA with ⟨hAs, hAcc⟩
  refine mem_DomainsOf.mpr ⟨hAs, ?_, hAcc ▸ TARSKI.subset_refl A⟩
  have hAcl := closedCondensed_isClosed hT hAcc
  rw [(PRE_TOPC.th22 hAs).1 hAcl]
  exact TOPS_1.th16 hAs

/-- Mizar `TDLAT_1:def 6`: `Closed_Domains_Union T`. -/
noncomputable def ClosedDomainsUnion (T : TopStruct.{u}) : TarskiSet.{u} :=
  mkBinOp (ClosedDomainsOf T) (fun A B => A ∪ B)

private theorem closedDomains_union_closed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ∈ ClosedDomainsOf T) (hB : B ∈ ClosedDomainsOf T) :
    A ∪ B ∈ ClosedDomainsOf T := by
  rcases mem_ClosedDomainsOf.mp hA with ⟨hAs, hAcc⟩
  rcases mem_ClosedDomainsOf.mp hB with ⟨hBs, hBcc⟩
  refine mem_ClosedDomainsOf.mpr ⟨fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hAs x) (hBs x), ?_⟩
  unfold TOPS_1.isClosedCondensed
  rw [← th6 hT hAs hBs (Or.inl (closedCondensed_isClosed hT hAcc)), ← hAcc, ← hBcc]

theorem ClosedDomainsUnion_isBinOp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    BINOP_1.isBinOp (ClosedDomainsUnion T) (ClosedDomainsOf T) :=
  mkBinOp_isBinOp fun _ _ hA hB => closedDomains_union_closed hT hA hB

theorem def6 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ ClosedDomainsOf T) (hB : B ∈ ClosedDomainsOf T) :
    BINOP_1.apply2 (ClosedDomainsUnion T) A B = A ∪ B :=
  mkBinOp_apply (fun _ _ hX hY => closedDomains_union_closed hT hX hY) hA hB

/-- Mizar `TDLAT_1:32`: `(CLD-Union T).(A, B) = (D-Union T).(A, B)`. -/
theorem th32 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ ClosedDomainsOf T) (hB : B ∈ ClosedDomainsOf T) :
    BINOP_1.apply2 (ClosedDomainsUnion T) A B = BINOP_1.apply2 (DomainsUnion T) A B := by
  rw [def6 hT hA hB, def2 hT (th31 hT _ hA) (th31 hT _ hB)]
  rcases mem_ClosedDomainsOf.mp hA with ⟨hAs, hAcc⟩
  rcases mem_ClosedDomainsOf.mp hB with ⟨hBs, hBcc⟩
  have hu : A ∪ B ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hAs x) (hBs x)
  have hucl : PRE_TOPC.isClosed T (A ∪ B) :=
    isClosed_union hT (closedCondensed_isClosed hT hAcc) (closedCondensed_isClosed hT hBcc)
  rw [(PRE_TOPC.th22 hu).1 hucl]
  apply subset_antisymm (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (TOPS_1.th16 hu x) id)

/-- Mizar `TDLAT_1:def 7`: `Closed_Domains_Meet T`. -/
noncomputable def ClosedDomainsMeet (T : TopStruct.{u}) : TarskiSet.{u} :=
  mkBinOp (ClosedDomainsOf T) (fun A B => PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)))

private theorem closedDomains_meet_closed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ∈ ClosedDomainsOf T) (_hB : B ∈ ClosedDomainsOf T) :
    PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ∈ ClosedDomainsOf T := by
  have hAs := (mem_ClosedDomainsOf.mp hA).1
  have hAB : A ∩ B ⊆ T.carrier := fun x hx => hAs x ((XBOOLE_0.def4 A B x).mp hx).1
  exact mem_ClosedDomainsOf.mpr ⟨PRE_TOPC.Cl_isSubset T _, th22 hT hAB⟩

theorem ClosedDomainsMeet_isBinOp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    BINOP_1.isBinOp (ClosedDomainsMeet T) (ClosedDomainsOf T) :=
  mkBinOp_isBinOp fun _ _ hA hB => closedDomains_meet_closed hT hA hB

theorem def7 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ ClosedDomainsOf T) (hB : B ∈ ClosedDomainsOf T) :
    BINOP_1.apply2 (ClosedDomainsMeet T) A B = PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) :=
  mkBinOp_apply (fun _ _ hX hY => closedDomains_meet_closed hT hX hY) hA hB

/-- Mizar `TDLAT_1:33`: `(CLD-Meet T).(A, B) = (D-Meet T).(A, B)`. -/
theorem th33 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ ClosedDomainsOf T) (hB : B ∈ ClosedDomainsOf T) :
    BINOP_1.apply2 (ClosedDomainsMeet T) A B = BINOP_1.apply2 (DomainsMeet T) A B := by
  rw [def7 hT hA hB, def3 hT (th31 hT _ hA) (th31 hT _ hB)]
  rcases mem_ClosedDomainsOf.mp hA with ⟨hAs, hAcc⟩
  rcases mem_ClosedDomainsOf.mp hB with ⟨hBs, hBcc⟩
  have hAB : A ∩ B ⊆ T.carrier := fun x hx => hAs x ((XBOOLE_0.def4 A B x).mp hx).1
  have hsub : PRE_TOPC.Cl T (TOPS_1.Int T (A ∩ B)) ⊆ A ∩ B := by
    have h1 : TOPS_1.Int T (A ∩ B) ⊆ A ∩ B := TOPS_1.th16 hAB
    have hclA := closedCondensed_isClosed hT hAcc
    have hclB := closedCondensed_isClosed hT hBcc
    intro x hx
    have hA1 := PRE_TOPC.th19 (fun y hy => ((XBOOLE_0.def4 A B y).mp (h1 y hy)).1) x hx
    have hB1 := PRE_TOPC.th19 (fun y hy => ((XBOOLE_0.def4 A B y).mp (h1 y hy)).2) x hx
    rw [(PRE_TOPC.th22 hAs).1 hclA] at hA1
    rw [(PRE_TOPC.th22 hBs).1 hclB] at hB1
    exact (XBOOLE_0.def4 A B x).mpr ⟨hA1, hB1⟩
  apply subset_antisymm (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hsub x hx⟩)
    (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1)

/-- Mizar `TDLAT_1:def 8`: `Closed_Domains_Lattice T`. -/
noncomputable def ClosedDomainsLattice {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.LattStr.{u} :=
  { carrier := ClosedDomainsOf T
    L_meet := ClosedDomainsMeet T
    hMeet := ClosedDomainsMeet_isBinOp hT
    L_join := ClosedDomainsUnion T
    hJoin := ClosedDomainsUnion_isBinOp hT }

/-- Mizar `TDLAT_1:34`: `Closed_Domains_Lattice T` is a Boolean lattice (`B_Lattice`). -/
theorem th34 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.isLattice (ClosedDomainsLattice hT) ∧
    LATTICES.isBoolean (ClosedDomainsLattice hT) := by
  have hJ : ∀ a b, a ∈ ClosedDomainsOf T → b ∈ ClosedDomainsOf T →
      LATTICES.join (ClosedDomainsLattice hT).toJoinSemiLattStr a b = a ∪ b :=
    fun a b ha hb => def6 hT ha hb
  have hM : ∀ a b, a ∈ ClosedDomainsOf T → b ∈ ClosedDomainsOf T →
      LATTICES.meet (ClosedDomainsLattice hT).toMeetSemiLattStr a b =
        PRE_TOPC.Cl T (TOPS_1.Int T (a ∩ b)) :=
    fun a b ha hb => def7 hT ha hb
  have h0 : (∅ : TarskiSet.{u}) ∈ ClosedDomainsOf T :=
    mem_ClosedDomainsOf.mpr ⟨fun _ h => False.elim (not_mem_empty _ h), th18 hT⟩
  have h1 : T.carrier ∈ ClosedDomainsOf T :=
    mem_ClosedDomainsOf.mpr ⟨TARSKI.subset_refl T.carrier, th19 hT⟩
  have hLat : LATTICES.isLattice (ClosedDomainsLattice hT) := by
    refine ⟨ClosedDomainsOf_nonempty hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb; rw [hJ a b ha hb, hJ b a hb ha, XBOOLE_0.union_comm]
    · intro a b c ha hb hc
      rw [hJ a b ha hb, hJ b c hb hc, hJ _ c (closedDomains_union_closed hT ha hb) hc, hJ a _ ha (closedDomains_union_closed hT hb hc), XBOOLE_1.th4]
    · intro a b ha hb
      rw [hM a b ha hb, hJ _ b (closedDomains_meet_closed hT ha hb) hb]
      rcases mem_ClosedDomainsOf.mp hb with ⟨hbs, hbcc⟩
      apply subset_antisymm
      · intro x hx
        rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
        · have h1 := PRE_TOPC.th19 (TOPS_1.th19 fun y hy => ((XBOOLE_0.def4 a b y).mp hy).2) x h
          exact hbcc ▸ h1
        · exact h
      · intro x hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
    · intro a b ha hb; rw [hM a b ha hb, hM b a hb ha, XBOOLE_0.inter_comm]
    · intro a b c ha hb hc
      rw [hM a b ha hb, hM b c hb hc, hM _ c (closedDomains_meet_closed hT ha hb) hc, hM a _ ha (closedDomains_meet_closed hT hb hc)]
      exact th28 hT (mem_ClosedDomainsOf.mp ha).1 (mem_ClosedDomainsOf.mp hb).1 (mem_ClosedDomainsOf.mp hc).1
    · intro a b ha hb
      rw [hJ a b ha hb, hM a _ ha (closedDomains_union_closed hT ha hb)]
      have heq : a ∩ (a ∪ b) = a := by
        apply subset_antisymm (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1)
          (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (XBOOLE_0.def3 a b x).mpr (Or.inl hx)⟩)
      rw [heq]
      exact (mem_ClosedDomainsOf.mp ha).2.symm
  have hLB : LATTICES.isLowerBounded (ClosedDomainsLattice hT).toMeetSemiLattStr := by
    refine ⟨∅, h0, fun a ha => ?_⟩
    have h0a : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun h => h.1, False.elim⟩
    have ha0 : a ∩ (∅ : TarskiSet.{u}) = ∅ := (XBOOLE_0.inter_comm a ∅).trans h0a
    rw [hM ∅ a h0 ha, hM a ∅ ha h0, h0a, ha0, int_empty, cl_empty hT]
    exact ⟨rfl, rfl⟩
  have hUB : LATTICES.isUpperBounded (ClosedDomainsLattice hT).toJoinSemiLattStr := by
    refine ⟨T.carrier, h1, fun a ha => ?_⟩
    have h1a : T.carrier ∪ a = T.carrier := by
      apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id ((mem_ClosedDomainsOf.mp ha).1 x))
        (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
    have ha1 : a ∪ T.carrier = T.carrier := (XBOOLE_0.union_comm a T.carrier).trans h1a
    rw [hJ T.carrier a h1 ha, hJ a T.carrier ha h1, h1a, ha1]
    exact ⟨rfl, rfl⟩
  have hBot : LATTICES.Bottom (ClosedDomainsLattice hT).toMeetSemiLattStr = (∅ : TarskiSet.{u}) :=
    (LATTICES.Bottom_unique hLB h0 fun a ha => by
      have h0a : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
        exact ⟨fun h => h.1, False.elim⟩
      have ha0 : a ∩ (∅ : TarskiSet.{u}) = ∅ := (XBOOLE_0.inter_comm a ∅).trans h0a
      rw [hM ∅ a h0 ha, hM a ∅ ha h0, h0a, ha0, int_empty, cl_empty hT]
      exact ⟨rfl, rfl⟩).symm
  have hTop : LATTICES.Top (ClosedDomainsLattice hT).toJoinSemiLattStr = T.carrier :=
    (LATTICES.Top_unique hUB h1 fun a ha => by
      have h1a : T.carrier ∪ a = T.carrier := by
        apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id ((mem_ClosedDomainsOf.mp ha).1 x))
          (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
      have ha1 : a ∪ T.carrier = T.carrier := (XBOOLE_0.union_comm a T.carrier).trans h1a
      rw [hJ T.carrier a h1 ha, hJ a T.carrier ha h1, h1a, ha1]
      exact ⟨rfl, rfl⟩).symm
  have hComp : LATTICES.isComplemented (ClosedDomainsLattice hT) := by
    intro b hb
    rcases mem_ClosedDomainsOf.mp hb with ⟨hbs, hbcc⟩
    let a := PRE_TOPC.Cl T (PRE_TOPC.compl T.toOneSorted b)
    have ha : a ∈ ClosedDomainsOf T :=
      mem_ClosedDomainsOf.mpr ⟨PRE_TOPC.Cl_isSubset T _, th26 hT hbs (mem_DomainsOf.mp (th31 hT b hb)).2⟩
    have hbaU : b ∪ a = T.carrier := by
      apply (th1 hbs (PRE_TOPC.Cl_isSubset T _)).mpr
      exact PRE_TOPC.th18 (compl_subset b)
    have habU : a ∪ b = T.carrier := (XBOOLE_0.union_comm a b).trans hbaU
    have hbaI : PRE_TOPC.Cl T (TOPS_1.Int T (b ∩ a)) = (∅ : TarskiSet.{u}) := by
      rw [th8 hT hbs, cl_empty hT]
    have habI : PRE_TOPC.Cl T (TOPS_1.Int T (a ∩ b)) = (∅ : TarskiSet.{u}) := by
      rw [XBOOLE_0.inter_comm a b]; exact hbaI
    refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
    · rw [hJ a b ha hb, habU, hTop]
    · rw [hJ b a hb ha, hbaU, hTop]
    · rw [hM a b ha hb, habI, hBot]
    · rw [hM b a hb ha, hbaI, hBot]
  have hDist : LATTICES.isDistributive (ClosedDomainsLattice hT) := by
    intro a b c ha hb hc
    rw [hJ b c hb hc, hM a _ ha (closedDomains_union_closed hT hb hc),
        hM a b ha hb, hM a c ha hc,
        hJ _ _ (closedDomains_meet_closed hT ha hb) (closedDomains_meet_closed hT ha hc),
        XBOOLE_1.th23]
    have has := (mem_ClosedDomainsOf.mp ha).1
    have hbs := (mem_ClosedDomainsOf.mp hb).1
    have hcs := (mem_ClosedDomainsOf.mp hc).1
    have habcl : PRE_TOPC.isClosed T (a ∩ b) := by
      unfold PRE_TOPC.isClosed; rw [compl_inter]
      have h1 := closedCondensed_isClosed hT (mem_ClosedDomainsOf.mp ha).2
      have h2 := closedCondensed_isClosed hT (mem_ClosedDomainsOf.mp hb).2
      have hF : TARSKI.upair (PRE_TOPC.compl T.toOneSorted a) (PRE_TOPC.compl T.toOneSorted b) ⊆ ZFMISC_1.bool T.carrier := by
        intro Y hY; rcases (TARSKI.def2 _ _ Y).mp hY with e | e <;> rw [e]
        · exact (ZFMISC_1.def1 T.carrier _).mpr (compl_subset a)
        · exact (ZFMISC_1.def1 T.carrier _).mpr (compl_subset b)
      have hFt : TARSKI.upair (PRE_TOPC.compl T.toOneSorted a) (PRE_TOPC.compl T.toOneSorted b) ⊆ T.topology := by
        intro Y hY; rcases (TARSKI.def2 _ _ Y).mp hY with e | e <;> rw [e]
        · exact h1
        · exact h2
      have hu := hT.2.1 _ hF hFt
      have heq : TARSKI.union (TARSKI.upair (PRE_TOPC.compl T.toOneSorted a) (PRE_TOPC.compl T.toOneSorted b)) =
          PRE_TOPC.compl T.toOneSorted a ∪ PRE_TOPC.compl T.toOneSorted b := by
        apply TARSKI.extensionality; intro x; rw [TARSKI.def4, XBOOLE_0.def3]
        constructor
        · rintro ⟨Y, hxY, hY⟩; rcases (TARSKI.def2 _ _ Y).mp hY with e | e <;> rw [e] at hxY
          · exact Or.inl hxY
          · exact Or.inr hxY
        · rintro (h | h)
          · exact ⟨_, h, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
          · exact ⟨_, h, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
      rw [← heq]; exact hu
    exact (th6 hT (fun x hx => has x ((XBOOLE_0.def4 a b x).mp hx).1)
      (fun x hx => has x ((XBOOLE_0.def4 a c x).mp hx).1) (Or.inl habcl)).symm
  exact ⟨hLat, ⟨⟨hLB, hUB⟩, hComp, hDist⟩⟩

-- ============================================================================
-- 5. The Lattice of Open Domains (Def9–Def12, Th35–Th38)
-- ============================================================================

/-- Mizar `TDLAT_1:def 9`: `Open_Domains_of T = { A ∈ bool [#]T | A is open_condensed }`. -/
noncomputable def OpenDomainsOf (T : TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => TOPS_1.isOpenCondensed T A)

theorem mem_OpenDomainsOf {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    A ∈ OpenDomainsOf T ↔ A ⊆ T.carrier ∧ TOPS_1.isOpenCondensed T A := by
  unfold OpenDomainsOf
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]

/-- Registration: `Open_Domains_of T` is nonempty. -/
theorem OpenDomainsOf_nonempty {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    OpenDomainsOf T ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ OpenDomainsOf T :=
    mem_OpenDomainsOf.mpr ⟨fun _ hx => False.elim (not_mem_empty _ hx), th20 hT⟩
  rw [h] at hm
  exact not_mem_empty _ hm

private theorem openCondensed_isOpen {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (hAoc : TOPS_1.isOpenCondensed T A) : PRE_TOPC.isOpen T A := by
  rw [hAoc]
  exact TOPS_1.Int_isOpen hT _

/-- Mizar `TDLAT_1:35`: `Open_Domains_of T ⊆ Domains_of T`. -/
theorem th35 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    OpenDomainsOf T ⊆ DomainsOf T := by
  intro A hA
  rcases mem_OpenDomainsOf.mp hA with ⟨hAs, hAoc⟩
  refine mem_DomainsOf.mpr ⟨hAs, hAoc ▸ TARSKI.subset_refl A, ?_⟩
  have hAop := openCondensed_isOpen hT hAoc
  rw [(TOPS_1.th23 hT hAs).1 hAop]
  exact PRE_TOPC.th18 hAs

/-- Mizar `TDLAT_1:def 10`: `Open_Domains_Union T`. -/
noncomputable def OpenDomainsUnion (T : TopStruct.{u}) : TarskiSet.{u} :=
  mkBinOp (OpenDomainsOf T) (fun A B => TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)))

private theorem openDomains_union_closed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ∈ OpenDomainsOf T) (hB : B ∈ OpenDomainsOf T) :
    TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) ∈ OpenDomainsOf T := by
  have hAs := (mem_OpenDomainsOf.mp hA).1
  have hBs := (mem_OpenDomainsOf.mp hB).1
  have hAB : A ∪ B ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 A B x).mp hx).elim (hAs x) (hBs x)
  exact mem_OpenDomainsOf.mpr ⟨TOPS_1.Int_isSubset T _, th23 hT hAB⟩

theorem OpenDomainsUnion_isBinOp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    BINOP_1.isBinOp (OpenDomainsUnion T) (OpenDomainsOf T) :=
  mkBinOp_isBinOp fun _ _ hA hB => openDomains_union_closed hT hA hB

theorem def10 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ OpenDomainsOf T) (hB : B ∈ OpenDomainsOf T) :
    BINOP_1.apply2 (OpenDomainsUnion T) A B = TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) :=
  mkBinOp_apply (fun _ _ hX hY => openDomains_union_closed hT hX hY) hA hB

/-- Mizar `TDLAT_1:36`: `(OPD-Union T).(A, B) = (D-Union T).(A, B)`. -/
theorem th36 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ OpenDomainsOf T) (hB : B ∈ OpenDomainsOf T) :
    BINOP_1.apply2 (OpenDomainsUnion T) A B = BINOP_1.apply2 (DomainsUnion T) A B := by
  rw [def10 hT hA hB, def2 hT (th35 hT _ hA) (th35 hT _ hB)]
  rcases mem_OpenDomainsOf.mp hA with ⟨hAs, hAoc⟩
  rcases mem_OpenDomainsOf.mp hB with ⟨hBs, hBoc⟩
  have hsub : A ∪ B ⊆ TOPS_1.Int T (PRE_TOPC.Cl T (A ∪ B)) := by
    intro x hx
    rcases (XBOOLE_0.def3 A B x).mp hx with h | h
    · exact TOPS_1.th19 (PRE_TOPC.th19 fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inl hy)) x (hAoc ▸ h)
    · exact TOPS_1.th19 (PRE_TOPC.th19 fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inr hy)) x (hBoc ▸ h)
  apply subset_antisymm (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
    (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id (hsub x))

/-- Mizar `TDLAT_1:def 11`: `Open_Domains_Meet T`. -/
noncomputable def OpenDomainsMeet (T : TopStruct.{u}) : TarskiSet.{u} :=
  mkBinOp (OpenDomainsOf T) (fun A B => A ∩ B)

private theorem openDomains_meet_closed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ∈ OpenDomainsOf T) (hB : B ∈ OpenDomainsOf T) :
    A ∩ B ∈ OpenDomainsOf T := by
  rcases mem_OpenDomainsOf.mp hA with ⟨hAs, hAoc⟩
  rcases mem_OpenDomainsOf.mp hB with ⟨hBs, hBoc⟩
  refine mem_OpenDomainsOf.mpr ⟨fun x hx => hAs x ((XBOOLE_0.def4 A B x).mp hx).1, ?_⟩
  unfold TOPS_1.isOpenCondensed
  rw [← th7 hT hAs hBs (Or.inl (openCondensed_isOpen hT hAoc)), ← hAoc, ← hBoc]

theorem OpenDomainsMeet_isBinOp {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    BINOP_1.isBinOp (OpenDomainsMeet T) (OpenDomainsOf T) :=
  mkBinOp_isBinOp fun _ _ hA hB => openDomains_meet_closed hT hA hB

theorem def11 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ OpenDomainsOf T) (hB : B ∈ OpenDomainsOf T) :
    BINOP_1.apply2 (OpenDomainsMeet T) A B = A ∩ B :=
  mkBinOp_apply (fun _ _ hX hY => openDomains_meet_closed hT hX hY) hA hB

/-- Mizar `TDLAT_1:37`: `(OPD-Meet T).(A, B) = (D-Meet T).(A, B)`. -/
theorem th37 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A B : TarskiSet.{u}}
    (hA : A ∈ OpenDomainsOf T) (hB : B ∈ OpenDomainsOf T) :
    BINOP_1.apply2 (OpenDomainsMeet T) A B = BINOP_1.apply2 (DomainsMeet T) A B := by
  rw [def11 hT hA hB, def3 hT (th35 hT _ hA) (th35 hT _ hB)]
  rcases mem_OpenDomainsOf.mp hA with ⟨hAs, hAoc⟩
  rcases mem_OpenDomainsOf.mp hB with ⟨hBs, hBoc⟩
  have hAB : A ∩ B ⊆ T.carrier := fun x hx => hAs x ((XBOOLE_0.def4 A B x).mp hx).1
  have hABop : PRE_TOPC.isOpen T (A ∩ B) :=
    hT.2.2 A B hAs hBs (openCondensed_isOpen hT hAoc) (openCondensed_isOpen hT hBoc)
  rw [(TOPS_1.th23 hT hAB).1 hABop]
  apply subset_antisymm (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨PRE_TOPC.th18 hAB x hx, hx⟩)
    (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)

/-- Mizar `TDLAT_1:def 12`: `Open_Domains_Lattice T`. -/
noncomputable def OpenDomainsLattice {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.LattStr.{u} :=
  { carrier := OpenDomainsOf T
    L_meet := OpenDomainsMeet T
    hMeet := OpenDomainsMeet_isBinOp hT
    L_join := OpenDomainsUnion T
    hJoin := OpenDomainsUnion_isBinOp hT }

/-- Mizar `TDLAT_1:38`: `Open_Domains_Lattice T` is a Boolean lattice (`B_Lattice`). -/
theorem th38 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    LATTICES.isLattice (OpenDomainsLattice hT) ∧
    LATTICES.isBoolean (OpenDomainsLattice hT) := by
  have hJ : ∀ a b, a ∈ OpenDomainsOf T → b ∈ OpenDomainsOf T →
      LATTICES.join (OpenDomainsLattice hT).toJoinSemiLattStr a b =
        TOPS_1.Int T (PRE_TOPC.Cl T (a ∪ b)) :=
    fun a b ha hb => def10 hT ha hb
  have hM : ∀ a b, a ∈ OpenDomainsOf T → b ∈ OpenDomainsOf T →
      LATTICES.meet (OpenDomainsLattice hT).toMeetSemiLattStr a b = a ∩ b :=
    fun a b ha hb => def11 hT ha hb
  have h0 : (∅ : TarskiSet.{u}) ∈ OpenDomainsOf T :=
    mem_OpenDomainsOf.mpr ⟨fun _ h => False.elim (not_mem_empty _ h), th20 hT⟩
  have h1 : T.carrier ∈ OpenDomainsOf T :=
    mem_OpenDomainsOf.mpr ⟨TARSKI.subset_refl T.carrier, th21 hT⟩
  have hLat : LATTICES.isLattice (OpenDomainsLattice hT) := by
    refine ⟨OpenDomainsOf_nonempty hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb; rw [hJ a b ha hb, hJ b a hb ha, XBOOLE_0.union_comm]
    · intro a b c ha hb hc
      rw [hJ a b ha hb, hJ b c hb hc, hJ _ c (openDomains_union_closed hT ha hb) hc, hJ a _ ha (openDomains_union_closed hT hb hc)]
      exact th29 hT (mem_OpenDomainsOf.mp ha).1 (mem_OpenDomainsOf.mp hb).1 (mem_OpenDomainsOf.mp hc).1
    · intro a b ha hb
      rw [hM a b ha hb, hJ _ b (openDomains_meet_closed hT ha hb) hb]
      have heq : (a ∩ b) ∪ b = b := by
        apply subset_antisymm
        · intro x hx; exact ((XBOOLE_0.def3 _ _ x).mp hx).elim (fun h => ((XBOOLE_0.def4 a b x).mp h).2) id
        · intro x hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
      rw [heq]
      exact (mem_OpenDomainsOf.mp hb).2.symm
    · intro a b ha hb; rw [hM a b ha hb, hM b a hb ha, XBOOLE_0.inter_comm]
    · intro a b c ha hb hc
      rw [hM a b ha hb, hM b c hb hc, hM _ c (openDomains_meet_closed hT ha hb) hc, hM a _ ha (openDomains_meet_closed hT hb hc), XBOOLE_1.th16]
    · intro a b ha hb
      rw [hJ a b ha hb, hM a _ ha (openDomains_union_closed hT ha hb)]
      rcases mem_OpenDomainsOf.mp ha with ⟨has, haoc⟩
      apply subset_antisymm (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1)
      intro x hx
      refine (XBOOLE_0.def4 _ _ x).mpr ⟨hx, ?_⟩
      exact TOPS_1.th19 (PRE_TOPC.th19 fun y hy => (XBOOLE_0.def3 a b y).mpr (Or.inl hy)) x (haoc ▸ hx)
  have hLB : LATTICES.isLowerBounded (OpenDomainsLattice hT).toMeetSemiLattStr := by
    refine ⟨∅, h0, fun a ha => ?_⟩
    have h0a : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun h => h.1, False.elim⟩
    have ha0 : a ∩ (∅ : TarskiSet.{u}) = ∅ := (XBOOLE_0.inter_comm a ∅).trans h0a
    rw [hM ∅ a h0 ha, hM a ∅ ha h0, h0a, ha0]
    exact ⟨rfl, rfl⟩
  have hUB : LATTICES.isUpperBounded (OpenDomainsLattice hT).toJoinSemiLattStr := by
    refine ⟨T.carrier, h1, fun a ha => ?_⟩
    have h1a : T.carrier ∪ a = T.carrier := by
      apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id ((mem_OpenDomainsOf.mp ha).1 x))
        (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
    have ha1 : a ∪ T.carrier = T.carrier := (XBOOLE_0.union_comm a T.carrier).trans h1a
    rw [hJ T.carrier a h1 ha, hJ a T.carrier ha h1, h1a, ha1, cl_carrier, int_carrier hT]
    exact ⟨rfl, rfl⟩
  have hBot : LATTICES.Bottom (OpenDomainsLattice hT).toMeetSemiLattStr = (∅ : TarskiSet.{u}) :=
    (LATTICES.Bottom_unique hLB h0 fun a ha => by
      have h0a : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
        exact ⟨fun h => h.1, False.elim⟩
      have ha0 : a ∩ (∅ : TarskiSet.{u}) = ∅ := (XBOOLE_0.inter_comm a ∅).trans h0a
      rw [hM ∅ a h0 ha, hM a ∅ ha h0, h0a, ha0]
      exact ⟨rfl, rfl⟩).symm
  have hTop : LATTICES.Top (OpenDomainsLattice hT).toJoinSemiLattStr = T.carrier :=
    (LATTICES.Top_unique hUB h1 fun a ha => by
      have h1a : T.carrier ∪ a = T.carrier := by
        apply subset_antisymm (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id ((mem_OpenDomainsOf.mp ha).1 x))
          (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
      have ha1 : a ∪ T.carrier = T.carrier := (XBOOLE_0.union_comm a T.carrier).trans h1a
      rw [hJ T.carrier a h1 ha, hJ a T.carrier ha h1, h1a, ha1, cl_carrier, int_carrier hT]
      exact ⟨rfl, rfl⟩).symm
  have hComp : LATTICES.isComplemented (OpenDomainsLattice hT) := by
    intro b hb
    rcases mem_OpenDomainsOf.mp hb with ⟨hbs, hboc⟩
    let a := TOPS_1.Int T (PRE_TOPC.compl T.toOneSorted b)
    have ha : a ∈ OpenDomainsOf T :=
      mem_OpenDomainsOf.mpr ⟨TOPS_1.Int_isSubset T _, th27 hT hbs (mem_DomainsOf.mp (th35 hT b hb)).2⟩
    have hbaU : TOPS_1.Int T (PRE_TOPC.Cl T (b ∪ a)) = T.carrier := by
      rw [th9 hT hbs, int_carrier hT]
    have habU : TOPS_1.Int T (PRE_TOPC.Cl T (a ∪ b)) = T.carrier := by
      rw [XBOOLE_0.union_comm a b]; exact hbaU
    have hbaI : b ∩ a = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun ⟨hxb, hxa⟩ => (compl_iff.mp (TOPS_1.th16 (compl_subset b) x hxa)).2 hxb, False.elim⟩
    have habI : a ∩ b = (∅ : TarskiSet.{u}) := (XBOOLE_0.inter_comm a b).trans hbaI
    refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
    · rw [hJ a b ha hb, habU, hTop]
    · rw [hJ b a hb ha, hbaU, hTop]
    · rw [hM a b ha hb, habI, hBot]
    · rw [hM b a hb ha, hbaI, hBot]
  have hDist : LATTICES.isDistributive (OpenDomainsLattice hT) := by
    intro a b c ha hb hc
    rw [hJ b c hb hc, hM a _ ha (openDomains_union_closed hT hb hc),
        hM a b ha hb, hM a c ha hc,
        hJ _ _ (openDomains_meet_closed hT ha hb) (openDomains_meet_closed hT ha hc)]
    rcases mem_OpenDomainsOf.mp ha with ⟨has, haoc⟩
    rcases mem_OpenDomainsOf.mp hb with ⟨hbs, _⟩
    rcases mem_OpenDomainsOf.mp hc with ⟨hcs, _⟩
    have hbc : b ∪ c ⊆ T.carrier := fun x hx => ((XBOOLE_0.def3 b c x).mp hx).elim (hbs x) (hcs x)
    have hstep : a ∩ TOPS_1.Int T (PRE_TOPC.Cl T (b ∪ c)) =
        TOPS_1.Int T (PRE_TOPC.Cl T a) ∩ TOPS_1.Int T (PRE_TOPC.Cl T (b ∪ c)) := by
      rw [← haoc]
    rw [hstep, th7 hT has hbc (Or.inl (openCondensed_isOpen hT haoc)), XBOOLE_1.th23]
  exact ⟨hLat, ⟨⟨hLB, hUB⟩, hComp, hDist⟩⟩

-- ============================================================================
-- 6. Connections between Lattices of Domains (Th39–Th44)
-- ============================================================================

private theorem restrict_binop_eq {X Y F G : TarskiSet.{u}}
    (hYX : Y ⊆ X) (hF : BINOP_1.isBinOp F X) (hG : BINOP_1.isBinOp G Y)
    (hagree : ∀ a b, a ∈ Y → b ∈ Y → BINOP_1.apply2 G a b = BINOP_1.apply2 F a b) :
    G = REALSET1.restrictBinOp F Y := by
  have hpres : REALSET1.isPreserv Y F X := ⟨hYX, fun p hp => by
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
    change BINOP_1.apply2 F a b ∈ Y
    rw [← hagree a b ha hb]
    exact REALSET1.th1 hG hp⟩
  have hresBO : BINOP_1.isBinOp (REALSET1.restrictBinOp F Y) Y :=
    REALSET1.restrictBinOp_isBinOp hF hpres
  apply binop_ext hG hresBO
  intro a b ha hb
  rw [hagree a b ha hb]
  unfold BINOP_1.apply2 REALSET1.restrictBinOp
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product Y Y := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  exact (FUNCT_1.th49 hF.1.1.2 hp).symm

/-- Mizar `TDLAT_1:39`: `CLD-Union T = (D-Union T)||Closed_Domains_of T`. -/
theorem th39 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    ClosedDomainsUnion T = REALSET1.restrictBinOp (DomainsUnion T) (ClosedDomainsOf T) :=
  restrict_binop_eq (th31 hT) (DomainsUnion_isBinOp hT) (ClosedDomainsUnion_isBinOp hT)
    (fun _ _ hA hB => th32 hT hA hB)

/-- Mizar `TDLAT_1:40`: `CLD-Meet T = (D-Meet T)||Closed_Domains_of T`. -/
theorem th40 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    ClosedDomainsMeet T = REALSET1.restrictBinOp (DomainsMeet T) (ClosedDomainsOf T) :=
  restrict_binop_eq (th31 hT) (DomainsMeet_isBinOp hT) (ClosedDomainsMeet_isBinOp hT)
    (fun _ _ hA hB => th33 hT hA hB)

/-- Mizar `TDLAT_1:41`: `Closed_Domains_Lattice T is SubLattice of Domains_Lattice T`. -/
theorem th41 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    NAT_LAT.isSubLattice (DomainsLattice hT) (ClosedDomainsLattice hT) :=
  ⟨(th34 hT).1, th31 hT, th39 hT, th40 hT⟩

/-- Mizar `TDLAT_1:42`: `OPD-Union T = (D-Union T)||Open_Domains_of T`. -/
theorem th42 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    OpenDomainsUnion T = REALSET1.restrictBinOp (DomainsUnion T) (OpenDomainsOf T) :=
  restrict_binop_eq (th35 hT) (DomainsUnion_isBinOp hT) (OpenDomainsUnion_isBinOp hT)
    (fun _ _ hA hB => th36 hT hA hB)

/-- Mizar `TDLAT_1:43`: `OPD-Meet T = (D-Meet T)||Open_Domains_of T`. -/
theorem th43 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    OpenDomainsMeet T = REALSET1.restrictBinOp (DomainsMeet T) (OpenDomainsOf T) :=
  restrict_binop_eq (th35 hT) (DomainsMeet_isBinOp hT) (OpenDomainsMeet_isBinOp hT)
    (fun _ _ hA hB => th37 hT hA hB)

/-- Mizar `TDLAT_1:44`: `Open_Domains_Lattice T is SubLattice of Domains_Lattice T`. -/
theorem th44 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    NAT_LAT.isSubLattice (DomainsLattice hT) (OpenDomainsLattice hT) :=
  ⟨(th38 hT).1, th35 hT, th42 hT, th43 hT⟩

end TDLAT_1

