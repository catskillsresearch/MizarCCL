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
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1

/-!
# CONNSP_1 — Connected Spaces

1–1 translation of Mizar's `CONNSP_1` (`vendor/mml/connsp_1.miz`,
*Connected Spaces*, by Beata Padlewska).

Covers:
- Separated subsets (`Def1`: `areSeparated`, `th1`–`th9`)
- Connected spaces (`Def2`: `isConnectedSpace`, `th10`–`th14`)
- Connected subsets (`Def3`: `isConnected`, `th15`–`th27`)
- Joined points (`Def4`: `areJoined`, `th28`–`th31`)
- Connected components (`Def5`–`Def7`: `isComponent`, `isComponentOf`,
  `ComponentOf`, `th32`–`th46`).
-/

@[expose] public section

namespace CONNSP_1

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 SETFAM_1 RELAT_1 FUNCT_1 FUNCT_2
open STRUCT_0 PRE_TOPC TOPS_1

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

private theorem misses_iff {A B : TarskiSet.{u}} :
    XBOOLE_0.misses A B ↔ ∀ x, x ∈ A → x ∉ B := by
  constructor
  · intro h x hxA hxB
    have hm : x ∈ A ∩ B := (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩
    rw [h] at hm
    exact not_mem_empty x hm
  · intro hall
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hA, hB⟩ => hall x hA hB, False.elim⟩

private theorem misses_symm {A B : TarskiSet.{u}} (h : XBOOLE_0.misses A B) :
    XBOOLE_0.misses B A := by
  unfold XBOOLE_0.misses at h ⊢
  rw [XBOOLE_0.inter_comm]
  exact h

private theorem compl_iff {GX : TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl GX.toOneSorted A ↔ x ∈ GX.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff GX.carrier A x

private theorem misses_mono {A B A1 B1 : TarskiSet.{u}}
    (h : XBOOLE_0.misses A B) (hA : A1 ⊆ A) (hB : B1 ⊆ B) :
    XBOOLE_0.misses A1 B1 :=
  misses_iff.mpr fun x hxA1 hxB1 => misses_iff.mp h x (hA x hxA1) (hB x hxB1)

-- ============================================================================
-- Separated Subsets (Def1, Th1–Th9)
-- ============================================================================

/-- Mizar `CONNSP_1:def 1`: `A, B are_separated` iff `Cl A misses B & A misses Cl B`. -/
def areSeparated (GX : TopStruct.{u}) (A B : TarskiSet.{u}) : Prop :=
  XBOOLE_0.misses (PRE_TOPC.Cl GX A) B ∧ XBOOLE_0.misses A (PRE_TOPC.Cl GX B)

theorem areSeparated_symm {GX : TopStruct.{u}} {A B : TarskiSet.{u}}
    (h : areSeparated GX A B) : areSeparated GX B A :=
  ⟨misses_symm h.2, misses_symm h.1⟩

/-- Mizar `CONNSP_1:1`: `K, L are_separated -> K misses L`. -/
theorem th1 {GX : TopStruct.{u}} {K L : TarskiSet.{u}} (hK : K ⊆ GX.carrier)
    (hsep : areSeparated GX K L) :
    XBOOLE_0.misses K L :=
  misses_mono hsep.1 (PRE_TOPC.th18 hK) (TARSKI.subset_refl L)

/-- Mizar `CONNSP_1:2`: disjoint closed subsets are separated. -/
theorem th2 {GX : TopStruct.{u}} {K L : TarskiSet.{u}}
    (hK : K ⊆ GX.carrier) (hL : L ⊆ GX.carrier)
    (hKcl : PRE_TOPC.isClosed GX K) (hLcl : PRE_TOPC.isClosed GX L)
    (hdisj : XBOOLE_0.misses K L) :
    areSeparated GX K L := by
  unfold areSeparated
  rw [(PRE_TOPC.th22 hK).1 hKcl, (PRE_TOPC.th22 hL).1 hLcl]
  exact ⟨hdisj, hdisj⟩

/-- Mizar `CONNSP_1:3`: disjoint open partition of `[#]GX` is separated. -/
theorem th3 {GX : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier)
    (hpart : GX.carrier = A ∪ B)
    (hAop : PRE_TOPC.isOpen GX A) (hBop : PRE_TOPC.isOpen GX B)
    (hdisj : XBOOLE_0.misses A B) :
    areSeparated GX A B := by
  have hAc : PRE_TOPC.compl GX.toOneSorted A = B := by
    apply TARSKI.extensionality; intro x
    rw [compl_iff, hpart, XBOOLE_0.def3]
    constructor
    · rintro ⟨hxA | hxB, hnxA⟩
      · exact absurd hxA hnxA
      · exact hxB
    · intro hxB
      exact ⟨Or.inr hxB, fun hxA => misses_iff.mp hdisj x hxA hxB⟩
  have hBc : PRE_TOPC.compl GX.toOneSorted B = A := by
    rw [← hAc, PRE_TOPC.th3 hA]
  have hAcl : PRE_TOPC.isClosed GX A := by rw [PRE_TOPC.isClosed, hAc]; exact hBop
  have hBcl : PRE_TOPC.isClosed GX B := by rw [PRE_TOPC.isClosed, hBc]; exact hAop
  exact th2 hA hB hAcl hBcl hdisj

/-- Mizar `CONNSP_1:4`: separated partition of `[#]GX` consists of clopen sets. -/
theorem th4 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {A B : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier)
    (hpart : GX.carrier = A ∪ B) (hsep : areSeparated GX A B) :
    (PRE_TOPC.isOpen GX A ∧ PRE_TOPC.isClosed GX A) ∧
    (PRE_TOPC.isOpen GX B ∧ PRE_TOPC.isClosed GX B) := by
  have hAcl : PRE_TOPC.isClosed GX A := by
    apply (PRE_TOPC.th22 hA).2 hGX
    apply subset_antisymm _ (PRE_TOPC.th18 hA)
    intro x hxCl
    have hxCar : x ∈ GX.carrier := PRE_TOPC.Cl_isSubset GX A x hxCl
    rw [hpart] at hxCar
    rcases (XBOOLE_0.def3 A B x).mp hxCar with hxA | hxB
    · exact hxA
    · exact absurd hxB (misses_iff.mp hsep.1 x hxCl)
  have hBcl : PRE_TOPC.isClosed GX B := by
    apply (PRE_TOPC.th22 hB).2 hGX
    apply subset_antisymm _ (PRE_TOPC.th18 hB)
    intro x hxCl
    have hxCar : x ∈ GX.carrier := PRE_TOPC.Cl_isSubset GX B x hxCl
    rw [hpart] at hxCar
    rcases (XBOOLE_0.def3 A B x).mp hxCar with hxA | hxB
    · exact absurd hxCl (misses_iff.mp hsep.2 x hxA)
    · exact hxB
  have hdisj := th1 hA hsep
  have hAc : PRE_TOPC.compl GX.toOneSorted A = B := by
    apply TARSKI.extensionality; intro x
    rw [compl_iff, hpart, XBOOLE_0.def3]
    constructor
    · rintro ⟨hxA | hxB, hnxA⟩
      · exact absurd hxA hnxA
      · exact hxB
    · intro hxB
      exact ⟨Or.inr hxB, fun hxA => misses_iff.mp hdisj x hxA hxB⟩
  have hBc : PRE_TOPC.compl GX.toOneSorted B = A := by rw [← hAc, PRE_TOPC.th3 hA]
  have hAop : PRE_TOPC.isOpen GX A := by rw [← hBc]; exact hBcl
  have hBop : PRE_TOPC.isOpen GX B := by rw [← hAc]; exact hAcl
  exact ⟨⟨hAop, hAcl⟩, ⟨hBop, hBcl⟩⟩

/-- Mizar `CONNSP_1:5`: separated in a subspace implies separated in the ambient space. -/
theorem th5 {GX X9 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X9 GX)
    {P Q : TarskiSet.{u}} (hP : P ⊆ X9.carrier) (hQ : Q ⊆ X9.carrier)
    (hsep : areSeparated X9 P Q) :
    areSeparated GX P Q := by
  have hClP := PRE_TOPC.th17 hsub hP
  have hClQ := PRE_TOPC.th17 hsub hQ
  constructor
  · apply misses_iff.mpr; intro x hxClP hxQ
    have hxClPX9 : x ∈ PRE_TOPC.Cl X9 P :=
      hClP.symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxClP, hQ x hxQ⟩
    exact misses_iff.mp hsep.1 x hxClPX9 hxQ
  · apply misses_iff.mpr; intro x hxP hxClQ
    have hxClQX9 : x ∈ PRE_TOPC.Cl X9 Q :=
      hClQ.symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxClQ, hP x hxP⟩
    exact misses_iff.mp hsep.2 x hxP hxClQX9

/-- Mizar `CONNSP_1:6`: separated in the ambient space implies separated in a subspace containing both. -/
theorem th6 {GX X9 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X9 GX)
    {P Q : TarskiSet.{u}} (hP : P ⊆ X9.carrier) (hQ : Q ⊆ X9.carrier)
    (hsep : areSeparated GX P Q) :
    areSeparated X9 P Q := by
  have hClP := PRE_TOPC.th17 hsub hP
  have hClQ := PRE_TOPC.th17 hsub hQ
  constructor
  · rw [hClP]
    exact misses_mono hsep.1 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) (TARSKI.subset_refl Q)
  · rw [hClQ]
    exact misses_mono hsep.2 (TARSKI.subset_refl P) (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1)

/-- Mizar `CONNSP_1:7`: subsets of separated sets are separated. -/
theorem th7 {GX : TopStruct.{u}} {K L K1 L1 : TarskiSet.{u}}
    (hsep : areSeparated GX K L) (hK1 : K1 ⊆ K) (hL1 : L1 ⊆ L) :
    areSeparated GX K1 L1 :=
  ⟨misses_mono hsep.1 (PRE_TOPC.th19 hK1) hL1,
   misses_mono hsep.2 hK1 (PRE_TOPC.th19 hL1)⟩

/-- Mizar `CONNSP_1:8`: `A, B are_separated & A, C are_separated -> A, B \/ C are_separated`. -/
theorem th8 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {A B C : TarskiSet.{u}}
    (hAB : areSeparated GX A B) (hAC : areSeparated GX A C) :
    areSeparated GX A (B ∪ C) := by
  constructor
  · apply misses_iff.mpr; intro x hxClA hxBC
    rcases (XBOOLE_0.def3 B C x).mp hxBC with hxB | hxC
    · exact misses_iff.mp hAB.1 x hxClA hxB
    · exact misses_iff.mp hAC.1 x hxClA hxC
  · rw [PRE_TOPC.th20 hGX]
    apply misses_iff.mpr; intro x hxA hxClBC
    rcases (XBOOLE_0.def3 _ _ x).mp hxClBC with hxClB | hxClC
    · exact misses_iff.mp hAB.2 x hxA hxClB
    · exact misses_iff.mp hAC.2 x hxA hxClC

/-- Mizar `CONNSP_1:9`: if `K, L` are both closed or both open, `K \ L` and `L \ K` are separated. -/
theorem th9 {GX : TopStruct.{u}} {K L : TarskiSet.{u}}
    (hK : K ⊆ GX.carrier) (hL : L ⊆ GX.carrier)
    (h : (PRE_TOPC.isClosed GX K ∧ PRE_TOPC.isClosed GX L) ∨
         (PRE_TOPC.isOpen GX K ∧ PRE_TOPC.isOpen GX L)) :
    areSeparated GX (XBOOLE_0.sdiffSet K L) (XBOOLE_0.sdiffSet L K) := by
  rcases h with ⟨hKcl, hLcl⟩ | ⟨hKop, hLop⟩
  · constructor
    · apply misses_iff.mpr; intro x hxCl hxLK
      have hxK : x ∈ K := TOPS_1.th5 hK hKcl (fun z hz => ((XBOOLE_0.sdiffSet_iff K L z).mp hz).1) x hxCl
      exact ((XBOOLE_0.sdiffSet_iff L K x).mp hxLK).2 hxK
    · apply misses_iff.mpr; intro x hxKL hxCl
      have hxL : x ∈ L := TOPS_1.th5 hL hLcl (fun z hz => ((XBOOLE_0.sdiffSet_iff L K z).mp hz).1) x hxCl
      exact ((XBOOLE_0.sdiffSet_iff K L x).mp hxKL).2 hxL
  · constructor
    · apply misses_iff.mpr; intro x hxCl hxLK
      have hxL : x ∈ L := ((XBOOLE_0.sdiffSet_iff L K x).mp hxLK).1
      have hmeet := (PRE_TOPC.def7 (hL x hxL)).mp hxCl L hL hLop hxL
      apply hmeet
      exact misses_iff.mpr fun z hzKL hzL => ((XBOOLE_0.sdiffSet_iff K L z).mp hzKL).2 hzL
    · apply misses_iff.mpr; intro x hxKL hxCl
      have hxK : x ∈ K := ((XBOOLE_0.sdiffSet_iff K L x).mp hxKL).1
      have hmeet := (PRE_TOPC.def7 (hK x hxK)).mp hxCl K hK hKop hxK
      apply hmeet
      exact misses_iff.mpr fun z hzLK hzK => ((XBOOLE_0.sdiffSet_iff L K z).mp hzLK).2 hzK

-- ============================================================================
-- Connected Spaces (Def2, Th10–Th14)
-- ============================================================================

/-- Mizar `CONNSP_1:def 2`: `GX is connected`. -/
def isConnectedSpace (GX : TopStruct.{u}) : Prop :=
  ∀ A B, A ⊆ GX.carrier → B ⊆ GX.carrier →
    GX.carrier = A ∪ B → areSeparated GX A B →
    A = (∅ : TarskiSet.{u}) ∨ B = (∅ : TarskiSet.{u})

/-- Mizar `CONNSP_1:10`: connected iff no partition into two nonempty disjoint closed sets. -/
theorem th10 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) :
    isConnectedSpace GX ↔
    ∀ A B, A ⊆ GX.carrier → B ⊆ GX.carrier →
      GX.carrier = A ∪ B → A ≠ (∅ : TarskiSet.{u}) → B ≠ (∅ : TarskiSet.{u}) →
      PRE_TOPC.isClosed GX A → PRE_TOPC.isClosed GX B → ¬ XBOOLE_0.misses A B := by
  constructor
  · intro hconn A B hA hB hpart hAne hBne hAcl hBcl hdisj
    rcases hconn A B hA hB hpart (th2 hA hB hAcl hBcl hdisj) with h1 | h2
    · exact hAne h1
    · exact hBne h2
  · intro hall A B hA hB hpart hsep
    have h4 := th4 hGX hA hB hpart hsep
    by_cases hA0 : A = (∅ : TarskiSet.{u})
    · exact Or.inl hA0
    · by_cases hB0 : B = (∅ : TarskiSet.{u})
      · exact Or.inr hB0
      · exact absurd (th1 hA hsep) (hall A B hA hB hpart hA0 hB0 h4.1.2 h4.2.2)

/-- Mizar `CONNSP_1:11`: connected iff no partition into two nonempty disjoint open sets. -/
theorem th11 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) :
    isConnectedSpace GX ↔
    ∀ A B, A ⊆ GX.carrier → B ⊆ GX.carrier →
      GX.carrier = A ∪ B → A ≠ (∅ : TarskiSet.{u}) → B ≠ (∅ : TarskiSet.{u}) →
      PRE_TOPC.isOpen GX A → PRE_TOPC.isOpen GX B → ¬ XBOOLE_0.misses A B := by
  constructor
  · intro hconn A B hA hB hpart hAne hBne hAop hBop hdisj
    rcases hconn A B hA hB hpart (th3 hA hB hpart hAop hBop hdisj) with h1 | h2
    · exact hAne h1
    · exact hBne h2
  · intro hall A B hA hB hpart hsep
    have h4 := th4 hGX hA hB hpart hsep
    by_cases hA0 : A = (∅ : TarskiSet.{u})
    · exact Or.inl hA0
    · by_cases hB0 : B = (∅ : TarskiSet.{u})
      · exact Or.inr hB0
      · exact absurd (th1 hA hsep) (hall A B hA hB hpart hA0 hB0 h4.1.1 h4.2.1)

/-- Mizar `CONNSP_1:12`: connected iff every proper nonempty subset has `Cl A meets Cl ([#]GX \ A)`. -/
theorem th12 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) :
    isConnectedSpace GX ↔
    ∀ A, A ⊆ GX.carrier → A ≠ (∅ : TarskiSet.{u}) → A ≠ GX.carrier →
      ¬ XBOOLE_0.misses (PRE_TOPC.Cl GX A) (PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted A)) := by
  constructor
  · intro hconn A hA hAne hAnall hdisj
    let B := PRE_TOPC.compl GX.toOneSorted A
    have hB : B ⊆ GX.carrier := fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    have hpart : GX.carrier = A ∪ B := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, compl_iff]
      constructor
      · intro hx; by_cases h : x ∈ A; exact Or.inl h; exact Or.inr ⟨hx, h⟩
      · rintro (hxA | ⟨hx, _⟩); exact hA x hxA; exact hx
    have hsep : areSeparated GX A B :=
      ⟨misses_mono hdisj (TARSKI.subset_refl _) (PRE_TOPC.th18 hB),
       misses_mono hdisj (PRE_TOPC.th18 hA) (TARSKI.subset_refl _)⟩
    rcases hconn A B hA hB hpart hsep with hA0 | hB0
    · exact hAne hA0
    · apply hAnall
      apply subset_antisymm hA
      intro x hx
      exact Classical.byContradiction fun hnxA =>
        not_mem_empty x (hB0 ▸ (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hx, hnxA⟩)
  · intro hall
    apply (th10 hGX).mpr
    intro A B hA hB hpart hAne hBne hAcl hBcl hdisj
    have hAnall : A ≠ GX.carrier := by
      intro heq
      rcases nonempty_exists hBne with ⟨x, hxB⟩
      exact misses_iff.mp hdisj x (heq.symm ▸ hB x hxB) hxB
    have hBeq : PRE_TOPC.compl GX.toOneSorted A = B := by
      apply TARSKI.extensionality; intro x
      rw [compl_iff, hpart, XBOOLE_0.def3]
      constructor
      · rintro ⟨hxA | hxB, hnxA⟩; exact absurd hxA hnxA; exact hxB
      · intro hxB; exact ⟨Or.inr hxB, fun hxA => misses_iff.mp hdisj x hxA hxB⟩
    have hmeet := hall A hA hAne hAnall
    rw [hBeq, (PRE_TOPC.th22 hA).1 hAcl, (PRE_TOPC.th22 hB).1 hBcl] at hmeet
    exact hmeet hdisj

/-- Mizar `CONNSP_1:13`: connected iff the only clopen subsets are `{}` and `[#]GX`. -/
theorem th13 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) :
    isConnectedSpace GX ↔
    ∀ A, A ⊆ GX.carrier → PRE_TOPC.isOpen GX A → PRE_TOPC.isClosed GX A →
      A = (∅ : TarskiSet.{u}) ∨ A = GX.carrier := by
  constructor
  · intro hconn A hA hAop hAcl
    let B := PRE_TOPC.compl GX.toOneSorted A
    have hB : B ⊆ GX.carrier := fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    have hpart : GX.carrier = A ∪ B := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, compl_iff]
      exact ⟨fun hx => by by_cases h : x ∈ A; exact Or.inl h; exact Or.inr ⟨hx, h⟩,
             fun h => h.elim (hA x) (fun h2 => h2.1)⟩
    have hBcl : PRE_TOPC.isClosed GX B := (TOPS_1.th4 hA).mp hAop
    have hdisj : XBOOLE_0.misses A B :=
      misses_iff.mpr fun x hxA hxB => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hxB).2 hxA
    rcases hconn A B hA hB hpart (th2 hA hB hAcl hBcl hdisj) with hA0 | hB0
    · exact Or.inl hA0
    · right
      apply subset_antisymm hA
      intro x hx
      exact Classical.byContradiction fun hnxA =>
        not_mem_empty x (hB0 ▸ (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hx, hnxA⟩)
  · intro hall A B hA hB hpart hsep
    have h4 := th4 hGX hA hB hpart hsep
    rcases hall A hA h4.1.1 h4.1.2 with hA0 | hAall
    · exact Or.inl hA0
    · right
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.empty_iff]
      refine ⟨fun hxB => misses_iff.mp (th1 hA hsep) x (hAall.symm ▸ hB x hxB) hxB, False.elim⟩

/-- Mizar `CONNSP_1:14`: continuous surjective image of a connected space is connected. -/
theorem th14 {GX GY : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) (hGY : PRE_TOPC.isTopSpace GY)
    {F : TarskiSet.{u}} (hFfn : FUNCT_2.isFunctionOf F GX.carrier GY.carrier)
    (hFcont : PRE_TOPC.isContinuous GX GY F)
    (hFsurj : RELAT_1.image F GX.carrier = GY.carrier)
    (hconn : isConnectedSpace GX) :
    isConnectedSpace GY := by
  have hFfun := FUNCT_2.functionOf_isFunction hFfn
  apply (th10 hGY).mpr
  intro A B hA hB hpart hAne hBne hAcl hBcl hdisj
  have hGYne : GY.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases nonempty_exists hAne with ⟨y, hy⟩
    exact fun h => not_mem_empty y (h ▸ hA y hy)
  have hFdom : RELAT_1.dom F = GX.carrier := FUNCT_2.functionOf_dom_eq hFfn hGYne
  let FA := RELAT_1.invimage F A
  let FB := RELAT_1.invimage F B
  have hFAsub : FA ⊆ GX.carrier := fun x hx => by
    rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, _⟩
    exact hFdom ▸ ((FUNCT_1.th1 hFfun.2).mp hxy).1
  have hFBsub : FB ⊆ GX.carrier := fun x hx => by
    rcases RELAT_1.th131.mp hx with ⟨y, _, hxy, _⟩
    exact hFdom ▸ ((FUNCT_1.th1 hFfun.2).mp hxy).1
  have hFAcl : PRE_TOPC.isClosed GX FA := hFcont A hA hAcl
  have hFBcl : PRE_TOPC.isClosed GX FB := hFcont B hB hBcl
  have hFAne : FA ≠ (∅ : TarskiSet.{u}) := by
    rcases nonempty_exists hAne with ⟨y, hyA⟩
    have hyGY : y ∈ RELAT_1.image F GX.carrier := hFsurj.symm ▸ hA y hyA
    rcases RELAT_1.th110.mp hyGY with ⟨x, hxdom, hxy, _⟩
    have hyrng : y ∈ RELAT_1.rng F := (FUNCT_1.def3 hFfun.2).mpr ⟨x, hxdom, ((FUNCT_1.th1 hFfun.2).mp hxy).2⟩
    have hxFA : x ∈ FA := RELAT_1.th131.mpr ⟨y, hyrng, hxy, hyA⟩
    exact fun h => not_mem_empty x (h ▸ hxFA)
  have hFBne : FB ≠ (∅ : TarskiSet.{u}) := by
    rcases nonempty_exists hBne with ⟨y, hyB⟩
    have hyGY : y ∈ RELAT_1.image F GX.carrier := hFsurj.symm ▸ hB y hyB
    rcases RELAT_1.th110.mp hyGY with ⟨x, hxdom, hxy, _⟩
    have hyrng : y ∈ RELAT_1.rng F := (FUNCT_1.def3 hFfun.2).mpr ⟨x, hxdom, ((FUNCT_1.th1 hFfun.2).mp hxy).2⟩
    have hxFB : x ∈ FB := RELAT_1.th131.mpr ⟨y, hyrng, hxy, hyB⟩
    exact fun h => not_mem_empty x (h ▸ hxFB)
  have hpartX : GX.carrier = FA ∪ FB := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3]
    constructor
    · intro hx
      have hFx : FUNCT_1.apply F x ∈ GY.carrier := FUNCT_2.th5 hFfn hGYne hx
      have hpair : TARSKI.pair x (FUNCT_1.apply F x) ∈ F :=
        (FUNCT_1.th1 hFfun.2).mpr ⟨hFdom.symm ▸ hx, rfl⟩
      have hFxrng : FUNCT_1.apply F x ∈ RELAT_1.rng F :=
        (FUNCT_1.def3 hFfun.2).mpr ⟨x, hFdom.symm ▸ hx, rfl⟩
      rw [hpart] at hFx
      rcases (XBOOLE_0.def3 A B _).mp hFx with hA' | hB'
      · exact Or.inl (RELAT_1.th131.mpr ⟨FUNCT_1.apply F x, hFxrng, hpair, hA'⟩)
      · exact Or.inr (RELAT_1.th131.mpr ⟨FUNCT_1.apply F x, hFxrng, hpair, hB'⟩)
    · rintro (hxA | hxB)
      · exact hFAsub x hxA
      · exact hFBsub x hxB
  have hdisjX : XBOOLE_0.misses FA FB := by
    apply misses_iff.mpr; intro x hxFA hxFB
    rcases RELAT_1.th131.mp hxFA with ⟨y1, _, hxy1, hy1A⟩
    rcases RELAT_1.th131.mp hxFB with ⟨y2, _, hxy2, hy2B⟩
    have heq : y1 = y2 := hFfun.2 x y1 y2 hxy1 hxy2
    exact misses_iff.mp hdisj y1 hy1A (heq ▸ hy2B)
  exact (th10 hGX).mp hconn FA FB hFAsub hFBsub hpartX hFAne hFBne hFAcl hFBcl hdisjX

-- ============================================================================
-- Connected Subsets (Def3, Th15–Th27)
-- ============================================================================

/-- Mizar `CONNSP_1:def 3`: `A is connected` iff `GX|A is connected`. -/
def isConnected (GX : TopStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  isConnectedSpace (PRE_TOPC.restrictTop GX A)

/-- Mizar `CONNSP_1:15`: `A is connected iff forall separated P, Q with A = P \/ Q, P = {} or Q = {}`. -/
theorem th15 {GX : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ GX.carrier) :
    isConnected GX A ↔
    ∀ P Q, P ⊆ GX.carrier → Q ⊆ GX.carrier →
      A = P ∪ Q → areSeparated GX P Q →
      P = (∅ : TarskiSet.{u}) ∨ Q = (∅ : TarskiSet.{u}) := by
  have hsub := PRE_TOPC.restrictTop_isSubSpace hA
  constructor
  · intro hconn P Q _ _ hPQ hsep
    have hPA : P ⊆ (PRE_TOPC.restrictTop GX A).carrier := fun x hx =>
      hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hx)
    have hQA : Q ⊆ (PRE_TOPC.restrictTop GX A).carrier := fun x hx =>
      hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hx)
    exact hconn P Q hPA hQA hPQ (th6 hsub hPA hQA hsep)
  · intro hall P Q hPA hQA hPQ hsep
    have hPG : P ⊆ GX.carrier := fun x hx => hA x (hPA x hx)
    have hQG : Q ⊆ GX.carrier := fun x hx => hA x (hQA x hx)
    exact hall P Q hPG hQG hPQ (th5 hsub hPA hQA hsep)

/-- Mizar `CONNSP_1:16`: if `A` is connected, `A c= B \/ C`, and `B, C` are separated, then `A c= B` or `A c= C`. -/
theorem th16 {GX : TopStruct.{u}} {A B C : TarskiSet.{u}} (hA : A ⊆ GX.carrier)
    (hconn : isConnected GX A) (hsub : A ⊆ B ∪ C) (hsep : areSeparated GX B C) :
    A ⊆ B ∨ A ⊆ C := by
  have hABsub : A ∩ B ⊆ GX.carrier := fun x hx => hA x ((XBOOLE_0.def4 A B x).mp hx).1
  have hACsub : A ∩ C ⊆ GX.carrier := fun x hx => hA x ((XBOOLE_0.def4 A C x).mp hx).1
  have hpart : A = (A ∩ B) ∪ (A ∩ C) := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def4]
    constructor
    · intro hxA
      rcases (XBOOLE_0.def3 B C x).mp (hsub x hxA) with hxB | hxC
      · exact Or.inl ⟨hxA, hxB⟩
      · exact Or.inr ⟨hxA, hxC⟩
    · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
  have hsep' : areSeparated GX (A ∩ B) (A ∩ C) :=
    th7 hsep (fun x hx => ((XBOOLE_0.def4 A B x).mp hx).2)
             (fun x hx => ((XBOOLE_0.def4 A C x).mp hx).2)
  rcases (th15 hA).mp hconn (A ∩ B) (A ∩ C) hABsub hACsub hpart hsep' with h1 | h2
  · right
    intro x hxA
    rcases (XBOOLE_0.def3 B C x).mp (hsub x hxA) with hxB | hxC
    · exact absurd ((XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩) (h1 ▸ not_mem_empty x)
    · exact hxC
  · left
    intro x hxA
    rcases (XBOOLE_0.def3 B C x).mp (hsub x hxA) with hxB | hxC
    · exact hxB
    · exact absurd ((XBOOLE_0.def4 A C x).mpr ⟨hxA, hxC⟩) (h2 ▸ not_mem_empty x)

/-- Mizar `CONNSP_1:17`: union of two non-separated connected subsets is connected. -/
theorem th17 {GX : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier)
    (hAc : isConnected GX A) (hBc : isConnected GX B)
    (hnsep : ¬ areSeparated GX A B) :
    isConnected GX (A ∪ B) := by
  have hAB : A ∪ B ⊆ GX.carrier := fun x hx =>
    ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
  apply (th15 hAB).mpr
  intro P Q _ _ hPQ hsep
  have hAsub : A ⊆ P ∪ Q := fun x hx => hPQ ▸ (XBOOLE_0.def3 A B x).mpr (Or.inl hx)
  have hBsub : B ⊆ P ∪ Q := fun x hx => hPQ ▸ (XBOOLE_0.def3 A B x).mpr (Or.inr hx)
  rcases th16 hA hAc hAsub hsep with hAP | hAQ
  · rcases th16 hB hBc hBsub hsep with hBP | hBQ
    · right
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.empty_iff]
      refine ⟨fun hxQ => ?_, False.elim⟩
      have hxAB : x ∈ A ∪ B := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hxQ)
      have hxP : x ∈ P := ((XBOOLE_0.def3 A B x).mp hxAB).elim (hAP x) (hBP x)
      exact misses_iff.mp (th1 (fun z hz => hAB z (hPQ.symm ▸ (XBOOLE_0.def3 P Q z).mpr (Or.inl hz))) hsep) x hxP hxQ
    · exact absurd (th7 hsep hAP hBQ) hnsep
  · rcases th16 hB hBc hBsub hsep with hBP | hBQ
    · exact absurd (areSeparated_symm (th7 hsep hBP hAQ)) hnsep
    · left
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.empty_iff]
      refine ⟨fun hxP => ?_, False.elim⟩
      have hxAB : x ∈ A ∪ B := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hxP)
      have hxQ : x ∈ Q := ((XBOOLE_0.def3 A B x).mp hxAB).elim (hAQ x) (hBQ x)
      exact misses_iff.mp (th1 (fun z hz => hAB z (hPQ.symm ▸ (XBOOLE_0.def3 P Q z).mpr (Or.inl hz))) hsep) x hxP hxQ

/-- Mizar `CONNSP_1:18`: if `C` is connected and `C c= A c= Cl C`, then `A` is connected. -/
theorem th18 {GX : TopStruct.{u}} {C A : TarskiSet.{u}}
    (hC : C ⊆ GX.carrier) (hA : A ⊆ GX.carrier)
    (hCc : isConnected GX C) (hCA : C ⊆ A) (hACl : A ⊆ PRE_TOPC.Cl GX C) :
    isConnected GX A := by
  apply (th15 hA).mpr
  intro P Q _ _ hPQ hsep
  have hCsub : C ⊆ P ∪ Q := fun x hx => hPQ ▸ hCA x hx
  rcases th16 hC hCc hCsub hsep with hCP | hCQ
  · right
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hxQ => ?_, False.elim⟩
    have hxA : x ∈ A := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hxQ)
    have hxClP : x ∈ PRE_TOPC.Cl GX P := PRE_TOPC.th19 hCP x (hACl x hxA)
    exact misses_iff.mp hsep.1 x hxClP hxQ
  · left
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hxP => ?_, False.elim⟩
    have hxA : x ∈ A := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hxP)
    have hxClQ : x ∈ PRE_TOPC.Cl GX Q := PRE_TOPC.th19 hCQ x (hACl x hxA)
    exact misses_iff.mp hsep.2 x hxP hxClQ

/-- Mizar `CONNSP_1:19`: closure of a connected subset is connected. -/
theorem th19 {GX : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ GX.carrier)
    (hAc : isConnected GX A) :
    isConnected GX (PRE_TOPC.Cl GX A) :=
  th18 hA (PRE_TOPC.Cl_isSubset GX A) hAc (PRE_TOPC.th18 hA) (TARSKI.subset_refl _)

/-- Mizar `CONNSP_1:20`: if `GX` and `A` are connected and `[#]GX \ A = B \/ C` with `B, C` separated, then `A \/ B` and `A \/ C` are connected. -/
theorem th20 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {A B C : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier) (hC : C ⊆ GX.carrier)
    (hGXc : isConnectedSpace GX) (hAc : isConnected GX A)
    (hdiff : XBOOLE_0.sdiffSet GX.carrier A = B ∪ C) (hsep : areSeparated GX B C) :
    isConnected GX (A ∪ B) ∧ isConnected GX (A ∪ C) := by
  have hAux : ∀ {B1 C1}, B1 ⊆ GX.carrier → C1 ⊆ GX.carrier →
      XBOOLE_0.sdiffSet GX.carrier A = B1 ∪ C1 → areSeparated GX B1 C1 →
      isConnected GX (A ∪ B1) := by
    intro B1 C1 hB1 hC1 hdiff1 hsep1
    have hAB1 : A ∪ B1 ⊆ GX.carrier := fun x hx =>
      ((XBOOLE_0.def3 A B1 x).mp hx).elim (hA x) (hB1 x)
    apply (th15 hAB1).mpr
    intro P Q hP hQ hPQ hsepPQ
    have hAsub : A ⊆ P ∪ Q := fun x hx => hPQ ▸ (XBOOLE_0.def3 A B1 x).mpr (Or.inl hx)
    rcases th16 hA hAc hAsub hsepPQ with hAP | hAQ
    · have hQB1 : Q ⊆ B1 := by
        intro x hxQ
        have hxAB1 : x ∈ A ∪ B1 := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hxQ)
        rcases (XBOOLE_0.def3 A B1 x).mp hxAB1 with hxA | hxB1
        · exact absurd hxQ (misses_iff.mp (th1 hP hsepPQ) x (hAP x hxA))
        · exact hxB1
      have hsepQC1 : areSeparated GX Q C1 := th7 hsep1 hQB1 (TARSKI.subset_refl C1)
      have hsepQPC1 : areSeparated GX Q (P ∪ C1) := th8 hGX (areSeparated_symm hsepPQ) hsepQC1
      have hpart : GX.carrier = Q ∪ (P ∪ C1) := by
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.def3, XBOOLE_0.def3]
        constructor
        · intro hx
          by_cases hxA : x ∈ A
          · exact Or.inr (Or.inl (hAP x hxA))
          · have hxBC : x ∈ B1 ∪ C1 := hdiff1 ▸ (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hx, hxA⟩
            rcases (XBOOLE_0.def3 B1 C1 x).mp hxBC with hxB1 | hxC1
            · have hxPQ : x ∈ P ∪ Q := hPQ ▸ (XBOOLE_0.def3 A B1 x).mpr (Or.inr hxB1)
              rcases (XBOOLE_0.def3 P Q x).mp hxPQ with hxP | hxQ
              · exact Or.inr (Or.inl hxP)
              · exact Or.inl hxQ
            · exact Or.inr (Or.inr hxC1)
        · rintro (hxQ | hxP | hxC1)
          · exact hQ x hxQ
          · exact hP x hxP
          · exact hC1 x hxC1
      have hPC1 : P ∪ C1 ⊆ GX.carrier := fun x hx =>
        ((XBOOLE_0.def3 P C1 x).mp hx).elim (hP x) (hC1 x)
      rcases hGXc Q (P ∪ C1) hQ hPC1 hpart hsepQPC1 with hQ0 | hPC10
      · exact Or.inr hQ0
      · left
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.empty_iff]
        exact ⟨fun hxP => not_mem_empty x (hPC10 ▸ (XBOOLE_0.def3 P C1 x).mpr (Or.inl hxP)), False.elim⟩
    · have hPB1 : P ⊆ B1 := by
        intro x hxP
        have hxAB1 : x ∈ A ∪ B1 := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hxP)
        rcases (XBOOLE_0.def3 A B1 x).mp hxAB1 with hxA | hxB1
        · exact absurd (hAQ x hxA) (misses_iff.mp (th1 hP hsepPQ) x hxP)
        · exact hxB1
      have hsepPC1 : areSeparated GX P C1 := th7 hsep1 hPB1 (TARSKI.subset_refl C1)
      have hsepPQC1 : areSeparated GX P (Q ∪ C1) := th8 hGX hsepPQ hsepPC1
      have hpart : GX.carrier = P ∪ (Q ∪ C1) := by
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.def3, XBOOLE_0.def3]
        constructor
        · intro hx
          by_cases hxA : x ∈ A
          · exact Or.inr (Or.inl (hAQ x hxA))
          · have hxBC : x ∈ B1 ∪ C1 := hdiff1 ▸ (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hx, hxA⟩
            rcases (XBOOLE_0.def3 B1 C1 x).mp hxBC with hxB1 | hxC1
            · have hxPQ : x ∈ P ∪ Q := hPQ ▸ (XBOOLE_0.def3 A B1 x).mpr (Or.inr hxB1)
              rcases (XBOOLE_0.def3 P Q x).mp hxPQ with hxP | hxQ
              · exact Or.inl hxP
              · exact Or.inr (Or.inl hxQ)
            · exact Or.inr (Or.inr hxC1)
        · rintro (hxP | hxQ | hxC1)
          · exact hP x hxP
          · exact hQ x hxQ
          · exact hC1 x hxC1
      have hQC1 : Q ∪ C1 ⊆ GX.carrier := fun x hx =>
        ((XBOOLE_0.def3 Q C1 x).mp hx).elim (hQ x) (hC1 x)
      rcases hGXc P (Q ∪ C1) hP hQC1 hpart hsepPQC1 with hP0 | hQC10
      · exact Or.inl hP0
      · right
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.empty_iff]
        exact ⟨fun hxQ => not_mem_empty x (hQC10 ▸ (XBOOLE_0.def3 Q C1 x).mpr (Or.inl hxQ)), False.elim⟩
  exact ⟨hAux hB hC hdiff hsep,
         hAux hC hB (hdiff.trans (XBOOLE_0.union_comm B C)) (areSeparated_symm hsep)⟩

/-- Mizar `CONNSP_1:21`: if `[#]GX \ A = B \/ C`, `B, C` separated, and `A` closed, then `A \/ B` and `A \/ C` are closed. -/
theorem th21 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {A B C : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier) (hC : C ⊆ GX.carrier)
    (hdiff : XBOOLE_0.sdiffSet GX.carrier A = B ∪ C) (hsep : areSeparated GX B C)
    (hAcl : PRE_TOPC.isClosed GX A) :
    PRE_TOPC.isClosed GX (A ∪ B) ∧ PRE_TOPC.isClosed GX (A ∪ C) := by
  have hAux : ∀ {B1 C1}, B1 ⊆ GX.carrier → C1 ⊆ GX.carrier →
      XBOOLE_0.sdiffSet GX.carrier A = B1 ∪ C1 → areSeparated GX B1 C1 →
      PRE_TOPC.isClosed GX (A ∪ B1) := by
    intro B1 C1 hB1 _ hdiff1 hsep1
    have hAB1 : A ∪ B1 ⊆ GX.carrier := fun x hx =>
      ((XBOOLE_0.def3 A B1 x).mp hx).elim (hA x) (hB1 x)
    apply (PRE_TOPC.th22 hAB1).2 hGX
    rw [PRE_TOPC.th20 hGX, (PRE_TOPC.th22 hA).1 hAcl]
    apply subset_antisymm _ (fun x hx => by
      rcases (XBOOLE_0.def3 A B1 x).mp hx with h1 | h2
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl h1)
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr (PRE_TOPC.th18 hB1 x h2)))
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hxA | hxClB1
    · exact (XBOOLE_0.def3 A B1 x).mpr (Or.inl hxA)
    · by_cases hxA : x ∈ A
      · exact (XBOOLE_0.def3 A B1 x).mpr (Or.inl hxA)
      · have hxCar : x ∈ GX.carrier := PRE_TOPC.Cl_isSubset GX B1 x hxClB1
        have hxBC : x ∈ B1 ∪ C1 := hdiff1 ▸ (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hxCar, hxA⟩
        rcases (XBOOLE_0.def3 B1 C1 x).mp hxBC with hxB1 | hxC1
        · exact (XBOOLE_0.def3 A B1 x).mpr (Or.inr hxB1)
        · exact absurd hxC1 (misses_iff.mp hsep1.1 x hxClB1)
  exact ⟨hAux hB hC hdiff hsep,
         hAux hC hB (hdiff.trans (XBOOLE_0.union_comm B C)) (areSeparated_symm hsep)⟩

/-- Mizar `CONNSP_1:22`: if `C` is connected, meets `A`, and `C \ A <> {}`, then `C` meets `Fr A`. -/
theorem th22 {GX : TopStruct.{u}} {C A : TarskiSet.{u}}
    (hC : C ⊆ GX.carrier) (hA : A ⊆ GX.carrier)
    (hCc : isConnected GX C) (hmeet : ¬ XBOOLE_0.misses C A)
    (hdiff : XBOOLE_0.sdiffSet C A ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.misses C (TOPS_1.Fr GX A) := by
  intro hdisj
  let P := C ∩ TOPS_1.Int GX A
  let Q := C ∩ TOPS_1.Int GX (PRE_TOPC.compl GX.toOneSorted A)
  have hPsub : P ⊆ GX.carrier := fun x hx => hC x ((XBOOLE_0.def4 _ _ x).mp hx).1
  have hQsub : Q ⊆ GX.carrier := fun x hx => hC x ((XBOOLE_0.def4 _ _ x).mp hx).1
  have hpart : C = P ∪ Q := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def4]
    constructor
    · intro hxC
      have hnxFr : x ∉ TOPS_1.Fr GX A := misses_iff.mp hdisj x hxC
      by_cases hxA : x ∈ A
      · left
        rw [TOPS_1.th40 hA]
        exact ⟨hxC, (XBOOLE_0.sdiffSet_iff A (TOPS_1.Fr GX A) x).mpr ⟨hxA, hnxFr⟩⟩
      · right
        have hxAc : x ∈ PRE_TOPC.compl GX.toOneSorted A :=
          (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hC x hxC, hxA⟩
        have hAcsub : PRE_TOPC.compl GX.toOneSorted A ⊆ GX.carrier :=
          fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
        rw [TOPS_1.th40 hAcsub, ← TOPS_1.th29 hA]
        exact ⟨hxC, (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxAc, hnxFr⟩⟩
    · rintro (⟨hxC, _⟩ | ⟨hxC, _⟩) <;> exact hxC
  have hsep : areSeparated GX P Q := by
    constructor
    · apply misses_iff.mpr; intro x hxClP hxQ
      have hxIntAc : x ∈ TOPS_1.Int GX (PRE_TOPC.compl GX.toOneSorted A) :=
        ((XBOOLE_0.def4 _ _ x).mp hxQ).2
      have hPsubA : P ⊆ A := fun z hz => TOPS_1.th16 hA z ((XBOOLE_0.def4 _ _ z).mp hz).2
      have hxClA : x ∈ PRE_TOPC.Cl GX A := PRE_TOPC.th19 hPsubA x hxClP
      unfold TOPS_1.Int at hxIntAc
      rw [PRE_TOPC.th3 hA] at hxIntAc
      exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp hxIntAc).2 hxClA
    · apply misses_iff.mpr; intro x hxP hxClQ
      have hxIntA : x ∈ TOPS_1.Int GX A := ((XBOOLE_0.def4 _ _ x).mp hxP).2
      have hAcsub : PRE_TOPC.compl GX.toOneSorted A ⊆ GX.carrier :=
        fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
      have hQsubAc : Q ⊆ PRE_TOPC.compl GX.toOneSorted A :=
        fun z hz => TOPS_1.th16 hAcsub z ((XBOOLE_0.def4 _ _ z).mp hz).2
      have hxClAc : x ∈ PRE_TOPC.Cl GX (PRE_TOPC.compl GX.toOneSorted A) :=
        PRE_TOPC.th19 hQsubAc x hxClQ
      exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp hxIntA).2 hxClAc
  rcases (th15 hC).mp hCc P Q hPsub hQsub hpart hsep with hP0 | hQ0
  · apply hmeet
    apply misses_iff.mpr; intro x hxC hxA
    have hnxFr : x ∉ TOPS_1.Fr GX A := misses_iff.mp hdisj x hxC
    have hxIntA : x ∈ TOPS_1.Int GX A := by
      rw [TOPS_1.th40 hA]
      exact (XBOOLE_0.sdiffSet_iff A (TOPS_1.Fr GX A) x).mpr ⟨hxA, hnxFr⟩
    exact not_mem_empty x (hP0 ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxC, hxIntA⟩)
  · rcases nonempty_exists hdiff with ⟨x, hxCA⟩
    have hxCA' := (XBOOLE_0.sdiffSet_iff C A x).mp hxCA
    have hnxFr : x ∉ TOPS_1.Fr GX A := misses_iff.mp hdisj x hxCA'.1
    have hxAc : x ∈ PRE_TOPC.compl GX.toOneSorted A :=
      (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hC x hxCA'.1, hxCA'.2⟩
    have hAcsub : PRE_TOPC.compl GX.toOneSorted A ⊆ GX.carrier :=
      fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1
    have hxIntAc : x ∈ TOPS_1.Int GX (PRE_TOPC.compl GX.toOneSorted A) := by
      rw [TOPS_1.th40 hAcsub, ← TOPS_1.th29 hA]
      exact (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxAc, hnxFr⟩
    exact not_mem_empty x (hQ0 ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxCA'.1, hxIntAc⟩)

/-- Mizar `CONNSP_1:23`: connectedness of a subset is absolute between a subspace and the ambient space. -/
theorem th23 {GX X9 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X9 GX)
    {A : TarskiSet.{u}} (hA : A ⊆ X9.carrier) :
    isConnected GX A ↔ isConnected X9 A := by
  have hAGX : A ⊆ GX.carrier := PRE_TOPC.th11 hsub hA
  rw [th15 hAGX, th15 hA]
  constructor
  · intro hall P Q hPX hQX hPQ hsep
    exact hall P Q (PRE_TOPC.th11 hsub hPX) (PRE_TOPC.th11 hsub hQX) hPQ (th5 hsub hPX hQX hsep)
  · intro hall P Q _ _ hPQ hsep
    have hPX : P ⊆ X9.carrier := fun x hx => hA x (hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hx))
    have hQX : Q ⊆ X9.carrier := fun x hx => hA x (hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hx))
    exact hall P Q hPX hQX hPQ (th6 hsub hPX hQX hsep)

/-- Mizar `CONNSP_1:24`: if `A, B` are closed and both `A \/ B` and `A /\ B` are connected, then `A` and `B` are connected. -/
theorem th24 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {A B : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier)
    (hAcl : PRE_TOPC.isClosed GX A) (hBcl : PRE_TOPC.isClosed GX B)
    (hUc : isConnected GX (A ∪ B)) (hIc : isConnected GX (A ∩ B)) :
    isConnected GX A ∧ isConnected GX B := by
  have hAux : ∀ {A1 B1}, A1 ⊆ GX.carrier → B1 ⊆ GX.carrier →
      PRE_TOPC.isClosed GX A1 → PRE_TOPC.isClosed GX B1 →
      isConnected GX (A1 ∪ B1) → isConnected GX (A1 ∩ B1) →
      isConnected GX A1 := by
    intro A1 B1 hA1 hB1 hA1cl hB1cl hU1c hI1c
    have hU1sub : A1 ∪ B1 ⊆ GX.carrier := fun x hx =>
      ((XBOOLE_0.def3 A1 B1 x).mp hx).elim (hA1 x) (hB1 x)
    have hI1sub : A1 ∩ B1 ⊆ GX.carrier := fun x hx =>
      hA1 x ((XBOOLE_0.def4 A1 B1 x).mp hx).1
    apply (th15 hA1).mpr
    intro P Q hP hQ hPQ hsep
    have hIsub : A1 ∩ B1 ⊆ P ∪ Q := fun x hx => hPQ ▸ ((XBOOLE_0.def4 A1 B1 x).mp hx).1
    rcases th16 hI1sub hI1c hIsub hsep with hIP | hIQ
    · have hsepQB1 : areSeparated GX Q B1 := by
        constructor
        · apply misses_iff.mpr; intro x hxClQ hxB1
          have hxA1 : x ∈ A1 := TOPS_1.th5 hA1 hA1cl (fun z hz => hPQ.symm ▸ (XBOOLE_0.def3 P Q z).mpr (Or.inr hz)) x hxClQ
          have hxP : x ∈ P := hIP x ((XBOOLE_0.def4 A1 B1 x).mpr ⟨hxA1, hxB1⟩)
          exact misses_iff.mp hsep.2 x hxP hxClQ
        · apply misses_iff.mpr; intro x hxQ hxClB1
          have hxB1 : x ∈ B1 := ((PRE_TOPC.th22 hB1).1 hB1cl) ▸ hxClB1
          have hxA1 : x ∈ A1 := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hxQ)
          have hxP : x ∈ P := hIP x ((XBOOLE_0.def4 A1 B1 x).mpr ⟨hxA1, hxB1⟩)
          exact misses_iff.mp (th1 hP hsep) x hxP hxQ
      have hsepQPB1 : areSeparated GX Q (P ∪ B1) := th8 hGX (areSeparated_symm hsep) hsepQB1
      have hpartU : A1 ∪ B1 = Q ∪ (P ∪ B1) := by
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.def3, hPQ, XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3]
        exact ⟨fun h => h.elim (fun h1 => h1.elim (fun hp => Or.inr (Or.inl hp)) Or.inl) (fun hb => Or.inr (Or.inr hb)),
               fun h => h.elim (fun hq => Or.inl (Or.inr hq)) (fun h1 => h1.elim (fun hp => Or.inl (Or.inl hp)) Or.inr)⟩
      have hPB1 : P ∪ B1 ⊆ GX.carrier := fun x hx =>
        ((XBOOLE_0.def3 P B1 x).mp hx).elim (hP x) (hB1 x)
      rcases (th15 hU1sub).mp hU1c Q (P ∪ B1) hQ hPB1 hpartU hsepQPB1 with hQ0 | hPB10
      · exact Or.inr hQ0
      · left
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.empty_iff]
        exact ⟨fun hxP => not_mem_empty x (hPB10 ▸ (XBOOLE_0.def3 P B1 x).mpr (Or.inl hxP)), False.elim⟩
    · have hsepPB1 : areSeparated GX P B1 := by
        constructor
        · apply misses_iff.mpr; intro x hxClP hxB1
          have hxA1 : x ∈ A1 := TOPS_1.th5 hA1 hA1cl (fun z hz => hPQ.symm ▸ (XBOOLE_0.def3 P Q z).mpr (Or.inl hz)) x hxClP
          have hxQ : x ∈ Q := hIQ x ((XBOOLE_0.def4 A1 B1 x).mpr ⟨hxA1, hxB1⟩)
          exact misses_iff.mp hsep.1 x hxClP hxQ
        · apply misses_iff.mpr; intro x hxP hxClB1
          have hxB1 : x ∈ B1 := ((PRE_TOPC.th22 hB1).1 hB1cl) ▸ hxClB1
          have hxA1 : x ∈ A1 := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hxP)
          have hxQ : x ∈ Q := hIQ x ((XBOOLE_0.def4 A1 B1 x).mpr ⟨hxA1, hxB1⟩)
          exact misses_iff.mp (th1 hP hsep) x hxP hxQ
      have hsepPQB1 : areSeparated GX P (Q ∪ B1) := th8 hGX hsep hsepPB1
      have hpartU : A1 ∪ B1 = P ∪ (Q ∪ B1) := by
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.def3, hPQ, XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun hq => Or.inr (Or.inl hq))) (fun hb => Or.inr (Or.inr hb)),
               fun h => h.elim (fun hp => Or.inl (Or.inl hp)) (fun h1 => h1.elim (fun hq => Or.inl (Or.inr hq)) Or.inr)⟩
      have hQB1 : Q ∪ B1 ⊆ GX.carrier := fun x hx =>
        ((XBOOLE_0.def3 Q B1 x).mp hx).elim (hQ x) (hB1 x)
      rcases (th15 hU1sub).mp hU1c P (Q ∪ B1) hP hQB1 hpartU hsepPQB1 with hP0 | hQB10
      · exact Or.inl hP0
      · right
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.empty_iff]
        exact ⟨fun hxQ => not_mem_empty x (hQB10 ▸ (XBOOLE_0.def3 Q B1 x).mpr (Or.inl hxQ)), False.elim⟩
  exact ⟨hAux hA hB hAcl hBcl hUc hIc,
         hAux hB hA hBcl hAcl (XBOOLE_0.union_comm A B ▸ hUc) (XBOOLE_0.inter_comm A B ▸ hIc)⟩

/-- Mizar `CONNSP_1:25`: union of a family of connected subsets having one member non-separated from all others is connected. -/
theorem th25 {GX : TopStruct.{u}} {F : TarskiSet.{u}}
    (hFfam : STRUCT_0.isSubsetFamily F GX.toOneSorted)
    (hFconn : ∀ A, A ∈ F → isConnected GX A)
    (hHub : ∃ A, A ≠ (∅ : TarskiSet.{u}) ∧ A ∈ F ∧
      ∀ B, B ∈ F → B ≠ A → ¬ areSeparated GX A B) :
    isConnected GX (TARSKI.union F) := by
  have hUsub : TARSKI.union F ⊆ GX.carrier := by
    intro x hx
    rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
    exact ((ZFMISC_1.def1 GX.carrier A).mp (hFfam A hAF)) x hxA
  apply (th15 hUsub).mpr
  intro P Q hP hQ hPQ hsep
  rcases hHub with ⟨A0, hA0ne, hA0F, hA0hub⟩
  have hA0sub : A0 ⊆ GX.carrier := (ZFMISC_1.def1 GX.carrier A0).mp (hFfam A0 hA0F)
  have hA0PQ : A0 ⊆ P ∪ Q := fun x hx => hPQ ▸ (TARSKI.def4 F x).mpr ⟨A0, hx, hA0F⟩
  rcases th16 hA0sub (hFconn A0 hA0F) hA0PQ hsep with hA0P | hA0Q
  · right
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hxQ => ?_, False.elim⟩
    have hxU : x ∈ TARSKI.union F := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inr hxQ)
    rcases (TARSKI.def4 F x).mp hxU with ⟨B, hxB, hBF⟩
    have hBsub : B ⊆ GX.carrier := (ZFMISC_1.def1 GX.carrier B).mp (hFfam B hBF)
    have hBPQ : B ⊆ P ∪ Q := fun z hz => hPQ ▸ (TARSKI.def4 F z).mpr ⟨B, hz, hBF⟩
    rcases th16 hBsub (hFconn B hBF) hBPQ hsep with hBP | hBQ
    · exact misses_iff.mp (th1 hP hsep) x (hBP x hxB) hxQ
    · by_cases hBA : B = A0
      · exact misses_iff.mp (th1 hP hsep) x (hA0P x (hBA ▸ hxB)) hxQ
      · exact hA0hub B hBF hBA (th7 hsep hA0P hBQ)
  · left
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hxP => ?_, False.elim⟩
    have hxU : x ∈ TARSKI.union F := hPQ.symm ▸ (XBOOLE_0.def3 P Q x).mpr (Or.inl hxP)
    rcases (TARSKI.def4 F x).mp hxU with ⟨B, hxB, hBF⟩
    have hBsub : B ⊆ GX.carrier := (ZFMISC_1.def1 GX.carrier B).mp (hFfam B hBF)
    have hBPQ : B ⊆ P ∪ Q := fun z hz => hPQ ▸ (TARSKI.def4 F z).mpr ⟨B, hz, hBF⟩
    rcases th16 hBsub (hFconn B hBF) hBPQ hsep with hBP | hBQ
    · by_cases hBA : B = A0
      · exact misses_iff.mp (th1 hP hsep) x hxP (hA0Q x (hBA ▸ hxB))
      · exact hA0hub B hBF hBA (areSeparated_symm (th7 hsep hBP hA0Q))
    · exact misses_iff.mp (th1 hP hsep) x hxP (hBQ x hxB)

/-- Mizar `CONNSP_1:26`: union of a family of connected subsets with nonempty intersection is connected. -/
theorem th26 {GX : TopStruct.{u}} {F : TarskiSet.{u}}
    (hFfam : STRUCT_0.isSubsetFamily F GX.toOneSorted)
    (hFconn : ∀ A, A ∈ F → isConnected GX A)
    (hmeet : SETFAM_1.meet F ≠ (∅ : TarskiSet.{u})) :
    isConnected GX (TARSKI.union F) := by
  have hFne : F ≠ (∅ : TarskiSet.{u}) := by
    intro hF0
    rw [hF0, SETFAM_1.def1_empty] at hmeet
    exact hmeet rfl
  rcases nonempty_exists hmeet with ⟨x0, hx0⟩
  rcases nonempty_exists hFne with ⟨A0, hA0F⟩
  have hx0A0 : x0 ∈ A0 := (SETFAM_1.def1 hFne).mp hx0 A0 hA0F
  have hA0ne : A0 ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty x0 (h ▸ hx0A0)
  have hA0sub : A0 ⊆ GX.carrier := (ZFMISC_1.def1 GX.carrier A0).mp (hFfam A0 hA0F)
  apply th25 hFfam hFconn
  refine ⟨A0, hA0ne, hA0F, fun B hBF _ hsep => ?_⟩
  have hx0B : x0 ∈ B := (SETFAM_1.def1 hFne).mp hx0 B hBF
  exact misses_iff.mp (th1 hA0sub hsep) x0 hx0A0 hx0B

/-- Mizar `CONNSP_1:27`: `[#]GX is connected iff GX is connected`. -/
theorem th27 {GX : TopStruct.{u}} :
    isConnected GX GX.carrier ↔ isConnectedSpace GX := by
  have heq : PRE_TOPC.restrictTop GX GX.carrier = GX :=
    (PRE_TOPC.restrictTop_unique (PRE_TOPC.self_isSubSpace GX) rfl).symm
  unfold isConnected
  rw [heq]

-- ============================================================================
-- Joined Points (Def4, Th28–Th31)
-- ============================================================================

/-- Mizar `CONNSP_1:def 4`: `x, y are_joined` iff there is a connected subset containing both. -/
def areJoined (GX : TopStruct.{u}) (x y : TarskiSet.{u}) : Prop :=
  ∃ C, C ⊆ GX.carrier ∧ isConnected GX C ∧ x ∈ C ∧ y ∈ C

/-- Helper: every singleton `{x}` in a TopStruct is connected. -/
theorem singleton_isConnected {GX : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ GX.carrier) :
    isConnected GX (TARSKI.singleton x) := by
  have hsub : TARSKI.singleton x ⊆ GX.carrier := fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
  apply (th15 hsub).mpr
  intro P Q hP _ hPQ hsep
  have hxPQ : x ∈ P ∪ Q := hPQ ▸ (TARSKI.def1 x x).mpr rfl
  rcases (XBOOLE_0.def3 P Q x).mp hxPQ with hxP | hxQ
  · right
    apply TARSKI.extensionality; intro z
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hzQ => ?_, False.elim⟩
    have hzS : z ∈ TARSKI.singleton x := hPQ.symm ▸ (XBOOLE_0.def3 P Q z).mpr (Or.inr hzQ)
    rw [(TARSKI.def1 x z).mp hzS] at hzQ
    exact misses_iff.mp (th1 hP hsep) x hxP hzQ
  · left
    apply TARSKI.extensionality; intro z
    rw [XBOOLE_0.empty_iff]
    refine ⟨fun hzP => ?_, False.elim⟩
    have hzS : z ∈ TARSKI.singleton x := hPQ.symm ▸ (XBOOLE_0.def3 P Q z).mpr (Or.inl hzP)
    rw [(TARSKI.def1 x z).mp hzS] at hzP
    exact misses_iff.mp (th1 hP hsep) x hzP hxQ

/-- Mizar `CONNSP_1:28`: if one point is joined to every point, then `GX` is connected. -/
theorem th28 {GX : TopStruct.{u}}
    (hex : ∃ x, x ∈ GX.carrier ∧ ∀ y, y ∈ GX.carrier → areJoined GX x y) :
    isConnectedSpace GX := by
  rcases hex with ⟨x0, hx0, hjoin⟩
  let F := AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun C => isConnected GX C ∧ x0 ∈ C)
  have hFfam : STRUCT_0.isSubsetFamily F GX.toOneSorted :=
    fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).1
  have hFconn : ∀ C, C ∈ F → isConnected GX C :=
    fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).2.1
  have hFne : F ≠ (∅ : TarskiSet.{u}) := by
    have hS : TARSKI.singleton x0 ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.def1 GX.carrier _).mpr (fun z hz => ((TARSKI.def1 x0 z).mp hz).symm ▸ hx0),
         singleton_isConnected hx0, (TARSKI.def1 x0 x0).mpr rfl⟩
    exact fun h => not_mem_empty _ (h ▸ hS)
  have hmeet : SETFAM_1.meet F ≠ (∅ : TarskiSet.{u}) := by
    have hx0m : x0 ∈ SETFAM_1.meet F :=
      (SETFAM_1.def1 hFne).mpr fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).2.2
    exact fun h => not_mem_empty x0 (h ▸ hx0m)
  have hUeq : TARSKI.union F = GX.carrier := by
    apply subset_antisymm
    · intro z hz
      rcases (TARSKI.def4 F z).mp hz with ⟨C, hzC, hCF⟩
      exact ((ZFMISC_1.def1 GX.carrier C).mp (hFfam C hCF)) z hzC
    · intro y hy
      rcases hjoin y hy with ⟨C, hCsub, hCconn, hx0C, hyC⟩
      have hCF : C ∈ F :=
        (AXIOMS.sep_iff _ _ C).mpr ⟨(ZFMISC_1.def1 GX.carrier C).mpr hCsub, hCconn, hx0C⟩
      exact (TARSKI.def4 F y).mpr ⟨C, hyC, hCF⟩
  rw [← th27, ← hUeq]
  exact th26 hFfam hFconn hmeet

/-- Mizar `CONNSP_1:29`: `(ex x, forall y, x, y are_joined) iff (forall x y, x, y are_joined)` (for nonempty `GX`). -/
theorem th29 {GX : TopStruct.{u}} (hne : GX.carrier ≠ (∅ : TarskiSet.{u})) :
    (∃ x, x ∈ GX.carrier ∧ ∀ y, y ∈ GX.carrier → areJoined GX x y) ↔
    (∀ x y, x ∈ GX.carrier → y ∈ GX.carrier → areJoined GX x y) := by
  constructor
  · intro hex x y hx hy
    have hconn : isConnected GX GX.carrier := th27.mpr (th28 hex)
    exact ⟨GX.carrier, TARSKI.subset_refl _, hconn, hx, hy⟩
  · intro hall
    rcases nonempty_exists hne with ⟨x0, hx0⟩
    exact ⟨x0, hx0, fun y hy => hall x0 y hx0 hy⟩

/-- Mizar `CONNSP_1:30`: if every two points are joined (in a nonempty space), `GX` is connected. -/
theorem th30 {GX : TopStruct.{u}} (hne : GX.carrier ≠ (∅ : TarskiSet.{u}))
    (hall : ∀ x y, x ∈ GX.carrier → y ∈ GX.carrier → areJoined GX x y) :
    isConnectedSpace GX :=
  th28 ((th29 hne).mpr hall)

/-- Mizar `CONNSP_1:31`: family of connected subsets containing `x` is nonempty. -/
theorem th31 {GX : TopStruct.{u}} {x F : TarskiSet.{u}} (hx : x ∈ GX.carrier)
    (hF : ∀ A, A ⊆ GX.carrier → (A ∈ F ↔ isConnected GX A ∧ x ∈ A)) :
    F ≠ (∅ : TarskiSet.{u}) := by
  have hSsub : TARSKI.singleton x ⊆ GX.carrier :=
    fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
  have hSF : TARSKI.singleton x ∈ F :=
    (hF _ hSsub).mpr ⟨singleton_isConnected hx, (TARSKI.def1 x x).mpr rfl⟩
  exact fun h => not_mem_empty _ (h ▸ hSF)

-- ============================================================================
-- Connected Components (Def5–Def7, Th32–Th46)
-- ============================================================================

/-- Mizar `CONNSP_1:def 5`: `A is a_component` (maximal connected subset). -/
def isComponent (GX : TopStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  isConnected GX A ∧ ∀ B, B ⊆ GX.carrier → isConnected GX B → A ⊆ B → A = B

/-- Mizar `CONNSP_1:32`: every component of a nonempty space is nonempty. -/
theorem th32 {GX : TopStruct.{u}} (hne : GX.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hcomp : isComponent GX A) :
    A ≠ (∅ : TarskiSet.{u}) := by
  intro hA0
  rcases nonempty_exists hne with ⟨x, hx⟩
  have hSsub : TARSKI.singleton x ⊆ GX.carrier :=
    fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
  have heq := hcomp.2 (TARSKI.singleton x) hSsub (singleton_isConnected hx)
    (hA0.symm ▸ XBOOLE_1.th2 (X := TARSKI.singleton x))
  exact not_mem_empty x ((hA0.symm.trans heq) ▸ (TARSKI.def1 x x).mpr rfl)

/-- Mizar `CONNSP_1:33`: every component is closed. -/
theorem th33 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX)
    {A : TarskiSet.{u}} (hA : A ⊆ GX.carrier) (hcomp : isComponent GX A) :
    PRE_TOPC.isClosed GX A := by
  apply (PRE_TOPC.th22 hA).2 hGX
  exact (hcomp.2 (PRE_TOPC.Cl GX A) (PRE_TOPC.Cl_isSubset GX A) (th19 hA hcomp.1) (PRE_TOPC.th18 hA)).symm

/-- Mizar `CONNSP_1:34`: two distinct components are separated. -/
theorem th34 {GX : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier)
    (hAc : isComponent GX A) (hBc : isComponent GX B) :
    A = B ∨ areSeparated GX A B := by
  by_cases hsep : areSeparated GX A B
  · exact Or.inr hsep
  · left
    have hABc : isConnected GX (A ∪ B) := th17 hA hB hAc.1 hBc.1 hsep
    have hABsub : A ∪ B ⊆ GX.carrier := fun x hx =>
      ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
    have h1 : A = A ∪ B := hAc.2 (A ∪ B) hABsub hABc (fun x hx => (XBOOLE_0.def3 A B x).mpr (Or.inl hx))
    have h2 : B = A ∪ B := hBc.2 (A ∪ B) hABsub hABc (fun x hx => (XBOOLE_0.def3 A B x).mpr (Or.inr hx))
    exact h1.trans h2.symm

/-- Mizar `CONNSP_1:35`: two distinct components are disjoint. -/
theorem th35 {GX : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hB : B ⊆ GX.carrier)
    (hAc : isComponent GX A) (hBc : isComponent GX B) :
    A = B ∨ XBOOLE_0.misses A B :=
  (th34 hA hB hAc hBc).imp id (th1 hA)

/-- Mizar `CONNSP_1:36`: a connected subset either misses a component or is contained in it. -/
theorem th36 {GX : TopStruct.{u}} {C S : TarskiSet.{u}}
    (hC : C ⊆ GX.carrier) (hS : S ⊆ GX.carrier)
    (hCc : isConnected GX C) (hSc : isComponent GX S) :
    XBOOLE_0.misses C S ∨ C ⊆ S := by
  by_cases hdisj : XBOOLE_0.misses C S
  · exact Or.inl hdisj
  · right
    have hnsep : ¬ areSeparated GX C S := fun h => hdisj (th1 hC h)
    have hCSsub : C ∪ S ⊆ GX.carrier := fun x hx =>
      ((XBOOLE_0.def3 C S x).mp hx).elim (hC x) (hS x)
    have hCS : S = C ∪ S :=
      hSc.2 (C ∪ S) hCSsub (th17 hC hS hCc hSc.1 hnsep)
        (fun x hx => (XBOOLE_0.def3 C S x).mpr (Or.inr hx))
    exact fun x hx => hCS.symm ▸ (XBOOLE_0.def3 C S x).mpr (Or.inl hx)

/-- Mizar `CONNSP_1:def 6`: `B is_a_component_of A` iff `B` is a component of `GX|A`. -/
def isComponentOf (GX : TopStruct.{u}) (A B : TarskiSet.{u}) : Prop :=
  B ⊆ A ∧ isComponent (PRE_TOPC.restrictTop GX A) B

/-- Mizar `CONNSP_1:37`: if `GX` and `A` are connected and `C` is a component of `[#]GX \ A`, then `[#]GX \ C` is connected. -/
theorem th37 {GX : TopStruct.{u}} (hGX : PRE_TOPC.isTopSpace GX) {A C : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hGXc : isConnectedSpace GX) (hAc : isConnected GX A)
    (hCcomp : isComponentOf GX (XBOOLE_0.sdiffSet GX.carrier A) C) :
    isConnected GX (XBOOLE_0.sdiffSet GX.carrier C) := by
  have hDiffSub : XBOOLE_0.sdiffSet GX.carrier A ⊆ GX.carrier :=
    fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  have hCsubGX : C ⊆ GX.carrier := fun x hx => hDiffSub x (hCcomp.1 x hx)
  have hCompCsub : XBOOLE_0.sdiffSet GX.carrier C ⊆ GX.carrier :=
    fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  have hSub := PRE_TOPC.restrictTop_isSubSpace hDiffSub
  apply (th15 hCompCsub).mpr
  intro P Q hP hQ hPQ hsep
  have hAsubCompC : A ⊆ XBOOLE_0.sdiffSet GX.carrier C := by
    intro x hxA
    refine (XBOOLE_0.sdiffSet_iff GX.carrier C x).mpr ⟨hA x hxA, fun hxC => ?_⟩
    exact ((XBOOLE_0.sdiffSet_iff GX.carrier A x).mp (hCcomp.1 x hxC)).2 hxA
  have hAPQ : A ⊆ P ∪ Q := fun x hx => hPQ ▸ hAsubCompC x hx
  have hAux : ∀ {P1 Q1}, P1 ⊆ GX.carrier → Q1 ⊆ GX.carrier →
      XBOOLE_0.sdiffSet GX.carrier C = P1 ∪ Q1 → areSeparated GX P1 Q1 → A ⊆ P1 →
      Q1 = (∅ : TarskiSet.{u}) := by
    intro P1 Q1 hP1 hQ1 hPQ1 hsep1 hAP1
    have hQ1Diff : Q1 ⊆ XBOOLE_0.sdiffSet GX.carrier A := by
      intro x hxQ1
      have hxCC : x ∈ XBOOLE_0.sdiffSet GX.carrier C :=
        hPQ1.symm ▸ (XBOOLE_0.def3 P1 Q1 x).mpr (Or.inr hxQ1)
      refine (XBOOLE_0.sdiffSet_iff GX.carrier A x).mpr ⟨hQ1 x hxQ1, fun hxA => ?_⟩
      exact misses_iff.mp (th1 hP1 hsep1) x (hAP1 x hxA) hxQ1
    have hCdisjQ1 : XBOOLE_0.misses C Q1 := by
      apply misses_iff.mpr; intro x hxC hxQ1
      have hxCC : x ∈ XBOOLE_0.sdiffSet GX.carrier C :=
        hPQ1.symm ▸ (XBOOLE_0.def3 P1 Q1 x).mpr (Or.inr hxQ1)
      exact ((XBOOLE_0.sdiffSet_iff GX.carrier C x).mp hxCC).2 hxC
    by_cases hQ10 : Q1 = (∅ : TarskiSet.{u})
    · exact hQ10
    · exfalso
      have hCQ1sub : C ∪ Q1 ⊆ XBOOLE_0.sdiffSet GX.carrier A := fun x hx =>
        ((XBOOLE_0.def3 C Q1 x).mp hx).elim (hCcomp.1 x) (hQ1Diff x)
      have hCQ1neC : C ≠ C ∪ Q1 := by
        intro heq
        rcases nonempty_exists hQ10 with ⟨x, hxQ1⟩
        exact misses_iff.mp hCdisjQ1 x (heq.symm ▸ (XBOOLE_0.def3 C Q1 x).mpr (Or.inr hxQ1)) hxQ1
      -- Show C ∪ Q1 is connected in GX|(GX  A), contradicting maximality of C!
      have hCconnGX : isConnected GX C := (th23 hSub hCcomp.1).mpr hCcomp.2.1
      have hDiffC : XBOOLE_0.sdiffSet GX.carrier C = P1 ∪ Q1 := hPQ1
      have hCQ1connGX : isConnected GX (C ∪ Q1) :=
        (th20 hGX hCsubGX hP1 hQ1 hGXc hCconnGX hDiffC hsep1).2
      have hCQ1connSub : isConnected (PRE_TOPC.restrictTop GX (XBOOLE_0.sdiffSet GX.carrier A)) (C ∪ Q1) :=
        (th23 hSub hCQ1sub).mp hCQ1connGX
      exact hCQ1neC (hCcomp.2.2 (C ∪ Q1) hCQ1sub hCQ1connSub
        (fun x hx => (XBOOLE_0.def3 C Q1 x).mpr (Or.inl hx)))
  rcases th16 hA hAc hAPQ hsep with hAP | hAQ
  · exact Or.inr (hAux hP hQ hPQ hsep hAP)
  · exact Or.inl (hAux hQ hP (hPQ.trans (XBOOLE_0.union_comm P Q)) (areSeparated_symm hsep) hAQ)

/-- Mizar `CONNSP_1:def 7`: `Component_of x`, the union of all connected subsets containing `x`. -/
noncomputable def ComponentOf (GX : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun A => isConnected GX A ∧ x ∈ A))

theorem ComponentOf_isSubset (GX : TopStruct.{u}) (x : TarskiSet.{u}) :
    ComponentOf GX x ⊆ GX.carrier := by
  intro z hz
  rcases (TARSKI.def4 _ z).mp hz with ⟨A, hzA, hAF⟩
  exact ((ZFMISC_1.def1 GX.carrier A).mp ((AXIOMS.sep_iff _ _ A).mp hAF).1) z hzA

theorem ComponentOf_isConnected {GX : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ GX.carrier) :
    isConnected GX (ComponentOf GX x) := by
  let F := AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun A => isConnected GX A ∧ x ∈ A)
  have hFfam : STRUCT_0.isSubsetFamily F GX.toOneSorted :=
    fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1
  have hFconn : ∀ A, A ∈ F → isConnected GX A :=
    fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).2.1
  have hFne : F ≠ (∅ : TarskiSet.{u}) :=
    th31 hx (fun A hA => by
      change A ∈ AXIOMS.sep (ZFMISC_1.bool GX.carrier) _ ↔ _
      rw [AXIOMS.sep_iff]
      exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 GX.carrier A).mpr hA, h⟩⟩)
  have hmeet : SETFAM_1.meet F ≠ (∅ : TarskiSet.{u}) := by
    have hxm : x ∈ SETFAM_1.meet F :=
      (SETFAM_1.def1 hFne).mpr fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).2.2
    exact fun h => not_mem_empty x (h ▸ hxm)
  exact th26 hFfam hFconn hmeet

/-- Mizar `CONNSP_1:38`: `x in Component_of x`. -/
theorem th38 {GX : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ GX.carrier) :
    x ∈ ComponentOf GX x := by
  have hSsub : TARSKI.singleton x ⊆ GX.carrier :=
    fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
  have hSF : TARSKI.singleton x ∈
      AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun A => isConnected GX A ∧ x ∈ A) :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 GX.carrier _).mpr hSsub, singleton_isConnected hx, (TARSKI.def1 x x).mpr rfl⟩
  exact (TARSKI.def4 _ x).mpr ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl, hSF⟩

/-- Mizar `CONNSP_1:39`: `Component_of x` is maximal connected. -/
theorem th39 {GX : TopStruct.{u}} {x C : TarskiSet.{u}} (hx : x ∈ GX.carrier)
    (hC : C ⊆ GX.carrier) (hCc : isConnected GX C) (hsub : ComponentOf GX x ⊆ C) :
    C = ComponentOf GX x := by
  apply subset_antisymm _ hsub
  have hxC : x ∈ C := hsub x (th38 hx)
  have hCF : C ∈ AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun A => isConnected GX A ∧ x ∈ A) :=
    (AXIOMS.sep_iff _ _ C).mpr ⟨(ZFMISC_1.def1 GX.carrier C).mpr hC, hCc, hxC⟩
  exact fun z hz => (TARSKI.def4 _ z).mpr ⟨C, hz, hCF⟩

theorem ComponentOf_isComponent {GX : TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ GX.carrier) :
    isComponent GX (ComponentOf GX x) :=
  ⟨ComponentOf_isConnected hx, fun _ hB hBc hsub => (th39 hx hB hBc hsub).symm⟩

/-- Mizar `CONNSP_1:40`: in a nonempty space, `A is a_component iff ex x, A = Component_of x`. -/
theorem th40 {GX : TopStruct.{u}} (hne : GX.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hA : A ⊆ GX.carrier) :
    isComponent GX A ↔ ∃ x, x ∈ GX.carrier ∧ A = ComponentOf GX x := by
  constructor
  · intro hAc
    rcases nonempty_exists (th32 hne hAc) with ⟨x, hxA⟩
    have hx : x ∈ GX.carrier := hA x hxA
    have hAF : A ∈ AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun B => isConnected GX B ∧ x ∈ B) :=
      (AXIOMS.sep_iff _ _ A).mpr ⟨(ZFMISC_1.def1 GX.carrier A).mpr hA, hAc.1, hxA⟩
    have hAComp : A ⊆ ComponentOf GX x := fun z hz => (TARSKI.def4 _ z).mpr ⟨A, hz, hAF⟩
    exact ⟨x, hx, hAc.2 (ComponentOf GX x) (ComponentOf_isSubset GX x) (ComponentOf_isConnected hx) hAComp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ComponentOf_isComponent hx

/-- Mizar `CONNSP_1:41`: `A is a_component & x in A -> A = Component_of x`. -/
theorem th41 {GX : TopStruct.{u}} {A x : TarskiSet.{u}}
    (hA : A ⊆ GX.carrier) (hAc : isComponent GX A) (hxA : x ∈ A) :
    A = ComponentOf GX x := by
  have hx : x ∈ GX.carrier := hA x hxA
  have hAF : A ∈ AXIOMS.sep (ZFMISC_1.bool GX.carrier) (fun B => isConnected GX B ∧ x ∈ B) :=
    (AXIOMS.sep_iff _ _ A).mpr ⟨(ZFMISC_1.def1 GX.carrier A).mpr hA, hAc.1, hxA⟩
  have hAComp : A ⊆ ComponentOf GX x := fun z hz => (TARSKI.def4 _ z).mpr ⟨A, hz, hAF⟩
  exact hAc.2 (ComponentOf GX x) (ComponentOf_isSubset GX x) (ComponentOf_isConnected hx) hAComp

/-- Mizar `CONNSP_1:42`: `p in Component_of x -> Component_of p = Component_of x`. -/
theorem th42 {GX : TopStruct.{u}} {x p : TarskiSet.{u}}
    (hx : x ∈ GX.carrier) (hp : p ∈ ComponentOf GX x) :
    ComponentOf GX p = ComponentOf GX x :=
  (th41 (ComponentOf_isSubset GX x) (ComponentOf_isComponent hx) hp).symm

/-- Mizar `CONNSP_1:43`: the family of all components of `GX` is a cover of `GX`. -/
theorem th43 {GX : TopStruct.{u}} {F : TarskiSet.{u}}
    (hF : ∀ A, A ⊆ GX.carrier → (A ∈ F ↔ isComponent GX A)) :
    GX.carrier ⊆ TARSKI.union F := by
  intro x hx
  have hCF : ComponentOf GX x ∈ F :=
    (hF _ (ComponentOf_isSubset GX x)).mpr (ComponentOf_isComponent hx)
  exact (TARSKI.def4 F x).mpr ⟨ComponentOf GX x, th38 hx, hCF⟩

/-- Mizar `CONNSP_1:44`: connectedness is invariant under `TopStruct` equality. -/
theorem th44 {T S : TopStruct.{u}} (hTS : T = S) {X : TarskiSet.{u}} :
    isConnected T X ↔ isConnected S X := by
  subst hTS; exact Iff.rfl

/-- Mizar `CONNSP_1:45`: `isComponent` is invariant under `TopStruct` equality. -/
theorem th45 {T S : TopStruct.{u}} (hTS : T = S) {X : TarskiSet.{u}} :
    isComponent T X ↔ isComponent S X := by
  subst hTS; exact Iff.rfl

/-- Mizar `CONNSP_1:46`: a connected subset `P` of `G` contained in `A` is connected in `G|A`. -/
theorem th46 {G : TopStruct.{u}} {A P : TarskiSet.{u}}
    (hA : A ⊆ G.carrier) (hPA : P ⊆ A) (hPc : isConnected G P) :
    isConnected (PRE_TOPC.restrictTop G A) P :=
  (th23 (PRE_TOPC.restrictTop_isSubSpace hA) hPA).mp hPc

end CONNSP_1
