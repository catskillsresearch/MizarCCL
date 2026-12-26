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
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.CONNSP_1
public import MizarCCL.BORSUK_1

/-!
# TSEP_1 — On the Weakly Separated Subspaces of Topological Spaces

1–1 translation of Mizar's `TSEP_1` (`vendor/mml/tsep_1.miz`,
*On the Weakly Separated Subspaces of Topological Spaces*, by Zbigniew Karno, 1991).

Covers:
1. Subspaces of topological spaces (`Def1`: `isOpenSubSpace`, registrations, `th1`–`th20`, `th93`).
2. Operations on subspaces (`Def2`–`Def4`: `subspaceUnion`, `missesSubSpace`/`meetsSubSpace`, `subspaceMeet`, `th21`–`th33`).
3. Separated and weakly separated subsets (`Def5`: `areWeaklySeparated`, `th34`–`th62`).
4. Separated and weakly separated subspaces (`Def6`–`Def7`: `areSeparatedSubSpaces`, `areWeaklySeparatedSubSpaces`, `th63`–`th92`).
-/

@[expose] public section

namespace TSEP_1

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 SETFAM_1 AXIOMS
open STRUCT_0 PRE_TOPC TOPS_1 CONNSP_1 BORSUK_1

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

private theorem mem_implies_nonempty {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty x (h ▸ hx)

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

private theorem misses_mono {A B A1 B1 : TarskiSet.{u}}
    (h : XBOOLE_0.misses A B) (hA : A1 ⊆ A) (hB : B1 ⊆ B) :
    XBOOLE_0.misses A1 B1 :=
  misses_iff.mpr fun x hxA1 hxB1 => misses_iff.mp h x (hA x hxA1) (hB x hxB1)

private theorem compl_iff {X : TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl X.toOneSorted A ↔ x ∈ X.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff X.carrier A x

private theorem isOpen_union {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAo : PRE_TOPC.isOpen X A) (hBo : PRE_TOPC.isOpen X B) :
    PRE_TOPC.isOpen X (A ∪ B) := by
  have hFsub : TARSKI.upair A B ⊆ ZFMISC_1.bool X.carrier := by
    intro Y hY
    rcases (TARSKI.def2 A B Y).mp hY with h1 | h2
    · rw [h1]; exact (ZFMISC_1.def1 X.carrier A).mpr hA
    · rw [h2]; exact (ZFMISC_1.def1 X.carrier B).mpr hB
  have hFtop : TARSKI.upair A B ⊆ X.topology := by
    intro Y hY
    rcases (TARSKI.def2 A B Y).mp hY with rfl | rfl
    · exact hAo
    · exact hBo
  have hu := hX.2.1 (TARSKI.upair A B) hFsub hFtop
  have heq : TARSKI.union (TARSKI.upair A B) = A ∪ B := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4, XBOOLE_0.def3]
    constructor
    · rintro ⟨Y, hxY, hY⟩
      rcases (TARSKI.def2 A B Y).mp hY with rfl | rfl
      · exact Or.inl hxY
      · exact Or.inr hxY
    · rintro (hxA | hxB)
      · exact ⟨A, hxA, (TARSKI.def2 A B A).mpr (Or.inl rfl)⟩
      · exact ⟨B, hxB, (TARSKI.def2 A B B).mpr (Or.inr rfl)⟩
  rw [← heq]
  exact hu

private theorem isOpen_inter {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAo : PRE_TOPC.isOpen X A) (hBo : PRE_TOPC.isOpen X B) :
    PRE_TOPC.isOpen X (A ∩ B) :=
  hX.2.2 A B hA hB hAo hBo

private theorem isClosed_union {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A B : TarskiSet.{u}} (_hA : A ⊆ X.carrier) (_hB : B ⊆ X.carrier)
    (hAc : PRE_TOPC.isClosed X A) (hBc : PRE_TOPC.isClosed X B) :
    PRE_TOPC.isClosed X (A ∪ B) := by
  have heq : PRE_TOPC.compl X.toOneSorted (A ∪ B) =
      PRE_TOPC.compl X.toOneSorted A ∩ PRE_TOPC.compl X.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    rw [compl_iff, XBOOLE_0.def4, compl_iff, compl_iff, XBOOLE_0.def3]
    exact ⟨fun ⟨hx, hnot⟩ => ⟨⟨hx, fun h => hnot (Or.inl h)⟩, ⟨hx, fun h => hnot (Or.inr h)⟩⟩,
      fun ⟨⟨hx, hna⟩, ⟨_, hnb⟩⟩ => ⟨hx, fun h => h.elim hna hnb⟩⟩
  unfold PRE_TOPC.isClosed
  rw [heq]
  exact isOpen_inter hX (fun x hx => (compl_iff.mp hx).1) (fun x hx => (compl_iff.mp hx).1) hAc hBc

private theorem isClosed_inter {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A B : TarskiSet.{u}} (_hA : A ⊆ X.carrier) (_hB : B ⊆ X.carrier)
    (hAc : PRE_TOPC.isClosed X A) (hBc : PRE_TOPC.isClosed X B) :
    PRE_TOPC.isClosed X (A ∩ B) := by
  have heq : PRE_TOPC.compl X.toOneSorted (A ∩ B) =
      PRE_TOPC.compl X.toOneSorted A ∪ PRE_TOPC.compl X.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    rw [compl_iff, XBOOLE_0.def3, compl_iff, compl_iff, XBOOLE_0.def4]
    constructor
    · rintro ⟨hx, hnot⟩
      by_cases hxa : x ∈ A
      · exact Or.inr ⟨hx, fun hxb => hnot ⟨hxa, hxb⟩⟩
      · exact Or.inl ⟨hx, hxa⟩
    · rintro (⟨hx, hna⟩ | ⟨hx, hnb⟩)
      · exact ⟨hx, fun h => hna h.1⟩
      · exact ⟨hx, fun h => hnb h.2⟩
  unfold PRE_TOPC.isClosed
  rw [heq]
  exact isOpen_union hX (fun x hx => (compl_iff.mp hx).1) (fun x hx => (compl_iff.mp hx).1) hAc hBc

private theorem isOpen_compl_of_isClosed {X : TopStruct.{u}} {A : TarskiSet.{u}}
    (hAc : PRE_TOPC.isClosed X A) : PRE_TOPC.isOpen X (PRE_TOPC.compl X.toOneSorted A) :=
  hAc

private theorem isClosed_compl_of_isOpen {X : TopStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hAo : PRE_TOPC.isOpen X A) :
    PRE_TOPC.isClosed X (PRE_TOPC.compl X.toOneSorted A) := by
  unfold PRE_TOPC.isClosed
  rw [PRE_TOPC.th3 hA]
  exact hAo

private theorem isClosed_cl {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    PRE_TOPC.isClosed X (PRE_TOPC.Cl X A) := by
  rcases PRE_TOPC.th16 hX hA with ⟨F, hFfam, hFspec, hCleq⟩
  rw [hCleq]
  exact PRE_TOPC.th14 hX hFfam fun C hCF =>
    ((hFspec C ((ZFMISC_1.def1 X.carrier C).mp (hFfam C hCF))).mp hCF).1

private theorem isClosed_sdiff_isOpen {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAc : PRE_TOPC.isClosed X A) (hBo : PRE_TOPC.isOpen X B) :
    PRE_TOPC.isClosed X (A \ B) := by
  have heq : A \ B = A ∩ PRE_TOPC.compl X.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def4, compl_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hA x h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [heq]
  exact isClosed_inter hX hA (fun x hx => (compl_iff.mp hx).1) hAc (isClosed_compl_of_isOpen hB hBo)

private theorem isOpen_sdiff_isClosed {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (_hB : B ⊆ X.carrier)
    (hAo : PRE_TOPC.isOpen X A) (hBc : PRE_TOPC.isClosed X B) :
    PRE_TOPC.isOpen X (A \ B) := by
  have heq : A \ B = A ∩ PRE_TOPC.compl X.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def4, compl_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hA x h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [heq]
  exact isOpen_inter hX hA (fun x hx => (compl_iff.mp hx).1) hAo hBc

private theorem isOpen_empty {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isOpen X (∅ : TarskiSet.{u}) := by
  have h1 := hX.2.1 (∅ : TarskiSet.{u})
    (fun _ h => False.elim (not_mem_empty _ h))
    (fun _ h => False.elim (not_mem_empty _ h))
  have heq : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨_, _, h⟩ => not_mem_empty _ h, False.elim⟩
  rw [heq] at h1
  exact h1

-- ============================================================================
-- 1. Subspaces of Topological Spaces (Th1–Th20, Def1, Th93)
-- ============================================================================

/-- Mizar `TSEP_1:1`: carrier of a subspace is a subset of the ambient carrier. -/
theorem th1 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X) :
    X0.carrier ⊆ X.carrier :=
  hsub.1

/-- Mizar `TSEP_1:2`: every `TopStruct` is a subspace of itself. -/
theorem th2 (X : TopStruct.{u}) : PRE_TOPC.isSubSpace X X :=
  PRE_TOPC.self_isSubSpace X

/-- Mizar `TSEP_1:3` / `TSEP_1:93`: `X|[#]X = X`. -/
theorem th3 (X : TopStruct.{u}) : PRE_TOPC.restrictTop X X.carrier = X :=
  (PRE_TOPC.restrictTop_unique (PRE_TOPC.self_isSubSpace X) rfl).symm

/-- Mizar `TSEP_1:4`: for subspaces `X1, X2` of `X`, `[#]X1 ⊆ [#]X2 ↔ X1 is SubSpace of X2`. -/
theorem th4 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    X1.carrier ⊆ X2.carrier ↔ PRE_TOPC.isSubSpace X1 X2 := by
  constructor
  · intro hcar
    refine ⟨hcar, fun P hP => ?_⟩
    have hPX : P ⊆ X.carrier := fun x hx => h1.1 x (hP x hx)
    rw [h1.2 P hP]
    constructor
    · rintro ⟨Q, hQX, hQop, hPeq⟩
      refine ⟨Q ∩ X2.carrier, fun x hx => ((XBOOLE_0.def4 Q X2.carrier x).mp hx).2,
        (h2.2 (Q ∩ X2.carrier) (fun x hx => ((XBOOLE_0.def4 Q X2.carrier x).mp hx).2)).mpr
          ⟨Q, hQX, hQop, rfl⟩, ?_⟩
      apply TARSKI.extensionality; intro x
      rw [hPeq, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨hxQ, hx1⟩ => ⟨⟨hxQ, hcar x hx1⟩, hx1⟩, fun ⟨⟨hxQ, _⟩, hx1⟩ => ⟨hxQ, hx1⟩⟩
    · rintro ⟨R, hRX2, hRop, hPeq⟩
      rcases (h2.2 R hRX2).mp hRop with ⟨Q, hQX, hQop, hReq⟩
      refine ⟨Q, hQX, hQop, ?_⟩
      apply TARSKI.extensionality; intro x
      rw [hPeq, hReq, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨hxQ, _⟩, hx1⟩ => ⟨hxQ, hx1⟩, fun ⟨hxQ, hx1⟩ => ⟨⟨hxQ, hcar x hx1⟩, hx1⟩⟩
  · intro h12
    exact h12.1

/-- Mizar `TSEP_1:5`: two subspaces of `X` with equal carriers are equal. -/
theorem th5 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (heq : X1.carrier = X2.carrier) : X1 = X2 := by
  rw [PRE_TOPC.restrictTop_unique h1 heq, ← PRE_TOPC.restrictTop_unique h2 rfl]

/-- Mizar `TSEP_1:6`: mutual subspaces of `X` are equal. -/
theorem th6 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h12 : PRE_TOPC.isSubSpace X1 X2) (h21 : PRE_TOPC.isSubSpace X2 X1) : X1 = X2 :=
  th5 h1 h2 (subset_antisymm h12.1 h21.1)

/-- Mizar `TSEP_1:7`: transitivity of `isSubSpace`. -/
theorem th7 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X1) :
    PRE_TOPC.isSubSpace X2 X := by
  refine ⟨fun x hx => h1.1 x (h2.1 x hx), fun P hP => ?_⟩
  rw [h2.2 P hP]
  constructor
  · rintro ⟨R, hRX1, hRop, hPeq⟩
    rcases (h1.2 R hRX1).mp hRop with ⟨Q, hQX, hQop, hReq⟩
    refine ⟨Q, hQX, hQop, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [hPeq, hReq, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
    exact ⟨fun ⟨⟨hxQ, _⟩, hx2⟩ => ⟨hxQ, hx2⟩, fun ⟨hxQ, hx2⟩ => ⟨⟨hxQ, h2.1 x hx2⟩, hx2⟩⟩
  · rintro ⟨Q, hQX, hQop, hPeq⟩
    refine ⟨Q ∩ X1.carrier, fun x hx => ((XBOOLE_0.def4 Q X1.carrier x).mp hx).2,
      (h1.2 (Q ∩ X1.carrier) (fun x hx => ((XBOOLE_0.def4 Q X1.carrier x).mp hx).2)).mpr
        ⟨Q, hQX, hQop, rfl⟩, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [hPeq, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
    exact ⟨fun ⟨hxQ, hx2⟩ => ⟨⟨hxQ, h2.1 x hx2⟩, hx2⟩, fun ⟨⟨hxQ, _⟩, hx2⟩ => ⟨hxQ, hx2⟩⟩

/-- Mizar `TSEP_1:8`: closedness in a subspace for subsets of a closed set contained in the subspace. -/
theorem th8 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {C A B : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier)
    (hCcl : PRE_TOPC.isClosed X C) (hCX0 : C ⊆ X0.carrier)
    (hAC : A ⊆ C) (hAB : A = B) :
    PRE_TOPC.isClosed X0 B ↔ PRE_TOPC.isClosed X A := by
  subst hAB
  constructor
  · intro hBcl
    rcases (PRE_TOPC.th13 hsub hB).mp hBcl with ⟨D, hDX, hDcl, hBeq⟩
    have heq : A = D ∩ C := by
      apply TARSKI.extensionality; intro x
      rw [← hBeq, XBOOLE_0.def4, XBOOLE_0.def4]
      constructor
      · rintro ⟨hxD, hx0⟩
        have hxA : x ∈ A := hBeq ▸ (XBOOLE_0.def4 D X0.carrier x).mpr ⟨hxD, hx0⟩
        exact ⟨hxD, hAC x hxA⟩
      · rintro ⟨hxD, hxC⟩
        exact ⟨hxD, hCX0 x hxC⟩
    rw [heq]
    exact isClosed_inter hX hDX hC hDcl hCcl
  · intro hAcl
    apply (PRE_TOPC.th13 hsub hB).mpr
    refine ⟨A, hA, hAcl, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hB x hx⟩⟩

/-- Mizar `TSEP_1:9`: openness in a subspace for subsets of an open set contained in the subspace. -/
theorem th9 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) {C A B : TarskiSet.{u}}
    (hC : C ⊆ X.carrier) (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier)
    (hCop : PRE_TOPC.isOpen X C) (hCX0 : C ⊆ X0.carrier)
    (hAC : A ⊆ C) (hAB : A = B) :
    PRE_TOPC.isOpen X0 B ↔ PRE_TOPC.isOpen X A := by
  subst hAB
  constructor
  · intro hBop
    rcases (hsub.2 A hB).mp hBop with ⟨D, hDX, hDop, hAeq⟩
    have heq : A = D ∩ C := by
      apply TARSKI.extensionality; intro x
      rw [hAeq, XBOOLE_0.def4, XBOOLE_0.def4]
      constructor
      · rintro ⟨hxD, hx0⟩
        have hxA : x ∈ A := hAeq.symm ▸ (XBOOLE_0.def4 D X0.carrier x).mpr ⟨hxD, hx0⟩
        exact ⟨hxD, hAC x hxA⟩
      · rintro ⟨hxD, hxC⟩
        exact ⟨hxD, hCX0 x hxC⟩
    rw [heq]
    exact isOpen_inter hX hDX hC hDop hCop
  · intro hAop
    apply (hsub.2 A hB).mpr
    refine ⟨A, hA, hAop, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun hx => ⟨hx, hB x hx⟩, fun h => h.1⟩

/-- Mizar `TSEP_1:10`: every nonempty subset of `X` is the carrier of a nonempty subspace. -/
theorem th10 {X : TopStruct.{u}} {A0 : TarskiSet.{u}}
    (hA0 : A0 ⊆ X.carrier) (hA0ne : A0 ≠ (∅ : TarskiSet.{u})) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ X0.carrier ≠ (∅ : TarskiSet.{u}) ∧
      A0 = X0.carrier :=
  ⟨PRE_TOPC.restrictTop X A0, PRE_TOPC.restrictTop_isSubSpace hA0, hA0ne, rfl⟩

/-- Mizar `TSEP_1:11`: `X0` is a closed subspace of `X` iff its carrier is closed in `X`. -/
theorem th11 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X) {A : TarskiSet.{u}}
    (hA : A = X0.carrier) :
    BORSUK_1.isClosedSubSpace X X0 ↔ PRE_TOPC.isClosed X A := by
  subst hA
  exact ⟨fun h => h.2, fun h => ⟨hsub, h⟩⟩

/-- Mizar `TSEP_1:12`: a subset of a closed subspace is closed in the subspace iff closed in `X`. -/
theorem th12 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hX0cl : BORSUK_1.isClosedSubSpace X X0)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier) (hAB : A = B) :
    PRE_TOPC.isClosed X0 B ↔ PRE_TOPC.isClosed X A :=
  th8 hX hsub hsub.1 hA hB ((th11 hsub rfl).mp hX0cl) (TARSKI.subset_refl X0.carrier) (hAB ▸ hB) hAB

/-- Mizar `TSEP_1:13`: a closed subspace of a closed subspace is closed in `X`. -/
theorem th13 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h1cl : BORSUK_1.isClosedSubSpace X X1)
    (h2 : PRE_TOPC.isSubSpace X2 X1) (h2cl : BORSUK_1.isClosedSubSpace X1 X2) :
    BORSUK_1.isClosedSubSpace X X2 := by
  have h2X := th7 h1 h2
  apply (th11 h2X rfl).mpr
  exact (th12 hX h1 h1cl h2X.1 h2.1 rfl).mp ((th11 h2 rfl).mp h2cl)

/-- Mizar `TSEP_1:14`: a closed subspace of `X` contained in `X2` is closed in `X2`. -/
theorem th14 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h1cl : BORSUK_1.isClosedSubSpace X X1)
    (h2 : PRE_TOPC.isSubSpace X2 X) (h12 : X1.carrier ⊆ X2.carrier) :
    BORSUK_1.isClosedSubSpace X2 X1 := by
  have hsub12 := (th4 h1 h2).mp h12
  apply (th11 hsub12 rfl).mpr
  apply (PRE_TOPC.th13 h2 h12).mpr
  refine ⟨X1.carrier, h1.1, (th11 h1 rfl).mp h1cl, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun hx => ⟨hx, h12 x hx⟩⟩

/-- Mizar `TSEP_1:15`: every closed nonempty subset is the carrier of a closed nonempty subspace. -/
theorem th15 {X : TopStruct.{u}} {A0 : TarskiSet.{u}}
    (hA0 : A0 ⊆ X.carrier) (hA0ne : A0 ≠ (∅ : TarskiSet.{u}))
    (hA0cl : PRE_TOPC.isClosed X A0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ BORSUK_1.isClosedSubSpace X X0 ∧
      X0.carrier ≠ (∅ : TarskiSet.{u}) ∧ A0 = X0.carrier :=
  ⟨PRE_TOPC.restrictTop X A0, PRE_TOPC.restrictTop_isSubSpace hA0,
    (th11 (PRE_TOPC.restrictTop_isSubSpace hA0) rfl).mpr hA0cl, hA0ne, rfl⟩

/-- Mizar `TSEP_1:def 1`: `IT is open` SubSpace of `X` iff its carrier is open in `X`. -/
def isOpenSubSpace (X IT : TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ X.carrier → A = IT.carrier → PRE_TOPC.isOpen X A

/-- Registration: `X` itself is an open subspace of `X`. -/
theorem self_isOpenSubSpace {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isOpenSubSpace X X := by
  intro A _ hA
  rw [hA]
  exact hX.1

/-- Mizar `TSEP_1:16`: `X0` is an open subspace of `X` iff its carrier is open in `X`. -/
theorem th16 {X X0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace X0 X) {A : TarskiSet.{u}}
    (hA : A = X0.carrier) :
    isOpenSubSpace X X0 ↔ PRE_TOPC.isOpen X A := by
  constructor
  · intro hop
    exact hop A (hA ▸ hsub.1) hA
  · intro hAop B _ hB
    rw [hB, ← hA]
    exact hAop

/-- Mizar `TSEP_1:17`: a subset of an open subspace is open in the subspace iff open in `X`. -/
theorem th17 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hX0op : isOpenSubSpace X X0)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X0.carrier) (hAB : A = B) :
    PRE_TOPC.isOpen X0 B ↔ PRE_TOPC.isOpen X A :=
  th9 hX hsub hsub.1 hA hB ((th16 hsub rfl).mp hX0op) (TARSKI.subset_refl X0.carrier) (hAB ▸ hB) hAB

/-- Mizar `TSEP_1:18`: an open subspace of an open subspace is open in `X`. -/
theorem th18 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h1op : isOpenSubSpace X X1)
    (h2 : PRE_TOPC.isSubSpace X2 X1) (h2op : isOpenSubSpace X1 X2) :
    isOpenSubSpace X X2 := by
  have h2X := th7 h1 h2
  apply (th16 h2X rfl).mpr
  exact (th17 hX h1 h1op h2X.1 h2.1 rfl).mp ((th16 h2 rfl).mp h2op)

/-- Mizar `TSEP_1:19`: an open subspace of `X` contained in `X2` is open in `X2`. -/
theorem th19 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h1op : isOpenSubSpace X X1)
    (h2 : PRE_TOPC.isSubSpace X2 X) (h12 : X1.carrier ⊆ X2.carrier) :
    isOpenSubSpace X2 X1 := by
  have hsub12 := (th4 h1 h2).mp h12
  apply (th16 hsub12 rfl).mpr
  apply (h2.2 X1.carrier h12).mpr
  refine ⟨X1.carrier, h1.1, (th16 h1 rfl).mp h1op, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4]
  exact ⟨fun hx => ⟨hx, h12 x hx⟩, fun h => h.1⟩

/-- Mizar `TSEP_1:20`: every open nonempty subset is the carrier of an open nonempty subspace. -/
theorem th20 {X : TopStruct.{u}} {A0 : TarskiSet.{u}}
    (hA0 : A0 ⊆ X.carrier) (hA0ne : A0 ≠ (∅ : TarskiSet.{u}))
    (hA0op : PRE_TOPC.isOpen X A0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ isOpenSubSpace X X0 ∧
      X0.carrier ≠ (∅ : TarskiSet.{u}) ∧ A0 = X0.carrier :=
  ⟨PRE_TOPC.restrictTop X A0, PRE_TOPC.restrictTop_isSubSpace hA0,
    (th16 (PRE_TOPC.restrictTop_isSubSpace hA0) rfl).mpr hA0op, hA0ne, rfl⟩

-- ============================================================================
-- 2. Operations on Subspaces of Topological Spaces (Def2–Def4, Th21–Th33)
-- ============================================================================

/-- Mizar `TSEP_1:def 2`: union of two subspaces `X1 union X2`. -/
noncomputable def subspaceUnion (X X1 X2 : TopStruct.{u}) : TopStruct.{u} :=
  PRE_TOPC.restrictTop X (X1.carrier ∪ X2.carrier)

theorem subspaceUnion_carrier (X X1 X2 : TopStruct.{u}) :
    (subspaceUnion X X1 X2).carrier = X1.carrier ∪ X2.carrier := rfl

theorem subspaceUnion_isSubSpace {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    PRE_TOPC.isSubSpace (subspaceUnion X X1 X2) X :=
  PRE_TOPC.restrictTop_isSubSpace fun x hx =>
    ((XBOOLE_0.def3 X1.carrier X2.carrier x).mp hx).elim (h1.1 x) (h2.1 x)

theorem subspaceUnion_nonempty {X X1 X2 : TopStruct.{u}}
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) :
    (subspaceUnion X X1 X2).carrier ≠ (∅ : TarskiSet.{u}) := by
  rcases nonempty_exists h1ne with ⟨x, hx⟩
  exact mem_implies_nonempty ((XBOOLE_0.def3 X1.carrier X2.carrier x).mpr (Or.inl hx))

theorem subspaceUnion_comm (X X1 X2 : TopStruct.{u}) :
    subspaceUnion X X1 X2 = subspaceUnion X X2 X1 := by
  unfold subspaceUnion
  rw [XBOOLE_0.union_comm]

/-- Mizar `TSEP_1:21`: associativity of `subspaceUnion`. -/
theorem th21 (X X1 X2 X3 : TopStruct.{u}) :
    subspaceUnion X (subspaceUnion X X1 X2) X3 = subspaceUnion X X1 (subspaceUnion X X2 X3) := by
  unfold subspaceUnion
  simp only [PRE_TOPC.restrictTop_carrier]
  rw [XBOOLE_1.th4]

/-- Mizar `TSEP_1:22`: `X1` is a subspace of `X1 union X2`. -/
theorem th22 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    PRE_TOPC.isSubSpace X1 (subspaceUnion X X1 X2) :=
  (th4 h1 (subspaceUnion_isSubSpace h1 h2)).mp
    fun x hx => (XBOOLE_0.def3 X1.carrier X2.carrier x).mpr (Or.inl hx)

/-- Mizar `TSEP_1:23`: `X1 is SubSpace of X2 ↔ X1 union X2 = X2`. -/
theorem th23 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    PRE_TOPC.isSubSpace X1 X2 ↔ subspaceUnion X X1 X2 = X2 := by
  constructor
  · intro h12
    apply th5 (subspaceUnion_isSubSpace h1 h2) h2
    apply subset_antisymm
    · intro x hx
      exact ((XBOOLE_0.def3 X1.carrier X2.carrier x).mp hx).elim (h12.1 x) id
    · intro x hx
      exact (XBOOLE_0.def3 X1.carrier X2.carrier x).mpr (Or.inr hx)
  · intro heq
    rw [← heq]
    exact th22 h1 h2

/-- Mizar `TSEP_1:24`: union of closed subspaces is a closed subspace. -/
theorem th24 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2) :
    BORSUK_1.isClosedSubSpace X (subspaceUnion X X1 X2) :=
  (th11 (subspaceUnion_isSubSpace h1 h2) rfl).mpr
    (isClosed_union hX h1.1 h2.1 ((th11 h1 rfl).mp h1cl) ((th11 h2 rfl).mp h2cl))

/-- Mizar `TSEP_1:25`: union of open subspaces is an open subspace. -/
theorem th25 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : isOpenSubSpace X X1) (h2op : isOpenSubSpace X X2) :
    isOpenSubSpace X (subspaceUnion X X1 X2) :=
  (th16 (subspaceUnion_isSubSpace h1 h2) rfl).mpr
    (isOpen_union hX h1.1 h2.1 ((th16 h1 rfl).mp h1op) ((th16 h2 rfl).mp h2op))

/-- Mizar `TSEP_1:def 3`: `X1 misses X2` iff their carriers are disjoint. -/
def missesSubSpace (X1 X2 : STRUCT_0.OneSorted.{u}) : Prop :=
  XBOOLE_0.misses X1.carrier X2.carrier

/-- Antonym of `missesSubSpace`: `X1 meets X2`. -/
def meetsSubSpace (X1 X2 : STRUCT_0.OneSorted.{u}) : Prop :=
  ¬ missesSubSpace X1 X2

theorem missesSubSpace_symm {X1 X2 : STRUCT_0.OneSorted.{u}} (h : missesSubSpace X1 X2) :
    missesSubSpace X2 X1 :=
  misses_symm h

theorem meetsSubSpace_symm {X1 X2 : STRUCT_0.OneSorted.{u}} (h : meetsSubSpace X1 X2) :
    meetsSubSpace X2 X1 :=
  fun hm => h (misses_symm hm)

/-- Mizar `TSEP_1:def 4`: intersection of two subspaces `X1 meet X2`. -/
noncomputable def subspaceMeet (X X1 X2 : TopStruct.{u}) : TopStruct.{u} :=
  PRE_TOPC.restrictTop X (X1.carrier ∩ X2.carrier)

theorem subspaceMeet_carrier (X X1 X2 : TopStruct.{u}) :
    (subspaceMeet X X1 X2).carrier = X1.carrier ∩ X2.carrier := rfl

theorem subspaceMeet_isSubSpace {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) :
    PRE_TOPC.isSubSpace (subspaceMeet X X1 X2) X :=
  PRE_TOPC.restrictTop_isSubSpace fun x hx =>
    h1.1 x ((XBOOLE_0.def4 X1.carrier X2.carrier x).mp hx).1

theorem subspaceMeet_nonempty {X X1 X2 : TopStruct.{u}}
    (hm : meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    (subspaceMeet X X1 X2).carrier ≠ (∅ : TarskiSet.{u}) :=
  hm

/-- Mizar `TSEP_1:26`: commutativity and associativity of `subspaceMeet`. -/
theorem th26 (X X1 X2 X3 : TopStruct.{u}) :
    subspaceMeet X X1 X2 = subspaceMeet X X2 X1 ∧
    subspaceMeet X (subspaceMeet X X1 X2) X3 = subspaceMeet X X1 (subspaceMeet X X2 X3) := by
  constructor
  · unfold subspaceMeet; rw [XBOOLE_0.inter_comm]
  · unfold subspaceMeet; simp only [PRE_TOPC.restrictTop_carrier]; rw [XBOOLE_1.th16]

/-- Mizar `TSEP_1:27`: `X1 meet X2` is a subspace of `X1` and of `X2`. -/
theorem th27 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    PRE_TOPC.isSubSpace (subspaceMeet X X1 X2) X1 ∧
    PRE_TOPC.isSubSpace (subspaceMeet X X1 X2) X2 :=
  ⟨(th4 (subspaceMeet_isSubSpace h1) h1).mp fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1,
   (th4 (subspaceMeet_isSubSpace h1) h2).mp fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2⟩

/-- Mizar `TSEP_1:28`: `X1 is SubSpace of X2 ↔ X1 meet X2 = X1` (and dual). -/
theorem th28 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    (PRE_TOPC.isSubSpace X1 X2 ↔ subspaceMeet X X1 X2 = X1) ∧
    (PRE_TOPC.isSubSpace X2 X1 ↔ subspaceMeet X X1 X2 = X2) := by
  constructor
  · constructor
    · intro h12
      apply th5 (subspaceMeet_isSubSpace h1) h1
      apply subset_antisymm
      · intro x hx; exact ((XBOOLE_0.def4 _ _ x).mp hx).1
      · intro x hx; exact (XBOOLE_0.def4 _ _ x).mpr ⟨hx, h12.1 x hx⟩
    · intro heq
      rw [← heq]
      exact (th27 h1 h2).2
  · constructor
    · intro h21
      apply th5 (subspaceMeet_isSubSpace h1) h2
      apply subset_antisymm
      · intro x hx; exact ((XBOOLE_0.def4 _ _ x).mp hx).2
      · intro x hx; exact (XBOOLE_0.def4 _ _ x).mpr ⟨h21.1 x hx, hx⟩
    · intro heq
      rw [← heq]
      exact (th27 h1 h2).1

/-- Mizar `TSEP_1:29`: meet of closed subspaces is a closed subspace. -/
theorem th29 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2) :
    BORSUK_1.isClosedSubSpace X (subspaceMeet X X1 X2) :=
  (th11 (subspaceMeet_isSubSpace h1) rfl).mpr
    (isClosed_inter hX h1.1 h2.1 ((th11 h1 rfl).mp h1cl) ((th11 h2 rfl).mp h2cl))

/-- Mizar `TSEP_1:30`: meet of open subspaces is an open subspace. -/
theorem th30 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : isOpenSubSpace X X1) (h2op : isOpenSubSpace X X2) :
    isOpenSubSpace X (subspaceMeet X X1 X2) :=
  (th16 (subspaceMeet_isSubSpace h1) rfl).mpr
    (isOpen_inter hX h1.1 h2.1 ((th16 h1 rfl).mp h1op) ((th16 h2 rfl).mp h2op))

/-- Mizar `TSEP_1:31`: `X1 meet X2` is a subspace of `X1 union X2`. -/
theorem th31 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    PRE_TOPC.isSubSpace (subspaceMeet X X1 X2) (subspaceUnion X X1 X2) :=
  th7 (th22 h1 h2) (th27 h1 h2).1

/-- Mizar `TSEP_1:32`: distributivity of `subspaceMeet` over `subspaceUnion`. -/
theorem th32 (X X1 X2 Y : TopStruct.{u}) :
    subspaceMeet X (subspaceUnion X X1 X2) Y =
      subspaceUnion X (subspaceMeet X X1 Y) (subspaceMeet X X2 Y) ∧
    subspaceMeet X Y (subspaceUnion X X1 X2) =
      subspaceUnion X (subspaceMeet X Y X1) (subspaceMeet X Y X2) := by
  constructor
  · unfold subspaceMeet subspaceUnion
    simp only [PRE_TOPC.restrictTop_carrier]
    rw [XBOOLE_0.inter_comm _ Y.carrier, XBOOLE_1.th23,
      XBOOLE_0.inter_comm Y.carrier, XBOOLE_0.inter_comm Y.carrier]
  · unfold subspaceMeet subspaceUnion
    simp only [PRE_TOPC.restrictTop_carrier]
    rw [XBOOLE_1.th23]

/-- Mizar `TSEP_1:33`: distributivity of `subspaceUnion` over `subspaceMeet`. -/
theorem th33 (X X1 X2 Y : TopStruct.{u}) :
    subspaceUnion X (subspaceMeet X X1 X2) Y =
      subspaceMeet X (subspaceUnion X X1 Y) (subspaceUnion X X2 Y) ∧
    subspaceUnion X Y (subspaceMeet X X1 X2) =
      subspaceMeet X (subspaceUnion X Y X1) (subspaceUnion X Y X2) := by
  constructor
  · unfold subspaceMeet subspaceUnion
    simp only [PRE_TOPC.restrictTop_carrier]
    rw [XBOOLE_0.union_comm _ Y.carrier, XBOOLE_1.th24,
      XBOOLE_0.union_comm Y.carrier, XBOOLE_0.union_comm Y.carrier]
  · unfold subspaceMeet subspaceUnion
    simp only [PRE_TOPC.restrictTop_carrier]
    rw [XBOOLE_1.th24]


-- ============================================================================
-- 3. Separated and Weakly Separated Subsets (Def5, Th34–Th62)
-- ============================================================================

private theorem cl_mono_misses {X : TopStruct.{u}} {A B : TarskiSet.{u}}
    (_hX : PRE_TOPC.isTopSpace X) (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier)
    (hAop : PRE_TOPC.isOpen X A) (hm : XBOOLE_0.misses A B) :
    XBOOLE_0.misses A (PRE_TOPC.Cl X B) := by
  have hBsub : B ⊆ PRE_TOPC.compl X.toOneSorted A := by
    intro x hxB
    exact compl_iff.mpr ⟨hB x hxB, fun hxA => misses_iff.mp hm x hxA hxB⟩
  have hClsub : PRE_TOPC.Cl X B ⊆ PRE_TOPC.compl X.toOneSorted A := by
    have hcl := isClosed_compl_of_isOpen hA hAop
    have h1 := PRE_TOPC.th19 hBsub (T := X)
    rw [(PRE_TOPC.th22 (fun x hx => (compl_iff.mp hx).1)).1 hcl] at h1
    exact h1
  exact misses_iff.mpr fun x hxA hxCl => (compl_iff.mp (hClsub x hxCl)).2 hxA

private theorem sep_mono {X : TopStruct.{u}} {A1 A2 B1 B2 : TarskiSet.{u}}
    (hsep : CONNSP_1.areSeparated X A1 A2) (h1 : B1 ⊆ A1) (h2 : B2 ⊆ A2) :
    CONNSP_1.areSeparated X B1 B2 :=
  ⟨misses_mono hsep.1 (PRE_TOPC.th19 h1) h2, misses_mono hsep.2 h1 (PRE_TOPC.th19 h2)⟩

/-- Mizar `TSEP_1:34`: two closed subsets are separated iff they are disjoint. -/
theorem th34 {X : TopStruct.{u}} {A1 A2 : TarskiSet.{u}}
    (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (h1cl : PRE_TOPC.isClosed X A1) (h2cl : PRE_TOPC.isClosed X A2) :
    XBOOLE_0.misses A1 A2 ↔ CONNSP_1.areSeparated X A1 A2 :=
  ⟨CONNSP_1.th2 h1 h2 h1cl h2cl, CONNSP_1.th1 h1⟩

/-- Mizar `TSEP_1:35`: if `A1 ∪ A2` is closed and `A1, A2` are separated, both are closed. -/
theorem th35 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hucl : PRE_TOPC.isClosed X (A1 ∪ A2)) (hsep : CONNSP_1.areSeparated X A1 A2) :
    PRE_TOPC.isClosed X A1 ∧ PRE_TOPC.isClosed X A2 := by
  have hu : A1 ∪ A2 ⊆ X.carrier := fun x hx =>
    ((XBOOLE_0.def3 A1 A2 x).mp hx).elim (h1 x) (h2 x)
  have hClu : PRE_TOPC.Cl X (A1 ∪ A2) = A1 ∪ A2 := (PRE_TOPC.th22 hu).1 hucl
  constructor
  · apply (PRE_TOPC.th22 h1).2 hX
    apply subset_antisymm _ (PRE_TOPC.th18 h1)
    intro x hxCl
    have hxu : x ∈ A1 ∪ A2 := hClu ▸ PRE_TOPC.th19 (fun y hy => (XBOOLE_0.def3 A1 A2 y).mpr (Or.inl hy)) x hxCl
    rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with h | h
    · exact h
    · exact False.elim (misses_iff.mp hsep.1 x hxCl h)
  · apply (PRE_TOPC.th22 h2).2 hX
    apply subset_antisymm _ (PRE_TOPC.th18 h2)
    intro x hxCl
    have hxu : x ∈ A1 ∪ A2 := hClu ▸ PRE_TOPC.th19 (fun y hy => (XBOOLE_0.def3 A1 A2 y).mpr (Or.inr hy)) x hxCl
    rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with h | h
    · exact False.elim (misses_iff.mp hsep.2 x h hxCl)
    · exact h

/-- Mizar `TSEP_1:36`: an open set disjoint from `A2` is disjoint from `Cl A2`. -/
theorem th36 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hm : XBOOLE_0.misses A1 A2) (h1op : PRE_TOPC.isOpen X A1) :
    XBOOLE_0.misses A1 (PRE_TOPC.Cl X A2) :=
  cl_mono_misses hX h1 h2 h1op hm

/-- Mizar `TSEP_1:37`: two open subsets are separated iff they are disjoint. -/
theorem th37 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (h1op : PRE_TOPC.isOpen X A1) (h2op : PRE_TOPC.isOpen X A2) :
    XBOOLE_0.misses A1 A2 ↔ CONNSP_1.areSeparated X A1 A2 :=
  ⟨fun hm => ⟨misses_symm (th36 hX h2 h1 (misses_symm hm) h2op), th36 hX h1 h2 hm h1op⟩,
   CONNSP_1.th1 h1⟩

/-- Mizar `TSEP_1:38`: if `A1 ∪ A2` is open and `A1, A2` are separated, both are open. -/
theorem th38 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (huop : PRE_TOPC.isOpen X (A1 ∪ A2)) (hsep : CONNSP_1.areSeparated X A1 A2) :
    PRE_TOPC.isOpen X A1 ∧ PRE_TOPC.isOpen X A2 := by
  have hu : A1 ∪ A2 ⊆ X.carrier := fun x hx =>
    ((XBOOLE_0.def3 A1 A2 x).mp hx).elim (h1 x) (h2 x)
  have hA1eq : A1 = (A1 ∪ A2) \ PRE_TOPC.Cl X A2 := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def3]
    constructor
    · intro hx1; exact ⟨Or.inl hx1, misses_iff.mp hsep.2 x hx1⟩
    · rintro ⟨hx1 | hx2, hncl⟩
      · exact hx1
      · exact False.elim (hncl (PRE_TOPC.th18 h2 x hx2))
  have hA2eq : A2 = (A1 ∪ A2) \ PRE_TOPC.Cl X A1 := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def3]
    constructor
    · intro hx2; exact ⟨Or.inr hx2, fun hcl => misses_iff.mp hsep.1 x hcl hx2⟩
    · rintro ⟨hx1 | hx2, hncl⟩
      · exact False.elim (hncl (PRE_TOPC.th18 h1 x hx1))
      · exact hx2
  exact ⟨hA1eq ▸ isOpen_sdiff_isClosed hX hu (PRE_TOPC.Cl_isSubset X A2) huop (isClosed_cl hX h2),
         hA2eq ▸ isOpen_sdiff_isClosed hX hu (PRE_TOPC.Cl_isSubset X A1) huop (isClosed_cl hX h1)⟩

/-- Mizar `TSEP_1:39`: intersecting separated sets with `C` preserves separation. -/
theorem th39 {X : TopStruct.{u}} {A1 A2 C : TarskiSet.{u}}
    (hsep : CONNSP_1.areSeparated X A1 A2) :
    CONNSP_1.areSeparated X (A1 ∩ C) (A2 ∩ C) :=
  sep_mono hsep (fun x hx => ((XBOOLE_0.def4 A1 C x).mp hx).1)
    (fun x hx => ((XBOOLE_0.def4 A2 C x).mp hx).1)

/-- Mizar `TSEP_1:40`: if `A1` or `A2` is separated from `B`, then `A1 ∩ A2` is separated from `B`. -/
theorem th40 {X : TopStruct.{u}} {A1 A2 B : TarskiSet.{u}}
    (hsep : CONNSP_1.areSeparated X A1 B ∨ CONNSP_1.areSeparated X A2 B) :
    CONNSP_1.areSeparated X (A1 ∩ A2) B :=
  hsep.elim
    (fun h => sep_mono h (fun x hx => ((XBOOLE_0.def4 A1 A2 x).mp hx).1) (TARSKI.subset_refl B))
    (fun h => sep_mono h (fun x hx => ((XBOOLE_0.def4 A1 A2 x).mp hx).2) (TARSKI.subset_refl B))

/-- Mizar `TSEP_1:41`: `A1, B` and `A2, B` are separated iff `A1 ∪ A2, B` are separated. -/
theorem th41 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A1 A2 B : TarskiSet.{u}} :
    (CONNSP_1.areSeparated X A1 B ∧ CONNSP_1.areSeparated X A2 B) ↔
      CONNSP_1.areSeparated X (A1 ∪ A2) B := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [PRE_TOPC.th20 hX]
      exact misses_iff.mpr fun x hxu hxB =>
        ((XBOOLE_0.def3 _ _ x).mp hxu).elim
          (fun h => misses_iff.mp h1.1 x h hxB)
          (fun h => misses_iff.mp h2.1 x h hxB)
    · exact misses_iff.mpr fun x hxu hxCl =>
        ((XBOOLE_0.def3 A1 A2 x).mp hxu).elim
          (fun h => misses_iff.mp h1.2 x h hxCl)
          (fun h => misses_iff.mp h2.2 x h hxCl)
  · intro h
    exact ⟨sep_mono h (fun x hx => (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx)) (TARSKI.subset_refl B),
           sep_mono h (fun x hx => (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx)) (TARSKI.subset_refl B)⟩

/-- Mizar `TSEP_1:42`: separation characterized by closed supersets missing the other set. -/
theorem th42 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    CONNSP_1.areSeparated X A1 A2 ↔
      ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
        A1 ⊆ C1 ∧ A2 ⊆ C2 ∧ XBOOLE_0.misses C1 A2 ∧ XBOOLE_0.misses C2 A1 ∧
        PRE_TOPC.isClosed X C1 ∧ PRE_TOPC.isClosed X C2 := by
  constructor
  · intro hsep
    exact ⟨PRE_TOPC.Cl X A1, PRE_TOPC.Cl X A2,
      PRE_TOPC.Cl_isSubset X A1, PRE_TOPC.Cl_isSubset X A2,
      PRE_TOPC.th18 h1, PRE_TOPC.th18 h2, hsep.1, misses_symm hsep.2,
      isClosed_cl hX h1, isClosed_cl hX h2⟩
  · rintro ⟨C1, C2, hC1, hC2, hA1C1, hA2C2, hm1, hm2, hC1cl, hC2cl⟩
    have hCl1 : PRE_TOPC.Cl X A1 ⊆ C1 := by
      have h := PRE_TOPC.th19 hA1C1 (T := X)
      rw [(PRE_TOPC.th22 hC1).1 hC1cl] at h; exact h
    have hCl2 : PRE_TOPC.Cl X A2 ⊆ C2 := by
      have h := PRE_TOPC.th19 hA2C2 (T := X)
      rw [(PRE_TOPC.th22 hC2).1 hC2cl] at h; exact h
    exact ⟨misses_mono hm1 hCl1 (TARSKI.subset_refl A2),
           misses_symm (misses_mono hm2 hCl2 (TARSKI.subset_refl A1))⟩

/-- Mizar `TSEP_1:43`: separation characterized by closed supersets with `C1 ∩ C2 misses A1 ∪ A2`. -/
theorem th43 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    CONNSP_1.areSeparated X A1 A2 ↔
      ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
        A1 ⊆ C1 ∧ A2 ⊆ C2 ∧ XBOOLE_0.misses (C1 ∩ C2) (A1 ∪ A2) ∧
        PRE_TOPC.isClosed X C1 ∧ PRE_TOPC.isClosed X C2 := by
  rw [th42 hX h1 h2]
  constructor
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm1, hm2, hC1cl, hC2cl⟩
    refine ⟨C1, C2, hC1, hC2, hA1, hA2, ?_, hC1cl, hC2cl⟩
    apply misses_iff.mpr; intro x hx12 hxu
    rcases (XBOOLE_0.def4 C1 C2 x).mp hx12 with ⟨hxC1, hxC2⟩
    rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hxA1 | hxA2
    · exact misses_iff.mp hm2 x hxC2 hxA1
    · exact misses_iff.mp hm1 x hxC1 hxA2
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm, hC1cl, hC2cl⟩
    refine ⟨C1, C2, hC1, hC2, hA1, hA2, ?_, ?_, hC1cl, hC2cl⟩
    · exact misses_iff.mpr fun x hxC1 hxA2 =>
        misses_iff.mp hm x ((XBOOLE_0.def4 C1 C2 x).mpr ⟨hxC1, hA2 x hxA2⟩)
          ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hxA2))
    · exact misses_iff.mpr fun x hxC2 hxA1 =>
        misses_iff.mp hm x ((XBOOLE_0.def4 C1 C2 x).mpr ⟨hA1 x hxA1, hxC2⟩)
          ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hxA1))

/-- Mizar `TSEP_1:44`: separation characterized by open supersets missing the other set. -/
theorem th44 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    CONNSP_1.areSeparated X A1 A2 ↔
      ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
        A1 ⊆ C1 ∧ A2 ⊆ C2 ∧ XBOOLE_0.misses C1 A2 ∧ XBOOLE_0.misses C2 A1 ∧
        PRE_TOPC.isOpen X C1 ∧ PRE_TOPC.isOpen X C2 := by
  constructor
  · intro hsep
    refine ⟨PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A2),
            PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X A1),
      fun x hx => (compl_iff.mp hx).1, fun x hx => (compl_iff.mp hx).1,
      fun x hx => compl_iff.mpr ⟨h1 x hx, misses_iff.mp hsep.2 x hx⟩,
      fun x hx => compl_iff.mpr ⟨h2 x hx, fun hcl => misses_iff.mp hsep.1 x hcl hx⟩,
      misses_iff.mpr fun x hxC hx2 => (compl_iff.mp hxC).2 (PRE_TOPC.th18 h2 x hx2),
      misses_iff.mpr fun x hxC hx1 => (compl_iff.mp hxC).2 (PRE_TOPC.th18 h1 x hx1),
      isOpen_compl_of_isClosed (isClosed_cl hX h2),
      isOpen_compl_of_isClosed (isClosed_cl hX h1)⟩
  · rintro ⟨C1, C2, hC1, hC2, hA1C1, hA2C2, hm1, hm2, hC1op, hC2op⟩
    exact ⟨misses_symm (misses_mono (th36 hX hC2 h1 hm2 hC2op) hA2C2 (TARSKI.subset_refl _)),
           misses_mono (th36 hX hC1 h2 hm1 hC1op) hA1C1 (TARSKI.subset_refl _)⟩

/-- Mizar `TSEP_1:45`: separation characterized by open supersets with `C1 ∩ C2 misses A1 ∪ A2`. -/
theorem th45 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    CONNSP_1.areSeparated X A1 A2 ↔
      ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
        A1 ⊆ C1 ∧ A2 ⊆ C2 ∧ XBOOLE_0.misses (C1 ∩ C2) (A1 ∪ A2) ∧
        PRE_TOPC.isOpen X C1 ∧ PRE_TOPC.isOpen X C2 := by
  rw [th44 hX h1 h2]
  constructor
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm1, hm2, hC1op, hC2op⟩
    refine ⟨C1, C2, hC1, hC2, hA1, hA2, ?_, hC1op, hC2op⟩
    apply misses_iff.mpr; intro x hx12 hxu
    rcases (XBOOLE_0.def4 C1 C2 x).mp hx12 with ⟨hxC1, hxC2⟩
    rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hxA1 | hxA2
    · exact misses_iff.mp hm2 x hxC2 hxA1
    · exact misses_iff.mp hm1 x hxC1 hxA2
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm, hC1op, hC2op⟩
    refine ⟨C1, C2, hC1, hC2, hA1, hA2, ?_, ?_, hC1op, hC2op⟩
    · exact misses_iff.mpr fun x hxC1 hxA2 =>
        misses_iff.mp hm x ((XBOOLE_0.def4 C1 C2 x).mpr ⟨hxC1, hA2 x hxA2⟩)
          ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hxA2))
    · exact misses_iff.mpr fun x hxC2 hxA1 =>
        misses_iff.mp hm x ((XBOOLE_0.def4 C1 C2 x).mpr ⟨hA1 x hxA1, hxC2⟩)
          ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hxA1))

/-- Mizar `TSEP_1:def 5`: `A1, A2 are_weakly_separated` iff `A1 \ A2, A2 \ A1 are_separated`. -/
def areWeaklySeparated (X : TopStruct.{u}) (A1 A2 : TarskiSet.{u}) : Prop :=
  CONNSP_1.areSeparated X (A1 \ A2) (A2 \ A1)

theorem areWeaklySeparated_symm {X : TopStruct.{u}} {A1 A2 : TarskiSet.{u}}
    (h : areWeaklySeparated X A1 A2) : areWeaklySeparated X A2 A1 :=
  CONNSP_1.areSeparated_symm h

private theorem sdiff_eq_self_of_misses {A B : TarskiSet.{u}} (hm : XBOOLE_0.misses A B) :
    A \ B = A := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def5]
  exact ⟨fun h => h.1, fun hx => ⟨hx, misses_iff.mp hm x hx⟩⟩

/-- Mizar `TSEP_1:46`: disjoint and weakly separated iff separated. -/
theorem th46 {X : TopStruct.{u}} {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) :
    (XBOOLE_0.misses A1 A2 ∧ areWeaklySeparated X A1 A2) ↔ CONNSP_1.areSeparated X A1 A2 := by
  constructor
  · rintro ⟨hm, hw⟩
    unfold areWeaklySeparated at hw
    rw [sdiff_eq_self_of_misses hm, sdiff_eq_self_of_misses (misses_symm hm)] at hw
    exact hw
  · intro hsep
    have hm := CONNSP_1.th1 h1 hsep
    refine ⟨hm, ?_⟩
    unfold areWeaklySeparated
    rw [sdiff_eq_self_of_misses hm, sdiff_eq_self_of_misses (misses_symm hm)]
    exact hsep

/-- Mizar `TSEP_1:47`: if `A1 ⊆ A2`, then `A1, A2` are weakly separated. -/
theorem th47 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A1 A2 : TarskiSet.{u}}
    (h12 : A1 ⊆ A2) : areWeaklySeparated X A1 A2 := by
  have hemp : A1 \ A2 = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hx1, hnx2⟩ => hnx2 (h12 x hx1), False.elim⟩
  have hCl0 : PRE_TOPC.Cl X (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
    (PRE_TOPC.th22 (fun _ h => False.elim (not_mem_empty _ h))).1
      (by
        have h : PRE_TOPC.compl X.toOneSorted (∅ : TarskiSet.{u}) = X.carrier := by
          apply TARSKI.extensionality; intro x
          rw [compl_iff]; exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩
        unfold PRE_TOPC.isClosed; rw [h]; exact hX.1)
  unfold areWeaklySeparated CONNSP_1.areSeparated
  rw [hemp, hCl0]
  exact ⟨misses_iff.mpr fun _ h => False.elim (not_mem_empty _ h),
         misses_iff.mpr fun _ h => False.elim (not_mem_empty _ h)⟩

/-- Mizar `TSEP_1:48`: any two closed subsets are weakly separated. -/
theorem th48 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A1 A2 : TarskiSet.{u}}
    (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (h1cl : PRE_TOPC.isClosed X A1) (h2cl : PRE_TOPC.isClosed X A2) :
    areWeaklySeparated X A1 A2 := by
  apply (th42 hX (fun x hx => h1 x ((XBOOLE_0.def5 A1 A2 x).mp hx).1)
    (fun x hx => h2 x ((XBOOLE_0.def5 A2 A1 x).mp hx).1)).mpr
  refine ⟨A1, A2, h1, h2,
    fun x hx => ((XBOOLE_0.def5 A1 A2 x).mp hx).1,
    fun x hx => ((XBOOLE_0.def5 A2 A1 x).mp hx).1,
    misses_iff.mpr fun x hx1 hx21 => ((XBOOLE_0.def5 A2 A1 x).mp hx21).2 hx1,
    misses_iff.mpr fun x hx2 hx12 => ((XBOOLE_0.def5 A1 A2 x).mp hx12).2 hx2,
    h1cl, h2cl⟩

/-- Mizar `TSEP_1:49`: any two open subsets are weakly separated. -/
theorem th49 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A1 A2 : TarskiSet.{u}}
    (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (h1op : PRE_TOPC.isOpen X A1) (h2op : PRE_TOPC.isOpen X A2) :
    areWeaklySeparated X A1 A2 := by
  apply (th44 hX (fun x hx => h1 x ((XBOOLE_0.def5 A1 A2 x).mp hx).1)
    (fun x hx => h2 x ((XBOOLE_0.def5 A2 A1 x).mp hx).1)).mpr
  refine ⟨A1, A2, h1, h2,
    fun x hx => ((XBOOLE_0.def5 A1 A2 x).mp hx).1,
    fun x hx => ((XBOOLE_0.def5 A2 A1 x).mp hx).1,
    misses_iff.mpr fun x hx1 hx21 => ((XBOOLE_0.def5 A2 A1 x).mp hx21).2 hx1,
    misses_iff.mpr fun x hx2 hx12 => ((XBOOLE_0.def5 A1 A2 x).mp hx12).2 hx2,
    h1op, h2op⟩

/-- Mizar `TSEP_1:50`: union with `C` preserves weak separation. -/
theorem th50 {X : TopStruct.{u}} {A1 A2 C : TarskiSet.{u}}
    (hw : areWeaklySeparated X A1 A2) :
    areWeaklySeparated X (A1 ∪ C) (A2 ∪ C) :=
  sep_mono hw
    (fun x hx => by
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨h1, h2⟩
      rcases (XBOOLE_0.def3 A1 C x).mp h1 with hA1 | hC
      · exact (XBOOLE_0.def5 A1 A2 x).mpr ⟨hA1, fun hA2 => h2 ((XBOOLE_0.def3 A2 C x).mpr (Or.inl hA2))⟩
      · exact False.elim (h2 ((XBOOLE_0.def3 A2 C x).mpr (Or.inr hC))))
    (fun x hx => by
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨h1, h2⟩
      rcases (XBOOLE_0.def3 A2 C x).mp h1 with hA2 | hC
      · exact (XBOOLE_0.def5 A2 A1 x).mpr ⟨hA2, fun hA1 => h2 ((XBOOLE_0.def3 A1 C x).mpr (Or.inl hA1))⟩
      · exact False.elim (h2 ((XBOOLE_0.def3 A1 C x).mpr (Or.inr hC))))

/-- Mizar `TSEP_1:51`: enlarging `A1` by `B1 ⊆ A2` and `A2` by `B2 ⊆ A1` preserves weak separation. -/
theorem th51 {X : TopStruct.{u}} {A1 A2 B1 B2 : TarskiSet.{u}}
    (hB1 : B1 ⊆ A2) (hB2 : B2 ⊆ A1) (hw : areWeaklySeparated X A1 A2) :
    areWeaklySeparated X (A1 ∪ B1) (A2 ∪ B2) :=
  sep_mono hw
    (fun x hx => by
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨h1, h2⟩
      rcases (XBOOLE_0.def3 A1 B1 x).mp h1 with hA1 | hxB1
      · exact (XBOOLE_0.def5 A1 A2 x).mpr ⟨hA1, fun hA2 => h2 ((XBOOLE_0.def3 A2 B2 x).mpr (Or.inl hA2))⟩
      · exact False.elim (h2 ((XBOOLE_0.def3 A2 B2 x).mpr (Or.inl (hB1 x hxB1)))))
    (fun x hx => by
      rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨h1, h2⟩
      rcases (XBOOLE_0.def3 A2 B2 x).mp h1 with hA2 | hxB2
      · exact (XBOOLE_0.def5 A2 A1 x).mpr ⟨hA2, fun hA1 => h2 ((XBOOLE_0.def3 A1 B1 x).mpr (Or.inl hA1))⟩
      · exact False.elim (h2 ((XBOOLE_0.def3 A1 B1 x).mpr (Or.inl (hB2 x hxB2)))))

/-- Mizar `TSEP_1:52`: weak separation is preserved under intersection on the left. -/
theorem th52 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A1 A2 B : TarskiSet.{u}}
    (hw1 : areWeaklySeparated X A1 B) (hw2 : areWeaklySeparated X A2 B) :
    areWeaklySeparated X (A1 ∩ A2) B := by
  have heq : B \ (A1 ∩ A2) = (B \ A1) ∪ (B \ A2) := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def4]
    constructor
    · rintro ⟨hxB, hnot⟩
      by_cases h1 : x ∈ A1
      · exact Or.inr ⟨hxB, fun h2 => hnot ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hxB, h1⟩
    · rintro (⟨hxB, hn1⟩ | ⟨hxB, hn2⟩)
      · exact ⟨hxB, fun h => hn1 h.1⟩
      · exact ⟨hxB, fun h => hn2 h.2⟩
  unfold areWeaklySeparated
  rw [heq]
  apply CONNSP_1.areSeparated_symm
  apply (th41 hX).mp
  exact ⟨CONNSP_1.areSeparated_symm (sep_mono hw1
      (fun x hx => by
        rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨h12, hnB⟩
        exact (XBOOLE_0.def5 A1 B x).mpr ⟨((XBOOLE_0.def4 A1 A2 x).mp h12).1, hnB⟩)
      (TARSKI.subset_refl (B \ A1))),
    CONNSP_1.areSeparated_symm (sep_mono hw2
      (fun x hx => by
        rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨h12, hnB⟩
        exact (XBOOLE_0.def5 A2 B x).mpr ⟨((XBOOLE_0.def4 A1 A2 x).mp h12).2, hnB⟩)
      (TARSKI.subset_refl (B \ A2)))⟩

/-- Mizar `TSEP_1:53`: weak separation is preserved under union on the left. -/
theorem th53 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A1 A2 B : TarskiSet.{u}}
    (hw1 : areWeaklySeparated X A1 B) (hw2 : areWeaklySeparated X A2 B) :
    areWeaklySeparated X (A1 ∪ A2) B := by
  have heq : (A1 ∪ A2) \ B = (A1 \ B) ∪ (A2 \ B) := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨h12, hnB⟩ => h12.elim (fun h => Or.inl ⟨h, hnB⟩) (fun h => Or.inr ⟨h, hnB⟩),
      fun h => h.elim (fun ⟨h1, hnB⟩ => ⟨Or.inl h1, hnB⟩) (fun ⟨h2, hnB⟩ => ⟨Or.inr h2, hnB⟩)⟩
  unfold areWeaklySeparated
  rw [heq]
  apply (th41 hX).mp
  exact ⟨sep_mono hw1 (TARSKI.subset_refl (A1 \ B))
      (fun x hx => by
        rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxB, hnu⟩
        exact (XBOOLE_0.def5 B A1 x).mpr ⟨hxB, fun h => hnu ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inl h))⟩),
    sep_mono hw2 (TARSKI.subset_refl (A2 \ B))
      (fun x hx => by
        rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxB, hnu⟩
        exact (XBOOLE_0.def5 B A2 x).mpr ⟨hxB, fun h => hnu ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inr h))⟩)⟩

/-- Mizar `TSEP_1:54`: closed-closed-open decomposition characterization of weak separation. -/
theorem th54 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    areWeaklySeparated X A1 A2 ↔
      ∃ C1 C2 C : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧ C ⊆ X.carrier ∧
        C1 ∩ (A1 ∪ A2) ⊆ A1 ∧ C2 ∩ (A1 ∪ A2) ⊆ A2 ∧ C ∩ (A1 ∪ A2) ⊆ A1 ∩ A2 ∧
        X.carrier = (C1 ∪ C2) ∪ C ∧
        PRE_TOPC.isClosed X C1 ∧ PRE_TOPC.isClosed X C2 ∧ PRE_TOPC.isOpen X C := by
  have h12 : A1 \ A2 ⊆ X.carrier := fun x hx => h1 x ((XBOOLE_0.def5 A1 A2 x).mp hx).1
  have h21 : A2 \ A1 ⊆ X.carrier := fun x hx => h2 x ((XBOOLE_0.def5 A2 A1 x).mp hx).1
  constructor
  · intro hw
    let C1 := PRE_TOPC.Cl X (A1 \ A2)
    let C2 := PRE_TOPC.Cl X (A2 \ A1)
    let C := PRE_TOPC.compl X.toOneSorted (C1 ∪ C2)
    have hC1 : C1 ⊆ X.carrier := PRE_TOPC.Cl_isSubset X (A1 \ A2)
    have hC2 : C2 ⊆ X.carrier := PRE_TOPC.Cl_isSubset X (A2 \ A1)
    have hC1cl : PRE_TOPC.isClosed X C1 := isClosed_cl hX h12
    have hC2cl : PRE_TOPC.isClosed X C2 := isClosed_cl hX h21
    refine ⟨C1, C2, C, hC1, hC2, fun x hx => (compl_iff.mp hx).1, ?_, ?_, ?_, ?_, hC1cl, hC2cl,
      isOpen_compl_of_isClosed (isClosed_union hX hC1 hC2 hC1cl hC2cl)⟩
    · intro x hx
      rcases (XBOOLE_0.def4 C1 (A1 ∪ A2) x).mp hx with ⟨hxC1, hxu⟩
      rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hx1 | hx2
      · exact hx1
      · by_cases hx1 : x ∈ A1
        · exact hx1
        · exact False.elim (misses_iff.mp hw.1 x hxC1 ((XBOOLE_0.def5 A2 A1 x).mpr ⟨hx2, hx1⟩))
    · intro x hx
      rcases (XBOOLE_0.def4 C2 (A1 ∪ A2) x).mp hx with ⟨hxC2, hxu⟩
      rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hx1 | hx2
      · by_cases hx2 : x ∈ A2
        · exact hx2
        · exact False.elim (misses_iff.mp hw.2 x ((XBOOLE_0.def5 A1 A2 x).mpr ⟨hx1, hx2⟩) hxC2)
      · exact hx2
    · intro x hx
      rcases (XBOOLE_0.def4 C (A1 ∪ A2) x).mp hx with ⟨hxC, hxu⟩
      have hn12 := (compl_iff.mp hxC).2
      have hnC1 : x ∉ C1 := fun h => hn12 ((XBOOLE_0.def3 C1 C2 x).mpr (Or.inl h))
      have hnC2 : x ∉ C2 := fun h => hn12 ((XBOOLE_0.def3 C1 C2 x).mpr (Or.inr h))
      rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hx1 | hx2
      · by_cases hx2 : x ∈ A2
        · exact (XBOOLE_0.def4 A1 A2 x).mpr ⟨hx1, hx2⟩
        · exact False.elim (hnC1 (PRE_TOPC.th18 h12 x ((XBOOLE_0.def5 A1 A2 x).mpr ⟨hx1, hx2⟩)))
      · by_cases hx1 : x ∈ A1
        · exact (XBOOLE_0.def4 A1 A2 x).mpr ⟨hx1, hx2⟩
        · exact False.elim (hnC2 (PRE_TOPC.th18 h21 x ((XBOOLE_0.def5 A2 A1 x).mpr ⟨hx2, hx1⟩)))
    · apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, compl_iff]
      constructor
      · intro hx
        by_cases h12x : x ∈ C1 ∪ C2
        · exact Or.inl h12x
        · exact Or.inr ⟨hx, h12x⟩
      · rintro (h12x | ⟨hx, _⟩)
        · exact ((XBOOLE_0.def3 C1 C2 x).mp h12x).elim (hC1 x) (hC2 x)
        · exact hx
  · rintro ⟨C1, C2, C, hC1, hC2, _, hsub1, hsub2, hsubC, hcov, hC1cl, hC2cl, _⟩
    apply (th42 hX h12 h21).mpr
    refine ⟨C1, C2, hC1, hC2, ?_, ?_, ?_, ?_, hC1cl, hC2cl⟩
    · intro x hx
      rcases (XBOOLE_0.def5 A1 A2 x).mp hx with ⟨hx1, hnx2⟩
      have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h1 x hx1
      rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
      · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
        · exact hxC1
        · exact False.elim (hnx2 (hsub2 x ((XBOOLE_0.def4 C2 _ x).mpr ⟨hxC2, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩)))
      · exact False.elim (hnx2 ((XBOOLE_0.def4 A1 A2 x).mp
          (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩))).2)
    · intro x hx
      rcases (XBOOLE_0.def5 A2 A1 x).mp hx with ⟨hx2, hnx1⟩
      have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h2 x hx2
      rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
      · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
        · exact False.elim (hnx1 (hsub1 x ((XBOOLE_0.def4 C1 _ x).mpr ⟨hxC1, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩)))
        · exact hxC2
      · exact False.elim (hnx1 ((XBOOLE_0.def4 A1 A2 x).mp
          (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩))).1)
    · exact misses_iff.mpr fun x hxC1 hx21 =>
        ((XBOOLE_0.def5 A2 A1 x).mp hx21).2
          (hsub1 x ((XBOOLE_0.def4 C1 _ x).mpr ⟨hxC1, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr ((XBOOLE_0.def5 A2 A1 x).mp hx21).1)⟩))
    · exact misses_iff.mpr fun x hxC2 hx12 =>
        ((XBOOLE_0.def5 A1 A2 x).mp hx12).2
          (hsub2 x ((XBOOLE_0.def4 C2 _ x).mpr ⟨hxC2, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl ((XBOOLE_0.def5 A1 A2 x).mp hx12).1)⟩))

/-- Mizar `TSEP_1:55`: nonempty closed-closed-(open) decomposition for incomparable weakly separated subsets. -/
theorem th55 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hw : areWeaklySeparated X A1 A2) (hn12 : ¬ A1 ⊆ A2) (hn21 : ¬ A2 ⊆ A1) :
    ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
      C1 ≠ (∅ : TarskiSet.{u}) ∧ C2 ≠ (∅ : TarskiSet.{u}) ∧
      PRE_TOPC.isClosed X C1 ∧ PRE_TOPC.isClosed X C2 ∧
      C1 ∩ (A1 ∪ A2) ⊆ A1 ∧ C2 ∩ (A1 ∪ A2) ⊆ A2 ∧
      (A1 ∪ A2 ⊆ C1 ∪ C2 ∨
        ∃ C : TarskiSet.{u}, C ⊆ X.carrier ∧ C ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isOpen X C ∧ C ∩ (A1 ∪ A2) ⊆ A1 ∩ A2 ∧ X.carrier = (C1 ∪ C2) ∪ C) := by
  rcases (th54 hX h1 h2).mp hw with ⟨C1, C2, C, hC1, hC2, hC, hsub1, hsub2, hsubC, hcov, hC1cl, hC2cl, hCop⟩
  have hC1ne : C1 ≠ (∅ : TarskiSet.{u}) := by
    have ⟨x, hx1, hnx2⟩ : ∃ x, x ∈ A1 ∧ x ∉ A2 :=
      Classical.byContradiction fun h => hn12 fun x hx1 =>
        Classical.byContradiction fun hnx2 => h ⟨x, hx1, hnx2⟩
    have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h1 x hx1
    rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
    · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
      · exact mem_implies_nonempty hxC1
      · exact False.elim (hnx2 (hsub2 x ((XBOOLE_0.def4 C2 _ x).mpr ⟨hxC2, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩)))
    · exact False.elim (hnx2 ((XBOOLE_0.def4 A1 A2 x).mp
        (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩))).2)
  have hC2ne : C2 ≠ (∅ : TarskiSet.{u}) := by
    have ⟨x, hx2, hnx1⟩ : ∃ x, x ∈ A2 ∧ x ∉ A1 :=
      Classical.byContradiction fun h => hn21 fun x hx2 =>
        Classical.byContradiction fun hnx1 => h ⟨x, hx2, hnx1⟩
    have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h2 x hx2
    rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
    · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
      · exact False.elim (hnx1 (hsub1 x ((XBOOLE_0.def4 C1 _ x).mpr ⟨hxC1, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩)))
      · exact mem_implies_nonempty hxC2
    · exact False.elim (hnx1 ((XBOOLE_0.def4 A1 A2 x).mp
        (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩))).1)
  refine ⟨C1, C2, hC1, hC2, hC1ne, hC2ne, hC1cl, hC2cl, hsub1, hsub2, ?_⟩
  by_cases hCem : C = (∅ : TarskiSet.{u})
  · left
    intro x hxu
    have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ (((XBOOLE_0.def3 A1 A2 x).mp hxu).elim (h1 x) (h2 x))
    rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with h | h
    · exact h
    · exact False.elim (not_mem_empty x (hCem ▸ h))
  · exact Or.inr ⟨C, hC, hCem, hCop, hsubC, hcov⟩

/-- Mizar `TSEP_1:56`: covering case of `TSEP_1:54`. -/
theorem th56 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hcov : A1 ∪ A2 = X.carrier) :
    areWeaklySeparated X A1 A2 ↔
      ∃ C1 C2 C : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧ C ⊆ X.carrier ∧
        A1 ∪ A2 = (C1 ∪ C2) ∪ C ∧ C1 ⊆ A1 ∧ C2 ⊆ A2 ∧ C ⊆ A1 ∩ A2 ∧
        PRE_TOPC.isClosed X C1 ∧ PRE_TOPC.isClosed X C2 ∧ PRE_TOPC.isOpen X C := by
  rw [th54 hX h1 h2]
  have hint : ∀ S : TarskiSet.{u}, S ⊆ X.carrier → S ∩ (A1 ∪ A2) = S := fun S hS => by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, hcov]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hS x hx⟩⟩
  constructor
  · rintro ⟨C1, C2, C, hC1, hC2, hC, hs1, hs2, hsC, hx, h1c, h2c, hCo⟩
    rw [hint C1 hC1] at hs1; rw [hint C2 hC2] at hs2; rw [hint C hC] at hsC
    exact ⟨C1, C2, C, hC1, hC2, hC, hcov.trans hx, hs1, hs2, hsC, h1c, h2c, hCo⟩
  · rintro ⟨C1, C2, C, hC1, hC2, hC, hx, hs1, hs2, hsC, h1c, h2c, hCo⟩
    refine ⟨C1, C2, C, hC1, hC2, hC, ?_, ?_, ?_, hcov.symm.trans hx, h1c, h2c, hCo⟩
    · rw [hint C1 hC1]; exact hs1
    · rw [hint C2 hC2]; exact hs2
    · rw [hint C hC]; exact hsC

/-- Mizar `TSEP_1:57`: covering case of `TSEP_1:55`. -/
theorem th57 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hcov : A1 ∪ A2 = X.carrier) (hw : areWeaklySeparated X A1 A2)
    (hn12 : ¬ A1 ⊆ A2) (hn21 : ¬ A2 ⊆ A1) :
    ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
      C1 ≠ (∅ : TarskiSet.{u}) ∧ C2 ≠ (∅ : TarskiSet.{u}) ∧
      PRE_TOPC.isClosed X C1 ∧ PRE_TOPC.isClosed X C2 ∧
      C1 ⊆ A1 ∧ C2 ⊆ A2 ∧
      (A1 ∪ A2 = C1 ∪ C2 ∨
        ∃ C : TarskiSet.{u}, C ⊆ X.carrier ∧ C ≠ (∅ : TarskiSet.{u}) ∧
          A1 ∪ A2 = (C1 ∪ C2) ∪ C ∧ C ⊆ A1 ∩ A2 ∧ PRE_TOPC.isOpen X C) := by
  rcases th55 hX h1 h2 hw hn12 hn21 with ⟨C1, C2, hC1, hC2, h1ne, h2ne, h1c, h2c, hs1, hs2, hdisj⟩
  have hint : ∀ S : TarskiSet.{u}, S ⊆ X.carrier → S ∩ (A1 ∪ A2) = S := fun S hS => by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, hcov]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hS x hx⟩⟩
  rw [hint C1 hC1] at hs1; rw [hint C2 hC2] at hs2
  refine ⟨C1, C2, hC1, hC2, h1ne, h2ne, h1c, h2c, hs1, hs2, ?_⟩
  rcases hdisj with hsub | ⟨C, hC, hCne, hCo, hsC, hx⟩
  · left
    exact subset_antisymm hsub (fun x hx => ((XBOOLE_0.def3 C1 C2 x).mp hx).elim
      (fun h => (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl (hs1 x h)))
      (fun h => (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr (hs2 x h))))
  · rw [hint C hC] at hsC
    exact Or.inr ⟨C, hC, hCne, hcov.trans hx, hsC, hCo⟩

/-- Mizar `TSEP_1:58`: open-open-closed decomposition characterization of weak separation. -/
theorem th58 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    areWeaklySeparated X A1 A2 ↔
      ∃ C1 C2 C : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧ C ⊆ X.carrier ∧
        C1 ∩ (A1 ∪ A2) ⊆ A1 ∧ C2 ∩ (A1 ∪ A2) ⊆ A2 ∧ C ∩ (A1 ∪ A2) ⊆ A1 ∩ A2 ∧
        X.carrier = (C1 ∪ C2) ∪ C ∧
        PRE_TOPC.isOpen X C1 ∧ PRE_TOPC.isOpen X C2 ∧ PRE_TOPC.isClosed X C := by
  have h12 : A1 \ A2 ⊆ X.carrier := fun x hx => h1 x ((XBOOLE_0.def5 A1 A2 x).mp hx).1
  have h21 : A2 \ A1 ⊆ X.carrier := fun x hx => h2 x ((XBOOLE_0.def5 A2 A1 x).mp hx).1
  constructor
  · intro hw
    let C1 := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (A2 \ A1))
    let C2 := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X (A1 \ A2))
    let C := PRE_TOPC.Cl X (A1 \ A2) ∩ PRE_TOPC.Cl X (A2 \ A1)
    have hC1 : C1 ⊆ X.carrier := fun x hx => (compl_iff.mp hx).1
    have hC2 : C2 ⊆ X.carrier := fun x hx => (compl_iff.mp hx).1
    have hC : C ⊆ X.carrier := fun x hx => PRE_TOPC.Cl_isSubset X (A1 \ A2) x ((XBOOLE_0.def4 _ _ x).mp hx).1
    refine ⟨C1, C2, C, hC1, hC2, hC, ?_, ?_, ?_, ?_,
      isOpen_compl_of_isClosed (isClosed_cl hX h21),
      isOpen_compl_of_isClosed (isClosed_cl hX h12),
      isClosed_inter hX (PRE_TOPC.Cl_isSubset X (A1 \ A2)) (PRE_TOPC.Cl_isSubset X (A2 \ A1))
        (isClosed_cl hX h12) (isClosed_cl hX h21)⟩
    · intro x hx
      rcases (XBOOLE_0.def4 C1 (A1 ∪ A2) x).mp hx with ⟨hxC1, hxu⟩
      rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hx1 | hx2
      · exact hx1
      · by_cases hx1 : x ∈ A1
        · exact hx1
        · exact False.elim ((compl_iff.mp hxC1).2 (PRE_TOPC.th18 h21 x ((XBOOLE_0.def5 A2 A1 x).mpr ⟨hx2, hx1⟩)))
    · intro x hx
      rcases (XBOOLE_0.def4 C2 (A1 ∪ A2) x).mp hx with ⟨hxC2, hxu⟩
      rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hx1 | hx2
      · by_cases hx2 : x ∈ A2
        · exact hx2
        · exact False.elim ((compl_iff.mp hxC2).2 (PRE_TOPC.th18 h12 x ((XBOOLE_0.def5 A1 A2 x).mpr ⟨hx1, hx2⟩)))
      · exact hx2
    · intro x hx
      rcases (XBOOLE_0.def4 C (A1 ∪ A2) x).mp hx with ⟨hxC, hxu⟩
      rcases (XBOOLE_0.def4 _ _ x).mp hxC with ⟨hxCl1, hxCl2⟩
      rcases (XBOOLE_0.def3 A1 A2 x).mp hxu with hx1 | hx2
      · by_cases hx2 : x ∈ A2
        · exact (XBOOLE_0.def4 A1 A2 x).mpr ⟨hx1, hx2⟩
        · exact False.elim (misses_iff.mp hw.2 x ((XBOOLE_0.def5 A1 A2 x).mpr ⟨hx1, hx2⟩) hxCl2)
      · by_cases hx1 : x ∈ A1
        · exact (XBOOLE_0.def4 A1 A2 x).mpr ⟨hx1, hx2⟩
        · exact False.elim (misses_iff.mp hw.1 x hxCl1 ((XBOOLE_0.def5 A2 A1 x).mpr ⟨hx2, hx1⟩))
    · apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, XBOOLE_0.def3, compl_iff, compl_iff, XBOOLE_0.def4]
      constructor
      · intro hx
        by_cases hcl2 : x ∈ PRE_TOPC.Cl X (A2 \ A1)
        · by_cases hcl1 : x ∈ PRE_TOPC.Cl X (A1 \ A2)
          · exact Or.inr ⟨hcl1, hcl2⟩
          · exact Or.inl (Or.inr ⟨hx, hcl1⟩)
        · exact Or.inl (Or.inl ⟨hx, hcl2⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hcl1, _⟩)
        · exact hx
        · exact hx
        · exact PRE_TOPC.Cl_isSubset X (A1 \ A2) x hcl1
  · rintro ⟨C1, C2, C, hC1, hC2, _, hsub1, hsub2, hsubC, hcov, hC1op, hC2op, _⟩
    apply (th44 hX h12 h21).mpr
    refine ⟨C1, C2, hC1, hC2, ?_, ?_, ?_, ?_, hC1op, hC2op⟩
    · intro x hx
      rcases (XBOOLE_0.def5 A1 A2 x).mp hx with ⟨hx1, hnx2⟩
      have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h1 x hx1
      rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
      · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
        · exact hxC1
        · exact False.elim (hnx2 (hsub2 x ((XBOOLE_0.def4 C2 _ x).mpr ⟨hxC2, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩)))
      · exact False.elim (hnx2 ((XBOOLE_0.def4 A1 A2 x).mp
          (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩))).2)
    · intro x hx
      rcases (XBOOLE_0.def5 A2 A1 x).mp hx with ⟨hx2, hnx1⟩
      have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h2 x hx2
      rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
      · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
        · exact False.elim (hnx1 (hsub1 x ((XBOOLE_0.def4 C1 _ x).mpr ⟨hxC1, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩)))
        · exact hxC2
      · exact False.elim (hnx1 ((XBOOLE_0.def4 A1 A2 x).mp
          (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩))).1)
    · exact misses_iff.mpr fun x hxC1 hx21 =>
        ((XBOOLE_0.def5 A2 A1 x).mp hx21).2
          (hsub1 x ((XBOOLE_0.def4 C1 _ x).mpr ⟨hxC1, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr ((XBOOLE_0.def5 A2 A1 x).mp hx21).1)⟩))
    · exact misses_iff.mpr fun x hxC2 hx12 =>
        ((XBOOLE_0.def5 A1 A2 x).mp hx12).2
          (hsub2 x ((XBOOLE_0.def4 C2 _ x).mpr ⟨hxC2, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl ((XBOOLE_0.def5 A1 A2 x).mp hx12).1)⟩))

/-- Mizar `TSEP_1:59`: nonempty open-open-(closed) decomposition for incomparable weakly separated subsets. -/
theorem th59 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hw : areWeaklySeparated X A1 A2) (hn12 : ¬ A1 ⊆ A2) (hn21 : ¬ A2 ⊆ A1) :
    ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
      C1 ≠ (∅ : TarskiSet.{u}) ∧ C2 ≠ (∅ : TarskiSet.{u}) ∧
      PRE_TOPC.isOpen X C1 ∧ PRE_TOPC.isOpen X C2 ∧
      C1 ∩ (A1 ∪ A2) ⊆ A1 ∧ C2 ∩ (A1 ∪ A2) ⊆ A2 ∧
      (A1 ∪ A2 ⊆ C1 ∪ C2 ∨
        ∃ C : TarskiSet.{u}, C ⊆ X.carrier ∧ C ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isClosed X C ∧ C ∩ (A1 ∪ A2) ⊆ A1 ∩ A2 ∧ X.carrier = (C1 ∪ C2) ∪ C) := by
  rcases (th58 hX h1 h2).mp hw with ⟨C1, C2, C, hC1, hC2, hC, hsub1, hsub2, hsubC, hcov, hC1op, hC2op, hCcl⟩
  have hC1ne : C1 ≠ (∅ : TarskiSet.{u}) := by
    have ⟨x, hx1, hnx2⟩ : ∃ x, x ∈ A1 ∧ x ∉ A2 :=
      Classical.byContradiction fun h => hn12 fun x hx1 =>
        Classical.byContradiction fun hnx2 => h ⟨x, hx1, hnx2⟩
    have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h1 x hx1
    rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
    · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
      · exact mem_implies_nonempty hxC1
      · exact False.elim (hnx2 (hsub2 x ((XBOOLE_0.def4 C2 _ x).mpr ⟨hxC2, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩)))
    · exact False.elim (hnx2 ((XBOOLE_0.def4 A1 A2 x).mp
        (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1)⟩))).2)
  have hC2ne : C2 ≠ (∅ : TarskiSet.{u}) := by
    have ⟨x, hx2, hnx1⟩ : ∃ x, x ∈ A2 ∧ x ∉ A1 :=
      Classical.byContradiction fun h => hn21 fun x hx2 =>
        Classical.byContradiction fun hnx1 => h ⟨x, hx2, hnx1⟩
    have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ h2 x hx2
    rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with hx12 | hxC
    · rcases (XBOOLE_0.def3 C1 C2 x).mp hx12 with hxC1 | hxC2
      · exact False.elim (hnx1 (hsub1 x ((XBOOLE_0.def4 C1 _ x).mpr ⟨hxC1, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩)))
      · exact mem_implies_nonempty hxC2
    · exact False.elim (hnx1 ((XBOOLE_0.def4 A1 A2 x).mp
        (hsubC x ((XBOOLE_0.def4 C _ x).mpr ⟨hxC, (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2)⟩))).1)
  refine ⟨C1, C2, hC1, hC2, hC1ne, hC2ne, hC1op, hC2op, hsub1, hsub2, ?_⟩
  by_cases hCem : C = (∅ : TarskiSet.{u})
  · left
    intro x hxu
    have hxX : x ∈ (C1 ∪ C2) ∪ C := hcov ▸ (((XBOOLE_0.def3 A1 A2 x).mp hxu).elim (h1 x) (h2 x))
    rcases (XBOOLE_0.def3 (C1 ∪ C2) C x).mp hxX with h | h
    · exact h
    · exact False.elim (not_mem_empty x (hCem ▸ h))
  · exact Or.inr ⟨C, hC, hCem, hCcl, hsubC, hcov⟩

/-- Mizar `TSEP_1:60`: covering case of `TSEP_1:58`. -/
theorem th60 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hcov : A1 ∪ A2 = X.carrier) :
    areWeaklySeparated X A1 A2 ↔
      ∃ C1 C2 C : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧ C ⊆ X.carrier ∧
        A1 ∪ A2 = (C1 ∪ C2) ∪ C ∧ C1 ⊆ A1 ∧ C2 ⊆ A2 ∧ C ⊆ A1 ∩ A2 ∧
        PRE_TOPC.isOpen X C1 ∧ PRE_TOPC.isOpen X C2 ∧ PRE_TOPC.isClosed X C := by
  rw [th58 hX h1 h2]
  have hint : ∀ S : TarskiSet.{u}, S ⊆ X.carrier → S ∩ (A1 ∪ A2) = S := fun S hS => by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, hcov]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hS x hx⟩⟩
  constructor
  · rintro ⟨C1, C2, C, hC1, hC2, hC, hs1, hs2, hsC, hx, h1o, h2o, hCc⟩
    rw [hint C1 hC1] at hs1; rw [hint C2 hC2] at hs2; rw [hint C hC] at hsC
    exact ⟨C1, C2, C, hC1, hC2, hC, hcov.trans hx, hs1, hs2, hsC, h1o, h2o, hCc⟩
  · rintro ⟨C1, C2, C, hC1, hC2, hC, hx, hs1, hs2, hsC, h1o, h2o, hCc⟩
    refine ⟨C1, C2, C, hC1, hC2, hC, ?_, ?_, ?_, hcov.symm.trans hx, h1o, h2o, hCc⟩
    · rw [hint C1 hC1]; exact hs1
    · rw [hint C2 hC2]; exact hs2
    · rw [hint C hC]; exact hsC

/-- Mizar `TSEP_1:61`: covering case of `TSEP_1:59`. -/
theorem th61 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier)
    (hcov : A1 ∪ A2 = X.carrier) (hw : areWeaklySeparated X A1 A2)
    (hn12 : ¬ A1 ⊆ A2) (hn21 : ¬ A2 ⊆ A1) :
    ∃ C1 C2 : TarskiSet.{u}, C1 ⊆ X.carrier ∧ C2 ⊆ X.carrier ∧
      C1 ≠ (∅ : TarskiSet.{u}) ∧ C2 ≠ (∅ : TarskiSet.{u}) ∧
      PRE_TOPC.isOpen X C1 ∧ PRE_TOPC.isOpen X C2 ∧
      C1 ⊆ A1 ∧ C2 ⊆ A2 ∧
      (A1 ∪ A2 = C1 ∪ C2 ∨
        ∃ C : TarskiSet.{u}, C ⊆ X.carrier ∧ C ≠ (∅ : TarskiSet.{u}) ∧
          A1 ∪ A2 = (C1 ∪ C2) ∪ C ∧ C ⊆ A1 ∩ A2 ∧ PRE_TOPC.isClosed X C) := by
  rcases th59 hX h1 h2 hw hn12 hn21 with ⟨C1, C2, hC1, hC2, h1ne, h2ne, h1o, h2o, hs1, hs2, hdisj⟩
  have hint : ∀ S : TarskiSet.{u}, S ⊆ X.carrier → S ∩ (A1 ∪ A2) = S := fun S hS => by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, hcov]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hS x hx⟩⟩
  rw [hint C1 hC1] at hs1; rw [hint C2 hC2] at hs2
  refine ⟨C1, C2, hC1, hC2, h1ne, h2ne, h1o, h2o, hs1, hs2, ?_⟩
  rcases hdisj with hsub | ⟨C, hC, hCne, hCc, hsC, hx⟩
  · left
    exact subset_antisymm hsub (fun x hx => ((XBOOLE_0.def3 C1 C2 x).mp hx).elim
      (fun h => (XBOOLE_0.def3 A1 A2 x).mpr (Or.inl (hs1 x h)))
      (fun h => (XBOOLE_0.def3 A1 A2 x).mpr (Or.inr (hs2 x h))))
  · rw [hint C hC] at hsC
    exact Or.inr ⟨C, hC, hCne, hcov.trans hx, hsC, hCc⟩

/-- Mizar `TSEP_1:62`: separation characterized via weakly separated supersets `B1, B2`. -/
theorem th62 {X : TopStruct.{u}} {A1 A2 : TarskiSet.{u}}
    (h1 : A1 ⊆ X.carrier) (h2 : A2 ⊆ X.carrier) :
    CONNSP_1.areSeparated X A1 A2 ↔
      ∃ B1 B2 : TarskiSet.{u}, B1 ⊆ X.carrier ∧ B2 ⊆ X.carrier ∧
        areWeaklySeparated X B1 B2 ∧ A1 ⊆ B1 ∧ A2 ⊆ B2 ∧
        XBOOLE_0.misses (B1 ∩ B2) (A1 ∪ A2) := by
  constructor
  · intro hsep
    have hm := CONNSP_1.th1 h1 hsep
    refine ⟨A1, A2, h1, h2, ((th46 h1).mpr hsep).2, TARSKI.subset_refl A1, TARSKI.subset_refl A2, ?_⟩
    exact misses_iff.mpr fun x hx _ => misses_iff.mp hm x ((XBOOLE_0.def4 A1 A2 x).mp hx).1 ((XBOOLE_0.def4 A1 A2 x).mp hx).2
  · rintro ⟨B1, B2, _, _, hw, hA1, hA2, hm⟩
    exact sep_mono hw
      (fun x hx1 => (XBOOLE_0.def5 B1 B2 x).mpr ⟨hA1 x hx1, fun hxB2 =>
        misses_iff.mp hm x ((XBOOLE_0.def4 B1 B2 x).mpr ⟨hA1 x hx1, hxB2⟩)
          ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inl hx1))⟩)
      (fun x hx2 => (XBOOLE_0.def5 B2 B1 x).mpr ⟨hA2 x hx2, fun hxB1 =>
        misses_iff.mp hm x ((XBOOLE_0.def4 B1 B2 x).mpr ⟨hxB1, hA2 x hx2⟩)
          ((XBOOLE_0.def3 A1 A2 x).mpr (Or.inr hx2))⟩)


-- ============================================================================
-- 4. Separated and Weakly Separated Subspaces (Def6–Def7, Th63–Th93)
-- ============================================================================

/-- Mizar `TSEP_1:def 6`: `X1, X2 are_separated` subspaces of `X`. -/
def areSeparatedSubSpaces (X X1 X2 : TopStruct.{u}) : Prop :=
  ∀ A1 A2, A1 ⊆ X.carrier → A2 ⊆ X.carrier → A1 = X1.carrier → A2 = X2.carrier →
    CONNSP_1.areSeparated X A1 A2

theorem areSeparatedSubSpaces_iff {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    areSeparatedSubSpaces X X1 X2 ↔ CONNSP_1.areSeparated X X1.carrier X2.carrier :=
  ⟨fun h => h X1.carrier X2.carrier h1.1 h2.1 rfl rfl,
   fun h _ _ _ _ he1 he2 => he1.symm ▸ he2.symm ▸ h⟩

theorem areSeparatedSubSpaces_symm {X X1 X2 : TopStruct.{u}}
    (h : areSeparatedSubSpaces X X1 X2) : areSeparatedSubSpaces X X2 X1 :=
  fun A2 A1 h2 h1 he2 he1 => CONNSP_1.areSeparated_symm (h A1 A2 h1 h2 he1 he2)

/-- Mizar `TSEP_1:63`: separated subspaces are disjoint. -/
theorem th63 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hsep : areSeparatedSubSpaces X X1 X2) :
    missesSubSpace X1.toOneSorted X2.toOneSorted :=
  CONNSP_1.th1 h1.1 ((areSeparatedSubSpaces_iff h1 h2).mp hsep)

/-- Mizar `TSEP_1:64`: two closed subspaces are disjoint iff separated. -/
theorem th64 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2) :
    missesSubSpace X1.toOneSorted X2.toOneSorted ↔ areSeparatedSubSpaces X X1 X2 := by
  rw [areSeparatedSubSpaces_iff h1 h2]
  exact th34 h1.1 h2.1 ((th11 h1 rfl).mp h1cl) ((th11 h2 rfl).mp h2cl)

/-- Mizar `TSEP_1:65`: if `X = X1 union X2` and `X1, X2` are separated, `X1` is closed in `X`. -/
theorem th65 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = subspaceUnion X X1 X2) (hsep : areSeparatedSubSpaces X X1 X2) :
    BORSUK_1.isClosedSubSpace X X1 := by
  have hcar : X1.carrier ∪ X2.carrier = X.carrier := congrArg (fun T => T.carrier) hu.symm
  have hucl : PRE_TOPC.isClosed X (X1.carrier ∪ X2.carrier) :=
    hcar.symm ▸ (BORSUK_1.self_isClosedSubSpace hX).2
  exact (th11 h1 rfl).mpr (th35 hX h1.1 h2.1 hucl ((areSeparatedSubSpaces_iff h1 h2).mp hsep)).1

/-- Mizar `TSEP_1:66`: if `X1 union X2` is closed and `X1, X2` are separated, `X1` is closed. -/
theorem th66 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hucl : BORSUK_1.isClosedSubSpace X (subspaceUnion X X1 X2))
    (hsep : areSeparatedSubSpaces X X1 X2) :
    BORSUK_1.isClosedSubSpace X X1 :=
  (th11 h1 rfl).mpr (th35 hX h1.1 h2.1
    ((th11 (subspaceUnion_isSubSpace h1 h2) rfl).mp hucl)
    ((areSeparatedSubSpaces_iff h1 h2).mp hsep)).1

/-- Mizar `TSEP_1:67`: two open subspaces are disjoint iff separated. -/
theorem th67 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : isOpenSubSpace X X1) (h2op : isOpenSubSpace X X2) :
    missesSubSpace X1.toOneSorted X2.toOneSorted ↔ areSeparatedSubSpaces X X1 X2 := by
  rw [areSeparatedSubSpaces_iff h1 h2]
  exact th37 hX h1.1 h2.1 ((th16 h1 rfl).mp h1op) ((th16 h2 rfl).mp h2op)

/-- Mizar `TSEP_1:68`: if `X = X1 union X2` and `X1, X2` are separated, `X1` is open in `X`. -/
theorem th68 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = subspaceUnion X X1 X2) (hsep : areSeparatedSubSpaces X X1 X2) :
    isOpenSubSpace X X1 := by
  have hcar : X1.carrier ∪ X2.carrier = X.carrier := congrArg (fun T => T.carrier) hu.symm
  have huop : PRE_TOPC.isOpen X (X1.carrier ∪ X2.carrier) := hcar.symm ▸ hX.1
  exact (th16 h1 rfl).mpr (th38 hX h1.1 h2.1 huop ((areSeparatedSubSpaces_iff h1 h2).mp hsep)).1

/-- Mizar `TSEP_1:69`: if `X1 union X2` is open and `X1, X2` are separated, `X1` is open. -/
theorem th69 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (huop : isOpenSubSpace X (subspaceUnion X X1 X2))
    (hsep : areSeparatedSubSpaces X X1 X2) :
    isOpenSubSpace X X1 :=
  (th16 h1 rfl).mpr (th38 hX h1.1 h2.1
    ((th16 (subspaceUnion_isSubSpace h1 h2) rfl).mp huop)
    ((areSeparatedSubSpaces_iff h1 h2).mp hsep)).1

/-- Mizar `TSEP_1:70`: meeting separated subspaces with `Y` preserves separation. -/
theorem th70 {X Y X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) (_hY : PRE_TOPC.isSubSpace Y X)
    (hsep : areSeparatedSubSpaces X X1 X2) :
    areSeparatedSubSpaces X (subspaceMeet X X1 Y) (subspaceMeet X X2 Y) ∧
    areSeparatedSubSpaces X (subspaceMeet X Y X1) (subspaceMeet X Y X2) := by
  have hs := th39 (C := Y.carrier) ((areSeparatedSubSpaces_iff h1 h2).mp hsep)
  refine ⟨(areSeparatedSubSpaces_iff (subspaceMeet_isSubSpace h1) (subspaceMeet_isSubSpace h2)).mpr hs, ?_⟩
  rw [(th26 X Y X1 Y).1, (th26 X Y X2 Y).1]
  exact (areSeparatedSubSpaces_iff (subspaceMeet_isSubSpace h1) (subspaceMeet_isSubSpace h2)).mpr hs

/-- Mizar `TSEP_1:71`: subspaces of separated subspaces are separated. -/
theorem th71 {X X1 X2 Y1 Y2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hY1 : PRE_TOPC.isSubSpace Y1 X1) (hY2 : PRE_TOPC.isSubSpace Y2 X2)
    (hsep : areSeparatedSubSpaces X X1 X2) :
    areSeparatedSubSpaces X Y1 Y2 :=
  (areSeparatedSubSpaces_iff (th7 h1 hY1) (th7 h2 hY2)).mpr
    (sep_mono ((areSeparatedSubSpaces_iff h1 h2).mp hsep) hY1.1 hY2.1)

/-- Mizar `TSEP_1:72`: if `X1, Y` are separated then `X1 meet X2, Y` are separated. -/
theorem th72 {X X1 X2 Y : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) (hY : PRE_TOPC.isSubSpace Y X)
    (hsep : areSeparatedSubSpaces X X1 Y) :
    areSeparatedSubSpaces X (subspaceMeet X X1 X2) Y :=
  th71 h1 hY (th27 h1 h2).1 (th2 Y) hsep

/-- Mizar `TSEP_1:73`: `X1, Y` and `X2, Y` are separated iff `X1 union X2, Y` are separated. -/
theorem th73 {X X1 X2 Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) (hY : PRE_TOPC.isSubSpace Y X) :
    (areSeparatedSubSpaces X X1 Y ∧ areSeparatedSubSpaces X X2 Y) ↔
      areSeparatedSubSpaces X (subspaceUnion X X1 X2) Y := by
  rw [areSeparatedSubSpaces_iff h1 hY, areSeparatedSubSpaces_iff h2 hY,
      areSeparatedSubSpaces_iff (subspaceUnion_isSubSpace h1 h2) hY]
  exact th41 hX

/-- Mizar `TSEP_1:74`: subspace separation characterized by closed superspaces missing the other. -/
theorem th74 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : X2.carrier ≠ (∅ : TarskiSet.{u})) :
    areSeparatedSubSpaces X X1 X2 ↔
      ∃ Y1 Y2 : TopStruct.{u},
        PRE_TOPC.isSubSpace Y1 X ∧ BORSUK_1.isClosedSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace Y2 X ∧ BORSUK_1.isClosedSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace X1 Y1 ∧ PRE_TOPC.isSubSpace X2 Y2 ∧
        missesSubSpace Y1.toOneSorted X2.toOneSorted ∧ missesSubSpace Y2.toOneSorted X1.toOneSorted := by
  rw [areSeparatedSubSpaces_iff h1 h2, th42 hX h1.1 h2.1]
  constructor
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm1, hm2, h1cl, h2cl⟩
    have hC1ne : C1 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h1ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA1 x hx)
    have hC2ne : C2 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h2ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA2 x hx)
    rcases th15 hC1 hC1ne h1cl with ⟨Y1, hY1, hY1cl, hY1ne, hY1c⟩
    rcases th15 hC2 hC2ne h2cl with ⟨Y2, hY2, hY2cl, hY2ne, hY2c⟩
    exact ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne,
      (th4 h1 hY1).mp (hY1c ▸ hA1), (th4 h2 hY2).mp (hY2c ▸ hA2),
      (by unfold missesSubSpace; rw [← hY1c]; exact hm1), (by unfold missesSubSpace; rw [← hY2c]; exact hm2)⟩
  · rintro ⟨Y1, Y2, hY1, hY1cl, _, hY2, hY2cl, _, h1Y1, h2Y2, hm1, hm2⟩
    exact ⟨Y1.carrier, Y2.carrier, hY1.1, hY2.1, h1Y1.1, h2Y2.1, hm1, hm2,
      (th11 hY1 rfl).mp hY1cl, (th11 hY2 rfl).mp hY2cl⟩

/-- Mizar `TSEP_1:75`: subspace separation via closed superspaces with `Y1 misses Y2 ∨ Y1 meet Y2 misses X1 union X2`. -/
theorem th75 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : X2.carrier ≠ (∅ : TarskiSet.{u})) :
    areSeparatedSubSpaces X X1 X2 ↔
      ∃ Y1 Y2 : TopStruct.{u},
        PRE_TOPC.isSubSpace Y1 X ∧ BORSUK_1.isClosedSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace Y2 X ∧ BORSUK_1.isClosedSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace X1 Y1 ∧ PRE_TOPC.isSubSpace X2 Y2 ∧
        (missesSubSpace Y1.toOneSorted Y2.toOneSorted ∨
          missesSubSpace (subspaceMeet X Y1 Y2).toOneSorted (subspaceUnion X X1 X2).toOneSorted) := by
  rw [areSeparatedSubSpaces_iff h1 h2, th43 hX h1.1 h2.1]
  constructor
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm, h1cl, h2cl⟩
    have hC1ne : C1 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h1ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA1 x hx)
    have hC2ne : C2 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h2ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA2 x hx)
    rcases th15 hC1 hC1ne h1cl with ⟨Y1, hY1, hY1cl, hY1ne, hY1c⟩
    rcases th15 hC2 hC2ne h2cl with ⟨Y2, hY2, hY2cl, hY2ne, hY2c⟩
    refine ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne,
      (th4 h1 hY1).mp (hY1c ▸ hA1), (th4 h2 hY2).mp (hY2c ▸ hA2), Or.inr ?_⟩
    unfold missesSubSpace; simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY1c, ← hY2c]; exact hm
  · rintro ⟨Y1, Y2, hY1, hY1cl, _, hY2, hY2cl, _, h1Y1, h2Y2, hdisj⟩
    refine ⟨Y1.carrier, Y2.carrier, hY1.1, hY2.1, h1Y1.1, h2Y2.1, ?_,
      (th11 hY1 rfl).mp hY1cl, (th11 hY2 rfl).mp hY2cl⟩
    rcases hdisj with hm12 | hm
    · exact misses_iff.mpr fun x hx _ =>
        misses_iff.mp hm12 x ((XBOOLE_0.def4 _ _ x).mp hx).1 ((XBOOLE_0.def4 _ _ x).mp hx).2
    · exact hm

/-- Mizar `TSEP_1:76`: subspace separation characterized by open superspaces missing the other. -/
theorem th76 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : X2.carrier ≠ (∅ : TarskiSet.{u})) :
    areSeparatedSubSpaces X X1 X2 ↔
      ∃ Y1 Y2 : TopStruct.{u},
        PRE_TOPC.isSubSpace Y1 X ∧ isOpenSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace Y2 X ∧ isOpenSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace X1 Y1 ∧ PRE_TOPC.isSubSpace X2 Y2 ∧
        missesSubSpace Y1.toOneSorted X2.toOneSorted ∧ missesSubSpace Y2.toOneSorted X1.toOneSorted := by
  rw [areSeparatedSubSpaces_iff h1 h2, th44 hX h1.1 h2.1]
  constructor
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm1, hm2, h1op, h2op⟩
    have hC1ne : C1 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h1ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA1 x hx)
    have hC2ne : C2 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h2ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA2 x hx)
    rcases th20 hC1 hC1ne h1op with ⟨Y1, hY1, hY1op, hY1ne, hY1c⟩
    rcases th20 hC2 hC2ne h2op with ⟨Y2, hY2, hY2op, hY2ne, hY2c⟩
    exact ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne,
      (th4 h1 hY1).mp (hY1c ▸ hA1), (th4 h2 hY2).mp (hY2c ▸ hA2),
      (by unfold missesSubSpace; rw [← hY1c]; exact hm1), (by unfold missesSubSpace; rw [← hY2c]; exact hm2)⟩
  · rintro ⟨Y1, Y2, hY1, hY1op, _, hY2, hY2op, _, h1Y1, h2Y2, hm1, hm2⟩
    exact ⟨Y1.carrier, Y2.carrier, hY1.1, hY2.1, h1Y1.1, h2Y2.1, hm1, hm2,
      (th16 hY1 rfl).mp hY1op, (th16 hY2 rfl).mp hY2op⟩

/-- Mizar `TSEP_1:77`: subspace separation via open superspaces with `Y1 misses Y2 ∨ Y1 meet Y2 misses X1 union X2`. -/
theorem th77 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : X2.carrier ≠ (∅ : TarskiSet.{u})) :
    areSeparatedSubSpaces X X1 X2 ↔
      ∃ Y1 Y2 : TopStruct.{u},
        PRE_TOPC.isSubSpace Y1 X ∧ isOpenSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace Y2 X ∧ isOpenSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace X1 Y1 ∧ PRE_TOPC.isSubSpace X2 Y2 ∧
        (missesSubSpace Y1.toOneSorted Y2.toOneSorted ∨
          missesSubSpace (subspaceMeet X Y1 Y2).toOneSorted (subspaceUnion X X1 X2).toOneSorted) := by
  rw [areSeparatedSubSpaces_iff h1 h2, th45 hX h1.1 h2.1]
  constructor
  · rintro ⟨C1, C2, hC1, hC2, hA1, hA2, hm, h1op, h2op⟩
    have hC1ne : C1 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h1ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA1 x hx)
    have hC2ne : C2 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h2ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA2 x hx)
    rcases th20 hC1 hC1ne h1op with ⟨Y1, hY1, hY1op, hY1ne, hY1c⟩
    rcases th20 hC2 hC2ne h2op with ⟨Y2, hY2, hY2op, hY2ne, hY2c⟩
    refine ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne,
      (th4 h1 hY1).mp (hY1c ▸ hA1), (th4 h2 hY2).mp (hY2c ▸ hA2), Or.inr ?_⟩
    unfold missesSubSpace; simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY1c, ← hY2c]; exact hm
  · rintro ⟨Y1, Y2, hY1, hY1op, _, hY2, hY2op, _, h1Y1, h2Y2, hdisj⟩
    refine ⟨Y1.carrier, Y2.carrier, hY1.1, hY2.1, h1Y1.1, h2Y2.1, ?_,
      (th16 hY1 rfl).mp hY1op, (th16 hY2 rfl).mp hY2op⟩
    rcases hdisj with hm12 | hm
    · exact misses_iff.mpr fun x hx _ =>
        misses_iff.mp hm12 x ((XBOOLE_0.def4 _ _ x).mp hx).1 ((XBOOLE_0.def4 _ _ x).mp hx).2
    · exact hm

/-- Mizar `TSEP_1:def 7`: `X1, X2 are_weakly_separated` subspaces of `X`. -/
def areWeaklySeparatedSubSpaces (X X1 X2 : TopStruct.{u}) : Prop :=
  ∀ A1 A2, A1 ⊆ X.carrier → A2 ⊆ X.carrier → A1 = X1.carrier → A2 = X2.carrier →
    areWeaklySeparated X A1 A2

theorem areWeaklySeparatedSubSpaces_iff {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔ areWeaklySeparated X X1.carrier X2.carrier :=
  ⟨fun h => h X1.carrier X2.carrier h1.1 h2.1 rfl rfl,
   fun h _ _ _ _ he1 he2 => he1.symm ▸ he2.symm ▸ h⟩

theorem areWeaklySeparatedSubSpaces_symm {X X1 X2 : TopStruct.{u}}
    (h : areWeaklySeparatedSubSpaces X X1 X2) : areWeaklySeparatedSubSpaces X X2 X1 :=
  fun A2 A1 h2 h1 he2 he1 => areWeaklySeparated_symm (h A1 A2 h1 h2 he1 he2)

/-- Mizar `TSEP_1:78`: disjoint and weakly separated subspaces iff separated subspaces. -/
theorem th78 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) :
    (missesSubSpace X1.toOneSorted X2.toOneSorted ∧ areWeaklySeparatedSubSpaces X X1 X2) ↔
      areSeparatedSubSpaces X X1 X2 := by
  rw [areWeaklySeparatedSubSpaces_iff h1 h2, areSeparatedSubSpaces_iff h1 h2]
  exact th46 h1.1

/-- Mizar `TSEP_1:79`: if `X1 is SubSpace of X2`, they are weakly separated. -/
theorem th79 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h12 : PRE_TOPC.isSubSpace X1 X2) :
    areWeaklySeparatedSubSpaces X X1 X2 :=
  (areWeaklySeparatedSubSpaces_iff h1 h2).mpr (th47 hX h12.1)

/-- Mizar `TSEP_1:80`: any two closed subspaces are weakly separated. -/
theorem th80 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1cl : BORSUK_1.isClosedSubSpace X X1) (h2cl : BORSUK_1.isClosedSubSpace X X2) :
    areWeaklySeparatedSubSpaces X X1 X2 :=
  (areWeaklySeparatedSubSpaces_iff h1 h2).mpr
    (th48 hX h1.1 h2.1 ((th11 h1 rfl).mp h1cl) ((th11 h2 rfl).mp h2cl))

/-- Mizar `TSEP_1:81`: any two open subspaces are weakly separated. -/
theorem th81 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1op : isOpenSubSpace X X1) (h2op : isOpenSubSpace X X2) :
    areWeaklySeparatedSubSpaces X X1 X2 :=
  (areWeaklySeparatedSubSpaces_iff h1 h2).mpr
    (th49 hX h1.1 h2.1 ((th16 h1 rfl).mp h1op) ((th16 h2 rfl).mp h2op))

/-- Mizar `TSEP_1:82`: union with `Y` preserves weak separation of subspaces. -/
theorem th82 {X X1 X2 Y : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) (hY : PRE_TOPC.isSubSpace Y X)
    (hw : areWeaklySeparatedSubSpaces X X1 X2) :
    areWeaklySeparatedSubSpaces X (subspaceUnion X X1 Y) (subspaceUnion X X2 Y) :=
  (areWeaklySeparatedSubSpaces_iff (subspaceUnion_isSubSpace h1 hY) (subspaceUnion_isSubSpace h2 hY)).mpr
    (th50 ((areWeaklySeparatedSubSpaces_iff h1 h2).mp hw))

/-- Mizar `TSEP_1:83`: enlarging `X1` by `Y1 ⊆ X2` and `X2` by `Y2 ⊆ X1` preserves weak separation. -/
theorem th83 {X X1 X2 Y1 Y2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hY1 : PRE_TOPC.isSubSpace Y1 X2) (hY2 : PRE_TOPC.isSubSpace Y2 X1)
    (hw : areWeaklySeparatedSubSpaces X X1 X2) :
    areWeaklySeparatedSubSpaces X (subspaceUnion X X1 Y1) (subspaceUnion X X2 Y2) ∧
    areWeaklySeparatedSubSpaces X (subspaceUnion X Y1 X1) (subspaceUnion X Y2 X2) := by
  have h := th51 hY1.1 hY2.1 ((areWeaklySeparatedSubSpaces_iff h1 h2).mp hw)
  have hu1 := subspaceUnion_isSubSpace h1 (th7 h2 hY1)
  have hu2 := subspaceUnion_isSubSpace h2 (th7 h1 hY2)
  refine ⟨(areWeaklySeparatedSubSpaces_iff hu1 hu2).mpr h, ?_⟩
  rw [subspaceUnion_comm X Y1 X1, subspaceUnion_comm X Y2 X2]
  exact (areWeaklySeparatedSubSpaces_iff hu1 hu2).mpr h

/-- Mizar `TSEP_1:84`: weak separation of subspaces preserved under meet. -/
theorem th84 {X Y X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) (hY : PRE_TOPC.isSubSpace Y X) :
    (areWeaklySeparatedSubSpaces X X1 Y → areWeaklySeparatedSubSpaces X X2 Y →
      areWeaklySeparatedSubSpaces X (subspaceMeet X X1 X2) Y) ∧
    (areWeaklySeparatedSubSpaces X Y X1 → areWeaklySeparatedSubSpaces X Y X2 →
      areWeaklySeparatedSubSpaces X Y (subspaceMeet X X1 X2)) := by
  constructor
  · intro hw1 hw2
    exact (areWeaklySeparatedSubSpaces_iff (subspaceMeet_isSubSpace h1) hY).mpr
      (th52 hX ((areWeaklySeparatedSubSpaces_iff h1 hY).mp hw1)
               ((areWeaklySeparatedSubSpaces_iff h2 hY).mp hw2))
  · intro hw1 hw2
    exact areWeaklySeparatedSubSpaces_symm
      ((areWeaklySeparatedSubSpaces_iff (subspaceMeet_isSubSpace h1) hY).mpr
        (th52 hX ((areWeaklySeparatedSubSpaces_iff h1 hY).mp (areWeaklySeparatedSubSpaces_symm hw1))
                 ((areWeaklySeparatedSubSpaces_iff h2 hY).mp (areWeaklySeparatedSubSpaces_symm hw2))))

/-- Mizar `TSEP_1:85`: weak separation of subspaces preserved under union. -/
theorem th85 {X Y X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X) (hY : PRE_TOPC.isSubSpace Y X) :
    (areWeaklySeparatedSubSpaces X X1 Y → areWeaklySeparatedSubSpaces X X2 Y →
      areWeaklySeparatedSubSpaces X (subspaceUnion X X1 X2) Y) ∧
    (areWeaklySeparatedSubSpaces X Y X1 → areWeaklySeparatedSubSpaces X Y X2 →
      areWeaklySeparatedSubSpaces X Y (subspaceUnion X X1 X2)) := by
  constructor
  · intro hw1 hw2
    exact (areWeaklySeparatedSubSpaces_iff (subspaceUnion_isSubSpace h1 h2) hY).mpr
      (th53 hX ((areWeaklySeparatedSubSpaces_iff h1 hY).mp hw1)
               ((areWeaklySeparatedSubSpaces_iff h2 hY).mp hw2))
  · intro hw1 hw2
    exact areWeaklySeparatedSubSpaces_symm
      ((areWeaklySeparatedSubSpaces_iff (subspaceUnion_isSubSpace h1 h2) hY).mpr
        (th53 hX ((areWeaklySeparatedSubSpaces_iff h1 hY).mp (areWeaklySeparatedSubSpaces_symm hw1))
                 ((areWeaklySeparatedSubSpaces_iff h2 hY).mp (areWeaklySeparatedSubSpaces_symm hw2))))

/-- Mizar `TSEP_1:86`: closed-closed-(open) subspace decomposition for meeting weakly separated subspaces. -/
theorem th86 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (_hm : meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔
      (PRE_TOPC.isSubSpace X1 X2 ∨ PRE_TOPC.isSubSpace X2 X1 ∨
        ∃ Y1 Y2 : TopStruct.{u},
          PRE_TOPC.isSubSpace Y1 X ∧ BORSUK_1.isClosedSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace Y2 X ∧ BORSUK_1.isClosedSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace (subspaceMeet X Y1 (subspaceUnion X X1 X2)) X1 ∧
          PRE_TOPC.isSubSpace (subspaceMeet X Y2 (subspaceUnion X X1 X2)) X2 ∧
          (PRE_TOPC.isSubSpace (subspaceUnion X X1 X2) (subspaceUnion X Y1 Y2) ∨
            ∃ Y : TopStruct.{u},
              PRE_TOPC.isSubSpace Y X ∧ isOpenSubSpace X Y ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧
              X = subspaceUnion X (subspaceUnion X Y1 Y2) Y ∧
              PRE_TOPC.isSubSpace (subspaceMeet X Y (subspaceUnion X X1 X2)) (subspaceMeet X X1 X2))) := by
  rw [areWeaklySeparatedSubSpaces_iff h1 h2]
  constructor
  · intro hw
    by_cases h12 : X1.carrier ⊆ X2.carrier
    · exact Or.inl ((th4 h1 h2).mp h12)
    · by_cases h21 : X2.carrier ⊆ X1.carrier
      · exact Or.inr (Or.inl ((th4 h2 h1).mp h21))
      · right; right
        rcases th55 hX h1.1 h2.1 hw h12 h21 with ⟨C1, C2, hC1, hC2, h1ne, h2ne, h1cl, h2cl, hs1, hs2, hdisj⟩
        rcases th15 hC1 h1ne h1cl with ⟨Y1, hY1, hY1cl, hY1ne, hY1c⟩
        rcases th15 hC2 h2ne h2cl with ⟨Y2, hY2, hY2cl, hY2ne, hY2c⟩
        refine ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne,
          (th4 (subspaceMeet_isSubSpace hY1) h1).mp (by simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY1c]; exact hs1),
          (th4 (subspaceMeet_isSubSpace hY2) h2).mp (by simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY2c]; exact hs2), ?_⟩
        rcases hdisj with hsub | ⟨C, hC, hCne, hCop, hsC, hx⟩
        · left
          exact (th4 (subspaceUnion_isSubSpace h1 h2) (subspaceUnion_isSubSpace hY1 hY2)).mp
            (by simp only [subspaceUnion_carrier]; rw [← hY1c, ← hY2c]; exact hsub)
        · rcases th20 hC hCne hCop with ⟨Y, hY, hYop, hYne, hYc⟩
          refine Or.inr ⟨Y, hY, hYop, hYne, ?_,
            (th4 (subspaceMeet_isSubSpace hY) (subspaceMeet_isSubSpace h1)).mp (by simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hYc]; exact hsC)⟩
          exact th5 (th2 X) (subspaceUnion_isSubSpace (subspaceUnion_isSubSpace hY1 hY2) hY)
            (by simp only [subspaceUnion_carrier]; rw [← hY1c, ← hY2c, ← hYc]; exact hx)
  · rintro (h12 | h21 | ⟨Y1, Y2, hY1, hY1cl, _, hY2, hY2cl, _, hs1, hs2, hdisj⟩)
    · exact th47 hX h12.1
    · exact areWeaklySeparated_symm (th47 hX h21.1)
    · apply (th54 hX h1.1 h2.1).mpr
      rcases hdisj with hsub | ⟨Y, hY, hYop, _, hx, hsY⟩
      · refine ⟨Y1.carrier, Y2.carrier, PRE_TOPC.compl X.toOneSorted (Y1.carrier ∪ Y2.carrier),
          hY1.1, hY2.1, fun x hx => (compl_iff.mp hx).1, hs1.1, hs2.1, ?_, ?_,
          (th11 hY1 rfl).mp hY1cl, (th11 hY2 rfl).mp hY2cl,
          isOpen_compl_of_isClosed (isClosed_union hX hY1.1 hY2.1 ((th11 hY1 rfl).mp hY1cl) ((th11 hY2 rfl).mp hY2cl))⟩
        · intro x hx
          rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxc, hxu⟩
          exact False.elim ((compl_iff.mp hxc).2 (hsub.1 x hxu))
        · apply TARSKI.extensionality; intro x
          rw [XBOOLE_0.def3, compl_iff]
          constructor
          · intro hx
            by_cases h : x ∈ Y1.carrier ∪ Y2.carrier
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩
          · rintro (h | ⟨hx, _⟩)
            · exact ((XBOOLE_0.def3 _ _ x).mp h).elim (hY1.1 x) (hY2.1 x)
            · exact hx
      · exact ⟨Y1.carrier, Y2.carrier, Y.carrier, hY1.1, hY2.1, hY.1,
          hs1.1, hs2.1, hsY.1, congrArg (fun T => T.carrier) hx,
          (th11 hY1 rfl).mp hY1cl, (th11 hY2 rfl).mp hY2cl, (th16 hY rfl).mp hYop⟩

/-- Mizar `TSEP_1:87`: covering case of `TSEP_1:86`. -/
theorem th87 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = subspaceUnion X X1 X2) (_hm : meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔
      (PRE_TOPC.isSubSpace X1 X2 ∨ PRE_TOPC.isSubSpace X2 X1 ∨
        ∃ Y1 Y2 : TopStruct.{u},
          PRE_TOPC.isSubSpace Y1 X ∧ BORSUK_1.isClosedSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace Y2 X ∧ BORSUK_1.isClosedSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace Y1 X1 ∧ PRE_TOPC.isSubSpace Y2 X2 ∧
          (X = subspaceUnion X Y1 Y2 ∨
            ∃ Y : TopStruct.{u},
              PRE_TOPC.isSubSpace Y X ∧ isOpenSubSpace X Y ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧
              X = subspaceUnion X (subspaceUnion X Y1 Y2) Y ∧
              PRE_TOPC.isSubSpace Y (subspaceMeet X X1 X2))) := by
  have hcov : X1.carrier ∪ X2.carrier = X.carrier := congrArg (fun T => T.carrier) hu.symm
  rw [th86 hX h1 h2 _hm]
  have hmeetX : ∀ Y : TopStruct.{u}, PRE_TOPC.isSubSpace Y X →
      subspaceMeet X Y (subspaceUnion X X1 X2) = Y := fun Y hY => by
    rw [← hu]
    exact ((th28 hY (th2 X)).1).mp hY
  constructor
  · rintro (h | h | ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne, hs1, hs2, hdisj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hmeetX Y1 hY1] at hs1; rw [hmeetX Y2 hY2] at hs2
      refine Or.inr (Or.inr ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne, hs1, hs2, ?_⟩)
      rcases hdisj with hsub | ⟨Y, hY, hYop, hYne, hx, hsY⟩
      · left
        rw [← hu] at hsub
        exact th6 (th2 X) (subspaceUnion_isSubSpace hY1 hY2) hsub (subspaceUnion_isSubSpace hY1 hY2)
      · rw [hmeetX Y hY] at hsY
        exact Or.inr ⟨Y, hY, hYop, hYne, hx, hsY⟩
  · rintro (h | h | ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne, hs1, hs2, hdisj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨Y1, Y2, hY1, hY1cl, hY1ne, hY2, hY2cl, hY2ne,
        (hmeetX Y1 hY1).symm ▸ hs1, (hmeetX Y2 hY2).symm ▸ hs2, ?_⟩)
      rcases hdisj with hx | ⟨Y, hY, hYop, hYne, hx, hsY⟩
      · left; rw [← hu]; exact hx ▸ th2 _
      · exact Or.inr ⟨Y, hY, hYop, hYne, hx, (hmeetX Y hY).symm ▸ hsY⟩

/-- Mizar `TSEP_1:88`: if `X = X1 union X2` and `X1 misses X2`, weak separation iff both closed. -/
theorem th88 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = subspaceUnion X X1 X2) (hm : missesSubSpace X1.toOneSorted X2.toOneSorted) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔
      (BORSUK_1.isClosedSubSpace X X1 ∧ BORSUK_1.isClosedSubSpace X X2) := by
  constructor
  · intro hw
    have hsep := (th78 h1 h2).mp ⟨hm, hw⟩
    exact ⟨th65 hX h1 h2 hu hsep,
      th65 hX h2 h1 (hu.trans (subspaceUnion_comm X X1 X2)) (areSeparatedSubSpaces_symm hsep)⟩
  · rintro ⟨h1cl, h2cl⟩
    exact th80 hX h1 h2 h1cl h2cl

/-- Mizar `TSEP_1:89`: open-open-(closed) subspace decomposition for meeting weakly separated subspaces. -/
theorem th89 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (_hm : meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔
      (PRE_TOPC.isSubSpace X1 X2 ∨ PRE_TOPC.isSubSpace X2 X1 ∨
        ∃ Y1 Y2 : TopStruct.{u},
          PRE_TOPC.isSubSpace Y1 X ∧ isOpenSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace Y2 X ∧ isOpenSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace (subspaceMeet X Y1 (subspaceUnion X X1 X2)) X1 ∧
          PRE_TOPC.isSubSpace (subspaceMeet X Y2 (subspaceUnion X X1 X2)) X2 ∧
          (PRE_TOPC.isSubSpace (subspaceUnion X X1 X2) (subspaceUnion X Y1 Y2) ∨
            ∃ Y : TopStruct.{u},
              PRE_TOPC.isSubSpace Y X ∧ BORSUK_1.isClosedSubSpace X Y ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧
              X = subspaceUnion X (subspaceUnion X Y1 Y2) Y ∧
              PRE_TOPC.isSubSpace (subspaceMeet X Y (subspaceUnion X X1 X2)) (subspaceMeet X X1 X2))) := by
  rw [areWeaklySeparatedSubSpaces_iff h1 h2]
  constructor
  · intro hw
    by_cases h12 : X1.carrier ⊆ X2.carrier
    · exact Or.inl ((th4 h1 h2).mp h12)
    · by_cases h21 : X2.carrier ⊆ X1.carrier
      · exact Or.inr (Or.inl ((th4 h2 h1).mp h21))
      · right; right
        rcases th59 hX h1.1 h2.1 hw h12 h21 with ⟨C1, C2, hC1, hC2, h1ne, h2ne, h1op, h2op, hs1, hs2, hdisj⟩
        rcases th20 hC1 h1ne h1op with ⟨Y1, hY1, hY1op, hY1ne, hY1c⟩
        rcases th20 hC2 h2ne h2op with ⟨Y2, hY2, hY2op, hY2ne, hY2c⟩
        refine ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne,
          (th4 (subspaceMeet_isSubSpace hY1) h1).mp (by simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY1c]; exact hs1),
          (th4 (subspaceMeet_isSubSpace hY2) h2).mp (by simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY2c]; exact hs2), ?_⟩
        rcases hdisj with hsub | ⟨C, hC, hCne, hCcl, hsC, hx⟩
        · left
          exact (th4 (subspaceUnion_isSubSpace h1 h2) (subspaceUnion_isSubSpace hY1 hY2)).mp
            (by simp only [subspaceUnion_carrier]; rw [← hY1c, ← hY2c]; exact hsub)
        · rcases th15 hC hCne hCcl with ⟨Y, hY, hYcl, hYne, hYc⟩
          refine Or.inr ⟨Y, hY, hYcl, hYne, ?_,
            (th4 (subspaceMeet_isSubSpace hY) (subspaceMeet_isSubSpace h1)).mp (by simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hYc]; exact hsC)⟩
          exact th5 (th2 X) (subspaceUnion_isSubSpace (subspaceUnion_isSubSpace hY1 hY2) hY)
            (by simp only [subspaceUnion_carrier]; rw [← hY1c, ← hY2c, ← hYc]; exact hx)
  · rintro (h12 | h21 | ⟨Y1, Y2, hY1, hY1op, _, hY2, hY2op, _, hs1, hs2, hdisj⟩)
    · exact th47 hX h12.1
    · exact areWeaklySeparated_symm (th47 hX h21.1)
    · apply (th58 hX h1.1 h2.1).mpr
      rcases hdisj with hsub | ⟨Y, hY, hYcl, _, hx, hsY⟩
      · refine ⟨Y1.carrier, Y2.carrier, PRE_TOPC.compl X.toOneSorted (Y1.carrier ∪ Y2.carrier),
          hY1.1, hY2.1, fun x hx => (compl_iff.mp hx).1, hs1.1, hs2.1, ?_, ?_,
          (th16 hY1 rfl).mp hY1op, (th16 hY2 rfl).mp hY2op,
          isClosed_compl_of_isOpen (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (hY1.1 x) (hY2.1 x))
            (isOpen_union hX hY1.1 hY2.1 ((th16 hY1 rfl).mp hY1op) ((th16 hY2 rfl).mp hY2op))⟩
        · intro x hx
          rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxc, hxu⟩
          exact False.elim ((compl_iff.mp hxc).2 (hsub.1 x hxu))
        · apply TARSKI.extensionality; intro x
          rw [XBOOLE_0.def3, compl_iff]
          constructor
          · intro hx
            by_cases h : x ∈ Y1.carrier ∪ Y2.carrier
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩
          · rintro (h | ⟨hx, _⟩)
            · exact ((XBOOLE_0.def3 _ _ x).mp h).elim (hY1.1 x) (hY2.1 x)
            · exact hx
      · exact ⟨Y1.carrier, Y2.carrier, Y.carrier, hY1.1, hY2.1, hY.1,
          hs1.1, hs2.1, hsY.1, congrArg (fun T => T.carrier) hx,
          (th16 hY1 rfl).mp hY1op, (th16 hY2 rfl).mp hY2op, (th11 hY rfl).mp hYcl⟩

/-- Mizar `TSEP_1:90`: covering case of `TSEP_1:89`. -/
theorem th90 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = subspaceUnion X X1 X2) (_hm : meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔
      (PRE_TOPC.isSubSpace X1 X2 ∨ PRE_TOPC.isSubSpace X2 X1 ∨
        ∃ Y1 Y2 : TopStruct.{u},
          PRE_TOPC.isSubSpace Y1 X ∧ isOpenSubSpace X Y1 ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace Y2 X ∧ isOpenSubSpace X Y2 ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
          PRE_TOPC.isSubSpace Y1 X1 ∧ PRE_TOPC.isSubSpace Y2 X2 ∧
          (X = subspaceUnion X Y1 Y2 ∨
            ∃ Y : TopStruct.{u},
              PRE_TOPC.isSubSpace Y X ∧ BORSUK_1.isClosedSubSpace X Y ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧
              X = subspaceUnion X (subspaceUnion X Y1 Y2) Y ∧
              PRE_TOPC.isSubSpace Y (subspaceMeet X X1 X2))) := by
  rw [th89 hX h1 h2 _hm]
  have hmeetX : ∀ Y : TopStruct.{u}, PRE_TOPC.isSubSpace Y X →
      subspaceMeet X Y (subspaceUnion X X1 X2) = Y := fun Y hY => by
    rw [← hu]
    exact ((th28 hY (th2 X)).1).mp hY
  constructor
  · rintro (h | h | ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne, hs1, hs2, hdisj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hmeetX Y1 hY1] at hs1; rw [hmeetX Y2 hY2] at hs2
      refine Or.inr (Or.inr ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne, hs1, hs2, ?_⟩)
      rcases hdisj with hsub | ⟨Y, hY, hYcl, hYne, hx, hsY⟩
      · left
        rw [← hu] at hsub
        exact th6 (th2 X) (subspaceUnion_isSubSpace hY1 hY2) hsub (subspaceUnion_isSubSpace hY1 hY2)
      · rw [hmeetX Y hY] at hsY
        exact Or.inr ⟨Y, hY, hYcl, hYne, hx, hsY⟩
  · rintro (h | h | ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne, hs1, hs2, hdisj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨Y1, Y2, hY1, hY1op, hY1ne, hY2, hY2op, hY2ne,
        (hmeetX Y1 hY1).symm ▸ hs1, (hmeetX Y2 hY2).symm ▸ hs2, ?_⟩)
      rcases hdisj with hx | ⟨Y, hY, hYcl, hYne, hx, hsY⟩
      · left; rw [← hu]; exact hx ▸ th2 _
      · exact Or.inr ⟨Y, hY, hYcl, hYne, hx, (hmeetX Y hY).symm ▸ hsY⟩

/-- Mizar `TSEP_1:91`: if `X = X1 union X2` and `X1 misses X2`, weak separation iff both open. -/
theorem th91 {X X1 X2 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (hu : X = subspaceUnion X X1 X2) (hm : missesSubSpace X1.toOneSorted X2.toOneSorted) :
    areWeaklySeparatedSubSpaces X X1 X2 ↔ (isOpenSubSpace X X1 ∧ isOpenSubSpace X X2) := by
  constructor
  · intro hw
    have hsep := (th78 h1 h2).mp ⟨hm, hw⟩
    exact ⟨th68 hX h1 h2 hu hsep,
      th68 hX h2 h1 (hu.trans (subspaceUnion_comm X X1 X2)) (areSeparatedSubSpaces_symm hsep)⟩
  · rintro ⟨h1op, h2op⟩
    exact th81 hX h1 h2 h1op h2op

/-- Mizar `TSEP_1:92`: subspace separation characterized via weakly separated superspaces `Y1, Y2`. -/
theorem th92 {X X1 X2 : TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace X1 X) (h2 : PRE_TOPC.isSubSpace X2 X)
    (h1ne : X1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : X2.carrier ≠ (∅ : TarskiSet.{u})) :
    areSeparatedSubSpaces X X1 X2 ↔
      ∃ Y1 Y2 : TopStruct.{u},
        PRE_TOPC.isSubSpace Y1 X ∧ Y1.carrier ≠ (∅ : TarskiSet.{u}) ∧
        PRE_TOPC.isSubSpace Y2 X ∧ Y2.carrier ≠ (∅ : TarskiSet.{u}) ∧
        areWeaklySeparatedSubSpaces X Y1 Y2 ∧
        PRE_TOPC.isSubSpace X1 Y1 ∧ PRE_TOPC.isSubSpace X2 Y2 ∧
        (missesSubSpace Y1.toOneSorted Y2.toOneSorted ∨
          missesSubSpace (subspaceMeet X Y1 Y2).toOneSorted (subspaceUnion X X1 X2).toOneSorted) := by
  rw [areSeparatedSubSpaces_iff h1 h2, th62 h1.1 h2.1]
  constructor
  · rintro ⟨B1, B2, hB1, hB2, hw, hA1, hA2, hm⟩
    have hB1ne : B1 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h1ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA1 x hx)
    have hB2ne : B2 ≠ (∅ : TarskiSet.{u}) := by
      rcases nonempty_exists h2ne with ⟨x, hx⟩; exact mem_implies_nonempty (hA2 x hx)
    rcases th10 hB1 hB1ne with ⟨Y1, hY1, hY1ne, hY1c⟩
    rcases th10 hB2 hB2ne with ⟨Y2, hY2, hY2ne, hY2c⟩
    refine ⟨Y1, Y2, hY1, hY1ne, hY2, hY2ne,
      (areWeaklySeparatedSubSpaces_iff hY1 hY2).mpr (hY1c ▸ hY2c ▸ hw),
      (th4 h1 hY1).mp (hY1c ▸ hA1), (th4 h2 hY2).mp (hY2c ▸ hA2), Or.inr ?_⟩
    unfold missesSubSpace; simp only [subspaceMeet_carrier, subspaceUnion_carrier]; rw [← hY1c, ← hY2c]; exact hm
  · rintro ⟨Y1, Y2, hY1, _, hY2, _, hw, h1Y1, h2Y2, hdisj⟩
    refine ⟨Y1.carrier, Y2.carrier, hY1.1, hY2.1,
      (areWeaklySeparatedSubSpaces_iff hY1 hY2).mp hw, h1Y1.1, h2Y2.1, ?_⟩
    rcases hdisj with hm12 | hm
    · exact misses_iff.mpr fun x hx _ =>
        misses_iff.mp hm12 x ((XBOOLE_0.def4 _ _ x).mp hx).1 ((XBOOLE_0.def4 _ _ x).mp hx).2
    · exact hm

/-- Mizar `TSEP_1:93`: `T|[#]T = the TopStruct of T`. -/
theorem th93 (T : TopStruct.{u}) : PRE_TOPC.restrictTop T T.carrier = T :=
  th3 T

end TSEP_1

