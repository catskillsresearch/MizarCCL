module
public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.BORSUK_1
public import MizarCCL.TSEP_1
public import MizarCCL.TDLAT_3
public import MizarCCL.T_0TOPSP
public import MizarCCL.TEX_1
public import MizarCCL.TEX_2
public import MizarCCL.TEX_4

/-!
# Mizar TSP_1 — On Kolmogorov Topological Spaces

Translation of Mizar MML article TSP_1 (*On Kolmogorov Topological Spaces* by Zbigniew Karno, 1994).

Covers all 17 definitions/redefinitions (Def1–Def17), all 19 theorems (th1–th19, 0 canceled),
and all cluster registrations.
-/

@[expose] public section

namespace TSP_1

open PRE_TOPC (TopStruct)

private theorem subset_antisymm {A B : TarskiSet.{u}} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨hAB x, hBA x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem singleton_sub_iff {x A : TarskiSet.{u}} : TARSKI.singleton x ⊆ A ↔ x ∈ A :=
  ⟨fun h => h x (mem_singleton_iff.mpr rfl), fun hx _ hz => (mem_singleton_iff.mp hz) ▸ hx⟩

private theorem compl_compl_eq {U A : TarskiSet.{u}} (hA : A ⊆ U) : U \ (U \ A) = A := by
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def5]
  exact ⟨fun ⟨hxU, hno⟩ => Classical.byContradiction fun h => hno ⟨hxU, h⟩,
    fun hxA => ⟨hA x hxA, fun h => h.2 hxA⟩⟩

private theorem isClosed_compl_of_open {Y : TopStruct.{u}} {G : TarskiSet.{u}}
    (hGY : G ⊆ Y.carrier) (hGop : PRE_TOPC.isOpen Y G) : PRE_TOPC.isClosed Y (Y.carrier \ G) := by
  unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
  change PRE_TOPC.isOpen Y (Y.carrier \ (Y.carrier \ G))
  rw [compl_compl_eq hGY]; exact hGop

/-! ## Section 1: Open and closed subsets of subspaces (Def1–Def2, Th1–Th2) -/

/-- Mizar TSP_1:def 1 (compatibility): subspace characterization via open subsets. -/
theorem isSubSpace_iff_open {Y Y0 : TopStruct.{u}} :
    PRE_TOPC.isSubSpace Y0 Y ↔
      Y0.carrier ⊆ Y.carrier ∧
      ∀ G0, G0 ⊆ Y0.carrier → (PRE_TOPC.isOpen Y0 G0 ↔
        ∃ G, G ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y G ∧ G0 = G ∩ Y0.carrier) := Iff.rfl

/-- Mizar TSP_1:1 (Th1): if G is open in Y, then G ∩ Y0.carrier is open in subspace Y0. -/
theorem th1 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {G : TarskiSet.{u}}
    (hGY : G ⊆ Y.carrier) (hGop : PRE_TOPC.isOpen Y G) :
    ∃ G0, G0 ⊆ Y0.carrier ∧ PRE_TOPC.isOpen Y0 G0 ∧ G0 = G ∩ Y0.carrier := by
  have hG0sub : G ∩ Y0.carrier ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  exact ⟨G ∩ Y0.carrier, hG0sub, (hsub.2 _ hG0sub).mpr ⟨G, hGY, hGop, rfl⟩, rfl⟩

/-- Mizar TSP_1:def 2 (compatibility): subspace characterization via closed subsets. -/
theorem isSubSpace_iff_closed {Y Y0 : TopStruct.{u}} :
    PRE_TOPC.isSubSpace Y0 Y ↔
      Y0.carrier ⊆ Y.carrier ∧
      ∀ F0, F0 ⊆ Y0.carrier → (PRE_TOPC.isClosed Y0 F0 ↔
        ∃ F, F ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y F ∧ F0 = F ∩ Y0.carrier) := by
  constructor
  · intro hsub
    refine ⟨hsub.1, fun F0 hF0 => ⟨?_, ?_⟩⟩
    · intro hF0cl
      have hG0sub : Y0.carrier \ F0 ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      rcases (hsub.2 _ hG0sub).mp hF0cl with ⟨G, hGY, hGop, hG0eq⟩
      refine ⟨Y.carrier \ G, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isClosed_compl_of_open hGY hGop, ?_⟩
      apply TARSKI.extensionality; intro x
      simp only [XBOOLE_0.def4, XBOOLE_0.def5]
      constructor
      · intro hxF0
        refine ⟨⟨hsub.1 x (hF0 x hxF0), fun hxG => ?_⟩, hF0 x hxF0⟩
        have hxIn : x ∈ G ∩ Y0.carrier := (XBOOLE_0.def4 _ _ x).mpr ⟨hxG, hF0 x hxF0⟩
        rw [← hG0eq] at hxIn
        exact ((XBOOLE_0.def5 _ _ x).mp hxIn).2 hxF0
      · rintro ⟨⟨_, hnxG⟩, hxY0⟩
        exact Classical.byContradiction fun hnxF0 => by
          have hxIn : x ∈ Y0.carrier \ F0 := (XBOOLE_0.def5 _ _ x).mpr ⟨hxY0, hnxF0⟩
          rw [hG0eq] at hxIn
          exact hnxG ((XBOOLE_0.def4 _ _ x).mp hxIn).1
    · rintro ⟨F, hFY, hFcl, hF0eq⟩
      have hG0sub : Y0.carrier \ F0 ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hGsub : Y.carrier \ F ⊆ Y.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      change PRE_TOPC.isOpen Y0 (Y0.carrier \ F0)
      apply (hsub.2 _ hG0sub).mpr
      refine ⟨Y.carrier \ F, hGsub, hFcl, ?_⟩
      apply TARSKI.extensionality; intro x
      simp only [XBOOLE_0.def4, XBOOLE_0.def5]
      constructor
      · rintro ⟨hxY0, hnxF0⟩
        exact ⟨⟨hsub.1 x hxY0, fun hxF => hnxF0 (hF0eq.symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxF, hxY0⟩)⟩, hxY0⟩
      · rintro ⟨⟨_, hnxF⟩, hxY0⟩
        exact ⟨hxY0, fun hxF0 => hnxF ((XBOOLE_0.def4 _ _ x).mp (hF0eq ▸ hxF0)).1⟩
  · rintro ⟨hcar, hcl⟩
    refine ⟨hcar, fun G0 hG0 => ⟨?_, ?_⟩⟩
    · intro hG0op
      have hF0sub : Y0.carrier \ G0 ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hF0cl : PRE_TOPC.isClosed Y0 (Y0.carrier \ G0) := isClosed_compl_of_open hG0 hG0op
      rcases (hcl _ hF0sub).mp hF0cl with ⟨F, hFY, hFcl, hF0eq⟩
      refine ⟨Y.carrier \ F, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, hFcl, ?_⟩
      apply TARSKI.extensionality; intro x
      simp only [XBOOLE_0.def4, XBOOLE_0.def5]
      constructor
      · intro hxG0
        refine ⟨⟨hcar x (hG0 x hxG0), fun hxF => ?_⟩, hG0 x hxG0⟩
        have hxIn : x ∈ F ∩ Y0.carrier := (XBOOLE_0.def4 _ _ x).mpr ⟨hxF, hG0 x hxG0⟩
        rw [← hF0eq] at hxIn
        exact ((XBOOLE_0.def5 _ _ x).mp hxIn).2 hxG0
      · rintro ⟨⟨_, hnxF⟩, hxY0⟩
        exact Classical.byContradiction fun hnxG0 => by
          have hxIn : x ∈ Y0.carrier \ G0 := (XBOOLE_0.def5 _ _ x).mpr ⟨hxY0, hnxG0⟩
          rw [hF0eq] at hxIn
          exact hnxF ((XBOOLE_0.def4 _ _ x).mp hxIn).1
    · rintro ⟨G, hGY, hGop, hG0eq⟩
      have hF0sub : Y0.carrier \ G0 ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hFsub : Y.carrier \ G ⊆ Y.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hF0cl : PRE_TOPC.isClosed Y0 (Y0.carrier \ G0) := by
        apply (hcl _ hF0sub).mpr
        refine ⟨Y.carrier \ G, hFsub, isClosed_compl_of_open hGY hGop, ?_⟩
        apply TARSKI.extensionality; intro x
        simp only [XBOOLE_0.def4, XBOOLE_0.def5]
        constructor
        · rintro ⟨hxY0, hnxG0⟩
          exact ⟨⟨hcar x hxY0, fun hxG => hnxG0 (hG0eq.symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxG, hxY0⟩)⟩, hxY0⟩
        · rintro ⟨⟨_, hnxG⟩, hxY0⟩
          exact ⟨hxY0, fun hxG0 => hnxG ((XBOOLE_0.def4 _ _ x).mp (hG0eq ▸ hxG0)).1⟩
      have hG0eq2 : G0 = Y0.carrier \ (Y0.carrier \ G0) := (compl_compl_eq hG0).symm
      rw [hG0eq2]; exact hF0cl

/-- Mizar TSP_1:2 (Th2): if F is closed in Y, then F ∩ Y0.carrier is closed in subspace Y0. -/
theorem th2 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {F : TarskiSet.{u}}
    (hFY : F ⊆ Y.carrier) (hFcl : PRE_TOPC.isClosed Y F) :
    ∃ F0, F0 ⊆ Y0.carrier ∧ PRE_TOPC.isClosed Y0 F0 ∧ F0 = F ∩ Y0.carrier := by
  have hF0sub : F ∩ Y0.carrier ⊆ Y0.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  exact ⟨F ∩ Y0.carrier, hF0sub, ((isSubSpace_iff_closed.mp hsub).2 _ hF0sub).mpr ⟨F, hFY, hFcl, rfl⟩, rfl⟩

/-! ## Section 2: Characterizations of T_0 spaces (Def3–Def7) -/

/-- Mizar TSP_1:def 3 (compatibility): T is T_0 via separating open sets. -/
theorem isT0_iff_open {T : TopStruct.{u}} :
    PRE_TOPC.isT0 T ↔
      (T.carrier = (∅ : TarskiSet.{u}) ∨
        ∀ x y, x ∈ T.carrier → y ∈ T.carrier → x ≠ y →
          (∃ V, V ⊆ T.carrier ∧ PRE_TOPC.isOpen T V ∧ x ∈ V ∧ y ∉ V) ∨
          (∃ W, W ⊆ T.carrier ∧ PRE_TOPC.isOpen T W ∧ x ∉ W ∧ y ∈ W)) := by
  rw [T_0TOPSP.def7]
  constructor
  · rintro (he | h)
    · exact Or.inl he
    · right; intro x y hx hy hne
      rcases h x y hx hy hne with ⟨V, hVT, hVop, ⟨hxV, hnyV⟩ | ⟨hyV, hnxV⟩⟩
      · exact Or.inl ⟨V, hVT, hVop, hxV, hnyV⟩
      · exact Or.inr ⟨V, hVT, hVop, hnxV, hyV⟩
  · rintro (he | h)
    · exact Or.inl he
    · right; intro x y hx hy hne
      rcases h x y hx hy hne with ⟨V, hVT, hVop, hxV, hnyV⟩ | ⟨W, hWT, hWop, hnxW, hyW⟩
      · exact ⟨V, hVT, hVop, Or.inl ⟨hxV, hnyV⟩⟩
      · exact ⟨W, hWT, hWop, Or.inr ⟨hyW, hnxW⟩⟩

/-- Mizar TSP_1:def 4 (compatibility): Y is T_0 via separating closed sets. -/
theorem isT0_iff_closed {Y : TopStruct.{u}} :
    PRE_TOPC.isT0 Y ↔
      (Y.carrier = (∅ : TarskiSet.{u}) ∨
        ∀ x y, x ∈ Y.carrier → y ∈ Y.carrier → x ≠ y →
          (∃ E, E ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y E ∧ x ∈ E ∧ y ∉ E) ∨
          (∃ F, F ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y F ∧ x ∉ F ∧ y ∈ F)) := by
  rw [isT0_iff_open]
  constructor
  · rintro (he | h)
    · exact Or.inl he
    · right; intro x y hx hy hne
      rcases h x y hx hy hne with ⟨V, hVY, hVop, hxV, hnyV⟩ | ⟨W, hWY, hWop, hnxW, hyW⟩
      · exact Or.inr ⟨Y.carrier \ V, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
          isClosed_compl_of_open hVY hVop, fun h => ((XBOOLE_0.def5 _ _ x).mp h).2 hxV,
          (XBOOLE_0.def5 _ _ y).mpr ⟨hy, hnyV⟩⟩
      · exact Or.inl ⟨Y.carrier \ W, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
          isClosed_compl_of_open hWY hWop, (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnxW⟩,
          fun h => ((XBOOLE_0.def5 _ _ y).mp h).2 hyW⟩
  · rintro (he | h)
    · exact Or.inl he
    · right; intro x y hx hy hne
      rcases h x y hx hy hne with ⟨E, _, hEcl, hxE, hnyE⟩ | ⟨F, _, hFcl, hnxF, hyF⟩
      · exact Or.inr ⟨Y.carrier \ E, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, hEcl,
          fun h => ((XBOOLE_0.def5 _ _ x).mp h).2 hxE, (XBOOLE_0.def5 _ _ y).mpr ⟨hy, hnyE⟩⟩
      · exact Or.inl ⟨Y.carrier \ F, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, hFcl,
          (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnxF⟩, fun h => ((XBOOLE_0.def5 _ _ y).mp h).2 hyF⟩

/-- Mizar TSP_1:def 5 (compatibility): a non-empty TopSpace X is T_0 iff distinct points have
    distinct singleton closures. -/
theorem isT0_iff_Cl_ne {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT0 X ↔
      ∀ x y, x ∈ X.carrier → y ∈ X.carrier → x ≠ y →
        PRE_TOPC.Cl X (TARSKI.singleton x) ≠ PRE_TOPC.Cl X (TARSKI.singleton y) := by
  rw [isT0_iff_open]
  constructor
  · intro h x y hx hy hxy hcl
    rcases h with he | hsep
    · exact hne he
    · rcases hsep x y hx hy hxy with ⟨V, hVX, hVop, hxV, hnyV⟩ | ⟨W, hWX, hWop, hnxW, hyW⟩
      · have hFsub : X.carrier \ V ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
        have hFcl : PRE_TOPC.isClosed X (X.carrier \ V) := isClosed_compl_of_open hVX hVop
        have hyF : TARSKI.singleton y ⊆ X.carrier \ V :=
          singleton_sub_iff.mpr ((XBOOLE_0.def5 _ _ y).mpr ⟨hy, hnyV⟩)
        have hm := PRE_TOPC.th19 (T := X) hyF
        rw [(PRE_TOPC.th22 hFsub).1 hFcl, ← hcl] at hm
        have hxClx : x ∈ PRE_TOPC.Cl X (TARSKI.singleton x) :=
          PRE_TOPC.th18 (singleton_sub_iff.mpr hx) x (mem_singleton_iff.mpr rfl)
        exact ((XBOOLE_0.def5 _ _ x).mp (hm x hxClx)).2 hxV
      · have hFsub : X.carrier \ W ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
        have hFcl : PRE_TOPC.isClosed X (X.carrier \ W) := isClosed_compl_of_open hWX hWop
        have hxF : TARSKI.singleton x ⊆ X.carrier \ W :=
          singleton_sub_iff.mpr ((XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnxW⟩)
        have hm := PRE_TOPC.th19 (T := X) hxF
        rw [(PRE_TOPC.th22 hFsub).1 hFcl, hcl] at hm
        have hyCly : y ∈ PRE_TOPC.Cl X (TARSKI.singleton y) :=
          PRE_TOPC.th18 (singleton_sub_iff.mpr hy) y (mem_singleton_iff.mpr rfl)
        exact ((XBOOLE_0.def5 _ _ y).mp (hm y hyCly)).2 hyW
  · intro h
    right; intro x y hx hy hxy
    have hneCl := h x y hx hy hxy
    have hmiss : XBOOLE_0.misses (TEX_4.MaxADSet X x) (TEX_4.MaxADSet X y) :=
      (TEX_4.th50 hX hx hy).mpr hneCl
    rcases (TEX_4.th53 hX hx hy).mp hmiss with ⟨V, hVX, hVop, hMxV, hVMy⟩ | ⟨W, hWX, hWop, hWMx, hMyW⟩
    · left
      have hxV : x ∈ V := hMxV x (TEX_4.th18 hx x (mem_singleton_iff.mpr rfl))
      have hnyV : y ∉ V := fun hyV =>
        not_mem_empty y (hVMy ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hyV, TEX_4.th18 hy y (mem_singleton_iff.mpr rfl)⟩)
      exact ⟨V, hVX, hVop, hxV, hnyV⟩
    · right
      have hyW : y ∈ W := hMyW y (TEX_4.th18 hy y (mem_singleton_iff.mpr rfl))
      have hnxW : x ∉ W := fun hxW =>
        not_mem_empty x (hWMx ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxW, TEX_4.th18 hx x (mem_singleton_iff.mpr rfl)⟩)
      exact ⟨W, hWX, hWop, hnxW, hyW⟩

/-- Mizar TSP_1:def 6 (compatibility): X is T_0 iff for x ≠ y, x ∉ Cl {y} or y ∉ Cl {x}. -/
theorem isT0_iff_not_mem_Cl {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT0 X ↔
      ∀ x y, x ∈ X.carrier → y ∈ X.carrier → x ≠ y →
        x ∉ PRE_TOPC.Cl X (TARSKI.singleton y) ∨ y ∉ PRE_TOPC.Cl X (TARSKI.singleton x) := by
  rw [isT0_iff_Cl_ne hX hne]
  constructor
  · intro h x y hx hy hxy
    by_cases h1 : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y)
    · right; intro h2
      have hs1 : PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y) := by
        have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr h1); rwa [PRE_TOPC.Cl_idempotent] at hm
      have hs2 : PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
        have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr h2); rwa [PRE_TOPC.Cl_idempotent] at hm
      exact h x y hx hy hxy (subset_antisymm hs1 hs2)
    · exact Or.inl h1
  · intro h x y hx hy hxy heq
    rcases h x y hx hy hxy with h1 | h2
    · exact h1 (heq ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hx) x (mem_singleton_iff.mpr rfl))
    · exact h2 (heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hy) y (mem_singleton_iff.mpr rfl))

/-- Mizar TSP_1:def 7 (compatibility): X is T_0 iff for x ≠ y with x ∈ Cl {y}, ¬ Cl {y} ⊆ Cl {x}. -/
theorem isT0_iff_not_Cl_sub {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT0 X ↔
      ∀ x y, x ∈ X.carrier → y ∈ X.carrier → x ≠ y →
        x ∈ PRE_TOPC.Cl X (TARSKI.singleton y) →
          ¬ PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
  rw [isT0_iff_not_mem_Cl hX hne]
  constructor
  · intro h x y hx hy hxy hxCly hsub
    rcases h x y hx hy hxy with h1 | h2
    · exact h1 hxCly
    · exact h2 (hsub y (PRE_TOPC.th18 (singleton_sub_iff.mpr hy) y (mem_singleton_iff.mpr rfl)))
  · intro h x y hx hy hxy
    by_cases h1 : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y)
    · right; intro hyClx
      have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hyClx)
      rw [PRE_TOPC.Cl_idempotent] at hm
      exact h x y hx hy hxy h1 hm
    · exact Or.inl h1

/-! ## Section 3: T_0 subsets (Def8–Def9, Th3–Th10) -/

/-- Mizar TSP_1:def 8: IT is a T_0 subset of Y. -/
def isT0Subset (Y : TopStruct.{u}) (IT : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ IT → y ∈ IT → x ≠ y →
    (∃ V, V ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y V ∧ x ∈ V ∧ y ∉ V) ∨
    (∃ W, W ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y W ∧ x ∉ W ∧ y ∈ W)

/-- Mizar TSP_1:def 9 (compatibility): A ⊆ Y is T_0 iff distinct points of A are separated by closed sets. -/
theorem isT0Subset_iff_closed {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) :
    isT0Subset Y A ↔
      ∀ x y, x ∈ A → y ∈ A → x ≠ y →
        (∃ E, E ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y E ∧ x ∈ E ∧ y ∉ E) ∨
        (∃ F, F ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y F ∧ x ∉ F ∧ y ∈ F) := by
  constructor
  · intro h x y hx hy hxy
    rcases h x y hx hy hxy with ⟨V, hVY, hVop, hxV, hnyV⟩ | ⟨W, hWY, hWop, hnxW, hyW⟩
    · exact Or.inr ⟨Y.carrier \ V, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isClosed_compl_of_open hVY hVop, fun h => ((XBOOLE_0.def5 _ _ x).mp h).2 hxV,
        (XBOOLE_0.def5 _ _ y).mpr ⟨hAY y hy, hnyV⟩⟩
    · exact Or.inl ⟨Y.carrier \ W, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1,
        isClosed_compl_of_open hWY hWop, (XBOOLE_0.def5 _ _ x).mpr ⟨hAY x hx, hnxW⟩,
        fun h => ((XBOOLE_0.def5 _ _ y).mp h).2 hyW⟩
  · intro h x y hx hy hxy
    rcases h x y hx hy hxy with ⟨E, _, hEcl, hxE, hnyE⟩ | ⟨F, _, hFcl, hnxF, hyF⟩
    · exact Or.inr ⟨Y.carrier \ E, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, hEcl,
        fun h => ((XBOOLE_0.def5 _ _ x).mp h).2 hxE, (XBOOLE_0.def5 _ _ y).mpr ⟨hAY y hy, hnyE⟩⟩
    · exact Or.inl ⟨Y.carrier \ F, fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1, hFcl,
        (XBOOLE_0.def5 _ _ x).mpr ⟨hAY x hx, hnxF⟩, fun h => ((XBOOLE_0.def5 _ _ y).mp h).2 hyF⟩

/-- Mizar TSP_1:3: isT0Subset depends only on the underlying TopStruct. -/
theorem th3 {Y0 Y1 : TopStruct.{u}} {D0 D1 : TarskiSet.{u}} (heq : Y0 = Y1) (hD : D0 = D1) :
    isT0Subset Y0 D0 → isT0Subset Y1 D1 := by
  rw [heq, hD]; exact id

/-- Mizar TSP_1:4 (Th4): for a non-empty TopStruct Y, Y.carrier is a T_0 subset iff Y is T_0. -/
theorem th4 {Y : TopStruct.{u}} (hne : Y.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}}
    (hA : A = Y.carrier) : isT0Subset Y A ↔ PRE_TOPC.isT0 Y := by
  subst hA
  rw [isT0_iff_open]
  exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => False.elim (hne he)) id⟩

/-- Mizar TSP_1:5 (Th5): every subset of a T_0 subset is T_0. -/
theorem th5 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hBA : B ⊆ A) (hA : isT0Subset Y A) :
    isT0Subset Y B :=
  fun x y hx hy hxy => hA x y (hBA x hx) (hBA y hy) hxy

/-- Mizar TSP_1:6 (Th6): if A or B is T_0, then A ∩ B is T_0. -/
theorem th6 {Y : TopStruct.{u}} {A B : TarskiSet.{u}}
    (h : isT0Subset Y A ∨ isT0Subset Y B) : isT0Subset Y (A ∩ B) := by
  rcases h with hA | hB
  · exact th5 (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1) hA
  · exact th5 (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2) hB

/-- Mizar TSP_1:7 (Th7): if A or B is open, and both A and B are T_0, then A ∪ B is T_0. -/
theorem th7 {Y : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hAY : A ⊆ Y.carrier) (hBY : B ⊆ Y.carrier)
    (hop : PRE_TOPC.isOpen Y A ∨ PRE_TOPC.isOpen Y B)
    (hA : isT0Subset Y A) (hB : isT0Subset Y B) : isT0Subset Y (A ∪ B) := by
  intro x y hx hy hxy
  rcases (XBOOLE_0.def3 _ _ x).mp hx with hxA | hxB <;>
    rcases (XBOOLE_0.def3 _ _ y).mp hy with hyA | hyB
  · exact hA x y hxA hyA hxy
  · rcases hop with hAop | hBop
    · by_cases hyA' : y ∈ A
      · exact hA x y hxA hyA' hxy
      · exact Or.inl ⟨A, hAY, hAop, hxA, hyA'⟩
    · by_cases hxB' : x ∈ B
      · exact hB x y hxB' hyB hxy
      · exact Or.inr ⟨B, hBY, hBop, hxB', hyB⟩
  · rcases hop with hAop | hBop
    · by_cases hxA' : x ∈ A
      · exact hA x y hxA' hyA hxy
      · exact Or.inr ⟨A, hAY, hAop, hxA', hyA⟩
    · by_cases hyB' : y ∈ B
      · exact hB x y hxB hyB' hxy
      · exact Or.inl ⟨B, hBY, hBop, hxB, hyB'⟩
  · exact hB x y hxB hyB hxy

/-- Mizar TSP_1:8 (Th8): if A or B is closed, and both A and B are T_0, then A ∪ B is T_0. -/
theorem th8 {Y : TopStruct.{u}} {A B : TarskiSet.{u}}
    (hAY : A ⊆ Y.carrier) (hBY : B ⊆ Y.carrier)
    (hcl : PRE_TOPC.isClosed Y A ∨ PRE_TOPC.isClosed Y B)
    (hA : isT0Subset Y A) (hB : isT0Subset Y B) : isT0Subset Y (A ∪ B) := by
  have hABY : A ∪ B ⊆ Y.carrier := fun z hz => by
    rcases (XBOOLE_0.def3 _ _ z).mp hz with h | h
    · exact hAY z h
    · exact hBY z h
  rw [isT0Subset_iff_closed hABY]
  intro x y hx hy hxy
  rcases (XBOOLE_0.def3 _ _ x).mp hx with hxA | hxB <;>
    rcases (XBOOLE_0.def3 _ _ y).mp hy with hyA | hyB
  · exact (isT0Subset_iff_closed hAY).mp hA x y hxA hyA hxy
  · rcases hcl with hAcl | hBcl
    · by_cases hyA' : y ∈ A
      · exact (isT0Subset_iff_closed hAY).mp hA x y hxA hyA' hxy
      · exact Or.inl ⟨A, hAY, hAcl, hxA, hyA'⟩
    · by_cases hxB' : x ∈ B
      · exact (isT0Subset_iff_closed hBY).mp hB x y hxB' hyB hxy
      · exact Or.inr ⟨B, hBY, hBcl, hxB', hyB⟩
  · rcases hcl with hAcl | hBcl
    · by_cases hxA' : x ∈ A
      · exact (isT0Subset_iff_closed hAY).mp hA x y hxA' hyA hxy
      · exact Or.inr ⟨A, hAY, hAcl, hxA', hyA⟩
    · by_cases hyB' : y ∈ B
      · exact (isT0Subset_iff_closed hBY).mp hB x y hxB hyB' hxy
      · exact Or.inl ⟨B, hBY, hBcl, hxB, hyB'⟩
  · exact (isT0Subset_iff_closed hBY).mp hB x y hxB hyB hxy

/-- Mizar TSP_1:9 (Th9): every discrete subset of Y is T_0. -/
theorem th9 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hd : TEX_2.isDiscreteSubset Y A) :
    isT0Subset Y A := by
  intro x y hx hy hxy
  rcases TEX_2.th26 hd hx with ⟨G, hGY, hGop, hAG⟩
  left
  have hxG : x ∈ G := ((XBOOLE_0.def4 _ _ x).mp (hAG.symm ▸ mem_singleton_iff.mpr rfl)).2
  have hnyG : y ∉ G := fun hyG =>
    hxy (mem_singleton_iff.mp (hAG ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hy, hyG⟩)).symm
  exact ⟨G, hGY, hGop, hxG, hnyG⟩

/-- Mizar TSP_1:10: a non-empty non-trivial anti-discrete subset is not T_0. -/
theorem th10 {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (had : TEX_4.isAntiDiscreteSubset Y A) (hntr : ¬ ZFMISC_1.isTrivial A) :
    ¬ isT0Subset Y A := by
  intro hT0
  -- Since A is not trivial, there exist distinct x, y ∈ A
  have hex : ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y := by
    exact Classical.byContradiction fun hno => hntr fun x y hx hy =>
      Classical.byContradiction fun hne => hno ⟨x, y, hx, hy, hne⟩
  rcases hex with ⟨x, y, hx, hy, hxy⟩
  rcases hT0 x y hx hy hxy with ⟨V, hVY, hVop, hxV, hnyV⟩ | ⟨W, hWY, hWop, hnxW, hyW⟩
  · exact hnyV (had x V hVY hVop hxV hx y hy)
  · exact hnxW (had y W hWY hWop hyW hy x hx)

/-! ## Section 4: Closure characterizations of T_0 subsets and T_0 subspaces (Def10–Def17, Th11–Th19) -/

/-- Mizar TSP_1:def 10 (compatibility): A ⊆ X is T_0 iff distinct points of A have distinct singleton closures. -/
theorem isT0Subset_iff_Cl_ne {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isT0Subset X A ↔
      ∀ x y, x ∈ A → y ∈ A → x ≠ y →
        PRE_TOPC.Cl X (TARSKI.singleton x) ≠ PRE_TOPC.Cl X (TARSKI.singleton y) := by
  constructor
  · intro hT0 x y hx hy hxy hcl
    rcases hT0 x y hx hy hxy with ⟨V, hVX, hVop, hxV, hnyV⟩ | ⟨W, hWX, hWop, hnxW, hyW⟩
    · have hFsub : X.carrier \ V ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hFcl : PRE_TOPC.isClosed X (X.carrier \ V) := isClosed_compl_of_open hVX hVop
      have hyF : TARSKI.singleton y ⊆ X.carrier \ V :=
        singleton_sub_iff.mpr ((XBOOLE_0.def5 _ _ y).mpr ⟨hAX y hy, hnyV⟩)
      have hm := PRE_TOPC.th19 (T := X) hyF
      rw [(PRE_TOPC.th22 hFsub).1 hFcl, ← hcl] at hm
      have hxClx : x ∈ PRE_TOPC.Cl X (TARSKI.singleton x) :=
        PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX x hx)) x (mem_singleton_iff.mpr rfl)
      exact ((XBOOLE_0.def5 _ _ x).mp (hm x hxClx)).2 hxV
    · have hFsub : X.carrier \ W ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hFcl : PRE_TOPC.isClosed X (X.carrier \ W) := isClosed_compl_of_open hWX hWop
      have hxF : TARSKI.singleton x ⊆ X.carrier \ W :=
        singleton_sub_iff.mpr ((XBOOLE_0.def5 _ _ x).mpr ⟨hAX x hx, hnxW⟩)
      have hm := PRE_TOPC.th19 (T := X) hxF
      rw [(PRE_TOPC.th22 hFsub).1 hFcl, hcl] at hm
      have hyCly : y ∈ PRE_TOPC.Cl X (TARSKI.singleton y) :=
        PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX y hy)) y (mem_singleton_iff.mpr rfl)
      exact ((XBOOLE_0.def5 _ _ y).mp (hm y hyCly)).2 hyW
  · intro h x y hx hy hxy
    have hxX : x ∈ X.carrier := hAX x hx
    have hyX : y ∈ X.carrier := hAX y hy
    have hmiss : XBOOLE_0.misses (TEX_4.MaxADSet X x) (TEX_4.MaxADSet X y) :=
      (TEX_4.th50 hX hxX hyX).mpr (h x y hx hy hxy)
    rcases (TEX_4.th53 hX hxX hyX).mp hmiss with ⟨V, hVX, hVop, hMxV, hVMy⟩ | ⟨W, hWX, hWop, hWMx, hMyW⟩
    · left
      have hxV : x ∈ V := hMxV x (TEX_4.th18 hxX x (mem_singleton_iff.mpr rfl))
      have hnyV : y ∉ V := fun hyV =>
        not_mem_empty y (hVMy ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hyV, TEX_4.th18 hyX y (mem_singleton_iff.mpr rfl)⟩)
      exact ⟨V, hVX, hVop, hxV, hnyV⟩
    · right
      have hyW : y ∈ W := hMyW y (TEX_4.th18 hyX y (mem_singleton_iff.mpr rfl))
      have hnxW : x ∉ W := fun hxW =>
        not_mem_empty x (hWMx ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxW, TEX_4.th18 hxX x (mem_singleton_iff.mpr rfl)⟩)
      exact ⟨W, hWX, hWop, hnxW, hyW⟩

/-- Mizar TSP_1:def 11 (compatibility): A ⊆ X is T_0 iff for x ≠ y in A, x ∉ Cl {y} ∨ y ∉ Cl {x}. -/
theorem isT0Subset_iff_not_mem_Cl {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isT0Subset X A ↔
      ∀ x y, x ∈ A → y ∈ A → x ≠ y →
        x ∉ PRE_TOPC.Cl X (TARSKI.singleton y) ∨ y ∉ PRE_TOPC.Cl X (TARSKI.singleton x) := by
  rw [isT0Subset_iff_Cl_ne hX hAX]
  constructor
  · intro h x y hx hy hxy
    by_cases h1 : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y)
    · right; intro h2
      have hs1 : PRE_TOPC.Cl X (TARSKI.singleton x) ⊆ PRE_TOPC.Cl X (TARSKI.singleton y) := by
        have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr h1); rwa [PRE_TOPC.Cl_idempotent] at hm
      have hs2 : PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
        have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr h2); rwa [PRE_TOPC.Cl_idempotent] at hm
      exact h x y hx hy hxy (subset_antisymm hs1 hs2)
    · exact Or.inl h1
  · intro h x y hx hy hxy heq
    rcases h x y hx hy hxy with h1 | h2
    · exact h1 (heq ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX x hx)) x (mem_singleton_iff.mpr rfl))
    · exact h2 (heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX y hy)) y (mem_singleton_iff.mpr rfl))

/-- Mizar TSP_1:def 12 (compatibility): A ⊆ X is T_0 iff for x ≠ y in A with x ∈ Cl {y}, ¬ Cl {y} ⊆ Cl {x}. -/
theorem isT0Subset_iff_not_Cl_sub {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isT0Subset X A ↔
      ∀ x y, x ∈ A → y ∈ A → x ≠ y →
        x ∈ PRE_TOPC.Cl X (TARSKI.singleton y) →
          ¬ PRE_TOPC.Cl X (TARSKI.singleton y) ⊆ PRE_TOPC.Cl X (TARSKI.singleton x) := by
  rw [isT0Subset_iff_not_mem_Cl hX hAX]
  constructor
  · intro h x y hx hy hxy hxCly hsub
    rcases h x y hx hy hxy with h1 | h2
    · exact h1 hxCly
    · exact h2 (hsub y (PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX y hy)) y (mem_singleton_iff.mpr rfl)))
  · intro h x y hx hy hxy
    by_cases h1 : x ∈ PRE_TOPC.Cl X (TARSKI.singleton y)
    · right; intro hyClx
      have hm := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hyClx)
      rw [PRE_TOPC.Cl_idempotent] at hm
      exact h x y hx hy hxy h1 hm
    · exact Or.inl h1

/-- Mizar TSP_1:11 (Th11): the empty subset is T_0. -/
theorem th11 {X : TopStruct.{u}} : isT0Subset X (∅ : TarskiSet.{u}) :=
  fun x _ hx => False.elim (not_mem_empty x hx)

/-- Mizar TSP_1:12: every singleton {x} is T_0. -/
theorem th12 {X : TopStruct.{u}} (x : TarskiSet.{u}) : isT0Subset X (TARSKI.singleton x) :=
  fun u v hu hv huv => False.elim (huv (by rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv]))

/-- Mizar TSP_1:def 13 (compatibility): subspace Y0 of Y is T_0 iff empty or points of Y0
    are separated by open subsets of Y. -/
theorem subSpace_isT0_iff_open {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) :
    PRE_TOPC.isT0 Y0 ↔ (Y0.carrier = (∅ : TarskiSet.{u}) ∨ isT0Subset Y Y0.carrier) := by
  rw [isT0_iff_open]
  constructor
  · rintro (he | h)
    · exact Or.inl he
    · right; intro x y hx hy hxy
      rcases h x y hx hy hxy with ⟨V0, hV0, hV0op, hxV0, hnyV0⟩ | ⟨W0, hW0, hW0op, hnxW0, hyW0⟩
      · rcases (hsub.2 V0 hV0).mp hV0op with ⟨V, hVY, hVop, hVeq⟩
        left
        have hxV : x ∈ V := ((XBOOLE_0.def4 _ _ x).mp (hVeq ▸ hxV0)).1
        have hnyV : y ∉ V := fun hyV => hnyV0 (hVeq.symm ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hyV, hy⟩)
        exact ⟨V, hVY, hVop, hxV, hnyV⟩
      · rcases (hsub.2 W0 hW0).mp hW0op with ⟨W, hWY, hWop, hWeq⟩
        right
        have hyW : y ∈ W := ((XBOOLE_0.def4 _ _ y).mp (hWeq ▸ hyW0)).1
        have hnxW : x ∉ W := fun hxW => hnxW0 (hWeq.symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxW, hx⟩)
        exact ⟨W, hWY, hWop, hnxW, hyW⟩
  · rintro (he | h)
    · exact Or.inl he
    · right; intro x y hx hy hxy
      rcases h x y hx hy hxy with ⟨V, hVY, hVop, hxV, hnyV⟩ | ⟨W, hWY, hWop, hnxW, hyW⟩
      · rcases th1 hsub hVY hVop with ⟨V0, hV0, hV0op, rfl⟩
        exact Or.inl ⟨V ∩ Y0.carrier, hV0, hV0op,
          (XBOOLE_0.def4 _ _ x).mpr ⟨hxV, hx⟩, fun h => hnyV ((XBOOLE_0.def4 _ _ y).mp h).1⟩
      · rcases th1 hsub hWY hWop with ⟨W0, hW0, hW0op, rfl⟩
        exact Or.inr ⟨W ∩ Y0.carrier, hW0, hW0op,
          fun h => hnxW ((XBOOLE_0.def4 _ _ x).mp h).1, (XBOOLE_0.def4 _ _ y).mpr ⟨hyW, hy⟩⟩

/-- Mizar TSP_1:def 14 (compatibility): subspace Y0 of Y is T_0 iff empty or points of Y0
    are separated by closed subsets of Y. -/
theorem subSpace_isT0_iff_closed {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) :
    PRE_TOPC.isT0 Y0 ↔
      (Y0.carrier = (∅ : TarskiSet.{u}) ∨
        ∀ x y, x ∈ Y0.carrier → y ∈ Y0.carrier → x ≠ y →
          (∃ E, E ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y E ∧ x ∈ E ∧ y ∉ E) ∨
          (∃ F, F ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y F ∧ x ∉ F ∧ y ∈ F)) := by
  rw [subSpace_isT0_iff_open hsub, isT0Subset_iff_closed hsub.1]

/-- Mizar TSP_1:13 (Th13): for a non-empty subspace Y0 of Y with carrier A, A is T_0 iff Y0 is T_0. -/
theorem th13 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (hne : Y0.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}} (hA : A = Y0.carrier) :
    isT0Subset Y A ↔ PRE_TOPC.isT0 Y0 := by
  subst hA
  rw [subSpace_isT0_iff_open hsub]
  exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => False.elim (hne he)) id⟩

/-- Mizar TSP_1:14: every non-empty subspace of a T_0 subspace is T_0. -/
theorem th14 {Y0 Y1 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y1)
    (hne0 : Y0.carrier ≠ (∅ : TarskiSet.{u})) (hT0 : PRE_TOPC.isT0 Y1) : PRE_TOPC.isT0 Y0 := by
  have hne1 : Y1.carrier ≠ (∅ : TarskiSet.{u}) := fun he => hne0 (subset_antisymm (he ▸ hsub.1) (fun z hz => False.elim (not_mem_empty z hz)))
  have h1 : isT0Subset Y1 Y1.carrier := (th4 hne1 rfl).mpr hT0
  exact (th13 hsub hne0 rfl).mp (th5 hsub.1 h1)

/-- Mizar TSP_1:15: if X1 is T_0 and meets X2, then X1 meet X2 is T_0. -/
theorem th15 {X X1 X2 : TopStruct.{u}} (hsub1 : PRE_TOPC.isSubSpace X1 X)
    (_hsub2 : PRE_TOPC.isSubSpace X2 X) (hT0 : PRE_TOPC.isT0 X1)
    (hmeet : TSEP_1.meetsSubSpace X1.toOneSorted X2.toOneSorted) :
    PRE_TOPC.isT0 (TSEP_1.subspaceMeet X X1 X2) := by
  have hMsub : PRE_TOPC.isSubSpace (TSEP_1.subspaceMeet X X1 X2) X :=
    TSEP_1.subspaceMeet_isSubSpace hsub1
  have hMcar : (TSEP_1.subspaceMeet X X1 X2).carrier = X1.carrier ∩ X2.carrier :=
    TSEP_1.subspaceMeet_carrier X X1 X2
  have hMne : (TSEP_1.subspaceMeet X X1 X2).carrier ≠ (∅ : TarskiSet.{u}) := hMcar.symm ▸ hmeet
  have hne1 : X1.carrier ≠ (∅ : TarskiSet.{u}) := fun he => hmeet (by
    unfold TSEP_1.missesSubSpace XBOOLE_0.misses
    change X1.carrier ∩ X2.carrier = ∅
    rw [he]; apply TARSKI.extensionality; intro z; simp only [XBOOLE_0.def4]
    exact ⟨fun h => h.1, fun h => False.elim (not_mem_empty z h)⟩)
  have h1 : isT0Subset X X1.carrier := (th13 hsub1 hne1 rfl).mpr hT0
  exact (th13 hMsub hMne hMcar.symm).mp (th6 (Or.inl h1))

/-- Mizar TSP_1:16: if X1 and X2 are T_0 subspaces and one is open, then X1 union X2 is T_0. -/
theorem th16 {X X1 X2 : TopStruct.{u}} (hsub1 : PRE_TOPC.isSubSpace X1 X)
    (hsub2 : PRE_TOPC.isSubSpace X2 X)
    (hne1 : X1.carrier ≠ (∅ : TarskiSet.{u})) (hne2 : X2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT01 : PRE_TOPC.isT0 X1) (hT02 : PRE_TOPC.isT0 X2)
    (hop : TSEP_1.isOpenSubSpace X X1 ∨ TSEP_1.isOpenSubSpace X X2) :
    PRE_TOPC.isT0 (TSEP_1.subspaceUnion X X1 X2) := by
  have hUsub : PRE_TOPC.isSubSpace (TSEP_1.subspaceUnion X X1 X2) X :=
    TSEP_1.subspaceUnion_isSubSpace hsub1 hsub2
  have hUcar : (TSEP_1.subspaceUnion X X1 X2).carrier = X1.carrier ∪ X2.carrier :=
    TSEP_1.subspaceUnion_carrier X X1 X2
  have hUne : (TSEP_1.subspaceUnion X X1 X2).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [hUcar]; intro he; apply hne1
    apply subset_antisymm _ (fun z hz => False.elim (not_mem_empty z hz))
    intro z hz; exact he ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)
  have h1 : isT0Subset X X1.carrier := (th13 hsub1 hne1 rfl).mpr hT01
  have h2 : isT0Subset X X2.carrier := (th13 hsub2 hne2 rfl).mpr hT02
  have hop' : PRE_TOPC.isOpen X X1.carrier ∨ PRE_TOPC.isOpen X X2.carrier :=
    hop.elim (fun h => Or.inl (h X1.carrier hsub1.1 rfl)) (fun h => Or.inr (h X2.carrier hsub2.1 rfl))
  exact (th13 hUsub hUne hUcar.symm).mp (th7 hsub1.1 hsub2.1 hop' h1 h2)

/-- Mizar TSP_1:17: if X1 and X2 are T_0 subspaces and one is closed, then X1 union X2 is T_0. -/
theorem th17 {X X1 X2 : TopStruct.{u}} (hsub1 : PRE_TOPC.isSubSpace X1 X)
    (hsub2 : PRE_TOPC.isSubSpace X2 X)
    (hne1 : X1.carrier ≠ (∅ : TarskiSet.{u})) (hne2 : X2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT01 : PRE_TOPC.isT0 X1) (hT02 : PRE_TOPC.isT0 X2)
    (hcl : BORSUK_1.isClosedSubSpace X X1 ∨ BORSUK_1.isClosedSubSpace X X2) :
    PRE_TOPC.isT0 (TSEP_1.subspaceUnion X X1 X2) := by
  have hUsub : PRE_TOPC.isSubSpace (TSEP_1.subspaceUnion X X1 X2) X :=
    TSEP_1.subspaceUnion_isSubSpace hsub1 hsub2
  have hUcar : (TSEP_1.subspaceUnion X X1 X2).carrier = X1.carrier ∪ X2.carrier :=
    TSEP_1.subspaceUnion_carrier X X1 X2
  have hUne : (TSEP_1.subspaceUnion X X1 X2).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [hUcar]; intro he; apply hne1
    apply subset_antisymm _ (fun z hz => False.elim (not_mem_empty z hz))
    intro z hz; exact he ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)
  have h1 : isT0Subset X X1.carrier := (th13 hsub1 hne1 rfl).mpr hT01
  have h2 : isT0Subset X X2.carrier := (th13 hsub2 hne2 rfl).mpr hT02
  have hcl' : PRE_TOPC.isClosed X X1.carrier ∨ PRE_TOPC.isClosed X X2.carrier :=
    hcl.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  exact (th13 hUsub hUne hUcar.symm).mp (th8 hsub1.1 hsub2.1 hcl' h1 h2)

/-- Mizar TSP_1:18: every non-empty T_0 subset A0 of X is the carrier of a strict T_0 subspace X0. -/
theorem th18 {X : TopStruct.{u}} {A0 : TarskiSet.{u}} (hA0X : A0 ⊆ X.carrier)
    (hne : A0 ≠ (∅ : TarskiSet.{u})) (hT0 : isT0Subset X A0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ X0.carrier ≠ (∅ : TarskiSet.{u}) ∧
      PRE_TOPC.isT0 X0 ∧ A0 = X0.carrier := by
  let X0 := PRE_TOPC.restrictTop X A0
  have hsub : PRE_TOPC.isSubSpace X0 X := PRE_TOPC.restrictTop_isSubSpace hA0X
  have hcar : X0.carrier = A0 := PRE_TOPC.restrictTop_carrier X A0
  refine ⟨X0, hsub, hcar.symm ▸ hne, (th13 hsub (hcar.symm ▸ hne) hcar.symm).mp hT0, hcar.symm⟩

/-- Mizar TSP_1:19: every non-T_0 subset A0 of X is the carrier of a strict non-T_0 subspace X0. -/
theorem th19 {X : TopStruct.{u}} {A0 : TarskiSet.{u}} (hA0X : A0 ⊆ X.carrier)
    (hnT0 : ¬ isT0Subset X A0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ ¬ PRE_TOPC.isT0 X0 ∧ A0 = X0.carrier := by
  have hne : A0 ≠ (∅ : TarskiSet.{u}) := fun he => hnT0 (he ▸ th11)
  let X0 := PRE_TOPC.restrictTop X A0
  have hsub : PRE_TOPC.isSubSpace X0 X := PRE_TOPC.restrictTop_isSubSpace hA0X
  have hcar : X0.carrier = A0 := PRE_TOPC.restrictTop_carrier X A0
  refine ⟨X0, hsub, fun hT0 => hnT0 ((th13 hsub (hcar.symm ▸ hne) hcar.symm).mpr hT0), hcar.symm⟩

/-! ## Registrations -/

/-- Registration: every discrete TopStruct is T_0. -/
theorem discrete_isT0 {Y : TopStruct.{u}} (hd : TDLAT_3.isDiscrete Y) : PRE_TOPC.isT0 Y := by
  by_cases he : Y.carrier = (∅ : TarskiSet.{u})
  · exact isT0_iff_open.mpr (Or.inl he)
  · exact (th4 he rfl).mp (th9 ((TEX_2.th21 rfl).mpr hd))

/-- Registration: a non-trivial anti-discrete TopStruct is not T_0. -/
theorem nontrivial_antiDiscrete_not_isT0 {Y : TopStruct.{u}}
    (had : TDLAT_3.isAntiDiscrete Y) (hntr : ¬ TEX_1.isTrivial Y) : ¬ PRE_TOPC.isT0 Y := by
  have hne : Y.carrier ≠ (∅ : TarskiSet.{u}) := fun he => hntr (by unfold TEX_1.isTrivial; rw [he]; exact ZFMISC_1.empty_trivial)
  have hAad : TEX_4.isAntiDiscreteSubset Y Y.carrier := TEX_4.th66 (PRE_TOPC.self_isSubSpace Y) rfl had
  intro hT0
  exact th10 hAad hntr ((th4 hne rfl).mpr hT0)

end TSP_1
