/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CONNSP_2
public import MizarCCL.COMPTS_1
public import MizarCCL.EQREL_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.XXREAL_1
public import MizarCCL.RCOMP_1

/-!
# BORSUK_1 — Retracts and Decompositions

1–1 translation of Mizar's `BORSUK_1` (`vendor/mml/borsuk_1.miz`,
*Retracts and Decompositions*, by Andrzej Trybulec).

Covers:
- Neighborhood characterization of continuity, composition of continuous maps,
  and compact singletons (`th1`–`th4`)
- Product topological space `[:X, Y:]`, `Base-Appr A`, projection image functions
  `Pr1(X, Y)` and `Pr2(X, Y)`, and the Tube Lemma (`th5`–`th25`)
- Trivial decomposition `TrivDecomp X`, quotient space `space D`, canonical
  projection `Proj D`, trivial extension `TrivExt D`, upper semicontinuous
  decompositions `u.s.c._decomposition`, closed subspaces, `DECOMPOSITION`,
  and `space D` as a closed subspace of `space TrivExt D` (`th26`–`th39`)
- Unit interval `I[01]`, endpoints `0[01]`, `1[01]`, retractions, retracts,
  strong deformation retracts, and Borsuk's quotient retract/SDR theorems (`th40`–`th43`).
-/

@[expose] public section

namespace BORSUK_1

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 FUNCT_2 FUNCT_3
open SETFAM_1 FINSET_1 EQREL_1 STRUCT_0 PRE_TOPC TOPS_1 TOPS_2 CONNSP_2 COMPTS_1

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem union_isOpen {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {U V : TarskiSet.{u}} (hU : PRE_TOPC.isOpen X U) (hV : PRE_TOPC.isOpen X V) :
    PRE_TOPC.isOpen X (U ∪ V) := by
  have hpair : TARSKI.upair U V ⊆ ZFMISC_1.bool X.carrier := fun A hA => by
    rcases (TARSKI.def2 U V A).mp hA with h | h
    · rw [h]; exact X.topology_family U hU
    · rw [h]; exact X.topology_family V hV
  have hsub : TARSKI.upair U V ⊆ X.topology := fun A hA => by
    rcases (TARSKI.def2 U V A).mp hA with rfl | rfl <;> assumption
  have hu := hX.2.1 (TARSKI.upair U V) hpair hsub
  have heq : TARSKI.union (TARSKI.upair U V) = U ∪ V := by
    apply TARSKI.extensionality; intro x; rw [TARSKI.def4, XBOOLE_0.def3]
    constructor
    · rintro ⟨A, hxA, hAp⟩; rcases (TARSKI.def2 U V A).mp hAp with rfl | rfl
      · exact Or.inl hxA
      · exact Or.inr hxA
    · rintro (hxU | hxV)
      · exact ⟨U, hxU, (TARSKI.def2 U V U).mpr (Or.inl rfl)⟩
      · exact ⟨V, hxV, (TARSKI.def2 U V V).mpr (Or.inr rfl)⟩
  rwa [heq] at hu

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    X ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem fn_dom_of {f X Y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y)
    (hY : Y ≠ (∅ : TarskiSet.{u})) : RELAT_1.dom f = X :=
  hf.2.1 hY

private theorem fn_apply_mem {f X Y x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y)
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) : FUNCT_1.apply f x ∈ Y := by
  have hd : x ∈ RELAT_1.dom f := (hf.2.1 hY).symm ▸ hx
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ ((@FUNCT_1.def2 f x).1 hd))).2

private theorem invimage_subset_carrier {f X Y A : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.invimage f A ⊆ X := by
  intro x hx
  rcases (RELAT_1.def14 f A x).mp hx with ⟨y, hxy, _⟩
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hxy)).1

private theorem invimage_iff_apply {f X Y A x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ (∅ : TarskiSet.{u})) :
    x ∈ RELAT_1.invimage f A ↔ x ∈ X ∧ FUNCT_1.apply f x ∈ A := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyA⟩
    have hxX : x ∈ X := ((ZFMISC_1.th87).mp (hf.1.2 _ hxy)).1
    have hdom : x ∈ RELAT_1.dom f := (hf.2.1 hY).symm ▸ hxX
    have heq : y = FUNCT_1.apply f x := hf.1.1.2 x y _ hxy ((@FUNCT_1.def2 f x).1 hdom)
    exact ⟨hxX, heq ▸ hyA⟩
  · rintro ⟨hxX, hfxA⟩
    have hdom : x ∈ RELAT_1.dom f := (hf.2.1 hY).symm ▸ hxX
    exact ⟨FUNCT_1.apply f x, (@FUNCT_1.def2 f x).1 hdom, hfxA⟩

private theorem image_iff_apply {f X Y A y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ (∅ : TarskiSet.{u})) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ X ∧ x ∈ A ∧ FUNCT_1.apply f x = y := by
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hxy, hxA⟩
    have hxX : x ∈ X := ((ZFMISC_1.th87).mp (hf.1.2 _ hxy)).1
    have hdom : x ∈ RELAT_1.dom f := (hf.2.1 hY).symm ▸ hxX
    have heq : FUNCT_1.apply f x = y := hf.1.1.2 x _ y ((@FUNCT_1.def2 f x).1 hdom) hxy
    exact ⟨x, hxX, hxA, heq⟩
  · rintro ⟨x, hxX, hxA, rfl⟩
    have hdom : x ∈ RELAT_1.dom f := (hf.2.1 hY).symm ▸ hxX
    exact ⟨x, (@FUNCT_1.def2 f x).1 hdom, hxA⟩

private theorem continuous_iff_open {X Y : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (_hX : PRE_TOPC.isTopSpace X) (_hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔
      ∀ V, V ⊆ Y.carrier → PRE_TOPC.isOpen Y V → PRE_TOPC.isOpen X (RELAT_1.invimage f V) := by
  constructor
  · intro hc V hVY hVo
    have hVc : PRE_TOPC.isClosed Y (PRE_TOPC.compl Y.toOneSorted V) := by
      unfold PRE_TOPC.isClosed
      have hcc : PRE_TOPC.compl Y.toOneSorted (PRE_TOPC.compl Y.toOneSorted V) = V := by
        apply TARSKI.extensionality; intro y
        unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff]
        exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1, hn⟩,
               fun hy => ⟨hVY y hy, fun h => h.2 hy⟩⟩
      rw [hcc]; exact hVo
    have hinv_c := hc _ (fun y hy => ((XBOOLE_0.sdiffSet_iff _ _ y).mp hy).1) hVc
    have hinv_eq : PRE_TOPC.compl X.toOneSorted (RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted V)) =
                   RELAT_1.invimage f V := by
      apply TARSKI.extensionality; intro x
      unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff, invimage_iff_apply hf hYne, invimage_iff_apply hf hYne, XBOOLE_0.sdiffSet_iff]
      exact ⟨fun ⟨hxX, hnot⟩ => ⟨hxX, Classical.byContradiction fun hn => hnot ⟨hxX, fn_apply_mem hf hYne hxX, hn⟩⟩,
             fun ⟨hxX, hfxV⟩ => ⟨hxX, fun h => h.2.2 hfxV⟩⟩
    unfold PRE_TOPC.isClosed at hinv_c
    change PRE_TOPC.isOpen X (PRE_TOPC.compl X.toOneSorted (RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted V))) at hinv_c
    rwa [hinv_eq] at hinv_c
  · intro ho C hCY hCc
    have hVo := ho _ (fun y hy => ((XBOOLE_0.sdiffSet_iff _ _ y).mp hy).1) hCc
    unfold PRE_TOPC.isClosed
    have hinv_eq : PRE_TOPC.compl X.toOneSorted (RELAT_1.invimage f C) =
                   RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted C) := by
      apply TARSKI.extensionality; intro x
      unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff, invimage_iff_apply hf hYne, invimage_iff_apply hf hYne, XBOOLE_0.sdiffSet_iff]
      exact ⟨fun ⟨hxX, hnot⟩ => ⟨hxX, fn_apply_mem hf hYne hxX, fun h => hnot ⟨hxX, h⟩⟩,
             fun ⟨hxX, _, hnot⟩ => ⟨hxX, fun h => hnot h.2⟩⟩
    rw [hinv_eq]; exact hVo

-- ============================================================================
-- Section 1: Continuity, Neighborhoods, Compact Singletons (Th1 - Th4)
-- ============================================================================

/-- Mizar BORSUK_1:1: SubSpace carrier is a subset of parent carrier. -/
theorem th1 {X Y : PRE_TOPC.TopStruct.{u}} (hSub : PRE_TOPC.isSubSpace Y X) :
    Y.carrier ⊆ X.carrier := hSub.1

/-- Mizar BORSUK_1:def 1 (redefinition): continuous iff neighborhood-preserving at every point. -/
theorem def1_compat {X Y : PRE_TOPC.TopStruct.{u}} {F : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y F ↔
      ∀ W, W ∈ X.carrier → ∀ G, CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply F W) G →
        ∃ H, CONNSP_2.isNeighborhoodOfPoint X W H ∧ RELAT_1.image F H ⊆ G := by
  rw [continuous_iff_open hX hY hYne hF]
  constructor
  · intro hcont W hW G hG
    have hIntOpen : PRE_TOPC.isOpen Y (TOPS_1.Int Y G) := TOPS_1.Int_isOpen hY G
    have hIntSub : TOPS_1.Int Y G ⊆ Y.carrier := TOPS_1.Int_isSubset Y G
    have hPreOpen : PRE_TOPC.isOpen X (RELAT_1.invimage F (TOPS_1.Int Y G)) := hcont _ hIntSub hIntOpen
    have hPreSub : RELAT_1.invimage F (TOPS_1.Int Y G) ⊆ X.carrier := invimage_subset_carrier hF
    refine ⟨RELAT_1.invimage F (TOPS_1.Int Y G), ⟨hPreSub, ?_⟩, ?_⟩
    · rw [(TOPS_1.th23 hX hPreSub).1 hPreOpen]
      exact (invimage_iff_apply hF hYne).mpr ⟨hW, hG.2⟩
    · intro y hy
      rcases (image_iff_apply hF hYne).mp hy with ⟨x, _, hxPre, rfl⟩
      exact TOPS_1.th16 hG.1 _ ((invimage_iff_apply hF hYne).mp hxPre).2
  · intro hnbhd V hVY hVo
    let Fam := AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun U => PRE_TOPC.isOpen X U ∧ U ⊆ RELAT_1.invimage F V)
    have hFamBool : Fam ⊆ ZFMISC_1.bool X.carrier := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
    have hFamSub : Fam ⊆ X.topology := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).2.1
    have hUopen : PRE_TOPC.isOpen X (TARSKI.union Fam) := hX.2.1 Fam hFamBool hFamSub
    have heq : RELAT_1.invimage F V = TARSKI.union Fam := by
      apply TARSKI.extensionality; intro x
      rw [TARSKI.def4]
      constructor
      · intro hx
        rcases (invimage_iff_apply hF hYne).mp hx with ⟨hxX, hfxV⟩
        have hVnb : CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply F x) V :=
          ⟨hVY, by rw [(TOPS_1.th23 hY hVY).1 hVo]; exact hfxV⟩
        rcases hnbhd x hxX V hVnb with ⟨H, hHnb, hFH⟩
        refine ⟨TOPS_1.Int X H, hHnb.2, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (TOPS_1.Int_isSubset X H),
          TOPS_1.Int_isOpen hX H, fun z hz => ?_⟩⟩
        have hzH : z ∈ H := TOPS_1.th16 hHnb.1 z hz
        have hzX : z ∈ X.carrier := hHnb.1 z hzH
        exact (invimage_iff_apply hF hYne).mpr ⟨hzX, hFH _ ((image_iff_apply hF hYne).mpr ⟨z, hzX, hzH, rfl⟩)⟩
      · rintro ⟨U, hxU, hUF⟩
        exact ((AXIOMS.sep_iff _ _ U).mp hUF).2.2 x hxU
    rw [heq]; exact hUopen

/-- Registration 1: composition of continuous functions is continuous. -/
theorem comp_isContinuous {X Y Z : PRE_TOPC.TopStruct.{u}} {F G : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y) (hZ : PRE_TOPC.isTopSpace Z)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F X.carrier Y.carrier)
    (hG : FUNCT_2.isFunctionOf G Y.carrier Z.carrier)
    (hFc : PRE_TOPC.isContinuous X Y F) (hGc : PRE_TOPC.isContinuous Y Z G) :
    PRE_TOPC.isContinuous X Z (RELAT_1.comp F G) := by
  have hGF : FUNCT_2.isFunctionOf (RELAT_1.comp F G) X.carrier Z.carrier :=
    ⟨⟨FUNCT_1.comp_isFunction hF.1.1 hG.1.1, RELSET_1.comp_isRelationOf hF.1.2 hG.1.2⟩,
     FUNCT_2.th13 hF.1.2 hF.2 hG.1.2 hG.2 (fun h => absurd h hYne)⟩
  rw [continuous_iff_open hX hZ hZne hGF]
  intro V hVZ hVo
  have hGV : PRE_TOPC.isOpen Y (RELAT_1.invimage G V) := (continuous_iff_open hY hZ hZne hG).mp hGc V hVZ hVo
  have hFGV : PRE_TOPC.isOpen X (RELAT_1.invimage F (RELAT_1.invimage G V)) :=
    (continuous_iff_open hX hY hYne hF).mp hFc _ (invimage_subset_carrier hG) hGV
  have heq : RELAT_1.invimage (RELAT_1.comp F G) V = RELAT_1.invimage F (RELAT_1.invimage G V) := by
    apply TARSKI.extensionality; intro x
    rw [invimage_iff_apply hGF hZne, invimage_iff_apply hF hYne, invimage_iff_apply hG hZne]
    constructor
    · rintro ⟨hxX, hgfx⟩
      have hdom : x ∈ RELAT_1.dom (RELAT_1.comp F G) := (hGF.2.1 hZne).symm ▸ hxX
      rw [FUNCT_1.th12 hF.1.1.2 hG.1.1.2 hdom] at hgfx
      exact ⟨hxX, fn_apply_mem hF hYne hxX, hgfx⟩
    · rintro ⟨hxX, _, hgfx⟩
      have hdom : x ∈ RELAT_1.dom (RELAT_1.comp F G) := (hGF.2.1 hZne).symm ▸ hxX
      exact ⟨hxX, by rw [FUNCT_1.th12 hF.1.1.2 hG.1.1.2 hdom]; exact hgfx⟩
  rw [heq]; exact hFGV

/-- Mizar BORSUK_1:2: A"Int G ⊆ Int(A"G) for continuous A : X → Y. -/
theorem th2 {X Y : PRE_TOPC.TopStruct.{u}} {A G : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hA : FUNCT_2.isFunctionOf A X.carrier Y.carrier)
    (hAc : PRE_TOPC.isContinuous X Y A) (hGY : G ⊆ Y.carrier) :
    RELAT_1.invimage A (TOPS_1.Int Y G) ⊆ TOPS_1.Int X (RELAT_1.invimage A G) := by
  have hIo : PRE_TOPC.isOpen Y (TOPS_1.Int Y G) := TOPS_1.Int_isOpen hY G
  have hPreO : PRE_TOPC.isOpen X (RELAT_1.invimage A (TOPS_1.Int Y G)) :=
    (continuous_iff_open hX hY hYne hA).mp hAc _ (TOPS_1.Int_isSubset Y G) hIo
  have hSub : RELAT_1.invimage A (TOPS_1.Int Y G) ⊆ RELAT_1.invimage A G := by
    intro x hx
    rcases (invimage_iff_apply hA hYne).mp hx with ⟨hxX, hfx⟩
    exact (invimage_iff_apply hA hYne).mpr ⟨hxX, TOPS_1.th16 hGY _ hfx⟩
  exact TOPS_1.th24 hX (invimage_subset_carrier hA) hPreO hSub

/-- Mizar BORSUK_1:3: G is a_neighborhood of W → A"G is a_neighborhood of A"{W}. -/
theorem th3 {X Y : PRE_TOPC.TopStruct.{u}} {W A G : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hA : FUNCT_2.isFunctionOf A X.carrier Y.carrier)
    (hAc : PRE_TOPC.isContinuous X Y A)
    (hG : CONNSP_2.isNeighborhoodOfPoint Y W G) :
    CONNSP_2.isNeighborhoodOfSet X (RELAT_1.invimage A (TARSKI.singleton W)) (RELAT_1.invimage A G) := by
  refine ⟨invimage_subset_carrier hA, fun x hx => ?_⟩
  rcases (invimage_iff_apply hA hYne).mp hx with ⟨hxX, hfxW⟩
  have hfx : FUNCT_1.apply A x = W := (TARSKI.def1 W _).mp hfxW
  exact th2 hX hY hYne hA hAc hG.1 x ((invimage_iff_apply hA hYne).mpr ⟨hxX, hfx.symm ▸ hG.2⟩)

/-- Mizar BORSUK_1:4: A ⊆ B ∧ U is a_neighborhood of B → U is a_neighborhood of A. -/
theorem th4 {X : PRE_TOPC.TopStruct.{u}} {A B U : TarskiSet.{u}}
    (hAB : A ⊆ B) (hU : CONNSP_2.isNeighborhoodOfSet X B U) :
    CONNSP_2.isNeighborhoodOfSet X A U :=
  ⟨hU.1, fun x hx => hU.2 x (hAB x hx)⟩

/-- Registration 2: {x} is compact in any non-empty TopSpace X. -/
theorem singleton_isCompact {X : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (_hx : x ∈ X.carrier) : COMPTS_1.isCompactSubset X (TARSKI.singleton x) := by
  intro F hFfam hCov _
  have hxU : x ∈ TARSKI.union F := hCov x ((TARSKI.def1 x x).mpr rfl)
  rcases (TARSKI.def4 F x).mp hxU with ⟨U, hxU', hUF⟩
  refine ⟨TARSKI.singleton U, fun V hV => hFfam V ((TARSKI.def1 U V).mp hV ▸ hUF),
          fun V hV => (TARSKI.def1 U V).mp hV ▸ hUF, ?_, FINSET_1.singleton_isFinite U⟩
  intro y hy
  rw [(TARSKI.def1 x y).mp hy]
  exact (TARSKI.def4 _ x).mpr ⟨U, hxU', (TARSKI.def1 U U).mpr rfl⟩

-- ============================================================================
-- Section 2: Product Topological Space [:X, Y:] (Def2 - Def6, Th5 - Th25)
-- ============================================================================

/-- Basis of open rectangles { [:X1, Y1:] | X1 ∈ X.topology ∧ Y1 ∈ Y.topology }. -/
noncomputable def prodRects (X Y : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product X.carrier Y.carrier))
    (fun R => ∃ X1 Y1, X1 ∈ X.topology ∧ Y1 ∈ Y.topology ∧ R = ZFMISC_1.product X1 Y1)

theorem mem_prodRects {X Y : PRE_TOPC.TopStruct.{u}} (_hX : PRE_TOPC.isTopSpace X) (_hY : PRE_TOPC.isTopSpace Y)
    {R : TarskiSet.{u}} :
    R ∈ prodRects X Y ↔ ∃ X1 Y1, X1 ∈ X.topology ∧ Y1 ∈ Y.topology ∧ R = ZFMISC_1.product X1 Y1 := by
  unfold prodRects; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨X1, Y1, hX1, hY1, rfl⟩
    refine ⟨(ZFMISC_1.def1 _ _).mpr ?_, X1, Y1, hX1, hY1, rfl⟩
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    exact (ZFMISC_1.th87).mpr ⟨(ZFMISC_1.def1 _ _).mp (X.topology_family _ hX1) x hx,
                               (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1) y hy⟩

/-- Mizar BORSUK_1:def 2: Product topological space [:X, Y:]. -/
noncomputable def prodTop (X Y : PRE_TOPC.TopStruct.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := ZFMISC_1.product X.carrier Y.carrier
  topology := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product X.carrier Y.carrier))
    (fun U => ∃ A, A ⊆ prodRects X Y ∧ U = TARSKI.union A)
  topology_family := fun _ hU => ((AXIOMS.sep_iff _ _ _).mp hU).1

theorem prodTop_isTopSpace {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y) :
    PRE_TOPC.isTopSpace (prodTop X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · -- carrier ∈ topology
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h),
      TARSKI.singleton (ZFMISC_1.product X.carrier Y.carrier), ?_, ?_⟩
    · intro R hR; rw [(TARSKI.def1 _ R).mp hR]
      exact (mem_prodRects hX hY).mpr ⟨X.carrier, Y.carrier, hX.1, hY.1, rfl⟩
    · exact (@ZFMISC_1.th25 _).symm
  · -- closed under arbitrary unions
    intro F _ hF
    let A := AXIOMS.sep (prodRects X Y) (fun R => ∃ U, U ∈ F ∧ R ⊆ U)
    have hAsub : A ⊆ prodRects X Y := fun R hR => ((AXIOMS.sep_iff _ _ R).mp hR).1
    have heq : TARSKI.union F = TARSKI.union A := by
      apply TARSKI.extensionality; intro p
      rw [TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨U, hpU, hUF⟩
        rcases ((AXIOMS.sep_iff _ _ U).mp (hF U hUF)).2 with ⟨B, hBsub, rfl⟩
        rcases (TARSKI.def4 B p).mp hpU with ⟨R, hpR, hRB⟩
        exact ⟨R, hpR, (AXIOMS.sep_iff _ _ R).mpr ⟨hBsub R hRB, TARSKI.union B, hUF,
          fun q hq => (TARSKI.def4 B q).mpr ⟨R, hq, hRB⟩⟩⟩
      · rintro ⟨R, hpR, hRA⟩
        rcases ((AXIOMS.sep_iff _ _ R).mp hRA).2 with ⟨U, hUF, hRU⟩
        exact ⟨U, hRU p hpR, hUF⟩
    have hUsub : TARSKI.union F ⊆ ZFMISC_1.product X.carrier Y.carrier := by
      intro p hp; rcases (TARSKI.def4 F p).mp hp with ⟨U, hpU, hUF⟩
      exact (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ U).mp (hF U hUF)).1 p hpU
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUsub, A, hAsub, heq⟩
  · -- closed under finite intersections
    intro U V _ _ hU hV
    rcases ((AXIOMS.sep_iff _ _ U).mp hU).2 with ⟨A, hAsub, rfl⟩
    rcases ((AXIOMS.sep_iff _ _ V).mp hV).2 with ⟨B, hBsub, rfl⟩
    let C := AXIOMS.sep (prodRects X Y) (fun R => ∃ R1 R2, R1 ∈ A ∧ R2 ∈ B ∧ R = R1 ∩ R2)
    have hCsub : C ⊆ prodRects X Y := fun R hR => ((AXIOMS.sep_iff _ _ R).mp hR).1
    have heq : TARSKI.union A ∩ TARSKI.union B = TARSKI.union C := by
      apply TARSKI.extensionality; intro p
      rw [XBOOLE_0.def4, TARSKI.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨⟨R1, hp1, hR1A⟩, ⟨R2, hp2, hR2B⟩⟩
        rcases (mem_prodRects hX hY).mp (hAsub R1 hR1A) with ⟨X1, Y1, hX1, hY1, rfl⟩
        rcases (mem_prodRects hX hY).mp (hBsub R2 hR2B) with ⟨X2, Y2, hX2, hY2, rfl⟩
        have hinter : ZFMISC_1.product X1 Y1 ∩ ZFMISC_1.product X2 Y2 =
                      ZFMISC_1.product (X1 ∩ X2) (Y1 ∩ Y2) := by
          apply TARSKI.extensionality; intro q
          rw [XBOOLE_0.def4]
          constructor
          · rintro ⟨h1, h2⟩
            rcases (ZFMISC_1.def2 _ _ q).mp h1 with ⟨a, b, ha1, hb1, rfl⟩
            rcases (ZFMISC_1.th87).mp h2 with ⟨ha2, hb2⟩
            exact (ZFMISC_1.th87).mpr ⟨(XBOOLE_0.def4 _ _ a).mpr ⟨ha1, ha2⟩, (XBOOLE_0.def4 _ _ b).mpr ⟨hb1, hb2⟩⟩
          · intro h
            rcases (ZFMISC_1.def2 _ _ q).mp h with ⟨a, b, ha, hb, rfl⟩
            exact ⟨(ZFMISC_1.th87).mpr ⟨((XBOOLE_0.def4 _ _ a).mp ha).1, ((XBOOLE_0.def4 _ _ b).mp hb).1⟩,
                   (ZFMISC_1.th87).mpr ⟨((XBOOLE_0.def4 _ _ a).mp ha).2, ((XBOOLE_0.def4 _ _ b).mp hb).2⟩⟩
        have hRmem : ZFMISC_1.product X1 Y1 ∩ ZFMISC_1.product X2 Y2 ∈ prodRects X Y := by
          rw [hinter]; exact (mem_prodRects hX hY).mpr ⟨X1 ∩ X2, Y1 ∩ Y2,
            hX.2.2 X1 X2 ((ZFMISC_1.def1 _ _).mp (X.topology_family _ hX1)) ((ZFMISC_1.def1 _ _).mp (X.topology_family _ hX2)) hX1 hX2,
            hY.2.2 Y1 Y2 ((ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1)) ((ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY2)) hY1 hY2, rfl⟩
        exact ⟨_, (XBOOLE_0.def4 _ _ p).mpr ⟨hp1, hp2⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hRmem, _, _, hR1A, hR2B, rfl⟩⟩
      · rintro ⟨R, hpR, hRC⟩
        rcases ((AXIOMS.sep_iff _ _ R).mp hRC).2 with ⟨R1, R2, hR1A, hR2B, rfl⟩
        rcases (XBOOLE_0.def4 R1 R2 p).mp hpR with ⟨hp1, hp2⟩
        exact ⟨⟨R1, hp1, hR1A⟩, ⟨R2, hp2, hR2B⟩⟩
    have hSub : TARSKI.union A ∩ TARSKI.union B ⊆ ZFMISC_1.product X.carrier Y.carrier := by
      intro p hp
      have hpU : p ∈ TARSKI.union A := ((XBOOLE_0.def4 _ _ p).mp hp).1
      exact (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hU).1 p hpU
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hSub, C, hCsub, heq⟩

/-- Registration 3 & 4: emptiness / non-emptiness of [:X, Y:]. -/
theorem prodTop_empty_right (X Y : PRE_TOPC.TopStruct.{u}) (hY : Y.carrier = (∅ : TarskiSet.{u})) :
    (prodTop X Y).carrier = (∅ : TarskiSet.{u}) := by
  change ZFMISC_1.product X.carrier Y.carrier = (∅ : TarskiSet.{u})
  rw [hY]; exact (@ZFMISC_1.th90 X.carrier ∅).mpr (Or.inr rfl)

theorem prodTop_nonempty {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    (prodTop X Y).carrier ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hX with ⟨x, hx⟩
  rcases XBOOLE_0.th7 hY with ⟨y, hy⟩
  exact ne_empty_of_mem ((ZFMISC_1.th87).mpr ⟨hx, hy⟩)

/-- Mizar BORSUK_1:5: B is open in [:X, Y:] iff B is a union of open rectangles. -/
theorem th5 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {B : TarskiSet.{u}} (hB : B ⊆ (prodTop X Y).carrier) :
    PRE_TOPC.isOpen (prodTop X Y) B ↔
      ∃ A, SETFAM_1.isSubsetFamily A (prodTop X Y).carrier ∧ B = TARSKI.union A ∧
        ∀ e, e ∈ A → ∃ X1 Y1, X1 ⊆ X.carrier ∧ Y1 ⊆ Y.carrier ∧
          e = ZFMISC_1.product X1 Y1 ∧ PRE_TOPC.isOpen X X1 ∧ PRE_TOPC.isOpen Y Y1 := by
  constructor
  · intro hBo
    rcases ((AXIOMS.sep_iff _ _ B).mp hBo).2 with ⟨A, hAsub, rfl⟩
    refine ⟨A, ?_, rfl, ?_⟩
    · intro R hR; exact ((AXIOMS.sep_iff _ _ R).mp (hAsub R hR)).1
    · intro e he
      rcases (mem_prodRects hX hY).mp (hAsub e he) with ⟨X1, Y1, hX1, hY1, rfl⟩
      exact ⟨X1, Y1, (ZFMISC_1.def1 _ _).mp (X.topology_family _ hX1),
             (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1), rfl, hX1, hY1⟩
  · rintro ⟨A, _, rfl, hA⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hB, A, ?_, rfl⟩
    intro e he
    rcases hA e he with ⟨X1, Y1, _, _, rfl, hX1, hY1⟩
    exact (mem_prodRects hX hY).mpr ⟨X1, Y1, hX1, hY1, rfl⟩

/-- Mizar BORSUK_1:6: V open in X ∧ W open in Y → [:V, W:] open in [:X, Y:]. -/
theorem th6 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {V W : TarskiSet.{u}} (hVo : PRE_TOPC.isOpen X V) (hWo : PRE_TOPC.isOpen Y W) :
    PRE_TOPC.isOpen (prodTop X Y) (ZFMISC_1.product V W) := by
  have hR : ZFMISC_1.product V W ∈ prodRects X Y := (mem_prodRects hX hY).mpr ⟨V, W, hVo, hWo, rfl⟩
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨((AXIOMS.sep_iff _ _ _).mp hR).1,
    TARSKI.singleton (ZFMISC_1.product V W), ?_, (@ZFMISC_1.th25 _).symm⟩
  intro e he; rw [(TARSKI.def1 _ e).mp he]; exact hR

/-- Mizar BORSUK_1:7: Int [:V, W:] = [:Int V, Int W:]. -/
theorem th7 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {V W : TarskiSet.{u}} (hVX : V ⊆ X.carrier) (hWY : W ⊆ Y.carrier) :
    TOPS_1.Int (prodTop X Y) (ZFMISC_1.product V W) =
      ZFMISC_1.product (TOPS_1.Int X V) (TOPS_1.Int Y W) := by
  have hP := prodTop_isTopSpace hX hY
  have hVWsub : ZFMISC_1.product V W ⊆ (prodTop X Y).carrier := ZFMISC_1.th96 hVX hWY
  apply XBOOLE_0.eq_iff_subset.mpr
  constructor
  · intro p hp
    have hIo : PRE_TOPC.isOpen (prodTop X Y) (TOPS_1.Int (prodTop X Y) (ZFMISC_1.product V W)) :=
      TOPS_1.Int_isOpen hP (ZFMISC_1.product V W)
    rcases (th5 hX hY (TOPS_1.Int_isSubset (prodTop X Y) (ZFMISC_1.product V W))).mp hIo with ⟨A, _, hEq, hA⟩
    rw [hEq] at hp
    rcases (TARSKI.def4 A p).mp hp with ⟨R, hpR, hRA⟩
    rcases hA R hRA with ⟨X1, Y1, hX1, hY1, rfl, hX1o, hY1o⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hpR with ⟨x, y, hxX1, hyY1, rfl⟩
    have hRsub : ZFMISC_1.product X1 Y1 ⊆ ZFMISC_1.product V W := fun q hq =>
      TOPS_1.th16 hVWsub q (hEq.symm ▸ (TARSKI.def4 A q).mpr ⟨_, hq, hRA⟩)
    have hX1V : X1 ⊆ V := fun x' hx' => ((ZFMISC_1.th87).mp (hRsub _ ((ZFMISC_1.th87).mpr ⟨hx', hyY1⟩))).1
    have hY1W : Y1 ⊆ W := fun y' hy' => ((ZFMISC_1.th87).mp (hRsub _ ((ZFMISC_1.th87).mpr ⟨hxX1, hy'⟩))).2
    exact (ZFMISC_1.th87).mpr ⟨TOPS_1.th24 hX hX1 hX1o hX1V x hxX1,
                               TOPS_1.th24 hY hY1 hY1o hY1W y hyY1⟩
  · have hOpen := th6 hX hY (TOPS_1.Int_isOpen hX V) (TOPS_1.Int_isOpen hY W)
    have hSub : ZFMISC_1.product (TOPS_1.Int X V) (TOPS_1.Int Y W) ⊆ ZFMISC_1.product V W :=
      ZFMISC_1.th96 (TOPS_1.th16 hVX) (TOPS_1.th16 hWY)
    exact TOPS_1.th24 hP (ZFMISC_1.th96 (TOPS_1.Int_isSubset X V) (TOPS_1.Int_isSubset Y W)) hOpen hSub

/-- Mizar BORSUK_1:8: V nbhd of x ∧ W nbhd of y → [:V, W:] nbhd of [x, y]. -/
theorem th8 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {x y V W : TarskiSet.{u}}
    (hV : CONNSP_2.isNeighborhoodOfPoint X x V) (hW : CONNSP_2.isNeighborhoodOfPoint Y y W) :
    CONNSP_2.isNeighborhoodOfPoint (prodTop X Y) (TARSKI.pair x y) (ZFMISC_1.product V W) := by
  refine ⟨ZFMISC_1.th96 hV.1 hW.1, ?_⟩
  rw [th7 hX hY hV.1 hW.1]
  exact (ZFMISC_1.th87).mpr ⟨hV.2, hW.2⟩

/-- Mizar BORSUK_1:9: V nbhd of A ∧ W nbhd of B → [:V, W:] nbhd of [:A, B:]. -/
theorem th9 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {A B V W : TarskiSet.{u}}
    (hV : CONNSP_2.isNeighborhoodOfSet X A V) (hW : CONNSP_2.isNeighborhoodOfSet Y B W) :
    CONNSP_2.isNeighborhoodOfSet (prodTop X Y) (ZFMISC_1.product A B) (ZFMISC_1.product V W) := by
  refine ⟨ZFMISC_1.th96 hV.1 hW.1, ?_⟩
  rw [th7 hX hY hV.1 hW.1]
  exact ZFMISC_1.th96 hV.2 hW.2

/-- Mizar BORSUK_1:10: Every point of [:X, Y:] is a pair [x, y]. -/
theorem th10 {X Y : PRE_TOPC.TopStruct.{u}} {p : TarskiSet.{u}} (hp : p ∈ (prodTop X Y).carrier) :
    ∃ x y, x ∈ X.carrier ∧ y ∈ Y.carrier ∧ p = TARSKI.pair x y :=
  (ZFMISC_1.def2 _ _ p).mp hp

/-- Mizar BORSUK_1:def 3: Base-Appr A = { [:X1, Y1:] | [:X1, Y1:] ⊆ A ∧ X1 open ∧ Y1 open }. -/
noncomputable def BaseAppr (X Y : PRE_TOPC.TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (prodRects X Y) (fun R => R ⊆ A)

/-- Registration 5: Base-Appr A is an open Subset-Family of [:X, Y:]. -/
theorem BaseAppr_isOpenFamily {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y) (A : TarskiSet.{u}) :
    TOPS_2.isOpenFamily (prodTop X Y) (BaseAppr X Y A) := by
  intro R hR
  rcases (mem_prodRects hX hY).mp ((AXIOMS.sep_iff _ _ R).mp hR).1 with ⟨X1, Y1, hX1, hY1, rfl⟩
  exact th6 hX hY hX1 hY1

/-- Mizar BORSUK_1:11: A ⊆ B → Base-Appr A ⊆ Base-Appr B. -/
theorem th11 {X Y : PRE_TOPC.TopStruct.{u}} {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    BaseAppr X Y A ⊆ BaseAppr X Y B := by
  intro R hR
  rcases (AXIOMS.sep_iff _ _ R).mp hR with ⟨hRect, hRA⟩
  exact (AXIOMS.sep_iff _ _ R).mpr ⟨hRect, fun x hx => hAB x (hRA x hx)⟩

/-- Mizar BORSUK_1:12: union (Base-Appr A) ⊆ A. -/
theorem th12 (X Y : PRE_TOPC.TopStruct.{u}) (A : TarskiSet.{u}) :
    TARSKI.union (BaseAppr X Y A) ⊆ A := by
  intro p hp
  rcases (TARSKI.def4 _ p).mp hp with ⟨R, hpR, hRA⟩
  exact ((AXIOMS.sep_iff _ _ R).mp hRA).2 p hpR

/-- Mizar BORSUK_1:13: A open → A = union (Base-Appr A). -/
theorem th13 {X Y : PRE_TOPC.TopStruct.{u}} (_hX : PRE_TOPC.isTopSpace X) (_hY : PRE_TOPC.isTopSpace Y)
    {A : TarskiSet.{u}} (hAo : PRE_TOPC.isOpen (prodTop X Y) A) :
    A = TARSKI.union (BaseAppr X Y A) := by
  apply XBOOLE_0.eq_iff_subset.mpr
  refine ⟨?_, th12 X Y A⟩
  rcases ((AXIOMS.sep_iff _ _ A).mp hAo).2 with ⟨F, hFsub, hEq⟩
  intro p hp
  rw [hEq] at hp
  rcases (TARSKI.def4 F p).mp hp with ⟨R, hpR, hRF⟩
  refine (TARSKI.def4 _ p).mpr ⟨R, hpR, (AXIOMS.sep_iff _ _ R).mpr ⟨hFsub R hRF, fun q hq => ?_⟩⟩
  rw [hEq]; exact (TARSKI.def4 F q).mpr ⟨R, hq, hRF⟩

/-- Mizar BORSUK_1:14: Int A = union (Base-Appr A). -/
theorem th14 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {A : TarskiSet.{u}} (hA : A ⊆ (prodTop X Y).carrier) :
    TOPS_1.Int (prodTop X Y) A = TARSKI.union (BaseAppr X Y A) := by
  have hP := prodTop_isTopSpace hX hY
  apply XBOOLE_0.eq_iff_subset.mpr
  constructor
  · have hIo := TOPS_1.Int_isOpen hP A
    rw [th13 hX hY hIo]
    exact ZFMISC_1.th77 (th11 (TOPS_1.th16 hA))
  · have hOpen : PRE_TOPC.isOpen (prodTop X Y) (TARSKI.union (BaseAppr X Y A)) :=
      hP.2.1 _ (fun R hR => (prodTop X Y).topology_family R (BaseAppr_isOpenFamily hX hY A R hR))
        (fun R hR => BaseAppr_isOpenFamily hX hY A R hR)
    have hSub : TARSKI.union (BaseAppr X Y A) ⊆ (prodTop X Y).carrier :=
      fun p hp => hA p (th12 X Y A p hp)
    exact TOPS_1.th24 hP hSub hOpen (th12 X Y A)

/-- Mizar BORSUK_1:def 4 & def 5: Pr1(X, Y) = .:pr1(|X|, |Y|), Pr2(X, Y) = .:pr2(|X|, |Y|). -/
noncomputable def Pr1 (X Y : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  FUNCT_3.imageFunc (FUNCT_3.pr1 X.carrier Y.carrier)

noncomputable def Pr2 (X Y : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  FUNCT_3.imageFunc (FUNCT_3.pr2 X.carrier Y.carrier)

private theorem pr1_image_eq {X Y D : TarskiSet.{u}} (hD : D ⊆ ZFMISC_1.product X Y) :
    ∀ x, x ∈ RELAT_1.image (FUNCT_3.pr1 X Y) D ↔ ∃ y, TARSKI.pair x y ∈ D := by
  intro x
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨p, hpx, hpD⟩
    rcases (ZFMISC_1.def2 _ _ p).mp (hD p hpD) with ⟨a, b, ha, hb, rfl⟩
    have hfn := FUNCT_3.pr1_isFunction X Y
    have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.pr1 X Y) :=
      (FUNCT_3.pr1_dom X Y).symm ▸ (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    have heq : a = x := (FUNCT_3.def4 ha hb).symm.trans (hfn.2 _ _ x ((@FUNCT_1.def2 _ _).1 hdom) hpx)
    exact ⟨b, heq ▸ hpD⟩
  · rintro ⟨y, hxyD⟩
    rcases (ZFMISC_1.th87).mp (hD _ hxyD) with ⟨hx, hy⟩
    have hdom : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.pr1 X Y) :=
      (FUNCT_3.pr1_dom X Y).symm ▸ (ZFMISC_1.th87).mpr ⟨hx, hy⟩
    have hpair := (@FUNCT_1.def2 (FUNCT_3.pr1 X Y) (TARSKI.pair x y)).1 hdom
    have hval : FUNCT_1.apply (FUNCT_3.pr1 X Y) (TARSKI.pair x y) = x := FUNCT_3.def4 hx hy
    rw [hval] at hpair
    exact ⟨TARSKI.pair x y, hpair, hxyD⟩

private theorem pr2_image_eq {X Y D : TarskiSet.{u}} (hD : D ⊆ ZFMISC_1.product X Y) :
    ∀ y, y ∈ RELAT_1.image (FUNCT_3.pr2 X Y) D ↔ ∃ x, TARSKI.pair x y ∈ D := by
  intro y
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨p, hpy, hpD⟩
    rcases (ZFMISC_1.def2 _ _ p).mp (hD p hpD) with ⟨a, b, ha, hb, rfl⟩
    have hfn := FUNCT_3.pr2_isFunction X Y
    have hdom : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.pr2 X Y) :=
      (FUNCT_3.pr2_dom X Y).symm ▸ (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    have heq : b = y := (FUNCT_3.def5 ha hb).symm.trans (hfn.2 _ _ y ((@FUNCT_1.def2 _ _).1 hdom) hpy)
    exact ⟨a, heq ▸ hpD⟩
  · rintro ⟨x, hxyD⟩
    rcases (ZFMISC_1.th87).mp (hD _ hxyD) with ⟨hx, hy⟩
    have hdom : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.pr2 X Y) :=
      (FUNCT_3.pr2_dom X Y).symm ▸ (ZFMISC_1.th87).mpr ⟨hx, hy⟩
    have hpair := (@FUNCT_1.def2 (FUNCT_3.pr2 X Y) (TARSKI.pair x y)).1 hdom
    have hval : FUNCT_1.apply (FUNCT_3.pr2 X Y) (TARSKI.pair x y) = y := FUNCT_3.def5 hx hy
    rw [hval] at hpair
    exact ⟨TARSKI.pair x y, hpair, hxyD⟩

private theorem Pr1_apply {X Y : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ ZFMISC_1.product X.carrier Y.carrier) :
    FUNCT_1.apply (Pr1 X Y) D = RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) D := by
  unfold Pr1
  exact FUNCT_3.def1 (by rw [FUNCT_3.pr1_dom]; exact hD)

private theorem Pr2_apply {X Y : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ ZFMISC_1.product X.carrier Y.carrier) :
    FUNCT_1.apply (Pr2 X Y) D = RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) D := by
  unfold Pr2
  exact FUNCT_3.def1 (by rw [FUNCT_3.pr2_dom]; exact hD)

/-- Mizar BORSUK_1:16: C ∈ Pr1(X, Y).:H → ∃ D ∈ H, C = pr1.:D. -/
theorem th16 {X Y : PRE_TOPC.TopStruct.{u}} {H C : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (hC : C ∈ RELAT_1.image (Pr1 X Y) H) :
    ∃ D, D ⊆ (prodTop X Y).carrier ∧ D ∈ H ∧ C = RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) D := by
  rcases (RELAT_1.def13 _ _ C).mp hC with ⟨D, hDC, hDH⟩
  have hDsub : D ⊆ ZFMISC_1.product X.carrier Y.carrier := (ZFMISC_1.def1 _ D).mp (hH D hDH)
  have hdom : D ∈ RELAT_1.dom (Pr1 X Y) := by
    unfold Pr1; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr1_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
  have heq : FUNCT_1.apply (Pr1 X Y) D = C :=
    (FUNCT_3.imageFunc_isFunction _).2 D _ C ((@FUNCT_1.def2 _ D).1 hdom) hDC
  exact ⟨D, hDsub, hDH, heq.symm.trans (Pr1_apply hDsub)⟩

/-- Mizar BORSUK_1:17: C ∈ Pr2(X, Y).:H → ∃ D ∈ H, C = pr2.:D. -/
theorem th17 {X Y : PRE_TOPC.TopStruct.{u}} {H C : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (hC : C ∈ RELAT_1.image (Pr2 X Y) H) :
    ∃ D, D ⊆ (prodTop X Y).carrier ∧ D ∈ H ∧ C = RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) D := by
  rcases (RELAT_1.def13 _ _ C).mp hC with ⟨D, hDC, hDH⟩
  have hDsub : D ⊆ ZFMISC_1.product X.carrier Y.carrier := (ZFMISC_1.def1 _ D).mp (hH D hDH)
  have hdom : D ∈ RELAT_1.dom (Pr2 X Y) := by
    unfold Pr2; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr2_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
  have heq : FUNCT_1.apply (Pr2 X Y) D = C :=
    (FUNCT_3.imageFunc_isFunction _).2 D _ C ((@FUNCT_1.def2 _ D).1 hdom) hDC
  exact ⟨D, hDsub, hDH, heq.symm.trans (Pr2_apply hDsub)⟩

/-- Mizar BORSUK_1:15: [:union(Pr1.:H), meet(Pr2.:H):] ⊆ A. -/
theorem th15 {X Y : PRE_TOPC.TopStruct.{u}} {A H : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (hRect : ∀ e, e ∈ H → e ⊆ A ∧ ∃ X1 Y1, X1 ⊆ X.carrier ∧ Y1 ⊆ Y.carrier ∧ e = ZFMISC_1.product X1 Y1) :
    ZFMISC_1.product (TARSKI.union (RELAT_1.image (Pr1 X Y) H))
                     (SETFAM_1.meet (RELAT_1.image (Pr2 X Y) H)) ⊆ A := by
  intro p hp
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hxU, hyM, rfl⟩
  rcases (TARSKI.def4 _ x).mp hxU with ⟨C1, hxC1, hC1⟩
  rcases th16 hH hC1 with ⟨D, hDsub, hDH, rfl⟩
  rcases (pr1_image_eq hDsub x).mp hxC1 with ⟨y0, hxy0D⟩
  rcases hRect D hDH with ⟨hDA, X1, Y1, hX1, hY1, rfl⟩
  have hDne : ZFMISC_1.product X1 Y1 ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hxy0D
  have hC2mem : RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) (ZFMISC_1.product X1 Y1) ∈
                RELAT_1.image (Pr2 X Y) H := by
    have hdom : ZFMISC_1.product X1 Y1 ∈ RELAT_1.dom (Pr2 X Y) := by
      unfold Pr2; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr2_dom]; exact (ZFMISC_1.def1 _ _).mpr hDsub
    refine (RELAT_1.def13 _ _ _).mpr ⟨ZFMISC_1.product X1 Y1, ?_, hDH⟩
    rw [← Pr2_apply hDsub]; exact (@FUNCT_1.def2 _ _).1 hdom
  have hyC2 : y ∈ RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) (ZFMISC_1.product X1 Y1) :=
    (SETFAM_1.def1 (ne_empty_of_mem hC2mem)).mp hyM _ hC2mem
  rcases (pr2_image_eq hDsub y).mp hyC2 with ⟨x0, hx0y⟩
  have hxX1 : x ∈ X1 := ((ZFMISC_1.th87).mp hxy0D).1
  have hyY1 : y ∈ Y1 := ((ZFMISC_1.th87).mp hx0y).2
  exact hDA _ ((ZFMISC_1.th87).mpr ⟨hxX1, hyY1⟩)

/-- Mizar BORSUK_1:18: Projections of open subsets of [:X, Y:] are open. -/
theorem th18 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {D : TarskiSet.{u}} (hDo : PRE_TOPC.isOpen (prodTop X Y) D) :
    PRE_TOPC.isOpen X (RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) D) ∧
    PRE_TOPC.isOpen Y (RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) D) := by
  have hDsub : D ⊆ (prodTop X Y).carrier := (ZFMISC_1.def1 _ D).mp ((prodTop X Y).topology_family D hDo)
  rcases (th5 hX hY hDsub).mp hDo with ⟨A, _, hEq, hA⟩
  constructor
  · let F := AXIOMS.sep X.topology (fun U => ∃ R, R ∈ A ∧ U = RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) R)
    have heq : RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) D = TARSKI.union F := by
      apply TARSKI.extensionality; intro x
      rw [pr1_image_eq hDsub, TARSKI.def4]
      constructor
      · rintro ⟨y, hxyD⟩
        rw [hEq] at hxyD
        rcases (TARSKI.def4 A _).mp hxyD with ⟨R, hxyR, hRA⟩
        rcases hA R hRA with ⟨X1, Y1, hX1, hY1, rfl, hX1o, _⟩
        have hRsub : ZFMISC_1.product X1 Y1 ⊆ ZFMISC_1.product X.carrier Y.carrier := ZFMISC_1.th96 hX1 hY1
        have hImg : RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) (ZFMISC_1.product X1 Y1) = X1 := by
          apply TARSKI.extensionality; intro z
          rw [pr1_image_eq hRsub]
          exact ⟨fun ⟨w, hzw⟩ => ((ZFMISC_1.th87).mp hzw).1,
                 fun hz => ⟨y, (ZFMISC_1.th87).mpr ⟨hz, ((ZFMISC_1.th87).mp hxyR).2⟩⟩⟩
        refine ⟨X1, ((ZFMISC_1.th87).mp hxyR).1, (AXIOMS.sep_iff _ _ X1).mpr ⟨hX1o, _, hRA, hImg.symm⟩⟩
      · rintro ⟨U, hxU, hUF⟩
        rcases ((AXIOMS.sep_iff _ _ U).mp hUF).2 with ⟨R, hRA, rfl⟩
        have hRsub : R ⊆ ZFMISC_1.product X.carrier Y.carrier := fun q hq => hDsub q (hEq.symm ▸ (TARSKI.def4 A q).mpr ⟨R, hq, hRA⟩)
        rcases (pr1_image_eq hRsub x).mp hxU with ⟨y, hxyR⟩
        exact ⟨y, hEq.symm ▸ (TARSKI.def4 A _).mpr ⟨R, hxyR, hRA⟩⟩
    rw [heq]; exact hX.2.1 F (fun U hU => X.topology_family U ((AXIOMS.sep_iff _ _ U).mp hU).1) (fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1)
  · let F := AXIOMS.sep Y.topology (fun U => ∃ R, R ∈ A ∧ U = RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) R)
    have heq : RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) D = TARSKI.union F := by
      apply TARSKI.extensionality; intro y
      rw [pr2_image_eq hDsub, TARSKI.def4]
      constructor
      · rintro ⟨x, hxyD⟩
        rw [hEq] at hxyD
        rcases (TARSKI.def4 A _).mp hxyD with ⟨R, hxyR, hRA⟩
        rcases hA R hRA with ⟨X1, Y1, hX1, hY1, rfl, _, hY1o⟩
        have hRsub : ZFMISC_1.product X1 Y1 ⊆ ZFMISC_1.product X.carrier Y.carrier := ZFMISC_1.th96 hX1 hY1
        have hImg : RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) (ZFMISC_1.product X1 Y1) = Y1 := by
          apply TARSKI.extensionality; intro z
          rw [pr2_image_eq hRsub]
          exact ⟨fun ⟨w, hwz⟩ => ((ZFMISC_1.th87).mp hwz).2,
                 fun hz => ⟨x, (ZFMISC_1.th87).mpr ⟨((ZFMISC_1.th87).mp hxyR).1, hz⟩⟩⟩
        refine ⟨Y1, ((ZFMISC_1.th87).mp hxyR).2, (AXIOMS.sep_iff _ _ Y1).mpr ⟨hY1o, _, hRA, hImg.symm⟩⟩
      · rintro ⟨U, hyU, hUF⟩
        rcases ((AXIOMS.sep_iff _ _ U).mp hUF).2 with ⟨R, hRA, rfl⟩
        have hRsub : R ⊆ ZFMISC_1.product X.carrier Y.carrier := fun q hq => hDsub q (hEq.symm ▸ (TARSKI.def4 A q).mpr ⟨R, hq, hRA⟩)
        rcases (pr2_image_eq hRsub y).mp hyU with ⟨x, hxyR⟩
        exact ⟨x, hEq.symm ▸ (TARSKI.def4 A _).mpr ⟨R, hxyR, hRA⟩⟩
    rw [heq]; exact hY.2.1 F (fun U hU => Y.topology_family U ((AXIOMS.sep_iff _ _ U).mp hU).1) (fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1)

/-- Mizar BORSUK_1:19: H open family in [:X, Y:] → Pr1.:H open in X ∧ Pr2.:H open in Y. -/
theorem th19 {X Y : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {H : TarskiSet.{u}} (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (hHo : TOPS_2.isOpenFamily (prodTop X Y) H) :
    TOPS_2.isOpenFamily X (RELAT_1.image (Pr1 X Y) H) ∧
    TOPS_2.isOpenFamily Y (RELAT_1.image (Pr2 X Y) H) := by
  constructor
  · intro C hC; rcases th16 hH hC with ⟨D, _, hDH, rfl⟩; exact (th18 hX hY (hHo D hDH)).1
  · intro C hC; rcases th17 hH hC with ⟨D, _, hDH, rfl⟩; exact (th18 hX hY (hHo D hDH)).2

/-- Mizar BORSUK_1:20: Pr1.:H = ∅ ∨ Pr2.:H = ∅ → H = ∅. -/
theorem th20 {X Y : PRE_TOPC.TopStruct.{u}} {H : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (h0 : RELAT_1.image (Pr1 X Y) H = (∅ : TarskiSet.{u}) ∨
          RELAT_1.image (Pr2 X Y) H = (∅ : TarskiSet.{u})) :
    H = (∅ : TarskiSet.{u}) := by
  apply XBOOLE_0.empty_eq; rintro ⟨D, hDH⟩
  have hDsub : D ⊆ ZFMISC_1.product X.carrier Y.carrier := (ZFMISC_1.def1 _ D).mp (hH D hDH)
  rcases h0 with h1 | h2
  · have hdom : D ∈ RELAT_1.dom (Pr1 X Y) := by
      unfold Pr1; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr1_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
    have hm : FUNCT_1.apply (Pr1 X Y) D ∈ RELAT_1.image (Pr1 X Y) H :=
      (RELAT_1.def13 _ _ _).mpr ⟨D, (@FUNCT_1.def2 _ D).1 hdom, hDH⟩
    rw [h1] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  · have hdom : D ∈ RELAT_1.dom (Pr2 X Y) := by
      unfold Pr2; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr2_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
    have hm : FUNCT_1.apply (Pr2 X Y) D ∈ RELAT_1.image (Pr2 X Y) H :=
      (RELAT_1.def13 _ _ _).mpr ⟨D, (@FUNCT_1.def2 _ D).1 hdom, hDH⟩
    rw [h2] at hm; exact (XBOOLE_0.empty_iff _).mp hm

/-- Mizar BORSUK_1:21: H Cover of [:X1, Y1:] → (Y1 ≠ ∅ → Pr1.:H Cover of X1) ∧ (X1 ≠ ∅ → Pr2.:H Cover of Y1). -/
theorem th21 {X Y : PRE_TOPC.TopStruct.{u}} {H X1 Y1 : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (hCov : SETFAM_1.isCover H (ZFMISC_1.product X1 Y1)) :
    (Y1 ≠ (∅ : TarskiSet.{u}) → SETFAM_1.isCover (RELAT_1.image (Pr1 X Y) H) X1) ∧
    (X1 ≠ (∅ : TarskiSet.{u}) → SETFAM_1.isCover (RELAT_1.image (Pr2 X Y) H) Y1) := by
  constructor
  · intro hY1 x hx
    rcases XBOOLE_0.th7 hY1 with ⟨y, hy⟩
    rcases (TARSKI.def4 H _).mp (hCov _ ((ZFMISC_1.th87).mpr ⟨hx, hy⟩)) with ⟨D, hxyD, hDH⟩
    have hDsub : D ⊆ ZFMISC_1.product X.carrier Y.carrier := (ZFMISC_1.def1 _ D).mp (hH D hDH)
    have hdom : D ∈ RELAT_1.dom (Pr1 X Y) := by
      unfold Pr1; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr1_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
    refine (TARSKI.def4 _ x).mpr ⟨RELAT_1.image (FUNCT_3.pr1 X.carrier Y.carrier) D,
      (pr1_image_eq hDsub x).mpr ⟨y, hxyD⟩, ?_⟩
    rw [← Pr1_apply hDsub]; exact (RELAT_1.def13 _ _ _).mpr ⟨D, (@FUNCT_1.def2 _ D).1 hdom, hDH⟩
  · intro hX1 y hy
    rcases XBOOLE_0.th7 hX1 with ⟨x, hx⟩
    rcases (TARSKI.def4 H _).mp (hCov _ ((ZFMISC_1.th87).mpr ⟨hx, hy⟩)) with ⟨D, hxyD, hDH⟩
    have hDsub : D ⊆ ZFMISC_1.product X.carrier Y.carrier := (ZFMISC_1.def1 _ D).mp (hH D hDH)
    have hdom : D ∈ RELAT_1.dom (Pr2 X Y) := by
      unfold Pr2; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr2_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
    refine (TARSKI.def4 _ y).mpr ⟨RELAT_1.image (FUNCT_3.pr2 X.carrier Y.carrier) D,
      (pr2_image_eq hDsub y).mpr ⟨x, hxyD⟩, ?_⟩
    rw [← Pr2_apply hDsub]; exact (RELAT_1.def13 _ _ _).mpr ⟨D, (@FUNCT_1.def2 _ D).1 hdom, hDH⟩

/-- Mizar BORSUK_1:22: Every Cover H of Y has a subcover F ⊆ H whose members all meet Y. -/
theorem th22 {X : PRE_TOPC.TopStruct.{u}} {H Y : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H X.carrier) (hCov : SETFAM_1.isCover H Y) :
    ∃ F, SETFAM_1.isSubsetFamily F X.carrier ∧ F ⊆ H ∧ SETFAM_1.isCover F Y ∧
      ∀ C, C ∈ F → C ∩ Y ≠ (∅ : TarskiSet.{u}) := by
  let F := AXIOMS.sep H (fun C => C ∩ Y ≠ (∅ : TarskiSet.{u}))
  refine ⟨F, fun C hC => hH C ((AXIOMS.sep_iff _ _ C).mp hC).1,
          fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).1, ?_,
          fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).2⟩
  intro y hy
  rcases (TARSKI.def4 H y).mp (hCov y hy) with ⟨C, hyC, hCH⟩
  refine (TARSKI.def4 F y).mpr ⟨C, hyC, (AXIOMS.sep_iff _ _ C).mpr ⟨hCH, fun hdisj => ?_⟩⟩
  exact (XBOOLE_0.empty_iff y).mp (hdisj ▸ (XBOOLE_0.def4 C Y y).mpr ⟨hyC, hy⟩)

/-- Mizar BORSUK_1:23: Finite F ⊆ Pr1.:H → ∃ finite G ⊆ H with F = Pr1.:G. -/
theorem th23 {X Y : PRE_TOPC.TopStruct.{u}} {F H : TarskiSet.{u}}
    (hH : SETFAM_1.isSubsetFamily H (prodTop X Y).carrier)
    (hFin : FINSET_1.isFinite F) (hFsub : F ⊆ RELAT_1.image (Pr1 X Y) H) :
    ∃ G, SETFAM_1.isSubsetFamily G (prodTop X Y).carrier ∧ G ⊆ H ∧ FINSET_1.isFinite G ∧
      F = RELAT_1.image (Pr1 X Y) G := by
  -- For each C ∈ F choose a witness D ∈ H with Pr1.D = C
  have hex : ∀ C, C ∈ F → ∃ D, D ∈ H ∧ FUNCT_1.apply (Pr1 X Y) D = C := by
    intro C hCF
    rcases th16 hH (hFsub C hCF) with ⟨D, hDsub, hDH, rfl⟩
    exact ⟨D, hDH, Pr1_apply hDsub⟩
  classical
  let pick : TarskiSet.{u} → TarskiSet.{u} := fun C =>
    if h : C ∈ F then Classical.choose (hex C h) else ∅
  rcases FUNCT_1.sch_Lambda F pick with ⟨g, hgfn, hgdom, hgapp⟩
  let G := RELAT_1.rng g
  have hGH : G ⊆ H := by
    intro D hDG
    rcases (FUNCT_1.def3 hgfn.2).mp hDG with ⟨C, hCF, rfl⟩
    rw [hgdom] at hCF
    rw [hgapp C hCF]; simp only [pick, dite_eq_left hCF]
    exact (Classical.choose_spec (hex C hCF)).1
  refine ⟨G, fun D hD => hH D (hGH D hD), hGH, ?_, ?_⟩
  · have himg : G = RELAT_1.image g F := by
      apply TARSKI.extensionality; intro D
      rw [FUNCT_1.def3 hgfn.2, RELAT_1.def13]
      constructor
      · rintro ⟨C, hCd, rfl⟩; exact ⟨C, (@FUNCT_1.def2 g C).1 hCd, hgdom ▸ hCd⟩
      · rintro ⟨C, hCD, hCF⟩
        have hCd : C ∈ RELAT_1.dom g := hgdom.symm ▸ hCF
        exact ⟨C, hCd, (hgfn.2 C _ D ((@FUNCT_1.def2 g C).1 hCd) hCD).symm⟩
    rw [himg]; exact FINSET_1.image_isFinite hgfn hFin
  · apply TARSKI.extensionality; intro C
    constructor
    · intro hCF
      let D := Classical.choose (hex C hCF)
      have hDH : D ∈ H := (Classical.choose_spec (hex C hCF)).1
      have hPrD : FUNCT_1.apply (Pr1 X Y) D = C := (Classical.choose_spec (hex C hCF)).2
      have hDG : D ∈ G := by
        refine (FUNCT_1.def3 hgfn.2).mpr ⟨C, hgdom.symm ▸ hCF, ?_⟩
        rw [hgapp C hCF]; simp only [pick, dite_eq_left hCF]; rfl
      have hDsub : D ⊆ ZFMISC_1.product X.carrier Y.carrier := (ZFMISC_1.def1 _ D).mp (hH D hDH)
      have hdom : D ∈ RELAT_1.dom (Pr1 X Y) := by
        unfold Pr1; rw [FUNCT_3.imageFunc_dom, FUNCT_3.pr1_dom]; exact (ZFMISC_1.def1 _ D).mpr hDsub
      exact (RELAT_1.def13 _ _ C).mpr ⟨D, hPrD ▸ (@FUNCT_1.def2 _ D).1 hdom, hDG⟩
    · intro hCimg
      rcases th16 (fun D hD => hH D (hGH D hD)) hCimg with ⟨D, hDsub, hDG, rfl⟩
      rcases (FUNCT_1.def3 hgfn.2).mp hDG with ⟨C0, hC0d, hDeq⟩
      rw [hgdom] at hC0d
      rw [hgapp C0 hC0d] at hDeq; simp only [pick, dite_eq_left hC0d] at hDeq
      have hPrD : FUNCT_1.apply (Pr1 X Y) D = C0 := hDeq ▸ (Classical.choose_spec (hex C0 hC0d)).2
      rw [← Pr1_apply hDsub, hPrD]; exact hC0d

/-- Mizar BORSUK_1:24: [:X1, Y1:] ≠ ∅ → Pr1.[:X1, Y1:] = X1 ∧ Pr2.[:X1, Y1:] = Y1. -/
theorem th24 {X Y : PRE_TOPC.TopStruct.{u}} {X1 Y1 : TarskiSet.{u}}
    (hX1 : X1 ⊆ X.carrier) (hY1 : Y1 ⊆ Y.carrier)
    (hne : ZFMISC_1.product X1 Y1 ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.apply (Pr1 X Y) (ZFMISC_1.product X1 Y1) = X1 ∧
    FUNCT_1.apply (Pr2 X Y) (ZFMISC_1.product X1 Y1) = Y1 := by
  exact EQREL_1.th50 hX1 hY1 hne

/-- Mizar BORSUK_1:25 (Tube Lemma): A compact in X, t ∈ Y, G nbhd of [:A, {t}:] →
    ∃ V nbhd of A, W nbhd of t with [:V, W:] ⊆ G. -/
theorem th25 {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    {t A G : TarskiSet.{u}} (ht : t ∈ Y.carrier) (_hAX : A ⊆ X.carrier)
    (hAcmp : COMPTS_1.isCompactSubset X A)
    (hG : CONNSP_2.isNeighborhoodOfSet (prodTop X Y) (ZFMISC_1.product A (TARSKI.singleton t)) G) :
    ∃ V W, CONNSP_2.isNeighborhoodOfSet X A V ∧ CONNSP_2.isNeighborhoodOfPoint Y t W ∧
      ZFMISC_1.product V W ⊆ G := by
  by_cases hA0 : A = (∅ : TarskiSet.{u})
  · refine ⟨∅, Y.carrier, ⟨fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), by rw [hA0]; exact fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩,
            ⟨fun _ h => h, by rw [(TOPS_1.th23 hY (fun _ h => h)).1 hY.1]; exact ht⟩, ?_⟩
    rw [(@ZFMISC_1.th90 ∅ Y.carrier).mpr (Or.inl rfl)]
    exact fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)
  · have hP := prodTop_isTopSpace hX hY
    let BA := BaseAppr X Y G
    have hBAfam : SETFAM_1.isSubsetFamily BA (prodTop X Y).carrier :=
      fun R hR => ((AXIOMS.sep_iff _ _ R).mp ((AXIOMS.sep_iff _ _ R).mp hR).1).1
    have hBAcov : SETFAM_1.isCover BA (ZFMISC_1.product A (TARSKI.singleton t)) := by
      intro p hp
      have hpI : p ∈ TOPS_1.Int (prodTop X Y) G := hG.2 p hp
      rwa [th14 hX hY hG.1] at hpI
    rcases th22 hBAfam hBAcov with ⟨H, hHfam, hHBA, hHcov, hHmeet⟩
    have hHo : TOPS_2.isOpenFamily (prodTop X Y) H :=
      fun R hR => BaseAppr_isOpenFamily hX hY G R (hHBA R hR)
    have hPr1fam : SETFAM_1.isSubsetFamily (RELAT_1.image (Pr1 X Y) H) X.carrier := by
      intro C hC; rcases th16 hHfam hC with ⟨D, hDsub, _, rfl⟩
      exact (ZFMISC_1.def1 _ _).mpr (fun x hx => by
        rcases (pr1_image_eq hDsub x).mp hx with ⟨y, hxyD⟩; exact ((ZFMISC_1.th87).mp (hDsub _ hxyD)).1)
    have hPr1cov : SETFAM_1.isCover (RELAT_1.image (Pr1 X Y) H) A :=
      (th21 hHfam hHcov).1 (ne_empty_of_mem ((TARSKI.def1 t t).mpr rfl))
    rcases hAcmp _ hPr1fam hPr1cov (th19 hX hY hHfam hHo).1 with ⟨F, _, hFsub, hFcov, hFfin⟩
    rcases th23 hHfam hFfin hFsub with ⟨K, hKfam, hKH, hKfin, hFeq⟩
    have hKne : K ≠ (∅ : TarskiSet.{u}) := by
      intro hK0
      rcases XBOOLE_0.th7 hA0 with ⟨a, ha⟩
      have haU := hFcov a ha
      rw [hFeq, hK0] at haU
      rcases (TARSKI.def4 _ a).mp haU with ⟨C, _, hCimg⟩
      rcases (RELAT_1.def13 _ _ C).mp hCimg with ⟨D, _, hD0⟩
      exact (XBOOLE_0.empty_iff D).mp hD0

    let V := TARSKI.union (RELAT_1.image (Pr1 X Y) K)
    let W := SETFAM_1.meet (RELAT_1.image (Pr2 X Y) K)
    have hKo : TOPS_2.isOpenFamily (prodTop X Y) K := fun R hR => hHo R (hKH R hR)
    have hVo : PRE_TOPC.isOpen X V := hX.2.1 _
      (fun U hU => X.topology_family U ((th19 hX hY hKfam hKo).1 U hU))
      (fun U hU => (th19 hX hY hKfam hKo).1 U hU)
    have hVsub : V ⊆ X.carrier := (ZFMISC_1.def1 _ V).mp (X.topology_family V hVo)
    have hPr2Kfin : FINSET_1.isFinite (RELAT_1.image (Pr2 X Y) K) :=
      FINSET_1.image_isFinite (FUNCT_3.imageFunc_isFunction _) hKfin
    have hPr2Kopen : TOPS_2.isOpenFamily Y (RELAT_1.image (Pr2 X Y) K) := (th19 hX hY hKfam hKo).2
    have hPr2Kfam : STRUCT_0.isSubsetFamily (RELAT_1.image (Pr2 X Y) K) Y.toOneSorted :=
      fun U hU => Y.topology_family U (hPr2Kopen U hU)
    have hWo : PRE_TOPC.isOpen Y W := TOPS_2.th20 hY hPr2Kfam hPr2Kopen hPr2Kfin
    have hWsub : W ⊆ Y.carrier := (ZFMISC_1.def1 _ W).mp (Y.topology_family W hWo)
    have hPr2Kne : RELAT_1.image (Pr2 X Y) K ≠ (∅ : TarskiSet.{u}) := fun h0 => hKne (th20 hKfam (Or.inr h0))
    have htW : t ∈ W := by
      refine (SETFAM_1.def1 hPr2Kne).mpr (fun C hC => ?_)
      rcases th17 hKfam hC with ⟨D, hDsub, hDK, rfl⟩
      have hDm := hHmeet D (hKH D hDK)
      rcases XBOOLE_0.th7 hDm with ⟨p, hp⟩
      rcases (XBOOLE_0.def4 _ _ p).mp hp with ⟨hpD, hpAt⟩
      rcases (ZFMISC_1.def2 _ _ p).mp hpAt with ⟨a, t', _, ht', rfl⟩
      rw [(TARSKI.def1 t t').mp ht'] at hpD
      exact (pr2_image_eq hDsub t).mpr ⟨a, hpD⟩
    have hRectK : ∀ e, e ∈ K → e ⊆ G ∧ ∃ X1 Y1, X1 ⊆ X.carrier ∧ Y1 ⊆ Y.carrier ∧ e = ZFMISC_1.product X1 Y1 := by
      intro e he
      have heBA := hHBA e (hKH e he)
      rcases (AXIOMS.sep_iff _ _ e).mp heBA with ⟨heRect, heG⟩
      rcases (mem_prodRects hX hY).mp heRect with ⟨X1, Y1, hX1, hY1, rfl⟩
      exact ⟨heG, X1, Y1, (ZFMISC_1.def1 _ _).mp (X.topology_family _ hX1),
             (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1), rfl⟩
    refine ⟨V, W, ⟨hVsub, by rw [(TOPS_1.th23 hX hVsub).1 hVo]; change A ⊆ TARSKI.union (RELAT_1.image (Pr1 X Y) K); rw [← hFeq]; exact hFcov⟩,
            ⟨hWsub, by rw [(TOPS_1.th23 hY hWsub).1 hWo]; exact htW⟩,
            th15 hKfam hRectK⟩


-- ============================================================================
-- Section 3: Decompositions and Quotient Spaces (Def6 - Def12, Th26 - Th39)
-- ============================================================================

/-- Mizar BORSUK_1:def 6: TrivDecomp X = Class(id |X|). -/
noncomputable def TrivDecomp (X : STRUCT_0.OneSorted.{u}) : TarskiSet.{u} :=
  EQREL_1.Classes X.carrier (RELAT_1.id X.carrier)

private theorem id_class_eq {X x : TarskiSet.{u}} (hx : x ∈ X) :
    EQREL_1.Class (RELAT_1.id X) x = TARSKI.singleton x := by
  apply TARSKI.extensionality; intro y
  rw [TARSKI.def1, EQREL_1.Class, RELAT_1.def13]
  constructor
  · rintro ⟨z, hzy, hzx⟩
    rw [(TARSKI.def1 x z).mp hzx] at hzy
    exact ((RELAT_1.def10 X x y).mp hzy).2.symm
  · intro hy; rw [hy]
    exact ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩, (TARSKI.def1 x x).mpr rfl⟩

theorem TrivDecomp_isPartition (X : STRUCT_0.OneSorted.{u}) :
    EQREL_1.isPartition X.carrier (TrivDecomp X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases (EQREL_1.def3 (EQREL_1.th3 X.carrier)).mp hA with ⟨x, hx, rfl⟩
    rw [id_class_eq hx]
    exact (ZFMISC_1.def1 _ _).mpr (fun y hy => (TARSKI.def1 x y).mp hy ▸ hx)
  · apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    constructor
    · rintro ⟨A, hxA, hAT⟩
      rcases (EQREL_1.def3 (EQREL_1.th3 X.carrier)).mp hAT with ⟨y, hy, rfl⟩
      rw [id_class_eq hy] at hxA
      exact (TARSKI.def1 y x).mp hxA ▸ hy
    · intro hx
      refine ⟨EQREL_1.Class (RELAT_1.id X.carrier) x, ?_,
        (EQREL_1.def3 (EQREL_1.th3 X.carrier)).mpr ⟨x, hx, rfl⟩⟩
      rw [id_class_eq hx]; exact (TARSKI.def1 x x).mpr rfl
  · intro A hA
    rcases (EQREL_1.def3 (EQREL_1.th3 X.carrier)).mp hA with ⟨x, hx, rfl⟩
    rw [id_class_eq hx]
    refine ⟨ne_empty_of_mem ((TARSKI.def1 x x).mpr rfl), fun B hB => ?_⟩
    rcases (EQREL_1.def3 (EQREL_1.th3 X.carrier)).mp hB with ⟨y, hy, rfl⟩
    rw [id_class_eq hy]
    by_cases hxy : x = y
    · exact Or.inl (by rw [hxy])
    · right; apply XBOOLE_0.empty_eq; rintro ⟨z, hz⟩
      rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨h1, h2⟩
      exact hxy (((TARSKI.def1 x z).mp h1).symm.trans ((TARSKI.def1 y z).mp h2))

/-- Registration 6: TrivDecomp X is non-empty when X is non-empty. -/
theorem TrivDecomp_nonempty {X : STRUCT_0.OneSorted.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u})) :
    TrivDecomp X ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hX with ⟨x, hx⟩
  exact ne_empty_of_mem ((EQREL_1.def3 (EQREL_1.th3 X.carrier)).mpr ⟨x, hx, rfl⟩)

/-- Mizar BORSUK_1:26: A ∈ TrivDecomp X → ∃ x ∈ |X|, A = {x}. -/
theorem th26 {X : STRUCT_0.OneSorted.{u}} {A : TarskiSet.{u}} (hA : A ∈ TrivDecomp X) :
    ∃ x, x ∈ X.carrier ∧ A = TARSKI.singleton x := by
  rcases (EQREL_1.def3 (EQREL_1.th3 X.carrier)).mp hA with ⟨x, hx, rfl⟩
  exact ⟨x, hx, id_class_eq hx⟩

/-- Mizar BORSUK_1:def 7: Quotient topological space `space D`. -/
noncomputable def space (X : PRE_TOPC.TopStruct.{u}) (D : TarskiSet.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := D
  topology := AXIOMS.sep (ZFMISC_1.bool D) (fun A => TARSKI.union A ∈ X.topology)
  topology_family := fun _ hA => ((AXIOMS.sep_iff _ _ _).mp hA).1

theorem space_isTopSpace {X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hD : EQREL_1.isPartition X.carrier D) :
    PRE_TOPC.isTopSpace (space X D) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (AXIOMS.sep_iff _ _ D).mpr ⟨(ZFMISC_1.def1 _ D).mpr (fun _ h => h), hD.2.1.symm ▸ hX.1⟩
  · intro F _ hF
    have hUFsub : TARSKI.union F ⊆ D := by
      intro a ha; rcases (TARSKI.def4 F a).mp ha with ⟨A, haA, hAF⟩
      exact (ZFMISC_1.def1 _ A).mp ((AXIOMS.sep_iff _ _ A).mp (hF A hAF)).1 a haA
    have hUopen : TARSKI.union (TARSKI.union F) ∈ X.topology := by
      let G := AXIOMS.sep X.topology (fun U => ∃ A, A ∈ F ∧ U = TARSKI.union A)
      have heq : TARSKI.union (TARSKI.union F) = TARSKI.union G := by
        apply TARSKI.extensionality; intro x
        rw [TARSKI.def4, TARSKI.def4]
        constructor
        · rintro ⟨B, hxB, hBUF⟩
          rcases (TARSKI.def4 F B).mp hBUF with ⟨A, hBA, hAF⟩
          exact ⟨TARSKI.union A, (TARSKI.def4 A x).mpr ⟨B, hxB, hBA⟩,
            (AXIOMS.sep_iff _ _ _).mpr ⟨((AXIOMS.sep_iff _ _ A).mp (hF A hAF)).2, A, hAF, rfl⟩⟩
        · rintro ⟨U, hxU, hUG⟩
          rcases ((AXIOMS.sep_iff _ _ U).mp hUG).2 with ⟨A, hAF, rfl⟩
          rcases (TARSKI.def4 A x).mp hxU with ⟨B, hxB, hBA⟩
          exact ⟨B, hxB, (TARSKI.def4 F B).mpr ⟨A, hBA, hAF⟩⟩
      rw [heq]; exact hX.2.1 G (fun U hU => X.topology_family U ((AXIOMS.sep_iff _ _ U).mp hU).1) (fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1)
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUFsub, hUopen⟩
  · intro A B _ _ hA hB
    rcases (AXIOMS.sep_iff _ _ A).mp hA with ⟨hAD, hAu⟩
    rcases (AXIOMS.sep_iff _ _ B).mp hB with ⟨hBD, hBu⟩
    have hABsub : A ∩ B ⊆ D := fun x hx => (ZFMISC_1.def1 _ A).mp hAD x ((XBOOLE_0.def4 A B x).mp hx).1
    have hinter : TARSKI.union (A ∩ B) = TARSKI.union A ∩ TARSKI.union B := by
      apply TARSKI.extensionality; intro x
      rw [TARSKI.def4, XBOOLE_0.def4, TARSKI.def4, TARSKI.def4]
      constructor
      · rintro ⟨C, hxC, hCAB⟩
        rcases (XBOOLE_0.def4 A B C).mp hCAB with ⟨hCA, hCB⟩
        exact ⟨⟨C, hxC, hCA⟩, ⟨C, hxC, hCB⟩⟩
      · rintro ⟨⟨C1, hx1, hC1A⟩, ⟨C2, hx2, hC2B⟩⟩
        have hC1D : C1 ∈ D := (ZFMISC_1.def1 _ A).mp hAD C1 hC1A
        have hC2D : C2 ∈ D := (ZFMISC_1.def1 _ B).mp hBD C2 hC2B
        rcases (hD.2.2 C1 hC1D).2 C2 hC2D with heq | hdisj
        · subst heq; exact ⟨C1, hx1, (XBOOLE_0.def4 A B C1).mpr ⟨hC1A, hC2B⟩⟩
        · exact False.elim ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 C1 C2 x).mpr ⟨hx1, hx2⟩))
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hABsub, ?_⟩
    rw [hinter]; exact hX.2.2 _ _ ((ZFMISC_1.def1 _ _).mp (X.topology_family _ hAu)) ((ZFMISC_1.def1 _ _).mp (X.topology_family _ hBu)) hAu hBu

/-- Registration 7: space D is non-empty when X is non-empty. -/
theorem space_nonempty {X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hD : EQREL_1.isPartition X.carrier D) :
    (space X D).carrier ≠ (∅ : TarskiSet.{u}) := by
  intro hD0
  rcases XBOOLE_0.th7 hX with ⟨x, hx⟩
  have hD0' : D = (∅ : TarskiSet.{u}) := hD0
  rw [← hD.2.1, hD0', ZFMISC_1.th2] at hx
  exact (XBOOLE_0.empty_iff x).mp hx

/-- Mizar BORSUK_1:27: union A ∈ topology X ↔ A ∈ topology (space D). -/
theorem th27 {X : PRE_TOPC.TopStruct.{u}} {D A : TarskiSet.{u}} (hAD : A ⊆ D) :
    TARSKI.union A ∈ X.topology ↔ A ∈ (space X D).topology := by
  change TARSKI.union A ∈ X.topology ↔ A ∈ AXIOMS.sep (ZFMISC_1.bool D) (fun B => TARSKI.union B ∈ X.topology)
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => ⟨(ZFMISC_1.def1 _ A).mpr hAD, h⟩, fun h => h.2⟩

/-- Mizar BORSUK_1:def 8: Canonical quotient projection Proj D = proj D. -/
noncomputable def Proj (X : PRE_TOPC.TopStruct.{u}) (D : TarskiSet.{u}) : TarskiSet.{u} :=
  EQREL_1.proj X.carrier D

private theorem Proj_isFunctionOf {X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hD : EQREL_1.isPartition X.carrier D) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (Proj X D) X.carrier D :=
  EQREL_1.proj_isFunctionOf hD hDne

private theorem Proj_invimage_eq_union {X : PRE_TOPC.TopStruct.{u}} {D A : TarskiSet.{u}}
    (hD : EQREL_1.isPartition X.carrier D) (hDne : D ≠ (∅ : TarskiSet.{u})) (hAD : A ⊆ D) :
    RELAT_1.invimage (Proj X D) A = TARSKI.union A := by
  have hfn := Proj_isFunctionOf (X := X) hD hDne
  apply TARSKI.extensionality; intro x
  rw [invimage_iff_apply hfn hDne, TARSKI.def4]
  constructor
  · rintro ⟨hxX, hpxA⟩
    exact ⟨FUNCT_1.apply (Proj X D) x, EQREL_1.def9 hD hxX, hpxA⟩
  · rintro ⟨C, hxC, hCA⟩
    have hCD : C ∈ D := hAD C hCA
    have hxX : x ∈ X.carrier := hD.2.1 ▸ (TARSKI.def4 D x).mpr ⟨C, hxC, hCD⟩
    have hpxD : FUNCT_1.apply (Proj X D) x ∈ D := fn_apply_mem hfn hDne hxX
    have hxpx : x ∈ FUNCT_1.apply (Proj X D) x := EQREL_1.def9 hD hxX
    rcases (hD.2.2 _ hpxD).2 C hCD with heq | hdisj
    · exact ⟨hxX, heq ▸ hCA⟩
    · exact False.elim ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 _ C x).mpr ⟨hxpx, hxC⟩))

theorem Proj_isContinuous {X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hD : EQREL_1.isPartition X.carrier D)
    (hDne : D ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isContinuous X (space X D) (Proj X D) := by
  refine (continuous_iff_open hX (space_isTopSpace hX hD) hDne (Proj_isFunctionOf hD hDne)).mpr ?_
  intro A hAD hAo
  change PRE_TOPC.isOpen X (RELAT_1.invimage (Proj X D) A)
  rw [Proj_invimage_eq_union hD hDne hAD]
  exact (th27 hAD).mpr hAo

/-- Mizar BORSUK_1:28: W ∈ (Proj D).W. -/
theorem th28 {X : PRE_TOPC.TopStruct.{u}} {D W : TarskiSet.{u}}
    (hD : EQREL_1.isPartition X.carrier D) (hW : W ∈ X.carrier) :
    W ∈ FUNCT_1.apply (Proj X D) W :=
  EQREL_1.def9 hD hW

/-- Mizar BORSUK_1:29: ∀ W ∈ |space D|, ∃ W' ∈ |X|, (Proj D).W' = W. -/
theorem th29 {X : PRE_TOPC.TopStruct.{u}} {D W : TarskiSet.{u}}
    (hD : EQREL_1.isPartition X.carrier D) (hW : W ∈ D) :
    ∃ W', W' ∈ X.carrier ∧ FUNCT_1.apply (Proj X D) W' = W := by
  have hDne : D ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hW
  rcases XBOOLE_0.th7 (hD.2.2 W hW).1 with ⟨w, hwW⟩
  have hwX : w ∈ X.carrier := hD.2.1 ▸ (TARSKI.def4 D w).mpr ⟨W, hwW, hW⟩
  have hpwD : FUNCT_1.apply (Proj X D) w ∈ D := fn_apply_mem (Proj_isFunctionOf hD hDne) hDne hwX
  have hwpw : w ∈ FUNCT_1.apply (Proj X D) w := th28 hD hwX
  rcases (hD.2.2 _ hpwD).2 W hW with heq | hdisj
  · exact ⟨w, hwX, heq⟩
  · exact False.elim ((XBOOLE_0.empty_iff w).mp (hdisj ▸ (XBOOLE_0.def4 _ W w).mpr ⟨hwpw, hwW⟩))

/-- Mizar BORSUK_1:30: rng (Proj D) = |space D|. -/
theorem th30 {X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hD : EQREL_1.isPartition X.carrier D) (hDne : D ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (Proj X D) = (space X D).carrier := by
  have hfn := Proj_isFunctionOf (X := X) hD hDne
  apply TARSKI.extensionality; intro W
  constructor
  · intro hW; rcases (RELAT_1.rng_iff _ W).mp hW with ⟨x, hxW⟩
    exact ((ZFMISC_1.th87).mp (hfn.1.2 _ hxW)).2
  · intro hWD
    rcases th29 hD hWD with ⟨w, hwX, rfl⟩
    exact (FUNCT_1.def3 hfn.1.1.2).mpr ⟨w, (hfn.2.1 hDne).symm ▸ hwX, rfl⟩

/-- Mizar BORSUK_1:def 9: TrivExt D = D ∪ { {p} | p ∈ |XX|  |X| }. -/
noncomputable def TrivExt (XX X : PRE_TOPC.TopStruct.{u}) (D : TarskiSet.{u}) : TarskiSet.{u} :=
  D ∪ AXIOMS.sep (ZFMISC_1.bool XX.carrier) (fun A => ∃ p, p ∈ XX.carrier ∧ p ∉ X.carrier ∧ A = TARSKI.singleton p)

theorem TrivExt_isPartition {XX X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hSub : PRE_TOPC.isSubSpace X XX) (hD : EQREL_1.isPartition X.carrier D) :
    EQREL_1.isPartition XX.carrier (TrivExt XX X D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases (XBOOLE_0.def3 _ _ A).mp hA with hAD | hAs
    · exact (ZFMISC_1.def1 _ A).mpr (fun x hx => hSub.1 x ((ZFMISC_1.def1 _ A).mp (hD.1 A hAD) x hx))
    · exact ((AXIOMS.sep_iff _ _ A).mp hAs).1
  · apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    constructor
    · rintro ⟨A, hxA, hAE⟩
      rcases (XBOOLE_0.def3 _ _ A).mp hAE with hAD | hAs
      · exact hSub.1 x ((ZFMISC_1.def1 _ A).mp (hD.1 A hAD) x hxA)
      · exact (ZFMISC_1.def1 _ A).mp ((AXIOMS.sep_iff _ _ A).mp hAs).1 x hxA
    · intro hxXX
      by_cases hxX : x ∈ X.carrier
      · rcases (TARSKI.def4 D x).mp (hD.2.1.symm ▸ hxX) with ⟨A, hxA, hAD⟩
        exact ⟨A, hxA, (XBOOLE_0.def3 _ _ A).mpr (Or.inl hAD)⟩
      · refine ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl,
          (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((AXIOMS.sep_iff _ _ _).mpr
            ⟨(ZFMISC_1.def1 _ _).mpr (fun y hy => (TARSKI.def1 x y).mp hy ▸ hxXX), x, hxXX, hxX, rfl⟩))⟩
  · intro A hA
    have hAne : A ≠ (∅ : TarskiSet.{u}) := by
      rcases (XBOOLE_0.def3 _ _ A).mp hA with hAD | hAs
      · exact (hD.2.2 A hAD).1
      · rcases ((AXIOMS.sep_iff _ _ A).mp hAs).2 with ⟨p, _, _, rfl⟩
        exact ne_empty_of_mem ((TARSKI.def1 p p).mpr rfl)
    refine ⟨hAne, fun B hB => ?_⟩
    rcases (XBOOLE_0.def3 _ _ A).mp hA with hAD | hAs <;>
    rcases (XBOOLE_0.def3 _ _ B).mp hB with hBD | hBs
    · exact (hD.2.2 A hAD).2 B hBD
    · right; apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      rcases (XBOOLE_0.def4 A B x).mp hx with ⟨hxA, hxB⟩
      rcases ((AXIOMS.sep_iff _ _ B).mp hBs).2 with ⟨p, _, hpnotX, rfl⟩
      rw [(TARSKI.def1 p x).mp hxB] at hxA
      exact hpnotX ((ZFMISC_1.def1 _ A).mp (hD.1 A hAD) p hxA)
    · right; apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      rcases (XBOOLE_0.def4 A B x).mp hx with ⟨hxA, hxB⟩
      rcases ((AXIOMS.sep_iff _ _ A).mp hAs).2 with ⟨p, _, hpnotX, rfl⟩
      rw [(TARSKI.def1 p x).mp hxA] at hxB
      exact hpnotX ((ZFMISC_1.def1 _ B).mp (hD.1 B hBD) p hxB)
    · rcases ((AXIOMS.sep_iff _ _ A).mp hAs).2 with ⟨p, _, _, rfl⟩
      rcases ((AXIOMS.sep_iff _ _ B).mp hBs).2 with ⟨q, _, _, rfl⟩
      by_cases hpq : p = q
      · exact Or.inl (by rw [hpq])
      · right; apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
        rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨h1, h2⟩
        exact hpq (((TARSKI.def1 p x).mp h1).symm.trans ((TARSKI.def1 q x).mp h2))

/-- Mizar BORSUK_1:31: A ∈ TrivExt D → A ∈ D ∨ ∃ x ∈ |XX|  |X|, A = {x}. -/
theorem th31 {XX X : PRE_TOPC.TopStruct.{u}} {D A : TarskiSet.{u}}
    (hA : A ∈ TrivExt XX X D) :
    A ∈ D ∨ ∃ x, x ∈ XX.carrier ∧ x ∉ X.carrier ∧ A = TARSKI.singleton x := by
  rcases (XBOOLE_0.def3 _ _ A).mp hA with hAD | hAs
  · exact Or.inl hAD
  · exact Or.inr ((AXIOMS.sep_iff _ _ A).mp hAs).2

/-- Mizar BORSUK_1:32: x ∈ |XX|  |X| → {x} ∈ TrivExt D. -/
theorem th32 {XX X : PRE_TOPC.TopStruct.{u}} {D x : TarskiSet.{u}}
    (hxXX : x ∈ XX.carrier) (hxX : x ∉ X.carrier) :
    TARSKI.singleton x ∈ TrivExt XX X D :=
  (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((AXIOMS.sep_iff _ _ _).mpr
    ⟨(ZFMISC_1.def1 _ _).mpr (fun y hy => (TARSKI.def1 x y).mp hy ▸ hxXX), x, hxXX, hxX, rfl⟩))

/-- Mizar BORSUK_1:33: W ∈ |X| → Proj(TrivExt D).W = Proj(D).W. -/
theorem th33 {XX X : PRE_TOPC.TopStruct.{u}} {D W : TarskiSet.{u}}
    (hSub : PRE_TOPC.isSubSpace X XX) (hD : EQREL_1.isPartition X.carrier D)
    (hWX : W ∈ X.carrier) :
    FUNCT_1.apply (Proj XX (TrivExt XX X D)) W = FUNCT_1.apply (Proj X D) W := by
  have hE := TrivExt_isPartition hSub hD
  have hDne : D ≠ (∅ : TarskiSet.{u}) := space_nonempty (ne_empty_of_mem hWX) hD
  have hEne : TrivExt XX X D ≠ (∅ : TarskiSet.{u}) := space_nonempty (ne_empty_of_mem (hSub.1 W hWX)) hE
  have h1 : FUNCT_1.apply (Proj XX (TrivExt XX X D)) W ∈ TrivExt XX X D :=
    fn_apply_mem (Proj_isFunctionOf hE hEne) hEne (hSub.1 W hWX)
  have h2 : FUNCT_1.apply (Proj X D) W ∈ TrivExt XX X D :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl (fn_apply_mem (Proj_isFunctionOf hD hDne) hDne hWX))
  rcases (hE.2.2 _ h1).2 _ h2 with heq | hdisj
  · exact heq
  · exact False.elim ((XBOOLE_0.empty_iff W).mp (hdisj ▸ (XBOOLE_0.def4 _ _ W).mpr
      ⟨th28 hE (hSub.1 W hWX), th28 hD hWX⟩))

/-- Mizar BORSUK_1:34: W ∈ |XX|  |X| → Proj(TrivExt D).W = {W}. -/
theorem th34 {XX X : PRE_TOPC.TopStruct.{u}} {D W : TarskiSet.{u}}
    (hSub : PRE_TOPC.isSubSpace X XX) (hD : EQREL_1.isPartition X.carrier D)
    (hWXX : W ∈ XX.carrier) (hWX : W ∉ X.carrier) :
    FUNCT_1.apply (Proj XX (TrivExt XX X D)) W = TARSKI.singleton W := by
  have hE := TrivExt_isPartition hSub hD
  have hEne : TrivExt XX X D ≠ (∅ : TarskiSet.{u}) := space_nonempty (ne_empty_of_mem hWXX) hE
  have h1 : FUNCT_1.apply (Proj XX (TrivExt XX X D)) W ∈ TrivExt XX X D :=
    fn_apply_mem (Proj_isFunctionOf hE hEne) hEne hWXX
  have h2 : TARSKI.singleton W ∈ TrivExt XX X D := th32 hWXX hWX
  rcases (hE.2.2 _ h1).2 _ h2 with heq | hdisj
  · exact heq
  · exact False.elim ((XBOOLE_0.empty_iff W).mp (hdisj ▸ (XBOOLE_0.def4 _ _ W).mpr
      ⟨th28 hE hWXX, (TARSKI.def1 W W).mpr rfl⟩))

/-- Mizar BORSUK_1:35: W ∉ |X| ∧ Proj(TrivExt D).W = Proj(TrivExt D).W' → W = W'. -/
theorem th35 {XX X : PRE_TOPC.TopStruct.{u}} {D W W' : TarskiSet.{u}}
    (hSub : PRE_TOPC.isSubSpace X XX) (hD : EQREL_1.isPartition X.carrier D)
    (hWXX : W ∈ XX.carrier) (hW'XX : W' ∈ XX.carrier) (hWX : W ∉ X.carrier)
    (heq : FUNCT_1.apply (Proj XX (TrivExt XX X D)) W = FUNCT_1.apply (Proj XX (TrivExt XX X D)) W') :
    W = W' := by
  have hE := TrivExt_isPartition hSub hD
  have hW'in : W' ∈ FUNCT_1.apply (Proj XX (TrivExt XX X D)) W := heq ▸ th28 hE hW'XX
  rw [th34 hSub hD hWXX hWX] at hW'in
  exact ((TARSKI.def1 W W').mp hW'in).symm

/-- Mizar BORSUK_1:36: Proj(TrivExt D).e ∈ |space D| → e ∈ |X|. -/
theorem th36 {XX X : PRE_TOPC.TopStruct.{u}} {D e : TarskiSet.{u}}
    (hSub : PRE_TOPC.isSubSpace X XX) (hD : EQREL_1.isPartition X.carrier D)
    (heXX : e ∈ XX.carrier) (hmem : FUNCT_1.apply (Proj XX (TrivExt XX X D)) e ∈ (space X D).carrier) :
    e ∈ X.carrier := by
  have hE := TrivExt_isPartition hSub hD
  exact (ZFMISC_1.def1 _ _).mp (hD.1 _ hmem) e (th28 hE heXX)

/-- Mizar BORSUK_1:37: e ∈ |X| → Proj(TrivExt D).e ∈ |space D|. -/
theorem th37 {XX X : PRE_TOPC.TopStruct.{u}} {D e : TarskiSet.{u}}
    (hSub : PRE_TOPC.isSubSpace X XX) (hD : EQREL_1.isPartition X.carrier D)
    (heX : e ∈ X.carrier) :
    FUNCT_1.apply (Proj XX (TrivExt XX X D)) e ∈ (space X D).carrier := by
  rw [th33 hSub hD heX]
  exact fn_apply_mem (Proj_isFunctionOf hD (space_nonempty (ne_empty_of_mem heX) hD)) (space_nonempty (ne_empty_of_mem heX) hD) heX

/-- Mizar BORSUK_1:def 10: u.s.c._decomposition of X. -/
def isUSCDecomposition (X : PRE_TOPC.TopStruct.{u}) (D : TarskiSet.{u}) : Prop :=
  EQREL_1.isPartition X.carrier D ∧ D ≠ (∅ : TarskiSet.{u}) ∧
  ∀ A, A ∈ D → ∀ V, CONNSP_2.isNeighborhoodOfSet X A V →
    ∃ W, PRE_TOPC.isOpen X W ∧ A ⊆ W ∧ W ⊆ V ∧
      ∀ B, B ∈ D → B ∩ W ≠ (∅ : TarskiSet.{u}) → B ⊆ W

/-- Mizar BORSUK_1:38: D u.s.c._decomposition of X, t ∈ |space D|, G nbhd of (Proj D)"{t} → (Proj D).:G nbhd of t. -/
theorem th38 {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    {D t G : TarskiSet.{u}} (hD : isUSCDecomposition X D) (ht : t ∈ D)
    (hG : CONNSP_2.isNeighborhoodOfSet X (RELAT_1.invimage (Proj X D) (TARSKI.singleton t)) G) :
    CONNSP_2.isNeighborhoodOfPoint (space X D) t (RELAT_1.image (Proj X D) G) := by
  have hfn := Proj_isFunctionOf (X := X) hD.1 hD.2.1
  have hpre : RELAT_1.invimage (Proj X D) (TARSKI.singleton t) = t := by
    rw [Proj_invimage_eq_union hD.1 hD.2.1 (fun x hx => (TARSKI.def1 t x).mp hx ▸ ht), ZFMISC_1.th25]
  rw [hpre] at hG
  rcases hD.2.2 t ht G hG with ⟨W, hWo, htW, hWG, hsat⟩
  let U := RELAT_1.image (Proj X D) W
  have hUD : U ⊆ D := fun y hy => by
    rcases (image_iff_apply hfn hD.2.1).mp hy with ⟨x, hxX, _, rfl⟩
    exact fn_apply_mem hfn hD.2.1 hxX
  have hImgSub : RELAT_1.image (Proj X D) G ⊆ D := fun y hy => by
    rcases (image_iff_apply hfn hD.2.1).mp hy with ⟨x, hxX, _, rfl⟩
    exact fn_apply_mem hfn hD.2.1 hxX
  have hUeq : TARSKI.union U = W := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    constructor
    · rintro ⟨B, hxB, hBU⟩
      rcases (image_iff_apply hfn hD.2.1).mp hBU with ⟨w, hwX, hwW, rfl⟩
      have hBD : FUNCT_1.apply (Proj X D) w ∈ D := fn_apply_mem hfn hD.2.1 hwX
      have hmeet : (FUNCT_1.apply (Proj X D) w) ∩ W ≠ (∅ : TarskiSet.{u}) := fun hdisj =>
        (XBOOLE_0.empty_iff w).mp (hdisj ▸ (XBOOLE_0.def4 _ W w).mpr ⟨th28 hD.1 hwX, hwW⟩)
      exact hsat _ hBD hmeet x hxB
    · intro hxW
      have hxX : x ∈ X.carrier := (ZFMISC_1.def1 _ W).mp (X.topology_family W hWo) x hxW
      exact ⟨FUNCT_1.apply (Proj X D) x, th28 hD.1 hxX,
        (image_iff_apply hfn hD.2.1).mpr ⟨x, hxX, hxW, rfl⟩⟩
  have hUo : PRE_TOPC.isOpen (space X D) U := (th27 hUD).mp (hUeq.symm ▸ hWo)
  have hUG : U ⊆ RELAT_1.image (Proj X D) G := fun y hy => by
    rcases (image_iff_apply hfn hD.2.1).mp hy with ⟨x, hxX, hxW, rfl⟩
    exact (image_iff_apply hfn hD.2.1).mpr ⟨x, hxX, hWG x hxW, rfl⟩
  have htU : t ∈ U := by
    rcases th29 hD.1 ht with ⟨x, hxX, hpx⟩
    have hxt : x ∈ t := hpx ▸ th28 hD.1 hxX
    exact (image_iff_apply hfn hD.2.1).mpr ⟨x, hxX, htW x hxt, hpx⟩
  exact ⟨hImgSub, TOPS_1.th24 (space_isTopSpace hX hD.1) hUD hUo hUG t htU⟩

/-- Mizar BORSUK_1:39: TrivDecomp X is a u.s.c._decomposition of X. -/
theorem th39 {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) :
    isUSCDecomposition X (TrivDecomp X.toOneSorted) := by
  refine ⟨TrivDecomp_isPartition X.toOneSorted, TrivDecomp_nonempty hXne, ?_⟩
  intro A hA V hV
  refine ⟨TOPS_1.Int X V, TOPS_1.Int_isOpen hX V, hV.2, TOPS_1.th16 hV.1, fun B hB hmeet => ?_⟩
  rcases th26 hB with ⟨y, _, rfl⟩
  rcases XBOOLE_0.th7 hmeet with ⟨z, hz⟩
  rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hzy, hzI⟩
  rw [(TARSKI.def1 y z).mp hzy] at hzI
  intro w hw; rw [(TARSKI.def1 y w).mp hw]; exact hzI

/-- Mizar BORSUK_1:def 11: closed SubSpace of X. -/
def isClosedSubSpace (X IT : PRE_TOPC.TopStruct.{u}) : Prop :=
  PRE_TOPC.isSubSpace IT X ∧ PRE_TOPC.isClosed X IT.carrier

/-- Registration 8 & 9: X itself is a closed SubSpace of X. -/
theorem self_isClosedSubSpace {X : PRE_TOPC.TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isClosedSubSpace X X := by
  refine ⟨⟨fun _ h => h, fun A hA => ⟨fun hAo => ⟨A, hA, hAo, by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]
      exact ⟨fun hx => ⟨hx, hA x hx⟩, fun h => h.1⟩⟩,
    fun ⟨B, hBX, hBo, hEq⟩ => by
      have hBA : B ∩ X.carrier = B := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]
        exact ⟨fun h => h.1, fun hx => ⟨hx, hBX x hx⟩⟩
      rw [hEq, hBA]; exact hBo⟩⟩, ?_⟩
  unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
  have h0 : XBOOLE_0.sdiffSet X.carrier X.carrier = (∅ : TarskiSet.{u}) :=
    XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).2 ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  rw [h0]; exact PRE_TOPC.th1 hX

/-- Redefinition: TrivExt D is a u.s.c._decomposition of XX when X is closed in XX. -/
theorem TrivExt_isUSCDecomposition {XX X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hXX : PRE_TOPC.isTopSpace XX) (hXclosed : isClosedSubSpace XX X)
    (hD : isUSCDecomposition X D) :
    isUSCDecomposition XX (TrivExt XX X D) := by
  have hX := PRE_TOPC.subSpace_isTopSpace hXX hXclosed.1
  have hE := TrivExt_isPartition hXclosed.1 hD.1
  have hEne : TrivExt XX X D ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hD.2.1 with ⟨A, hA⟩
    exact ne_empty_of_mem ((XBOOLE_0.def3 _ _ A).mpr (Or.inl hA))
  refine ⟨hE, hEne, fun A hA V hV => ?_⟩
  rcases th31 hA with hAD | ⟨p, hpXX, hpnotX, rfl⟩
  · -- A ∈ D
    have hIntV_open : PRE_TOPC.isOpen XX (TOPS_1.Int XX V) := TOPS_1.Int_isOpen hXX V
    have hIntCap_sub : TOPS_1.Int XX V ∩ X.carrier ⊆ X.carrier := fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
    have hIntCap_open : PRE_TOPC.isOpen X (TOPS_1.Int XX V ∩ X.carrier) :=
      (hXclosed.1.2 _ hIntCap_sub).mpr ⟨TOPS_1.Int XX V, TOPS_1.Int_isSubset XX V, hIntV_open, rfl⟩
    have hVXnb : CONNSP_2.isNeighborhoodOfSet X A (TOPS_1.Int XX V ∩ X.carrier) := by
      refine ⟨hIntCap_sub, fun x hxA => ?_⟩
      have hxX : x ∈ X.carrier := (ZFMISC_1.def1 _ A).mp (hD.1.1 A hAD) x hxA
      rw [(TOPS_1.th23 hX hIntCap_sub).1 hIntCap_open]
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨hV.2 x hxA, hxX⟩
    rcases hD.2.2 A hAD (TOPS_1.Int XX V ∩ X.carrier) hVXnb with ⟨W0, hW0o, hAW0, hW0sub, hsat0⟩
    have hW0X : W0 ⊆ X.carrier := (ZFMISC_1.def1 _ W0).mp (X.topology_family W0 hW0o)
    rcases (hXclosed.1.2 W0 hW0X).mp hW0o with ⟨U, hUX, hUo, hW0eq⟩
    let W := (U ∩ TOPS_1.Int XX V) ∪ (XBOOLE_0.sdiffSet (TOPS_1.Int XX V) X.carrier)
    have hXcompl : PRE_TOPC.isOpen XX (XBOOLE_0.sdiffSet XX.carrier X.carrier) := hXclosed.2
    have hDiffEq : XBOOLE_0.sdiffSet (TOPS_1.Int XX V) X.carrier = TOPS_1.Int XX V ∩ (XBOOLE_0.sdiffSet XX.carrier X.carrier) := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.sdiffSet_iff, XBOOLE_0.def4, XBOOLE_0.sdiffSet_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, TOPS_1.Int_isSubset XX V x h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    have hWo : PRE_TOPC.isOpen XX W := by
      have h1 := hXX.2.2 U (TOPS_1.Int XX V) hUX (TOPS_1.Int_isSubset XX V) hUo hIntV_open
      have h2 : PRE_TOPC.isOpen XX (XBOOLE_0.sdiffSet (TOPS_1.Int XX V) X.carrier) := by
        rw [hDiffEq]; exact hXX.2.2 _ _ (TOPS_1.Int_isSubset XX V) ((ZFMISC_1.def1 _ _).mp (XX.topology_family _ hXcompl)) hIntV_open hXcompl
      exact union_isOpen hXX h1 h2
    refine ⟨W, hWo, ?_, ?_, ?_⟩
    · intro x hxA
      have hxW0 := hAW0 x hxA
      rw [hW0eq] at hxW0
      exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def4 _ _ x).mpr ⟨((XBOOLE_0.def4 _ _ x).mp hxW0).1, hV.2 x hxA⟩))
    · intro x hxW
      rcases (XBOOLE_0.def3 _ _ x).mp hxW with h1 | h2
      · exact TOPS_1.th16 hV.1 x ((XBOOLE_0.def4 _ _ x).mp h1).2
      · exact TOPS_1.th16 hV.1 x ((XBOOLE_0.sdiffSet_iff _ _ x).mp h2).1
    · intro B hBE hmeet
      rcases th31 hBE with hBD | ⟨q, _, hqnotX, rfl⟩
      · rcases XBOOLE_0.th7 hmeet with ⟨z, hz⟩
        rcases (XBOOLE_0.def4 B W z).mp hz with ⟨hzB, hzW⟩
        have hzX : z ∈ X.carrier := (ZFMISC_1.def1 _ B).mp (hD.1.1 B hBD) z hzB
        have hzW0 : z ∈ W0 := by
          rcases (XBOOLE_0.def3 _ _ z).mp hzW with h1 | h2
          · rw [hW0eq]; exact (XBOOLE_0.def4 U X.carrier z).mpr ⟨((XBOOLE_0.def4 _ _ z).mp h1).1, hzX⟩
          · exact False.elim (((XBOOLE_0.sdiffSet_iff _ _ z).mp h2).2 hzX)
        have hBW0 : B ⊆ W0 := hsat0 B hBD (fun hdisj => (XBOOLE_0.empty_iff z).mp (hdisj ▸ (XBOOLE_0.def4 B W0 z).mpr ⟨hzB, hzW0⟩))
        intro x hxB
        have hxW0 := hBW0 x hxB
        have hxU : x ∈ U := ((XBOOLE_0.def4 U X.carrier x).mp (hW0eq ▸ hxW0)).1
        have hxIV : x ∈ TOPS_1.Int XX V := ((XBOOLE_0.def4 _ _ x).mp (hW0sub x hxW0)).1
        exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def4 _ _ x).mpr ⟨hxU, hxIV⟩))
      · rcases XBOOLE_0.th7 hmeet with ⟨z, hz⟩
        rcases (XBOOLE_0.def4 _ W z).mp hz with ⟨hzq, hzW⟩
        rw [(TARSKI.def1 q z).mp hzq] at hzW
        intro x hx; rw [(TARSKI.def1 q x).mp hx]; exact hzW
  · -- A = {p} with p ∉ X.carrier
    let W := XBOOLE_0.sdiffSet (TOPS_1.Int XX V) X.carrier
    have hXcompl : PRE_TOPC.isOpen XX (XBOOLE_0.sdiffSet XX.carrier X.carrier) := hXclosed.2
    have hDiffEq : W = TOPS_1.Int XX V ∩ (XBOOLE_0.sdiffSet XX.carrier X.carrier) := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.sdiffSet_iff, XBOOLE_0.def4, XBOOLE_0.sdiffSet_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, TOPS_1.Int_isSubset XX V x h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    have hWo : PRE_TOPC.isOpen XX W := by
      rw [hDiffEq]; exact hXX.2.2 _ _ (TOPS_1.Int_isSubset XX V) ((ZFMISC_1.def1 _ _).mp (XX.topology_family _ hXcompl)) (TOPS_1.Int_isOpen hXX V) hXcompl
    refine ⟨W, hWo, fun x hx => ?_, fun x hx => TOPS_1.th16 hV.1 x ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1, fun B hBE hmeet => ?_⟩
    · rw [(TARSKI.def1 p x).mp hx]
      exact (XBOOLE_0.sdiffSet_iff _ _ p).mpr ⟨hV.2 p ((TARSKI.def1 p p).mpr rfl), hpnotX⟩
    · rcases th31 hBE with hBD | ⟨q, _, _, rfl⟩
      · rcases XBOOLE_0.th7 hmeet with ⟨z, hz⟩
        rcases (XBOOLE_0.def4 B W z).mp hz with ⟨hzB, hzW⟩
        exact False.elim (((XBOOLE_0.sdiffSet_iff _ _ z).mp hzW).2 ((ZFMISC_1.def1 _ B).mp (hD.1.1 B hBD) z hzB))
      · rcases XBOOLE_0.th7 hmeet with ⟨z, hz⟩
        rcases (XBOOLE_0.def4 _ W z).mp hz with ⟨hzq, hzW⟩
        rw [(TARSKI.def1 q z).mp hzq] at hzW
        intro x hx; rw [(TARSKI.def1 q x).mp hx]; exact hzW

/-- Mizar BORSUK_1:def 12: DECOMPOSITION-like (every element is compact). -/
def isDecompositionLike (X : PRE_TOPC.TopStruct.{u}) (D : TarskiSet.{u}) : Prop :=
  ∀ A, A ∈ D → COMPTS_1.isCompactSubset X A

def isDecomposition (X : PRE_TOPC.TopStruct.{u}) (D : TarskiSet.{u}) : Prop :=
  isUSCDecomposition X D ∧ isDecompositionLike X D

/-- Registration 10: TrivDecomp X is DECOMPOSITION-like. -/
theorem TrivDecomp_isDecomposition {X : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) :
    isDecomposition X (TrivDecomp X.toOneSorted) := by
  refine ⟨th39 hX hXne, fun A hA => ?_⟩
  rcases th26 hA with ⟨x, hx, rfl⟩
  exact singleton_isCompact hx

/-- Redefinition: TrivExt D is a DECOMPOSITION of XX when D is a DECOMPOSITION of closed X. -/
theorem TrivExt_isDecomposition {XX X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hXX : PRE_TOPC.isTopSpace XX) (hXclosed : isClosedSubSpace XX X)
    (hD : isDecomposition X D) :
    isDecomposition XX (TrivExt XX X D) := by
  refine ⟨TrivExt_isUSCDecomposition hXX hXclosed hD.1, fun A hA => ?_⟩
  rcases th31 hA with hAD | ⟨p, hpXX, _, rfl⟩
  · -- Compact subset of subspace X is compact in XX
    have hAcmpX := hD.2 A hAD
    have hAX : A ⊆ X.carrier := (ZFMISC_1.def1 _ A).mp (hD.1.1.1 A hAD)
    intro F hFfam hFcov hFo
    let FX := AXIOMS.sep (ZFMISC_1.bool X.carrier) (fun U => ∃ V, V ∈ F ∧ U = V ∩ X.carrier)
    have hFXfam : SETFAM_1.isSubsetFamily FX X.carrier := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
    have hFXcov : SETFAM_1.isCover FX A := fun x hxA => by
      rcases (TARSKI.def4 F x).mp (hFcov x hxA) with ⟨V, hxV, hVF⟩
      refine (TARSKI.def4 FX x).mpr ⟨V ∩ X.carrier, (XBOOLE_0.def4 V X.carrier x).mpr ⟨hxV, hAX x hxA⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun y hy => ((XBOOLE_0.def4 V X.carrier y).mp hy).2), V, hVF, rfl⟩⟩
    have hFXo : TOPS_2.isOpenFamily X FX := fun U hU => by
      rcases ((AXIOMS.sep_iff _ _ U).mp hU).2 with ⟨V, hVF, rfl⟩
      exact (hXclosed.1.2 _ (fun y hy => ((XBOOLE_0.def4 V X.carrier y).mp hy).2)).mpr ⟨V, (ZFMISC_1.def1 _ V).mp (hFfam V hVF), hFo V hVF, rfl⟩
    rcases hAcmpX FX hFXfam hFXcov hFXo with ⟨G0, _, hG0sub, hG0cov, hG0fin⟩
    have hex : ∀ U, U ∈ G0 → ∃ V, V ∈ F ∧ U = V ∩ X.carrier := fun U hU =>
      ((AXIOMS.sep_iff _ _ U).mp (hG0sub U hU)).2
    classical
    let pick : TarskiSet.{u} → TarskiSet.{u} := fun U => if h : U ∈ G0 then Classical.choose (hex U h) else ∅
    rcases FUNCT_1.sch_Lambda G0 pick with ⟨g, hgfn, hgdom, hgapp⟩
    let G := RELAT_1.rng g
    have hGF : G ⊆ F := fun V hVG => by
      rcases (FUNCT_1.def3 hgfn.2).mp hVG with ⟨U, hUd, rfl⟩
      rw [hgdom] at hUd; rw [hgapp U hUd]; simp only [pick, dite_eq_left hUd]
      exact (Classical.choose_spec (hex U hUd)).1
    refine ⟨G, fun V hVG => hFfam V (hGF V hVG), hGF, ?_, ?_⟩
    · intro x hxA
      rcases (TARSKI.def4 G0 x).mp (hG0cov x hxA) with ⟨U, hxU, hUG0⟩
      let V := Classical.choose (hex U hUG0)
      have hUeq : U = V ∩ X.carrier := (Classical.choose_spec (hex U hUG0)).2
      have hxV : x ∈ V := ((XBOOLE_0.def4 V X.carrier x).mp (hUeq ▸ hxU)).1
      have hVG : V ∈ G := (FUNCT_1.def3 hgfn.2).mpr ⟨U, hgdom.symm ▸ hUG0, by rw [hgapp U hUG0]; simp only [pick, dite_eq_left hUG0]; rfl⟩
      exact (TARSKI.def4 G x).mpr ⟨V, hxV, hVG⟩
    · have himg : G = RELAT_1.image g G0 := by
        apply TARSKI.extensionality; intro V
        rw [FUNCT_1.def3 hgfn.2, RELAT_1.def13]
        constructor
        · rintro ⟨U, hUd, rfl⟩; exact ⟨U, (@FUNCT_1.def2 g U).1 hUd, hgdom ▸ hUd⟩
        · rintro ⟨U, hUV, hUG0⟩
          have hUd : U ∈ RELAT_1.dom g := hgdom.symm ▸ hUG0
          exact ⟨U, hUd, (hgfn.2 U _ V ((@FUNCT_1.def2 g U).1 hUd) hUV).symm⟩
      rw [himg]; exact FINSET_1.image_isFinite hgfn hG0fin
  · exact singleton_isCompact hpXX

/-- Redefinition: space D is a closed SubSpace of space (TrivExt D). -/
theorem space_isClosedSubSpace {XX X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hXX : PRE_TOPC.isTopSpace XX) (hXclosed : isClosedSubSpace XX X)
    (hD : isDecomposition X D) :
    isClosedSubSpace (space XX (TrivExt XX X D)) (space X D) := by
  have hE := TrivExt_isPartition hXclosed.1 hD.1.1
  have hDsubE : D ⊆ TrivExt XX X D := fun A hA => (XBOOLE_0.def3 _ _ A).mpr (Or.inl hA)
  refine ⟨⟨hDsubE, fun A hAD => ?_⟩, ?_⟩
  · constructor
    · intro hAo
      have hUAo : PRE_TOPC.isOpen X (TARSKI.union A) := (th27 hAD).mpr hAo
      have hUAX : TARSKI.union A ⊆ X.carrier := fun x hx => by
        rcases (TARSKI.def4 A x).mp hx with ⟨C, hxC, hCA⟩
        exact (ZFMISC_1.def1 _ C).mp (hD.1.1.1 C (hAD C hCA)) x hxC
      rcases (hXclosed.1.2 _ hUAX).mp hUAo with ⟨U, _, hUo, hUAeq⟩
      let V := U ∪ (XBOOLE_0.sdiffSet XX.carrier X.carrier)
      have hVo : PRE_TOPC.isOpen XX V := union_isOpen hXX hUo hXclosed.2
      let B := AXIOMS.sep (TrivExt XX X D) (fun C => C ⊆ V)
      have hBsubE : B ⊆ TrivExt XX X D := fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).1
      have hUBeq : TARSKI.union B = V := by
        apply TARSKI.extensionality; intro x
        rw [TARSKI.def4]
        constructor
        · rintro ⟨C, hxC, hCB⟩; exact ((AXIOMS.sep_iff _ _ C).mp hCB).2 x hxC
        · intro hxV
          by_cases hxX : x ∈ X.carrier
          · have hxU : x ∈ U := by
              rcases (XBOOLE_0.def3 _ _ x).mp hxV with h1 | h2
              · exact h1
              · exact False.elim (((XBOOLE_0.sdiffSet_iff _ _ x).mp h2).2 hxX)
            have hxUA : x ∈ TARSKI.union A := hUAeq.symm ▸ (XBOOLE_0.def4 U X.carrier x).mpr ⟨hxU, hxX⟩
            rcases (TARSKI.def4 A x).mp hxUA with ⟨C, hxC, hCA⟩
            refine ⟨C, hxC, (AXIOMS.sep_iff _ _ C).mpr ⟨hDsubE C (hAD C hCA), fun y hyC => ?_⟩⟩
            have hyUA : y ∈ TARSKI.union A := (TARSKI.def4 A y).mpr ⟨C, hyC, hCA⟩
            exact (XBOOLE_0.def3 _ _ y).mpr (Or.inl ((XBOOLE_0.def4 U X.carrier y).mp (hUAeq ▸ hyUA)).1)
          · have hxXX : x ∈ XX.carrier := by
              rcases (XBOOLE_0.def3 _ _ x).mp hxV with h1 | h2
              · exact (ZFMISC_1.def1 _ U).mp (XX.topology_family U hUo) x h1
              · exact ((XBOOLE_0.sdiffSet_iff _ _ x).mp h2).1
            refine ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl,
              (AXIOMS.sep_iff _ _ _).mpr ⟨th32 hxXX hxX, fun y hy => ?_⟩⟩
            rw [(TARSKI.def1 x y).mp hy]; exact hxV
      refine ⟨B, hBsubE, (th27 hBsubE).mp (hUBeq.symm ▸ hVo), ?_⟩
      apply TARSKI.extensionality; intro C
      rw [XBOOLE_0.def4]
      constructor
      · intro hCA
        refine ⟨(AXIOMS.sep_iff _ _ C).mpr ⟨hDsubE C (hAD C hCA), fun y hyC => ?_⟩, hAD C hCA⟩
        have hyUA : y ∈ TARSKI.union A := (TARSKI.def4 A y).mpr ⟨C, hyC, hCA⟩
        exact (XBOOLE_0.def3 _ _ y).mpr (Or.inl ((XBOOLE_0.def4 U X.carrier y).mp (hUAeq ▸ hyUA)).1)
      · rintro ⟨hCB, hCD⟩
        rcases XBOOLE_0.th7 (hD.1.1.2.2 C hCD).1 with ⟨x, hxC⟩
        have hxX : x ∈ X.carrier := (ZFMISC_1.def1 _ C).mp (hD.1.1.1 C hCD) x hxC
        have hxV : x ∈ V := ((AXIOMS.sep_iff _ _ C).mp hCB).2 x hxC
        have hxU : x ∈ U := by
          rcases (XBOOLE_0.def3 _ _ x).mp hxV with h1 | h2
          · exact h1
          · exact False.elim (((XBOOLE_0.sdiffSet_iff _ _ x).mp h2).2 hxX)
        have hxUA : x ∈ TARSKI.union A := hUAeq.symm ▸ (XBOOLE_0.def4 U X.carrier x).mpr ⟨hxU, hxX⟩
        rcases (TARSKI.def4 A x).mp hxUA with ⟨C', hxC', hC'A⟩
        rcases (hD.1.1.2.2 C hCD).2 C' (hAD C' hC'A) with heq | hdisj
        · exact heq ▸ hC'A
        · exact False.elim ((XBOOLE_0.empty_iff x).mp (hdisj ▸ (XBOOLE_0.def4 C C' x).mpr ⟨hxC, hxC'⟩))
    · rintro ⟨B, hBsubE, hBo, rfl⟩
      have hUBo : PRE_TOPC.isOpen XX (TARSKI.union B) := (th27 hBsubE).mpr hBo
      have hinter : TARSKI.union (B ∩ D) = TARSKI.union B ∩ X.carrier := by
        apply TARSKI.extensionality; intro x
        rw [TARSKI.def4, XBOOLE_0.def4, TARSKI.def4]
        constructor
        · rintro ⟨C, hxC, hCBD⟩
          rcases (XBOOLE_0.def4 B D C).mp hCBD with ⟨hCB, hCD⟩
          exact ⟨⟨C, hxC, hCB⟩, (ZFMISC_1.def1 _ C).mp (hD.1.1.1 C hCD) x hxC⟩
        · rintro ⟨⟨C, hxC, hCB⟩, hxX⟩
          rcases th31 (hBsubE C hCB) with hCD | ⟨p, _, hpnotX, rfl⟩
          · exact ⟨C, hxC, (XBOOLE_0.def4 B D C).mpr ⟨hCB, hCD⟩⟩
          · exact False.elim (hpnotX ((TARSKI.def1 p x).mp hxC ▸ hxX))
      have hBDsub : B ∩ D ⊆ D := fun C hC => ((XBOOLE_0.def4 B D C).mp hC).2
      refine (th27 hBDsub).mp ?_
      rw [hinter]
      exact (hXclosed.1.2 _ (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)).mpr ⟨TARSKI.union B, (ZFMISC_1.def1 _ _).mp (XX.topology_family _ hUBo), hUBo, rfl⟩
  · -- D is closed in space (TrivExt D)
    unfold PRE_TOPC.isClosed PRE_TOPC.compl
    have hDiffSub : XBOOLE_0.sdiffSet (TrivExt XX X D) D ⊆ TrivExt XX X D := fun C hC => ((XBOOLE_0.sdiffSet_iff _ _ C).mp hC).1
    refine (th27 hDiffSub).mp ?_
    have hUeq : TARSKI.union (XBOOLE_0.sdiffSet (TrivExt XX X D) D) = XBOOLE_0.sdiffSet XX.carrier X.carrier := by
      apply TARSKI.extensionality; intro x
      rw [TARSKI.def4, XBOOLE_0.sdiffSet_iff]
      constructor
      · rintro ⟨C, hxC, hCDiff⟩
        rcases (XBOOLE_0.sdiffSet_iff _ _ C).mp hCDiff with ⟨hCE, hCnotD⟩
        rcases th31 hCE with hCD | ⟨p, hpXX, hpnotX, rfl⟩
        · exact False.elim (hCnotD hCD)
        · rw [(TARSKI.def1 p x).mp hxC]; exact ⟨hpXX, hpnotX⟩
      · rintro ⟨hxXX, hxnotX⟩
        refine ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl,
          (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨th32 hxXX hxnotX, fun hDmem => ?_⟩⟩
        exact hxnotX ((ZFMISC_1.def1 _ _).mp (hD.1.1.1 _ hDmem) x ((TARSKI.def1 x x).mpr rfl))
    rw [hUeq]; exact hXclosed.2

-- ============================================================================
-- Section 4: Unit Interval I[01], Retracts, and SDRs (Def13 - Def18, Th40 - Th43)
-- ============================================================================

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem zero_le_one : XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.lm8

/-- Closed unit interval [.0, 1.] ⊆ REAL. -/
noncomputable def unitInterval : TarskiSet.{u} :=
  XXREAL_1.closedInt (∅ : TarskiSet.{u}) (FUNCT_3.one : TarskiSet.{u})

theorem unitInterval_subset_REAL : unitInterval.{u} ⊆ NUMBERS.REAL := by
  intro r hr
  have hExt : XXREAL_0.isExtReal r := ((XXREAL_1.sepSet_iff _ _ r).mp hr).1
  rcases (XXREAL_1.th1 hExt).mp hr with ⟨h0r, hr1⟩
  rcases XXREAL_0.th10 zero_isReal hExt h0r with hrR | rfl
  · exact hrR
  · exact False.elim (XXREAL_0.th8 (XXREAL_0.th4 hr1 ▸ one_isReal))

/-- Mizar BORSUK_1:def 13: I[01] = (TopSpaceMetr RealSpace)|[.0, 1.]. -/
noncomputable def I01 : PRE_TOPC.TopStruct.{u} :=
  PRE_TOPC.restrictTop (PCOMPS_1.TopSpaceMetr METRIC_1.RealSpace) unitInterval

/-- Mizar BORSUK_1:40: |I[01]| = [.0, 1.]. -/
theorem th40 : I01.{u}.carrier = unitInterval.{u} := rfl

/-- Mizar BORSUK_1:def 14 & def 15: 0[01] = 0 and 1[01] = 1. -/
noncomputable def zero01 : TarskiSet.{u} := (∅ : TarskiSet.{u})
noncomputable def one01 : TarskiSet.{u} := FUNCT_3.one

theorem zero01_mem_I01 : zero01.{u} ∈ I01.{u}.carrier :=
  (XXREAL_1.th1 (NUMBERS.th31 _ zero_isReal)).mpr ⟨XXREAL_0.le_refl (NUMBERS.th31 _ zero_isReal), zero_le_one⟩

theorem one01_mem_I01 : one01.{u} ∈ I01.{u}.carrier :=
  (XXREAL_1.th1 (NUMBERS.th31 _ one_isReal)).mpr ⟨zero_le_one, XXREAL_0.le_refl (NUMBERS.th31 _ one_isReal)⟩

/-- Registration 11: I[01] is a non-empty TopSpace. -/
theorem I01_nonempty : I01.{u}.carrier ≠ (∅ : TarskiSet.{u}) :=
  ne_empty_of_mem zero01_mem_I01

theorem I01_isTopSpace : PRE_TOPC.isTopSpace I01.{u} :=
  PRE_TOPC.subSpace_isTopSpace (PCOMPS_1.th33 METRIC_1.RealSpace)
    (PRE_TOPC.restrictTop_isSubSpace unitInterval_subset_REAL)

/-- Mizar BORSUK_1:43: for real r, 0 ≤ r ∧ r ≤ 1 ↔ r ∈ |I[01]|. -/
theorem th43 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (XXREAL_0.le zero01 r ∧ XXREAL_0.le r one01) ↔ r ∈ I01.{u}.carrier :=
  (XXREAL_1.th1 (NUMBERS.th31 _ hr)).symm

/-- Mizar BORSUK_1:def 16: F : A → B is_a_retraction iff ∀ W ∈ |B|, F.W = W. -/
def isRetraction (B : PRE_TOPC.TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ W, W ∈ B.carrier → FUNCT_1.apply F W = W

/-- Mizar BORSUK_1:def 17: Y is_a_retract_of X. -/
def isRetractOf (Y X : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∃ F, FUNCT_2.isFunctionOf F X.carrier Y.carrier ∧
    PRE_TOPC.isContinuous X Y F ∧ isRetraction Y F

/-- Mizar BORSUK_1:def 18: Y is_an_SDR_of X. -/
def isSDROf (Y X : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∃ H, FUNCT_2.isFunctionOf H (prodTop X I01).carrier X.carrier ∧
    PRE_TOPC.isContinuous (prodTop X I01) X H ∧
    ∀ A, A ∈ X.carrier →
      FUNCT_1.apply H (TARSKI.pair A zero01) = A ∧
      FUNCT_1.apply H (TARSKI.pair A one01) ∈ Y.carrier ∧
      (A ∈ Y.carrier → ∀ T, T ∈ I01.carrier → FUNCT_1.apply H (TARSKI.pair A T) = A)

/-- Mizar BORSUK_1:41: X closed non-empty SubSpace of XX, D DECOMPOSITION of X,
    X is_a_retract_of XX → space D is_a_retract_of space (TrivExt D). -/
theorem th41 {XX X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hXX : PRE_TOPC.isTopSpace XX) (hXclosed : isClosedSubSpace XX X)
    (hD : isDecomposition X D) (hRet : isRetractOf X XX) :
    isRetractOf (space X D) (space XX (TrivExt XX X D)) := by
  have hX := PRE_TOPC.subSpace_isTopSpace hXX hXclosed.1
  have hE := TrivExt_isPartition hXclosed.1 hD.1.1
  have hEne : TrivExt XX X D ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hD.1.2.1 with ⟨A, hA⟩
    exact ne_empty_of_mem ((XBOOLE_0.def3 _ _ A).mpr (Or.inl hA))
  rcases hRet with ⟨F, hFfn, hFcont, hFret⟩
  have hXne : X.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hD.1.2.1 with ⟨A, hA⟩
    rcases XBOOLE_0.th7 (hD.1.1.2.2 A hA).1 with ⟨x, hxA⟩
    exact ne_empty_of_mem ((ZFMISC_1.def1 _ A).mp (hD.1.1.1 A hA) x hxA)
  -- Define G : TrivExt D → D by: if B ∈ D then B, else if B = {p} then Proj(D).(F.p)
  have hmk : ∃ G, FUNCT_2.isFunctionOf G (TrivExt XX X D) D ∧
      (∀ B, B ∈ D → FUNCT_1.apply G B = B) ∧
      (∀ p, p ∈ XX.carrier → FUNCT_1.apply G (FUNCT_1.apply (Proj XX (TrivExt XX X D)) p) =
        FUNCT_1.apply (Proj X D) (FUNCT_1.apply F p)) := by
    classical
    let phi : TarskiSet.{u} → TarskiSet.{u} := fun B =>
      if hB : B ∈ D then B
      else if hE' : B ∈ TrivExt XX X D then
        FUNCT_1.apply (Proj X D) (FUNCT_1.apply F (Classical.choose (XBOOLE_0.th7 (hE.2.2 B hE').1)))
      else ∅
    rcases FUNCT_1.sch_Lambda (TrivExt XX X D) phi with ⟨G, hGfn, hGdom, hGapp⟩
    have hGrng : RELAT_1.rng G ⊆ D := by
      intro y hy
      rcases (FUNCT_1.def3 hGfn.2).mp hy with ⟨B, hBd, rfl⟩
      rw [hGdom] at hBd; rw [hGapp B hBd]
      by_cases hBD : B ∈ D
      · simp only [phi, dite_eq_left hBD]; exact hBD
      · simp only [phi, dite_eq_right hBD, dite_eq_left hBd]
        have hpB : Classical.choose (XBOOLE_0.th7 (hE.2.2 B hBd).1) ∈ B :=
          Classical.choose_spec (XBOOLE_0.th7 (hE.2.2 B hBd).1)
        have hpXX : Classical.choose (XBOOLE_0.th7 (hE.2.2 B hBd).1) ∈ XX.carrier :=
          (ZFMISC_1.def1 _ B).mp (hE.1 B hBd) _ hpB
        exact fn_apply_mem (Proj_isFunctionOf hD.1.1 hD.1.2.1) hD.1.2.1 (fn_apply_mem hFfn hXne hpXX)
    refine ⟨G, FUNCT_2.functionOf_of hGfn hGdom hGrng, ?_, ?_⟩
    · intro B hBD
      have hBE : B ∈ TrivExt XX X D := (XBOOLE_0.def3 _ _ B).mpr (Or.inl hBD)
      rw [hGapp B hBE]; simp only [phi, dite_eq_left hBD]
    · intro p hpXX
      by_cases hpX : p ∈ X.carrier
      · rw [th33 hXclosed.1 hD.1.1 hpX, hFret p hpX]
        have hPD : FUNCT_1.apply (Proj X D) p ∈ D := fn_apply_mem (Proj_isFunctionOf hD.1.1 hD.1.2.1) hD.1.2.1 hpX
        rw [hGapp _ ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hPD))]
        simp only [phi, dite_eq_left hPD]
      · rw [th34 hXclosed.1 hD.1.1 hpXX hpX]
        have hsE : TARSKI.singleton p ∈ TrivExt XX X D := th32 hpXX hpX
        have hsNotD : TARSKI.singleton p ∉ D := fun hSD =>
          hpX ((ZFMISC_1.def1 _ _).mp (hD.1.1.1 _ hSD) p ((TARSKI.def1 p p).mpr rfl))
        rw [hGapp _ hsE]; simp only [phi, dite_eq_right hsNotD, dite_eq_left hsE]
        have hch : Classical.choose (XBOOLE_0.th7 (hE.2.2 (TARSKI.singleton p) hsE).1) = p :=
          (TARSKI.def1 p _).mp (Classical.choose_spec (XBOOLE_0.th7 (hE.2.2 (TARSKI.singleton p) hsE).1))
        rw [hch]
  rcases hmk with ⟨G, hGfn, hGret, hGcomm⟩
  refine ⟨G, hGfn, ?_, hGret⟩
  -- Continuity of G via universal property of quotient space (space (TrivExt D))
  rw [continuous_iff_open (space_isTopSpace hXX hE) (space_isTopSpace hX hD.1.1) hD.1.2.1 hGfn]
  intro V hVD hVo
  have hInvSub : RELAT_1.invimage G V ⊆ TrivExt XX X D := invimage_subset_carrier hGfn
  refine (th27 hInvSub).mp ?_
  have hUeq : TARSKI.union (RELAT_1.invimage G V) = RELAT_1.invimage F (TARSKI.union V) := by
    rw [← Proj_invimage_eq_union hE hEne hInvSub]
    apply TARSKI.extensionality; intro p
    rw [invimage_iff_apply (Proj_isFunctionOf hE hEne) hEne, invimage_iff_apply hGfn hD.1.2.1,
        invimage_iff_apply hFfn hXne, ← Proj_invimage_eq_union hD.1.1 hD.1.2.1 hVD,
        invimage_iff_apply (Proj_isFunctionOf hD.1.1 hD.1.2.1) hD.1.2.1]
    constructor
    · rintro ⟨hpXX, _, hGV⟩
      rw [hGcomm p hpXX] at hGV
      exact ⟨hpXX, fn_apply_mem hFfn hXne hpXX, hGV⟩
    · rintro ⟨hpXX, _, hFpV⟩
      refine ⟨hpXX, fn_apply_mem (Proj_isFunctionOf hE hEne) hEne hpXX, ?_⟩
      rw [hGcomm p hpXX]; exact hFpV
  rw [hUeq]
  have hUVo : PRE_TOPC.isOpen X (TARSKI.union V) := (th27 hVD).mpr hVo
  have hUVX : TARSKI.union V ⊆ X.carrier := (ZFMISC_1.def1 _ _).mp (X.topology_family _ hUVo)
  exact (continuous_iff_open hXX hX hXne hFfn).mp hFcont _ hUVX hUVo

/-- Mizar BORSUK_1:42: X closed non-empty SubSpace of XX, D DECOMPOSITION of X,
    X is_an_SDR_of XX → space D is_an_SDR_of space (TrivExt D). -/
theorem th42 {XX X : PRE_TOPC.TopStruct.{u}} {D : TarskiSet.{u}}
    (hXX : PRE_TOPC.isTopSpace XX) (hXclosed : isClosedSubSpace XX X)
    (hD : isDecomposition X D) (hSDR : isSDROf X XX) :
    isSDROf (space X D) (space XX (TrivExt XX X D)) := by
  have hX := PRE_TOPC.subSpace_isTopSpace hXX hXclosed.1
  have hE := TrivExt_isPartition hXclosed.1 hD.1.1
  have hEusc := TrivExt_isDecomposition hXX hXclosed hD
  have hEne : TrivExt XX X D ≠ (∅ : TarskiSet.{u}) := hEusc.1.2.1
  have hXXne : XX.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hEne with ⟨A, hA⟩
    rcases XBOOLE_0.th7 (hE.2.2 A hA).1 with ⟨x, hxA⟩
    exact ne_empty_of_mem ((ZFMISC_1.def1 _ A).mp (hE.1 A hA) x hxA)
  rcases hSDR with ⟨H, hHfn, hHcont, hHprop⟩
  -- Define K : (space (TrivExt D)) × I[01] → space (TrivExt D)
  -- For (B, t): if B ∈ D then B; else B = {p} with p ∉ X, so K(B, t) = Proj(TrivExt D).(H(p, t))
  have hmk : ∃ K, FUNCT_2.isFunctionOf K (prodTop (space XX (TrivExt XX X D)) I01).carrier (TrivExt XX X D) ∧
      (∀ B t, B ∈ D → t ∈ I01.carrier → FUNCT_1.apply K (TARSKI.pair B t) = B) ∧
      (∀ p t, p ∈ XX.carrier → t ∈ I01.carrier →
        FUNCT_1.apply K (TARSKI.pair (FUNCT_1.apply (Proj XX (TrivExt XX X D)) p) t) =
          FUNCT_1.apply (Proj XX (TrivExt XX X D)) (FUNCT_1.apply H (TARSKI.pair p t))) := by
    classical
    let phi : TarskiSet.{u} → TarskiSet.{u} := fun q =>
      let B := XTUPLE_0.fst q
      let t := XTUPLE_0.snd q
      if hBD : B ∈ D then B
      else if hBE : B ∈ TrivExt XX X D then
        FUNCT_1.apply (Proj XX (TrivExt XX X D))
          (FUNCT_1.apply H (TARSKI.pair (Classical.choose (XBOOLE_0.th7 (hE.2.2 B hBE).1)) t))
      else ∅
    rcases FUNCT_1.sch_Lambda (prodTop (space XX (TrivExt XX X D)) I01).carrier phi with ⟨K, hKfn, hKdom, hKapp⟩
    have hKrng : RELAT_1.rng K ⊆ TrivExt XX X D := by
      intro y hy
      rcases (FUNCT_1.def3 hKfn.2).mp hy with ⟨q, hqd, rfl⟩
      rw [hKdom] at hqd
      rcases (ZFMISC_1.def2 _ _ q).mp hqd with ⟨B, t, hBE, htI, rfl⟩
      rw [hKapp _ hqd]
      dsimp only [phi]; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      by_cases hBD : B ∈ D
      · rw [dite_eq_left hBD]; exact hBE
      · have hBE' : B ∈ TrivExt XX X D := hBE
        rw [dite_eq_right hBD, dite_eq_left hBE']
        have hpB := Classical.choose_spec (XBOOLE_0.th7 (hE.2.2 B hBE).1)
        have hpXX : Classical.choose (XBOOLE_0.th7 (hE.2.2 B hBE).1) ∈ XX.carrier :=
          (ZFMISC_1.def1 _ B).mp (hE.1 B hBE) _ hpB
        exact fn_apply_mem (Proj_isFunctionOf hE hEne) hEne
          (fn_apply_mem hHfn hXXne ((ZFMISC_1.th87).mpr ⟨hpXX, htI⟩))
    refine ⟨K, FUNCT_2.functionOf_of hKfn hKdom hKrng, ?_, ?_⟩
    · intro B t hBD htI
      have hBE : B ∈ TrivExt XX X D := (XBOOLE_0.def3 _ _ B).mpr (Or.inl hBD)
      rw [hKapp _ ((ZFMISC_1.th87).mpr ⟨hBE, htI⟩)]
      dsimp only [phi]; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, dite_eq_left hBD]
    · intro p t hpXX htI
      by_cases hpX : p ∈ X.carrier
      · rw [(hHprop p hpXX).2.2 hpX t htI]
        have hPD : FUNCT_1.apply (Proj XX (TrivExt XX X D)) p ∈ D := th37 hXclosed.1 hD.1.1 hpX
        have hPE : FUNCT_1.apply (Proj XX (TrivExt XX X D)) p ∈ TrivExt XX X D :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl hPD)
        rw [hKapp _ ((ZFMISC_1.th87).mpr ⟨hPE, htI⟩)]
        dsimp only [phi]; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, dite_eq_left hPD]
      · rw [th34 hXclosed.1 hD.1.1 hpXX hpX]
        have hsE : TARSKI.singleton p ∈ TrivExt XX X D := th32 hpXX hpX
        have hsNotD : TARSKI.singleton p ∉ D := fun hSD =>
          hpX ((ZFMISC_1.def1 _ _).mp (hD.1.1.1 _ hSD) p ((TARSKI.def1 p p).mpr rfl))
        rw [hKapp _ ((ZFMISC_1.th87).mpr ⟨hsE, htI⟩)]
        dsimp only [phi]; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, dite_eq_right hsNotD, dite_eq_left hsE]
        have hch : Classical.choose (XBOOLE_0.th7 (hE.2.2 (TARSKI.singleton p) hsE).1) = p :=
          (TARSKI.def1 p _).mp (Classical.choose_spec (XBOOLE_0.th7 (hE.2.2 (TARSKI.singleton p) hsE).1))
        rw [hch]
  rcases hmk with ⟨K, hKfn, hKfix, hKcomm⟩
  refine ⟨K, hKfn, ?_, ?_⟩
  · -- Continuity of K at every point (B, t) using def1_compat + Tube Lemma (th25) + th38!
    have hSpE := space_isTopSpace hXX hE
    have hProdE := prodTop_isTopSpace hSpE I01_isTopSpace
    have hProdXX := prodTop_isTopSpace hXX I01_isTopSpace
    rw [def1_compat hProdE hSpE hEne hKfn]
    intro Bt hBt G hGnb
    rcases th10 hBt with ⟨B, t, hBE, htI, rfl⟩
    -- (Proj (TrivExt D)) " G is a neighborhood of K(B, t)
    have hProjCont := Proj_isContinuous hXX hE hEne
    have hProjG : CONNSP_2.isNeighborhoodOfSet XX
        (RELAT_1.invimage (Proj XX (TrivExt XX X D)) (TARSKI.singleton (FUNCT_1.apply K (TARSKI.pair B t))))
        (RELAT_1.invimage (Proj XX (TrivExt XX X D)) G) :=
      th3 hXX hSpE hEne (Proj_isFunctionOf hE hEne) hProjCont hGnb
    -- H " ((Proj (TrivExt D)) " G) is a neighborhood of B × {t} in XX × I[01]
    have hBsubXX : B ⊆ XX.carrier := (ZFMISC_1.def1 _ B).mp (hE.1 B hBE)
    have hHpreSub : RELAT_1.invimage H (RELAT_1.invimage (Proj XX (TrivExt XX X D)) G) ⊆ (prodTop XX I01).carrier :=
      invimage_subset_carrier hHfn
    have hHpreNb : CONNSP_2.isNeighborhoodOfSet (prodTop XX I01) (ZFMISC_1.product B (TARSKI.singleton t))
        (RELAT_1.invimage H (RELAT_1.invimage (Proj XX (TrivExt XX X D)) G)) := by
      refine ⟨hHpreSub, fun pt hpt => ?_⟩
      rcases (ZFMISC_1.def2 _ _ pt).mp hpt with ⟨p, t', hpB, ht', rfl⟩
      rw [(TARSKI.def1 t t').mp ht']
      have hpXX : p ∈ XX.carrier := hBsubXX p hpB
      have hProjP : FUNCT_1.apply (Proj XX (TrivExt XX X D)) p = B := by
        have h1 := fn_apply_mem (Proj_isFunctionOf hE hEne) hEne hpXX
        rcases (hE.2.2 _ h1).2 B hBE with heq | hdisj
        · exact heq
        · exact False.elim ((XBOOLE_0.empty_iff p).mp (hdisj ▸ (XBOOLE_0.def4 _ B p).mpr ⟨th28 hE hpXX, hpB⟩))
      have hHpt : FUNCT_1.apply H (TARSKI.pair p t) ∈
          RELAT_1.invimage (Proj XX (TrivExt XX X D)) (TARSKI.singleton (FUNCT_1.apply K (TARSKI.pair B t))) := by
        refine (invimage_iff_apply (Proj_isFunctionOf hE hEne) hEne).mpr
          ⟨fn_apply_mem hHfn hXXne ((ZFMISC_1.th87).mpr ⟨hpXX, htI⟩), (TARSKI.def1 _ _).mpr ?_⟩
        rw [← hKcomm p t hpXX htI, hProjP]
      have hInInt : FUNCT_1.apply H (TARSKI.pair p t) ∈
          TOPS_1.Int XX (RELAT_1.invimage (Proj XX (TrivExt XX X D)) G) := hProjG.2 _ hHpt
      exact th2 hProdXX hXX hXXne hHfn hHcont hProjG.1 _
        ((invimage_iff_apply hHfn hXXne).mpr ⟨(ZFMISC_1.th87).mpr ⟨hpXX, htI⟩, hInInt⟩)
    -- Apply Tube Lemma (th25) since B is compact in XX!
    rcases th25 hXX I01_isTopSpace htI hBsubXX (hEusc.2 B hBE) hHpreNb with ⟨V, W, hVnb, hWnb, hVWsub⟩
    -- Since TrivExt D is u.s.c., Proj.:V is a neighborhood of B in space (TrivExt D)
    have hVnb' : CONNSP_2.isNeighborhoodOfSet XX (RELAT_1.invimage (Proj XX (TrivExt XX X D)) (TARSKI.singleton B)) V := by
      have hpreB : RELAT_1.invimage (Proj XX (TrivExt XX X D)) (TARSKI.singleton B) = B := by
        rw [Proj_invimage_eq_union hE hEne (fun x hx => (TARSKI.def1 B x).mp hx ▸ hBE), ZFMISC_1.th25]
      rwa [hpreB]
    have hProjVnb : CONNSP_2.isNeighborhoodOfPoint (space XX (TrivExt XX X D)) B
        (RELAT_1.image (Proj XX (TrivExt XX X D)) V) :=
      th38 hXX hEusc.1 hBE hVnb'
    refine ⟨ZFMISC_1.product (RELAT_1.image (Proj XX (TrivExt XX X D)) V) W,
            th8 hSpE I01_isTopSpace hProjVnb hWnb, ?_⟩
    intro y hy
    rcases (image_iff_apply hKfn hEne).mp hy with ⟨q, _, hqProd, rfl⟩
    rcases (ZFMISC_1.def2 _ _ q).mp hqProd with ⟨C, s, hCV, hsW, rfl⟩
    rcases (image_iff_apply (Proj_isFunctionOf hE hEne) hEne).mp hCV with ⟨p, hpXX, hpV, rfl⟩
    have hsI : s ∈ I01.carrier := hWnb.1 s hsW
    rw [hKcomm p s hpXX hsI]
    have hps := hVWsub _ ((ZFMISC_1.th87).mpr ⟨hpV, hsW⟩)
    exact ((invimage_iff_apply (Proj_isFunctionOf hE hEne) hEne).mp
      ((invimage_iff_apply hHfn hXXne).mp hps).2).2
  · intro B hBE
    rcases th29 hE hBE with ⟨p, hpXX, hpp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hpp, hKcomm p zero01 hpXX zero01_mem_I01, (hHprop p hpXX).1]
    · rw [← hpp, hKcomm p one01 hpXX one01_mem_I01]
      exact th37 hXclosed.1 hD.1.1 (hHprop p hpXX).2.1
    · intro hBD T hTI; exact hKfix B T hBD hTI

end BORSUK_1

end
