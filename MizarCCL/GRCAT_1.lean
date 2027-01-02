/-
Copyright (c) 1991-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.CLASSES2
public import MizarCCL.ALGSTR_0
public import MizarCCL.ALGSTR_1
public import MizarCCL.VECTSP_1
public import MizarCCL.MIDSP_2
public import MizarCCL.CAT_1
public import MizarCCL.CAT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_5
public import MizarCCL.TOPS_2

/-!
# GRCAT_1 — Categories of Groups

Lean 4 translation of Mizar's `GRCAT_1` (`vendor/mml/grcat_1.miz`,
*Categories of Groups*, by Michal Muzalewski).

Covers:
- Auxiliary universe & Trivial-addLoopStr theorems (`th1`–`th3`, midpoint-operator registration)
- Full subcategories `Morphs(O)`, `dom(O)`, `cod(O)`, `comp(O)`, `cat(O)`
- Zero maps, additive composition (`th6`–`th7`), `GroupMorphismStr`, `ZERO(G,H)`, `ID G`,
  group morphisms and composition (`th9`–`th22`)
- Group & group-morphism domains, `Maps(G,H)`, `Morphs(G,H)`, `GO`, `GroupObjects(UN)`,
  `Morphs(V)`, `dom(V)`, `cod(V)`, `comp(V)` (`th24`–`th32`)
- The category of groups `GroupCat(UN)` (`th33`–`th36`, category registrations),
  the subcategories `AbGroupCat(UN)` (`th37`) and `MidOpGroupCat(UN)`,
  and the bijection inverse theorem (`th_waybel29_1`).
-/

@[expose] public section

namespace GRCAT_1

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 FUNCT_2 FUNCOP_1 FUNCT_5
open CLASSES2 STRUCT_0 ALGSTR_0 VECTSP_1 MIDSP_2 CAT_1 CAT_2

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    X ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem toEl {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem mem_of_el {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X := by
  rcases hx with ⟨h0, _⟩ | ⟨_, h⟩
  · exact False.elim (hne (XBOOLE_0.empty_eq h0))
  · exact h

private theorem num1_eq_singleton_empty : (CARD_1.num1 : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [CARD_1.num1, ORDINAL1.succ, CARD_1.num0, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id, Or.inr⟩

private theorem empty_mem_num1 : (∅ : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := by
  rw [num1_eq_singleton_empty]; exact (TARSKI.def1 _ _).mpr rfl

private theorem eq_empty_of_mem_num1 {x : TarskiSet.{u}} (hx : x ∈ (CARD_1.num1 : TarskiSet.{u})) :
    x = (∅ : TarskiSet.{u}) := by
  rw [num1_eq_singleton_empty] at hx; exact (TARSKI.def1 _ _).mp hx

private theorem eq_empty_of_el_num1 {x : TarskiSet.{u}} (hx : SUBSET_1.isElement x (CARD_1.num1 : TarskiSet.{u})) :
    x = (∅ : TarskiSet.{u}) :=
  eq_empty_of_mem_num1 (mem_of_el (ne_empty_of_mem empty_mem_num1) hx)

private theorem fn_apply_mem {f A B x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) : FUNCT_1.apply f x ∈ B := by
  have hd : x ∈ RELAT_1.dom f := (hf.2.1 hB).symm ▸ hx
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ ((@FUNCT_1.def2 f x).1 hd))).2

private theorem comp_apply_of {f g A B C x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C)
    (hB : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) :=
  FUNCT_1.th13 hf.1.1.2 hg.1.1.2 ((hf.2.1 hB).symm ▸ hx)

theorem comp_isFunctionOf {f g A B C : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C)
    (hB : B ≠ (∅ : TarskiSet.{u})) (hC : C ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hz⟩
      rcases (RELAT_1.def8 f g x z).mp hz with ⟨y, hxy, _⟩
      exact (hf.2.1 hB) ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ B := fn_apply_mem hf hB hx
      have h1 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (@FUNCT_1.def2 f x).1 ((hf.2.1 hB).symm ▸ hx)
      have h2 : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
        (@FUNCT_1.def2 g _).1 ((hg.2.1 hC).symm ▸ hfx)
      exact ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g _ _).mpr ⟨FUNCT_1.apply f x, h1, h2⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := by
    intro z hz
    rcases (RELAT_1.rng_iff _ z).mp hz with ⟨x, hxz⟩
    rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, _, hyz⟩
    exact ((ZFMISC_1.th87).mp (hg.1.2 _ hyz)).2
  exact FUNCT_2.functionOf_of hfn hdom hrng

theorem id_isFunctionOf (A : TarskiSet.{u}) : FUNCT_2.isFunctionOf (RELAT_1.id A) A A :=
  FUNCT_2.functionOf_of (FUNCT_1.id_isFunction A) (@RELAT_1.th45 A).1 (by rw [(@RELAT_1.th45 A).2])

private theorem fn_ext {f g A B : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g A B)
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (heq : ∀ x, x ∈ A → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g :=
  FUNCT_1.th2 hf.1.1 hg.1.1 ((hf.2.1 hB).trans (hg.2.1 hB).symm)
    (fun x hx => heq x ((hf.2.1 hB) ▸ hx))

-- ============================================================================
-- Section 0: Auxiliary Theorems — Universes & Trivial-addLoopStr (Th1 - Th3)
-- ============================================================================

/-- Mizar GRCAT_1:1: 3-tuples and 4-tuples of elements of a Universe UN lie in UN. -/
theorem th1 {UN u1 u2 u3 u4 : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN)
    (h1 : u1 ∈ UN) (h2 : u2 ∈ UN) (h3 : u3 ∈ UN) (h4 : u4 ∈ UN) :
    TARSKI.pair (TARSKI.pair u1 u2) u3 ∈ UN ∧
    TARSKI.pair (TARSKI.pair (TARSKI.pair u1 u2) u3) u4 ∈ UN := by
  have h12 : TARSKI.pair u1 u2 ∈ UN := (CLASSES2.th58 hUN h1 h2).2
  have h123 : TARSKI.pair (TARSKI.pair u1 u2) u3 ∈ UN := (CLASSES2.th58 hUN h12 h3).2
  exact ⟨h123, (CLASSES2.th58 hUN h123 h4).2⟩

/-- Mizar GRCAT_1:2: op2.(∅, ∅) = ∅ ∧ op1.∅ = ∅ ∧ op0 = ∅. -/
theorem th2 :
    BINOP_1.apply2 (FUNCT_5.op2 : TarskiSet.{u}) ∅ ∅ = ∅ ∧
    FUNCT_1.apply (FUNCT_5.op1 : TarskiSet.{u}) ∅ = ∅ ∧
    (FUNCT_5.op0 : TarskiSet.{u}) = ∅ := by
  have h2 : BINOP_1.apply2 (FUNCT_5.op2 : TarskiSet.{u}) ∅ ∅ = ∅ :=
    eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddMagma (toEl empty_mem_num1) (toEl empty_mem_num1))
  have h1 : FUNCT_1.apply (FUNCT_5.op1 : TarskiSet.{u}) ∅ = ∅ := by
    unfold FUNCT_5.op1
    exact FUNCOP_1.th7 ((TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl)
  exact ⟨h2, h1, rfl⟩

/-- Mizar GRCAT_1:3: {∅}, [{∅},{∅}], [:{∅},{∅}:], op2, op1 all lie in any Universe UN. -/
theorem th3 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    TARSKI.singleton (∅ : TarskiSet.{u}) ∈ UN ∧
    TARSKI.pair (TARSKI.singleton (∅ : TarskiSet.{u})) (TARSKI.singleton (∅ : TarskiSet.{u})) ∈ UN ∧
    ZFMISC_1.product (TARSKI.singleton (∅ : TarskiSet.{u})) (TARSKI.singleton (∅ : TarskiSet.{u})) ∈ UN ∧
    (FUNCT_5.op2 : TarskiSet.{u}) ∈ UN ∧
    (FUNCT_5.op1 : TarskiSet.{u}) ∈ UN := by
  have h0 : (∅ : TarskiSet.{u}) ∈ UN := CLASSES2.th56 hUN
  have hD : TARSKI.singleton (∅ : TarskiSet.{u}) ∈ UN := CLASSES2.th57 hUN h0
  have hDD : TARSKI.pair (TARSKI.singleton (∅ : TarskiSet.{u})) (TARSKI.singleton (∅ : TarskiSet.{u})) ∈ UN :=
    (CLASSES2.th58 hUN hD hD).2
  have hprod : ZFMISC_1.product (TARSKI.singleton (∅ : TarskiSet.{u})) (TARSKI.singleton (∅ : TarskiSet.{u})) ∈ UN :=
    (CLASSES2.th61 hUN hD hD).1
  have hop2_mem : (FUNCT_5.op2 : TarskiSet.{u}) ∈ FUNCT_2.Funcs (ZFMISC_1.product (TARSKI.singleton ∅) (TARSKI.singleton ∅)) (TARSKI.singleton ∅) := by
    rw [← num1_eq_singleton_empty]
    exact FUNCT_2.th8 FUNCT_5.op2_isBinOp (fun h => False.elim (ne_empty_of_mem empty_mem_num1 h))
  have hFuncs2 : FUNCT_2.Funcs (ZFMISC_1.product (TARSKI.singleton (∅ : TarskiSet.{u})) (TARSKI.singleton ∅)) (TARSKI.singleton ∅) ∈ UN :=
    (CLASSES2.th61 hUN hprod hD).2
  have hop2 : (FUNCT_5.op2 : TarskiSet.{u}) ∈ UN := hUN.1.1 _ hFuncs2 _ hop2_mem
  have hop1_fn : FUNCT_2.isFunctionOf (FUNCT_5.op1 : TarskiSet.{u}) (TARSKI.singleton ∅) (TARSKI.singleton ∅) := by
    have hfn := FUNCOP_1.mapsTo_isFunction (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})
    have hdom := (FUNCOP_1.th13 (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})).1
    refine FUNCT_2.functionOf_of hfn hdom (fun y hy => ?_)
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨x, hxd, rfl⟩
    rw [hdom] at hxd
    change FUNCT_1.apply (FUNCOP_1.mapsTo (TARSKI.singleton (∅ : TarskiSet.{u})) ∅) x ∈ TARSKI.singleton ∅
    rw [FUNCOP_1.th7 hxd]
    exact (TARSKI.def1 _ _).mpr rfl
  have hop1_mem : (FUNCT_5.op1 : TarskiSet.{u}) ∈ FUNCT_2.Funcs (TARSKI.singleton ∅) (TARSKI.singleton ∅) :=
    FUNCT_2.th8 hop1_fn id
  have hFuncs1 : FUNCT_2.Funcs (TARSKI.singleton (∅ : TarskiSet.{u})) (TARSKI.singleton ∅) ∈ UN :=
    (CLASSES2.th61 hUN hD hD).2
  have hop1 : (FUNCT_5.op1 : TarskiSet.{u}) ∈ UN := hUN.1.1 _ hFuncs1 _ hop1_mem
  exact ⟨hD, hDD, hprod, hop2, hop1⟩

/-- Registration: Trivial-addLoopStr is midpoint_operator. -/
theorem TrivialAddLoopStr_isMidpointOperator :
    MIDSP_2.isMidpointOperator (ALGSTR_0.TrivialAddLoopStr.{u}) := by
  refine ⟨fun a ha => ⟨a, ha, ?_⟩, fun a ha _ => ?_⟩
  · have h1 := eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma ha ha)
    have h2 := eq_empty_of_el_num1 ha
    exact h1.trans h2.symm
  · exact (eq_empty_of_el_num1 ha).trans rfl

/-- Helper: Trivial-addLoopStr is an AbGroup (hence AddGroup). -/
theorem TrivialAddLoopStr_isAbGroup :
    VECTSP_1.isAbGroup (ALGSTR_0.TrivialAddLoopStr.{u}) := by
  refine ⟨?_, ne_empty_of_mem empty_mem_num1, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact (eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hx hy)).trans
      (eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hy hx)).symm
  · intro x y z hx hy hz
    exact (eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma
      (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hx hy) hz)).trans
      (eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hx
      (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hy hz))).symm
  · intro x hx
    exact (eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hx
      (toEl empty_mem_num1))).trans (eq_empty_of_el_num1 hx).symm
  · intro x hx
    refine ⟨∅, toEl empty_mem_num1, ?_⟩
    exact eq_empty_of_el_num1 (ALGSTR_0.add_isElement ALGSTR_0.TrivialAddLoopStr.toAddMagma hx (toEl empty_mem_num1))

-- ============================================================================
-- Section 1: Full Subcategories cat(O) (Def1 - Def5)
-- ============================================================================

/-- Mizar GRCAT_1:def 1: Morphs(O) = fullSubcatMorphs C O. -/
noncomputable def MorphsSub (C : CAT_1.CatStr.{u}) (O : TarskiSet.{u}) : TarskiSet.{u} :=
  CAT_2.fullSubcatMorphs C O

/-- Registration: Morphs(O) is non-empty for non-empty O ⊆ C.carrier. -/
theorem MorphsSub_ne_empty {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {O : TarskiSet.{u}} (hOne : O ≠ (∅ : TarskiSet.{u})) (hOsub : O ⊆ C.carrier) :
    MorphsSub C O ≠ (∅ : TarskiSet.{u}) :=
  (CAT_2.th19 hC hOne hOsub).1

/-- Mizar GRCAT_1:def 2: dom(O) = (the Source of C) | Morphs(O). -/
noncomputable def domSub (C : CAT_1.CatStr.{u}) (O : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict C.Source (MorphsSub C O)

/-- Mizar GRCAT_1:def 3: cod(O) = (the Target of C) | Morphs(O). -/
noncomputable def codSub (C : CAT_1.CatStr.{u}) (O : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict C.Target (MorphsSub C O)

/-- Mizar GRCAT_1:def 4: comp(O) = (the Comp of C) || Morphs(O). -/
noncomputable def compSub (C : CAT_1.CatStr.{u}) (O : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict C.Comp (ZFMISC_1.product (MorphsSub C O) (MorphsSub C O))

/-- Mizar GRCAT_1:def 5: cat(O) = CatStr(# O, Morphs(O), dom(O), cod(O), comp(O) #). -/
noncomputable def cat {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {O : TarskiSet.{u}} (hOne : O ≠ (∅ : TarskiSet.{u})) (hOsub : O ⊆ C.carrier) :
    CAT_1.CatStr.{u} :=
  { carrier := O
    carrier' := MorphsSub C O
    Source := domSub C O
    Target := codSub C O
    Comp := compSub C O
    source_fun := (CAT_2.th20 hC hOne hOsub).1
    target_fun := (CAT_2.th20 hC hOne hOsub).2.1
    hComp := (CAT_2.th20 hC hOne hOsub).2.2 }

/-- cat(O) is a Subcategory of C. -/
theorem cat_isSubcategory {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {O : TarskiSet.{u}} (hOne : O ≠ (∅ : TarskiSet.{u})) (hOsub : O ⊆ C.carrier) :
    CAT_2.isSubcategory (cat hC hOne hOsub) C :=
  (CAT_2.th21 hC hOne hOsub (cat hC hOne hOsub) rfl rfl rfl rfl rfl).1

-- ============================================================================
-- Section 2: Zero Maps, Additive Composition, GroupMorphismStr (Def6 - Def16, Th6 - Th22)
-- ============================================================================

/-- Mizar GRCAT_1:def 6: ZeroMap(G, H) = (the carrier of G) --> 0.H. -/
noncomputable def ZeroMap (G H : ALGSTR_0.AddLoopStr.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo G.carrier H.ZeroF

theorem ZeroMap_isFunctionOf (G H : ALGSTR_0.AddLoopStr.{u}) (hHne : H.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (ZeroMap G H) G.carrier H.carrier := by
  have hfn := FUNCOP_1.mapsTo_isFunction G.carrier H.ZeroF
  have hdom := (FUNCOP_1.th13 G.carrier H.ZeroF).1
  refine FUNCT_2.functionOf_of hfn hdom (fun y hy => ?_)
  rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨x, hxd, rfl⟩
  rw [hdom] at hxd
  change FUNCT_1.apply (FUNCOP_1.mapsTo G.carrier H.ZeroF) x ∈ H.carrier
  rw [FUNCOP_1.th7 hxd]
  exact mem_of_el hHne H.zeroF_elem

/-- Mizar GRCAT_1:6: comp Trivial-addLoopStr = op1. -/
theorem th6 : VECTSP_1.comp (ALGSTR_0.TrivialAddLoopStr.{u}) = FUNCT_5.op1 := by
  have hne : (ALGSTR_0.TrivialAddLoopStr.{u}).carrier ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem empty_mem_num1
  have hcomp_fn : FUNCT_2.isFunctionOf (VECTSP_1.comp ALGSTR_0.TrivialAddLoopStr) CARD_1.num1 CARD_1.num1 :=
    VECTSP_1.comp_isUnOp hne
  have hop1_fn : FUNCT_2.isFunctionOf (FUNCT_5.op1 : TarskiSet.{u}) CARD_1.num1 CARD_1.num1 := by
    rw [num1_eq_singleton_empty]
    have hfn := FUNCOP_1.mapsTo_isFunction (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})
    have hdom := (FUNCOP_1.th13 (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})).1
    refine FUNCT_2.functionOf_of hfn hdom (fun y hy => ?_)
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨x, hxd, rfl⟩
    rw [hdom] at hxd
    change FUNCT_1.apply (FUNCOP_1.mapsTo (TARSKI.singleton (∅ : TarskiSet.{u})) ∅) x ∈ TARSKI.singleton ∅
    rw [FUNCOP_1.th7 hxd]; exact (TARSKI.def1 _ _).mpr rfl
  refine fn_ext hcomp_fn hop1_fn hne (fun x hx => ?_)
  have hx0 : x = (∅ : TarskiSet.{u}) := eq_empty_of_mem_num1 hx
  rw [hx0, th2.2.1]
  exact eq_empty_of_mem_num1 (fn_apply_mem hcomp_fn hne empty_mem_num1)

/-- Registration: ZeroMap(G, H) is additive when H is right_zeroed. -/
theorem ZeroMap_isAdditive {G H : ALGSTR_0.AddLoopStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hHrz : RLVECT_1.isRightZeroed H) :
    VECTSP_1.isAdditive G.toAddMagma H.toAddMagma (ZeroMap G H) := by
  intro x y hx hy
  have hxm : x ∈ G.carrier := mem_of_el hGne hx
  have hym : y ∈ G.carrier := mem_of_el hGne hy
  have hxym : ALGSTR_0.add G.toAddMagma x y ∈ G.carrier :=
    mem_of_el hGne (ALGSTR_0.add_isElement G.toAddMagma hx hy)
  rw [ZeroMap, FUNCOP_1.th7 hxym, FUNCOP_1.th7 hxm, FUNCOP_1.th7 hym]
  exact (hHrz H.ZeroF H.zeroF_elem).symm

/-- Mizar GRCAT_1:7: composition of additive functions is additive. -/
theorem th7 {G1 G2 G3 : ALGSTR_0.AddMagma.{u}}
    (h1ne : G1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : G2.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f G1.carrier G2.carrier) (hg : FUNCT_2.isFunctionOf g G2.carrier G3.carrier)
    (hfa : VECTSP_1.isAdditive G1 G2 f) (hga : VECTSP_1.isAdditive G2 G3 g) :
    VECTSP_1.isAdditive G1 G3 (RELAT_1.comp f g) := by
  intro x y hx hy
  have hxm := mem_of_el h1ne hx
  have hym := mem_of_el h1ne hy
  have hxym := mem_of_el h1ne (ALGSTR_0.add_isElement G1 hx hy)
  have hfx := toEl (fn_apply_mem hf h2ne hxm)
  have hfy := toEl (fn_apply_mem hf h2ne hym)
  rw [comp_apply_of hf hg h2ne hxym, comp_apply_of hf hg h2ne hxm, comp_apply_of hf hg h2ne hym,
      hfa x y hx hy, hga _ _ hfx hfy]

/-- Registration: id G is additive. -/
theorem id_isAdditive {G : ALGSTR_0.AddMagma.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    VECTSP_1.isAdditive G G (RELAT_1.id G.carrier) := by
  intro x y hx hy
  rw [FUNCT_1.th18 (mem_of_el hGne (ALGSTR_0.add_isElement G hx hy)),
      FUNCT_1.th18 (mem_of_el hGne hx), FUNCT_1.th18 (mem_of_el hGne hy)]

/-- Mizar GRCAT_1:struct GroupMorphismStr. -/
structure GroupMorphismStr.{v} where
  Source : ALGSTR_0.AddLoopStr.{v}
  Target : ALGSTR_0.AddLoopStr.{v}
  Source_isAddGroup : VECTSP_1.isAddGroup Source
  Target_isAddGroup : VECTSP_1.isAddGroup Target
  Fun : TarskiSet.{v}
  Fun_isFunctionOf : FUNCT_2.isFunctionOf Fun Source.carrier Target.carrier

/-- Mizar GRCAT_1:def 9: dom(f) = the Source of f. -/
def dom (f : GroupMorphismStr.{u}) : ALGSTR_0.AddLoopStr.{u} := f.Source

/-- Mizar GRCAT_1:def 10: cod(f) = the Target of f. -/
def cod (f : GroupMorphismStr.{u}) : ALGSTR_0.AddLoopStr.{u} := f.Target

/-- Mizar GRCAT_1:def 11: fun(f) = the Fun of f. -/
def fn (f : GroupMorphismStr.{u}) : TarskiSet.{u} := f.Fun

/-- Mizar GRCAT_1:def 12: ZERO(G, H) = GroupMorphismStr(# G, H, ZeroMap(G, H) #). -/
noncomputable def ZERO {G H : ALGSTR_0.AddLoopStr.{u}}
    (hG : VECTSP_1.isAddGroup G) (hH : VECTSP_1.isAddGroup H) : GroupMorphismStr.{u} :=
  { Source := G
    Target := H
    Source_isAddGroup := hG
    Target_isAddGroup := hH
    Fun := ZeroMap G H
    Fun_isFunctionOf := ZeroMap_isFunctionOf G H hH.1 }

/-- Mizar GRCAT_1:def 13: f is GroupMorphism-like iff fun(f) is additive. -/
def isGroupMorphism (f : GroupMorphismStr.{u}) : Prop :=
  VECTSP_1.isAdditive f.Source.toAddMagma f.Target.toAddMagma f.Fun

/-- Mizar GRCAT_1:9: for F being GroupMorphism, the Fun of F is additive. -/
theorem th9 {F : GroupMorphismStr.{u}} (hF : isGroupMorphism F) :
    VECTSP_1.isAdditive F.Source.toAddMagma F.Target.toAddMagma F.Fun := hF

/-- Registration: ZERO(G, H) is GroupMorphism-like. -/
theorem ZERO_isGroupMorphism {G H : ALGSTR_0.AddLoopStr.{u}}
    (hG : VECTSP_1.isAddGroup G) (hH : VECTSP_1.isAddGroup H) :
    isGroupMorphism (ZERO hG hH) :=
  ZeroMap_isAdditive hG.1 hH.2.2.1

/-- Mizar GRCAT_1:def 14: F is Morphism of G, H iff GroupMorphism F ∧ dom F = G ∧ cod F = H. -/
def isMorphismOf (G H : ALGSTR_0.AddLoopStr.{u}) (F : GroupMorphismStr.{u}) : Prop :=
  isGroupMorphism F ∧ dom F = G ∧ cod F = H

/-- Mizar GRCAT_1:10: dom f = G ∧ cod f = H ∧ fun f is additive → f is Morphism of G, H. -/
theorem th10 {G H : ALGSTR_0.AddLoopStr.{u}} {f : GroupMorphismStr.{u}}
    (hd : dom f = G) (hc : cod f = H)
    (ha : VECTSP_1.isAdditive f.Source.toAddMagma f.Target.toAddMagma f.Fun) :
    isMorphismOf G H f := ⟨ha, hd, hc⟩

/-- Mizar GRCAT_1:11: f : G → H additive → GroupMorphismStr(# G, H, f #) is Morphism of G, H. -/
theorem th11 {G H : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAddGroup G) (hH : VECTSP_1.isAddGroup H)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f G.carrier H.carrier)
    (hfa : VECTSP_1.isAdditive G.toAddMagma H.toAddMagma f) :
    isMorphismOf G H ⟨G, H, hG, hH, f, hf⟩ :=
  ⟨hfa, rfl, rfl⟩

/-- Mizar GRCAT_1:def 15: ID G = GroupMorphismStr(# G, G, id G #). -/
noncomputable def ID {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAddGroup G) : GroupMorphismStr.{u} :=
  { Source := G
    Target := G
    Source_isAddGroup := hG
    Target_isAddGroup := hG
    Fun := RELAT_1.id G.carrier
    Fun_isFunctionOf := id_isFunctionOf G.carrier }

theorem ID_isMorphismOf {G : ALGSTR_0.AddLoopStr.{u}} (hG : VECTSP_1.isAddGroup G) :
    isMorphismOf G G (ID hG) :=
  ⟨id_isAdditive hG.1, rfl, rfl⟩

/-- Mizar GRCAT_1:12 & 13: every Morphism F of G, H has F = ⟨G, H, ..., f, ...⟩ with f additive. -/
theorem th12 {G H : ALGSTR_0.AddLoopStr.{u}} {F : GroupMorphismStr.{u}} (hF : isMorphismOf G H F) :
    ∃ f, FUNCT_2.isFunctionOf f G.carrier H.carrier ∧ VECTSP_1.isAdditive G.toAddMagma H.toAddMagma f ∧
      F.Fun = f := by
  rcases hF with ⟨ha, rfl, rfl⟩
  exact ⟨F.Fun, F.Fun_isFunctionOf, ha, rfl⟩

theorem th13 {G H : ALGSTR_0.AddLoopStr.{u}} {F : GroupMorphismStr.{u}} (hF : isMorphismOf G H F) :
    ∃ f, FUNCT_2.isFunctionOf f G.carrier H.carrier ∧ F.Fun = f :=
  let ⟨f, hf, _, heq⟩ := th12 hF; ⟨f, hf, heq⟩

/-- Mizar GRCAT_1:14: every GroupMorphism F is a Morphism of some G, H. -/
theorem th14 {F : GroupMorphismStr.{u}} (hF : isGroupMorphism F) :
    ∃ G H, isMorphismOf G H F :=
  ⟨F.Source, F.Target, hF, rfl, rfl⟩

/-- Mizar GRCAT_1:16: dom g = cod f → ∃ G1 G2 G3, g is Morphism of G2, G3 ∧ f is Morphism of G1, G2. -/
theorem th16 {g f : GroupMorphismStr.{u}} (hg : isGroupMorphism g) (hf : isGroupMorphism f)
    (hdom : dom g = cod f) :
    ∃ G1 G2 G3, isMorphismOf G2 G3 g ∧ isMorphismOf G1 G2 f :=
  ⟨f.Source, f.Target, g.Target, ⟨hg, hdom, rfl⟩, ⟨hf, rfl, rfl⟩⟩

/-- Mizar GRCAT_1:def 16: composition G * F of GroupMorphismStr (when dom G = cod F). -/
noncomputable def mcomp (G F : GroupMorphismStr.{u}) (hdom : dom G = cod F) : GroupMorphismStr.{u} :=
  { Source := F.Source
    Target := G.Target
    Source_isAddGroup := F.Source_isAddGroup
    Target_isAddGroup := G.Target_isAddGroup
    Fun := RELAT_1.comp F.Fun G.Fun
    Fun_isFunctionOf := comp_isFunctionOf F.Fun_isFunctionOf
      (by unfold dom cod at hdom; rw [← hdom]; exact G.Fun_isFunctionOf) F.Target_isAddGroup.1 G.Target_isAddGroup.1 }

theorem mcomp_isGroupMorphism {G F : GroupMorphismStr.{u}} (hG : isGroupMorphism G) (hF : isGroupMorphism F)
    (hdom : dom G = cod F) : isGroupMorphism (mcomp G F hdom) := by
  have hdom' : G.Source = F.Target := hdom
  have hGfun : FUNCT_2.isFunctionOf G.Fun F.Target.carrier G.Target.carrier :=
    hdom' ▸ G.Fun_isFunctionOf
  have hGadd : VECTSP_1.isAdditive F.Target.toAddMagma G.Target.toAddMagma G.Fun :=
    hdom' ▸ hG
  exact @th7 F.Source.toAddMagma F.Target.toAddMagma G.Target.toAddMagma
    F.Source_isAddGroup.1 F.Target_isAddGroup.1 F.Fun G.Fun F.Fun_isFunctionOf hGfun hF hGadd

/-- Mizar GRCAT_1:17: G : G2 → G3 ∧ F : G1 → G2 → G * F is Morphism of G1, G3. -/
theorem th17 {G1 G2 G3 : ALGSTR_0.AddLoopStr.{u}} {G F : GroupMorphismStr.{u}}
    (hG : isMorphismOf G2 G3 G) (hF : isMorphismOf G1 G2 F) :
    isMorphismOf G1 G3 (mcomp G F (hG.2.1.trans hF.2.2.symm)) :=
  ⟨mcomp_isGroupMorphism hG.1 hF.1 _, hF.2.1, hG.2.2⟩

/-- Mizar GRCAT_1:18: (G * F).Fun = G.Fun ∘ F.Fun. -/
theorem th18 {G F : GroupMorphismStr.{u}} (hdom : dom G = cod F) :
    (mcomp G F hdom).Fun = RELAT_1.comp F.Fun G.Fun := rfl

/-- Mizar GRCAT_1:19: dom g = cod f → representation of f, g, and g * f. -/
theorem th19 {f g : GroupMorphismStr.{u}} (_hf : isGroupMorphism f) (_hg : isGroupMorphism g)
    (hdom : dom g = cod f) :
    ∃ G1 G2 G3 f0 g0,
      FUNCT_2.isFunctionOf f0 G1.carrier G2.carrier ∧
      FUNCT_2.isFunctionOf g0 G2.carrier G3.carrier ∧
      f.Source = G1 ∧ f.Target = G2 ∧ g.Source = G2 ∧ g.Target = G3 ∧
      f.Fun = f0 ∧ g.Fun = g0 ∧ (mcomp g f hdom).Fun = RELAT_1.comp f0 g0 := by
  have hgfun : FUNCT_2.isFunctionOf g.Fun f.Target.carrier g.Target.carrier := by
    unfold dom cod at hdom; rw [← hdom]; exact g.Fun_isFunctionOf
  exact ⟨f.Source, f.Target, g.Target, f.Fun, g.Fun, f.Fun_isFunctionOf, hgfun,
         rfl, rfl, hdom, rfl, rfl, rfl, rfl⟩

/-- Mizar GRCAT_1:20: dom(g * f) = dom f ∧ cod(g * f) = cod g. -/
theorem th20 {f g : GroupMorphismStr.{u}} (hdom : dom g = cod f) :
    dom (mcomp g f hdom) = dom f ∧ cod (mcomp g f hdom) = cod g :=
  ⟨rfl, rfl⟩

private theorem GroupMorphismStr_ext {F G : GroupMorphismStr.{u}}
    (hS : F.Source = G.Source) (hT : F.Target = G.Target) (hF : F.Fun = G.Fun) : F = G := by
  cases F; cases G; simp only at hS hT hF; subst hS; subst hT; subst hF; rfl

/-- Mizar GRCAT_1:21 & 22: associativity of group morphism composition: h * (g * f) = (h * g) * f. -/
theorem th21 {f g h : GroupMorphismStr.{u}}
    (hd1 : dom h = cod g) (hd2 : dom g = cod f) :
    mcomp h (mcomp g f hd2) hd1 = mcomp (mcomp h g hd1) f hd2 :=
  GroupMorphismStr_ext rfl rfl (@RELAT_1.th36 f.Fun g.Fun h.Fun)

theorem th22 {f g h : GroupMorphismStr.{u}}
    (hd1 : dom h = cod g) (hd2 : dom g = cod f) :
    mcomp h (mcomp g f hd2) hd1 = mcomp (mcomp h g hd1) f hd2 :=
  th21 hd1 hd2

/-- Identity laws for ID and mcomp. -/
theorem mcomp_ID_right {F : GroupMorphismStr.{u}} :
    mcomp F (ID F.Source_isAddGroup) rfl = F :=
  GroupMorphismStr_ext rfl rfl (by
    change RELAT_1.comp (RELAT_1.id F.Source.carrier) F.Fun = F.Fun
    have hdom : RELAT_1.dom F.Fun = F.Source.carrier := F.Fun_isFunctionOf.2.1 F.Target_isAddGroup.1
    rw [← hdom]; exact RELAT_1.th52 F.Fun_isFunctionOf.1.1.1)

-- ============================================================================
-- Section 3: Set-Encoded AddGroups, Morphisms, GO, GroupObjects(UN) (Def17 - Def30, Th24 - Th32)
-- ============================================================================

/-- Canonical TarskiSet encoding of an AddLoopStr: [[[carrier, addF], comp G], ZeroF]. -/
noncomputable def encodeAddLoopStr (G : ALGSTR_0.AddLoopStr.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (TARSKI.pair G.carrier G.addF) (VECTSP_1.comp G)) G.ZeroF

theorem encodeAddLoopStr_inj {G H : ALGSTR_0.AddLoopStr.{u}}
    (h : encodeAddLoopStr G = encodeAddLoopStr H) : G = H := by
  unfold encodeAddLoopStr at h
  have h1 := XTUPLE_0.th1 h
  have h2 := XTUPLE_0.th1 h1.1
  have h3 := XTUPLE_0.th1 h2.1
  rcases G with ⟨⟨⟨c1⟩, z1, hz1⟩, a1, ha1⟩
  rcases H with ⟨⟨⟨c2⟩, z2, hz2⟩, a2, ha2⟩
  simp only at h1 h3
  rcases h3 with ⟨rfl, rfl⟩
  rcases h1 with ⟨_, rfl⟩
  rfl

/-- Canonical TarskiSet encoding of a GroupMorphismStr: [[encode Source, encode Target], Fun]. -/
noncomputable def encodeMorphism (F : GroupMorphismStr.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (encodeAddLoopStr F.Source) (encodeAddLoopStr F.Target)) F.Fun

theorem encodeMorphism_inj {F G : GroupMorphismStr.{u}}
    (h : encodeMorphism F = encodeMorphism G) : F = G := by
  unfold encodeMorphism at h
  have h1 := XTUPLE_0.th1 h
  have h2 := XTUPLE_0.th1 h1.1
  exact GroupMorphismStr_ext (encodeAddLoopStr_inj h2.1) (encodeAddLoopStr_inj h2.2) h1.2

/-- Mizar GRCAT_1:def 17: Group_DOMAIN-like (every element is an encoded AddGroup). -/
def isGroupDomainLike (V : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ V → ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAddGroup G ∧ x = encodeAddLoopStr G

def isGroupDomain (V : TarskiSet.{u}) : Prop :=
  isGroupDomainLike V ∧ V ≠ (∅ : TarskiSet.{u})

/-- Registration: Group_DOMAIN exists ({encodeAddLoopStr TrivialAddLoopStr}). -/
theorem GroupDomain_exists : ∃ V : TarskiSet.{u}, isGroupDomain V := by
  refine ⟨TARSKI.singleton (encodeAddLoopStr ALGSTR_0.TrivialAddLoopStr), ?_,
          ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl)⟩
  intro x hx
  exact ⟨ALGSTR_0.TrivialAddLoopStr, TrivialAddLoopStr_isAbGroup.2, (TARSKI.def1 _ _).mp hx⟩

/-- Mizar GRCAT_1:def 18: GroupMorphism_DOMAIN-like (every element is an encoded GroupMorphism). -/
def isGroupMorphismDomainLike (M : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ M → ∃ F : GroupMorphismStr.{u}, isGroupMorphism F ∧ x = encodeMorphism F

def isGroupMorphismDomain (M : TarskiSet.{u}) : Prop :=
  isGroupMorphismDomainLike M ∧ M ≠ (∅ : TarskiSet.{u})

/-- Mizar GRCAT_1:24 & Registration: {f} is a GroupMorphism_DOMAIN for any GroupMorphism f. -/
theorem th24 {f : GroupMorphismStr.{u}} (hf : isGroupMorphism f) :
    isGroupMorphismDomain (TARSKI.singleton (encodeMorphism f)) := by
  refine ⟨fun x hx => ⟨f, hf, (TARSKI.def1 _ _).mp hx⟩,
          ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl)⟩

/-- Mizar GRCAT_1:def 19 & Th25: GroupMorphism_DOMAIN of G, H. -/
def isGroupMorphismDomainOf (G H : ALGSTR_0.AddLoopStr.{u}) (D : TarskiSet.{u}) : Prop :=
  isGroupMorphismDomain D ∧
  ∀ x, x ∈ D → ∃ F : GroupMorphismStr.{u}, isMorphismOf G H F ∧ x = encodeMorphism F

theorem th25 {G H : ALGSTR_0.AddLoopStr.{u}} {D : TarskiSet.{u}} (hD : isGroupMorphismDomain D) :
    isGroupMorphismDomainOf G H D ↔
      ∀ x, x ∈ D → ∃ F : GroupMorphismStr.{u}, isMorphismOf G H F ∧ x = encodeMorphism F :=
  ⟨fun h => h.2, fun h => ⟨hD, h⟩⟩

/-- Mizar GRCAT_1:def 20: MapsSet of G, H. -/
def isMapsSet (G H : ALGSTR_0.AddLoopStr.{u}) (M : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ M → FUNCT_2.isFunctionOf x G.carrier H.carrier

/-- Mizar GRCAT_1:def 21: Maps(G, H) = Funcs(carrier G, carrier H). -/
noncomputable def Maps (G H : ALGSTR_0.AddLoopStr.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs G.carrier H.carrier

theorem Maps_isMapsSet {G H : ALGSTR_0.AddLoopStr.{u}} (_hHne : H.carrier ≠ (∅ : TarskiSet.{u})) :
    isMapsSet G H (Maps G H) := fun x hx => by
  rcases (FUNCT_2.def2 G.carrier H.carrier x).mp hx with ⟨f, hfn, rfl, hdom, hrng⟩
  exact FUNCT_2.functionOf_of hfn hdom hrng

theorem Maps_ne_empty {G H : ALGSTR_0.AddLoopStr.{u}} (hHne : H.carrier ≠ (∅ : TarskiSet.{u})) :
    Maps G H ≠ (∅ : TarskiSet.{u}) :=
  ne_empty_of_mem (FUNCT_2.th8 (ZeroMap_isFunctionOf G H hHne) (fun h => False.elim (hHne h)))

/-- Mizar GRCAT_1:def 22: Morphs(G, H) = { encodeMorphism F | F is Morphism of G, H }. -/
noncomputable def MorphsGH (G H : ALGSTR_0.AddLoopStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep
    (ZFMISC_1.product (TARSKI.singleton (TARSKI.pair (encodeAddLoopStr G) (encodeAddLoopStr H))) (Maps G H))
    (fun z => VECTSP_1.isAdditive G.toAddMagma H.toAddMagma (XTUPLE_0.snd z))

theorem mem_MorphsGH_iff {G H : ALGSTR_0.AddLoopStr.{u}}
    (hG : VECTSP_1.isAddGroup G) (hH : VECTSP_1.isAddGroup H) {x : TarskiSet.{u}} :
    x ∈ MorphsGH G H ↔ ∃ F : GroupMorphismStr.{u}, isMorphismOf G H F ∧ x = encodeMorphism F := by
  unfold MorphsGH
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hprod, hadd⟩
    rcases (ZFMISC_1.def2 _ _ x).mp hprod with ⟨p, f, hp, hf, rfl⟩
    have hpeq : p = TARSKI.pair (encodeAddLoopStr G) (encodeAddLoopStr H) := (TARSKI.def1 _ _).mp hp
    have hffn : FUNCT_2.isFunctionOf f G.carrier H.carrier := Maps_isMapsSet hH.1 f hf
    rw [XTUPLE_0.snd_pair] at hadd
    refine ⟨⟨G, H, hG, hH, f, hffn⟩, ⟨hadd, rfl, rfl⟩, ?_⟩
    unfold encodeMorphism; rw [hpeq]
  · rintro ⟨F, ⟨hFa, hFd, hFc⟩, rfl⟩
    have hGeq : F.Source = G := hFd
    have hHeq : F.Target = H := hFc
    have hffn : FUNCT_2.isFunctionOf F.Fun G.carrier H.carrier := by
      rw [← hGeq, ← hHeq]; exact F.Fun_isFunctionOf
    have hfa : VECTSP_1.isAdditive G.toAddMagma H.toAddMagma F.Fun := by
      rw [← hGeq, ← hHeq]; exact hFa
    refine ⟨?_, by unfold encodeMorphism; rw [XTUPLE_0.snd_pair]; exact hfa⟩
    unfold encodeMorphism; rw [hGeq, hHeq]
    exact (ZFMISC_1.th87).mpr ⟨(TARSKI.def1 _ _).mpr rfl, FUNCT_2.th8 hffn (fun h => False.elim (hH.1 h))⟩

theorem MorphsGH_isGroupMorphismDomainOf {G H : ALGSTR_0.AddLoopStr.{u}}
    (hG : VECTSP_1.isAddGroup G) (hH : VECTSP_1.isAddGroup H) :
    isGroupMorphismDomainOf G H (MorphsGH G H) := by
  have h0 : encodeMorphism (ZERO hG hH) ∈ MorphsGH G H :=
    (mem_MorphsGH_iff hG hH).mpr ⟨ZERO hG hH, ⟨ZERO_isGroupMorphism hG hH, rfl, rfl⟩, rfl⟩
  refine ⟨⟨fun x hx => ?_, ne_empty_of_mem h0⟩, fun x hx => (mem_MorphsGH_iff hG hH).mp hx⟩
  rcases (mem_MorphsGH_iff hG hH).mp hx with ⟨F, hF, rfl⟩
  exact ⟨F, hF.1, rfl⟩

/-- Mizar GRCAT_1:def 23: GO x, y. -/
def GO (x y : TarskiSet.{u}) : Prop :=
  ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAddGroup G ∧ x = encodeAddLoopStr G ∧ y = encodeAddLoopStr G

/-- Mizar GRCAT_1:27: GO x, y1 ∧ GO x, y2 → y1 = y2. -/
theorem th27 {x y1 y2 : TarskiSet.{u}} (h1 : GO x y1) (h2 : GO x y2) : y1 = y2 := by
  rcases h1 with ⟨_, _, rfl, rfl⟩
  rcases h2 with ⟨_, _, heq, rfl⟩
  exact heq

/-- Mizar GRCAT_1:28: ∃ x ∈ UN, GO x, Trivial-addLoopStr. -/
theorem th28 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    ∃ x, x ∈ UN ∧ GO x (encodeAddLoopStr ALGSTR_0.TrivialAddLoopStr) := by
  have h3 := th3 hUN
  have h0 : (∅ : TarskiSet.{u}) ∈ UN := CLASSES2.th56 hUN
  have h1 := th1 hUN h3.1 h3.2.2.2.1 h3.2.2.2.2 h0
  refine ⟨encodeAddLoopStr ALGSTR_0.TrivialAddLoopStr, ?_,
          ALGSTR_0.TrivialAddLoopStr, TrivialAddLoopStr_isAbGroup.2, rfl, rfl⟩
  unfold encodeAddLoopStr
  change TARSKI.pair (TARSKI.pair (TARSKI.pair CARD_1.num1 FUNCT_5.op2) (VECTSP_1.comp ALGSTR_0.TrivialAddLoopStr)) (∅ : TarskiSet.{u}) ∈ UN
  rw [num1_eq_singleton_empty, th6]
  exact h1.2

/-- Mizar GRCAT_1:def 24: GroupObjects(UN) = { y | ∃ x ∈ UN, GO x, y }. -/
noncomputable def GroupObjects (UN : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep UN (fun y => ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAddGroup G ∧ y = encodeAddLoopStr G)

theorem mem_GroupObjects_iff {UN y : TarskiSet.{u}} :
    y ∈ GroupObjects UN ↔ ∃ x, x ∈ UN ∧ GO x y := by
  unfold GroupObjects; rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hyUN, G, hG, rfl⟩; exact ⟨encodeAddLoopStr G, hyUN, G, hG, rfl, rfl⟩
  · rintro ⟨x, hxUN, G, hG, rfl, rfl⟩; exact ⟨hxUN, G, hG, rfl⟩

/-- Mizar GRCAT_1:29: Trivial-addLoopStr ∈ GroupObjects(UN). -/
theorem th29 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    encodeAddLoopStr ALGSTR_0.TrivialAddLoopStr ∈ GroupObjects UN :=
  mem_GroupObjects_iff.mpr (th28 hUN)

/-- Registration & Mizar GRCAT_1:30: GroupObjects(UN) is a Group_DOMAIN. -/
theorem th30 {UN x : TarskiSet.{u}} (hx : x ∈ GroupObjects UN) :
    ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAddGroup G ∧ x = encodeAddLoopStr G :=
  ((AXIOMS.sep_iff _ _ x).mp hx).2

theorem GroupObjects_isGroupDomain {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    isGroupDomain (GroupObjects UN) :=
  ⟨fun _ hx => th30 hx, ne_empty_of_mem (th29 hUN)⟩

open Classical in
/-- Helper: decode an element of a Group_DOMAIN back to an AddLoopStr. -/
noncomputable def decodeGroup (x : TarskiSet.{u}) : ALGSTR_0.AddLoopStr.{u} :=
  if h : ∃ G : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAddGroup G ∧ x = encodeAddLoopStr G
  then Classical.choose h
  else ALGSTR_0.TrivialAddLoopStr

theorem decodeGroup_spec {V x : TarskiSet.{u}} (hV : isGroupDomainLike V) (hx : x ∈ V) :
    VECTSP_1.isAddGroup (decodeGroup x) ∧ encodeAddLoopStr (decodeGroup x) = x := by
  have hex := hV x hx
  unfold decodeGroup; rw [dite_eq_left hex]
  exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.symm⟩

theorem decodeGroup_encode {G : ALGSTR_0.AddLoopStr.{u}}
    (hG : VECTSP_1.isAddGroup G) :
    decodeGroup (encodeAddLoopStr G) = G := by
  have hex : ∃ H : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAddGroup H ∧ encodeAddLoopStr G = encodeAddLoopStr H :=
    ⟨G, hG, rfl⟩
  unfold decodeGroup; rw [dite_eq_left hex]
  exact encodeAddLoopStr_inj (Classical.choose_spec hex).2.symm

/-- Mizar GRCAT_1:def 25: Morphs(V) = ⋃ { MorphsGH G H | G, H ∈ V }. -/
noncomputable def MorphsV (V : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product V V)
    (fun p => MorphsGH (decodeGroup (XTUPLE_0.fst p)) (decodeGroup (XTUPLE_0.snd p))))))

theorem mem_MorphsV_iff {V x : TarskiSet.{u}} (hV : isGroupDomainLike V) :
    x ∈ MorphsV V ↔
      ∃ G H : ALGSTR_0.AddLoopStr.{u},
        encodeAddLoopStr G ∈ V ∧ encodeAddLoopStr H ∈ V ∧
        ∃ F : GroupMorphismStr.{u}, isMorphismOf G H F ∧ x = encodeMorphism F := by
  have hsp := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product V V)
    (fun p => MorphsGH (decodeGroup (XTUPLE_0.fst p)) (decodeGroup (XTUPLE_0.snd p))))
  unfold MorphsV
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Y, hxY, hYr⟩
    rcases (FUNCT_1.def3 hsp.1.2).mp hYr with ⟨p, hpd, rfl⟩
    rw [hsp.2.1] at hpd
    rw [hsp.2.2 p hpd] at hxY
    rcases (ZFMISC_1.def2 V V p).mp hpd with ⟨a, b, ha, hb, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hxY
    have hGa := decodeGroup_spec hV ha
    have hGb := decodeGroup_spec hV hb
    rcases (mem_MorphsGH_iff hGa.1 hGb.1).mp hxY with ⟨F, hF, rfl⟩
    exact ⟨decodeGroup a, decodeGroup b, hGa.2.symm ▸ ha, hGb.2.symm ▸ hb, F, hF, rfl⟩
  · rintro ⟨G, H, hGV, hHV, F, hF, rfl⟩
    have hG : VECTSP_1.isAddGroup G := hF.2.1 ▸ F.Source_isAddGroup
    have hH : VECTSP_1.isAddGroup H := hF.2.2 ▸ F.Target_isAddGroup
    refine ⟨MorphsGH G H, (mem_MorphsGH_iff hG hH).mpr ⟨F, hF, rfl⟩, ?_⟩
    refine (FUNCT_1.def3 hsp.1.2).mpr ⟨TARSKI.pair (encodeAddLoopStr G) (encodeAddLoopStr H),
      hsp.2.1.symm ▸ (ZFMISC_1.th87).mpr ⟨hGV, hHV⟩, ?_⟩
    rw [hsp.2.2 _ ((ZFMISC_1.th87).mpr ⟨hGV, hHV⟩),
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, decodeGroup_encode hG, decodeGroup_encode hH]

theorem MorphsV_isGroupMorphismDomain {V : TarskiSet.{u}} (hV : isGroupDomain V) :
    isGroupMorphismDomain (MorphsV V) := by
  rcases XBOOLE_0.th7 hV.2 with ⟨a, ha⟩
  have hGa := decodeGroup_spec hV.1 ha
  have h0 : encodeMorphism (ID hGa.1) ∈ MorphsV V :=
    (mem_MorphsV_iff hV.1).mpr ⟨decodeGroup a, decodeGroup a, hGa.2.symm ▸ ha, hGa.2.symm ▸ ha,
      ID hGa.1, ID_isMorphismOf hGa.1, rfl⟩
  refine ⟨fun x hx => ?_, ne_empty_of_mem h0⟩
  rcases (mem_MorphsV_iff hV.1).mp hx with ⟨_, _, _, _, F, hF, rfl⟩
  exact ⟨F, hF.1, rfl⟩

open Classical in
/-- Helper: decode an element of MorphsV V back to a GroupMorphismStr. -/
noncomputable def decodeMorphism (x : TarskiSet.{u}) : GroupMorphismStr.{u} :=
  if h : ∃ F : GroupMorphismStr.{u}, isGroupMorphism F ∧ x = encodeMorphism F
  then Classical.choose h
  else ID TrivialAddLoopStr_isAbGroup.2

theorem decodeMorphism_spec {V x : TarskiSet.{u}} (hV : isGroupDomainLike V) (hx : x ∈ MorphsV V) :
    isGroupMorphism (decodeMorphism x) ∧
    encodeAddLoopStr (decodeMorphism x).Source ∈ V ∧
    encodeAddLoopStr (decodeMorphism x).Target ∈ V ∧
    encodeMorphism (decodeMorphism x) = x := by
  rcases (mem_MorphsV_iff hV).mp hx with ⟨G, H, hGV, hHV, F, hF, rfl⟩
  have hex : ∃ F' : GroupMorphismStr.{u}, isGroupMorphism F' ∧ encodeMorphism F = encodeMorphism F' :=
    ⟨F, hF.1, rfl⟩
  have heq : decodeMorphism (encodeMorphism F) = F := by
    unfold decodeMorphism; rw [dite_eq_left hex]
    exact encodeMorphism_inj (Classical.choose_spec hex).2.symm
  rw [heq]
  rcases hF with ⟨hFa, hFd, hFc⟩
  unfold dom at hFd; unfold cod at hFc
  exact ⟨hFa, hFd.symm ▸ hGV, hFc.symm ▸ hHV, rfl⟩

theorem decodeMorphism_encode {F : GroupMorphismStr.{u}} (hF : isGroupMorphism F) :
    decodeMorphism (encodeMorphism F) = F := by
  have hex : ∃ F' : GroupMorphismStr.{u}, isGroupMorphism F' ∧ encodeMorphism F = encodeMorphism F' :=
    ⟨F, hF, rfl⟩
  unfold decodeMorphism; rw [dite_eq_left hex]
  exact encodeMorphism_inj (Classical.choose_spec hex).2.symm

/-- Mizar GRCAT_1:def 27: dom(V) : Morphs(V) → V, f ↦ dom(f). -/
noncomputable def domV (V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (MorphsV V) (fun x => XTUPLE_0.fst (XTUPLE_0.fst x)))

theorem domV_spec {V : TarskiSet.{u}} (hV : isGroupDomain V) :
    FUNCT_2.isFunctionOf (domV V) (MorphsV V) V ∧
    ∀ F : GroupMorphismStr.{u}, encodeMorphism F ∈ MorphsV V →
      FUNCT_1.apply (domV V) (encodeMorphism F) = encodeAddLoopStr F.Source := by
  have hsp := Classical.choose_spec (FUNCT_1.sch_Lambda (MorphsV V) (fun x => XTUPLE_0.fst (XTUPLE_0.fst x)))
  have hfn : FUNCT_2.isFunctionOf (domV V) (MorphsV V) V := by
    refine FUNCT_2.functionOf_of hsp.1 hsp.2.1 (fun y hy => ?_)
    rcases (FUNCT_1.def3 hsp.1.2).mp hy with ⟨x, hxd, rfl⟩
    rw [hsp.2.1] at hxd
    rw [hsp.2.2 x hxd]
    rcases (mem_MorphsV_iff hV.1).mp hxd with ⟨G, _, hGV, _, F, hF, rfl⟩
    unfold encodeMorphism; rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]
    have hFd : F.Source = G := hF.2.1; rw [hFd]; exact hGV
  refine ⟨hfn, fun F hF => ?_⟩
  unfold domV; rw [hsp.2.2 _ hF]
  unfold encodeMorphism; rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]

/-- Mizar GRCAT_1:def 28: cod(V) : Morphs(V) → V, f ↦ cod(f). -/
noncomputable def codV (V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (MorphsV V) (fun x => XTUPLE_0.snd (XTUPLE_0.fst x)))

theorem codV_spec {V : TarskiSet.{u}} (hV : isGroupDomain V) :
    FUNCT_2.isFunctionOf (codV V) (MorphsV V) V ∧
    ∀ F : GroupMorphismStr.{u}, encodeMorphism F ∈ MorphsV V →
      FUNCT_1.apply (codV V) (encodeMorphism F) = encodeAddLoopStr F.Target := by
  have hsp := Classical.choose_spec (FUNCT_1.sch_Lambda (MorphsV V) (fun x => XTUPLE_0.snd (XTUPLE_0.fst x)))
  have hfn : FUNCT_2.isFunctionOf (codV V) (MorphsV V) V := by
    refine FUNCT_2.functionOf_of hsp.1 hsp.2.1 (fun y hy => ?_)
    rcases (FUNCT_1.def3 hsp.1.2).mp hy with ⟨x, hxd, rfl⟩
    rw [hsp.2.1] at hxd
    rw [hsp.2.2 x hxd]
    rcases (mem_MorphsV_iff hV.1).mp hxd with ⟨_, H, _, hHV, F, hF, rfl⟩
    unfold encodeMorphism; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hFc : F.Target = H := hF.2.2; rw [hFc]; exact hHV
  refine ⟨hfn, fun F hF => ?_⟩
  unfold codV; rw [hsp.2.2 _ hF]
  unfold encodeMorphism; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar GRCAT_1:31 & 32: composability & closure of Morphs(V) under group morphism composition. -/
theorem th31 {V g f : TarskiSet.{u}} (hV : isGroupDomainLike V)
    (hg : g ∈ MorphsV V) (hf : f ∈ MorphsV V)
    (hdom : (decodeMorphism g).Source = (decodeMorphism f).Target) :
    ∃ G1 G2 G3 : ALGSTR_0.AddLoopStr.{u},
      encodeAddLoopStr G1 ∈ V ∧ encodeAddLoopStr G2 ∈ V ∧ encodeAddLoopStr G3 ∈ V ∧
      isMorphismOf G2 G3 (decodeMorphism g) ∧ isMorphismOf G1 G2 (decodeMorphism f) := by
  have hgs := decodeMorphism_spec hV hg
  have hfs := decodeMorphism_spec hV hf
  exact ⟨(decodeMorphism f).Source, (decodeMorphism f).Target, (decodeMorphism g).Target,
         hfs.2.1, hfs.2.2.1, hgs.2.2.1, ⟨hgs.1, hdom, rfl⟩, ⟨hfs.1, rfl, rfl⟩⟩

theorem th32 {V g f : TarskiSet.{u}} (hV : isGroupDomainLike V)
    (hg : g ∈ MorphsV V) (hf : f ∈ MorphsV V)
    (hdom : dom (decodeMorphism g) = cod (decodeMorphism f)) :
    encodeMorphism (mcomp (decodeMorphism g) (decodeMorphism f) hdom) ∈ MorphsV V := by
  have hgs := decodeMorphism_spec hV hg
  have hfs := decodeMorphism_spec hV hf
  exact (mem_MorphsV_iff hV).mpr
    ⟨(decodeMorphism f).Source, (decodeMorphism g).Target, hfs.2.1, hgs.2.2.1,
     mcomp (decodeMorphism g) (decodeMorphism f) hdom,
     ⟨mcomp_isGroupMorphism hgs.1 hfs.1 hdom, rfl, rfl⟩, rfl⟩

private theorem mcomp_mem_MorphsV {V : TarskiSet.{u}} (hV : isGroupDomainLike V)
    {G F : GroupMorphismStr.{u}} (hG : isGroupMorphism G) (hF : isGroupMorphism F)
    (hGV : encodeMorphism G ∈ MorphsV V) (hFV : encodeMorphism F ∈ MorphsV V)
    (hdom : dom G = cod F) : encodeMorphism (mcomp G F hdom) ∈ MorphsV V := by
  have hGs := decodeMorphism_spec hV hGV
  have hFs := decodeMorphism_spec hV hFV
  rw [decodeMorphism_encode hG] at hGs
  rw [decodeMorphism_encode hF] at hFs
  exact (mem_MorphsV_iff hV).mpr
    ⟨F.Source, G.Target, hFs.2.1, hGs.2.2.1, mcomp G F hdom,
     ⟨mcomp_isGroupMorphism hG hF hdom, rfl, rfl⟩, rfl⟩

/-- Domain of comp(V): composable pairs [g, f] ∈ Morphs(V) × Morphs(V) with dom g = cod f. -/
noncomputable def compVDom (V : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (MorphsV V) (MorphsV V))
    (fun p => XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.fst p)) = XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.snd p)))

/-- Mizar GRCAT_1:def 30: comp(V) : [:Morphs(V), Morphs(V):] ⇀ Morphs(V). -/
noncomputable def compV (V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (compVDom V) (fun p =>
    TARSKI.pair
      (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.snd p)))
                   (XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst p))))
      (RELAT_1.comp (XTUPLE_0.snd (XTUPLE_0.snd p)) (XTUPLE_0.snd (XTUPLE_0.fst p)))))

theorem compV_spec {V : TarskiSet.{u}} (hV : isGroupDomain V) :
    PARTFUN1.isPartFunc (compV V) (ZFMISC_1.product (MorphsV V) (MorphsV V)) (MorphsV V) ∧
    (∀ g f, g ∈ MorphsV V → f ∈ MorphsV V →
      (TARSKI.pair g f ∈ RELAT_1.dom (compV V) ↔
        FUNCT_1.apply (domV V) g = FUNCT_1.apply (codV V) f)) ∧
    (∀ G F : GroupMorphismStr.{u},
      encodeMorphism G ∈ MorphsV V → encodeMorphism F ∈ MorphsV V →
      (hdom : dom G = cod F) →
      FUNCT_1.apply (compV V) (TARSKI.pair (encodeMorphism G) (encodeMorphism F)) =
        encodeMorphism (mcomp G F hdom)) := by
  have hsp := Classical.choose_spec (FUNCT_1.sch_Lambda (compVDom V) (fun p =>
    TARSKI.pair
      (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.snd p)))
                   (XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst p))))
      (RELAT_1.comp (XTUPLE_0.snd (XTUPLE_0.snd p)) (XTUPLE_0.snd (XTUPLE_0.fst p)))))
  have hdom_iff : ∀ g f, g ∈ MorphsV V → f ∈ MorphsV V →
      (TARSKI.pair g f ∈ RELAT_1.dom (compV V) ↔
        FUNCT_1.apply (domV V) g = FUNCT_1.apply (codV V) f) := by
    intro g f hg hf
    rcases (mem_MorphsV_iff hV.1).mp hg with ⟨_, _, _, _, G, _, rfl⟩
    rcases (mem_MorphsV_iff hV.1).mp hf with ⟨_, _, _, _, F, _, rfl⟩
    rw [show RELAT_1.dom (compV V) = compVDom V from hsp.2.1, compVDom, AXIOMS.sep_iff,
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, (domV_spec hV).2 G hg, (codV_spec hV).2 F hf]
    unfold encodeMorphism
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.th87).mpr ⟨hg, hf⟩, h⟩⟩
  have hval : ∀ G F : GroupMorphismStr.{u},
      encodeMorphism G ∈ MorphsV V → encodeMorphism F ∈ MorphsV V →
      (hdom : dom G = cod F) →
      FUNCT_1.apply (compV V) (TARSKI.pair (encodeMorphism G) (encodeMorphism F)) =
        encodeMorphism (mcomp G F hdom) := by
    intro G F hG hF hdom
    have hmem : TARSKI.pair (encodeMorphism G) (encodeMorphism F) ∈ compVDom V := by
      rw [compVDom, AXIOMS.sep_iff, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      refine ⟨(ZFMISC_1.th87).mpr ⟨hG, hF⟩, ?_⟩
      unfold encodeMorphism; rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact congrArg encodeAddLoopStr hdom
    unfold compV; rw [hsp.2.2 _ hmem, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    unfold encodeMorphism mcomp
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
        XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
  have hpf : PARTFUN1.isPartFunc (compV V) (ZFMISC_1.product (MorphsV V) (MorphsV V)) (MorphsV V) := by
    refine ⟨hsp.1, fun z hz => ?_⟩
    rcases hsp.1.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ compVDom V := hsp.2.1 ▸ (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    have hpp := ((AXIOMS.sep_iff _ _ p).mp hp).1
    have hy : y = FUNCT_1.apply (compV V) p := hsp.1.2 p y _ hz ((@FUNCT_1.def2 _ p).1 (hsp.2.1.symm ▸ hp))
    rcases (ZFMISC_1.def2 _ _ p).mp hpp with ⟨g, f, hg, hf, rfl⟩
    rcases (mem_MorphsV_iff hV.1).mp hg with ⟨_, _, _, _, G, hG, rfl⟩
    rcases (mem_MorphsV_iff hV.1).mp hf with ⟨_, _, _, _, F, hF, rfl⟩
    have hdc : dom G = cod F := by
      have h1 := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h1
      unfold encodeMorphism at h1
      rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h1
      exact encodeAddLoopStr_inj h1
    refine (ZFMISC_1.th87).mpr ⟨hpp, ?_⟩
    rw [hy, hval G F hg hf hdc]
    exact mcomp_mem_MorphsV hV.1 hG.1 hF.1 hg hf hdc
  exact ⟨hpf, hdom_iff, hval⟩

-- ============================================================================
-- Section 4: Category of Groups GroupCat(UN) (Def31, Th33 - Th36, Registrations)
-- ============================================================================

/-- Mizar GRCAT_1:def 31: GroupCat(UN). -/
noncomputable def GroupCat {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) : CAT_1.CatStr.{u} :=
  let V := GroupObjects UN
  have hV := GroupObjects_isGroupDomain hUN
  { carrier := V
    carrier' := MorphsV V
    Source := domV V
    Target := codV V
    Comp := compV V
    source_fun := (domV_spec hV).1
    target_fun := (codV_spec hV).1
    hComp := (compV_spec hV).1 }

private theorem GroupCat_dom_eq {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) (f : TarskiSet.{u}) :
    CAT_1.dom (GroupCat hUN) f = FUNCT_1.apply (domV (GroupObjects UN)) f := by
  have hV := GroupObjects_isGroupDomain hUN
  have hM := MorphsV_isGroupMorphismDomain hV
  exact GRAPH_1.def1 (by show (GroupCat hUN).carrier' ≠ ∅; exact hM.2)
    (by show (GroupCat hUN).carrier ≠ ∅; exact hV.2) f

private theorem GroupCat_cod_eq {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) (f : TarskiSet.{u}) :
    CAT_1.cod (GroupCat hUN) f = FUNCT_1.apply (codV (GroupObjects UN)) f := by
  have hV := GroupObjects_isGroupDomain hUN
  have hM := MorphsV_isGroupMorphismDomain hV
  exact GRAPH_1.def2 (by show (GroupCat hUN).carrier' ≠ ∅; exact hM.2)
    (by show (GroupCat hUN).carrier ≠ ∅; exact hV.2) f

/-- Mizar GRCAT_1:33: [g, f] ∈ dom(Comp of GroupCat(UN)) ↔ dom g = cod f. -/
theorem th33 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) {f g : TarskiSet.{u}}
    (hf : f ∈ (GroupCat hUN).carrier') (hg : g ∈ (GroupCat hUN).carrier') :
    TARSKI.pair g f ∈ RELAT_1.dom (GroupCat hUN).Comp ↔
      CAT_1.dom (GroupCat hUN) g = CAT_1.cod (GroupCat hUN) f := by
  rw [GroupCat_dom_eq hUN g, GroupCat_cod_eq hUN f]
  exact (compV_spec (GroupObjects_isGroupDomain hUN)).2.1 g f hg hf

/-- Mizar GRCAT_1:34: carrier / carrier' correspondence for GroupCat(UN). -/
theorem th34 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    (GroupCat hUN).carrier = GroupObjects UN ∧
    (GroupCat hUN).carrier' = MorphsV (GroupObjects UN) :=
  ⟨rfl, rfl⟩

/-- Mizar GRCAT_1:36: dom, cod, and composition in GroupCat(UN). -/
theorem th36 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN)
    {F G : GroupMorphismStr.{u}}
    (hF : encodeMorphism F ∈ (GroupCat hUN).carrier')
    (hG : encodeMorphism G ∈ (GroupCat hUN).carrier') :
    CAT_1.dom (GroupCat hUN) (encodeMorphism F) = encodeAddLoopStr F.Source ∧
    CAT_1.cod (GroupCat hUN) (encodeMorphism F) = encodeAddLoopStr F.Target ∧
    (∀ (hdom : dom G = cod F),
      FUNCT_1.apply (GroupCat hUN).Comp (TARSKI.pair (encodeMorphism G) (encodeMorphism F)) =
        encodeMorphism (mcomp G F hdom)) :=
  ⟨(GroupCat_dom_eq hUN _).trans ((domV_spec (GroupObjects_isGroupDomain hUN)).2 F hF),
   (GroupCat_cod_eq hUN _).trans ((codV_spec (GroupObjects_isGroupDomain hUN)).2 F hF),
   fun hdom => (compV_spec (GroupObjects_isGroupDomain hUN)).2.2 G F hG hF hdom⟩

/-- Registrations: GroupCat(UN) is a Category (non-empty, non-void, Category-like, transitive, associative, reflexive, with_identities). -/
theorem GroupCat_isCategory {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    CAT_1.isCategory (GroupCat hUN) := by
  have hV := GroupObjects_isGroupDomain hUN
  have hM := MorphsV_isGroupMorphismDomain hV
  refine ⟨hV.2, hM.2, ?_, ?_, ?_, ?_, ?_⟩
  · -- Category-like: [g, f] ∈ dom Comp ↔ dom g = cod f
    intro f g hf hg; exact th33 hUN hf hg
  · -- transitive: dom(g·f) = dom f ∧ cod(g·f) = cod g
    intro f g hf hg hdc
    rcases (mem_MorphsV_iff hV.1).mp hf with ⟨_, _, _, _, F, hF, rfl⟩
    rcases (mem_MorphsV_iff hV.1).mp hg with ⟨_, _, _, _, G, hG, rfl⟩
    have hdom : dom G = cod F := by
      rw [GroupCat_dom_eq hUN, GroupCat_cod_eq hUN, (domV_spec hV).2 G hg, (codV_spec hV).2 F hf] at hdc
      exact encodeAddLoopStr_inj hdc
    have heq : CAT_1.comp (GroupCat hUN) (encodeMorphism G) (encodeMorphism F) =
               encodeMorphism (mcomp G F hdom) :=
      (compV_spec hV).2.2 G F hg hf hdom
    have hgf_mem : encodeMorphism (mcomp G F hdom) ∈ MorphsV (GroupObjects UN) :=
      mcomp_mem_MorphsV hV.1 hG.1 hF.1 hg hf hdom
    rw [heq, GroupCat_dom_eq hUN, GroupCat_cod_eq hUN, GroupCat_dom_eq hUN, GroupCat_cod_eq hUN]
    exact ⟨by rw [(domV_spec hV).2 _ hgf_mem, (domV_spec hV).2 F hf]; rfl,
           by rw [(codV_spec hV).2 _ hgf_mem, (codV_spec hV).2 G hg]; rfl⟩
  · -- associative: h · (g · f) = (h · g) · f
    intro f g h hf hg hh hgf hhg
    rcases (mem_MorphsV_iff hV.1).mp hf with ⟨_, _, _, _, F, hF, rfl⟩
    rcases (mem_MorphsV_iff hV.1).mp hg with ⟨_, _, _, _, G, hG, rfl⟩
    rcases (mem_MorphsV_iff hV.1).mp hh with ⟨_, _, _, _, H, hH, rfl⟩
    have hd2 : dom G = cod F := by
      rw [GroupCat_dom_eq hUN, GroupCat_cod_eq hUN, (domV_spec hV).2 G hg, (codV_spec hV).2 F hf] at hhg
      exact encodeAddLoopStr_inj hhg
    have hd1 : dom H = cod G := by
      rw [GroupCat_dom_eq hUN, GroupCat_cod_eq hUN, (domV_spec hV).2 H hh, (codV_spec hV).2 G hg] at hgf
      exact encodeAddLoopStr_inj hgf
    have hgf_m := mcomp_mem_MorphsV hV.1 hG.1 hF.1 hg hf hd2
    have hhg_m := mcomp_mem_MorphsV hV.1 hH.1 hG.1 hh hg hd1
    change FUNCT_1.apply (compV _) (TARSKI.pair (encodeMorphism H) (FUNCT_1.apply (compV _) (TARSKI.pair (encodeMorphism G) (encodeMorphism F)))) =
           FUNCT_1.apply (compV _) (TARSKI.pair (FUNCT_1.apply (compV _) (TARSKI.pair (encodeMorphism H) (encodeMorphism G))) (encodeMorphism F))
    rw [(compV_spec hV).2.2 G F hg hf hd2,
        (compV_spec hV).2.2 H G hh hg hd1,
        (compV_spec hV).2.2 H (mcomp G F hd2) hh hgf_m hd1,
        (compV_spec hV).2.2 (mcomp H G hd1) F hhg_m hf hd2]
    exact congrArg encodeMorphism (th21 hd1 hd2)
  · -- reflexive: Hom(a, a) ≠ ∅
    intro a ha
    have hGa := decodeGroup_spec hV.1 ha
    have hid_mem : encodeMorphism (ID hGa.1) ∈ MorphsV (GroupObjects UN) :=
      (mem_MorphsV_iff hV.1).mpr ⟨decodeGroup a, decodeGroup a,
        hGa.2.symm ▸ ha, hGa.2.symm ▸ ha, ID hGa.1, ID_isMorphismOf hGa.1, rfl⟩
    refine ne_empty_of_mem (CAT_1.mem_Hom.mpr ⟨hid_mem, ?_, ?_⟩)
    · rw [GroupCat_dom_eq hUN, (domV_spec hV).2 _ hid_mem]; exact hGa.2
    · rw [GroupCat_cod_eq hUN, (codV_spec hV).2 _ hid_mem]; exact hGa.2
  · -- with_identities
    intro a ha
    have hGa := decodeGroup_spec hV.1 ha
    let ida := ID hGa.1
    have hid_mem : encodeMorphism ida ∈ MorphsV (GroupObjects UN) :=
      (mem_MorphsV_iff hV.1).mpr ⟨decodeGroup a, decodeGroup a,
        hGa.2.symm ▸ ha, hGa.2.symm ▸ ha, ida, ID_isMorphismOf hGa.1, rfl⟩
    refine ⟨encodeMorphism ida, CAT_1.mem_Hom.mpr ⟨hid_mem,
      by rw [GroupCat_dom_eq hUN, (domV_spec hV).2 _ hid_mem]; exact hGa.2,
      by rw [GroupCat_cod_eq hUN, (codV_spec hV).2 _ hid_mem]; exact hGa.2⟩, fun _ _ => ⟨?_, ?_⟩⟩
    · intro f hf
      have hfm := (CAT_1.mem_Hom.mp hf).1
      rcases (mem_MorphsV_iff hV.1).mp hfm with ⟨_, _, _, _, F, _, rfl⟩
      have hfa : F.Source = decodeGroup a := by
        have h1 := (CAT_1.mem_Hom.mp hf).2.1
        rw [GroupCat_dom_eq hUN, (domV_spec hV).2 F hfm, ← hGa.2] at h1
        exact encodeAddLoopStr_inj h1
      change FUNCT_1.apply (compV _) (TARSKI.pair (encodeMorphism F) (encodeMorphism ida)) = encodeMorphism F
      rw [(compV_spec hV).2.2 F ida hfm hid_mem hfa]
      exact congrArg encodeMorphism (GroupMorphismStr_ext hfa.symm rfl (by
        change RELAT_1.comp (RELAT_1.id (decodeGroup a).carrier) F.Fun = F.Fun
        have hdomF : RELAT_1.dom F.Fun = (decodeGroup a).carrier := by
          rw [F.Fun_isFunctionOf.2.1 F.Target_isAddGroup.1, hfa]
        rw [← hdomF]; exact RELAT_1.th52 F.Fun_isFunctionOf.1.1.1))
    · intro f hf
      have hfm := (CAT_1.mem_Hom.mp hf).1
      rcases (mem_MorphsV_iff hV.1).mp hfm with ⟨_, _, _, _, F, _, rfl⟩
      have hfa : decodeGroup a = F.Target := by
        have h1 := (CAT_1.mem_Hom.mp hf).2.2
        rw [GroupCat_cod_eq hUN, (codV_spec hV).2 F hfm, ← hGa.2] at h1
        exact (encodeAddLoopStr_inj h1).symm
      change FUNCT_1.apply (compV _) (TARSKI.pair (encodeMorphism ida) (encodeMorphism F)) = encodeMorphism F
      rw [(compV_spec hV).2.2 ida F hid_mem hfm hfa]
      exact congrArg encodeMorphism (GroupMorphismStr_ext rfl hfa (by
        change RELAT_1.comp F.Fun (RELAT_1.id (decodeGroup a).carrier) = F.Fun
        have hFfun : FUNCT_2.isFunctionOf F.Fun F.Source.carrier (decodeGroup a).carrier := by
          rw [hfa]; exact F.Fun_isFunctionOf
        refine fn_ext (comp_isFunctionOf hFfun (id_isFunctionOf _) hGa.1.1 hGa.1.1) hFfun hGa.1.1 (fun x hx => ?_)
        rw [comp_apply_of hFfun (id_isFunctionOf _) hGa.1.1 hx,
            FUNCT_1.th18 (fn_apply_mem hFfun hGa.1.1 hx)]))

-- ============================================================================
-- Section 5: AbGroupCat(UN) and MidOpGroupCat(UN) (Def32 - Def35, Th37)
-- ============================================================================

/-- Mizar GRCAT_1:def 32: AbGroupObjects(UN) ⊆ carrier of GroupCat(UN). -/
noncomputable def AbGroupObjects (UN : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (GroupObjects UN)
    (fun G => ∃ H : ALGSTR_0.AddLoopStr.{u}, VECTSP_1.isAbGroup H ∧ G = encodeAddLoopStr H)

/-- Mizar GRCAT_1:37: Trivial-addLoopStr ∈ AbGroupObjects(UN). -/
theorem th37 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    encodeAddLoopStr ALGSTR_0.TrivialAddLoopStr ∈ AbGroupObjects UN :=
  (AXIOMS.sep_iff _ _ _).mpr ⟨th29 hUN, ALGSTR_0.TrivialAddLoopStr, TrivialAddLoopStr_isAbGroup, rfl⟩

/-- Registration: AbGroupObjects(UN) is non-empty and subset of GroupObjects(UN). -/
theorem AbGroupObjects_ne_empty {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    AbGroupObjects UN ≠ (∅ : TarskiSet.{u}) :=
  ne_empty_of_mem (th37 hUN)

theorem AbGroupObjects_subset (UN : TarskiSet.{u}) : AbGroupObjects UN ⊆ GroupObjects UN :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

/-- Mizar GRCAT_1:def 33: AbGroupCat(UN) = cat(AbGroupObjects(UN)). -/
noncomputable def AbGroupCat {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) : CAT_1.CatStr.{u} :=
  cat (GroupCat_isCategory hUN) (AbGroupObjects_ne_empty hUN) (AbGroupObjects_subset UN)

theorem AbGroupCat_isSubcategory {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    CAT_2.isSubcategory (AbGroupCat hUN) (GroupCat hUN) :=
  cat_isSubcategory (GroupCat_isCategory hUN) (AbGroupObjects_ne_empty hUN) (AbGroupObjects_subset UN)

/-- Mizar GRCAT_1:def 34: MidOpGroupObjects(UN) ⊆ carrier of AbGroupCat(UN). -/
noncomputable def MidOpGroupObjects (UN : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (AbGroupObjects UN)
    (fun G => ∃ H : ALGSTR_0.AddLoopStr.{u},
      VECTSP_1.isAbGroup H ∧ MIDSP_2.isMidpointOperator H ∧ G = encodeAddLoopStr H)

/-- Registration: MidOpGroupObjects(UN) is non-empty. -/
theorem MidOpGroupObjects_ne_empty {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    MidOpGroupObjects UN ≠ (∅ : TarskiSet.{u}) :=
  ne_empty_of_mem ((AXIOMS.sep_iff _ _ _).mpr
    ⟨th37 hUN, ALGSTR_0.TrivialAddLoopStr, TrivialAddLoopStr_isAbGroup,
     TrivialAddLoopStr_isMidpointOperator, rfl⟩)

theorem MidOpGroupObjects_subset (UN : TarskiSet.{u}) : MidOpGroupObjects UN ⊆ AbGroupObjects UN :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

/-- Mizar GRCAT_1:def 35: MidOpGroupCat(UN) = cat(MidOpGroupObjects(UN)). -/
noncomputable def MidOpGroupCat {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) : CAT_1.CatStr.{u} :=
  cat (AbGroupCat_isSubcategory hUN).1
      (MidOpGroupObjects_ne_empty hUN) (MidOpGroupObjects_subset UN)

theorem MidOpGroupCat_isSubcategory {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    CAT_2.isSubcategory (MidOpGroupCat hUN) (AbGroupCat hUN) :=
  cat_isSubcategory
    (AbGroupCat_isSubcategory hUN).1
    (MidOpGroupObjects_ne_empty hUN) (MidOpGroupObjects_subset UN)

-- ============================================================================
-- Section 6: Trailing Theorem (WAYBEL29:1 in grcat_1.miz)
-- ============================================================================

/-- Mizar GRCAT_1 (WAYBEL29:1): for S, T non-empty and f : S → T one-to-one onto,
    f * f⁻¹ = id T ∧ f⁻¹ * f = id S ∧ f⁻¹ is one-to-one onto. -/
theorem th_waybel29_1 {S T f : TarskiSet.{u}}
    (_hSne : S ≠ (∅ : TarskiSet.{u})) (hTne : T ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S T)
    (hinj : FUNCT_1.isOneToOne f) (honto : RELAT_1.rng f = T) :
    RELAT_1.comp (RELAT_1.converse f) f = RELAT_1.id T ∧
    RELAT_1.comp f (RELAT_1.converse f) = RELAT_1.id S ∧
    FUNCT_2.isFunctionOf (RELAT_1.converse f) T S ∧
    FUNCT_1.isOneToOne (RELAT_1.converse f) ∧
    RELAT_1.rng (RELAT_1.converse f) = S := by
  have hdom : RELAT_1.dom f = S := hf.2.1 hTne
  have hinv_fn : FUNCT_1.isFunction (RELAT_1.converse f) := FUNCT_1.inv_isFunction hf.1.1 hinj
  have hinv_dom : RELAT_1.dom (RELAT_1.converse f) = T := by
    rw [← (@RELAT_1.th20 f).1, honto]
  have hinv_rng : RELAT_1.rng (RELAT_1.converse f) = S := by
    rw [← (@RELAT_1.th20 f).2, hdom]
  have hinv_of : FUNCT_2.isFunctionOf (RELAT_1.converse f) T S :=
    FUNCT_2.functionOf_of hinv_fn hinv_dom (by rw [hinv_rng])
  have hinv_inj : FUNCT_1.isOneToOne (RELAT_1.converse f) := FUNCT_1.th40 hf.1.1 hinj
  have h1 : RELAT_1.comp (RELAT_1.converse f) f = RELAT_1.id T := by
    rw [← honto]; exact (FUNCT_1.th39 hf.1.1 hinj).2
  have h2 : RELAT_1.comp f (RELAT_1.converse f) = RELAT_1.id S := by
    rw [← hdom]; exact (FUNCT_1.th39 hf.1.1 hinj).1
  exact ⟨h1, h2, hinv_of, hinv_inj, hinv_rng⟩

end GRCAT_1

end
