/-
Copyright (c) 1994-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/cat_5.miz.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.GRFUNC_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.MCART_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.DOMAIN_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.GRAPH_1
public import MizarCCL.CAT_1
public import MizarCCL.CAT_2
public import MizarCCL.NATTRA_1

@[expose] public section

universe u

namespace CAT_5

attribute [local instance] Classical.propDecidable

open TarskiSet CAT_1
open scoped XBOOLE_0

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩)

private theorem dom_eq_apply {C : CatStr.{u}} (hC : isCategory C) (f : TarskiSet.{u}) :
    dom C f = FUNCT_1.apply C.Source f :=
  GRAPH_1.def1 hC.2.1 hC.1 f

private theorem cod_eq_apply {C : CatStr.{u}} (hC : isCategory C) (f : TarskiSet.{u}) :
    cod C f = FUNCT_1.apply C.Target f :=
  GRAPH_1.def2 hC.2.1 hC.1 f

private theorem restrict_isFunction {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunction (RELAT_1.restrict f X) :=
  ⟨fun z hz => hf.1 z (RELAT_1.th59 z hz),
   fun x y1 y2 h1 h2 => hf.2 x y1 y2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩

private theorem restrict_apply_eq {f X x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) (hxX : x ∈ X) :
    FUNCT_1.apply (RELAT_1.restrict f X) x = FUNCT_1.apply f x := by
  have hr := restrict_isFunction (X := X) hf
  have hdom : x ∈ RELAT_1.dom (RELAT_1.restrict f X) :=
    (RELAT_1.th57).mpr ⟨hxX, hx⟩
  exact (hf.2 x _ _ (FUNCT_1.def2.1 hx) (RELAT_1.th59 _ (FUNCT_1.def2.1 hdom))).symm

/-- Extensionality of CatStr. -/
theorem catStr_eq {C D : CatStr.{u}} (h1 : C.carrier = D.carrier) (h2 : C.carrier' = D.carrier')
    (h3 : C.Source = D.Source) (h4 : C.Target = D.Target) (h5 : C.Comp = D.Comp) : C = D := by
  cases C with | mk g1 c1 hc1 =>
  cases g1 with | mk ts1 s1' t1' hs1' ht1' =>
  cases ts1 with | mk o1 =>
  cases D with | mk g2 c2 hc2 =>
  cases g2 with | mk ts2 s2' t2' hs2' ht2' =>
  cases ts2 with | mk o2 =>
  cases o1; cases o2
  simp only at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3; subst h4; subst h5
  rfl

/-- Build a CatStr from its five components. -/
def mkCat (O M S T K : TarskiSet.{u})
    (hS : FUNCT_2.isFunctionOf S M O) (hT : FUNCT_2.isFunctionOf T M O)
    (hK : PARTFUN1.isPartFunc K (ZFMISC_1.product M M) M) : CatStr.{u} where
  carrier := O
  carrier' := M
  Source := S
  Target := T
  source_fun := hS
  target_fun := hT
  Comp := K
  hComp := hK

/-- Mizar CAT_5:1: a CatStr with the same components as a category is a category. -/
theorem th1 {C D : CatStr.{u}} (hC : isCategory C) (h : C = D) :
    isCategoryLike D ∧ isTransitive D ∧ isAssociative D ∧ isReflexive D ∧ withIdentities D := by
  subst h
  exact ⟨hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩

/-- Mizar CAT_5 lemma Lm1. -/
theorem lm1 {C D : CatStr.{u}} (_hC : isCategory C) (_hD : isCategory D) (h : C = D)
    {c d : TarskiSet.{u}} (_hc : c ∈ C.carrier) (_hd : d ∈ D.carrier) (hcd : c = d) :
    idM C c = idM D d := by
  subst h; subst hcd; rfl

/-- Mizar CAT_5:def 1: C is with_triple-like_morphisms. -/
def withTripleLikeMorphisms (C : CatStr.{u}) : Prop :=
  ∀ f, f ∈ C.carrier' → ∃ x, f = TARSKI.pair (TARSKI.pair (dom C f) (cod C f)) x

/-- Registration: 1Cat(0, [[0,0], 1]) is a strict category with triple-like morphisms. -/
theorem tripleLike_category_exists :
    ∃ C : CatStr.{u}, isCategory C ∧ withTripleLikeMorphisms C := by
  let m := TARSKI.pair (TARSKI.pair (∅ : TarskiSet.{u}) ∅) (∅ : TarskiSet.{u})
  refine ⟨oneCat ∅ m, oneCat_isCategory ∅ m, ?_⟩
  intro f hf
  have hfm : f = m := (TARSKI.def1 m f).mp hf
  have hne := oneCat_nonempty (∅ : TarskiSet.{u}) m
  have hdom : dom (oneCat ∅ m) f = ∅ :=
    oneCat_trivial _ _ _ _ (dom_mem hne hf) ((TARSKI.def1 _ _).mpr rfl)
  have hcod : cod (oneCat ∅ m) f = ∅ :=
    oneCat_trivial _ _ _ _ (cod_mem hne hf) ((TARSKI.def1 _ _).mpr rfl)
  exact ⟨∅, by rw [hdom, hcod]; exact hfm⟩

/-- Mizar CAT_5:2. -/
theorem th2 {C : CatStr.{u}} (_hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    (_hCnv : ¬ STRUCT_0.isVoid C.toTwoSorted) (ht : withTripleLikeMorphisms C)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    dom C f = MCART_1.fst11 f ∧ cod C f = MCART_1.fst12 f ∧
      f = TARSKI.pair (TARSKI.pair (dom C f) (cod C f)) (XTUPLE_0.snd f) := by
  obtain ⟨x, hx⟩ := ht f hf
  have h11 : MCART_1.fst11 f = dom C f :=
    (congrArg MCART_1.fst11 hx).trans (MCART_1.th85 (dom C f) (cod C f) x (dom C f) (cod C f) x).1
  have h12 : MCART_1.fst12 f = cod C f :=
    (congrArg MCART_1.fst12 hx).trans (MCART_1.th85 (dom C f) (cod C f) x (dom C f) (cod C f) x).2.1
  have h2 : XTUPLE_0.snd f = x :=
    (congrArg XTUPLE_0.snd hx).trans (XTUPLE_0.snd_pair _ _)
  refine ⟨h11.symm, h12.symm, ?_⟩
  rw [h2]; exact hx

/-- Redefinition: for a triple-like CatStr, f'11 is an object of C. -/
theorem redef_fst11_object {C : CatStr.{u}} (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    (hCnv : ¬ STRUCT_0.isVoid C.toTwoSorted) (ht : withTripleLikeMorphisms C)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') : MCART_1.fst11 f ∈ C.carrier := by
  rw [← (th2 hCne hCnv ht hf).1]
  exact dom_mem hCne hf

/-- Redefinition: for a triple-like CatStr, f'12 is an object of C. -/
theorem redef_fst12_object {C : CatStr.{u}} (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    (hCnv : ¬ STRUCT_0.isVoid C.toTwoSorted) (ht : withTripleLikeMorphisms C)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') : MCART_1.fst12 f ∈ C.carrier := by
  rw [← (th2 hCne hCnv ht hf).2.1]
  exact cod_mem hCne hf

-- ============================================================================
-- Scheme CatEx
-- ============================================================================

/-- The set of triples [[a, b], f] with a, b in A, f in B and P[a, b, f]. -/
noncomputable def tripleSet (A B : TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (ZFMISC_1.product A A) B)
    (fun x => ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
      x = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f))

theorem mem_tripleSet {A B : TarskiSet.{u}}
    {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ tripleSet A B P ↔ ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
      x = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f := by
  have h := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product (ZFMISC_1.product A A) B)
    (fun x => ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
      x = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f)) x
  constructor
  · intro hx; exact (h.mp hx).2
  · intro ⟨a, b, f, ha, hb, hf, hx, hP⟩
    refine h.mpr ⟨?_, ⟨a, b, f, ha, hb, hf, hx, hP⟩⟩
    rw [hx]
    exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, hf⟩

theorem triple_fst11 {a b f : TarskiSet.{u}} :
    MCART_1.fst11 (TARSKI.pair (TARSKI.pair a b) f) = a :=
  (MCART_1.th85 a b f a b a).1

theorem triple_fst12 {a b f : TarskiSet.{u}} :
    MCART_1.fst12 (TARSKI.pair (TARSKI.pair a b) f) = b :=
  (MCART_1.th85 a b f a b a).2.1

theorem triple_snd {a b f : TarskiSet.{u}} :
    XTUPLE_0.snd (TARSKI.pair (TARSKI.pair a b) f) = f :=
  XTUPLE_0.snd_pair _ _

/-- Components of a triple in tripleSet. -/
theorem tripleSet_components {A B : TarskiSet.{u}}
    {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop} {x : TarskiSet.{u}}
    (hx : x ∈ tripleSet A B P) :
    MCART_1.fst11 x ∈ A ∧ MCART_1.fst12 x ∈ A ∧ XTUPLE_0.snd x ∈ B ∧
      x = TARSKI.pair (TARSKI.pair (MCART_1.fst11 x) (MCART_1.fst12 x)) (XTUPLE_0.snd x) ∧
      P (MCART_1.fst11 x) (MCART_1.fst12 x) (XTUPLE_0.snd x) := by
  obtain ⟨a, b, f, ha, hb, hf, rfl, hP⟩ := mem_tripleSet.mp hx
  rw [triple_fst11, triple_fst12, triple_snd]
  exact ⟨ha, hb, hf, rfl, hP⟩

/-- Mizar CAT_5 scheme CatEx. -/
theorem sch_CatEx (A B : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (_hB : B ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A → f ∈ B → g ∈ B →
      P a b f → P b c g → F g f ∈ B ∧ P a c (F g f))
    (h2 : ∀ a, a ∈ A → ∃ f, f ∈ B ∧ P a a f ∧
      ∀ b g, b ∈ A → g ∈ B → (P a b g → F g f = g) ∧ (P b a g → F f g = g))
    (h3 : ∀ a b c d f g h, a ∈ A → b ∈ A → c ∈ A → d ∈ A → f ∈ B → g ∈ B → h ∈ B →
      P a b f → P b c g → P c d h → F h (F g f) = F (F h g) f) :
    ∃ C : CatStr.{u}, isCategory C ∧ withTripleLikeMorphisms C ∧ C.carrier = A ∧
      (∀ a b f, a ∈ A → b ∈ A → f ∈ B → P a b f →
        TARSKI.pair (TARSKI.pair a b) f ∈ C.carrier') ∧
      (∀ m, m ∈ C.carrier' → ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
        m = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f) ∧
      (∀ m1 m2 a1 a2 a3 f1 f2, m1 ∈ C.carrier' → m2 ∈ C.carrier' →
        a1 ∈ A → a2 ∈ A → a3 ∈ A → f1 ∈ B → f2 ∈ B →
        m1 = TARSKI.pair (TARSKI.pair a1 a2) f1 →
        m2 = TARSKI.pair (TARSKI.pair a2 a3) f2 →
        comp C m2 m1 = TARSKI.pair (TARSKI.pair a1 a3) (F f2 f1)) := by
  let M := tripleSet A B P
  have hMmem : ∀ x, x ∈ M ↔ ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
      x = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f := fun _ => mem_tripleSet
  obtain ⟨a0, ha0⟩ := exists_mem_of_ne_empty hA
  obtain ⟨f0, hf0, hPf0, _⟩ := h2 a0 ha0
  have hMne : M ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hm : TARSKI.pair (TARSKI.pair a0 a0) f0 ∈ M :=
      (hMmem _).mpr ⟨a0, a0, f0, ha0, ha0, hf0, rfl, hPf0⟩
    rw [h] at hm
    exact not_mem_empty _ hm
  obtain ⟨DM, hDM, hDMapp⟩ := FUNCT_2.sch_Lambda1 M A (fun m => MCART_1.fst11 m)
    (fun m hm => (tripleSet_components hm).1)
  obtain ⟨CM, hCM, hCMapp⟩ := FUNCT_2.sch_Lambda1 M A (fun m => MCART_1.fst12 m)
    (fun m hm => (tripleSet_components hm).2.1)
  let FF : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun x y =>
    TARSKI.pair (TARSKI.pair (MCART_1.fst11 y) (MCART_1.fst12 x))
      (F (XTUPLE_0.snd x) (XTUPLE_0.snd y))
  let PP : TarskiSet.{u} → TarskiSet.{u} → Prop := fun x y => MCART_1.fst11 x = MCART_1.fst12 y
  have hFF : ∀ x y, x ∈ M → y ∈ M → PP x y → FF x y ∈ M := by
    intro x y hx hy hP
    have cx := tripleSet_components hx
    have cy := tripleSet_components hy
    have hxy : MCART_1.fst12 y = MCART_1.fst11 x := hP.symm
    have hcl := h1 (MCART_1.fst11 y) (MCART_1.fst12 y) (MCART_1.fst12 x)
      (XTUPLE_0.snd y) (XTUPLE_0.snd x) cy.1 cy.2.1 cx.2.1 cy.2.2.1 cx.2.2.1
      cy.2.2.2.2 (by rw [hxy]; exact cx.2.2.2.2)
    refine (hMmem _).mpr ⟨MCART_1.fst11 y, MCART_1.fst12 x,
      F (XTUPLE_0.snd x) (XTUPLE_0.snd y), cy.1, cx.2.1, hcl.1, rfl, ?_⟩
    exact hcl.2
  obtain ⟨CC, hCC, hCCdom, hCCapp⟩ := BINOP_1.sch_PartLambda2 M M M FF PP hFF
  let C : CatStr.{u} := mkCat A M DM CM CC hDM hCM hCC
  have hCne : ¬ STRUCT_0.isEmpty C.toOneSorted := hA
  have hCnv : ¬ STRUCT_0.isVoid C.toTwoSorted := hMne
  have hdomC : ∀ m, m ∈ M → dom C m = MCART_1.fst11 m := by
    intro m hm
    rw [dom, GRAPH_1.def1 hCnv hCne]
    exact hDMapp m hm
  have hcodC : ∀ m, m ∈ M → cod C m = MCART_1.fst12 m := by
    intro m hm
    rw [cod, GRAPH_1.def2 hCnv hCne]
    exact hCMapp m hm
  have hcompdom : ∀ x y, TARSKI.pair x y ∈ RELAT_1.dom CC ↔
      x ∈ M ∧ y ∈ M ∧ MCART_1.fst11 x = MCART_1.fst12 y := hCCdom
  have hlike : isCategoryLike C := by
    intro f g hf hg
    show TARSKI.pair g f ∈ RELAT_1.dom CC ↔ dom C g = cod C f
    rw [hcompdom, hdomC g hg, hcodC f hf]
    exact ⟨fun h => h.2.2, fun h => ⟨hg, hf, h⟩⟩
  have hcompval : ∀ g f, g ∈ M → f ∈ M → MCART_1.fst11 g = MCART_1.fst12 f →
      comp C g f = TARSKI.pair (TARSKI.pair (MCART_1.fst11 f) (MCART_1.fst12 g))
        (F (XTUPLE_0.snd g) (XTUPLE_0.snd f)) := by
    intro g f hg hf hgf
    have hd : TARSKI.pair g f ∈ RELAT_1.dom CC := (hcompdom g f).mpr ⟨hg, hf, hgf⟩
    exact hCCapp g f hd
  have htrans : isTransitive C := by
    intro f g hf hg hdgf
    have hgf : MCART_1.fst11 g = MCART_1.fst12 f := by
      rw [← hdomC g hg, ← hcodC f hf]; exact hdgf
    have hd : TARSKI.pair g f ∈ RELAT_1.dom CC := (hcompdom g f).mpr ⟨hg, hf, hgf⟩
    have hmem : comp C g f ∈ M := comp_mem hd
    rw [hdomC _ hmem, hcodC _ hmem, hcompval g f hg hf hgf, triple_fst11, triple_fst12,
      hdomC f hf, hcodC g hg]
    exact ⟨rfl, rfl⟩
  have hassoc : isAssociative C := by
    intro f g h hf hg hh hhg hgf
    have cg := tripleSet_components hg
    have cf := tripleSet_components hf
    have ch := tripleSet_components hh
    have e1 : MCART_1.fst11 g = MCART_1.fst12 f := by
      rw [← hdomC g hg, ← hcodC f hf]; exact hgf
    have e2 : MCART_1.fst11 h = MCART_1.fst12 g := by
      rw [← hdomC h hh, ← hcodC g hg]; exact hhg
    have hgfmem : comp C g f ∈ M :=
      comp_mem ((hcompdom g f).mpr ⟨hg, hf, e1⟩)
    have hhgmem : comp C h g ∈ M :=
      comp_mem ((hcompdom h g).mpr ⟨hh, hg, e2⟩)
    have vgf := hcompval g f hg hf e1
    have vhg := hcompval h g hh hg e2
    have dgf : MCART_1.fst12 (comp C g f) = MCART_1.fst12 g := by rw [vgf, triple_fst12]
    have dhg : MCART_1.fst11 (comp C h g) = MCART_1.fst11 g := by rw [vhg, triple_fst11]
    have sgf : XTUPLE_0.snd (comp C g f) = F (XTUPLE_0.snd g) (XTUPLE_0.snd f) := by
      rw [vgf, triple_snd]
    have shg : XTUPLE_0.snd (comp C h g) = F (XTUPLE_0.snd h) (XTUPLE_0.snd g) := by
      rw [vhg, triple_snd]
    have dgf11 : MCART_1.fst11 (comp C g f) = MCART_1.fst11 f := by rw [vgf, triple_fst11]
    have dhg12 : MCART_1.fst12 (comp C h g) = MCART_1.fst12 h := by rw [vhg, triple_fst12]
    have c1 : MCART_1.fst11 h = MCART_1.fst12 (comp C g f) := by rw [dgf]; exact e2
    have c2 : MCART_1.fst11 (comp C h g) = MCART_1.fst12 f := by rw [dhg]; exact e1
    rw [hcompval h (comp C g f) hh hgfmem c1, hcompval (comp C h g) f hhgmem hf c2]
    rw [dgf11, dhg12, sgf, shg]
    exact congrArg (fun z => TARSKI.pair (TARSKI.pair (MCART_1.fst11 f) (MCART_1.fst12 h)) z)
      (h3 _ _ _ _ _ _ _ cf.1 cf.2.1 cg.2.1 ch.2.1 cf.2.2.1 cg.2.2.1 ch.2.2.1
      cf.2.2.2.2 (by rw [← e1]; exact cg.2.2.2.2) (by rw [← e2]; exact ch.2.2.2.2))
  have hid : ∀ a, a ∈ A → ∃ i, i ∈ M ∧ MCART_1.fst11 i = a ∧ MCART_1.fst12 i = a ∧
      ∀ b g, b ∈ A → g ∈ B →
        (P a b g → F g (XTUPLE_0.snd i) = g) ∧ (P b a g → F (XTUPLE_0.snd i) g = g) := by
    intro a ha
    obtain ⟨f, hf, hPf, hunit⟩ := h2 a ha
    refine ⟨TARSKI.pair (TARSKI.pair a a) f, (hMmem _).mpr ⟨a, a, f, ha, ha, hf, rfl, hPf⟩,
      triple_fst11, triple_fst12, ?_⟩
    intro b g hb hg
    rw [triple_snd]
    exact hunit b g hb hg
  have hrefl : isReflexive C := by
    intro b hb
    obtain ⟨i, hi, hi1, hi2, _⟩ := hid b hb
    have hmem : i ∈ Hom C b b :=
      mem_Hom.mpr ⟨hi, (hdomC i hi).trans hi1, (hcodC i hi).trans hi2⟩
    intro he
    rw [he] at hmem
    exact not_mem_empty _ hmem
  have hids : withIdentities C := by
    intro a ha
    obtain ⟨i, hi, hi1, hi2, hunit⟩ := hid a ha
    refine ⟨i, mem_Hom.mpr ⟨hi, (hdomC i hi).trans hi1, (hcodC i hi).trans hi2⟩, ?_⟩
    intro b _
    constructor
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hdg : dom C g = a := (mem_Hom.mp hg).2.1
      have cg := tripleSet_components hgM
      have hg1 : MCART_1.fst11 g = a := (hdomC g hgM).symm.trans hdg
      have hgi : MCART_1.fst11 g = MCART_1.fst12 i := by rw [hg1, hi2]
      rw [hcompval g i hgM hi hgi]
      have hunit' := (hunit (MCART_1.fst12 g) (XTUPLE_0.snd g) cg.2.1 cg.2.2.1).1
        (by rw [← hg1]; exact cg.2.2.2.2)
      rw [hunit', hi1, ← hg1]
      exact cg.2.2.2.1.symm
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hcg : cod C g = a := (mem_Hom.mp hg).2.2
      have cg := tripleSet_components hgM
      have hg2 : MCART_1.fst12 g = a := (hcodC g hgM).symm.trans hcg
      have hig : MCART_1.fst11 i = MCART_1.fst12 g := by rw [hg2, hi1]
      rw [hcompval i g hi hgM hig]
      have hunit' := (hunit (MCART_1.fst11 g) (XTUPLE_0.snd g) cg.1 cg.2.2.1).2
        (by rw [← hg2]; exact cg.2.2.2.2)
      rw [hunit', hi2, ← hg2]
      exact cg.2.2.2.1.symm
  have hcat : isCategory C := ⟨hCne, hCnv, hlike, htrans, hassoc, hrefl, hids⟩
  have htriple : withTripleLikeMorphisms C := by
    intro f hf
    have cf := tripleSet_components hf
    refine ⟨XTUPLE_0.snd f, ?_⟩
    rw [hdomC f hf, hcodC f hf]
    exact cf.2.2.2.1
  refine ⟨C, hcat, htriple, rfl, ?_, ?_, ?_⟩
  · intro a b f ha hb hf hP
    exact (hMmem _).mpr ⟨a, b, f, ha, hb, hf, rfl, hP⟩
  · intro m hm
    exact (hMmem _).mp hm
  · intro m1 m2 a1 a2 a3 f1 f2 hm1 hm2 _ _ _ _ _ hm1e hm2e
    have e1 : MCART_1.fst11 m1 = a1 := (congrArg MCART_1.fst11 hm1e).trans triple_fst11
    have e2 : MCART_1.fst12 m1 = a2 := (congrArg MCART_1.fst12 hm1e).trans triple_fst12
    have e3 : MCART_1.fst11 m2 = a2 := (congrArg MCART_1.fst11 hm2e).trans triple_fst11
    have e4 : MCART_1.fst12 m2 = a3 := (congrArg MCART_1.fst12 hm2e).trans triple_fst12
    have s1 : XTUPLE_0.snd m1 = f1 := (congrArg XTUPLE_0.snd hm1e).trans triple_snd
    have s2 : XTUPLE_0.snd m2 = f2 := (congrArg XTUPLE_0.snd hm2e).trans triple_snd
    rw [hcompval m2 m1 hm2 hm1 (by rw [e3, e2]), e1, e4, s1, s2]

/-- For a category with triple-like morphisms, dom and cod are the projections. -/
theorem triple_dom_cod {C : CatStr.{u}} (hC : isCategory C) (ht : withTripleLikeMorphisms C)
    {m : TarskiSet.{u}} (hm : m ∈ C.carrier') :
    dom C m = MCART_1.fst11 m ∧ cod C m = MCART_1.fst12 m :=
  ⟨(th2 hC.1 hC.2.1 ht hm).1, (th2 hC.1 hC.2.1 ht hm).2.1⟩

private theorem dom_comp_pair {C : CatStr.{u}} {p : TarskiSet.{u}}
    (hp : p ∈ RELAT_1.dom C.Comp) :
    ∃ g f, p = TARSKI.pair g f ∧ g ∈ C.carrier' ∧ f ∈ C.carrier' := by
  obtain ⟨y, hpy⟩ := (RELAT_1.dom_iff C.Comp p).mp hp
  have hsub : C.Comp ⊆ ZFMISC_1.product (ZFMISC_1.product C.carrier' C.carrier') C.carrier' :=
    C.hComp.2
  obtain ⟨q, _, hq, _, hpq⟩ := (ZFMISC_1.def2 _ _ _).mp (hsub _ hpy)
  obtain ⟨g, f, hg, hf, hqf⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  exact ⟨g, f, (XTUPLE_0.th1 hpq).1.trans hqf, hg, hf⟩

/-- Mizar CAT_5 scheme CatUniq. -/
theorem sch_CatUniq (A B : TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {C1 C2 : CatStr.{u}}
    (hC1 : isCategory C1) (ht1 : withTripleLikeMorphisms C1)
    (hC2 : isCategory C2) (ht2 : withTripleLikeMorphisms C2)
    (hc1 : C1.carrier = A)
    (hin1 : ∀ a b f, a ∈ A → b ∈ A → f ∈ B → P a b f →
      TARSKI.pair (TARSKI.pair a b) f ∈ C1.carrier')
    (hout1 : ∀ m, m ∈ C1.carrier' → ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
      m = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f)
    (hcomp1 : ∀ m1 m2 a1 a2 a3 f1 f2, m1 ∈ C1.carrier' → m2 ∈ C1.carrier' →
      a1 ∈ A → a2 ∈ A → a3 ∈ A → f1 ∈ B → f2 ∈ B →
      m1 = TARSKI.pair (TARSKI.pair a1 a2) f1 →
      m2 = TARSKI.pair (TARSKI.pair a2 a3) f2 →
      comp C1 m2 m1 = TARSKI.pair (TARSKI.pair a1 a3) (F f2 f1))
    (hc2 : C2.carrier = A)
    (hin2 : ∀ a b f, a ∈ A → b ∈ A → f ∈ B → P a b f →
      TARSKI.pair (TARSKI.pair a b) f ∈ C2.carrier')
    (hout2 : ∀ m, m ∈ C2.carrier' → ∃ a b f, a ∈ A ∧ b ∈ A ∧ f ∈ B ∧
      m = TARSKI.pair (TARSKI.pair a b) f ∧ P a b f)
    (hcomp2 : ∀ m1 m2 a1 a2 a3 f1 f2, m1 ∈ C2.carrier' → m2 ∈ C2.carrier' →
      a1 ∈ A → a2 ∈ A → a3 ∈ A → f1 ∈ B → f2 ∈ B →
      m1 = TARSKI.pair (TARSKI.pair a1 a2) f1 →
      m2 = TARSKI.pair (TARSKI.pair a2 a3) f2 →
      comp C2 m2 m1 = TARSKI.pair (TARSKI.pair a1 a3) (F f2 f1))
    (_h2 : ∀ a, a ∈ A → ∃ f, f ∈ B ∧ P a a f ∧
      ∀ b g, b ∈ A → g ∈ B → (P a b g → F g f = g) ∧ (P b a g → F f g = g)) :
    C1 = C2 := by
  have hM : C1.carrier' = C2.carrier' := by
    apply TARSKI.extensionality
    intro m
    constructor
    · intro hm
      obtain ⟨a, b, f, ha, hb, hf, he, hP⟩ := hout1 m hm
      rw [he]
      exact hin2 a b f ha hb hf hP
    · intro hm
      obtain ⟨a, b, f, ha, hb, hf, he, hP⟩ := hout2 m hm
      rw [he]
      exact hin1 a b f ha hb hf hP
  have hcar : C1.carrier = C2.carrier := hc1.trans hc2.symm
  have hS : C1.Source = C2.Source := by
    apply FUNCT_1.th2 C1.source_fun.1.1 C2.source_fun.1.1
    · rw [C1.source_fun.2.1 hC1.1, C2.source_fun.2.1 hC2.1, hM]
    · intro m hm
      rw [C1.source_fun.2.1 hC1.1] at hm
      have hm2 : m ∈ C2.carrier' := hM ▸ hm
      rw [← dom_eq_apply hC1, ← dom_eq_apply hC2, (triple_dom_cod hC1 ht1 hm).1,
        (triple_dom_cod hC2 ht2 hm2).1]
  have hT : C1.Target = C2.Target := by
    apply FUNCT_1.th2 C1.target_fun.1.1 C2.target_fun.1.1
    · rw [C1.target_fun.2.1 hC1.1, C2.target_fun.2.1 hC2.1, hM]
    · intro m hm
      rw [C1.target_fun.2.1 hC1.1] at hm
      have hm2 : m ∈ C2.carrier' := hM ▸ hm
      rw [← cod_eq_apply hC1, ← cod_eq_apply hC2, (triple_dom_cod hC1 ht1 hm).2,
        (triple_dom_cod hC2 ht2 hm2).2]
  have hval : ∀ g f, g ∈ C1.carrier' → f ∈ C1.carrier' → dom C1 g = cod C1 f →
      comp C1 g f = comp C2 g f := by
    intro g f hg hf hdg
    obtain ⟨a1, a2, f1, ha1, ha2, hf1, he1, _⟩ := hout1 f hf
    obtain ⟨b1, b2, f2, hb1, hb2, hf2, he2, _⟩ := hout1 g hg
    have hg2 : g ∈ C2.carrier' := hM ▸ hg
    have hf2' : f ∈ C2.carrier' := hM ▸ hf
    have ea1 : MCART_1.fst11 f = a1 := (congrArg MCART_1.fst11 he1).trans triple_fst11
    have ea2 : MCART_1.fst12 f = a2 := (congrArg MCART_1.fst12 he1).trans triple_fst12
    have eb1 : MCART_1.fst11 g = b1 := (congrArg MCART_1.fst11 he2).trans triple_fst11
    have eb2 : MCART_1.fst12 g = b2 := (congrArg MCART_1.fst12 he2).trans triple_fst12
    have hmid : b1 = a2 := by
      rw [← eb1, ← ea2, ← (triple_dom_cod hC1 ht1 hg).1, ← (triple_dom_cod hC1 ht1 hf).2]
      exact hdg
    have he2' : g = TARSKI.pair (TARSKI.pair a2 b2) f2 := by rw [← hmid]; exact he2
    rw [hcomp1 f g a1 a2 b2 f1 f2 hf hg ha1 ha2 (hb2) hf1 hf2 he1 he2',
      hcomp2 f g a1 a2 b2 f1 f2 hf2' hg2 ha1 ha2 (hb2) hf1 hf2 he1 he2']
  have hK : C1.Comp = C2.Comp := by
    apply FUNCT_1.th2 C1.hComp.1 C2.hComp.1
    · apply TARSKI.extensionality
      intro p
      constructor
      · intro hp
        obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
        have hdg : dom C1 g = cod C1 f := (hC1.2.2.1 f g hf hg).mp hp
        have hg2 : g ∈ C2.carrier' := hM ▸ hg
        have hf2 : f ∈ C2.carrier' := hM ▸ hf
        refine (hC2.2.2.1 f g hf2 hg2).mpr ?_
        rw [(triple_dom_cod hC2 ht2 hg2).1, (triple_dom_cod hC2 ht2 hf2).2,
          ← (triple_dom_cod hC1 ht1 hg).1, ← (triple_dom_cod hC1 ht1 hf).2]
        exact hdg
      · intro hp
        obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
        have hdg : dom C2 g = cod C2 f := (hC2.2.2.1 f g hf hg).mp hp
        have hg1 : g ∈ C1.carrier' := hM ▸ hg
        have hf1 : f ∈ C1.carrier' := hM ▸ hf
        refine (hC1.2.2.1 f g hf1 hg1).mpr ?_
        rw [(triple_dom_cod hC1 ht1 hg1).1, (triple_dom_cod hC1 ht1 hf1).2,
          ← (triple_dom_cod hC2 ht2 hg).1, ← (triple_dom_cod hC2 ht2 hf).2]
        exact hdg
    · intro p hp
      obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
      have hdg : dom C1 g = cod C1 f := (hC1.2.2.1 f g hf hg).mp hp
      exact hval g f hg hf hdg
  exact catStr_eq hcar hM hS hT hK

/-- Mizar CAT_5 scheme FunctorEx. -/
theorem sch_FunctorEx (A B : CatStr.{u}) (hA : isCategory A) (_hB : isCategory B)
    (O : TarskiSet.{u} → TarskiSet.{u}) (hO : ∀ x, O x ∈ B.carrier)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ f, f ∈ A.carrier' → F f ∈ B.carrier' ∧
      ∀ g, g ∈ B.carrier' → g = F f →
        dom B g = O (dom A f) ∧ cod B g = O (cod A f))
    (h2 : ∀ a, a ∈ A.carrier → F (idM A a) = idM B (O a))
    (h3 : ∀ f1 f2 g1 g2, f1 ∈ A.carrier' → f2 ∈ A.carrier' → g1 ∈ B.carrier' → g2 ∈ B.carrier' →
      g1 = F f1 → g2 = F f2 → dom A f2 = cod A f1 →
      F (comp A f2 f1) = comp B g2 g1) :
    ∃ G, isFunctor A B G ∧ ∀ f, f ∈ A.carrier' → FUNCT_1.apply G f = F f := by
  obtain ⟨G, hG, hGdom, hGapp⟩ := FUNCT_1.sch_Lambda A.carrier' F
  have hrng : RELAT_1.rng G ⊆ B.carrier' := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (FUNCT_1.def3 hG.2).mp hx
    rw [hxy, hGapp y (hGdom ▸ hy)]
    exact (h1 y (hGdom ▸ hy)).1
  have hGfun : FUNCT_2.isFunctionOf G A.carrier' B.carrier' :=
    FUNCT_2.functionOf_of hG hGdom hrng
  have hidA : ∀ c, c ∈ A.carrier → idM A c ∈ A.carrier' := fun c hc =>
    (mem_Hom.mp (idM_spec hA.2.2.2.2.2.2 hc).1).1
  have hdomid : ∀ f, f ∈ A.carrier' → idM A (dom A f) ∈ A.carrier' := fun f hf =>
    hidA _ (dom_mem hA.1 hf)
  have hcodid : ∀ f, f ∈ A.carrier' → idM A (cod A f) ∈ A.carrier' := fun f hf =>
    hidA _ (cod_mem hA.1 hf)
  have hfun : isFunctor A B G := by
    refine th61 hA hGfun ?_ ?_ ?_
    · intro c hc
      exact ⟨O c, hO c, by rw [hGapp _ (hidA c hc), h2 c hc]⟩
    · intro f hf
      have hFf := (h1 f hf).1
      have hd := ((h1 f hf).2 (F f) hFf rfl).1
      have hc := ((h1 f hf).2 (F f) hFf rfl).2
      constructor
      · rw [hGapp _ (hdomid f hf), hGapp f hf, h2 _ (dom_mem hA.1 hf), ← hd]
      · rw [hGapp _ (hcodid f hf), hGapp f hf, h2 _ (cod_mem hA.1 hf), ← hc]
    · intro f g hf hg hdg
      have hgf : comp A g f ∈ A.carrier' := comp_mem ((hA.2.2.1 f g hf hg).mpr hdg)
      rw [hGapp _ hgf, hGapp g hg, hGapp f hf]
      exact h3 f g (F f) (F g) hf hg (h1 f hf).1 (h1 g hg).1 rfl rfl hdg
  exact ⟨G, hfun, hGapp⟩

-- ============================================================================
-- Subcategories and intersection of categories
-- ============================================================================

/-- Mizar CAT_5:3. -/
theorem th3 {C1 C2 : CatStr.{u}} (hC1 : isCategory C1) (hsub21 : CAT_2.isSubcategory C2 C1)
    (hsub12 : CAT_2.isSubcategory C1 C2) : C1 = C2 := by
  have hcar : C1.carrier = C2.carrier :=
    XBOOLE_0.def10.mpr ⟨hsub12.2.1, hsub21.2.1⟩
  have hM : C1.carrier' = C2.carrier' :=
    XBOOLE_0.def10.mpr ⟨CAT_2.th7 hsub12, CAT_2.th7 hsub21⟩
  have hK : C1.Comp = C2.Comp :=
    XBOOLE_0.def10.mpr ⟨hsub12.2.2.2.1, hsub21.2.2.2.1⟩
  have hS : C1.Source = C2.Source := by
    apply FUNCT_1.th2 C1.source_fun.1.1 C2.source_fun.1.1
    · rw [C1.source_fun.2.1 hC1.1, C2.source_fun.2.1 hsub21.1.1, hM]
    · intro m hm
      rw [C1.source_fun.2.1 hC1.1] at hm
      have hm2 : m ∈ C2.carrier' := hM ▸ hm
      rw [← dom_eq_apply hC1, ← dom_eq_apply hsub21.1, (CAT_2.th9 hsub21 hm2).1]
  have hT : C1.Target = C2.Target := by
    apply FUNCT_1.th2 C1.target_fun.1.1 C2.target_fun.1.1
    · rw [C1.target_fun.2.1 hC1.1, C2.target_fun.2.1 hsub21.1.1, hM]
    · intro m hm
      rw [C1.target_fun.2.1 hC1.1] at hm
      have hm2 : m ∈ C2.carrier' := hM ▸ hm
      rw [← cod_eq_apply hC1, ← cod_eq_apply hsub21.1, (CAT_2.th9 hsub21 hm2).2]
  exact catStr_eq hcar hM hS hT hK

/-- Mizar CAT_5:4. -/
theorem th4 {C D E : CatStr.{u}} (_hC : isCategory C) (hD : CAT_2.isSubcategory D C)
    (hE : CAT_2.isSubcategory E D) : CAT_2.isSubcategory E C := by
  refine ⟨hE.1, XBOOLE_1.th1 hE.2.1 hD.2.1, ?_, XBOOLE_1.th1 hE.2.2.2.1 hD.2.2.2.1, ?_⟩
  · intro a b ha hb f hf
    have haD := CAT_2.th6 hE ha
    have hbD := CAT_2.th6 hE hb
    exact hD.2.2.1 a b haD hbD f (hE.2.2.1 a b ha hb f hf)
  · intro a ha
    rw [hE.2.2.2.2 a ha, hD.2.2.2.2 a (CAT_2.th6 hE ha)]

/-- The components of the intersection category C1 /\ C2 (CAT_5:def 2). -/
def isMeetCat (C1 C2 E : CatStr.{u}) : Prop :=
  E.carrier = C1.carrier ∩ C2.carrier ∧
  E.carrier' = C1.carrier' ∩ C2.carrier' ∧
  E.Source = RELAT_1.restrict C1.Source C2.carrier' ∧
  E.Target = RELAT_1.restrict C1.Target C2.carrier' ∧
  E.Comp = REALSET1.restrictBinOp C1.Comp C2.carrier'

open scoped XBOOLE_0

/-- Identity morphisms of subcategories agree with those of the ambient category. -/
theorem sub_idM {E C : CatStr.{u}} (h : CAT_2.isSubcategory E C) {a : TarskiSet.{u}}
    (ha : a ∈ E.carrier) : idM E a = idM C a :=
  h.2.2.2.2 a ha

theorem idM_mem {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    idM C a ∈ C.carrier' :=
  (mem_Hom.mp (idM_spec hC.2.2.2.2.2.2 ha).1).1

/-- Existence part of CAT_5:def 2. -/
theorem meetCat_exists {C1 C2 C : CatStr.{u}} (hC1 : isCategory C1) (hC2 : isCategory C2)
    (_hC : isCategory C) (h1 : CAT_2.isSubcategory C1 C) (h2 : CAT_2.isSubcategory C2 C)
    {o1 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o1 ∈ C2.carrier) :
    ∃ E : CatStr.{u}, isMeetCat C1 C2 E ∧ isCategory E := by
  let O := C1.carrier ∩ C2.carrier
  let M := C1.carrier' ∩ C2.carrier'
  let DD := RELAT_1.restrict C1.Source C2.carrier'
  let CC := RELAT_1.restrict C1.Target C2.carrier'
  let Cm := REALSET1.restrictBinOp C1.Comp C2.carrier'
  have hOne : O ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have : o1 ∈ O := (XBOOLE_0.def4 _ _ _).mpr ⟨ho1, ho2⟩
    rw [h] at this
    exact not_mem_empty _ this
  have hid_eq : ∀ a, a ∈ O → idM C1 a = idM C2 a := by
    intro a ha
    have ha1 := ((XBOOLE_0.def4 _ _ _).mp ha).1
    have ha2 := ((XBOOLE_0.def4 _ _ _).mp ha).2
    rw [sub_idM h1 ha1, sub_idM h2 ha2]
  have hMne : M ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hid1 : idM C1 o1 ∈ C1.carrier' := idM_mem hC1 ho1
    have hid2 : idM C1 o1 ∈ C2.carrier' := by
      rw [hid_eq o1 ((XBOOLE_0.def4 _ _ _).mpr ⟨ho1, ho2⟩)]
      exact idM_mem hC2 ho2
    have : idM C1 o1 ∈ M := (XBOOLE_0.def4 _ _ _).mpr ⟨hid1, hid2⟩
    rw [h] at this
    exact not_mem_empty _ this
  have hM1 : ∀ m, m ∈ M → m ∈ C1.carrier' := fun m hm => ((XBOOLE_0.def4 _ _ _).mp hm).1
  have hM2 : ∀ m, m ∈ M → m ∈ C2.carrier' := fun m hm => ((XBOOLE_0.def4 _ _ _).mp hm).2
  have hdomDD : RELAT_1.dom DD = M := by
    show RELAT_1.dom (RELAT_1.restrict C1.Source C2.carrier') = M
    rw [RELAT_1.th61, C1.source_fun.2.1 hC1.1]
  have hdomCC : RELAT_1.dom CC = M := by
    show RELAT_1.dom (RELAT_1.restrict C1.Target C2.carrier') = M
    rw [RELAT_1.th61, C1.target_fun.2.1 hC1.1]
  -- dom/cod agreement between C1, C2 and C
  have hdc1 : ∀ m, m ∈ M → dom C1 m = dom C m ∧ cod C1 m = cod C m := fun m hm =>
    CAT_2.th9 h1 (hM1 m hm)
  have hdc2 : ∀ m, m ∈ M → dom C2 m = dom C m ∧ cod C2 m = cod C m := fun m hm =>
    CAT_2.th9 h2 (hM2 m hm)
  have hDDapp : ∀ m, m ∈ M → FUNCT_1.apply DD m = dom C1 m := by
    intro m hm
    rw [dom_eq_apply hC1]
    exact restrict_apply_eq C1.source_fun.1.1 (C1.source_fun.2.1 hC1.1 ▸ hM1 m hm) (hM2 m hm)
  have hCCapp : ∀ m, m ∈ M → FUNCT_1.apply CC m = cod C1 m := by
    intro m hm
    rw [cod_eq_apply hC1]
    exact restrict_apply_eq C1.target_fun.1.1 (C1.target_fun.2.1 hC1.1 ▸ hM1 m hm) (hM2 m hm)
  have hrngDD : RELAT_1.rng DD ⊆ O := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := (FUNCT_1.def3 (restrict_isFunction C1.source_fun.1.1).2).mp hx
    have hmM : m ∈ M := hdomDD ▸ hm
    rw [hxm, hDDapp m hmM]
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨dom_mem hC1.1 (hM1 m hmM), ?_⟩
    have := (hdc1 m hmM).1.trans (hdc2 m hmM).1.symm
    rw [this]
    exact dom_mem hC2.1 (hM2 m hmM)
  have hrngCC : RELAT_1.rng CC ⊆ O := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := (FUNCT_1.def3 (restrict_isFunction C1.target_fun.1.1).2).mp hx
    have hmM : m ∈ M := hdomCC ▸ hm
    rw [hxm, hCCapp m hmM]
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨cod_mem hC1.1 (hM1 m hmM), ?_⟩
    have := (hdc1 m hmM).2.trans (hdc2 m hmM).2.symm
    rw [this]
    exact cod_mem hC2.1 (hM2 m hmM)
  have hDD : FUNCT_2.isFunctionOf DD M O :=
    FUNCT_2.functionOf_of (restrict_isFunction C1.source_fun.1.1) hdomDD hrngDD
  have hCC : FUNCT_2.isFunctionOf CC M O :=
    FUNCT_2.functionOf_of (restrict_isFunction C1.target_fun.1.1) hdomCC hrngCC
  -- composition restriction
  have hCmfun : FUNCT_1.isFunction Cm := restrict_isFunction C1.hComp.1
  have hdomCm : RELAT_1.dom Cm = RELAT_1.dom C1.Comp ∩ ZFMISC_1.product C2.carrier' C2.carrier' :=
    RELAT_1.th61
  have hdomCm_sub : RELAT_1.dom Cm ⊆ ZFMISC_1.product M M := by
    intro p hp
    rw [hdomCm, XBOOLE_0.def4] at hp
    have hp1 : p ∈ ZFMISC_1.product C1.carrier' C1.carrier' := by
      obtain ⟨y, hpy⟩ := (RELAT_1.dom_iff _ _).mp hp.1
      have hsub : C1.Comp ⊆ ZFMISC_1.product (ZFMISC_1.product C1.carrier' C1.carrier') C1.carrier' :=
        C1.hComp.2
      obtain ⟨q, _, hq, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (hsub _ hpy)
      rw [(XTUPLE_0.th1 heq).1]
      exact hq
    have hp' : p ∈ ZFMISC_1.product C1.carrier' C1.carrier' ∩
        ZFMISC_1.product C2.carrier' C2.carrier' := (XBOOLE_0.def4 _ _ _).mpr ⟨hp1, hp.2⟩
    rw [← ZFMISC_1.th100] at hp'
    exact hp'

  have hCmapp : ∀ g f, TARSKI.pair g f ∈ RELAT_1.dom Cm →
      FUNCT_1.apply Cm (TARSKI.pair g f) = comp C1 g f := by
    intro g f hp
    have hp' := hp
    rw [hdomCm, XBOOLE_0.def4] at hp'
    exact restrict_apply_eq C1.hComp.1 hp'.1 hp'.2
  have hrngCm : RELAT_1.rng Cm ⊆ M := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := (FUNCT_1.def3 hCmfun.2).mp hx
    have hpMM := hdomCm_sub p hp
    obtain ⟨g, f, hg, hf, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpMM
    have hpC1 : TARSKI.pair g f ∈ RELAT_1.dom C1.Comp := by
      have := hp; rw [hdomCm, XBOOLE_0.def4] at this; exact this.1
    have hg1 := hM1 g hg
    have hf1 := hM1 f hf
    have hg2 := hM2 g hg
    have hf2 := hM2 f hf
    have hdg : dom C1 g = cod C1 f := (hC1.2.2.1 f g hf1 hg1).mp hpC1
    rw [hxp, hCmapp g f hp]
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨comp_mem hpC1, ?_⟩
    -- composition in C1 equals composition in C2
    have hdgC : dom C g = cod C f := by
      rw [← (hdc1 g hg).1, ← (hdc1 f hf).2]; exact hdg
    have hdg2 : dom C2 g = cod C2 f := by
      rw [(hdc2 g hg).1, (hdc2 f hf).2]; exact hdgC
    have hpC2 : TARSKI.pair g f ∈ RELAT_1.dom C2.Comp := (hC2.2.2.1 f g hf2 hg2).mpr hdg2
    have e1 : comp C1 g f = comp C g f := CAT_2.th11 _hC h1 hf1 hg1 hdg
    have e2 : comp C2 g f = comp C g f := CAT_2.th11 _hC h2 hf2 hg2 hdg2
    rw [e1, ← e2]
    exact comp_mem hpC2
  have hCm : PARTFUN1.isPartFunc Cm (ZFMISC_1.product M M) M :=
    PARTFUN1.partFunc_of hCmfun hdomCm_sub hrngCm
  let E : CatStr.{u} := mkCat O M DD CC Cm hDD hCC hCm
  have hEcar : E.carrier = O := rfl
  have hEM : E.carrier' = M := rfl
  have hEne : ¬ STRUCT_0.isEmpty E.toOneSorted := hOne
  have hEnv : ¬ STRUCT_0.isVoid E.toTwoSorted := hMne
  have hdomE : ∀ m, m ∈ M → dom E m = dom C1 m := by
    intro m hm
    rw [dom, GRAPH_1.def1 hEnv hEne]
    exact hDDapp m hm
  have hcodE : ∀ m, m ∈ M → cod E m = cod C1 m := by
    intro m hm
    rw [cod, GRAPH_1.def2 hEnv hEne]
    exact hCCapp m hm
  have hlike : isCategoryLike E := by
    intro f g hf hg
    have hfM : f ∈ M := hf
    have hgM : g ∈ M := hg
    show TARSKI.pair g f ∈ RELAT_1.dom Cm ↔ dom E g = cod E f
    rw [hdomE g hgM, hcodE f hfM, hdomCm, XBOOLE_0.def4]
    constructor
    · intro h
      exact (hC1.2.2.1 f g (hM1 f hfM) (hM1 g hgM)).mp h.1
    · intro h
      refine ⟨(hC1.2.2.1 f g (hM1 f hfM) (hM1 g hgM)).mpr h, ?_⟩
      exact ZFMISC_1.th87.mpr ⟨hM2 g hgM, hM2 f hfM⟩
  have hcompE : ∀ g f, g ∈ M → f ∈ M → dom E g = cod E f → comp E g f = comp C1 g f := by
    intro g f hg hf hdg
    have hd : TARSKI.pair g f ∈ RELAT_1.dom Cm := (hlike f g hf hg).mpr hdg
    exact hCmapp g f hd
  have htrans : isTransitive E := by
    intro f g hf hg hdg
    have hfM : f ∈ M := hf
    have hgM : g ∈ M := hg
    have hd : TARSKI.pair g f ∈ RELAT_1.dom Cm := (hlike f g hf hg).mpr hdg
    have hmem : comp E g f ∈ M := comp_mem hd
    have hdg1 : dom C1 g = cod C1 f := by rw [← hdomE g hgM, ← hcodE f hfM]; exact hdg
    have ht := hC1.2.2.2.1 f g (hM1 f hfM) (hM1 g hgM) hdg1
    rw [hdomE _ hmem, hcodE _ hmem, hcompE g f hgM hfM hdg, hdomE f hfM, hcodE g hgM]
    exact ht
  have hassoc : isAssociative E := by
    intro f g h hf hg hh hhg hgf
    have hfM : f ∈ M := hf
    have hgM : g ∈ M := hg
    have hhM : h ∈ M := hh
    have hgfM : comp E g f ∈ M := comp_mem ((hlike f g hf hg).mpr hgf)
    have hhgM : comp E h g ∈ M := comp_mem ((hlike g h hg hh).mpr hhg)
    have hgf1 : dom C1 g = cod C1 f := by rw [← hdomE g hgM, ← hcodE f hfM]; exact hgf
    have hhg1 : dom C1 h = cod C1 g := by rw [← hdomE h hhM, ← hcodE g hgM]; exact hhg
    have e1 := hcompE g f hgM hfM hgf
    have e2 := hcompE h g hhM hgM hhg
    have hgf1' : comp C1 g f ∈ C1.carrier' := comp_mem ((hC1.2.2.1 f g (hM1 f hfM) (hM1 g hgM)).mpr hgf1)
    have hhg1' : comp C1 h g ∈ C1.carrier' := comp_mem ((hC1.2.2.1 g h (hM1 g hgM) (hM1 h hhM)).mpr hhg1)
    have c1 : dom E h = cod E (comp E g f) := by
      rw [hcodE _ hgfM, e1, (hC1.2.2.2.1 f g (hM1 f hfM) (hM1 g hgM) hgf1).2, hdomE h hhM]
      exact hhg1
    have c2 : dom E (comp E h g) = cod E f := by
      rw [hdomE _ hhgM, e2, (hC1.2.2.2.1 g h (hM1 g hgM) (hM1 h hhM) hhg1).1, hcodE f hfM]
      exact hgf1
    rw [hcompE h (comp E g f) hhM hgfM c1, hcompE (comp E h g) f hhgM hfM c2, e1, e2]
    exact hC1.2.2.2.2.1 f g h (hM1 f hfM) (hM1 g hgM) (hM1 h hhM) hhg1 hgf1
  -- identities
  have hidM : ∀ a, a ∈ O → idM C1 a ∈ M ∧ dom E (idM C1 a) = a ∧ cod E (idM C1 a) = a := by
    intro a ha
    have ha1 := ((XBOOLE_0.def4 _ _ _).mp ha).1
    have ha2 := ((XBOOLE_0.def4 _ _ _).mp ha).2
    have hm : idM C1 a ∈ M := by
      refine (XBOOLE_0.def4 _ _ _).mpr ⟨idM_mem hC1 ha1, ?_⟩
      rw [hid_eq a ha]
      exact idM_mem hC2 ha2
    have hid := CAT_1.th58 hC1 ha1
    exact ⟨hm, (hdomE _ hm).trans hid.1, (hcodE _ hm).trans hid.2⟩
  have hrefl : isReflexive E := by
    intro b hb
    obtain ⟨hm, hd, hc⟩ := hidM b hb
    have : idM C1 b ∈ Hom E b b := mem_Hom.mpr ⟨hm, hd, hc⟩
    intro he
    rw [he] at this
    exact not_mem_empty _ this
  have hids : withIdentities E := by
    intro a ha
    obtain ⟨hm, hd, hc⟩ := hidM a ha
    have ha1 := ((XBOOLE_0.def4 _ _ _).mp ha).1
    refine ⟨idM C1 a, mem_Hom.mpr ⟨hm, hd, hc⟩, ?_⟩
    intro b _
    constructor
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hdg : dom E g = a := (mem_Hom.mp hg).2.1
      have hgi : dom E g = cod E (idM C1 a) := by rw [hdg, hc]
      rw [hcompE g (idM C1 a) hgM hm hgi]
      have hdg1 : dom C1 g = a := by rw [← hdomE g hgM]; exact hdg
      exact th22 hC1 ha1 (hM1 g hgM) hdg1
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hcg : cod E g = a := (mem_Hom.mp hg).2.2
      have hig : dom E (idM C1 a) = cod E g := by rw [hd, hcg]
      rw [hcompE (idM C1 a) g hm hgM hig]
      have hcg1 : cod C1 g = a := by rw [← hcodE g hgM]; exact hcg
      exact th21 hC1 ha1 (hM1 g hgM) hcg1
  refine ⟨E, ⟨rfl, rfl, rfl, rfl, rfl⟩, hEne, hEnv, hlike, htrans, hassoc, hrefl, hids⟩

/-- Mizar CAT_5:def 2: C1 /\ C2, the intersection category. -/
noncomputable def meetCat (C1 C2 : CatStr.{u}) : CatStr.{u} := by
  classical
  exact if h : ∃ E : CatStr.{u}, isMeetCat C1 C2 E then Classical.choose h else C1

theorem meetCat_spec {C1 C2 C : CatStr.{u}} (hC1 : isCategory C1) (hC2 : isCategory C2)
    (hC : isCategory C) (h1 : CAT_2.isSubcategory C1 C) (h2 : CAT_2.isSubcategory C2 C)
    {o1 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o1 ∈ C2.carrier) :
    isMeetCat C1 C2 (meetCat C1 C2) ∧ isCategory (meetCat C1 C2) := by
  obtain ⟨E, hE, hEcat⟩ := meetCat_exists hC1 hC2 hC h1 h2 ho1 ho2
  have hex : ∃ E : CatStr.{u}, isMeetCat C1 C2 E := ⟨E, hE⟩
  have hmeet : meetCat C1 C2 = Classical.choose hex := by
    unfold meetCat
    exact dite_eq_left hex
  have hspec := Classical.choose_spec hex
  -- chosen one has the components; category property transfers by component equality
  rw [hmeet]
  refine ⟨hspec, ?_⟩
  have heq : Classical.choose hex = E :=
    catStr_eq (hspec.1.trans hE.1.symm) (hspec.2.1.trans hE.2.1.symm)
      (hspec.2.2.1.trans hE.2.2.1.symm) (hspec.2.2.2.1.trans hE.2.2.2.1.symm)
      (hspec.2.2.2.2.trans hE.2.2.2.2.symm)
  rw [heq]
  exact hEcat

theorem meets_ne_empty {X Y : TarskiSet.{u}} (h : XBOOLE_0.meets X Y) :
    X ∩ Y ≠ (∅ : TarskiSet.{u}) := h

/-- Components of the meet are determined by the ambient category. -/
theorem meetCat_components {C1 C2 C : CatStr.{u}} (hC : isCategory C)
    (h1 : CAT_2.isSubcategory C1 C) (h2 : CAT_2.isSubcategory C2 C)
    (hspec : isMeetCat C1 C2 (meetCat C1 C2)) :
    (meetCat C1 C2).Source = RELAT_1.restrict C.Source (C1.carrier' ∩ C2.carrier') ∧
    (meetCat C1 C2).Target = RELAT_1.restrict C.Target (C1.carrier' ∩ C2.carrier') ∧
    (meetCat C1 C2).Comp = REALSET1.restrictBinOp C.Comp (C1.carrier' ∩ C2.carrier') := by
  have n1 := NATTRA_1.th8 hC h1
  have n2 := NATTRA_1.th8 hC h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hspec.2.2.1, n1.1, RELAT_1.th71]
  · rw [hspec.2.2.2.1, n1.2.1, RELAT_1.th71]
  · rw [hspec.2.2.2.2, n1.2.2]
    show RELAT_1.restrict (RELAT_1.restrict C.Comp (ZFMISC_1.product C1.carrier' C1.carrier'))
      (ZFMISC_1.product C2.carrier' C2.carrier') = _
    rw [RELAT_1.th71, ← ZFMISC_1.th100]
    rfl

/-- Mizar CAT_5:5. -/
theorem th5 {C C1 C2 : CatStr.{u}} (hC : isCategory C) (hC1 : isCategory C1) (hC2 : isCategory C2)
    (h1 : CAT_2.isSubcategory C1 C) (h2 : CAT_2.isSubcategory C2 C)
    (hm : XBOOLE_0.meets C1.carrier C2.carrier) : meetCat C1 C2 = meetCat C2 C1 := by
  obtain ⟨o, ho⟩ := exists_mem_of_ne_empty (meets_ne_empty hm)
  have ho1 := ((XBOOLE_0.def4 _ _ _).mp ho).1
  have ho2 := ((XBOOLE_0.def4 _ _ _).mp ho).2
  have s12 := meetCat_spec hC1 hC2 hC h1 h2 ho1 ho2
  have s21 := meetCat_spec hC2 hC1 hC h2 h1 ho2 ho1
  have c12 := meetCat_components hC h1 h2 s12.1
  have c21 := meetCat_components hC h2 h1 s21.1
  apply catStr_eq
  · rw [s12.1.1, s21.1.1, XBOOLE_0.inter_comm]
  · rw [s12.1.2.1, s21.1.2.1, XBOOLE_0.inter_comm]
  · rw [c12.1, c21.1, XBOOLE_0.inter_comm]
  · rw [c12.2.1, c21.2.1, XBOOLE_0.inter_comm]
  · rw [c12.2.2, c21.2.2, XBOOLE_0.inter_comm]

/-- The meet of two subcategories of C is a subcategory of C1. -/
theorem meetCat_sub_left {C C1 C2 : CatStr.{u}} (hC : isCategory C)
    (hC1 : isCategory C1) (hC2 : isCategory C2)
    (h1 : CAT_2.isSubcategory C1 C) (h2 : CAT_2.isSubcategory C2 C)
    {o : TarskiSet.{u}} (ho1 : o ∈ C1.carrier) (ho2 : o ∈ C2.carrier) :
    CAT_2.isSubcategory (meetCat C1 C2) C1 := by
  have hs := meetCat_spec hC1 hC2 hC h1 h2 ho1 ho2
  have hE := hs.2
  have hsp := hs.1
  have hMsub : (meetCat C1 C2).carrier' ⊆ C1.carrier' := by
    rw [hsp.2.1]; exact XBOOLE_1.th17
  have hdomE : ∀ m, m ∈ (meetCat C1 C2).carrier' → dom (meetCat C1 C2) m = dom C1 m := by
    intro m hm
    have hm2 : m ∈ C2.carrier' := ((XBOOLE_0.def4 _ _ _).mp (hsp.2.1 ▸ hm)).2
    rw [dom_eq_apply hE, hsp.2.2.1, dom_eq_apply hC1]
    exact FUNCT_1.th49 C1.source_fun.1.1.2 hm2
  have hcodE : ∀ m, m ∈ (meetCat C1 C2).carrier' → cod (meetCat C1 C2) m = cod C1 m := by
    intro m hm
    have hm2 : m ∈ C2.carrier' := ((XBOOLE_0.def4 _ _ _).mp (hsp.2.1 ▸ hm)).2
    rw [cod_eq_apply hE, hsp.2.2.2.1, cod_eq_apply hC1]
    exact FUNCT_1.th49 C1.target_fun.1.1.2 hm2
  refine ⟨hE, ?_, ?_, ?_, ?_⟩
  · rw [hsp.1]; exact XBOOLE_1.th17
  · intro a b ha hb f hf
    have hfE := (mem_Hom.mp hf)
    refine mem_Hom.mpr ⟨hMsub f hfE.1, ?_, ?_⟩
    · rw [← hdomE f hfE.1]; exact hfE.2.1
    · rw [← hcodE f hfE.1]; exact hfE.2.2
  · intro p hp
    rw [hsp.2.2.2.2] at hp
    exact RELAT_1.th59 p hp
  · intro a ha
    have haO : a ∈ C1.carrier ∩ C2.carrier := hsp.1 ▸ ha
    have ha1 := ((XBOOLE_0.def4 _ _ _).mp haO).1
    have ha2 := ((XBOOLE_0.def4 _ _ _).mp haO).2
    have hid_eq : idM C1 a = idM C2 a := by rw [sub_idM h1 ha1, sub_idM h2 ha2]
    have hidM : idM C1 a ∈ (meetCat C1 C2).carrier' := by
      rw [hsp.2.1]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨idM_mem hC1 ha1, hid_eq ▸ idM_mem hC2 ha2⟩
    have hid1 := th58 hC1 ha1
    have hspecid := idM_spec hE.2.2.2.2.2.2 ha
    -- id in meet is id of C1 because it satisfies the identity laws
    symm
    apply idM_unique hE.2.2.2.2.2.2 ha (mem_Hom.mpr ⟨hidM, ?_, ?_⟩) ?_
    · rw [hdomE _ hidM]; exact hid1.1
    · rw [hcodE _ hidM]; exact hid1.2
    · intro b _
      constructor
      · intro g hg
        have hgM := (mem_Hom.mp hg).1
        have hdg : dom (meetCat C1 C2) g = a := (mem_Hom.mp hg).2.1
        have hgi : dom (meetCat C1 C2) g = cod (meetCat C1 C2) (idM C1 a) := by
          rw [hdg, hcodE _ hidM, hid1.2]
        have hd : TARSKI.pair g (idM C1 a) ∈ RELAT_1.dom (meetCat C1 C2).Comp :=
          (hE.2.2.1 _ _ hidM hgM).mpr hgi
        show comp (meetCat C1 C2) g (idM C1 a) = g
        have hg2 : g ∈ C2.carrier' := ((XBOOLE_0.def4 _ _ _).mp (hsp.2.1 ▸ hgM)).2
        have hi2 : idM C1 a ∈ C2.carrier' := ((XBOOLE_0.def4 _ _ _).mp (hsp.2.1 ▸ hidM)).2
        have happ : comp (meetCat C1 C2) g (idM C1 a) = comp C1 g (idM C1 a) := by
          show FUNCT_1.apply (meetCat C1 C2).Comp _ = _
          rw [hsp.2.2.2.2]
          have hdC1 : TARSKI.pair g (idM C1 a) ∈ RELAT_1.dom C1.Comp :=
            (hC1.2.2.1 _ _ (idM_mem hC1 ha1) (hMsub g hgM)).mpr (by
              rw [← hdomE g hgM, ← hcodE _ hidM]; exact hgi)
          exact restrict_apply_eq C1.hComp.1 hdC1 (ZFMISC_1.th87.mpr ⟨hg2, hi2⟩)
        rw [happ]
        exact th22 hC1 ha1 (hMsub g hgM) (by rw [← hdomE g hgM]; exact hdg)
      · intro g hg
        have hgM := (mem_Hom.mp hg).1
        have hcg : cod (meetCat C1 C2) g = a := (mem_Hom.mp hg).2.2
        have hig : dom (meetCat C1 C2) (idM C1 a) = cod (meetCat C1 C2) g := by
          rw [hcg, hdomE _ hidM, hid1.1]
        show comp (meetCat C1 C2) (idM C1 a) g = g
        have hg2 : g ∈ C2.carrier' := ((XBOOLE_0.def4 _ _ _).mp (hsp.2.1 ▸ hgM)).2
        have hi2 : idM C1 a ∈ C2.carrier' := ((XBOOLE_0.def4 _ _ _).mp (hsp.2.1 ▸ hidM)).2
        have happ : comp (meetCat C1 C2) (idM C1 a) g = comp C1 (idM C1 a) g := by
          show FUNCT_1.apply (meetCat C1 C2).Comp _ = _
          rw [hsp.2.2.2.2]
          have hdC1 : TARSKI.pair (idM C1 a) g ∈ RELAT_1.dom C1.Comp :=
            (hC1.2.2.1 _ _ (hMsub g hgM) (idM_mem hC1 ha1)).mpr (by
              rw [← hdomE _ hidM, ← hcodE g hgM]; exact hig)
          exact restrict_apply_eq C1.hComp.1 hdC1 (ZFMISC_1.th87.mpr ⟨hi2, hg2⟩)
        rw [happ]
        exact th21 hC1 ha1 (hMsub g hgM) (by rw [← hcodE g hgM]; exact hcg)

/-- Mizar CAT_5:6. -/
theorem th6 {C C1 C2 : CatStr.{u}} (hC : isCategory C) (hC1 : isCategory C1) (hC2 : isCategory C2)
    (h1 : CAT_2.isSubcategory C1 C) (h2 : CAT_2.isSubcategory C2 C)
    (hm : XBOOLE_0.meets C1.carrier C2.carrier) :
    CAT_2.isSubcategory (meetCat C1 C2) C1 ∧ CAT_2.isSubcategory (meetCat C1 C2) C2 := by
  obtain ⟨o, ho⟩ := exists_mem_of_ne_empty (meets_ne_empty hm)
  have ho1 := ((XBOOLE_0.def4 _ _ _).mp ho).1
  have ho2 := ((XBOOLE_0.def4 _ _ _).mp ho).2
  have hl := meetCat_sub_left hC hC1 hC2 h1 h2 ho1 ho2
  have hr := meetCat_sub_left hC hC2 hC1 h2 h1 ho2 ho1
  refine ⟨hl, ?_⟩
  rw [th5 hC hC1 hC2 h1 h2 hm]
  exact hr

-- ============================================================================
-- Image of a functor
-- ============================================================================

/-- Objects in the image of a functor. -/
noncomputable def imageObjects (C D : CatStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (Obj C D F)

/-- Candidate morphism sets for the image: morphism sets of subcategories of D with
carrier rng Obj F that contain rng F. -/
noncomputable def imageCandidates (C D : CatStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool D.carrier')
    (fun X => RELAT_1.rng F ⊆ X ∧ ∃ E : CatStr.{u}, CAT_2.isSubcategory E D ∧
      E.carrier = imageObjects C D F ∧ E.carrier' = X))

theorem mem_imageCandidates {C D : CatStr.{u}} {F X : TarskiSet.{u}} :
    X ∈ imageCandidates C D F ↔ X ⊆ D.carrier' ∧ RELAT_1.rng F ⊆ X ∧
      ∃ E : CatStr.{u}, CAT_2.isSubcategory E D ∧
        E.carrier = imageObjects C D F ∧ E.carrier' = X := by
  have h := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool D.carrier')
    (fun X => RELAT_1.rng F ⊆ X ∧ ∃ E : CatStr.{u}, CAT_2.isSubcategory E D ∧
      E.carrier = imageObjects C D F ∧ E.carrier' = X)) X
  unfold imageCandidates
  rw [h, ZFMISC_1.def1]

/-- Morphisms of the image: intersection of the candidate morphism sets. -/
noncomputable def imageMorphs (C D : CatStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (imageCandidates C D F)

/-- Components of the image category. -/
def isImageCat (C D : CatStr.{u}) (F : TarskiSet.{u}) (E : CatStr.{u}) : Prop :=
  E.carrier = imageObjects C D F ∧
  E.carrier' = imageMorphs C D F ∧
  E.Source = RELAT_1.restrict D.Source (imageMorphs C D F) ∧
  E.Target = RELAT_1.restrict D.Target (imageMorphs C D F) ∧
  E.Comp = REALSET1.restrictBinOp D.Comp (imageMorphs C D F)

theorem obj_functionOf {C D : CatStr.{u}} (hD : isCategory D) {F : TarskiSet.{u}}
    (hF : isFunctor C D F) :
    FUNCT_2.isFunctionOf (Obj C D F) C.carrier D.carrier :=
  (Obj_spec hD hF.2.1).1

theorem imageObjects_subset {C D : CatStr.{u}} (hD : isCategory D) {F : TarskiSet.{u}}
    (hF : isFunctor C D F) : imageObjects C D F ⊆ D.carrier := by
  intro x hx
  have hO := obj_functionOf hD hF
  obtain ⟨c, hc, hxc⟩ := (FUNCT_1.def3 hO.1.1.2).mp hx
  have hdom : RELAT_1.dom (Obj C D F) = C.carrier := FUNCT_2.functionOf_dom_eq hO hD.1
  rw [hxc]
  exact FUNCT_2.th5 hO hD.1 (hdom ▸ hc)

theorem imageObjects_ne_empty {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) : imageObjects C D F ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨c, hc⟩ := exists_mem_of_ne_empty hC.1
  have hO := obj_functionOf hD hF
  have hdom : RELAT_1.dom (Obj C D F) = C.carrier := FUNCT_2.functionOf_dom_eq hO hD.1
  intro h
  have : FUNCT_1.apply (Obj C D F) c ∈ imageObjects C D F :=
    FUNCT_1.th3 hO.1.1.2 (hdom ▸ hc)
  rw [h] at this
  exact not_mem_empty _ this

/-- The full subcategory of D on rng Obj F is a candidate. -/
theorem fullSubcat_candidate {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) :
    CAT_2.fullSubcatMorphs D (imageObjects C D F) ∈ imageCandidates C D F := by
  let O := imageObjects C D F
  let M0 := CAT_2.fullSubcatMorphs D O
  have hOne := imageObjects_ne_empty hC hD hF
  have hOsub := imageObjects_subset hD hF
  have hM0 := CAT_2.th19 hD hOne hOsub
  let B := mkCat O M0 (RELAT_1.restrict D.Source M0) (RELAT_1.restrict D.Target M0)
    (REALSET1.restrictBinOp D.Comp M0) (CAT_2.th20 hD hOne hOsub).1
    (CAT_2.th20 hD hOne hOsub).2.1 (CAT_2.th20 hD hOne hOsub).2.2
  have hB : CAT_2.isFullSubcategory B D :=
    CAT_2.th21 hD hOne hOsub B rfl rfl rfl rfl rfl
  refine mem_imageCandidates.mpr ⟨hM0.2, ?_, B, hB.1, rfl, rfl⟩
  intro y hy
  have hFdom : RELAT_1.dom F = C.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hD.2.1
  obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 hF.1.1.1.2).mp hy
  have hxC : x ∈ C.carrier' := hFdom ▸ hx
  have hFx : FUNCT_1.apply F x ∈ D.carrier' := functor_apply_mem hD hF.1 hxC
  have h69 := th69 hC hD hF hxC
  refine CAT_2.mem_fullSubcatMorphs_iff.mpr ⟨hyx ▸ hFx, ?_, ?_⟩
  · rw [hyx, ← h69.1]
    exact FUNCT_1.th3 (obj_functionOf hD hF).1.1.2
      ((FUNCT_2.functionOf_dom_eq (obj_functionOf hD hF) hD.1) ▸ dom_mem hC.1 hxC)
  · rw [hyx, ← h69.2]
    exact FUNCT_1.th3 (obj_functionOf hD hF).1.1.2
      ((FUNCT_2.functionOf_dom_eq (obj_functionOf hD hF) hD.1) ▸ cod_mem hC.1 hxC)

theorem imageCandidates_ne_empty {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) :
    imageCandidates C D F ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have := fullSubcat_candidate hC hD hF
  rw [h] at this
  exact not_mem_empty _ this

theorem imageMorphs_mem {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) {x : TarskiSet.{u}} :
    x ∈ imageMorphs C D F ↔ ∀ X, X ∈ imageCandidates C D F → x ∈ X :=
  SETFAM_1.def1 (imageCandidates_ne_empty hC hD hF)

theorem imageMorphs_subset_candidate {C D : CatStr.{u}} {F X : TarskiSet.{u}}
    (hX : X ∈ imageCandidates C D F) : imageMorphs C D F ⊆ X :=
  SETFAM_1.th3 hX

theorem imageMorphs_subset {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) :
    imageMorphs C D F ⊆ CAT_2.fullSubcatMorphs D (imageObjects C D F) :=
  imageMorphs_subset_candidate (fullSubcat_candidate hC hD hF)

theorem rng_subset_imageMorphs {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) : RELAT_1.rng F ⊆ imageMorphs C D F := by
  intro y hy
  exact (imageMorphs_mem hC hD hF).mpr fun X hX => (mem_imageCandidates.mp hX).2.1 y hy

theorem imageMorphs_ne_empty {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) : imageMorphs C D F ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hf⟩ := exists_mem_of_ne_empty hC.2.1
  have hFdom : RELAT_1.dom F = C.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hD.2.1
  have : FUNCT_1.apply F f ∈ RELAT_1.rng F := FUNCT_1.th3 hF.1.1.1.2 (hFdom ▸ hf)
  intro h
  have hmem := rng_subset_imageMorphs hC hD hF _ this
  rw [h] at hmem
  exact not_mem_empty _ hmem

/-- Every candidate contains the identities of objects in rng Obj F. -/
theorem id_mem_candidate {D E : CatStr.{u}} (_hD : isCategory D) (hE : CAT_2.isSubcategory E D)
    {o : TarskiSet.{u}} (ho : o ∈ E.carrier) : idM D o ∈ E.carrier' := by
  rw [← sub_idM hE ho]
  exact idM_mem hE.1 ho

/-- Existence of the image category. -/
theorem imageCat_exists {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) :
    ∃ E : CatStr.{u}, isImageCat C D F E ∧ CAT_2.isSubcategory E D := by
  let O := imageObjects C D F
  let M := imageMorphs C D F
  let M0 := CAT_2.fullSubcatMorphs D O
  let DOM := RELAT_1.restrict D.Source M
  let COD := RELAT_1.restrict D.Target M
  let COMP := REALSET1.restrictBinOp D.Comp M
  have hOne := imageObjects_ne_empty hC hD hF
  have hMne := imageMorphs_ne_empty hC hD hF
  have hMM0 : M ⊆ M0 := imageMorphs_subset hC hD hF
  have hM0sub : M0 ⊆ D.carrier' := (CAT_2.th19 hD hOne (imageObjects_subset hD hF)).2
  have hMsub : M ⊆ D.carrier' := fun x hx => hM0sub x (hMM0 x hx)
  have hdomDOM : RELAT_1.dom DOM = M := by
    show RELAT_1.dom (RELAT_1.restrict D.Source M) = M
    rw [RELAT_1.th61, D.source_fun.2.1 hD.1]
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2
    · intro hx; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hMsub x hx, hx⟩
  have hdomCOD : RELAT_1.dom COD = M := by
    show RELAT_1.dom (RELAT_1.restrict D.Target M) = M
    rw [RELAT_1.th61, D.target_fun.2.1 hD.1]
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2
    · intro hx; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hMsub x hx, hx⟩
  have hDOMapp : ∀ m, m ∈ M → FUNCT_1.apply DOM m = dom D m := by
    intro m hm
    rw [dom_eq_apply hD]
    exact restrict_apply_eq D.source_fun.1.1 (D.source_fun.2.1 hD.1 ▸ hMsub m hm) hm
  have hCODapp : ∀ m, m ∈ M → FUNCT_1.apply COD m = cod D m := by
    intro m hm
    rw [cod_eq_apply hD]
    exact restrict_apply_eq D.target_fun.1.1 (D.target_fun.2.1 hD.1 ▸ hMsub m hm) hm
  -- dom and cod of morphisms in M land in O
  have hends : ∀ m, m ∈ M → dom D m ∈ O ∧ cod D m ∈ O := by
    intro m hm
    have := CAT_2.mem_fullSubcatMorphs_iff.mp (hMM0 m hm)
    exact ⟨this.2.1, this.2.2⟩
  have hrngDOM : RELAT_1.rng DOM ⊆ O := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := (FUNCT_1.def3 (restrict_isFunction D.source_fun.1.1).2).mp hy
    have hmM : m ∈ M := hdomDOM ▸ hm
    rw [hym, hDOMapp m hmM]
    exact (hends m hmM).1
  have hrngCOD : RELAT_1.rng COD ⊆ O := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := (FUNCT_1.def3 (restrict_isFunction D.target_fun.1.1).2).mp hy
    have hmM : m ∈ M := hdomCOD ▸ hm
    rw [hym, hCODapp m hmM]
    exact (hends m hmM).2
  have hDOM : FUNCT_2.isFunctionOf DOM M O :=
    FUNCT_2.functionOf_of (restrict_isFunction D.source_fun.1.1) hdomDOM hrngDOM
  have hCOD : FUNCT_2.isFunctionOf COD M O :=
    FUNCT_2.functionOf_of (restrict_isFunction D.target_fun.1.1) hdomCOD hrngCOD
  have hCOMPfun : FUNCT_1.isFunction COMP := restrict_isFunction D.hComp.1
  have hdomCOMP : RELAT_1.dom COMP = RELAT_1.dom D.Comp ∩ ZFMISC_1.product M M := RELAT_1.th61
  have hdomCOMP_sub : RELAT_1.dom COMP ⊆ ZFMISC_1.product M M := by
    rw [hdomCOMP]; exact fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  have hCOMPapp : ∀ g f, TARSKI.pair g f ∈ RELAT_1.dom COMP →
      FUNCT_1.apply COMP (TARSKI.pair g f) = comp D g f := by
    intro g f hp
    have hp' := hp
    rw [hdomCOMP, XBOOLE_0.def4] at hp'
    exact restrict_apply_eq D.hComp.1 hp'.1 hp'.2
  -- composition stays in M: it belongs to every candidate
  have hrngCOMP : RELAT_1.rng COMP ⊆ M := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := (FUNCT_1.def3 hCOMPfun.2).mp hy
    have hpMM := hdomCOMP_sub p hp
    obtain ⟨g, f, hg, hf, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpMM
    have hpD : TARSKI.pair g f ∈ RELAT_1.dom D.Comp := by
      have := hp; rw [hdomCOMP, XBOOLE_0.def4] at this; exact this.1
    have hgD := hMsub g hg
    have hfD := hMsub f hf
    have hdg : dom D g = cod D f := (hD.2.2.1 f g hfD hgD).mp hpD
    rw [hyp, hCOMPapp g f hp]
    refine (imageMorphs_mem hC hD hF).mpr ?_
    intro X hX
    obtain ⟨_, _, E, hE, hEO, hEX⟩ := mem_imageCandidates.mp hX
    have hgE : g ∈ E.carrier' := hEX ▸ (imageMorphs_mem hC hD hF).mp hg X hX
    have hfE : f ∈ E.carrier' := hEX ▸ (imageMorphs_mem hC hD hF).mp hf X hX
    have hdgE : dom E g = cod E f := by
      rw [(CAT_2.th9 hE hgE).1, (CAT_2.th9 hE hfE).2]; exact hdg
    have hpE : TARSKI.pair g f ∈ RELAT_1.dom E.Comp := (hE.1.2.2.1 f g hfE hgE).mpr hdgE
    have hcompE : comp E g f ∈ E.carrier' := comp_mem hpE
    have heq : comp E g f = comp D g f := CAT_2.th11 hD hE hfE hgE hdgE
    rw [← heq, ← hEX]
    exact hcompE
  have hCOMP : PARTFUN1.isPartFunc COMP (ZFMISC_1.product M M) M :=
    PARTFUN1.partFunc_of hCOMPfun hdomCOMP_sub hrngCOMP
  let E : CatStr.{u} := mkCat O M DOM COD COMP hDOM hCOD hCOMP
  have hEne : ¬ STRUCT_0.isEmpty E.toOneSorted := hOne
  have hEnv : ¬ STRUCT_0.isVoid E.toTwoSorted := hMne
  have hdomE : ∀ m, m ∈ M → dom E m = dom D m := by
    intro m hm
    rw [dom, GRAPH_1.def1 hEnv hEne]
    exact hDOMapp m hm
  have hcodE : ∀ m, m ∈ M → cod E m = cod D m := by
    intro m hm
    rw [cod, GRAPH_1.def2 hEnv hEne]
    exact hCODapp m hm
  have hlike : isCategoryLike E := by
    intro f g hf hg
    have hfM : f ∈ M := hf
    have hgM : g ∈ M := hg
    show TARSKI.pair g f ∈ RELAT_1.dom COMP ↔ dom E g = cod E f
    rw [hdomE g hgM, hcodE f hfM, hdomCOMP, XBOOLE_0.def4]
    constructor
    · intro h; exact (hD.2.2.1 f g (hMsub f hfM) (hMsub g hgM)).mp h.1
    · intro h
      exact ⟨(hD.2.2.1 f g (hMsub f hfM) (hMsub g hgM)).mpr h,
        ZFMISC_1.th87.mpr ⟨hgM, hfM⟩⟩
  have hcompE : ∀ g f, g ∈ M → f ∈ M → dom E g = cod E f → comp E g f = comp D g f := by
    intro g f hg hf hdg
    exact hCOMPapp g f ((hlike f g hf hg).mpr hdg)
  have htrans : isTransitive E := by
    intro f g hf hg hdg
    have hfM : f ∈ M := hf
    have hgM : g ∈ M := hg
    have hmem : comp E g f ∈ M := comp_mem ((hlike f g hf hg).mpr hdg)
    have hdgD : dom D g = cod D f := by rw [← hdomE g hgM, ← hcodE f hfM]; exact hdg
    have ht := hD.2.2.2.1 f g (hMsub f hfM) (hMsub g hgM) hdgD
    rw [hdomE _ hmem, hcodE _ hmem, hcompE g f hgM hfM hdg, hdomE f hfM, hcodE g hgM]
    exact ht
  have hassoc : isAssociative E := by
    intro f g h hf hg hh hhg hgf
    have hfM : f ∈ M := hf
    have hgM : g ∈ M := hg
    have hhM : h ∈ M := hh
    have hgfM : comp E g f ∈ M := comp_mem ((hlike f g hf hg).mpr hgf)
    have hhgM : comp E h g ∈ M := comp_mem ((hlike g h hg hh).mpr hhg)
    have hgfD : dom D g = cod D f := by rw [← hdomE g hgM, ← hcodE f hfM]; exact hgf
    have hhgD : dom D h = cod D g := by rw [← hdomE h hhM, ← hcodE g hgM]; exact hhg
    have e1 := hcompE g f hgM hfM hgf
    have e2 := hcompE h g hhM hgM hhg
    have c1 : dom E h = cod E (comp E g f) := by
      rw [hcodE _ hgfM, e1, (hD.2.2.2.1 f g (hMsub f hfM) (hMsub g hgM) hgfD).2, hdomE h hhM]
      exact hhgD
    have c2 : dom E (comp E h g) = cod E f := by
      rw [hdomE _ hhgM, e2, (hD.2.2.2.1 g h (hMsub g hgM) (hMsub h hhM) hhgD).1, hcodE f hfM]
      exact hgfD
    rw [hcompE h (comp E g f) hhM hgfM c1, hcompE (comp E h g) f hhgM hfM c2, e1, e2]
    exact hD.2.2.2.2.1 f g h (hMsub f hfM) (hMsub g hgM) (hMsub h hhM) hhgD hgfD
  have hidM : ∀ a, a ∈ O → idM D a ∈ M := by
    intro a ha
    refine (imageMorphs_mem hC hD hF).mpr ?_
    intro X hX
    obtain ⟨_, _, E', hE', hEO, hEX⟩ := mem_imageCandidates.mp hX
    rw [← hEX]
    exact id_mem_candidate hD hE' (hEO ▸ ha)
  have hrefl : isReflexive E := by
    intro b hb
    have hm := hidM b hb
    have hid := th58 hD (imageObjects_subset hD hF b hb)
    have : idM D b ∈ Hom E b b :=
      mem_Hom.mpr ⟨hm, (hdomE _ hm).trans hid.1, (hcodE _ hm).trans hid.2⟩
    intro he
    rw [he] at this
    exact not_mem_empty _ this
  have hids : withIdentities E := by
    intro a ha
    have hm := hidM a ha
    have haD := imageObjects_subset hD hF a ha
    have hid := th58 hD haD
    refine ⟨idM D a, mem_Hom.mpr ⟨hm, (hdomE _ hm).trans hid.1, (hcodE _ hm).trans hid.2⟩, ?_⟩
    intro b _
    constructor
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hdg : dom E g = a := (mem_Hom.mp hg).2.1
      have hgi : dom E g = cod E (idM D a) := by rw [hdg, hcodE _ hm, hid.2]
      rw [hcompE g (idM D a) hgM hm hgi]
      exact th22 hD haD (hMsub g hgM) (by rw [← hdomE g hgM]; exact hdg)
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hcg : cod E g = a := (mem_Hom.mp hg).2.2
      have hig : dom E (idM D a) = cod E g := by rw [hcg, hdomE _ hm, hid.1]
      rw [hcompE (idM D a) g hm hgM hig]
      exact th21 hD haD (hMsub g hgM) (by rw [← hcodE g hgM]; exact hcg)
  have hEcat : isCategory E := ⟨hEne, hEnv, hlike, htrans, hassoc, hrefl, hids⟩
  refine ⟨E, ⟨rfl, rfl, rfl, rfl, rfl⟩, hEcat, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => imageObjects_subset hD hF x hx
  · intro a b ha hb f hf
    have hfE := mem_Hom.mp hf
    exact mem_Hom.mpr ⟨hMsub f hfE.1, (hdomE f hfE.1).symm.trans hfE.2.1,
      (hcodE f hfE.1).symm.trans hfE.2.2⟩
  · intro p hp
    exact RELAT_1.th59 p hp
  · intro a ha
    have hm := hidM a ha
    have haD := imageObjects_subset hD hF a ha
    have hid := th58 hD haD
    symm
    apply idM_unique hEcat.2.2.2.2.2.2 ha
      (mem_Hom.mpr ⟨hm, (hdomE _ hm).trans hid.1, (hcodE _ hm).trans hid.2⟩)
    intro b _
    constructor
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hdg : dom E g = a := (mem_Hom.mp hg).2.1
      have hgi : dom E g = cod E (idM D a) := by rw [hdg, hcodE _ hm, hid.2]
      rw [hcompE g (idM D a) hgM hm hgi]
      exact th22 hD haD (hMsub g hgM) (by rw [← hdomE g hgM]; exact hdg)
    · intro g hg
      have hgM : g ∈ M := (mem_Hom.mp hg).1
      have hcg : cod E g = a := (mem_Hom.mp hg).2.2
      have hig : dom E (idM D a) = cod E g := by rw [hcg, hdomE _ hm, hid.1]
      rw [hcompE (idM D a) g hm hgM hig]
      exact th21 hD haD (hMsub g hgM) (by rw [← hcodE g hgM]; exact hcg)

/-- Mizar CAT_5:def 3: Image F. -/
noncomputable def Image (C D : CatStr.{u}) (F : TarskiSet.{u}) : CatStr.{u} := by
  classical
  exact if h : ∃ E : CatStr.{u}, isImageCat C D F E then Classical.choose h else D

theorem imageCat_unique {C D : CatStr.{u}} {F : TarskiSet.{u}} {E1 E2 : CatStr.{u}}
    (h1 : isImageCat C D F E1) (h2 : isImageCat C D F E2) : E1 = E2 :=
  catStr_eq (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm) (h1.2.2.1.trans h2.2.2.1.symm)
    (h1.2.2.2.1.trans h2.2.2.2.1.symm) (h1.2.2.2.2.trans h2.2.2.2.2.symm)

theorem Image_spec {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) :
    isImageCat C D F (Image C D F) ∧ CAT_2.isSubcategory (Image C D F) D := by
  obtain ⟨E, hE, hEsub⟩ := imageCat_exists hC hD hF
  have hex : ∃ E : CatStr.{u}, isImageCat C D F E := ⟨E, hE⟩
  have hIm : Image C D F = Classical.choose hex := by
    unfold Image
    exact dite_eq_left hex
  have hspec := Classical.choose_spec hex
  rw [hIm, imageCat_unique hspec hE]
  exact ⟨hE, hEsub⟩

/-- The image is the least subcategory of D with carrier rng Obj F containing rng F. -/
theorem Image_least {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) {E : CatStr.{u}} (hE : CAT_2.isSubcategory E D)
    (hEO : E.carrier = imageObjects C D F) (hEF : RELAT_1.rng F ⊆ E.carrier') :
    CAT_2.isSubcategory (Image C D F) E := by
  have hs := Image_spec hC hD hF
  have hsp := hs.1
  have hI := hs.2.1
  have hX : E.carrier' ∈ imageCandidates C D F :=
    mem_imageCandidates.mpr ⟨CAT_2.th7 hE, hEF, E, hE, hEO, rfl⟩
  have hMI : (Image C D F).carrier' ⊆ E.carrier' := by
    rw [hsp.2.1]; exact imageMorphs_subset_candidate hX
  have hdomI : ∀ m, m ∈ (Image C D F).carrier' → dom (Image C D F) m = dom E m := by
    intro m hm
    have hmD := CAT_2.th7 hs.2 m hm
    have hmE := hMI m hm
    rw [dom_eq_apply hI, hsp.2.2.1, (CAT_2.th9 hE hmE).1, dom_eq_apply hD]
    exact restrict_apply_eq D.source_fun.1.1 (D.source_fun.2.1 hD.1 ▸ hmD) (hsp.2.1 ▸ hm)
  have hcodI : ∀ m, m ∈ (Image C D F).carrier' → cod (Image C D F) m = cod E m := by
    intro m hm
    have hmD := CAT_2.th7 hs.2 m hm
    have hmE := hMI m hm
    rw [cod_eq_apply hI, hsp.2.2.2.1, (CAT_2.th9 hE hmE).2, cod_eq_apply hD]
    exact restrict_apply_eq D.target_fun.1.1 (D.target_fun.2.1 hD.1 ▸ hmD) (hsp.2.1 ▸ hm)
  refine ⟨hI, ?_, ?_, ?_, ?_⟩
  · rw [hsp.1, hEO]
  · intro a b ha hb f hf
    have hfI := mem_Hom.mp hf
    exact mem_Hom.mpr ⟨hMI f hfI.1, (hdomI f hfI.1).symm.trans hfI.2.1,
      (hcodI f hfI.1).symm.trans hfI.2.2⟩
  · intro p hp
    have hp' := hp
    rw [hsp.2.2.2.2] at hp'
    have hrestr : REALSET1.restrictBinOp D.Comp (imageMorphs C D F) ⊆ D.Comp := RELAT_1.th59
    obtain ⟨q, y, hpq⟩ := D.hComp.1.1 p (hrestr p hp')
    obtain ⟨hin, _⟩ := (RELAT_1.def11 D.Comp
      (ZFMISC_1.product (imageMorphs C D F) (imageMorphs C D F)) q y).mp (hpq ▸ hp')
    obtain ⟨g, f, hg, hf, hqf⟩ := (ZFMISC_1.def2 _ _ _).mp hin
    have hpD : TARSKI.pair q y ∈ D.Comp := hpq ▸ hrestr p hp'
    have hgE : g ∈ E.carrier' := hMI g (hsp.2.1 ▸ hg)
    have hfE : f ∈ E.carrier' := hMI f (hsp.2.1 ▸ hf)
    have hqdom : q ∈ RELAT_1.dom D.Comp := (RELAT_1.dom_iff _ _).mpr ⟨y, hpD⟩
    have hdg : dom D g = cod D f := by
      have := (hD.2.2.1 f g (hsp.2.1 ▸ hf |> fun h => CAT_2.th7 hs.2 f h)
        (hsp.2.1 ▸ hg |> fun h => CAT_2.th7 hs.2 g h)).mp (hqf ▸ hqdom)
      exact this
    have hdgE : dom E g = cod E f := by
      rw [(CAT_2.th9 hE hgE).1, (CAT_2.th9 hE hfE).2]; exact hdg
    have hqE : TARSKI.pair g f ∈ RELAT_1.dom E.Comp := (hE.1.2.2.1 f g hfE hgE).mpr hdgE
    have hpairE : TARSKI.pair (TARSKI.pair g f) (comp E g f) ∈ E.Comp := FUNCT_1.def2.1 hqE
    have hval : y = comp D g f := by
      have := D.hComp.1.2 q y (comp D g f) hpD
        (hqf ▸ FUNCT_1.def2.1 (hqf ▸ hqdom))
      rw [this]
    have hvalE : comp E g f = comp D g f := CAT_2.th11 hD hE hfE hgE hdgE
    rw [hpq, hqf, hval, ← hvalE]
    exact hpairE
  · intro a ha
    have haO : a ∈ imageObjects C D F := hsp.1 ▸ ha
    have hidI : idM (Image C D F) a = idM D a := sub_idM hs.2 ha
    have hidE : idM E a = idM D a := sub_idM hE (hEO ▸ haO)
    rw [hidI, hidE]

/-- Mizar CAT_5:7. -/
theorem th7 {C D E : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    (hE : CAT_2.isSubcategory E D) {F : TarskiSet.{u}} (hF : isFunctor C D F)
    (hrng : RELAT_1.rng F ⊆ E.carrier') : isFunctor C E F := by
  have hFdom : RELAT_1.dom F = C.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hD.2.1
  have hfun : FUNCT_2.isFunctionOf F C.carrier' E.carrier' :=
    FUNCT_2.functionOf_of hF.1.1.1 hFdom hrng
  have hObjdom : RELAT_1.dom (Obj C D F) = C.carrier :=
    FUNCT_2.functionOf_dom_eq (obj_functionOf hD hF) hD.1
  have himg : imageObjects C D F ⊆ E.carrier := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 (obj_functionOf hD hF).1.1.2).mp hy
    have hxC : x ∈ C.carrier := hObjdom ▸ hx
    have hid : idM C x ∈ C.carrier' := idM_mem hC hxC
    have hFid : FUNCT_1.apply F (idM C x) = idM D (FUNCT_1.apply (Obj C D F) x) :=
      th68 hD hF hxC
    have hmem : FUNCT_1.apply F (idM C x) ∈ RELAT_1.rng F :=
      FUNCT_1.th3 hF.1.1.1.2 (hFdom ▸ hid)
    have hfE : idM D (FUNCT_1.apply (Obj C D F) x) ∈ E.carrier' := hrng _ (hFid ▸ hmem)
    have hdE : dom E (idM D (FUNCT_1.apply (Obj C D F) x)) ∈ E.carrier :=
      dom_mem hE.1.1 hfE
    have hobjD : FUNCT_1.apply (Obj C D F) x ∈ D.carrier :=
      FUNCT_2.th5 (obj_functionOf hD hF) hD.1 hxC
    rw [hyx, ← (th58 hD hobjD).1, ← (CAT_2.th9 hE hfE).1]
    exact hdE
  refine th61 hC hfun ?_ ?_ ?_
  · intro c hc
    have hobjD : FUNCT_1.apply (Obj C D F) c ∈ D.carrier :=
      FUNCT_2.th5 (obj_functionOf hD hF) hD.1 hc
    have hobjE : FUNCT_1.apply (Obj C D F) c ∈ E.carrier :=
      himg _ (FUNCT_1.th3 (obj_functionOf hD hF).1.1.2 (hObjdom ▸ hc))
    refine ⟨FUNCT_1.apply (Obj C D F) c, hobjE, ?_⟩
    rw [th68 hD hF hc, ← sub_idM hE hobjE]
  · intro f hf
    have hFf : FUNCT_1.apply F f ∈ E.carrier' := hrng _ (FUNCT_1.th3 hF.1.1.1.2 (hFdom ▸ hf))
    have h63 := th63 hF hf
    constructor
    · rw [h63.1, ← sub_idM hE (by rw [← (CAT_2.th9 hE hFf).1]; exact dom_mem hE.1.1 hFf),
        (CAT_2.th9 hE hFf).1]
    · rw [h63.2, ← sub_idM hE (by rw [← (CAT_2.th9 hE hFf).2]; exact cod_mem hE.1.1 hFf),
        (CAT_2.th9 hE hFf).2]
  · intro f g hf hg hdg
    have h64 := th64 hC hD hF hf hg hdg
    have hgf : comp C g f ∈ C.carrier' := comp_mem ((hC.2.2.1 f g hf hg).mpr hdg)
    have hFg : FUNCT_1.apply F g ∈ E.carrier' := hrng _ (FUNCT_1.th3 hF.1.1.1.2 (hFdom ▸ hg))
    have hFf : FUNCT_1.apply F f ∈ E.carrier' := hrng _ (FUNCT_1.th3 hF.1.1.1.2 (hFdom ▸ hf))
    have hdgE : dom E (FUNCT_1.apply F g) = cod E (FUNCT_1.apply F f) := by
      rw [(CAT_2.th9 hE hFg).1, (CAT_2.th9 hE hFf).2]; exact h64.1
    rw [h64.2, CAT_2.th11 hD hE hFf hFg hdgE]

/-- Mizar CAT_5:8 (unlabeled): F is a functor from C to Image F. -/
theorem th8 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) : isFunctor C (Image C D F) F :=
  th7 hC hD (Image_spec hC hD hF).2 hF (by
    rw [(Image_spec hC hD hF).1.2.1]; exact rng_subset_imageMorphs hC hD hF)

/-- Object maps agree when functors agree. -/
theorem obj_eq_of_eq {C D E : CatStr.{u}} (_hC : isCategory C) (hD : isCategory D)
    (hE : CAT_2.isSubcategory E D) {F G : TarskiSet.{u}}
    (hF : isFunctor C E F) (hG : isFunctor C D G) (hFG : F = G) :
    Obj C E F = Obj C D G := by
  have hOFdom : RELAT_1.dom (Obj C E F) = C.carrier :=
    FUNCT_2.functionOf_dom_eq (obj_functionOf hE.1 hF) hE.1.1
  have hOGdom : RELAT_1.dom (Obj C D G) = C.carrier :=
    FUNCT_2.functionOf_dom_eq (obj_functionOf hD hG) hD.1
  apply FUNCT_1.th2 (obj_functionOf hE.1 hF).1.1 (obj_functionOf hD hG).1.1
    (hOFdom.trans hOGdom.symm)
  intro x hx
  rw [hOFdom] at hx
  have hb : FUNCT_1.apply (Obj C E F) x ∈ E.carrier :=
    FUNCT_2.th5 (obj_functionOf hE.1 hF) hE.1.1 hx
  have hbD : FUNCT_1.apply (Obj C E F) x ∈ D.carrier := CAT_2.th6 hE hb
  have heq : FUNCT_1.apply G (idM C x) = idM D (FUNCT_1.apply (Obj C E F) x) := by
    rw [← hFG, th68 hE.1 hF hx, ← sub_idM hE hb]
  exact (th67 hD hG hx hbD heq).symm

/-- Mizar CAT_5:9. -/
theorem th9 {C D E : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    (hE : CAT_2.isSubcategory E D) {F G : TarskiSet.{u}}
    (hF : isFunctor C E F) (hG : isFunctor C D G) (hFG : F = G) :
    Image C E F = Image C D G := by
  have hObj := obj_eq_of_eq hC hD hE hF hG hFG
  have hS := Image_spec hC hE.1 hF
  have hSD : CAT_2.isSubcategory (Image C E F) D := th4 hD hE hS.2
  have hcar : (Image C E F).carrier = imageObjects C D G := by
    rw [hS.1.1]; unfold imageObjects; rw [hObj]
  have hrng : RELAT_1.rng G ⊆ (Image C E F).carrier' := by
    rw [← hFG, hS.1.2.1]; exact rng_subset_imageMorphs hC hE.1 hF
  have hIG := Image_spec hC hD hG
  -- Image G is least, so Image G ⊆ Image F
  have hle1 : CAT_2.isSubcategory (Image C D G) (Image C E F) :=
    Image_least hC hD hG hSD hcar hrng
  -- conversely Image F ⊆ Image G
  have hle2 : CAT_2.isSubcategory (Image C E F) (Image C D G) := by
    obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hC.1
    have hOGdom : RELAT_1.dom (Obj C D G) = C.carrier :=
      FUNCT_2.functionOf_dom_eq (obj_functionOf hD hG) hD.1
    have hobj : FUNCT_1.apply (Obj C D G) x ∈ imageObjects C D G :=
      FUNCT_1.th3 (obj_functionOf hD hG).1.1.2 (hOGdom ▸ hx)
    have hobjE : FUNCT_1.apply (Obj C D G) x ∈ E.carrier := by
      have h1 : FUNCT_1.apply (Obj C E F) x ∈ imageObjects C E F := by
        unfold imageObjects at hobj ⊢
        rw [hObj]
        exact hobj
      have h2 : FUNCT_1.apply (Obj C E F) x ∈ (Image C E F).carrier := hS.1.1 ▸ h1
      have h3 := CAT_2.th6 hS.2 h2
      have h4 : FUNCT_1.apply (Obj C E F) x = FUNCT_1.apply (Obj C D G) x := by rw [hObj]
      exact h4 ▸ h3
    have hobjT : FUNCT_1.apply (Obj C D G) x ∈ (Image C D G).carrier := by
      rw [hIG.1.1]; exact hobj
    have hmeet : XBOOLE_0.meets (Image C D G).carrier E.carrier := by
      intro hmiss
      have : (Image C D G).carrier ∩ E.carrier = (∅ : TarskiSet.{u}) := hmiss
      have hm : FUNCT_1.apply (Obj C D G) x ∈ (Image C D G).carrier ∩ E.carrier :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨hobjT, hobjE⟩
      rw [this] at hm
      exact not_mem_empty _ hm
    let E1 := meetCat (Image C D G) E
    have hE1E : CAT_2.isSubcategory E1 E :=
      (th6 hD hIG.2.1 hE.1 hIG.2 hE hmeet).2
    have hE1T : CAT_2.isSubcategory E1 (Image C D G) :=
      (th6 hD hIG.2.1 hE.1 hIG.2 hE hmeet).1
    have hsE1 := meetCat_spec hIG.2.1 hE.1 hD hIG.2 hE hobjT hobjE
    have hcarE1 : E1.carrier = imageObjects C E F := by
      show (meetCat (Image C D G) E).carrier = _
      rw [hsE1.1.1, hIG.1.1]
      apply TARSKI.extensionality; intro y
      constructor
      · intro hy
        unfold imageObjects at hy ⊢
        rw [hObj]
        exact ((XBOOLE_0.def4 _ _ _).mp hy).1
      · intro hy
        have hyG : y ∈ imageObjects C D G := by
          unfold imageObjects at hy ⊢
          rw [← hObj]
          exact hy
        refine (XBOOLE_0.def4 _ _ _).mpr ⟨hyG, ?_⟩
        have hy' : y ∈ (Image C E F).carrier := hS.1.1 ▸ hy
        exact CAT_2.th6 hS.2 hy'
    have hrngE1 : RELAT_1.rng F ⊆ E1.carrier' := by
      intro y hy
      show y ∈ (meetCat (Image C D G) E).carrier'
      rw [hsE1.1.2.1]
      refine (XBOOLE_0.def4 _ _ _).mpr ⟨?_, ?_⟩
      · have : y ∈ RELAT_1.rng G := hFG ▸ hy
        have hsub := rng_subset_imageMorphs hC hD hG
        rw [← hIG.1.2.1] at hsub
        exact hsub _ this
      · have hFdom : RELAT_1.dom F = C.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hE.1.2.1
        obtain ⟨z, hz, hyz⟩ := (FUNCT_1.def3 hF.1.1.1.2).mp hy
        rw [hyz]
        exact functor_apply_mem hE.1 hF.1 (hFdom ▸ hz)
    have himg := Image_least hC hE.1 hF hE1E hcarE1 hrngE1
    exact th4 hIG.2.1 hE1T himg
  exact (th3 hIG.2.1 hle2 hle1).symm


-- ============================================================================
-- Categorial sets and categorial categories
-- ============================================================================

/-- Canonical set encoding of a CatStr as [[[[V, E], S], T], Comp]. -/
noncomputable def encodeCat (C : CatStr.{u}) : TarskiSet.{u} :=
  TARSKI.pair (GRAPH_1.encodeGraph C.toMultiGraphStruct) C.Comp

theorem encodeCat_injective {C D : CatStr.{u}} (h : encodeCat C = encodeCat D) : C = D := by
  have h1 := TARSKI.pair_inj.mp h
  have hG := GRAPH_1.encodeGraph_injective h1.1
  have hcar : C.carrier = D.carrier := congrArg (fun G : GRAPH_1.MultiGraphStruct.{u} => G.carrier) hG
  have hcar' : C.carrier' = D.carrier' := congrArg (fun G : GRAPH_1.MultiGraphStruct.{u} => G.carrier') hG
  have hS : C.Source = D.Source := congrArg (fun G : GRAPH_1.MultiGraphStruct.{u} => G.Source) hG
  have hT : C.Target = D.Target := congrArg (fun G : GRAPH_1.MultiGraphStruct.{u} => G.Target) hG
  exact catStr_eq hcar hcar' hS hT h1.2

/-- Decoding of an encoded category. -/
noncomputable def decodeCat (x : TarskiSet.{u}) : CatStr.{u} := by
  classical
  exact if h : ∃ C : CatStr.{u}, isCategory C ∧ x = encodeCat C then Classical.choose h
    else oneCat ∅ ∅

/-- A set is (an encoded) category. -/
def isCatSet (x : TarskiSet.{u}) : Prop :=
  ∃ C : CatStr.{u}, isCategory C ∧ x = encodeCat C

theorem decodeCat_spec {x : TarskiSet.{u}} (hx : isCatSet x) :
    isCategory (decodeCat x) ∧ x = encodeCat (decodeCat x) := by
  have h : ∃ C : CatStr.{u}, isCategory C ∧ x = encodeCat C := hx
  have : decodeCat x = Classical.choose h := by
    unfold decodeCat
    exact dite_eq_left h
  rw [this]
  exact Classical.choose_spec h

theorem decodeCat_encode {C : CatStr.{u}} (hC : isCategory C) :
    decodeCat (encodeCat C) = C := by
  have hs := decodeCat_spec (x := encodeCat C) ⟨C, hC, rfl⟩
  exact (encodeCat_injective hs.2.symm)

theorem encodeCat_isCatSet {C : CatStr.{u}} (hC : isCategory C) : isCatSet (encodeCat C) :=
  ⟨C, hC, rfl⟩

/-- Mizar CAT_5:def 4: IT is categorial. -/
def isCategorialSet (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → isCatSet x

/-- Mizar CAT_5:def 5 (redefinition for non empty sets): same content. -/
theorem def5 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u})) :
    isCategorialSet X ↔ ∀ x, x ∈ X → isCatSet x := Iff.rfl

/-- Registration: there is a categorial non empty set. -/
theorem categorialSet_exists : ∃ X : TarskiSet.{u}, X ≠ (∅ : TarskiSet.{u}) ∧ isCategorialSet X := by
  refine ⟨TARSKI.singleton (encodeCat (oneCat (∅ : TarskiSet.{u}) ∅)), ?_, ?_⟩
  · intro h
    have hm : encodeCat (oneCat (∅ : TarskiSet.{u}) ∅) ∈
        TARSKI.singleton (encodeCat (oneCat (∅ : TarskiSet.{u}) ∅)) := (TARSKI.def1 _ _).mpr rfl
    rw [h] at hm
    exact not_mem_empty _ hm
  · intro x hx
    rw [(TARSKI.def1 _ _).mp hx]
    exact encodeCat_isCatSet (oneCat_isCategory _ _)

/-- Redefinition: an element of a categorial set is a category. -/
theorem element_of_categorial {X : TarskiSet.{u}} (hX : isCategorialSet X) {x : TarskiSet.{u}}
    (hx : x ∈ X) : isCategory (decodeCat x) :=
  (decodeCat_spec (hX x hx)).1

/-- Mizar CAT_5:def 6: C is Categorial. -/
def isCategorial (C : CatStr.{u}) : Prop :=
  isCategorialSet C.carrier ∧
  (∀ a, a ∈ C.carrier → ∀ A, isCatSet A → a = A →
    idM C a = TARSKI.pair (TARSKI.pair A A) (idFunctor (decodeCat A))) ∧
  (∀ m, m ∈ C.carrier' → ∀ A B, isCatSet A → isCatSet B →
    A = dom C m → B = cod C m →
    ∃ F, isFunctor (decodeCat A) (decodeCat B) F ∧ m = TARSKI.pair (TARSKI.pair A B) F) ∧
  (∀ m1 m2, m1 ∈ C.carrier' → m2 ∈ C.carrier' →
    ∀ A B D, isCatSet A → isCatSet B → isCatSet D →
    ∀ F G, isFunctor (decodeCat A) (decodeCat B) F → isFunctor (decodeCat B) (decodeCat D) G →
    m1 = TARSKI.pair (TARSKI.pair A B) F → m2 = TARSKI.pair (TARSKI.pair B D) G →
    comp C m2 m1 = TARSKI.pair (TARSKI.pair A D) (RELAT_1.comp F G))

/-- Registration: Categorial implies with_triple-like_morphisms. -/
theorem categorial_tripleLike {C : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C) :
    withTripleLikeMorphisms C := by
  intro m hm
  have hd : dom C m ∈ C.carrier := dom_mem hC.1 hm
  have hcod : cod C m ∈ C.carrier := cod_mem hC.1 hm
  obtain ⟨F, _, hF⟩ := hc.2.2.1 m hm (dom C m) (cod C m) (hc.1 _ hd) (hc.1 _ hcod) rfl rfl
  exact ⟨F, hF⟩

/-- Mizar CAT_5:10. -/
theorem th10 {C D : CatStr.{u}} (_hC : isCategory C) (_hD : isCategory D) (h : C = D)
    (hc : isCategorial C) : isCategorial D := h ▸ hc

private theorem oneCat_mem_carrier {o m x : TarskiSet.{u}} (hx : x ∈ (oneCat o m).carrier) :
    x = o := (TARSKI.def1 o x).mp hx

private theorem oneCat_mem_morph {o m x : TarskiSet.{u}} (hx : x ∈ (oneCat o m).carrier') :
    x = m := (TARSKI.def1 m x).mp hx

private theorem oneCat_idM {o m : TarskiSet.{u}} : idM (oneCat o m) o = m :=
  oneCat_mem_morph (mem_Hom.mp (th27 (oneCat_isCategory o m) ((TARSKI.def1 o o).mpr rfl))).1

private theorem oneCat_dom {o m f : TarskiSet.{u}} (hf : f ∈ (oneCat o m).carrier') :
    dom (oneCat o m) f = o :=
  oneCat_mem_carrier (dom_mem (oneCat_nonempty o m) hf)

private theorem oneCat_cod {o m f : TarskiSet.{u}} (hf : f ∈ (oneCat o m).carrier') :
    cod (oneCat o m) f = o :=
  oneCat_mem_carrier (cod_mem (oneCat_nonempty o m) hf)

private theorem oneCat_comp {o m : TarskiSet.{u}} :
    comp (oneCat o m) m m = m := by
  have hC := oneCat_isCategory o m
  have ho : o ∈ (oneCat o m).carrier := (TARSKI.def1 o o).mpr rfl
  have hid : idM (oneCat o m) o = m := oneCat_idM
  have h := th30 hC ho
  rw [hid] at h
  exact h

/-- Mizar CAT_5:11: 1Cat(C, [[C,C], id C]) is Categorial, for an encoded category C. -/
theorem th11 {A : CatStr.{u}} (hA : isCategory A) :
    isCategorial (oneCat (encodeCat A)
      (TARSKI.pair (TARSKI.pair (encodeCat A) (encodeCat A)) (idFunctor A))) := by
  let eA := encodeCat A
  let F0 := TARSKI.pair (TARSKI.pair eA eA) (idFunctor A)
  let C := oneCat eA F0
  have hset : isCategorialSet C.carrier := by
    intro x hx
    rw [oneCat_mem_carrier hx]
    exact encodeCat_isCatSet hA
  refine ⟨hset, ?_, ?_, ?_⟩
  · intro a ha D _ haD
    have hae : a = eA := oneCat_mem_carrier ha
    have hDe : D = eA := haD.symm.trans hae
    have hdec : decodeCat D = A := by rw [hDe]; exact decodeCat_encode hA
    rw [hae]
    rw [oneCat_idM, hDe, decodeCat_encode hA]
  · intro m hm D E _ _ hD hE
    have hme : m = F0 := oneCat_mem_morph hm
    have hDe : D = eA := hD.trans (oneCat_dom hm)
    have hEe : E = eA := hE.trans (oneCat_cod hm)
    refine ⟨idFunctor A, ?_, ?_⟩
    · rw [hDe, hEe, decodeCat_encode hA]
      exact idFunctor_isFunctor hA
    · rw [hme, hDe, hEe]
  · intro m1 m2 hm1 hm2 D E G _ _ _ F1 F2 _ _ he1 he2
    have hm1e : m1 = F0 := oneCat_mem_morph hm1
    have hm2e : m2 = F0 := oneCat_mem_morph hm2
    have h1 := TARSKI.pair_inj.mp (hm1e.symm.trans he1)
    have h2 := TARSKI.pair_inj.mp (hm2e.symm.trans he2)
    have hp1 := TARSKI.pair_inj.mp h1.1
    have hp2 := TARSKI.pair_inj.mp h2.1
    have hF1 : idFunctor A = F1 := h1.2
    have hF2 : idFunctor A = F2 := h2.2
    have hGe : G = eA := hp2.2.symm
    have hDe : D = eA := hp1.1.symm
    have hcomp : RELAT_1.comp F1 F2 = idFunctor A := by
      rw [← hF1, ← hF2]
      exact (FUNCT_2.th17 (RELSET_1.th14 A.carrier')).1
    rw [hm1e, hm2e, oneCat_comp, hGe, hDe, hcomp]

/-- Registration: there is a Categorial category. -/
theorem categorial_exists : ∃ C : CatStr.{u}, isCategory C ∧ isCategorial C :=
  ⟨_, oneCat_isCategory _ _, th11 (oneCat_isCategory (∅ : TarskiSet.{u}) ∅)⟩

/-- Mizar CAT_5:12: objects of a Categorial category are categories. -/
theorem th12 {C : CatStr.{u}} (hc : isCategorial C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    isCatSet a := hc.1 a ha

/-- Mizar CAT_5:13. -/
theorem th13 {C : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') : dom C f = MCART_1.fst11 f ∧ cod C f = MCART_1.fst12 f :=
  triple_dom_cod hC (categorial_tripleLike hC hc) hf

/-- Redefinition: m'11 is a category. -/
theorem redef_fst11_category {C : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    {m : TarskiSet.{u}} (hm : m ∈ C.carrier') : isCatSet (MCART_1.fst11 m) := by
  rw [← (th13 hC hc hm).1]
  exact hc.1 _ (dom_mem hC.1 hm)

/-- Redefinition: m'12 is a category. -/
theorem redef_fst12_category {C : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    {m : TarskiSet.{u}} (hm : m ∈ C.carrier') : isCatSet (MCART_1.fst12 m) := by
  rw [← (th13 hC hc hm).2]
  exact hc.1 _ (cod_mem hC.1 hm)


/-- The morphism of a Categorial category is the triple of its domain, codomain and a functor. -/
theorem categorial_morph_form {C : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    {m : TarskiSet.{u}} (hm : m ∈ C.carrier') :
    ∃ F, isFunctor (decodeCat (dom C m)) (decodeCat (cod C m)) F ∧
      m = TARSKI.pair (TARSKI.pair (dom C m) (cod C m)) F :=
  hc.2.2.1 m hm (dom C m) (cod C m) (hc.1 _ (dom_mem hC.1 hm)) (hc.1 _ (cod_mem hC.1 hm)) rfl rfl

/-- Mizar CAT_5:14. -/
theorem th14 {C1 C2 : CatStr.{u}} (hC1 : isCategory C1) (hc1 : isCategorial C1)
    (hC2 : isCategory C2) (hc2 : isCategorial C2)
    (hcar : C1.carrier = C2.carrier) (hM : C1.carrier' = C2.carrier') : C1 = C2 := by
  have hS : C1.Source = C2.Source := by
    apply FUNCT_1.th2 C1.source_fun.1.1 C2.source_fun.1.1
    · rw [C1.source_fun.2.1 hC1.1, C2.source_fun.2.1 hC2.1, hM]
    · intro m hm
      rw [C1.source_fun.2.1 hC1.1] at hm
      have hm2 : m ∈ C2.carrier' := hM ▸ hm
      rw [← dom_eq_apply hC1, ← dom_eq_apply hC2, (th13 hC1 hc1 hm).1, (th13 hC2 hc2 hm2).1]
  have hT : C1.Target = C2.Target := by
    apply FUNCT_1.th2 C1.target_fun.1.1 C2.target_fun.1.1
    · rw [C1.target_fun.2.1 hC1.1, C2.target_fun.2.1 hC2.1, hM]
    · intro m hm
      rw [C1.target_fun.2.1 hC1.1] at hm
      have hm2 : m ∈ C2.carrier' := hM ▸ hm
      rw [← cod_eq_apply hC1, ← cod_eq_apply hC2, (th13 hC1 hc1 hm).2, (th13 hC2 hc2 hm2).2]
  have hdomdc : ∀ g f, g ∈ C1.carrier' → f ∈ C1.carrier' →
      (dom C1 g = cod C1 f ↔ dom C2 g = cod C2 f) := by
    intro g f hg hf
    have hg2 : g ∈ C2.carrier' := hM ▸ hg
    have hf2 : f ∈ C2.carrier' := hM ▸ hf
    rw [(th13 hC1 hc1 hg).1, (th13 hC1 hc1 hf).2, (th13 hC2 hc2 hg2).1, (th13 hC2 hc2 hf2).2]
  have hdomK : RELAT_1.dom C1.Comp = RELAT_1.dom C2.Comp := by
    apply TARSKI.extensionality
    intro p
    constructor
    · intro hp
      obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
      have hdg : dom C1 g = cod C1 f := (hC1.2.2.1 f g hf hg).mp hp
      exact (hC2.2.2.1 f g (hM ▸ hf) (hM ▸ hg)).mpr ((hdomdc g f hg hf).mp hdg)
    · intro hp
      obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
      have hdg : dom C2 g = cod C2 f := (hC2.2.2.1 f g hf hg).mp hp
      have hg1 : g ∈ C1.carrier' := hM ▸ hg
      have hf1 : f ∈ C1.carrier' := hM ▸ hf
      exact (hC1.2.2.1 f g hf1 hg1).mpr ((hdomdc g f hg1 hf1).mpr hdg)
  have hval : ∀ g f, g ∈ C1.carrier' → f ∈ C1.carrier' → dom C1 g = cod C1 f →
      comp C1 g f = comp C2 g f := by
    intro g f hg hf hdg
    obtain ⟨F1, hF1, he1⟩ := categorial_morph_form hC1 hc1 hg
    obtain ⟨F2, hF2, he2⟩ := categorial_morph_form hC1 hc1 hf
    have hmid : dom C1 g = cod C1 f := hdg
    have hg2 : g ∈ C2.carrier' := hM ▸ hg
    have hf2 : f ∈ C2.carrier' := hM ▸ hf
    have hdg2 : dom C2 g = cod C2 f := (hdomdc g f hg hf).mp hdg
    -- rewrite forms using projections equalities across categories
    have e1 : g = TARSKI.pair (TARSKI.pair (dom C1 g) (cod C1 g)) F1 := he1
    have e2 : f = TARSKI.pair (TARSKI.pair (dom C1 f) (cod C1 f)) F2 := he2
    have hcs1 : isCatSet (dom C1 f) := hc1.1 _ (dom_mem hC1.1 hf)
    have hcs2 : isCatSet (cod C1 f) := hc1.1 _ (cod_mem hC1.1 hf)
    have hcs3 : isCatSet (cod C1 g) := hc1.1 _ (cod_mem hC1.1 hg)
    have e2' : f = TARSKI.pair (TARSKI.pair (dom C1 f) (dom C1 g)) F2 := by rw [hmid]; exact e2
    have v1 := hc1.2.2.2 f g hf hg (dom C1 f) (dom C1 g) (cod C1 g) hcs1 (by rw [hmid]; exact hcs2)
      hcs3 F2 F1 (by rw [hmid]; exact hF2) hF1 e2' e1
    have d1 : dom C2 g = dom C1 g := by
      rw [(th13 hC2 hc2 hg2).1, (th13 hC1 hc1 hg).1]
    have c1 : cod C2 g = cod C1 g := by
      rw [(th13 hC2 hc2 hg2).2, (th13 hC1 hc1 hg).2]
    have d2 : dom C2 f = dom C1 f := by
      rw [(th13 hC2 hc2 hf2).1, (th13 hC1 hc1 hf).1]
    have c2 : cod C2 f = cod C1 f := by
      rw [(th13 hC2 hc2 hf2).2, (th13 hC1 hc1 hf).2]
    obtain ⟨G1, hG1, hg1e⟩ := categorial_morph_form hC2 hc2 hg2
    obtain ⟨G2, hG2, hg2e⟩ := categorial_morph_form hC2 hc2 hf2
    have hFG1 : G1 = F1 := by
      have := hg1e.symm.trans e1
      rw [d1, c1] at this
      exact (TARSKI.pair_inj.mp this).2
    have hFG2 : G2 = F2 := by
      have := hg2e.symm.trans e2
      rw [d2, c2] at this
      exact (TARSKI.pair_inj.mp this).2
    have e1b : g = TARSKI.pair (TARSKI.pair (dom C2 g) (cod C2 g)) G1 := hg1e
    have e2b : f = TARSKI.pair (TARSKI.pair (dom C2 f) (cod C2 f)) G2 := hg2e
    have e2b' : f = TARSKI.pair (TARSKI.pair (dom C2 f) (dom C2 g)) G2 := by rw [hdg2]; exact e2b
    have hcs1' : isCatSet (dom C2 f) := hc2.1 _ (dom_mem hC2.1 hf2)
    have hcs2' : isCatSet (cod C2 f) := hc2.1 _ (cod_mem hC2.1 hf2)
    have hcs3' : isCatSet (cod C2 g) := hc2.1 _ (cod_mem hC2.1 hg2)
    have v2 := hc2.2.2.2 f g hf2 hg2 (dom C2 f) (dom C2 g) (cod C2 g) hcs1'
      (by rw [hdg2]; exact hcs2') hcs3' G2 G1 (by rw [hdg2]; exact hG2) hG1 e2b' e1b
    rw [v1, v2, hFG1, hFG2, d2, c1]
  have hK : C1.Comp = C2.Comp := by
    apply FUNCT_1.th2 C1.hComp.1 C2.hComp.1
    · exact hdomK
    · intro p hp
      obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
      have hdg : dom C1 g = cod C1 f := (hC1.2.2.1 f g hf hg).mp hp
      exact hval g f hg hf hdg
  exact catStr_eq hcar hM hS hT hK


/-- Registration: a subcategory of a Categorial category is Categorial. -/
theorem subcategory_categorial {C D : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    (hD : CAT_2.isSubcategory D C) : isCategorial D := by
  have hDc : isCategory D := hD.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hc.1 x (CAT_2.th6 hD hx)
  · intro a ha A hA haA
    have haC : a ∈ C.carrier := CAT_2.th6 hD ha
    rw [hD.2.2.2.2 a ha]
    exact hc.2.1 a haC A hA haA
  · intro m hm A B hA hB hAm hBm
    have hmC : m ∈ C.carrier' := CAT_2.th8 hD hm
    have h9 := CAT_2.th9 hD hm
    exact hc.2.2.1 m hmC A B hA hB (hAm.trans h9.1) (hBm.trans h9.2)
  · intro m1 m2 hm1 hm2 A B E hA hB hE F G hF hG he1 he2
    have hm1C : m1 ∈ C.carrier' := CAT_2.th8 hD hm1
    have hm2C : m2 ∈ C.carrier' := CAT_2.th8 hD hm2
    have h91 := CAT_2.th9 hD hm1
    have h92 := CAT_2.th9 hD hm2
    have hd2 : dom D m2 = B := by
      rw [h92.1, (th13 hC hc hm2C).1, he2, triple_fst11]
    have hc1 : cod D m1 = B := by
      rw [h91.2, (th13 hC hc hm1C).2, he1, triple_fst12]
    have hcomp : dom D m2 = cod D m1 := hd2.trans hc1.symm
    rw [CAT_2.th11 hC hD hm1 hm2 hcomp]
    exact hc.2.2.2 m1 m2 hm1C hm2C A B E hA hB hE F G hF hG he1 he2


/-- Mizar CAT_5:15. -/
theorem th15 {C D : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    (hD : isCategory D) (hd : isCategorial D) (hM : C.carrier' ⊆ D.carrier') :
    CAT_2.isSubcategory C D := by
  have hdomdc : ∀ f, f ∈ C.carrier' → dom C f = dom D f ∧ cod C f = cod D f := by
    intro f hf
    have hfD := hM f hf
    exact ⟨by rw [(th13 hC hc hf).1, (th13 hD hd hfD).1],
      by rw [(th13 hC hc hf).2, (th13 hD hd hfD).2]⟩
  have hcar : C.carrier ⊆ D.carrier := by
    intro x hx
    have hi : idM C x ∈ C.carrier' := idM_mem hC hx
    have hiD := hM _ hi
    have hidx : dom C (idM C x) = x := (mem_Hom.mp (th27 hC hx)).2.1
    have hmem := dom_mem hD.1 hiD
    rw [← (hdomdc _ hi).1, hidx] at hmem
    exact hmem
  have hdomK : RELAT_1.dom C.Comp ⊆ RELAT_1.dom D.Comp := by
    intro p hp
    obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
    have hdg : dom C g = cod C f := (hC.2.2.1 f g hf hg).mp hp
    have hgD := hM g hg
    have hfD := hM f hf
    refine (hD.2.2.1 f g hfD hgD).mpr ?_
    rw [← (hdomdc g hg).1, ← (hdomdc f hf).2]
    exact hdg
  have hval : ∀ g f, g ∈ C.carrier' → f ∈ C.carrier' → dom C g = cod C f →
      comp C g f = comp D g f := by
    intro g f hg hf hdg
    obtain ⟨F1, hF1, he1⟩ := categorial_morph_form hC hc hg
    obtain ⟨F2, hF2, he2⟩ := categorial_morph_form hC hc hf
    have hgD := hM g hg
    have hfD := hM f hf
    have e1 : g = TARSKI.pair (TARSKI.pair (dom C g) (cod C g)) F1 := he1
    have e2 : f = TARSKI.pair (TARSKI.pair (dom C f) (cod C f)) F2 := he2
    have e2' : f = TARSKI.pair (TARSKI.pair (dom C f) (dom C g)) F2 := by rw [hdg]; exact e2
    have hcs1 : isCatSet (dom C f) := hc.1 _ (dom_mem hC.1 hf)
    have hcs2 : isCatSet (cod C f) := hc.1 _ (cod_mem hC.1 hf)
    have hcs3 : isCatSet (cod C g) := hc.1 _ (cod_mem hC.1 hg)
    have v1 := hc.2.2.2 f g hf hg (dom C f) (dom C g) (cod C g) hcs1 (by rw [hdg]; exact hcs2)
      hcs3 F2 F1 (by rw [hdg]; exact hF2) hF1 e2' e1
    obtain ⟨G1, hG1, hg1e⟩ := categorial_morph_form hD hd hgD
    obtain ⟨G2, hG2, hg2e⟩ := categorial_morph_form hD hd hfD
    have d1 : dom D g = dom C g := (hdomdc g hg).1.symm
    have c1 : cod D g = cod C g := (hdomdc g hg).2.symm
    have d2 : dom D f = dom C f := (hdomdc f hf).1.symm
    have c2 : cod D f = cod C f := (hdomdc f hf).2.symm
    have hFG1 : G1 = F1 := by
      have h := hg1e.symm.trans e1
      rw [d1, c1] at h
      exact (TARSKI.pair_inj.mp h).2
    have hFG2 : G2 = F2 := by
      have h := hg2e.symm.trans e2
      rw [d2, c2] at h
      exact (TARSKI.pair_inj.mp h).2
    have hdgD : dom D g = cod D f := by
      rw [d1, c2]; exact hdg
    have e2b' : f = TARSKI.pair (TARSKI.pair (dom D f) (dom D g)) G2 := by
      rw [hdgD]; exact hg2e
    have v2 := hd.2.2.2 f g hfD hgD (dom D f) (dom D g) (cod D g)
      (hd.1 _ (dom_mem hD.1 hfD)) (by rw [hdgD]; exact hd.1 _ (cod_mem hD.1 hfD))
      (hd.1 _ (cod_mem hD.1 hgD)) G2 G1 (by rw [hdgD]; exact hG2) hG1 e2b' hg1e
    rw [v1, v2, hFG1, hFG2, d2, c1]
  refine ⟨hC, hcar, ?_, ?_, ?_⟩
  · intro a b _ _ f hf
    obtain ⟨hfC, hda, hcb⟩ := mem_Hom.mp hf
    have hfD := hM f hfC
    refine mem_Hom.mpr ⟨hfD, ?_, ?_⟩
    · rw [← (hdomdc f hfC).1]; exact hda
    · rw [← (hdomdc f hfC).2]; exact hcb
  · refine (GRFUNC_1.th2 C.hComp.1 D.hComp.1).mpr ⟨hdomK, ?_⟩
    intro p hp
    obtain ⟨g, f, rfl, hg, hf⟩ := dom_comp_pair hp
    have hdg : dom C g = cod C f := (hC.2.2.1 f g hf hg).mp hp
    exact hval g f hg hf hdg
  · intro a ha
    have haC : isCatSet a := hc.1 a ha
    have haD : a ∈ D.carrier := hcar a ha
    rw [hc.2.1 a ha a haC rfl, hd.2.1 a haD a haC rfl]

/-- Mizar CAT_5:def 7: cat a, the category encoded by a. -/
noncomputable def cat (a : TarskiSet.{u}) : CatStr.{u} := decodeCat a

/-- Mizar CAT_5:16. -/
theorem th16 {C : CatStr.{u}} (hc : isCategorial C) {c : TarskiSet.{u}} (_hc : c ∈ C.carrier) :
    encodeCat (cat c) = c :=
  (decodeCat_spec (hc.1 c _hc)).2.symm

/-- Redefinition: m'2 is a functor from cat dom m to cat cod m. -/
theorem redef_snd_functor {C : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    {m : TarskiSet.{u}} (hm : m ∈ C.carrier') :
    isFunctor (cat (dom C m)) (cat (cod C m)) (XTUPLE_0.snd m) := by
  obtain ⟨F, hF, he⟩ := categorial_morph_form hC hc hm
  have hs : XTUPLE_0.snd m = F := by rw [he, triple_snd]
  rw [hs]
  exact hF


/-- Functions belonging to Y. -/
noncomputable def funcPart (Y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation Y (fun b => FUNCT_1.isFunction b))

theorem mem_funcPart {Y b : TarskiSet.{u}} : b ∈ funcPart Y ↔ b ∈ Y ∧ FUNCT_1.isFunction b :=
  Classical.choose_spec (XBOOLE_0.sch_separation Y (fun b => FUNCT_1.isFunction b)) b

/-- Mizar CAT_5:17. -/
theorem th17 (X Y : TarskiSet.{u}) (hXne : X ≠ (∅ : TarskiSet.{u})) (hXc : isCategorialSet X)
    (_hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hcomp : ∀ A B D, A ∈ X → B ∈ X → D ∈ X → ∀ F G,
      isFunctor (decodeCat A) (decodeCat B) F → isFunctor (decodeCat B) (decodeCat D) G →
      F ∈ Y → G ∈ Y → RELAT_1.comp F G ∈ Y)
    (hid : ∀ A, A ∈ X → idFunctor (decodeCat A) ∈ Y) :
    ∃ C : CatStr.{u}, isCategory C ∧ isCategorial C ∧ C.carrier = X ∧
      ∀ A B, A ∈ X → B ∈ X → ∀ F, isFunctor (decodeCat A) (decodeCat B) F →
        (TARSKI.pair (TARSKI.pair A B) F ∈ C.carrier' ↔ F ∈ Y) := by
  let Bs := funcPart Y
  let P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop :=
    fun a b f => isFunctor (decodeCat a) (decodeCat b) f
  let FF : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun g f => RELAT_1.comp f g
  obtain ⟨a0, ha0⟩ := exists_mem_of_ne_empty hXne
  have hBsne : Bs ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hm : idFunctor (decodeCat a0) ∈ Bs :=
      mem_funcPart.mpr ⟨hid a0 ha0, FUNCT_1.id_isFunction _⟩
    rw [h] at hm
    exact not_mem_empty _ hm
  have h1 : ∀ a b c f g, a ∈ X → b ∈ X → c ∈ X → f ∈ Bs → g ∈ Bs →
      P a b f → P b c g → FF g f ∈ Bs ∧ P a c (FF g f) := by
    intro a b c f g ha hb hc hf hg hPf hPg
    have hfY := (mem_funcPart.mp hf).1
    have hgY := (mem_funcPart.mp hg).1
    have hgfY : RELAT_1.comp f g ∈ Y := hcomp a b c ha hb hc f g hPf hPg hfY hgY
    have hfun : FUNCT_1.isFunction (RELAT_1.comp f g) :=
      FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction hPf.1) (FUNCT_2.functionOf_isFunction hPg.1)
    refine ⟨mem_funcPart.mpr ⟨hgfY, hfun⟩, ?_⟩
    exact CAT_1.th73 (decodeCat_spec (hXc a ha)).1 (decodeCat_spec (hXc b hb)).1
      (decodeCat_spec (hXc c hc)).1 hPf hPg
  have h2 : ∀ a, a ∈ X → ∃ f, f ∈ Bs ∧ P a a f ∧
      ∀ b g, b ∈ X → g ∈ Bs → (P a b g → FF g f = g) ∧ (P b a g → FF f g = g) := by
    intro a ha
    have hAcat := (decodeCat_spec (hXc a ha)).1
    refine ⟨idFunctor (decodeCat a), mem_funcPart.mpr ⟨hid a ha, FUNCT_1.id_isFunction _⟩,
      idFunctor_isFunctor hAcat, ?_⟩
    intro b g _ _ 
    constructor
    · intro hPg
      show RELAT_1.comp (idFunctor (decodeCat a)) g = g
      exact (FUNCT_2.th17 (FUNCT_2.functionOf_isRelationOf hPg.1)).1
    · intro hPg
      show RELAT_1.comp g (idFunctor (decodeCat a)) = g
      exact (FUNCT_2.th17 (FUNCT_2.functionOf_isRelationOf hPg.1)).2
  have h3 : ∀ a b c d f g h, a ∈ X → b ∈ X → c ∈ X → d ∈ X → f ∈ Bs → g ∈ Bs → h ∈ Bs →
      P a b f → P b c g → P c d h → FF h (FF g f) = FF (FF h g) f := by
    intro a b c d f g h _ _ _ _ _ _ _ _ _ _
    exact RELAT_1.th36 (P := f) (R := g) (Q := h)
  obtain ⟨C, hC, htri, hcar, hin, hout, hcmp⟩ := sch_CatEx X Bs hXne hBsne P FF h1 h2 h3
  have hcateg : isCategorial C := by
    refine ⟨by rw [hcar]; exact hXc, ?_, ?_, ?_⟩
    · intro a ha D hD haD
      have haX : a ∈ X := hcar ▸ ha
      have hDX : D ∈ X := haD ▸ haX
      have hDcat := (decodeCat_spec hD).1
      have hidB : idFunctor (decodeCat D) ∈ Bs :=
        mem_funcPart.mpr ⟨hid D hDX, FUNCT_1.id_isFunction _⟩
      have hPid : P a a (idFunctor (decodeCat D)) := by rw [haD]; exact idFunctor_isFunctor hDcat
      let Fm := TARSKI.pair (TARSKI.pair a a) (idFunctor (decodeCat D))
      have hFm : Fm ∈ C.carrier' := hin a a _ haX haX hidB hPid
      obtain ⟨b, c, g, hb, hc, hg, hid_eq, hPg⟩ := hout (idM C a) (idM_mem hC ha)
      have hdomid : dom C (idM C a) = a := (mem_Hom.mp (th27 hC ha)).2.1
      have hcodid : cod C (idM C a) = a := (mem_Hom.mp (th27 hC ha)).2.2
      have hb' : b = a := by
        have h := (triple_dom_cod hC htri (idM_mem hC ha)).1
        rw [hdomid, hid_eq, triple_fst11] at h
        exact h.symm
      have hcodF : cod C Fm = a := by
        rw [(triple_dom_cod hC htri hFm).2]
        show MCART_1.fst12 (TARSKI.pair (TARSKI.pair a a) _) = a
        exact triple_fst12
      have hcodF : cod C Fm = a := by
        rw [(triple_dom_cod hC htri hFm).2]
        exact triple_fst12
      have hunit : comp C (idM C a) Fm = Fm :=
        th21 hC ha hFm hcodF
      have hc' : c = a := by
        have h := (triple_dom_cod hC htri (idM_mem hC ha)).2
        rw [hcodid, hid_eq, triple_fst12] at h
        exact h.symm
      have hid_eq' : idM C a = TARSKI.pair (TARSKI.pair a c) g := (congrArg (fun z => TARSKI.pair (TARSKI.pair z c) g) hb'.symm).trans hid_eq.symm |>.symm
      have hval := hcmp Fm (idM C a) a a c (idFunctor (decodeCat D)) g hFm (idM_mem hC ha)
        haX haX hc hidB hg rfl hid_eq'
      have hrel : RELSET_1.isRelationOf g (decodeCat D).carrier' (decodeCat c).carrier' := by
        have h := hPg.1
        rw [hb', haD] at h
        exact FUNCT_2.functionOf_isRelationOf h
      have hgid : RELAT_1.comp (idFunctor (decodeCat D)) g = g := (FUNCT_2.th17 hrel).1
      rw [hunit] at hval
      have hFF : FF g (idFunctor (decodeCat D)) = g := hgid
      rw [hFF, hc'] at hval
      have hg_id : g = idFunctor (decodeCat D) :=
        (TARSKI.pair_inj.mp hval.symm).2
      rw [hid_eq', hc', hg_id, haD]
    · intro m hm A B _ _ hA hB
      obtain ⟨a, b, f, ha, hb, hf, he, hPf⟩ := hout m hm
      have hda : dom C m = a := by rw [(triple_dom_cod hC htri hm).1, he, triple_fst11]
      have hcb : cod C m = b := by rw [(triple_dom_cod hC htri hm).2, he, triple_fst12]
      refine ⟨f, ?_, ?_⟩
      · rw [hA, hB, hda, hcb]; exact hPf
      · rw [hA, hB, hda, hcb]; exact he
    · intro m1 m2 hm1 hm2 A B D _ _ _ F G _ _ he1 he2
      obtain ⟨a1, b1, f1, ha1, hb1, hf1, hm1e, _⟩ := hout m1 hm1
      obtain ⟨a2, b2, f2, ha2, hb2, hf2, hm2e, _⟩ := hout m2 hm2
      have p1 := TARSKI.pair_inj.mp (hm1e.symm.trans he1)
      have p2 := TARSKI.pair_inj.mp (hm2e.symm.trans he2)
      have q1 := TARSKI.pair_inj.mp p1.1
      have q2 := TARSKI.pair_inj.mp p2.1
      have hf1F : f1 = F := p1.2
      have hf2G : f2 = G := p2.2
      have ha1A : a1 = A := q1.1
      have hb2D : b2 = D := q2.2
      have hb1B : b1 = B := q1.2
      have ha2B : a2 = B := q2.1
      have hm2e' : m2 = TARSKI.pair (TARSKI.pair b1 b2) f2 :=
        hm2e.trans (congrArg (fun z => TARSKI.pair (TARSKI.pair z b2) f2) (ha2B.trans hb1B.symm))
      rw [hcmp m1 m2 a1 b1 b2 f1 f2 hm1 hm2 ha1 hb1 hb2 hf1 hf2 hm1e hm2e', hf1F, hf2G, ha1A, hb2D]
  refine ⟨C, hC, hcateg, hcar, ?_⟩
  intro A B hA hB F hF
  constructor
  · intro hm
    obtain ⟨a, b, f, _, _, hf, he, _⟩ := hout _ hm
    have hs : f = F := (triple_snd.symm.trans (congrArg XTUPLE_0.snd he).symm).trans triple_snd
    rw [← hs]
    exact (mem_funcPart.mp hf).1
  · intro hFY
    have hfB : F ∈ Bs := mem_funcPart.mpr ⟨hFY, FUNCT_2.functionOf_isFunction hF.1⟩
    exact hin A B F hA hB hfB hF


/-- Mizar CAT_5:18. -/
theorem th18 (X Y : TarskiSet.{u}) (_hXc : isCategorialSet X) {C1 C2 : CatStr.{u}}
    (hC1 : isCategory C1) (hc1 : isCategorial C1) (hC2 : isCategory C2) (hc2 : isCategorial C2)
    (hcar1 : C1.carrier = X)
    (hm1 : ∀ A B, A ∈ X → B ∈ X → ∀ F, isFunctor (decodeCat A) (decodeCat B) F →
      (TARSKI.pair (TARSKI.pair A B) F ∈ C1.carrier' ↔ F ∈ Y))
    (hcar2 : C2.carrier = X)
    (hm2 : ∀ A B, A ∈ X → B ∈ X → ∀ F, isFunctor (decodeCat A) (decodeCat B) F →
      (TARSKI.pair (TARSKI.pair A B) F ∈ C2.carrier' ↔ F ∈ Y)) :
    C1 = C2 := by
  have hM : C1.carrier' = C2.carrier' := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨F, hF, he⟩ := categorial_morph_form hC1 hc1 hx
      have hd : dom C1 x ∈ X := hcar1 ▸ dom_mem hC1.1 hx
      have hcod : cod C1 x ∈ X := hcar1 ▸ cod_mem hC1.1 hx
      have hFY : F ∈ Y := (hm1 _ _ hd hcod F hF).mp (he ▸ hx)
      have hx2 : TARSKI.pair (TARSKI.pair (dom C1 x) (cod C1 x)) F ∈ C2.carrier' :=
        (hm2 _ _ hd hcod F hF).mpr hFY
      exact he ▸ hx2
    · intro hx
      obtain ⟨F, hF, he⟩ := categorial_morph_form hC2 hc2 hx
      have hd : dom C2 x ∈ X := hcar2 ▸ dom_mem hC2.1 hx
      have hcod : cod C2 x ∈ X := hcar2 ▸ cod_mem hC2.1 hx
      have hFY : F ∈ Y := (hm2 _ _ hd hcod F hF).mp (he ▸ hx)
      have hx1 : TARSKI.pair (TARSKI.pair (dom C2 x) (cod C2 x)) F ∈ C1.carrier' :=
        (hm1 _ _ hd hcod F hF).mpr hFY
      exact he ▸ hx1
  exact th14 hC1 hc1 hC2 hc2 (hcar1.trans hcar2.symm) hM


/-- Mizar CAT_5:def 8: a Categorial category is full. -/
def isFull (C : CatStr.{u}) : Prop :=
  ∀ a b, isCatSet a → isCatSet b → a ∈ C.carrier → b ∈ C.carrier →
    ∀ F, isFunctor (decodeCat a) (decodeCat b) F →
      TARSKI.pair (TARSKI.pair a b) F ∈ C.carrier'

private theorem funct_oneCat_unique {A : CatStr.{u}} {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A.carrier' (TARSKI.singleton (∅ : TarskiSet.{u})))
    (hg : FUNCT_2.isFunctionOf g A.carrier' (TARSKI.singleton (∅ : TarskiSet.{u}))) : f = g :=
  FUNCT_2.th51 hf hg

/-- Registration: there is a full Categorial category. -/
theorem full_categorial_exists :
    ∃ C : CatStr.{u}, isCategory C ∧ isCategorial C ∧ isFull C := by
  let A0 := oneCat (∅ : TarskiSet.{u}) ∅
  let eA := encodeCat A0
  let F0 := TARSKI.pair (TARSKI.pair eA eA) (idFunctor A0)
  let C := oneCat eA F0
  refine ⟨C, oneCat_isCategory _ _, th11 (oneCat_isCategory _ _), ?_⟩
  intro a b _ _ ha hb F hF
  have hae : a = eA := oneCat_mem_carrier ha
  have hbe : b = eA := oneCat_mem_carrier hb
  have hdec : decodeCat eA = A0 := decodeCat_encode (oneCat_isCategory _ _)
  have hF' : isFunctor A0 A0 F := by
    rw [hae, hdec] at hF
    rw [hbe, hdec] at hF
    exact hF
  have hcod : A0.carrier' = TARSKI.singleton (∅ : TarskiSet.{u}) := rfl
  have hdomF : RELAT_1.dom F = A0.carrier' :=
    FUNCT_2.functionOf_dom_eq hF'.1 (oneCat_nonvoid _ _)
  have hdomI : RELAT_1.dom (idFunctor A0) = A0.carrier' :=
    FUNCT_2.functionOf_dom_eq (idFunctor_isFunctor (oneCat_isCategory _ _)).1 (oneCat_nonvoid _ _)
  have hFe : F = idFunctor A0 := by
    apply FUNCT_2.th51 (y := (∅ : TarskiSet.{u}))
    · rw [← hcod]; exact hF'.1
    · rw [← hcod]; exact (idFunctor_isFunctor (oneCat_isCategory _ _)).1
  have hm : TARSKI.pair (TARSKI.pair a b) F = F0 := by
    rw [hae, hbe, hFe]
  rw [hm]
  exact (TARSKI.def1 F0 F0).mpr rfl

/-- The set of second components of morphisms of C. -/
noncomputable def sndSet (C : CatStr.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (Classical.choose (FUNCT_1.sch_Lambda C.carrier' XTUPLE_0.snd))

theorem mem_sndSet {C : CatStr.{u}} {x : TarskiSet.{u}} :
    x ∈ sndSet C ↔ ∃ m, m ∈ C.carrier' ∧ x = XTUPLE_0.snd m := by
  obtain ⟨hG, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda C.carrier' XTUPLE_0.snd)
  unfold sndSet
  rw [FUNCT_1.def3 hG.2]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hdom ▸ hm, happ m (hdom ▸ hm)⟩
  · rintro ⟨m, hm, hx⟩
    have hm' : m ∈ RELAT_1.dom (Classical.choose (FUNCT_1.sch_Lambda C.carrier' XTUPLE_0.snd)) := hdom.symm ▸ hm
    refine ⟨m, hm', ?_⟩
    rw [hx, happ m hm]

/-- Unlabeled CAT_5 theorem: full Categorial categories with the same objects coincide. -/
theorem th19 {C1 C2 : CatStr.{u}} (hC1 : isCategory C1) (hc1 : isCategorial C1) (hf1 : isFull C1)
    (hC2 : isCategory C2) (hc2 : isCategorial C2) (hf2 : isFull C2)
    (hcar : C1.carrier = C2.carrier) : C1 = C2 := by
  let X := C1.carrier
  have hXne : X ≠ (∅ : TarskiSet.{u}) := hC1.1
  have hXc : isCategorialSet X := hc1.1
  let Y := sndSet C1
  have hm1 : ∀ A B, A ∈ X → B ∈ X → ∀ F, isFunctor (decodeCat A) (decodeCat B) F →
      (TARSKI.pair (TARSKI.pair A B) F ∈ C1.carrier' ↔ F ∈ Y) := by
    intro A B hA hB F hF
    have hAa : A ∈ C1.carrier := hA
    have hBb : B ∈ C1.carrier := hB
    have hAc : isCatSet A := hXc A hA
    have hBc : isCatSet B := hXc B hB
    constructor
    · intro hm
      exact mem_sndSet.mpr ⟨_, hm, triple_snd.symm⟩
    · intro _
      exact hf1 A B hAc hBc hAa hBb F hF
  have hm2 : ∀ A B, A ∈ X → B ∈ X → ∀ F, isFunctor (decodeCat A) (decodeCat B) F →
      (TARSKI.pair (TARSKI.pair A B) F ∈ C2.carrier' ↔ F ∈ Y) := by
    intro A B hA hB F hF
    have hAc : isCatSet A := hXc A hA
    have hBc : isCatSet B := hXc B hB
    have hA2 : A ∈ C2.carrier := hcar ▸ hA
    have hB2 : B ∈ C2.carrier := hcar ▸ hB
    constructor
    · intro _
      have hm1' : TARSKI.pair (TARSKI.pair A B) F ∈ C1.carrier' := hf1 A B hAc hBc hA hB F hF
      exact mem_sndSet.mpr ⟨_, hm1', triple_snd.symm⟩
    · intro _
      exact hf2 A B hAc hBc hA2 hB2 F hF
  exact th18 X Y hXc hC1 hc1 hC2 hc2 rfl hm1 hcar.symm hm2


/-- The family of functor sets Funct(a, b) for encoded categories a, b in A. -/
noncomputable def functFamily (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (TARSKI.fraenkel (ZFMISC_1.product A A)
    (fun p Y => Y = CAT_2.Funct (decodeCat (XTUPLE_0.fst p)) (decodeCat (XTUPLE_0.snd p)))
    (fun _ _ _ h1 h2 => h1.trans h2.symm))

theorem mem_functFamily {A Y : TarskiSet.{u}} :
    Y ∈ functFamily A ↔ ∃ a b, a ∈ A ∧ b ∈ A ∧
      Y = CAT_2.Funct (decodeCat a) (decodeCat b) := by
  have h := Classical.choose_spec (TARSKI.fraenkel (ZFMISC_1.product A A)
    (fun p Y => Y = CAT_2.Funct (decodeCat (XTUPLE_0.fst p)) (decodeCat (XTUPLE_0.snd p)))
    (fun _ _ _ h1 h2 => h1.trans h2.symm)) Y
  unfold functFamily
  rw [h]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact ⟨a, b, ha, hb, by rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨TARSKI.pair a b, ZFMISC_1.th87.mpr ⟨ha, hb⟩,
      by rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩

/-- All functors between encoded categories that are elements of A. -/
noncomputable def allFunctors (A : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (functFamily A)

theorem mem_allFunctors {A F : TarskiSet.{u}} :
    F ∈ allFunctors A ↔ ∃ a b, a ∈ A ∧ b ∈ A ∧
      F ∈ CAT_2.Funct (decodeCat a) (decodeCat b) := by
  unfold allFunctors
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Y, hFY, hY⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_functFamily.mp hY
    exact ⟨a, b, ha, hb, hFY⟩
  · rintro ⟨a, b, ha, hb, hF⟩
    exact ⟨_, hF, mem_functFamily.mpr ⟨a, b, ha, hb, rfl⟩⟩

/-- Mizar CAT_5:20. -/
theorem th20 (A : TarskiSet.{u}) (hAne : A ≠ (∅ : TarskiSet.{u})) (hAc : isCategorialSet A) :
    ∃ C : CatStr.{u}, isCategory C ∧ isCategorial C ∧ isFull C ∧ C.carrier = A := by
  let FF := allFunctors A
  obtain ⟨a0, ha0⟩ := exists_mem_of_ne_empty hAne
  have hA0 := (decodeCat_spec (hAc a0 ha0)).1
  have hFFne : FF ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hid : idFunctor (decodeCat a0) ∈ FF :=
      mem_allFunctors.mpr ⟨a0, a0, ha0, ha0,
        (CAT_2.def2 hA0).mpr (idFunctor_isFunctor hA0)⟩
    rw [h] at hid
    exact not_mem_empty _ hid
  have hcomp : ∀ a b c, a ∈ A → b ∈ A → c ∈ A → ∀ F G,
      isFunctor (decodeCat a) (decodeCat b) F → isFunctor (decodeCat b) (decodeCat c) G →
      F ∈ FF → G ∈ FF → RELAT_1.comp F G ∈ FF := by
    intro a b c ha hb hc F G hF hG _ _
    have hc' := (decodeCat_spec (hAc c hc)).1
    exact mem_allFunctors.mpr ⟨a, c, ha, hc, (CAT_2.def2 hc').mpr
      (CAT_1.th73 (decodeCat_spec (hAc a ha)).1 (decodeCat_spec (hAc b hb)).1 hc' hF hG)⟩
  have hid : ∀ a, a ∈ A → idFunctor (decodeCat a) ∈ FF := by
    intro a ha
    have hcat := (decodeCat_spec (hAc a ha)).1
    exact mem_allFunctors.mpr ⟨a, a, ha, ha, (CAT_2.def2 hcat).mpr (idFunctor_isFunctor hcat)⟩
  obtain ⟨C, hC, hc, hcar, hmem⟩ := th17 A FF hAne hAc hFFne hcomp hid
  refine ⟨C, hC, hc, ?_, hcar⟩
  intro a b ha hb hCa hCb F hF
  have haA : a ∈ A := hcar ▸ hCa
  have hbA : b ∈ A := hcar ▸ hCb
  have hFa : isFunctor (decodeCat a) (decodeCat b) F := hF
  have hbcat := (decodeCat_spec hb).1
  have hFF : F ∈ FF := mem_allFunctors.mpr ⟨a, b, haA, hbA, (CAT_2.def2 hbcat).mpr hFa⟩
  exact (hmem a b haA hbA F hFa).mpr hFF

/-- Mizar CAT_5:21. -/
theorem th21 {C D : CatStr.{u}} (hC : isCategory C) (hc : isCategorial C)
    (hD : isCategory D) (hd : isCategorial D) (hfull : isFull D)
    (hcar : C.carrier ⊆ D.carrier) : CAT_2.isSubcategory C D := by
  refine th15 hC hc hD hd ?_
  intro x hx
  obtain ⟨F, hF, he⟩ := categorial_morph_form hC hc hx
  have hd1 : dom C x ∈ C.carrier := dom_mem hC.1 hx
  have hd2 : cod C x ∈ C.carrier := cod_mem hC.1 hx
  have h := hfull (dom C x) (cod C x) (hc.1 _ hd1) (hc.1 _ hd2) (hcar _ hd1) (hcar _ hd2) F hF
  exact he ▸ h


/-- A functor into a subcategory is a functor into the ambient category. -/
theorem functor_to_ambient {C E D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    (hE : CAT_2.isSubcategory E D) {F : TarskiSet.{u}} (hF : isFunctor C E F) :
    isFunctor C D F := by
  have hrng : RELAT_1.rng F ⊆ E.carrier' := FUNCT_2.functionOf_rng_sub hF.1
  have heq : RELAT_1.comp F (CAT_2.incl E) = F :=
    RELAT_1.th53 hF.1.1.1.1 hrng
  have h := CAT_1.th73 hC hE.1 hD hF (CAT_2.th13 hD hE)
  rw [CAT_2.incl] at heq
  rw [heq] at h
  exact h

/-- Unlabeled CAT_5 theorem: images of equal functors into Categorial categories agree. -/
theorem th22 {C D1 D2 : CatStr.{u}} (hC : isCategory C) (hD1 : isCategory D1)
    (hc1 : isCategorial D1) (hD2 : isCategory D2) (hc2 : isCategorial D2)
    {F1 F2 : TarskiSet.{u}} (hF1 : isFunctor C D1 F1) (hF2 : isFunctor C D2 F2)
    (hF : F1 = F2) : Image C D1 F1 = Image C D2 F2 := by
  let DD := D1.carrier ∪ D2.carrier
  have hDDne : DD ≠ (∅ : TarskiSet.{u}) := by
    intro h
    obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hD1.1
    have hx' : x ∈ DD := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
    rw [h] at hx'
    exact not_mem_empty _ hx'
  have hDDc : isCategorialSet DD := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with h | h
    · exact hc1.1 x h
    · exact hc2.1 x h
  obtain ⟨D, hD, hd, hfull, hcarD⟩ := th20 DD hDDne hDDc
  have hsub1 : CAT_2.isSubcategory D1 D :=
    th21 hD1 hc1 hD hd hfull (by
      rw [hcarD]; intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
  have hsub2 : CAT_2.isSubcategory D2 D :=
    th21 hD2 hc2 hD hd hfull (by
      rw [hcarD]; intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx))
  have h1 := th9 hC hD hsub1 hF1 (functor_to_ambient hC hD hsub1 hF1) rfl
  have h2 := th9 hC hD hsub2 hF2 (functor_to_ambient hC hD hsub2 hF2) rfl
  rw [h1, h2, hF]


-- ============================================================================
-- Slice categories
-- ============================================================================

/-- Mizar CAT_5:def 9: Hom o = Target"{o}. -/
noncomputable def HomTo (C : CatStr.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.Coim C.Target o

/-- Mizar CAT_5:def 10: o Hom = Source"{o}. -/
noncomputable def HomFrom (C : CatStr.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.Coim C.Source o

/-- Mizar CAT_5:23. -/
theorem th23 {C : CatStr.{u}} (hC : isCategory C) {a f : TarskiSet.{u}}
    (_ha : a ∈ C.carrier) (hf : f ∈ C.carrier') : f ∈ HomTo C a ↔ cod C f = a := by
  have h := FUNCT_2.th38 C.target_fun hC.1 (Q := TARSKI.singleton a) (x := f)
  unfold HomTo RELAT_1.Coim
  rw [h, ← cod_eq_apply hC]
  exact ⟨fun hx => (TARSKI.def1 a _).mp hx.2, fun hx => ⟨hf, (TARSKI.def1 a _).mpr hx⟩⟩

/-- Mizar CAT_5:24. -/
theorem th24 {C : CatStr.{u}} (hC : isCategory C) {a f : TarskiSet.{u}}
    (_ha : a ∈ C.carrier) (hf : f ∈ C.carrier') : f ∈ HomFrom C a ↔ dom C f = a := by
  have h := FUNCT_2.th38 C.source_fun hC.1 (Q := TARSKI.singleton a) (x := f)
  unfold HomFrom RELAT_1.Coim
  rw [h, ← dom_eq_apply hC]
  exact ⟨fun hx => (TARSKI.def1 a _).mp hx.2, fun hx => ⟨hf, (TARSKI.def1 a _).mpr hx⟩⟩

theorem invimage_subset_dom (R Y : TarskiSet.{u}) : RELAT_1.invimage R Y ⊆ RELAT_1.dom R := by
  intro x hx
  obtain ⟨y, hp, _⟩ := (RELAT_1.def14 R Y x).mp hx
  exact (RELAT_1.dom_iff R x).mpr ⟨y, hp⟩

theorem HomTo_subset {C : CatStr.{u}} (hC : isCategory C) (o : TarskiSet.{u}) :
    HomTo C o ⊆ C.carrier' := by
  intro x hx
  have hd := invimage_subset_dom C.Target (TARSKI.singleton o) x hx
  rw [C.target_fun.2.1 hC.1] at hd
  exact hd

theorem HomFrom_subset {C : CatStr.{u}} (hC : isCategory C) (o : TarskiSet.{u}) :
    HomFrom C o ⊆ C.carrier' := by
  intro x hx
  have hd := invimage_subset_dom C.Source (TARSKI.singleton o) x hx
  rw [C.source_fun.2.1 hC.1] at hd
  exact hd


/-- Registration: Hom o is non empty. -/
theorem HomTo_nonempty {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) : HomTo C o ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : idM C o ∈ HomTo C o := (th23 hC ho (idM_mem hC ho)).mpr (mem_Hom.mp (th27 hC ho)).2.2
  rw [h] at hm
  exact not_mem_empty _ hm

/-- Registration: o Hom is non empty. -/
theorem HomFrom_nonempty {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) : HomFrom C o ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : idM C o ∈ HomFrom C o := (th24 hC ho (idM_mem hC ho)).mpr (mem_Hom.mp (th27 hC ho)).2.1
  rw [h] at hm
  exact not_mem_empty _ hm

/-- Unlabeled CAT_5 theorem: Hom(a, b) = (a Hom) ∩ (Hom b). -/
theorem th25 {C : CatStr.{u}} (hC : isCategory C) {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    Hom C a b = HomFrom C a ∩ HomTo C b := by
  apply TARSKI.extensionality
  intro x
  constructor
  · intro hx
    obtain ⟨hm, hd, hc⟩ := mem_Hom.mp hx
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨(th24 hC ha hm).mpr hd, (th23 hC hb hm).mpr hc⟩
  · intro hx
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    have hm := HomFrom_subset hC a x h1
    exact mem_Hom.mpr ⟨hm, (th24 hC ha hm).mp h1, (th23 hC hb hm).mp h2⟩

/-- Unlabeled CAT_5 theorem. -/
theorem th26 {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    f ∈ HomFrom C (dom C f) ∧ f ∈ HomTo C (cod C f) :=
  ⟨(th24 hC (dom_mem hC.1 hf) hf).mpr rfl, (th23 hC (cod_mem hC.1 hf) hf).mpr rfl⟩

/-- Mizar CAT_5:27. -/
theorem th27' {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ HomTo C (dom C f)) :
    comp C f g ∈ HomTo C (cod C f) := by
  have hgM := HomTo_subset hC _ g hg
  have hcg : cod C g = dom C f := (th23 hC (dom_mem hC.1 hf) hgM).mp hg
  have hcomp : dom C f = cod C g := hcg.symm
  have hmem : comp C f g ∈ C.carrier' := comp_mem ((hC.2.2.1 g f hgM hf).mpr hcomp)
  have hcod : cod C (comp C f g) = cod C f := (CAT_1.th17 hC hgM hf hcomp).2
  exact (th23 hC (cod_mem hC.1 hf) hmem).mpr hcod

/-- Mizar CAT_5:28. -/
theorem th28' {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ HomFrom C (cod C f)) :
    comp C g f ∈ HomFrom C (dom C f) := by
  have hgM := HomFrom_subset hC _ g hg
  have hdg : dom C g = cod C f := (th24 hC (cod_mem hC.1 hf) hgM).mp hg
  have hmem : comp C g f ∈ C.carrier' := comp_mem ((hC.2.2.1 f g hf hgM).mpr hdg)
  have hdom : dom C (comp C g f) = dom C f := (CAT_1.th17 hC hf hgM hdg).1
  exact (th24 hC (dom_mem hC.1 hf) hmem).mpr hdom


/-- Predicate for the slice category over o: dom b = cod f and a = b (*) f. -/
def slicePred (C : CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  dom C b = cod C f ∧ a = comp C b f

/-- Predicate for the co-slice category under o: dom f = cod a and f (*) a = b. -/
def coslicePred (C : CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  dom C f = cod C a ∧ comp C f a = b

/-- Specification of the slice category C-SliceCat(o). -/
def isSliceCat (C : CatStr.{u}) (o : TarskiSet.{u}) (S : CatStr.{u}) : Prop :=
  S.carrier = HomTo C o ∧
  (∀ a b f, a ∈ HomTo C o → b ∈ HomTo C o → f ∈ C.carrier' → slicePred C a b f →
    TARSKI.pair (TARSKI.pair a b) f ∈ S.carrier') ∧
  (∀ m, m ∈ S.carrier' → ∃ a b f, a ∈ HomTo C o ∧ b ∈ HomTo C o ∧ f ∈ C.carrier' ∧
    m = TARSKI.pair (TARSKI.pair a b) f ∧ slicePred C a b f) ∧
  (∀ m1 m2 a1 a2 a3 f1 f2, m1 ∈ S.carrier' → m2 ∈ S.carrier' →
    a1 ∈ HomTo C o → a2 ∈ HomTo C o → a3 ∈ HomTo C o → f1 ∈ C.carrier' → f2 ∈ C.carrier' →
    m1 = TARSKI.pair (TARSKI.pair a1 a2) f1 → m2 = TARSKI.pair (TARSKI.pair a2 a3) f2 →
    comp S m2 m1 = TARSKI.pair (TARSKI.pair a1 a3) (comp C f2 f1))

/-- Specification of the co-slice category o-SliceCat(C). -/
def isCosliceCat (C : CatStr.{u}) (o : TarskiSet.{u}) (S : CatStr.{u}) : Prop :=
  S.carrier = HomFrom C o ∧
  (∀ a b f, a ∈ HomFrom C o → b ∈ HomFrom C o → f ∈ C.carrier' → coslicePred C a b f →
    TARSKI.pair (TARSKI.pair a b) f ∈ S.carrier') ∧
  (∀ m, m ∈ S.carrier' → ∃ a b f, a ∈ HomFrom C o ∧ b ∈ HomFrom C o ∧ f ∈ C.carrier' ∧
    m = TARSKI.pair (TARSKI.pair a b) f ∧ coslicePred C a b f) ∧
  (∀ m1 m2 a1 a2 a3 f1 f2, m1 ∈ S.carrier' → m2 ∈ S.carrier' →
    a1 ∈ HomFrom C o → a2 ∈ HomFrom C o → a3 ∈ HomFrom C o →
    f1 ∈ C.carrier' → f2 ∈ C.carrier' →
    m1 = TARSKI.pair (TARSKI.pair a1 a2) f1 → m2 = TARSKI.pair (TARSKI.pair a2 a3) f2 →
    comp S m2 m1 = TARSKI.pair (TARSKI.pair a1 a3) (comp C f2 f1))

theorem sliceCat_exists {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) :
    ∃ S : CatStr.{u}, isCategory S ∧ withTripleLikeMorphisms S ∧ isSliceCat C o S := by
  let A := HomTo C o
  let B := C.carrier'
  have hAne : A ≠ (∅ : TarskiSet.{u}) := HomTo_nonempty hC ho
  have hBne : B ≠ (∅ : TarskiSet.{u}) := hC.2.1
  have hAM : ∀ x, x ∈ A → x ∈ C.carrier' := fun x hx => HomTo_subset hC o x hx
  have hcodA : ∀ x, x ∈ A → cod C x = o := fun x hx => (th23 hC ho (hAM x hx)).mp hx
  have h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A → f ∈ B → g ∈ B →
      slicePred C a b f → slicePred C b c g → comp C g f ∈ B ∧ slicePred C a c (comp C g f) := by
    intro a b c f g _ hb _ hf hg hPf hPg
    have hbM := hAM b hb
    have hcM := hAM c (by assumption)
    have hdg : dom C g = cod C f := by
      have h1 := (CAT_1.th17 hC hg hcM hPg.1).1
      rw [← hPg.2] at h1
      exact h1.symm.trans hPf.1
    have hgf : comp C g f ∈ C.carrier' := comp_mem ((hC.2.2.1 f g hf hg).mpr hdg)
    refine ⟨hgf, ?_, ?_⟩
    · rw [(CAT_1.th17 hC hf hg hdg).2]; exact hPg.1
    · rw [hPf.2, hPg.2]
      exact (CAT_1.th18 hC hf hg hcM hPg.1 hdg).symm
  have h2 : ∀ a, a ∈ A → ∃ f, f ∈ B ∧ slicePred C a a f ∧
      ∀ b g, b ∈ A → g ∈ B →
        (slicePred C a b g → comp C g f = g) ∧ (slicePred C b a g → comp C f g = g) := by
    intro a ha
    have haM := hAM a ha
    have hda : dom C a ∈ C.carrier := dom_mem hC.1 haM
    have hid := idM_mem hC hda
    have hidsp := CAT_1.th58 hC hda
    refine ⟨idM C (dom C a), hid, ⟨hidsp.2.symm, ?_⟩, ?_⟩
    · exact (CAT_1.th22 hC hda haM rfl).symm
    · intro b g hb hg
      have hbM := hAM b hb
      constructor
      · intro hP
        have hdg : dom C a = dom C g := by
          have h := (CAT_1.th17 hC hg hbM hP.1).1
          rw [← hP.2] at h
          exact h
        exact CAT_1.th22 hC hda hg hdg.symm
      · intro hP
        have hcg : cod C g = dom C a := hP.1.symm
        exact CAT_1.th21 hC hda hg hcg
  have h3 : ∀ a b c d f g h, a ∈ A → b ∈ A → c ∈ A → d ∈ A → f ∈ B → g ∈ B → h ∈ B →
      slicePred C a b f → slicePred C b c g → slicePred C c d h →
      comp C h (comp C g f) = comp C (comp C h g) f := by
    intro a b c d f g h _ hb hc _ hf hg hh hPf hPg hPh
    have hbM := hAM b hb
    have hcM := hAM c hc
    have hcM := hAM c (by assumption)
    have hdg : dom C g = cod C f := by
      have h1 := (CAT_1.th17 hC hg hcM hPg.1).1
      rw [← hPg.2] at h1
      exact h1.symm.trans hPf.1
    have hdh : dom C h = cod C g := by
      have h1 := (CAT_1.th17 hC hh (hAM d (by assumption)) hPh.1).1
      rw [← hPh.2] at h1
      exact h1.symm.trans hPg.1
    exact CAT_1.th18 hC hf hg hh hdh hdg
  obtain ⟨S, hS, htri, hcar, hin, hout, hcmp⟩ :=
    sch_CatEx A B hAne hBne (slicePred C) (fun g f => comp C g f) h1 h2 h3
  exact ⟨S, hS, htri, hcar, hin, hout, hcmp⟩


theorem sliceCat_unique {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (_ho : o ∈ C.carrier) {S1 S2 : CatStr.{u}}
    (h1 : isCategory S1) (ht1 : withTripleLikeMorphisms S1) (hs1 : isSliceCat C o S1)
    (h2 : isCategory S2) (ht2 : withTripleLikeMorphisms S2) (hs2 : isSliceCat C o S2) :
    S1 = S2 := by
  have hunit : ∀ a, a ∈ HomTo C o → ∃ f, f ∈ C.carrier' ∧ slicePred C a a f ∧
      ∀ b g, b ∈ HomTo C o → g ∈ C.carrier' →
        (slicePred C a b g → comp C g f = g) ∧ (slicePred C b a g → comp C f g = g) := by
    intro a ha
    have haM := HomTo_subset hC o a ha
    have hda : dom C a ∈ C.carrier := dom_mem hC.1 haM
    refine ⟨idM C (dom C a), idM_mem hC hda, ⟨(CAT_1.th58 hC hda).2.symm, ?_⟩, ?_⟩
    · exact (CAT_1.th22 hC hda haM rfl).symm
    · intro b g hb hg
      have hbM := HomTo_subset hC o b hb
      constructor
      · intro hP
        have hdg : dom C a = dom C g := by
          have h := (CAT_1.th17 hC hg hbM hP.1).1
          rw [← hP.2] at h
          exact h
        exact CAT_1.th22 hC hda hg hdg.symm
      · intro hP
        exact CAT_1.th21 hC hda hg hP.1.symm
  exact sch_CatUniq (HomTo C o) C.carrier' (slicePred C) (fun g f => comp C g f)
    h1 ht1 h2 ht2 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2
    hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2 hunit

/-- Mizar CAT_5:def 11: C-SliceCat(o). -/
noncomputable def SliceCat (C : CatStr.{u}) (o : TarskiSet.{u}) : CatStr.{u} := by
  classical
  exact if h : ∃ S : CatStr.{u}, isCategory S ∧ withTripleLikeMorphisms S ∧ isSliceCat C o S
    then Classical.choose h else C

theorem SliceCat_spec {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) :
    isCategory (SliceCat C o) ∧ withTripleLikeMorphisms (SliceCat C o) ∧
      isSliceCat C o (SliceCat C o) := by
  obtain ⟨S, hS⟩ := sliceCat_exists hC ho
  have hex : ∃ S : CatStr.{u}, isCategory S ∧ withTripleLikeMorphisms S ∧ isSliceCat C o S :=
    ⟨S, hS⟩
  have h : SliceCat C o = Classical.choose hex := by
    unfold SliceCat
    exact dite_eq_left hex
  rw [h]
  exact Classical.choose_spec hex


theorem cosliceCat_exists {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) :
    ∃ S : CatStr.{u}, isCategory S ∧ withTripleLikeMorphisms S ∧ isCosliceCat C o S := by
  let A := HomFrom C o
  let B := C.carrier'
  have hAne : A ≠ (∅ : TarskiSet.{u}) := HomFrom_nonempty hC ho
  have hBne : B ≠ (∅ : TarskiSet.{u}) := hC.2.1
  have hAM : ∀ x, x ∈ A → x ∈ C.carrier' := fun x hx => HomFrom_subset hC o x hx
  have h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A → f ∈ B → g ∈ B →
      coslicePred C a b f → coslicePred C b c g → comp C g f ∈ B ∧ coslicePred C a c (comp C g f) := by
    intro a b c f g ha _ _ hf hg hPf hPg
    have haM := hAM a ha
    have hdg : dom C g = cod C f := by
      have h1 := (CAT_1.th17 hC haM hf hPf.1).2
      rw [hPf.2] at h1
      exact hPg.1.trans h1
    have hgf : comp C g f ∈ C.carrier' := comp_mem ((hC.2.2.1 f g hf hg).mpr hdg)
    refine ⟨hgf, ?_, ?_⟩
    · rw [(CAT_1.th17 hC hf hg hdg).1]; exact hPf.1
    · rw [← hPg.2, ← hPf.2]
      exact (CAT_1.th18 hC haM hf hg hdg hPf.1).symm
  have h2 : ∀ a, a ∈ A → ∃ f, f ∈ B ∧ coslicePred C a a f ∧
      ∀ b g, b ∈ A → g ∈ B →
        (coslicePred C a b g → comp C g f = g) ∧ (coslicePred C b a g → comp C f g = g) := by
    intro a ha
    have haM := hAM a ha
    have hca : cod C a ∈ C.carrier := cod_mem hC.1 haM
    refine ⟨idM C (cod C a), idM_mem hC hca, ⟨(CAT_1.th58 hC hca).1, ?_⟩, ?_⟩
    · exact CAT_1.th21 hC hca haM rfl
    · intro b g hb hg
      have hbM := hAM b hb
      constructor
      · intro hP
        exact CAT_1.th22 hC hca hg hP.1
      · intro hP
        have hcg : cod C g = cod C a := by
          have h := (CAT_1.th17 hC hbM hg hP.1).2
          rw [hP.2] at h
          exact h.symm
        exact CAT_1.th21 hC hca hg hcg
  have h3 : ∀ a b c d f g h, a ∈ A → b ∈ A → c ∈ A → d ∈ A → f ∈ B → g ∈ B → h ∈ B →
      coslicePred C a b f → coslicePred C b c g → coslicePred C c d h →
      comp C h (comp C g f) = comp C (comp C h g) f := by
    intro a b c d f g h ha hb _ _ hf hg hh hPf hPg hPh
    have haM := hAM a ha
    have hbM := hAM b hb
    have hdg : dom C g = cod C f := by
      have h1 := (CAT_1.th17 hC haM hf hPf.1).2
      rw [hPf.2] at h1
      exact hPg.1.trans h1
    have hdh : dom C h = cod C g := by
      have h1 := (CAT_1.th17 hC hbM hg hPg.1).2
      rw [hPg.2] at h1
      exact hPh.1.trans h1
    exact CAT_1.th18 hC hf hg hh hdh hdg
  obtain ⟨S, hS, htri, hcar, hin, hout, hcmp⟩ :=
    sch_CatEx A B hAne hBne (coslicePred C) (fun g f => comp C g f) h1 h2 h3
  exact ⟨S, hS, htri, hcar, hin, hout, hcmp⟩

theorem cosliceCat_unique {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (_ho : o ∈ C.carrier) {S1 S2 : CatStr.{u}}
    (h1 : isCategory S1) (ht1 : withTripleLikeMorphisms S1) (hs1 : isCosliceCat C o S1)
    (h2 : isCategory S2) (ht2 : withTripleLikeMorphisms S2) (hs2 : isCosliceCat C o S2) :
    S1 = S2 := by
  have hunit : ∀ a, a ∈ HomFrom C o → ∃ f, f ∈ C.carrier' ∧ coslicePred C a a f ∧
      ∀ b g, b ∈ HomFrom C o → g ∈ C.carrier' →
        (coslicePred C a b g → comp C g f = g) ∧ (coslicePred C b a g → comp C f g = g) := by
    intro a ha
    have haM := HomFrom_subset hC o a ha
    have hca : cod C a ∈ C.carrier := cod_mem hC.1 haM
    refine ⟨idM C (cod C a), idM_mem hC hca, ⟨(CAT_1.th58 hC hca).1, ?_⟩, ?_⟩
    · exact CAT_1.th21 hC hca haM rfl
    · intro b g hb hg
      have hbM := HomFrom_subset hC o b hb
      constructor
      · intro hP
        exact CAT_1.th22 hC hca hg hP.1
      · intro hP
        have hcg : cod C g = cod C a := by
          have h := (CAT_1.th17 hC hbM hg hP.1).2
          rw [hP.2] at h
          exact h.symm
        exact CAT_1.th21 hC hca hg hcg
  exact sch_CatUniq (HomFrom C o) C.carrier' (coslicePred C) (fun g f => comp C g f)
    h1 ht1 h2 ht2 hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2
    hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2 hunit

/-- Mizar CAT_5:def 12: o-SliceCat(C). -/
noncomputable def CoSliceCat (C : CatStr.{u}) (o : TarskiSet.{u}) : CatStr.{u} := by
  classical
  exact if h : ∃ S : CatStr.{u}, isCategory S ∧ withTripleLikeMorphisms S ∧ isCosliceCat C o S
    then Classical.choose h else C

theorem CoSliceCat_spec {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) :
    isCategory (CoSliceCat C o) ∧ withTripleLikeMorphisms (CoSliceCat C o) ∧
      isCosliceCat C o (CoSliceCat C o) := by
  obtain ⟨S, hS⟩ := cosliceCat_exists hC ho
  have hex : ∃ S : CatStr.{u}, isCategory S ∧ withTripleLikeMorphisms S ∧ isCosliceCat C o S :=
    ⟨S, hS⟩
  have h : CoSliceCat C o = Classical.choose hex := by
    unfold CoSliceCat
    exact dite_eq_left hex
  rw [h]
  exact Classical.choose_spec hex


/-- Redefinitions for morphisms of C-SliceCat(o). -/
theorem slice_components {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) {m : TarskiSet.{u}} (hm : m ∈ (SliceCat C o).carrier') :
    MCART_1.fst11 m ∈ HomTo C o ∧ MCART_1.fst12 m ∈ HomTo C o ∧
      XTUPLE_0.snd m ∈ C.carrier' ∧
      m = TARSKI.pair (TARSKI.pair (MCART_1.fst11 m) (MCART_1.fst12 m)) (XTUPLE_0.snd m) ∧
      slicePred C (MCART_1.fst11 m) (MCART_1.fst12 m) (XTUPLE_0.snd m) := by
  obtain ⟨a, b, f, ha, hb, hf, he, hP⟩ := (SliceCat_spec hC ho).2.2.2.2.1 m hm
  subst he
  rw [triple_fst11, triple_fst12, triple_snd]
  exact ⟨ha, hb, hf, rfl, hP⟩

/-- Mizar CAT_5:29. -/
theorem th29 {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier)
    {m : TarskiSet.{u}} (hm : m ∈ (SliceCat C o).carrier') :
    m = TARSKI.pair (TARSKI.pair (MCART_1.fst11 m) (MCART_1.fst12 m)) (XTUPLE_0.snd m) ∧
    dom C (MCART_1.fst12 m) = cod C (XTUPLE_0.snd m) ∧
    MCART_1.fst11 m = comp C (MCART_1.fst12 m) (XTUPLE_0.snd m) ∧
    dom (SliceCat C o) m = MCART_1.fst11 m ∧ cod (SliceCat C o) m = MCART_1.fst12 m := by
  have hs := SliceCat_spec hC ho
  have hc := slice_components hC ho hm
  have hdc := triple_dom_cod hs.1 hs.2.1 hm
  exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hdc.1, hdc.2⟩

/-- Mizar CAT_5:30. -/
theorem th30 {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier)
    {f : TarskiSet.{u}} (hf : f ∈ HomTo C o) {a : TarskiSet.{u}}
    (ha : a ∈ (SliceCat C o).carrier) (haf : a = f) :
    idM (SliceCat C o) a =
      TARSKI.pair (TARSKI.pair a a) (idM C (dom C f)) := by
  have hs := SliceCat_spec hC ho
  have hS := hs.1
  have htri := hs.2.1
  have hspec := hs.2.2
  have hfM := HomTo_subset hC o f hf
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hfM
  have hidf := idM_mem hC hdf
  have hcodid : cod C (idM C (dom C f)) = dom C f := (CAT_1.th58 hC hdf).2
  have hunit : comp C f (idM C (dom C f)) = f := CAT_1.th22 hC hdf hfM rfl
  let h := TARSKI.pair (TARSKI.pair f f) (idM C (dom C f))
  have hh : h ∈ (SliceCat C o).carrier' :=
    hspec.2.1 f f _ hf hf hidf ⟨hcodid.symm, hunit.symm⟩
  obtain ⟨b, c, g, hb, hc, hg, hid_eq, hPg⟩ := hspec.2.2.1 (idM (SliceCat C o) a)
    (idM_mem hS ha)
  have hdomid : dom (SliceCat C o) (idM (SliceCat C o) a) = a :=
    (mem_Hom.mp (CAT_1.th27 hS ha)).2.1
  have hcodidS : cod (SliceCat C o) (idM (SliceCat C o) a) = a :=
    (mem_Hom.mp (CAT_1.th27 hS ha)).2.2
  have hb' : b = a := by
    have h := (triple_dom_cod hS htri (idM_mem hS ha)).1
    rw [hdomid, hid_eq, triple_fst11] at h
    exact h.symm
  have hc' : c = a := by
    have h := (triple_dom_cod hS htri (idM_mem hS ha)).2
    rw [hcodidS, hid_eq, triple_fst12] at h
    exact h.symm
  have hdomh : dom (SliceCat C o) h = a := by
    rw [(triple_dom_cod hS htri hh).1]
    show MCART_1.fst11 (TARSKI.pair (TARSKI.pair f f) _) = a
    rw [triple_fst11, ← haf]
  have hright : comp (SliceCat C o) h (idM (SliceCat C o) a) = h :=
    CAT_1.th22 hS ha hh hdomh
  have hid_eq' : idM (SliceCat C o) a = TARSKI.pair (TARSKI.pair a a) g := by
    rw [hb', hc'] at hid_eq
    exact hid_eq
  have hh' : h = TARSKI.pair (TARSKI.pair a f) (idM C (dom C f)) := by
    show TARSKI.pair (TARSKI.pair f f) _ = _
    rw [haf]
  have hval := hspec.2.2.2 (idM (SliceCat C o) a) h a a f g (idM C (dom C f))
    (idM_mem hS ha) hh (hspec.1 ▸ ha) (hspec.1 ▸ ha) (haf ▸ hf) hg hidf hid_eq' hh'
  rw [hright] at hval
  have hgM := hg
  have hcg : cod C g = dom C f := by
    have h := hPg.1
    rw [hc'] at h
    rw [haf] at h
    exact h.symm
  have hgid : comp C (idM C (dom C f)) g = g := CAT_1.th21 hC hdf hgM hcg
  have hFF : comp C (idM C (dom C f)) g = g := hgid
  rw [hFF] at hval
  have hgid' : g = idM C (dom C f) := (TARSKI.pair_inj.mp hval).2.symm
  rw [hid_eq, hb', hc', hgid']

/-- Redefinitions for morphisms of o-SliceCat(C). -/
theorem coslice_components {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) {m : TarskiSet.{u}} (hm : m ∈ (CoSliceCat C o).carrier') :
    MCART_1.fst11 m ∈ HomFrom C o ∧ MCART_1.fst12 m ∈ HomFrom C o ∧
      XTUPLE_0.snd m ∈ C.carrier' ∧
      m = TARSKI.pair (TARSKI.pair (MCART_1.fst11 m) (MCART_1.fst12 m)) (XTUPLE_0.snd m) ∧
      coslicePred C (MCART_1.fst11 m) (MCART_1.fst12 m) (XTUPLE_0.snd m) := by
  obtain ⟨a, b, f, ha, hb, hf, he, hP⟩ := (CoSliceCat_spec hC ho).2.2.2.2.1 m hm
  subst he
  rw [triple_fst11, triple_fst12, triple_snd]
  exact ⟨ha, hb, hf, rfl, hP⟩

/-- Mizar CAT_5:31. -/
theorem th31 {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier)
    {m : TarskiSet.{u}} (hm : m ∈ (CoSliceCat C o).carrier') :
    m = TARSKI.pair (TARSKI.pair (MCART_1.fst11 m) (MCART_1.fst12 m)) (XTUPLE_0.snd m) ∧
    dom C (XTUPLE_0.snd m) = cod C (MCART_1.fst11 m) ∧
    comp C (XTUPLE_0.snd m) (MCART_1.fst11 m) = MCART_1.fst12 m ∧
    dom (CoSliceCat C o) m = MCART_1.fst11 m ∧ cod (CoSliceCat C o) m = MCART_1.fst12 m := by
  have hs := CoSliceCat_spec hC ho
  have hc := coslice_components hC ho hm
  have hdc := triple_dom_cod hs.1 hs.2.1 hm
  exact ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hdc.1, hdc.2⟩


/-- Mizar CAT_5:32. -/
theorem th32 {C : CatStr.{u}} (hC : isCategory C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier)
    {f : TarskiSet.{u}} (hf : f ∈ HomFrom C o) {a : TarskiSet.{u}}
    (ha : a ∈ (CoSliceCat C o).carrier) (haf : a = f) :
    idM (CoSliceCat C o) a =
      TARSKI.pair (TARSKI.pair a a) (idM C (cod C f)) := by
  have hs := CoSliceCat_spec hC ho
  have hS := hs.1
  have htri := hs.2.1
  have hspec := hs.2.2
  have hfM := HomFrom_subset hC o f hf
  have hcf : cod C f ∈ C.carrier := cod_mem hC.1 hfM
  have hidf := idM_mem hC hcf
  have hdomid : dom C (idM C (cod C f)) = cod C f := (CAT_1.th58 hC hcf).1
  have hunit : comp C (idM C (cod C f)) f = f := CAT_1.th21 hC hcf hfM rfl
  let h := TARSKI.pair (TARSKI.pair f f) (idM C (cod C f))
  have hh : h ∈ (CoSliceCat C o).carrier' :=
    hspec.2.1 f f _ hf hf hidf ⟨hdomid, hunit⟩
  obtain ⟨b, c, g, hb, hc, hg, hid_eq, hPg⟩ := hspec.2.2.1 (idM (CoSliceCat C o) a)
    (idM_mem hS ha)
  have hdomidS : dom (CoSliceCat C o) (idM (CoSliceCat C o) a) = a :=
    (mem_Hom.mp (CAT_1.th27 hS ha)).2.1
  have hcodidS : cod (CoSliceCat C o) (idM (CoSliceCat C o) a) = a :=
    (mem_Hom.mp (CAT_1.th27 hS ha)).2.2
  have hb' : b = a := by
    have h := (triple_dom_cod hS htri (idM_mem hS ha)).1
    rw [hdomidS, hid_eq, triple_fst11] at h
    exact h.symm
  have hc' : c = a := by
    have h := (triple_dom_cod hS htri (idM_mem hS ha)).2
    rw [hcodidS, hid_eq, triple_fst12] at h
    exact h.symm
  have hcodh : cod (CoSliceCat C o) h = a := by
    rw [(triple_dom_cod hS htri hh).2]
    show MCART_1.fst12 (TARSKI.pair (TARSKI.pair f f) _) = a
    rw [triple_fst12, ← haf]
  have hleft : comp (CoSliceCat C o) (idM (CoSliceCat C o) a) h = h :=
    CAT_1.th21 hS ha hh hcodh
  have hid_eq' : idM (CoSliceCat C o) a = TARSKI.pair (TARSKI.pair a a) g := by
    rw [hb', hc'] at hid_eq
    exact hid_eq
  have hh' : h = TARSKI.pair (TARSKI.pair f a) (idM C (cod C f)) := by
    show TARSKI.pair (TARSKI.pair f f) _ = _
    rw [haf]
  have hval := hspec.2.2.2 h (idM (CoSliceCat C o) a) f a a (idM C (cod C f)) g
    hh (idM_mem hS ha) (haf ▸ hf) (hspec.1 ▸ ha) (hspec.1 ▸ ha) hidf hg hh' hid_eq'
  rw [hleft] at hval
  have hdg : dom C g = cod C f := by
    have h := hPg.1
    rw [hb', haf] at h
    exact h
  have hgid : comp C g (idM C (cod C f)) = g := CAT_1.th22 hC hcf hg hdg
  rw [hgid] at hval
  have hgid' : g = idM C (cod C f) := (TARSKI.pair_inj.mp hval).2.symm
  rw [hid_eq, hb', hc', hgid']


/-- The morphism map of the slice functor induced by f. -/
noncomputable def sliceMap (C : CatStr.{u}) (f m : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (comp C f (MCART_1.fst11 m)) (comp C f (MCART_1.fst12 m)))
    (XTUPLE_0.snd m)

theorem sliceMap_mem {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') {m : TarskiSet.{u}}
    (hm : m ∈ (SliceCat C (dom C f)).carrier') :
    sliceMap C f m ∈ (SliceCat C (cod C f)).carrier' := by
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hcf : cod C f ∈ C.carrier := cod_mem hC.1 hf
  have hs1 := SliceCat_spec hC hdf
  have hs2 := SliceCat_spec hC hcf
  have h29 := th29 hC hdf hm
  have hc := slice_components hC hdf hm
  have h11 : MCART_1.fst11 m ∈ HomTo C (dom C f) := hc.1
  have h12 : MCART_1.fst12 m ∈ HomTo C (dom C f) := hc.2.1
  have hsnd : XTUPLE_0.snd m ∈ C.carrier' := hc.2.2.1
  have hA : comp C f (MCART_1.fst11 m) ∈ HomTo C (cod C f) := th27' hC hf h11
  have hB : comp C f (MCART_1.fst12 m) ∈ HomTo C (cod C f) := th27' hC hf h12
  have h12M := HomTo_subset hC _ _ h12
  have h11M := HomTo_subset hC _ _ h11
  have hcod12 : cod C (MCART_1.fst12 m) = dom C f := (th23 hC hdf h12M).mp h12
  have hdomf12 : dom C f = cod C (MCART_1.fst12 m) := hcod12.symm
  have hcomp12 : comp C f (MCART_1.fst12 m) ∈ C.carrier' :=
    comp_mem ((hC.2.2.1 (MCART_1.fst12 m) f h12M hf).mpr hdomf12)
  have hdomB : dom C (comp C f (MCART_1.fst12 m)) = dom C (MCART_1.fst12 m) :=
    (CAT_1.th17 hC h12M hf hdomf12).1
  have hpred : slicePred C (comp C f (MCART_1.fst11 m)) (comp C f (MCART_1.fst12 m))
      (XTUPLE_0.snd m) := by
    constructor
    · rw [hdomB]; exact h29.2.1
    · have hcod11 : cod C (MCART_1.fst11 m) = dom C f :=
        (th23 hC hdf h11M).mp h11
      have hassoc := CAT_1.th18 hC hsnd h12M hf (by rw [hcod12]) h29.2.1
      rw [h29.2.2.1]
      exact hassoc
  exact hs2.2.2.2.1 _ _ _ hA hB hsnd hpred


theorem sliceFunctor_exists {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    ∃ G, isFunctor (SliceCat C (dom C f)) (SliceCat C (cod C f)) G ∧
      ∀ m, m ∈ (SliceCat C (dom C f)).carrier' → FUNCT_1.apply G m = sliceMap C f m := by
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hcf : cod C f ∈ C.carrier := cod_mem hC.1 hf
  have hs1 := SliceCat_spec hC hdf
  have hs2 := SliceCat_spec hC hcf
  let O : TarskiSet.{u} → TarskiSet.{u} := fun c =>
    if c ∈ HomTo C (dom C f) then comp C f c else (exists_mem_of_ne_empty hs2.1.1).choose
  have hO : ∀ c, O c ∈ (SliceCat C (cod C f)).carrier := by
    intro c
    by_cases hc : c ∈ HomTo C (dom C f)
    · simp only [O, ite_eq_left hc]
      rw [hs2.2.2.1]
      exact th27' hC hf hc
    · simp only [O, ite_eq_right hc]
      exact (exists_mem_of_ne_empty hs2.1.1).choose_spec
  have hOeq : ∀ c, c ∈ (SliceCat C (dom C f)).carrier → O c = comp C f c := by
    intro c hc
    have hcH : c ∈ HomTo C (dom C f) := hs1.2.2.1 ▸ hc
    simp only [O, ite_eq_left hcH]
  refine sch_FunctorEx _ _ hs1.1 hs2.1 O hO (sliceMap C f) ?_ ?_ ?_
  · intro m hm
    refine ⟨sliceMap_mem hC hf hm, ?_⟩
    intro g hg hgm
    have h29 := th29 hC hdf hm
    have h29g := th29 hC hcf hg
    subst hgm
    have hOd : O (dom (SliceCat C (dom C f)) m) = comp C f (dom (SliceCat C (dom C f)) m) :=
      hOeq _ (dom_mem hs1.1.1 hm)
    have hOc : O (cod (SliceCat C (dom C f)) m) = comp C f (cod (SliceCat C (dom C f)) m) :=
      hOeq _ (cod_mem hs1.1.1 hm)
    constructor
    · rw [hOd, h29g.2.2.2.1]
      show MCART_1.fst11 (sliceMap C f m) = comp C f (dom (SliceCat C (dom C f)) m)
      unfold sliceMap
      rw [triple_fst11, h29.2.2.2.1]
    · rw [hOc, h29g.2.2.2.2]
      show MCART_1.fst12 (sliceMap C f m) = comp C f (cod (SliceCat C (dom C f)) m)
      unfold sliceMap
      rw [triple_fst12, h29.2.2.2.2]
  · intro a ha
    have haH : a ∈ HomTo C (dom C f) := hs1.2.2.1 ▸ ha
    have hOa : O a ∈ (SliceCat C (cod C f)).carrier := hO a
    have hOa' : O a = comp C f a := hOeq a ha
    have hid1 := th30 hC hdf haH (hs1.2.2.1 ▸ ha) rfl
    have hid2 := th30 hC hcf (th27' hC hf haH) hOa hOa'
    have hidm := idM_mem hs1.1 ha
    have h29 := th29 hC hdf hidm
    unfold sliceMap
    rw [hid1, triple_fst11, triple_fst12, triple_snd, hid2]
    have haM := HomTo_subset hC _ a haH
    have hcod : cod C a = dom C f := (th23 hC hdf haM).mp haH
    have hdomcomp : dom C (comp C f a) = dom C a :=
      (CAT_1.th17 hC haM hf (by rw [hcod])).1
    rw [hdomcomp, hOa']
  · intro f1 f2 g1 g2 hf1 hf2 hg1 hg2 hg1e hg2e hdg
    subst hg1e; subst hg2e
    have hS1 := hs1.1
    have h29a := th29 hC hdf hf1
    have h29b := th29 hC hdf hf2
    have hcompmem : comp (SliceCat C (dom C f)) f2 f1 ∈ (SliceCat C (dom C f)).carrier' :=
      comp_mem ((hS1.2.2.1 f1 f2 hf1 hf2).mpr hdg)
    have hout := hs1.2.2.2.2.1 f1 hf1
    obtain ⟨a1, a2, s1, ha1, ha2, hs1m, he1, _⟩ := hout
    obtain ⟨b1, b2, s2, hb1, hb2, hs2m, he2, _⟩ := hs1.2.2.2.2.1 f2 hf2
    have hmid : a2 = b1 := by
      have e1 : MCART_1.fst12 f1 = a2 := by rw [he1, triple_fst12]
      have e2 : MCART_1.fst11 f2 = b1 := by rw [he2, triple_fst11]
      rw [← e1, ← e2, ← h29a.2.2.2.2, ← h29b.2.2.2.1]
      exact hdg.symm
    have he2' : f2 = TARSKI.pair (TARSKI.pair a2 b2) s2 := by rw [hmid]; exact he2
    have hval := hs1.2.2.2.2.2 f1 f2 a1 a2 b2 s1 s2 hf1 hf2 ha1 ha2 hb2 hs1m hs2m he1 he2'
    have hL : sliceMap C f (comp (SliceCat C (dom C f)) f2 f1) =
        TARSKI.pair (TARSKI.pair (comp C f a1) (comp C f b2)) (comp C s2 s1) := by
      unfold sliceMap
      rw [hval, triple_fst11, triple_fst12, triple_snd]
    have hR : comp (SliceCat C (cod C f)) (sliceMap C f f2) (sliceMap C f f1) =
        TARSKI.pair (TARSKI.pair (comp C f a1) (comp C f b2)) (comp C s2 s1) := by
      have hm1 : sliceMap C f f1 ∈ (SliceCat C (cod C f)).carrier' := sliceMap_mem hC hf hf1
      have hm2 : sliceMap C f f2 ∈ (SliceCat C (cod C f)).carrier' := sliceMap_mem hC hf hf2
      have e1 : sliceMap C f f1 =
          TARSKI.pair (TARSKI.pair (comp C f a1) (comp C f a2)) s1 := by
        unfold sliceMap; rw [he1, triple_fst11, triple_fst12, triple_snd]
      have e2 : sliceMap C f f2 =
          TARSKI.pair (TARSKI.pair (comp C f a2) (comp C f b2)) s2 := by
        unfold sliceMap; rw [he2', triple_fst11, triple_fst12, triple_snd]
      have hA1 : comp C f a1 ∈ HomTo C (cod C f) := th27' hC hf ha1
      have hA2 : comp C f a2 ∈ HomTo C (cod C f) := th27' hC hf ha2
      have hB2 : comp C f b2 ∈ HomTo C (cod C f) := th27' hC hf hb2
      exact hs2.2.2.2.2.2 _ _ _ _ _ _ _ hm1 hm2 hA1 hA2 hB2 hs1m hs2m e1 e2
    rw [hL, hR]

/-- Mizar CAT_5:def 13: SliceFunctor f. -/
noncomputable def SliceFunctor (C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ G, isFunctor (SliceCat C (dom C f)) (SliceCat C (cod C f)) G ∧
      ∀ m, m ∈ (SliceCat C (dom C f)).carrier' → FUNCT_1.apply G m = sliceMap C f m
    then Classical.choose h else ∅

theorem SliceFunctor_spec {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    isFunctor (SliceCat C (dom C f)) (SliceCat C (cod C f)) (SliceFunctor C f) ∧
      ∀ m, m ∈ (SliceCat C (dom C f)).carrier' →
        FUNCT_1.apply (SliceFunctor C f) m = sliceMap C f m := by
  obtain ⟨G, hG⟩ := sliceFunctor_exists hC hf
  have hex : ∃ G, isFunctor (SliceCat C (dom C f)) (SliceCat C (cod C f)) G ∧
      ∀ m, m ∈ (SliceCat C (dom C f)).carrier' → FUNCT_1.apply G m = sliceMap C f m := ⟨G, hG⟩
  have h : SliceFunctor C f = Classical.choose hex := by
    unfold SliceFunctor
    exact dite_eq_left hex
  rw [h]
  exact Classical.choose_spec hex


/-- The morphism map of the slice contrafunctor induced by f. -/
noncomputable def cosliceMap (C : CatStr.{u}) (f m : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (comp C (MCART_1.fst11 m) f) (comp C (MCART_1.fst12 m) f))
    (XTUPLE_0.snd m)

theorem cosliceMap_mem {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') {m : TarskiSet.{u}}
    (hm : m ∈ (CoSliceCat C (cod C f)).carrier') :
    cosliceMap C f m ∈ (CoSliceCat C (dom C f)).carrier' := by
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hcf : cod C f ∈ C.carrier := cod_mem hC.1 hf
  have hs2 := CoSliceCat_spec hC hdf
  have h31 := th31 hC hcf hm
  have hc := coslice_components hC hcf hm
  have h11 : MCART_1.fst11 m ∈ HomFrom C (cod C f) := hc.1
  have h12 : MCART_1.fst12 m ∈ HomFrom C (cod C f) := hc.2.1
  have hsnd : XTUPLE_0.snd m ∈ C.carrier' := hc.2.2.1
  have hA : comp C (MCART_1.fst11 m) f ∈ HomFrom C (dom C f) := th28' hC hf h11
  have hB : comp C (MCART_1.fst12 m) f ∈ HomFrom C (dom C f) := th28' hC hf h12
  have h11M := HomFrom_subset hC _ _ h11
  have h12M := HomFrom_subset hC _ _ h12
  have hdom11 : dom C (MCART_1.fst11 m) = cod C f := (th24 hC hcf h11M).mp h11
  have hpred : coslicePred C (comp C (MCART_1.fst11 m) f) (comp C (MCART_1.fst12 m) f)
      (XTUPLE_0.snd m) := by
    constructor
    · have hdomA : dom C (comp C (MCART_1.fst11 m) f) = dom C f :=
        (CAT_1.th17 hC hf h11M (by rw [hdom11])).1
      have hsnd' : XTUPLE_0.snd m ∈ C.carrier' := hsnd
      have hcodA : cod C (comp C (MCART_1.fst11 m) f) = cod C (MCART_1.fst11 m) :=
        (CAT_1.th17 hC hf h11M (by rw [hdom11])).2
      rw [h31.2.1, hcodA]
    · have hassoc := CAT_1.th18 hC hf h11M hsnd (by rw [← h31.2.1]) (by rw [hdom11])
      rw [← h31.2.2.1]
      exact hassoc
  exact hs2.2.2.2.1 _ _ _ hA hB hsnd hpred


theorem sliceContraFunctor_exists {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    ∃ G, isFunctor (CoSliceCat C (cod C f)) (CoSliceCat C (dom C f)) G ∧
      ∀ m, m ∈ (CoSliceCat C (cod C f)).carrier' → FUNCT_1.apply G m = cosliceMap C f m := by
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hcf : cod C f ∈ C.carrier := cod_mem hC.1 hf
  have hs1 := CoSliceCat_spec hC hcf
  have hs2 := CoSliceCat_spec hC hdf
  let O : TarskiSet.{u} → TarskiSet.{u} := fun c =>
    if c ∈ HomFrom C (cod C f) then comp C c f else (exists_mem_of_ne_empty hs2.1.1).choose
  have hO : ∀ c, O c ∈ (CoSliceCat C (dom C f)).carrier := by
    intro c
    by_cases hc : c ∈ HomFrom C (cod C f)
    · simp only [O, ite_eq_left hc]
      rw [hs2.2.2.1]
      exact th28' hC hf hc
    · simp only [O, ite_eq_right hc]
      exact (exists_mem_of_ne_empty hs2.1.1).choose_spec
  have hOeq : ∀ c, c ∈ (CoSliceCat C (cod C f)).carrier → O c = comp C c f := by
    intro c hc
    have hcH : c ∈ HomFrom C (cod C f) := hs1.2.2.1 ▸ hc
    simp only [O, ite_eq_left hcH]
  refine sch_FunctorEx _ _ hs1.1 hs2.1 O hO (cosliceMap C f) ?_ ?_ ?_
  · intro m hm
    refine ⟨cosliceMap_mem hC hf hm, ?_⟩
    intro g hg hgm
    have h31 := th31 hC hcf hm
    have h31g := th31 hC hdf hg
    subst hgm
    have hOd : O (dom (CoSliceCat C (cod C f)) m) = comp C (dom (CoSliceCat C (cod C f)) m) f :=
      hOeq _ (dom_mem hs1.1.1 hm)
    have hOc : O (cod (CoSliceCat C (cod C f)) m) = comp C (cod (CoSliceCat C (cod C f)) m) f :=
      hOeq _ (cod_mem hs1.1.1 hm)
    constructor
    · rw [hOd, h31g.2.2.2.1]
      show MCART_1.fst11 (cosliceMap C f m) = comp C (dom (CoSliceCat C (cod C f)) m) f
      unfold cosliceMap
      rw [triple_fst11, h31.2.2.2.1]
    · rw [hOc, h31g.2.2.2.2]
      show MCART_1.fst12 (cosliceMap C f m) = comp C (cod (CoSliceCat C (cod C f)) m) f
      unfold cosliceMap
      rw [triple_fst12, h31.2.2.2.2]
  · intro a ha
    have haH : a ∈ HomFrom C (cod C f) := hs1.2.2.1 ▸ ha
    have hOa : O a ∈ (CoSliceCat C (dom C f)).carrier := hO a
    have hOa' : O a = comp C a f := hOeq a ha
    have hid1 := th32 hC hcf haH (hs1.2.2.1 ▸ ha) rfl
    have hid2 := th32 hC hdf (th28' hC hf haH) hOa hOa'
    have hidm := idM_mem hs1.1 ha
    unfold cosliceMap
    rw [hid1, triple_fst11, triple_fst12, triple_snd, hid2]
    have haM := HomFrom_subset hC _ a haH
    have hdom : dom C a = cod C f := (th24 hC hcf haM).mp haH
    have hcodcomp : cod C (comp C a f) = cod C a :=
      (CAT_1.th17 hC hf haM (by rw [hdom])).2
    rw [hcodcomp, hOa']
  · intro f1 f2 g1 g2 hf1 hf2 hg1 hg2 hg1e hg2e hdg
    subst hg1e; subst hg2e
    have h31a := th31 hC hcf hf1
    have h31b := th31 hC hcf hf2
    obtain ⟨a1, a2, s1, ha1, ha2, hs1m, he1, _⟩ := hs1.2.2.2.2.1 f1 hf1
    obtain ⟨b1, b2, s2, hb1, hb2, hs2m, he2, _⟩ := hs1.2.2.2.2.1 f2 hf2
    have hmid : a2 = b1 := by
      have e1 : MCART_1.fst12 f1 = a2 := by rw [he1, triple_fst12]
      have e2 : MCART_1.fst11 f2 = b1 := by rw [he2, triple_fst11]
      rw [← e1, ← e2, ← h31a.2.2.2.2, ← h31b.2.2.2.1]
      exact hdg.symm
    have he2' : f2 = TARSKI.pair (TARSKI.pair a2 b2) s2 := by rw [hmid]; exact he2
    have hval := hs1.2.2.2.2.2 f1 f2 a1 a2 b2 s1 s2 hf1 hf2 ha1 ha2 hb2 hs1m hs2m he1 he2'
    have hL : cosliceMap C f (comp (CoSliceCat C (cod C f)) f2 f1) =
        TARSKI.pair (TARSKI.pair (comp C a1 f) (comp C b2 f)) (comp C s2 s1) := by
      unfold cosliceMap
      rw [hval, triple_fst11, triple_fst12, triple_snd]
    have hR : comp (CoSliceCat C (dom C f)) (cosliceMap C f f2) (cosliceMap C f f1) =
        TARSKI.pair (TARSKI.pair (comp C a1 f) (comp C b2 f)) (comp C s2 s1) := by
      have hm1 : cosliceMap C f f1 ∈ (CoSliceCat C (dom C f)).carrier' := cosliceMap_mem hC hf hf1
      have hm2 : cosliceMap C f f2 ∈ (CoSliceCat C (dom C f)).carrier' := cosliceMap_mem hC hf hf2
      have e1 : cosliceMap C f f1 =
          TARSKI.pair (TARSKI.pair (comp C a1 f) (comp C a2 f)) s1 := by
        unfold cosliceMap; rw [he1, triple_fst11, triple_fst12, triple_snd]
      have e2 : cosliceMap C f f2 =
          TARSKI.pair (TARSKI.pair (comp C a2 f) (comp C b2 f)) s2 := by
        unfold cosliceMap; rw [he2', triple_fst11, triple_fst12, triple_snd]
      have hA1 : comp C a1 f ∈ HomFrom C (dom C f) := th28' hC hf ha1
      have hA2 : comp C a2 f ∈ HomFrom C (dom C f) := th28' hC hf ha2
      have hB2 : comp C b2 f ∈ HomFrom C (dom C f) := th28' hC hf hb2
      exact hs2.2.2.2.2.2 _ _ _ _ _ _ _ hm1 hm2 hA1 hA2 hB2 hs1m hs2m e1 e2
    rw [hL, hR]

/-- Mizar CAT_5:def 14: SliceContraFunctor f. -/
noncomputable def SliceContraFunctor (C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ G, isFunctor (CoSliceCat C (cod C f)) (CoSliceCat C (dom C f)) G ∧
      ∀ m, m ∈ (CoSliceCat C (cod C f)).carrier' → FUNCT_1.apply G m = cosliceMap C f m
    then Classical.choose h else ∅

theorem SliceContraFunctor_spec {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    isFunctor (CoSliceCat C (cod C f)) (CoSliceCat C (dom C f)) (SliceContraFunctor C f) ∧
      ∀ m, m ∈ (CoSliceCat C (cod C f)).carrier' →
        FUNCT_1.apply (SliceContraFunctor C f) m = cosliceMap C f m := by
  obtain ⟨G, hG⟩ := sliceContraFunctor_exists hC hf
  have hex : ∃ G, isFunctor (CoSliceCat C (cod C f)) (CoSliceCat C (dom C f)) G ∧
      ∀ m, m ∈ (CoSliceCat C (cod C f)).carrier' → FUNCT_1.apply G m = cosliceMap C f m :=
    ⟨G, hG⟩
  have h : SliceContraFunctor C f = Classical.choose hex := by
    unfold SliceContraFunctor
    exact dite_eq_left hex
  rw [h]
  exact Classical.choose_spec hex


/-- Unlabeled CAT_5 theorem: SliceFunctor (g (*) f) = SliceFunctor g * SliceFunctor f. -/
theorem th33 {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdg : dom C g = cod C f) :
    SliceFunctor C (comp C g f) =
      RELAT_1.comp (SliceFunctor C f) (SliceFunctor C g) := by
  have hgf : comp C g f ∈ C.carrier' := comp_mem ((hC.2.2.1 f g hf hg).mpr hdg)
  have hdc := CAT_1.th17 hC hf hg hdg
  have hsF := SliceFunctor_spec hC hf
  have hsG := SliceFunctor_spec hC hg
  have hsGF := SliceFunctor_spec hC hgf
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hcg : cod C g ∈ C.carrier := cod_mem hC.1 hg
  have hsrc : SliceCat C (dom C (comp C g f)) = SliceCat C (dom C f) := by rw [hdc.1]
  have htgt : SliceCat C (cod C (comp C g f)) = SliceCat C (cod C g) := by rw [hdc.2]
  have hmid : SliceCat C (dom C g) = SliceCat C (cod C f) := by rw [hdg]
  have hfun1 : FUNCT_2.isFunctionOf (SliceFunctor C (comp C g f))
      (SliceCat C (dom C f)).carrier' (SliceCat C (cod C g)).carrier' := by
    have := hsGF.1.1
    rw [hsrc, htgt] at this
    exact this
  have hcompFun : isFunctor (SliceCat C (dom C f)) (SliceCat C (cod C g))
      (RELAT_1.comp (SliceFunctor C f) (SliceFunctor C g)) := by
    have h1 := hsF.1
    have h2 := hsG.1
    rw [← hmid] at h1
    exact CAT_1.th73 (SliceCat_spec hC hdf).1 (SliceCat_spec hC (dom_mem hC.1 hg)).1
      (SliceCat_spec hC hcg).1 h1 h2
  apply FUNCT_2.th63 hfun1 hcompFun.1
  intro m hm
  have hm' : m ∈ (SliceCat C (dom C f)).carrier' := hm
  have hFm : FUNCT_1.apply (SliceFunctor C f) m = sliceMap C f m := hsF.2 m hm'
  have hFmem : sliceMap C f m ∈ (SliceCat C (cod C f)).carrier' := sliceMap_mem hC hf hm'
  have hGdom : sliceMap C f m ∈ (SliceCat C (dom C g)).carrier' := hmid ▸ hFmem
  have happly := FUNCT_2.th15 hsF.1.1 hsG.1.1.1.1 (SliceCat_spec hC (cod_mem hC.1 hf)).1.2.1 hm'
  rw [happly, hFm, hsG.2 _ hGdom]
  have hmGF : m ∈ (SliceCat C (dom C (comp C g f))).carrier' := hsrc ▸ hm'
  rw [hsGF.2 m hmGF]
  have hc := slice_components hC hdf hm'
  have h11M := HomTo_subset hC _ _ hc.1
  have h12M := HomTo_subset hC _ _ hc.2.1
  have hcod11 : cod C (MCART_1.fst11 m) = dom C f := (th23 hC hdf h11M).mp hc.1
  have hcod12 : cod C (MCART_1.fst12 m) = dom C f := (th23 hC hdf h12M).mp hc.2.1
  have hassoc1 : comp C g (comp C f (MCART_1.fst11 m)) =
      comp C (comp C g f) (MCART_1.fst11 m) :=
    CAT_1.th18 hC h11M hf hg hdg hcod11.symm
  have hassoc2 : comp C g (comp C f (MCART_1.fst12 m)) =
      comp C (comp C g f) (MCART_1.fst12 m) :=
    CAT_1.th18 hC h12M hf hg hdg hcod12.symm
  unfold sliceMap
  rw [triple_fst11, triple_fst12, triple_snd, hassoc1, hassoc2]

/-- Unlabeled CAT_5 theorem: SliceContraFunctor (g (*) f) = SliceContraFunctor f * SliceContraFunctor g. -/
theorem th34 {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdg : dom C g = cod C f) :
    SliceContraFunctor C (comp C g f) =
      RELAT_1.comp (SliceContraFunctor C g) (SliceContraFunctor C f) := by
  have hgf : comp C g f ∈ C.carrier' := comp_mem ((hC.2.2.1 f g hf hg).mpr hdg)
  have hdc := CAT_1.th17 hC hf hg hdg
  have hsF := SliceContraFunctor_spec hC hf
  have hsG := SliceContraFunctor_spec hC hg
  have hsGF := SliceContraFunctor_spec hC hgf
  have hdf : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hcg : cod C g ∈ C.carrier := cod_mem hC.1 hg
  have hsrc : CoSliceCat C (cod C (comp C g f)) = CoSliceCat C (cod C g) := by rw [hdc.2]
  have htgt : CoSliceCat C (dom C (comp C g f)) = CoSliceCat C (dom C f) := by rw [hdc.1]
  have hmid : CoSliceCat C (cod C f) = CoSliceCat C (dom C g) := by rw [hdg]
  have hfun1 : FUNCT_2.isFunctionOf (SliceContraFunctor C (comp C g f))
      (CoSliceCat C (cod C g)).carrier' (CoSliceCat C (dom C f)).carrier' := by
    have := hsGF.1.1
    rw [hsrc, htgt] at this
    exact this
  have hcompFun : isFunctor (CoSliceCat C (cod C g)) (CoSliceCat C (dom C f))
      (RELAT_1.comp (SliceContraFunctor C g) (SliceContraFunctor C f)) := by
    have h2 := hsF.1
    have h1 := hsG.1
    rw [← hmid] at h1
    exact CAT_1.th73 (CoSliceCat_spec hC hcg).1 (CoSliceCat_spec hC (cod_mem hC.1 hf)).1
      (CoSliceCat_spec hC hdf).1 h1 h2
  apply FUNCT_2.th63 hfun1 hcompFun.1
  intro m hm
  have hm' : m ∈ (CoSliceCat C (cod C g)).carrier' := hm
  have hGm : FUNCT_1.apply (SliceContraFunctor C g) m = cosliceMap C g m := hsG.2 m hm'
  have hGmem : cosliceMap C g m ∈ (CoSliceCat C (dom C g)).carrier' := cosliceMap_mem hC hg hm'
  have hFdom : cosliceMap C g m ∈ (CoSliceCat C (cod C f)).carrier' := hmid ▸ hGmem
  have happly := FUNCT_2.th15 hsG.1.1 hsF.1.1.1.1 (CoSliceCat_spec hC (dom_mem hC.1 hg)).1.2.1 hm'
  rw [happly, hGm, hsF.2 _ hFdom]
  have hmGF : m ∈ (CoSliceCat C (cod C (comp C g f))).carrier' := hsrc ▸ hm'
  rw [hsGF.2 m hmGF]
  have hc := coslice_components hC hcg hm'
  have h11M := HomFrom_subset hC _ _ hc.1
  have h12M := HomFrom_subset hC _ _ hc.2.1
  have hdom11 : dom C (MCART_1.fst11 m) = cod C g := (th24 hC hcg h11M).mp hc.1
  have hdom12 : dom C (MCART_1.fst12 m) = cod C g := (th24 hC hcg h12M).mp hc.2.1
  have hassoc1 : comp C (comp C (MCART_1.fst11 m) g) f =
      comp C (MCART_1.fst11 m) (comp C g f) :=
    (CAT_1.th18 hC hf hg h11M hdom11 hdg).symm
  have hassoc2 : comp C (comp C (MCART_1.fst12 m) g) f =
      comp C (MCART_1.fst12 m) (comp C g f) :=
    (CAT_1.th18 hC hf hg h12M hdom12 hdg).symm
  unfold cosliceMap
  rw [triple_fst11, triple_fst12, triple_snd, hassoc1, hassoc2]

end CAT_5
