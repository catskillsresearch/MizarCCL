module

public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.GRAPH_1
public import MizarCCL.CAT_1
public import MizarCCL.CAT_2
public import MizarCCL.CAT_3
public import MizarCCL.NATTRA_1

@[expose] public section

/-
Copyright (c) 1991-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# ISOCAT_1 — Isomorphisms of Categories

Translated from Mizar Mathematical Library article `ISOCAT_1`
by Andrzej Trybulec (November 22, 1991).
-/

namespace ISOCAT_1

open TARSKI AXIOMS XBOOLE_0

-- ============================================================================
-- Auxiliary theorems (Th3..Th6, Def1)
-- ============================================================================

-- Mizar ISOCAT_1:1..2 are canceled.

/-- Mizar `ISOCAT_1:3`: functors preserve invertible morphisms. -/
theorem th3 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F a b f : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F)
    (hf : CAT_1.isMorphismOf A a b f) (hinv : CAT_1.isInvertible A a b f) :
    CAT_1.isInvertible B (CAT_1.objApply A B F a) (CAT_1.objApply A B F b)
      (CAT_3.functorMor F f) := by
  rcases hinv with ⟨_, g, hg, hfg, hgf⟩
  have hFf : CAT_1.isMorphismOf B (CAT_1.objApply A B F a) (CAT_1.objApply A B F b)
      (CAT_3.functorMor F f) := CAT_1.th81 hA hB hF hf
  have hFg : CAT_1.isMorphismOf B (CAT_1.objApply A B F b) (CAT_1.objApply A B F a)
      (CAT_3.functorMor F g) := CAT_1.th81 hA hB hF hg
  have ha : a ∈ A.carrier := by
    have ⟨hfM, hfd, _⟩ := CAT_1.mem_Hom.mp hf
    rw [← hfd]; exact CAT_1.dom_mem hA.1 hfM
  have hb : b ∈ A.carrier := by
    have ⟨hfM, _, hfc⟩ := CAT_1.mem_Hom.mp hf
    rw [← hfc]; exact CAT_1.cod_mem hA.1 hfM
  refine ⟨hFf, CAT_3.functorMor F g, hFg, ?_, ?_⟩
  · change CAT_1.comp B (FUNCT_1.apply F f) (FUNCT_1.apply F g) =
      CAT_1.idM B (CAT_1.objApply A B F b)
    rw [← NATTRA_1.th13 hA hB hF hg hf, hfg, NATTRA_1.th15 hB hF hb]
  · change CAT_1.comp B (FUNCT_1.apply F g) (FUNCT_1.apply F f) =
      CAT_1.idM B (CAT_1.objApply A B F a)
    rw [← NATTRA_1.th13 hA hB hF hf hg, hgf, NATTRA_1.th15 hB hF ha]

/-- Mizar `ISOCAT_1:4`: for a transformation `t` of `F1, F2`, `t.a ∈ Hom(F1.a, F2.a)`. -/
theorem th4 {A B : CAT_1.CatStr.{u}} {F1 F2 t a : TarskiSet.{u}}
    (_htr : NATTRA_1.isTransformableTo A B F1 F2)
    (ht : NATTRA_1.isTransformation A B F1 F2 t) (ha : a ∈ A.carrier) :
    FUNCT_1.apply t a ∈ CAT_1.Hom B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) :=
  ht.2 a ha

/-- Mizar `ISOCAT_1:5`: composition of transformable functors is transformable. -/
theorem th5 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 G1 G2 : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (hFtr : NATTRA_1.isTransformableTo A B F1 F2)
    (hGtr : NATTRA_1.isTransformableTo B C G1 G2) :
    NATTRA_1.isTransformableTo A C (RELAT_1.comp F1 G1) (RELAT_1.comp F2 G2) := by
  intro a ha
  have h1 : CAT_1.Hom C (CAT_1.objApply B C G1 (CAT_1.objApply A B F1 a))
      (CAT_1.objApply B C G1 (CAT_1.objApply A B F2 a)) ≠ (∅ : TarskiSet.{u}) :=
    CAT_1.th84 hB hC hG1 (hFtr a ha)
  have h2 : CAT_1.Hom C (CAT_1.objApply B C G1 (CAT_1.objApply A B F2 a))
      (CAT_1.objApply B C G2 (CAT_1.objApply A B F2 a)) ≠ (∅ : TarskiSet.{u}) :=
    hGtr (CAT_1.objApply A B F2 a) (CAT_1.objApply_mem hB hF2 ha)
  rw [CAT_1.th76 hA hB hC hF1 hG1 ha, CAT_1.th76 hA hB hC hF2 hG2 ha]
  exact CAT_1.th24 hC h1 h2

/-- Mizar `ISOCAT_1:6`: an invertible transformation yields objectwise isomorphisms. -/
theorem th6 {A B : CAT_1.CatStr.{u}} {F1 F2 t a : TarskiSet.{u}}
    (_htr : NATTRA_1.isTransformableTo A B F1 F2)
    (_ht : NATTRA_1.isTransformation A B F1 F2 t)
    (hinv : NATTRA_1.isInvertibleTrans A B F1 F2 t) (ha : a ∈ A.carrier) :
    CAT_1.areIsomorphic B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) :=
  ⟨FUNCT_1.apply t a, hinv a ha⟩

/-- Mizar `ISOCAT_1:def 1`: redefined characterization of `Functor of C, D`. -/
theorem def1 {C D : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {T : TarskiSet.{u}} (hfn : FUNCT_2.isFunctionOf T C.carrier' D.carrier') :
    CAT_1.isFunctor C D T ↔
      (∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply T (CAT_1.idM C c) = CAT_1.idM D d) ∧
      (∀ f, f ∈ C.carrier' →
        FUNCT_1.apply T (CAT_1.idM C (CAT_1.dom C f)) = CAT_1.idM D (CAT_1.dom D (FUNCT_1.apply T f)) ∧
        FUNCT_1.apply T (CAT_1.idM C (CAT_1.cod C f)) = CAT_1.idM D (CAT_1.cod D (FUNCT_1.apply T f))) ∧
      (∀ f g, f ∈ C.carrier' → g ∈ C.carrier' → CAT_1.dom C g = CAT_1.cod C f →
        FUNCT_1.apply T (CAT_1.comp C g f) = CAT_1.comp D (FUNCT_1.apply T g) (FUNCT_1.apply T f)) := by
  constructor
  · intro hT
    refine ⟨fun c hc => CAT_1.th62 hT hc, fun f hf => CAT_1.th63 hT hf,
      fun f g hf hg hdc => (CAT_1.th64 hC hD hT hf hg hdc).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact CAT_1.th61 hC hfn h1 h2 h3

-- ============================================================================
-- Isomorphic Functors and Inverse Functors (Th7..Th14, Def2..Def3)
-- ============================================================================

/-- Mizar `ISOCAT_1:7`: an isomorphic functor is surjective on morphisms. -/
theorem th7 {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F g : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hiso : CAT_1.isIsomorphicFunctor A B F)
    (hg : g ∈ B.carrier') :
    ∃ f, f ∈ A.carrier' ∧ FUNCT_1.apply F f = g := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have hgrng : g ∈ RELAT_1.rng F := hiso.2.1.symm ▸ hg
  rcases (FUNCT_1.def3 hFfn.2).mp hgrng with ⟨f, hfdom, hfg⟩
  exact ⟨f, hFdom ▸ hfdom, hfg.symm⟩

/-- Mizar `ISOCAT_1:8`: an isomorphic functor is surjective on objects. -/
theorem th8 {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F b : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hiso : CAT_1.isIsomorphicFunctor A B F)
    (hb : b ∈ B.carrier) :
    ∃ a, a ∈ A.carrier ∧ CAT_1.objApply A B F a = b := by
  have hObjFn := (CAT_1.Obj_spec hB hF.2.1).1
  have hOfn := FUNCT_2.functionOf_isFunction hObjFn
  have hOdom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
    FUNCT_2.functionOf_dom_eq hObjFn hB.1
  have hbrng : b ∈ RELAT_1.rng (CAT_1.Obj A B F) := hiso.2.2.symm ▸ hb
  rcases (FUNCT_1.def3 hOfn.2).mp hbrng with ⟨a, hadom, hab⟩
  exact ⟨a, hOdom ▸ hadom, hab.symm⟩

/-- Mizar `ISOCAT_1:9`: if `F` is one-to-one then `Obj F` is one-to-one. -/
theorem th9 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (h11 : FUNCT_1.isOneToOne F) :
    FUNCT_1.isOneToOne (CAT_1.Obj A B F) := by
  have hObjFn := (CAT_1.Obj_spec hB hF.2.1).1
  have hOdom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
    FUNCT_2.functionOf_dom_eq hObjFn hB.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  intro a1 a2 ha1 ha2 heq
  have ha1' : a1 ∈ A.carrier := hOdom ▸ ha1
  have ha2' : a2 ∈ A.carrier := hOdom ▸ ha2
  have hid1 : CAT_1.idM A a1 ∈ RELAT_1.dom F := hFdom.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha1')).1
  have hid2 : CAT_1.idM A a2 ∈ RELAT_1.dom F := hFdom.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha2')).1
  have hF1 : FUNCT_1.apply F (CAT_1.idM A a1) = CAT_1.idM B (CAT_1.objApply A B F a1) :=
    CAT_1.th71 hB hF ha1'
  have hF2 : FUNCT_1.apply F (CAT_1.idM A a2) = CAT_1.idM B (CAT_1.objApply A B F a2) :=
    CAT_1.th71 hB hF ha2'
  have hF_eq : FUNCT_1.apply F (CAT_1.idM A a1) = FUNCT_1.apply F (CAT_1.idM A a2) := by
    rw [hF1, hF2]; exact congrArg (CAT_1.idM B) heq
  have hid_eq : CAT_1.idM A a1 = CAT_1.idM A a2 := h11 _ _ hid1 hid2 hF_eq
  have hd1 := (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha1')).2.1
  have hd2 := (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha2')).2.1
  rw [← hd1, hid_eq, hd2]

/-- Helper: `FUNCT_1.inv F` is a function from `B.carrier'` to `A.carrier'` when `F` is isomorphic. -/
theorem invFunctor_isFunctionOf {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F)
    (hiso : CAT_1.isIsomorphicFunctor A B F) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv F) B.carrier' A.carrier' := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have hGfn := FUNCT_1.inv_isFunction hFfn hiso.1
  have h33 := FUNCT_1.th33 hiso.1
  have hGdom : RELAT_1.dom (FUNCT_1.inv F) = B.carrier' := h33.1.symm.trans hiso.2.1
  have hGrng : RELAT_1.rng (FUNCT_1.inv F) = A.carrier' := h33.2.symm.trans hFdom
  have hRel : RELSET_1.isRelationOf (FUNCT_1.inv F) B.carrier' A.carrier' := by
    intro z hz
    rcases hGfn.1 z hz with ⟨x, y, hxy⟩
    rw [hxy]
    have hxy' : TARSKI.pair x y ∈ FUNCT_1.inv F := hxy ▸ hz
    exact (ZFMISC_1.th87).mpr ⟨hGdom ▸ RELAT_1.pair_mem_dom hxy',
      hGrng ▸ RELAT_1.pair_mem_rng hxy'⟩
  exact ⟨⟨hGfn, hRel⟩, FUNCT_2.total_isQuasiTotal hRel hGdom⟩

/-- Mizar `ISOCAT_1:def 2`: inverse functor `F"` of an isomorphic functor `F`. -/
noncomputable def invFunctor (F : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.inv F

/-- Mizar `ISOCAT_1:def 2` (coherence): if `F` is an isomorphic functor of `A, B`, then `F"` is a functor of `B, A`. -/
theorem invFunctor_isFunctor {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F)
    (hiso : CAT_1.isIsomorphicFunctor A B F) :
    CAT_1.isFunctor B A (invFunctor F) := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have hGfnOf : FUNCT_2.isFunctionOf (FUNCT_1.inv F) B.carrier' A.carrier' :=
    invFunctor_isFunctionOf hA hB hF hiso
  have hObj11 : FUNCT_1.isOneToOne (CAT_1.Obj A B F) := th9 hA hB hF hiso.1
  have hObjDom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
    FUNCT_2.functionOf_dom_eq (CAT_1.Obj_spec hB hF.2.1).1 hB.1
  refine (def1 hB hA hGfnOf).mpr ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases th8 hA hB hF hiso hb with ⟨a, ha, hab⟩
    refine ⟨a, ha, ?_⟩
    have hida : CAT_1.idM A a ∈ RELAT_1.dom F := hFdom.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha)).1
    rw [← hab, ← CAT_1.th71 hB hF ha]
    exact (FUNCT_1.th34 hFfn hiso.1 hida).1
  · intro f hf
    rcases th7 hA hB hF hiso hf with ⟨g, hg, hfg⟩
    have hgdom : g ∈ RELAT_1.dom F := hFdom.symm ▸ hg
    have hGf : FUNCT_1.apply (FUNCT_1.inv F) f = g := by
      rw [← hfg]; exact (FUNCT_1.th34 hFfn hiso.1 hgdom).1
    have hdomg : CAT_1.dom A g ∈ A.carrier := CAT_1.dom_mem hA.1 hg
    have hcodg : CAT_1.cod A g ∈ A.carrier := CAT_1.cod_mem hA.1 hg
    have h72 := CAT_1.th72 hA hB hF hg
    rw [hfg] at h72
    constructor
    · rw [hGf, ← h72.1, ← CAT_1.th71 hB hF hdomg]
      exact (FUNCT_1.th34 hFfn hiso.1 (hFdom.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hA hdomg)).1)).1
    · rw [hGf, ← h72.2, ← CAT_1.th71 hB hF hcodg]
      exact (FUNCT_1.th34 hFfn hiso.1 (hFdom.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hA hcodg)).1)).1
  · intro f g hf hg hdc
    rcases th7 hA hB hF hiso hf with ⟨f', hf', hff'⟩
    rcases th7 hA hB hF hiso hg with ⟨g', hg', hgg'⟩
    have hGf : FUNCT_1.apply (FUNCT_1.inv F) f = f' := by
      rw [← hff']; exact (FUNCT_1.th34 hFfn hiso.1 (hFdom.symm ▸ hf')).1
    have hGg : FUNCT_1.apply (FUNCT_1.inv F) g = g' := by
      rw [← hgg']; exact (FUNCT_1.th34 hFfn hiso.1 (hFdom.symm ▸ hg')).1
    have h72f := CAT_1.th72 hA hB hF hf'
    have h72g := CAT_1.th72 hA hB hF hg'
    rw [hff'] at h72f
    rw [hgg'] at h72g
    have hObjEq : FUNCT_1.apply (CAT_1.Obj A B F) (CAT_1.dom A g') =
        FUNCT_1.apply (CAT_1.Obj A B F) (CAT_1.cod A f') := by
      change CAT_1.objApply A B F (CAT_1.dom A g') = CAT_1.objApply A B F (CAT_1.cod A f')
      rw [h72g.1, hdc, ← h72f.2]
    have hdc' : CAT_1.dom A g' = CAT_1.cod A f' :=
      hObj11 _ _ (hObjDom.symm ▸ CAT_1.dom_mem hA.1 hg') (hObjDom.symm ▸ CAT_1.cod_mem hA.1 hf') hObjEq
    have hcomp_mem : CAT_1.comp A g' f' ∈ RELAT_1.dom F :=
      hFdom.symm ▸ CAT_1.comp_mem ((CAT_1.th15 hA hf' hg').mp hdc')
    rw [hGf, hGg, ← hff', ← hgg', ← (CAT_1.th64 hA hB hF hf' hg' hdc').2]
    exact (FUNCT_1.th34 hFfn hiso.1 hcomp_mem).1

/-- Mizar `ISOCAT_1:def 3`: `F is isomorphic` iff `F is one-to-one ∧ rng F = B.carrier'`. -/
theorem def3 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    CAT_1.isIsomorphicFunctor A B F ↔ FUNCT_1.isOneToOne F ∧ RELAT_1.rng F = B.carrier' := by
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · rintro ⟨h11, hrng⟩
    refine ⟨h11, hrng, ?_⟩
    have hObjFn := (CAT_1.Obj_spec hB hF.2.1).1
    have hOfn := FUNCT_2.functionOf_isFunction hObjFn
    have hOdom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
      FUNCT_2.functionOf_dom_eq hObjFn hB.1
    have hFfn := FUNCT_2.functionOf_isFunction hF.1
    have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
    apply XBOOLE_0.def10.mpr
    refine ⟨(fun y hy => by rcases (FUNCT_1.def3 hOfn.2).mp hy with ⟨x, hx, rfl⟩; exact FUNCT_2.th5 hObjFn hB.1 (hOdom ▸ hx)), ?_⟩
    intro b hb
    have hidb : CAT_1.idM B b ∈ RELAT_1.rng F :=
      hrng.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hB hb)).1
    rcases (FUNCT_1.def3 hFfn.2).mp hidb with ⟨f, hfdom, hfb⟩
    have hf : f ∈ A.carrier' := hFdom ▸ hfdom
    have hdomf : CAT_1.dom A f ∈ A.carrier := CAT_1.dom_mem hA.1 hf
    have h72 := (CAT_1.th72 hA hB hF hf).1
    rw [← hfb, (CAT_1.mem_Hom.mp (CAT_1.th27 hB hb)).2.1] at h72
    exact (FUNCT_1.def3 hOfn.2).mpr ⟨CAT_1.dom A f, hOdom.symm ▸ hdomf, h72.symm⟩

/-- Mizar `ISOCAT_1:10`: if `F` is isomorphic, then `F"` is isomorphic. -/
theorem th10 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hiso : CAT_1.isIsomorphicFunctor A B F) :
    CAT_1.isIsomorphicFunctor B A (invFunctor F) := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have hG := invFunctor_isFunctor hA hB hF hiso
  refine (def3 hB hA hG).mpr ⟨?_, ?_⟩
  · exact FUNCT_1.th40 hFfn hiso.1
  · exact (FUNCT_1.th33 hiso.1).2.symm.trans hFdom

/-- Mizar `ISOCAT_1:11`: `(Obj F)" = Obj (F")`. -/
theorem th11 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hiso : CAT_1.isIsomorphicFunctor A B F) :
    FUNCT_1.inv (CAT_1.Obj A B F) = CAT_1.Obj B A (invFunctor F) := by
  have hG := invFunctor_isFunctor hA hB hF hiso
  have hObjF_fn := (CAT_1.Obj_spec hB hF.2.1).1
  have hObjF_11 := th9 hA hB hF hiso.1
  have hObjF_f := FUNCT_2.functionOf_isFunction hObjF_fn
  have hObjF_dom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
    FUNCT_2.functionOf_dom_eq hObjF_fn hB.1
  have hObjG_fn := (CAT_1.Obj_spec hA hG.2.1).1
  have hObjG_f := FUNCT_2.functionOf_isFunction hObjG_fn
  have hObjG_dom : RELAT_1.dom (CAT_1.Obj B A (invFunctor F)) = B.carrier :=
    FUNCT_2.functionOf_dom_eq hObjG_fn hA.1
  have hInvFn := FUNCT_1.inv_isFunction hObjF_f hObjF_11
  have hInvDom : RELAT_1.dom (FUNCT_1.inv (CAT_1.Obj A B F)) = B.carrier :=
    (FUNCT_1.th33 hObjF_11).1.symm.trans hiso.2.2
  apply FUNCT_1.th2 hInvFn hObjG_f (hInvDom.trans hObjG_dom.symm)
  intro b hb
  have hbB : b ∈ B.carrier := hInvDom ▸ hb
  rcases th8 hA hB hF hiso hbB with ⟨a, ha, hab⟩
  have h1 : FUNCT_1.apply (FUNCT_1.inv (CAT_1.Obj A B F)) b = a := by
    rw [← hab]
    exact (FUNCT_1.th34 hObjF_f hObjF_11 (hObjF_dom.symm ▸ ha)).1
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have hGid : FUNCT_1.apply (invFunctor F) (CAT_1.idM B b) = CAT_1.idM A a := by
    rw [← hab, ← CAT_1.th71 hB hF ha]
    exact (FUNCT_1.th34 hFfn hiso.1 (hFdom.symm ▸ (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha)).1)).1
  have h2 : FUNCT_1.apply (CAT_1.Obj B A (invFunctor F)) b = a :=
    NATTRA_1.th14 hB hA hG hbB ha hGid
  exact h1.trans h2.symm

/-- Mizar `ISOCAT_1:12`: `(F")" = F`. -/
theorem th12 {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (_hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hiso : CAT_1.isIsomorphicFunctor A B F) :
    invFunctor (invFunctor F) = F :=
  FUNCT_1.th43 (FUNCT_2.functionOf_isFunction hF.1) hiso.1

/-- Mizar `ISOCAT_1:13`: `F * F" = id B ∧ F" * F = id A` (in Lean: `comp (invFunctor F) F = id B`). -/
theorem th13 {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hiso : CAT_1.isIsomorphicFunctor A B F) :
    RELAT_1.comp (invFunctor F) F = CAT_1.idFunctor B ∧
    RELAT_1.comp F (invFunctor F) = CAT_1.idFunctor A := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have h39 := FUNCT_1.th39 hFfn hiso.1
  exact ⟨by rw [invFunctor, h39.2, hiso.2.1]; rfl,
         by rw [invFunctor, h39.1, hFdom]; rfl⟩

/-- Mizar `ISOCAT_1:14`: composition of isomorphic functors is isomorphic. -/
theorem th14 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B C G)
    (hFiso : CAT_1.isIsomorphicFunctor A B F) (hGiso : CAT_1.isIsomorphicFunctor B C G) :
    CAT_1.isIsomorphicFunctor A C (RELAT_1.comp F G) := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hGfn := FUNCT_2.functionOf_isFunction hG.1
  have hGdom : RELAT_1.dom G = B.carrier' := FUNCT_2.functionOf_dom_eq hG.1 hC.2.1
  have hGF : CAT_1.isFunctor A C (RELAT_1.comp F G) := CAT_1.th73 hA hB hC hF hG
  refine (def3 hA hC hGF).mpr ⟨FUNCT_1.th24 hFfn.2 hGfn.2 hFiso.1 hGiso.1, ?_⟩
  exact (RELAT_1.th28 (by rw [hFiso.2.1, hGdom])).trans hGiso.2.1

-- ============================================================================
-- Isomorphism of Categories (Def4, Th15..Th19)
-- ============================================================================

/-- Mizar `ISOCAT_1:def 4`: `A, B are_isomorphic` (`A ~= B`). -/
def areIsomorphicCat (A B : CAT_1.CatStr.{u}) : Prop :=
  ∃ F, CAT_1.isFunctor A B F ∧ CAT_1.isIsomorphicFunctor A B F

/-- Mizar `ISOCAT_1:def 4` (reflexivity). -/
theorem areIsomorphicCat_refl {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) :
    areIsomorphicCat A A :=
  ⟨CAT_1.idFunctor A, CAT_1.th74 hA, CAT_1.th80 hA⟩

/-- Mizar `ISOCAT_1:def 4` (symmetry). -/
theorem areIsomorphicCat_symm {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) (h : areIsomorphicCat A B) :
    areIsomorphicCat B A := by
  rcases h with ⟨F, hF, hiso⟩
  exact ⟨invFunctor F, invFunctor_isFunctor hA hB hF hiso, th10 hA hB hF hiso⟩

/-- Mizar `ISOCAT_1:15`: `A ~= B ∧ B ~= C → A ~= C`. -/
theorem th15 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hAB : areIsomorphicCat A B) (hBC : areIsomorphicCat B C) :
    areIsomorphicCat A C := by
  rcases hAB with ⟨F, hF, hFiso⟩
  rcases hBC with ⟨G, hG, hGiso⟩
  exact ⟨RELAT_1.comp F G, CAT_1.th73 hA hB hC hF hG, th14 hA hB hC hF hG hFiso hGiso⟩

/-- Mizar `ISOCAT_1:16`: `[:1Cat(o, m), A:] ~= A`. -/
theorem th16 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (o m : TarskiSet.{u}) :
    areIsomorphicCat (CAT_2.prodCat (CAT_1.oneCat_isCategory o m) hA) A := by
  have h1 := CAT_1.oneCat_isCategory o m
  have hP := CAT_2.prodCat_isCategory h1 hA
  let F := CAT_2.pr2Cat (CAT_1.oneCat o m) A
  have hF : CAT_1.isFunctor (CAT_2.prodCat h1 hA) A F := CAT_2.pr2Cat_isFunctor h1 hA
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = (CAT_2.prodCat h1 hA).carrier' :=
    FUNCT_2.functionOf_dom_eq hF.1 hA.2.1
  refine ⟨F, hF, (def3 hP hA hF).mpr ⟨?_, ?_⟩⟩
  · intro x1 x2 hx1 hx2 heq
    have hx1' : x1 ∈ (CAT_2.prodCat h1 hA).carrier' := hFdom ▸ hx1
    have hx2' : x2 ∈ (CAT_2.prodCat h1 hA).carrier' := hFdom ▸ hx2
    rcases CAT_2.th27 h1 hA hx1' with ⟨m1, f1, hm1, hf1, rfl⟩
    rcases CAT_2.th27 h1 hA hx2' with ⟨m2, f2, hm2, hf2, rfl⟩
    have hm1' : m1 = m := (TARSKI.def1 m m1).mp hm1
    have hm2' : m2 = m := (TARSKI.def1 m m2).mp hm2
    have h1eq : FUNCT_1.apply F (TARSKI.pair m1 f1) = f1 := FUNCT_3.def5 hm1 hf1
    have h2eq : FUNCT_1.apply F (TARSKI.pair m2 f2) = f2 := FUNCT_3.def5 hm2 hf2
    rw [hm1', hm2', ← h1eq, ← h2eq, heq]
  · apply XBOOLE_0.def10.mpr
    refine ⟨(fun y hy => by rcases (FUNCT_1.def3 hFfn.2).mp hy with ⟨x, hx, rfl⟩; exact FUNCT_2.th5 hF.1 (by first | exact hA.2.1 | exact hBA.2.1 | exact hR.2.1) (hFdom ▸ hx)), ?_⟩
    intro f hf
    have hm : m ∈ (CAT_1.oneCat o m).carrier' := (TARSKI.def1 m m).mpr rfl
    have hpair : TARSKI.pair m f ∈ RELAT_1.dom F :=
      hFdom.symm ▸ (ZFMISC_1.th87).mpr ⟨hm, hf⟩
    exact (FUNCT_1.def3 hFfn.2).mpr ⟨TARSKI.pair m f, hpair, (FUNCT_3.def5 hm hf).symm⟩

/-- Mizar `ISOCAT_1:17`: `[:A, B:] ~= [:B, A:]`. -/
theorem th17 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B) :
    areIsomorphicCat (CAT_2.prodCat hA hB) (CAT_2.prodCat hB hA) := by
  have hAB := CAT_2.prodCat_isCategory hA hB
  have hBA := CAT_2.prodCat_isCategory hB hA
  have hEx := CAT_3.mk_func (I := (CAT_2.prodCat hA hB).carrier') hBA.2.1
    (fun x => TARSKI.pair (XTUPLE_0.snd x) (XTUPLE_0.fst x))
    (fun x hx => by
      rcases CAT_2.th27 hA hB hx with ⟨f, g, hf, hg, rfl⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact (ZFMISC_1.th87).mpr ⟨hg, hf⟩)
  rcases hEx with ⟨F, hFfnOf, hFpt⟩
  have hFapp : ∀ f g, f ∈ A.carrier' → g ∈ B.carrier' →
      FUNCT_1.apply F (TARSKI.pair f g) = TARSKI.pair g f := by
    intro f g hf hg
    have hmem : TARSKI.pair f g ∈ (CAT_2.prodCat hA hB).carrier' := (ZFMISC_1.th87).mpr ⟨hf, hg⟩
    rw [hFpt _ hmem, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hF : CAT_1.isFunctor (CAT_2.prodCat hA hB) (CAT_2.prodCat hB hA) F := by
    refine (def1 hAB hBA hFfnOf).mpr ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases CAT_2.th25 hA hB hx with ⟨a, b, ha, hb, rfl⟩
      refine ⟨TARSKI.pair b a, (ZFMISC_1.th87).mpr ⟨hb, ha⟩, ?_⟩
      rw [CAT_2.th31 hA hB ha hb, CAT_2.th31 hB hA hb ha]
      exact hFapp _ _ (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha)).1 (CAT_1.mem_Hom.mp (CAT_1.th27 hB hb)).1
    · intro x hx
      rcases CAT_2.th27 hA hB hx with ⟨f, g, hf, hg, rfl⟩
      have hdom := CAT_2.th28 hA hB hf hg
      rw [hFapp f g hf hg, hdom.1, hdom.2]
      have hdom' := CAT_2.th28 hB hA hg hf
      rw [hdom'.1, hdom'.2,
        CAT_2.th31 hA hB (CAT_1.dom_mem hA.1 hf) (CAT_1.dom_mem hB.1 hg),
        CAT_2.th31 hA hB (CAT_1.cod_mem hA.1 hf) (CAT_1.cod_mem hB.1 hg),
        CAT_2.th31 hB hA (CAT_1.dom_mem hB.1 hg) (CAT_1.dom_mem hA.1 hf),
        CAT_2.th31 hB hA (CAT_1.cod_mem hB.1 hg) (CAT_1.cod_mem hA.1 hf)]
      exact ⟨hFapp _ _ (CAT_1.mem_Hom.mp (CAT_1.th27 hA (CAT_1.dom_mem hA.1 hf))).1
          (CAT_1.mem_Hom.mp (CAT_1.th27 hB (CAT_1.dom_mem hB.1 hg))).1,
        hFapp _ _ (CAT_1.mem_Hom.mp (CAT_1.th27 hA (CAT_1.cod_mem hA.1 hf))).1
          (CAT_1.mem_Hom.mp (CAT_1.th27 hB (CAT_1.cod_mem hB.1 hg))).1⟩
    · intro x y hx hy hdc
      rcases CAT_2.th27 hA hB hx with ⟨f1, g1, hf1, hg1, rfl⟩
      rcases CAT_2.th27 hA hB hy with ⟨f2, g2, hf2, hg2, rfl⟩
      have hdom1 := CAT_2.th28 hA hB hf1 hg1
      have hdom2 := CAT_2.th28 hA hB hf2 hg2
      rw [hdom2.1, hdom1.2] at hdc
      have ⟨hdf, hdg⟩ := XTUPLE_0.th1 hdc
      rw [CAT_2.th29 hA hB hf1 hf2 hg1 hg2 hdf hdg,
        hFapp _ _ (CAT_1.comp_mem ((CAT_1.th15 hA hf1 hf2).mp hdf))
          (CAT_1.comp_mem ((CAT_1.th15 hB hg1 hg2).mp hdg)),
        hFapp f1 g1 hf1 hg1, hFapp f2 g2 hf2 hg2,
        CAT_2.th29 hB hA hg1 hg2 hf1 hf2 hdg hdf]
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = (CAT_2.prodCat hA hB).carrier' :=
    FUNCT_2.functionOf_dom_eq hF.1 hBA.2.1
  refine ⟨F, hF, (def3 hAB hBA hF).mpr ⟨?_, ?_⟩⟩
  · intro x1 x2 hx1 hx2 heq
    rcases CAT_2.th27 hA hB (hFdom ▸ hx1) with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases CAT_2.th27 hA hB (hFdom ▸ hx2) with ⟨f2, g2, hf2, hg2, rfl⟩
    rw [hFapp f1 g1 hf1 hg1, hFapp f2 g2 hf2 hg2] at heq
    have ⟨hg, hf⟩ := XTUPLE_0.th1 heq
    rw [hf, hg]
  · apply XBOOLE_0.def10.mpr
    refine ⟨(fun y hy => by rcases (FUNCT_1.def3 hFfn.2).mp hy with ⟨x, hx, rfl⟩; exact FUNCT_2.th5 hF.1 (by first | exact hA.2.1 | exact hBA.2.1 | exact hR.2.1) (hFdom ▸ hx)), ?_⟩
    intro y hy
    rcases CAT_2.th27 hB hA hy with ⟨g, f, hg, hf, rfl⟩
    exact (FUNCT_1.def3 hFfn.2).mpr
      ⟨TARSKI.pair f g, hFdom.symm ▸ (ZFMISC_1.th87).mpr ⟨hf, hg⟩, (hFapp f g hf hg).symm⟩

/-- Mizar `ISOCAT_1:18`: `[:[:A, B:], C:] ~= [:A, [:B, C:]:]`. -/
theorem th18 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) :
    areIsomorphicCat
      (CAT_2.prodCat (CAT_2.prodCat_isCategory hA hB) hC)
      (CAT_2.prodCat hA (CAT_2.prodCat_isCategory hB hC)) := by
  have hAB := CAT_2.prodCat_isCategory hA hB
  have hBC := CAT_2.prodCat_isCategory hB hC
  have hL := CAT_2.prodCat_isCategory hAB hC
  have hR := CAT_2.prodCat_isCategory hA hBC
  have hEx := CAT_3.mk_func (I := (CAT_2.prodCat hAB hC).carrier') hR.2.1
    (fun x => TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst x))
      (TARSKI.pair (XTUPLE_0.snd (XTUPLE_0.fst x)) (XTUPLE_0.snd x)))
    (fun x hx => by
      rcases CAT_2.th27 hAB hC hx with ⟨fg, h, hfg, hh, rfl⟩
      rcases CAT_2.th27 hA hB hfg with ⟨f, g, hf, hg, rfl⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact (ZFMISC_1.th87).mpr ⟨hf, (ZFMISC_1.th87).mpr ⟨hg, hh⟩⟩)
  rcases hEx with ⟨F, hFfnOf, hFpt⟩
  have hFapp : ∀ f g h, f ∈ A.carrier' → g ∈ B.carrier' → h ∈ C.carrier' →
      FUNCT_1.apply F (TARSKI.pair (TARSKI.pair f g) h) =
        TARSKI.pair f (TARSKI.pair g h) := by
    intro f g h hf hg hh
    have hmem : TARSKI.pair (TARSKI.pair f g) h ∈ (CAT_2.prodCat hAB hC).carrier' :=
      (ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hf, hg⟩, hh⟩
    rw [hFpt _ hmem, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hF : CAT_1.isFunctor (CAT_2.prodCat hAB hC) (CAT_2.prodCat hA hBC) F := by
    refine (def1 hL hR hFfnOf).mpr ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases CAT_2.th25 hAB hC hx with ⟨ab, c, hab, hc, rfl⟩
      rcases CAT_2.th25 hA hB hab with ⟨a, b, ha, hb, rfl⟩
      refine ⟨TARSKI.pair a (TARSKI.pair b c),
        (ZFMISC_1.th87).mpr ⟨ha, (ZFMISC_1.th87).mpr ⟨hb, hc⟩⟩, ?_⟩
      rw [CAT_2.th31 hAB hC ((ZFMISC_1.th87).mpr ⟨ha, hb⟩) hc,
        CAT_2.th31 hA hB ha hb,
        CAT_2.th31 hA hBC ha ((ZFMISC_1.th87).mpr ⟨hb, hc⟩),
        CAT_2.th31 hB hC hb hc]
      exact hFapp _ _ _
        (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha)).1
        (CAT_1.mem_Hom.mp (CAT_1.th27 hB hb)).1
        (CAT_1.mem_Hom.mp (CAT_1.th27 hC hc)).1
    · intro x hx
      rcases CAT_2.th27 hAB hC hx with ⟨fg, h, hfg, hh, rfl⟩
      rcases CAT_2.th27 hA hB hfg with ⟨f, g, hf, hg, rfl⟩
      have hdomAB := CAT_2.th28 hA hB hf hg
      have hdomL := CAT_2.th28 hAB hC hfg hh
      rw [hdomAB.1, hdomAB.2] at hdomL
      have hdomBC := CAT_2.th28 hB hC hg hh
      have hdomR := CAT_2.th28 hA hBC hf ((ZFMISC_1.th87).mpr ⟨hg, hh⟩)
      rw [hdomBC.1, hdomBC.2] at hdomR
      rw [hFapp f g h hf hg hh, hdomL.1, hdomL.2, hdomR.1, hdomR.2]
      constructor
      · rw [CAT_2.th31 hAB hC ((ZFMISC_1.th87).mpr ⟨CAT_1.dom_mem hA.1 hf, CAT_1.dom_mem hB.1 hg⟩) (CAT_1.dom_mem hC.1 hh),
          CAT_2.th31 hA hB (CAT_1.dom_mem hA.1 hf) (CAT_1.dom_mem hB.1 hg),
          CAT_2.th31 hA hBC (CAT_1.dom_mem hA.1 hf) ((ZFMISC_1.th87).mpr ⟨CAT_1.dom_mem hB.1 hg, CAT_1.dom_mem hC.1 hh⟩),
          CAT_2.th31 hB hC (CAT_1.dom_mem hB.1 hg) (CAT_1.dom_mem hC.1 hh)]
        exact hFapp _ _ _
          (CAT_1.mem_Hom.mp (CAT_1.th27 hA (CAT_1.dom_mem hA.1 hf))).1
          (CAT_1.mem_Hom.mp (CAT_1.th27 hB (CAT_1.dom_mem hB.1 hg))).1
          (CAT_1.mem_Hom.mp (CAT_1.th27 hC (CAT_1.dom_mem hC.1 hh))).1
      · rw [CAT_2.th31 hAB hC ((ZFMISC_1.th87).mpr ⟨CAT_1.cod_mem hA.1 hf, CAT_1.cod_mem hB.1 hg⟩) (CAT_1.cod_mem hC.1 hh),
          CAT_2.th31 hA hB (CAT_1.cod_mem hA.1 hf) (CAT_1.cod_mem hB.1 hg),
          CAT_2.th31 hA hBC (CAT_1.cod_mem hA.1 hf) ((ZFMISC_1.th87).mpr ⟨CAT_1.cod_mem hB.1 hg, CAT_1.cod_mem hC.1 hh⟩),
          CAT_2.th31 hB hC (CAT_1.cod_mem hB.1 hg) (CAT_1.cod_mem hC.1 hh)]
        exact hFapp _ _ _
          (CAT_1.mem_Hom.mp (CAT_1.th27 hA (CAT_1.cod_mem hA.1 hf))).1
          (CAT_1.mem_Hom.mp (CAT_1.th27 hB (CAT_1.cod_mem hB.1 hg))).1
          (CAT_1.mem_Hom.mp (CAT_1.th27 hC (CAT_1.cod_mem hC.1 hh))).1
    · intro x y hx hy hdc
      rcases CAT_2.th27 hAB hC hx with ⟨fg1, h1, hfg1, hh1, rfl⟩
      rcases CAT_2.th27 hA hB hfg1 with ⟨f1, g1, hf1, hg1, rfl⟩
      rcases CAT_2.th27 hAB hC hy with ⟨fg2, h2, hfg2, hh2, rfl⟩
      rcases CAT_2.th27 hA hB hfg2 with ⟨f2, g2, hf2, hg2, rfl⟩
      have hdom1 := CAT_2.th28 hAB hC hfg1 hh1
      have hdom2 := CAT_2.th28 hAB hC hfg2 hh2
      rw [hdom2.1, hdom1.2] at hdc
      have ⟨hdfg, hdh⟩ := XTUPLE_0.th1 hdc
      rw [(CAT_2.th28 hA hB hf2 hg2).1, (CAT_2.th28 hA hB hf1 hg1).2] at hdfg
      have ⟨hdf, hdg⟩ := XTUPLE_0.th1 hdfg
      rw [CAT_2.th29 hAB hC hfg1 hfg2 hh1 hh2
            (by rw [(CAT_2.th28 hA hB hf2 hg2).1, (CAT_2.th28 hA hB hf1 hg1).2, hdf, hdg]) hdh,
        CAT_2.th29 hA hB hf1 hf2 hg1 hg2 hdf hdg,
        hFapp _ _ _ (CAT_1.comp_mem ((CAT_1.th15 hA hf1 hf2).mp hdf))
          (CAT_1.comp_mem ((CAT_1.th15 hB hg1 hg2).mp hdg))
          (CAT_1.comp_mem ((CAT_1.th15 hC hh1 hh2).mp hdh)),
        hFapp f1 g1 h1 hf1 hg1 hh1, hFapp f2 g2 h2 hf2 hg2 hh2,
        CAT_2.th29 hA hBC hf1 hf2 ((ZFMISC_1.th87).mpr ⟨hg1, hh1⟩) ((ZFMISC_1.th87).mpr ⟨hg2, hh2⟩) hdf
          (by rw [(CAT_2.th28 hB hC hg2 hh2).1, (CAT_2.th28 hB hC hg1 hh1).2, hdg, hdh]),
        CAT_2.th29 hB hC hg1 hg2 hh1 hh2 hdg hdh]
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFdom : RELAT_1.dom F = (CAT_2.prodCat hAB hC).carrier' :=
    FUNCT_2.functionOf_dom_eq hF.1 hR.2.1
  refine ⟨F, hF, (def3 hL hR hF).mpr ⟨?_, ?_⟩⟩
  · intro x1 x2 hx1 hx2 heq
    rcases CAT_2.th27 hAB hC (hFdom ▸ hx1) with ⟨fg1, h1, hfg1, hh1, rfl⟩
    rcases CAT_2.th27 hA hB hfg1 with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases CAT_2.th27 hAB hC (hFdom ▸ hx2) with ⟨fg2, h2, hfg2, hh2, rfl⟩
    rcases CAT_2.th27 hA hB hfg2 with ⟨f2, g2, hf2, hg2, rfl⟩
    rw [hFapp f1 g1 h1 hf1 hg1 hh1, hFapp f2 g2 h2 hf2 hg2 hh2] at heq
    have ⟨hf, hgh⟩ := XTUPLE_0.th1 heq
    have ⟨hg, hh⟩ := XTUPLE_0.th1 hgh
    rw [hf, hg, hh]
  · apply XBOOLE_0.def10.mpr
    refine ⟨(fun y hy => by rcases (FUNCT_1.def3 hFfn.2).mp hy with ⟨x, hx, rfl⟩; exact FUNCT_2.th5 hF.1 (by first | exact hA.2.1 | exact hBA.2.1 | exact hR.2.1) (hFdom ▸ hx)), ?_⟩
    intro y hy
    rcases CAT_2.th27 hA hBC hy with ⟨f, gh, hf, hgh, rfl⟩
    rcases CAT_2.th27 hB hC hgh with ⟨g, h, hg, hh, rfl⟩
    exact (FUNCT_1.def3 hFfn.2).mpr
      ⟨TARSKI.pair (TARSKI.pair f g) h,
        hFdom.symm ▸ (ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hf, hg⟩, hh⟩,
        (hFapp f g h hf hg hh).symm⟩

/-- Mizar `ISOCAT_1:19`: `A ~= B ∧ C ~= D → [:A, C:] ~= [:B, D:]`. -/
theorem th19 {A B C D : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    (hAB : areIsomorphicCat A B) (hCD : areIsomorphicCat C D) :
    areIsomorphicCat (CAT_2.prodCat hA hC) (CAT_2.prodCat hB hD) := by
  rcases hAB with ⟨F, hF, hFiso⟩
  rcases hCD with ⟨G, hG, hGiso⟩
  have hAC := CAT_2.prodCat_isCategory hA hC
  have hBD := CAT_2.prodCat_isCategory hB hD
  have hEx := CAT_3.mk_func (I := (CAT_2.prodCat hA hC).carrier') hBD.2.1
    (fun x => TARSKI.pair (FUNCT_1.apply F (XTUPLE_0.fst x)) (FUNCT_1.apply G (XTUPLE_0.snd x)))
    (fun x hx => by
      rcases CAT_2.th27 hA hC hx with ⟨f, g, hf, hg, rfl⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact (ZFMISC_1.th87).mpr ⟨CAT_1.functor_apply_mem hB hF.1 hf,
        CAT_1.functor_apply_mem hD hG.1 hg⟩)
  rcases hEx with ⟨H, hHfnOf, hHpt⟩
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  have hGdom : RELAT_1.dom G = C.carrier' := FUNCT_2.functionOf_dom_eq hG.1 hD.2.1
  have hHapp : ∀ f g, f ∈ A.carrier' → g ∈ C.carrier' →
      FUNCT_1.apply H (TARSKI.pair f g) = TARSKI.pair (FUNCT_1.apply F f) (FUNCT_1.apply G g) := by
    intro f g hf hg
    have hmem : TARSKI.pair f g ∈ (CAT_2.prodCat hA hC).carrier' := (ZFMISC_1.th87).mpr ⟨hf, hg⟩
    rw [hHpt _ hmem, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hH : CAT_1.isFunctor (CAT_2.prodCat hA hC) (CAT_2.prodCat hB hD) H := by
    refine (def1 hAC hBD hHfnOf).mpr ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases CAT_2.th25 hA hC hx with ⟨a, c, ha, hc, rfl⟩
      refine ⟨TARSKI.pair (CAT_1.objApply A B F a) (CAT_1.objApply C D G c),
        (ZFMISC_1.th87).mpr ⟨CAT_1.objApply_mem hB hF ha, CAT_1.objApply_mem hD hG hc⟩, ?_⟩
      rw [CAT_2.th31 hA hC ha hc,
        hHapp _ _ (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha)).1 (CAT_1.mem_Hom.mp (CAT_1.th27 hC hc)).1,
        CAT_1.th71 hB hF ha, CAT_1.th71 hD hG hc,
        CAT_2.th31 hB hD (CAT_1.objApply_mem hB hF ha) (CAT_1.objApply_mem hD hG hc)]
    · intro x hx
      rcases CAT_2.th27 hA hC hx with ⟨f, g, hf, hg, rfl⟩
      have hFf := CAT_1.functor_apply_mem hB hF.1 hf
      have hGg := CAT_1.functor_apply_mem hD hG.1 hg
      have hdomAC := CAT_2.th28 hA hC hf hg
      have hdomBD := CAT_2.th28 hB hD hFf hGg
      rw [hHapp f g hf hg, hdomAC.1, hdomAC.2, hdomBD.1, hdomBD.2]
      have h63F := CAT_1.th63 hF hf
      have h63G := CAT_1.th63 hG hg
      constructor
      · rw [CAT_2.th31 hA hC (CAT_1.dom_mem hA.1 hf) (CAT_1.dom_mem hC.1 hg),
          hHapp _ _ (CAT_1.mem_Hom.mp (CAT_1.th27 hA (CAT_1.dom_mem hA.1 hf))).1
            (CAT_1.mem_Hom.mp (CAT_1.th27 hC (CAT_1.dom_mem hC.1 hg))).1,
          h63F.1, h63G.1,
          CAT_2.th31 hB hD (CAT_1.dom_mem hB.1 hFf) (CAT_1.dom_mem hD.1 hGg)]
      · rw [CAT_2.th31 hA hC (CAT_1.cod_mem hA.1 hf) (CAT_1.cod_mem hC.1 hg),
          hHapp _ _ (CAT_1.mem_Hom.mp (CAT_1.th27 hA (CAT_1.cod_mem hA.1 hf))).1
            (CAT_1.mem_Hom.mp (CAT_1.th27 hC (CAT_1.cod_mem hC.1 hg))).1,
          h63F.2, h63G.2,
          CAT_2.th31 hB hD (CAT_1.cod_mem hB.1 hFf) (CAT_1.cod_mem hD.1 hGg)]
    · intro x y hx hy hdc
      rcases CAT_2.th27 hA hC hx with ⟨f1, g1, hf1, hg1, rfl⟩
      rcases CAT_2.th27 hA hC hy with ⟨f2, g2, hf2, hg2, rfl⟩
      rw [(CAT_2.th28 hA hC hf2 hg2).1, (CAT_2.th28 hA hC hf1 hg1).2] at hdc
      have ⟨hdf, hdg⟩ := XTUPLE_0.th1 hdc
      have hFf1 := CAT_1.functor_apply_mem hB hF.1 hf1
      have hFf2 := CAT_1.functor_apply_mem hB hF.1 hf2
      have hGg1 := CAT_1.functor_apply_mem hD hG.1 hg1
      have hGg2 := CAT_1.functor_apply_mem hD hG.1 hg2
      have hdF : CAT_1.dom B (FUNCT_1.apply F f2) = CAT_1.cod B (FUNCT_1.apply F f1) := by
        rw [← (CAT_1.th72 hA hB hF hf2).1, ← (CAT_1.th72 hA hB hF hf1).2, hdf]
      have hdG : CAT_1.dom D (FUNCT_1.apply G g2) = CAT_1.cod D (FUNCT_1.apply G g1) := by
        rw [← (CAT_1.th72 hC hD hG hg2).1, ← (CAT_1.th72 hC hD hG hg1).2, hdg]
      rw [CAT_2.th29 hA hC hf1 hf2 hg1 hg2 hdf hdg,
        hHapp _ _ (CAT_1.comp_mem ((CAT_1.th15 hA hf1 hf2).mp hdf))
          (CAT_1.comp_mem ((CAT_1.th15 hC hg1 hg2).mp hdg)),
        (CAT_1.th64 hA hB hF hf1 hf2 hdf).2, (CAT_1.th64 hC hD hG hg1 hg2 hdg).2,
        hHapp f1 g1 hf1 hg1, hHapp f2 g2 hf2 hg2,
        CAT_2.th29 hB hD hFf1 hFf2 hGg1 hGg2 hdF hdG]
  have hHfn := FUNCT_2.functionOf_isFunction hH.1
  have hHdom : RELAT_1.dom H = (CAT_2.prodCat hA hC).carrier' :=
    FUNCT_2.functionOf_dom_eq hH.1 hBD.2.1
  refine ⟨H, hH, (def3 hAC hBD hH).mpr ⟨?_, ?_⟩⟩
  · intro x1 x2 hx1 hx2 heq
    rcases CAT_2.th27 hA hC (hHdom ▸ hx1) with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases CAT_2.th27 hA hC (hHdom ▸ hx2) with ⟨f2, g2, hf2, hg2, rfl⟩
    rw [hHapp f1 g1 hf1 hg1, hHapp f2 g2 hf2 hg2] at heq
    have ⟨hf, hg⟩ := XTUPLE_0.th1 heq
    rw [hFiso.1 _ _ (hFdom.symm ▸ hf1) (hFdom.symm ▸ hf2) hf,
        hGiso.1 _ _ (hGdom.symm ▸ hg1) (hGdom.symm ▸ hg2) hg]
  · apply XBOOLE_0.def10.mpr
    refine ⟨(fun y hy => by rcases (FUNCT_1.def3 hHfn.2).mp hy with ⟨x, hx, rfl⟩; exact FUNCT_2.th5 hH.1 hBD.2.1 (hHdom ▸ hx)), ?_⟩
    intro y hy
    rcases CAT_2.th27 hB hD hy with ⟨f', g', hf', hg', rfl⟩
    rcases th7 hA hB hF hFiso hf' with ⟨f, hf, hff'⟩
    rcases th7 hC hD hG hGiso hg' with ⟨g, hg, hgg'⟩
    refine (FUNCT_1.def3 hHfn.2).mpr
      ⟨TARSKI.pair f g, hHdom.symm ▸ (ZFMISC_1.th87).mpr ⟨hf, hg⟩, ?_⟩
    rw [hHapp f g hf hg, hff', hgg']


-- ============================================================================
-- Whiskering and Horizontal Composition of Natural Transformations
-- (Def5..Def9, Th20..Th44)
-- ============================================================================

private theorem comp_isFunctionOf {f g X Y Z : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hZ : Z ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
  have hffn := FUNCT_2.functionOf_isFunction hf
  have hgfn := FUNCT_2.functionOf_isFunction hg
  have hfdom : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hY
  have hgdom : RELAT_1.dom g = Y := FUNCT_2.functionOf_dom_eq hg hZ
  have hfrng : RELAT_1.rng f ⊆ Y := by
    intro y hy
    rcases (FUNCT_1.def3 hffn.2).mp hy with ⟨x, hx, rfl⟩
    exact FUNCT_2.th5 hf hY (hfdom ▸ hx)
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = X :=
    (RELAT_1.th27 (hgdom.symm ▸ hfrng)).trans hfdom
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) :=
    ⟨RELAT_1.comp_isRelation f g, FUNCT_1.comp_isFunctionLike hffn.2 hgfn.2⟩
  have hRel : RELSET_1.isRelationOf (RELAT_1.comp f g) X Z := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, hxy⟩
    rw [hxy]
    have hxy' : TARSKI.pair x y ∈ RELAT_1.comp f g := hxy ▸ hz
    have hx : x ∈ X := hdom ▸ RELAT_1.pair_mem_dom hxy'
    have hy : y ∈ Z := by
      rcases (RELAT_1.def8 f g x y).mp hxy' with ⟨w, hxw, hwy⟩
      exact ((ZFMISC_1.th87).mp (hg.1.2 _ hwy)).2
    exact (ZFMISC_1.th87).mpr ⟨hx, hy⟩
  exact ⟨⟨hfn, hRel⟩, FUNCT_2.total_isQuasiTotal hRel hdom⟩

private theorem idFunctor_isFunctor {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    CAT_1.isFunctor C C (CAT_1.idFunctor C) :=
  CAT_1.th74 hC

/-- Mizar `ISOCAT_1:def 5`: left whiskering `G * t` of a transformation `t : F1 ⇒ F2` by `G : B → C`. -/
noncomputable def whiskerLeft (G t : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp t G

/-- Mizar `ISOCAT_1:def 5` (coherence): `G * t` is a transformation of `G * F1, G * F2`. -/
theorem whiskerLeft_isTransformation {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {F1 F2 t G : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG : CAT_1.isFunctor B C G)
    (ht : NATTRA_1.isTransformation A B F1 F2 t) :
    NATTRA_1.isTransformation A C (RELAT_1.comp F1 G) (RELAT_1.comp F2 G)
      (whiskerLeft G t) := by
  have htfn := FUNCT_2.functionOf_isFunction ht.1
  have hGfn := FUNCT_2.functionOf_isFunction hG.1
  have htdom : RELAT_1.dom t = A.carrier := FUNCT_2.functionOf_dom_eq ht.1 hB.2.1
  refine ⟨comp_isFunctionOf ht.1 hG.1 hB.2.1 hC.2.1, fun a ha => ?_⟩
  rw [whiskerLeft, FUNCT_1.th13 htfn.2 hGfn.2 (htdom.symm ▸ ha),
    CAT_1.th76 hA hB hC hF1 hG ha, CAT_1.th76 hA hB hC hF2 hG ha]
  exact CAT_1.th81 hB hC hG (ht.2 a ha)

/-- Mizar `ISOCAT_1:def 6`: right whiskering `t * F` of a transformation `t : G1 ⇒ G2` by `F : A → B`. -/
noncomputable def whiskerRight (A B : CAT_1.CatStr.{u}) (t F : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (CAT_1.Obj A B F) t

/-- Mizar `ISOCAT_1:def 6` (coherence): `t * F` is a transformation of `G1 * F, G2 * F`. -/
theorem whiskerRight_isTransformation {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {F G1 G2 t : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (ht : NATTRA_1.isTransformation B C G1 G2 t) :
    NATTRA_1.isTransformation A C (RELAT_1.comp F G1) (RELAT_1.comp F G2)
      (whiskerRight A B t F) := by
  have hObjFn := (CAT_1.Obj_spec hB hF.2.1).1
  have hOfn := FUNCT_2.functionOf_isFunction hObjFn
  have hOdom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
    FUNCT_2.functionOf_dom_eq hObjFn hB.1
  have htfn := FUNCT_2.functionOf_isFunction ht.1
  refine ⟨comp_isFunctionOf hObjFn ht.1 hB.1 hC.2.1, fun a ha => ?_⟩
  rw [whiskerRight, FUNCT_1.th13 hOfn.2 htfn.2 (hOdom.symm ▸ ha),
    CAT_1.th76 hA hB hC hF hG1 ha, CAT_1.th76 hA hB hC hF hG2 ha]
  exact ht.2 (CAT_1.objApply A B F a) (CAT_1.objApply_mem hB hF ha)

/-- Mizar `ISOCAT_1:20`: `(t * F).a = t.(F.a)` for transformations. -/
theorem th20 {A B C : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (_hC : CAT_1.isCategory C) {F G1 G2 t a : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (ht : NATTRA_1.isTransformation B C G1 G2 t) (ha : a ∈ A.carrier) :
    FUNCT_1.apply (whiskerRight A B t F) a = FUNCT_1.apply t (CAT_1.objApply A B F a) := by
  have hObjFn := (CAT_1.Obj_spec hB hF.2.1).1
  have hOfn := FUNCT_2.functionOf_isFunction hObjFn
  have hOdom : RELAT_1.dom (CAT_1.Obj A B F) = A.carrier :=
    FUNCT_2.functionOf_dom_eq hObjFn hB.1
  have htfn := FUNCT_2.functionOf_isFunction ht.1
  exact FUNCT_1.th13 hOfn.2 htfn.2 (hOdom.symm ▸ ha)

/-- Mizar `ISOCAT_1:21`: `(G * t).a = G/.(t.a)` for transformations. -/
theorem th21 {A B C : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (_hC : CAT_1.isCategory C) {F1 F2 t G a : TarskiSet.{u}}
    (hG : CAT_1.isFunctor B C G)
    (ht : NATTRA_1.isTransformation A B F1 F2 t) (ha : a ∈ A.carrier) :
    FUNCT_1.apply (whiskerLeft G t) a = CAT_3.functorMor G (FUNCT_1.apply t a) := by
  have htfn := FUNCT_2.functionOf_isFunction ht.1
  have hGfn := FUNCT_2.functionOf_isFunction hG.1
  have htdom : RELAT_1.dom t = A.carrier := FUNCT_2.functionOf_dom_eq ht.1 hB.2.1
  exact FUNCT_1.th13 htfn.2 hGfn.2 (htdom.symm ▸ ha)

/-- Mizar `ISOCAT_1:def 7` (coherence): `G * t` is a natural transformation of `G * F1, G * F2`. -/
theorem whiskerLeft_isNaturalTransformation {A B C : CAT_1.CatStr.{u}}
    (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {F1 F2 t G : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG : CAT_1.isFunctor B C G)
    (ht : NATTRA_1.isNaturalTransformation A B F1 F2 t) :
    NATTRA_1.isNaturalTransformation A C (RELAT_1.comp F1 G) (RELAT_1.comp F2 G)
      (whiskerLeft G t) := by
  refine ⟨whiskerLeft_isTransformation hA hB hC hF1 hF2 hG ht.1, fun a b ha hb f hf => ?_⟩
  rw [th21 hA hB hC hG ht.1 ha, th21 hA hB hC hG ht.1 hb,
    NATTRA_1.th11 hA hB hF1 hG hf, NATTRA_1.th11 hA hB hF2 hG hf]
  change CAT_1.comp C (FUNCT_1.apply G (FUNCT_1.apply t b)) (FUNCT_1.apply G (FUNCT_1.apply F1 f)) =
    CAT_1.comp C (FUNCT_1.apply G (FUNCT_1.apply F2 f)) (FUNCT_1.apply G (FUNCT_1.apply t a))
  rw [← NATTRA_1.th13 hB hC hG (CAT_1.th81 hA hB hF1 hf) (ht.1.2 b hb),
    ← NATTRA_1.th13 hB hC hG (ht.1.2 a ha) (CAT_1.th81 hA hB hF2 hf),
    ht.2 a b ha hb f hf]

/-- Mizar `ISOCAT_1:def 8` (coherence): `t * F` is a natural transformation of `G1 * F, G2 * F`. -/
theorem whiskerRight_isNaturalTransformation {A B C : CAT_1.CatStr.{u}}
    (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {F G1 G2 t : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    NATTRA_1.isNaturalTransformation A C (RELAT_1.comp F G1) (RELAT_1.comp F G2)
      (whiskerRight A B t F) := by
  refine ⟨whiskerRight_isTransformation hA hB hC hF hG1 hG2 ht.1, fun a b ha hb f hf => ?_⟩
  rw [th20 hA hB hC hF ht.1 ha, th20 hA hB hC hF ht.1 hb,
    NATTRA_1.th11 hA hB hF hG1 hf, NATTRA_1.th11 hA hB hF hG2 hf]
  exact ht.2 (CAT_1.objApply A B F a) (CAT_1.objApply A B F b)
    (CAT_1.objApply_mem hB hF ha) (CAT_1.objApply_mem hB hF hb)
    (FUNCT_1.apply F f) (CAT_1.th81 hA hB hF hf)

/-- Mizar `ISOCAT_1:22`: composition of naturally transformable functors is naturally transformable. -/
theorem th22 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 G1 G2 : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (hFnt : NATTRA_1.isNaturallyTransformableTo A B F1 F2)
    (hGnt : NATTRA_1.isNaturallyTransformableTo B C G1 G2) :
    NATTRA_1.isNaturallyTransformableTo A C (RELAT_1.comp F1 G1) (RELAT_1.comp F2 G2) := by
  rcases hFnt with ⟨hFtr, s, hs⟩
  rcases hGnt with ⟨hGtr, t, ht⟩
  refine ⟨th5 hA hB hC hF1 hF2 hG1 hG2 hFtr hGtr,
    NATTRA_1.compTrans A C (whiskerRight A B t F2) (whiskerLeft G1 s),
    NATTRA_1.compTrans_isNaturalTransformation hA hC
      (CAT_1.th73 hA hB hC hF1 hG1) (CAT_1.th73 hA hB hC hF2 hG1) (CAT_1.th73 hA hB hC hF2 hG2)
      (whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG1 hs)
      (whiskerRight_isNaturalTransformation hA hB hC hF2 hG1 hG2 ht)⟩

/-- Mizar `ISOCAT_1:23`: `(G * t).a = G/.(t.a)` for natural transformations. -/
theorem th23 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 t G a : TarskiSet.{u}}
    (hG : CAT_1.isFunctor B C G)
    (ht : NATTRA_1.isNaturalTransformation A B F1 F2 t) (ha : a ∈ A.carrier) :
    FUNCT_1.apply (whiskerLeft G t) a = CAT_3.functorMor G (FUNCT_1.apply t a) :=
  th21 hA hB hC hG ht.1 ha

/-- Mizar `ISOCAT_1:24`: `(t * F).a = t.(F.a)` for natural transformations. -/
theorem th24 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G1 G2 t a : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) (ha : a ∈ A.carrier) :
    FUNCT_1.apply (whiskerRight A B t F) a = FUNCT_1.apply t (CAT_1.objApply A B F a) :=
  th20 hA hB hC hF ht.1 ha

/-- Mizar `ISOCAT_1:25`: if `F1` is naturally transformable to `F2`, then `Hom(F1.a, F2.a) ≠ ∅`. -/
theorem th25 {A B : CAT_1.CatStr.{u}} {F1 F2 a : TarskiSet.{u}}
    (hnt : NATTRA_1.isNaturallyTransformableTo A B F1 F2) (ha : a ∈ A.carrier) :
    CAT_1.Hom B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) ≠ (∅ : TarskiSet.{u}) :=
  hnt.1 a ha

/-- Mizar `ISOCAT_1:26`: extensionality of natural transformations. -/
theorem th26 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F1 F2 t1 t2 : TarskiSet.{u}}
    (ht1 : NATTRA_1.isNaturalTransformation A B F1 F2 t1)
    (ht2 : NATTRA_1.isNaturalTransformation A B F1 F2 t2)
    (heq : ∀ a, a ∈ A.carrier → FUNCT_1.apply t1 a = FUNCT_1.apply t2 a) :
    t1 = t2 :=
  NATTRA_1.th19 hB ht1.1 ht2.1 heq

/-- Mizar `ISOCAT_1:27`: `G * (s' `*` s) = (G * s') `*` (G * s)`. -/
theorem th27 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 F3 G s s' : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2) (hF3 : CAT_1.isFunctor A B F3)
    (hG : CAT_1.isFunctor B C G)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s)
    (hs' : NATTRA_1.isNaturalTransformation A B F2 F3 s') :
    whiskerLeft G (NATTRA_1.compTrans A B s' s) =
      NATTRA_1.compTrans A C (whiskerLeft G s') (whiskerLeft G s) := by
  have hcomp := NATTRA_1.compTrans_isNaturalTransformation hA hB hF1 hF2 hF3 hs hs'
  have hL := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF3 hG hcomp
  have hGs := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG hs
  have hGs' := whiskerLeft_isNaturalTransformation hA hB hC hF2 hF3 hG hs'
  have hR := NATTRA_1.compTrans_isNaturalTransformation hA hC
    (CAT_1.th73 hA hB hC hF1 hG) (CAT_1.th73 hA hB hC hF2 hG) (CAT_1.th73 hA hB hC hF3 hG)
    hGs hGs'
  apply th26 hC hL hR
  intro a ha
  rw [th23 hA hB hC hG hcomp ha, NATTRA_1.th25 hB hs hs' ha,
    NATTRA_1.th25 hC hGs hGs' ha, th23 hA hB hC hG hs ha, th23 hA hB hC hG hs' ha]
  exact NATTRA_1.th13 hB hC hG (hs.1.2 a ha) (hs'.1.2 a ha)

/-- Mizar `ISOCAT_1:28`: `(t' `*` t) * F = (t' * F) `*` (t * F)`. -/
theorem th28 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G1 G2 G3 t t' : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2) (hG3 : CAT_1.isFunctor B C G3)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t)
    (ht' : NATTRA_1.isNaturalTransformation B C G2 G3 t') :
    whiskerRight A B (NATTRA_1.compTrans B C t' t) F =
      NATTRA_1.compTrans A C (whiskerRight A B t' F) (whiskerRight A B t F) := by
  have hcomp := NATTRA_1.compTrans_isNaturalTransformation hB hC hG1 hG2 hG3 ht ht'
  have hL := whiskerRight_isNaturalTransformation hA hB hC hF hG1 hG3 hcomp
  have htF := whiskerRight_isNaturalTransformation hA hB hC hF hG1 hG2 ht
  have ht'F := whiskerRight_isNaturalTransformation hA hB hC hF hG2 hG3 ht'
  have hR := NATTRA_1.compTrans_isNaturalTransformation hA hC
    (CAT_1.th73 hA hB hC hF hG1) (CAT_1.th73 hA hB hC hF hG2) (CAT_1.th73 hA hB hC hF hG3)
    htF ht'F
  apply th26 hC hL hR
  intro a ha
  rw [th24 hA hB hC hF hcomp ha, NATTRA_1.th25 hC ht ht' (CAT_1.objApply_mem hB hF ha),
    NATTRA_1.th25 hC htF ht'F ha, th24 hA hB hC hF ht ha, th24 hA hB hC hF ht' ha]

/-- Mizar `ISOCAT_1:29`: `(u * G) * F = u * (G * F)`. -/
theorem th29 {A B C D : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {F G H1 H2 u : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B C G)
    (hH1 : CAT_1.isFunctor C D H1) (hH2 : CAT_1.isFunctor C D H2)
    (hu : NATTRA_1.isNaturalTransformation C D H1 H2 u) :
    whiskerRight A B (whiskerRight B C u G) F =
      whiskerRight A C u (RELAT_1.comp F G) := by
  have huG := whiskerRight_isNaturalTransformation hB hC hD hG hH1 hH2 hu
  have hL := whiskerRight_isNaturalTransformation hA hB hD hF
    (CAT_1.th73 hB hC hD hG hH1) (CAT_1.th73 hB hC hD hG hH2) huG
  have hR := whiskerRight_isNaturalTransformation hA hC hD (CAT_1.th73 hA hB hC hF hG) hH1 hH2 hu
  rw [← RELAT_1.th36, ← RELAT_1.th36] at hL
  apply th26 hD hL hR
  intro a ha
  rw [th24 hA hB hD hF huG ha, th24 hB hC hD hG hu (CAT_1.objApply_mem hB hF ha),
    th24 hA hC hD (CAT_1.th73 hA hB hC hF hG) hu ha, CAT_1.th76 hA hB hC hF hG ha]

/-- Mizar `ISOCAT_1:30`: `(H * t) * F = H * (t * F)`. -/
theorem th30 {A B C D : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {F G1 G2 H t : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (hH : CAT_1.isFunctor C D H)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    whiskerRight A B (whiskerLeft H t) F =
      whiskerLeft H (whiskerRight A B t F) := by
  have hHt := whiskerLeft_isNaturalTransformation hB hC hD hG1 hG2 hH ht
  have hL := whiskerRight_isNaturalTransformation hA hB hD hF
    (CAT_1.th73 hB hC hD hG1 hH) (CAT_1.th73 hB hC hD hG2 hH) hHt
  have htF := whiskerRight_isNaturalTransformation hA hB hC hF hG1 hG2 ht
  have hR := whiskerLeft_isNaturalTransformation hA hC hD
    (CAT_1.th73 hA hB hC hF hG1) (CAT_1.th73 hA hB hC hF hG2) hH htF
  rw [← RELAT_1.th36, ← RELAT_1.th36] at hL
  apply th26 hD hL hR
  intro a ha
  rw [th24 hA hB hD hF hHt ha, th23 hB hC hD hH ht (CAT_1.objApply_mem hB hF ha),
    th23 hA hC hD hH htF ha, th24 hA hB hC hF ht ha]

/-- Mizar `ISOCAT_1:31`: `(H * G) * s = H * (G * s)`. -/
theorem th31 {A B C D : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {F1 F2 G H s : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG : CAT_1.isFunctor B C G) (hH : CAT_1.isFunctor C D H)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s) :
    whiskerLeft (RELAT_1.comp G H) s =
      whiskerLeft H (whiskerLeft G s) := by
  have hL := whiskerLeft_isNaturalTransformation hA hB hD hF1 hF2 (CAT_1.th73 hB hC hD hG hH) hs
  have hGs := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG hs
  have hR := whiskerLeft_isNaturalTransformation hA hC hD
    (CAT_1.th73 hA hB hC hF1 hG) (CAT_1.th73 hA hB hC hF2 hG) hH hGs
  rw [RELAT_1.th36, RELAT_1.th36] at hR
  apply th26 hD hL hR
  intro a ha
  rw [th23 hA hB hD (CAT_1.th73 hB hC hD hG hH) hs ha,
    th23 hA hC hD hH hGs ha, th23 hA hB hC hG hs ha]
  exact NATTRA_1.th11 hB hC hG hH (hs.1.2 a ha)

/-- Mizar `ISOCAT_1:32`: `(id G) * F = id (G * F)`. -/
theorem th32 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B C G) :
    whiskerRight A B (NATTRA_1.idTrans B C G) F =
      NATTRA_1.idTrans A C (RELAT_1.comp F G) := by
  have hL := whiskerRight_isNaturalTransformation hA hB hC hF hG hG
    (NATTRA_1.idTrans_isNaturalTransformation hB hC hG)
  have hR := NATTRA_1.idTrans_isNaturalTransformation hA hC (CAT_1.th73 hA hB hC hF hG)
  apply th26 hC hL hR
  intro a ha
  rw [th24 hA hB hC hF (NATTRA_1.idTrans_isNaturalTransformation hB hC hG) ha,
    NATTRA_1.th20 hC hG (CAT_1.objApply_mem hB hF ha),
    NATTRA_1.th20 hC (CAT_1.th73 hA hB hC hF hG) ha,
    CAT_1.th76 hA hB hC hF hG ha]

/-- Mizar `ISOCAT_1:33`: `G * (id F) = id (G * F)`. -/
theorem th33 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B C G) :
    whiskerLeft G (NATTRA_1.idTrans A B F) =
      NATTRA_1.idTrans A C (RELAT_1.comp F G) := by
  have hL := whiskerLeft_isNaturalTransformation hA hB hC hF hF hG
    (NATTRA_1.idTrans_isNaturalTransformation hA hB hF)
  have hR := NATTRA_1.idTrans_isNaturalTransformation hA hC (CAT_1.th73 hA hB hC hF hG)
  apply th26 hC hL hR
  intro a ha
  rw [th23 hA hB hC hG (NATTRA_1.idTrans_isNaturalTransformation hA hB hF) ha,
    NATTRA_1.th20 hB hF ha,
    NATTRA_1.th20 hC (CAT_1.th73 hA hB hC hF hG) ha,
    CAT_1.th76 hA hB hC hF hG ha]
  exact NATTRA_1.th15 hC hG (CAT_1.objApply_mem hB hF ha)

/-- Helper: `(id B) * F = F` and `G * (id B) = G` as relation compositions. -/
theorem comp_idFunctor_right {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    RELAT_1.comp F (CAT_1.idFunctor B) = F := by
  have hFfn := FUNCT_2.functionOf_isFunction hF.1
  have hFrng : RELAT_1.rng F ⊆ B.carrier' := by
    intro y hy
    rcases (FUNCT_1.def3 hFfn.2).mp hy with ⟨x, hx, rfl⟩
    exact FUNCT_2.th5 hF.1 hB.2.1 ((FUNCT_2.functionOf_dom_eq hF.1 hB.2.1) ▸ hx)
  exact RELAT_1.th53 hFfn.1 hFrng

theorem comp_idFunctor_left {B C : CAT_1.CatStr.{u}} (_hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {G : TarskiSet.{u}} (hG : CAT_1.isFunctor B C G) :
    RELAT_1.comp (CAT_1.idFunctor B) G = G := by
  have hGfn := FUNCT_2.functionOf_isFunction hG.1
  have hGdom : RELAT_1.dom G ⊆ B.carrier' := by
    rw [FUNCT_2.functionOf_dom_eq hG.1 hC.2.1]
  exact RELAT_1.th51 hGfn.1 hGdom

/-- Mizar `ISOCAT_1:34`: `t * (id B) = t`. -/
theorem th34 {B C : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {G1 G2 t : TarskiSet.{u}}
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    whiskerRight B B t (CAT_1.idFunctor B) = t := by
  have hL := whiskerRight_isNaturalTransformation hB hB hC (idFunctor_isFunctor hB) hG1 hG2 ht
  rw [comp_idFunctor_left hB hC hG1, comp_idFunctor_left hB hC hG2] at hL
  apply th26 hC hL ht
  intro b hb
  rw [th24 hB hB hC (idFunctor_isFunctor hB) ht hb, CAT_1.th79 hB hb]

/-- Mizar `ISOCAT_1:35`: `(id B) * s = s`. -/
theorem th35 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F1 F2 s : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s) :
    whiskerLeft (CAT_1.idFunctor B) s = s := by
  have hL := whiskerLeft_isNaturalTransformation hA hB hB hF1 hF2 (idFunctor_isFunctor hB) hs
  rw [comp_idFunctor_right hA hB hF1, comp_idFunctor_right hA hB hF2] at hL
  apply th26 hB hL hs
  intro a ha
  rw [th23 hA hB hB (idFunctor_isFunctor hB) hs ha]
  exact NATTRA_1.th16 (hs.1.2 a ha)

/-- Mizar `ISOCAT_1:def 9`: horizontal composition `t (#) s = (t * F2) `*` (G1 * s)`. -/
noncomputable def horizComp (A B C : CAT_1.CatStr.{u}) (F2 G1 t s : TarskiSet.{u}) :
    TarskiSet.{u} :=
  NATTRA_1.compTrans A C (whiskerRight A B t F2) (whiskerLeft G1 s)

/-- Coherence of `horizComp`: `t (#) s` is a natural transformation of `G1 * F1, G2 * F2`. -/
theorem horizComp_isNaturalTransformation {A B C : CAT_1.CatStr.{u}}
    (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {F1 F2 G1 G2 s t : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    NATTRA_1.isNaturalTransformation A C (RELAT_1.comp F1 G1) (RELAT_1.comp F2 G2)
      (horizComp A B C F2 G1 t s) :=
  NATTRA_1.compTrans_isNaturalTransformation hA hC
    (CAT_1.th73 hA hB hC hF1 hG1) (CAT_1.th73 hA hB hC hF2 hG1) (CAT_1.th73 hA hB hC hF2 hG2)
    (whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG1 hs)
    (whiskerRight_isNaturalTransformation hA hB hC hF2 hG1 hG2 ht)

/-- Mizar `ISOCAT_1:36`: `t (#) s = (G2 * s) `*` (t * F1)`. -/
theorem th36 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 G1 G2 s t : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    horizComp A B C F2 G1 t s =
      NATTRA_1.compTrans A C (whiskerLeft G2 s) (whiskerRight A B t F1) := by
  have hL := horizComp_isNaturalTransformation hA hB hC hF1 hF2 hG1 hG2 hs ht
  have htF1 := whiskerRight_isNaturalTransformation hA hB hC hF1 hG1 hG2 ht
  have hG2s := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG2 hs
  have hR := NATTRA_1.compTrans_isNaturalTransformation hA hC
    (CAT_1.th73 hA hB hC hF1 hG1) (CAT_1.th73 hA hB hC hF1 hG2) (CAT_1.th73 hA hB hC hF2 hG2)
    htF1 hG2s
  have hG1s := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG1 hs
  have htF2 := whiskerRight_isNaturalTransformation hA hB hC hF2 hG1 hG2 ht
  apply th26 hC hL hR
  intro a ha
  rw [horizComp, NATTRA_1.th25 hC hG1s htF2 ha, NATTRA_1.th25 hC htF1 hG2s ha,
    th24 hA hB hC hF2 ht ha, th23 hA hB hC hG1 hs ha,
    th23 hA hB hC hG2 hs ha, th24 hA hB hC hF1 ht ha]
  exact ht.2 (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a)
    (CAT_1.objApply_mem hB hF1 ha) (CAT_1.objApply_mem hB hF2 ha)
    (FUNCT_1.apply s a) (hs.1.2 a ha)

/-- Mizar `ISOCAT_1:37`: `(id (id B)) (#) s = s`. -/
theorem th37 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F1 F2 s : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s) :
    horizComp A B B F2 (CAT_1.idFunctor B) (NATTRA_1.idTrans B B (CAT_1.idFunctor B)) s = s := by
  rw [horizComp, th32 hA hB hB hF2 (idFunctor_isFunctor hB), comp_idFunctor_right hA hB hF2,
    th35 hA hB hF1 hF2 hs]
  exact (NATTRA_1.th24 hB hF1 hF2 hs).1

/-- Mizar `ISOCAT_1:38`: `t (#) (id (id B)) = t`. -/
theorem th38 {B C : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {G1 G2 t : TarskiSet.{u}}
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    horizComp B B C (CAT_1.idFunctor B) G1 t (NATTRA_1.idTrans B B (CAT_1.idFunctor B)) = t := by
  rw [horizComp, th33 hB hB hC (idFunctor_isFunctor hB) hG1, comp_idFunctor_left hB hC hG1,
    th34 hB hC hG1 hG2 ht]
  exact (NATTRA_1.th24 hC hG1 hG2 ht).2

/-- Mizar `ISOCAT_1:39`: associativity of horizontal composition `u (#) (t (#) s) = (u (#) t) (#) s`. -/
theorem th39 {A B C D : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {F1 F2 G1 G2 H1 H2 s t u : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (hH1 : CAT_1.isFunctor C D H1) (hH2 : CAT_1.isFunctor C D H2)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t)
    (hu : NATTRA_1.isNaturalTransformation C D H1 H2 u) :
    horizComp A C D (RELAT_1.comp F2 G2) H1 u (horizComp A B C F2 G1 t s) =
      horizComp A B D F2 (RELAT_1.comp G1 H1) (horizComp B C D G2 H1 u t) s := by
  have hG1s := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG1 hs
  have htF2 := whiskerRight_isNaturalTransformation hA hB hC hF2 hG1 hG2 ht
  have hH1G1s := whiskerLeft_isNaturalTransformation hA hC hD
    (CAT_1.th73 hA hB hC hF1 hG1) (CAT_1.th73 hA hB hC hF2 hG1) hH1 hG1s
  have hH1tF2 := whiskerLeft_isNaturalTransformation hA hC hD
    (CAT_1.th73 hA hB hC hF2 hG1) (CAT_1.th73 hA hB hC hF2 hG2) hH1 htF2
  have huG2F2 := whiskerRight_isNaturalTransformation hA hC hD
    (CAT_1.th73 hA hB hC hF2 hG2) hH1 hH2 hu
  rw [horizComp, horizComp, horizComp, horizComp,
    th27 hA hC hD (CAT_1.th73 hA hB hC hF1 hG1) (CAT_1.th73 hA hB hC hF2 hG1)
      (CAT_1.th73 hA hB hC hF2 hG2) hH1 hG1s htF2,
    ← NATTRA_1.th26 hD hH1G1s hH1tF2 huG2F2,
    ← th31 hA hB hC hD hF1 hF2 hG1 hH1 hs,
    ← th30 hA hB hC hD hF2 hG1 hG2 hH1 ht,
    ← th29 hA hB hC hD hF2 hG2 hH1 hH2 hu,
    ← th28 hA hB hD hF2 (CAT_1.th73 hB hC hD hG1 hH1) (CAT_1.th73 hB hC hD hG2 hH1)
      (CAT_1.th73 hB hC hD hG2 hH2)
      (whiskerLeft_isNaturalTransformation hB hC hD hG1 hG2 hH1 ht)
      (whiskerRight_isNaturalTransformation hB hC hD hG2 hH1 hH2 hu)]

/-- Mizar `ISOCAT_1:40`: `t * F = t (#) (id F)`. -/
theorem th40 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G1 G2 t : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2)
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t) :
    whiskerRight A B t F = horizComp A B C F G1 t (NATTRA_1.idTrans A B F) := by
  rw [horizComp, th33 hA hB hC hF hG1]
  exact (NATTRA_1.th24 hC (CAT_1.th73 hA hB hC hF hG1) (CAT_1.th73 hA hB hC hF hG2)
    (whiskerRight_isNaturalTransformation hA hB hC hF hG1 hG2 ht)).2.symm

/-- Mizar `ISOCAT_1:41`: `G * s = (id G) (#) s`. -/
theorem th41 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 G s : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (hG : CAT_1.isFunctor B C G)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s) :
    whiskerLeft G s = horizComp A B C F2 G (NATTRA_1.idTrans B C G) s := by
  rw [horizComp, th32 hA hB hC hF2 hG]
  exact (NATTRA_1.th24 hC (CAT_1.th73 hA hB hC hF1 hG) (CAT_1.th73 hA hB hC hF2 hG)
    (whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG hs)).1.symm

/-- Mizar `ISOCAT_1:42`: interchange law `(t' `*` t) (#) (s' `*` s) = (t' (#) s') `*` (t (#) s)`. -/
theorem th42 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F1 F2 F3 G1 G2 G3 s s' t t' : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2) (hF3 : CAT_1.isFunctor A B F3)
    (hG1 : CAT_1.isFunctor B C G1) (hG2 : CAT_1.isFunctor B C G2) (hG3 : CAT_1.isFunctor B C G3)
    (hs : NATTRA_1.isNaturalTransformation A B F1 F2 s)
    (hs' : NATTRA_1.isNaturalTransformation A B F2 F3 s')
    (ht : NATTRA_1.isNaturalTransformation B C G1 G2 t)
    (ht' : NATTRA_1.isNaturalTransformation B C G2 G3 t') :
    horizComp A B C F3 G1 (NATTRA_1.compTrans B C t' t) (NATTRA_1.compTrans A B s' s) =
      NATTRA_1.compTrans A C (horizComp A B C F3 G2 t' s') (horizComp A B C F2 G1 t s) := by
  have hG1s := whiskerLeft_isNaturalTransformation hA hB hC hF1 hF2 hG1 hs
  have hG1s' := whiskerLeft_isNaturalTransformation hA hB hC hF2 hF3 hG1 hs'
  have htF2 := whiskerRight_isNaturalTransformation hA hB hC hF2 hG1 hG2 ht
  have htF3 := whiskerRight_isNaturalTransformation hA hB hC hF3 hG1 hG2 ht
  have ht'F3 := whiskerRight_isNaturalTransformation hA hB hC hF3 hG2 hG3 ht'
  have hG2s' := whiskerLeft_isNaturalTransformation hA hB hC hF2 hF3 hG2 hs'
  have hmid : NATTRA_1.compTrans A C (whiskerRight A B t F3) (whiskerLeft G1 s') =
      NATTRA_1.compTrans A C (whiskerLeft G2 s') (whiskerRight A B t F2) :=
    th36 hA hB hC hF2 hF3 hG1 hG2 hs' ht
  calc horizComp A B C F3 G1 (NATTRA_1.compTrans B C t' t) (NATTRA_1.compTrans A B s' s)
      = NATTRA_1.compTrans A C
          (NATTRA_1.compTrans A C (whiskerRight A B t' F3) (whiskerRight A B t F3))
          (NATTRA_1.compTrans A C (whiskerLeft G1 s') (whiskerLeft G1 s)) := by
        rw [horizComp, th28 hA hB hC hF3 hG1 hG2 hG3 ht ht',
          th27 hA hB hC hF1 hF2 hF3 hG1 hs hs']
    _ = NATTRA_1.compTrans A C (whiskerRight A B t' F3)
          (NATTRA_1.compTrans A C (whiskerRight A B t F3)
            (NATTRA_1.compTrans A C (whiskerLeft G1 s') (whiskerLeft G1 s))) :=
        NATTRA_1.th26 hC (NATTRA_1.compTrans_isNaturalTransformation hA hC
          (CAT_1.th73 hA hB hC hF1 hG1) (CAT_1.th73 hA hB hC hF2 hG1) (CAT_1.th73 hA hB hC hF3 hG1)
          hG1s hG1s') htF3 ht'F3
    _ = NATTRA_1.compTrans A C (whiskerRight A B t' F3)
          (NATTRA_1.compTrans A C
            (NATTRA_1.compTrans A C (whiskerRight A B t F3) (whiskerLeft G1 s'))
            (whiskerLeft G1 s)) := by
        rw [← NATTRA_1.th26 hC hG1s hG1s' htF3]
    _ = NATTRA_1.compTrans A C (whiskerRight A B t' F3)
          (NATTRA_1.compTrans A C
            (NATTRA_1.compTrans A C (whiskerLeft G2 s') (whiskerRight A B t F2))
            (whiskerLeft G1 s)) := by
        rw [hmid]
    _ = NATTRA_1.compTrans A C (whiskerRight A B t' F3)
          (NATTRA_1.compTrans A C (whiskerLeft G2 s')
            (NATTRA_1.compTrans A C (whiskerRight A B t F2) (whiskerLeft G1 s))) := by
        rw [NATTRA_1.th26 hC hG1s htF2 hG2s']
    _ = NATTRA_1.compTrans A C
          (NATTRA_1.compTrans A C (whiskerRight A B t' F3) (whiskerLeft G2 s'))
          (NATTRA_1.compTrans A C (whiskerRight A B t F2) (whiskerLeft G1 s)) :=
        (NATTRA_1.th26 hC (horizComp_isNaturalTransformation hA hB hC hF1 hF2 hG1 hG2 hs ht)
          hG2s' ht'F3).symm

/-- Mizar `ISOCAT_1:43`: natural equivalence is preserved by left and right composition with functors. -/
theorem th43 {A B C D : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {F G I J : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor C D G)
    (hI : CAT_1.isFunctor B C I) (hJ : CAT_1.isFunctor B C J)
    (hIJ : NATTRA_1.areNaturallyEquivalent B C I J) :
    NATTRA_1.areNaturallyEquivalent B D (RELAT_1.comp I G) (RELAT_1.comp J G) ∧
    NATTRA_1.areNaturallyEquivalent A C (RELAT_1.comp F I) (RELAT_1.comp F J) := by
  rcases hIJ with ⟨⟨hIJtr, _⟩, t, ht, hinv⟩
  constructor
  · have hGt := whiskerLeft_isNaturalTransformation hB hC hD hI hJ hG ht
    have htr : NATTRA_1.isTransformableTo B D (RELAT_1.comp I G) (RELAT_1.comp J G) :=
      th5 hB hC hD hI hJ hG hG hIJtr (NATTRA_1.isTransformableTo_refl hD hG)
    refine ⟨⟨htr, whiskerLeft G t, hGt⟩, whiskerLeft G t, hGt, fun b hb => ?_⟩
    rw [th23 hB hC hD hG ht hb, CAT_1.th76 hB hC hD hI hG hb, CAT_1.th76 hB hC hD hJ hG hb]
    exact th3 hC hD hG (ht.1.2 b hb) (hinv b hb)
  · have htF := whiskerRight_isNaturalTransformation hA hB hC hF hI hJ ht
    have htr : NATTRA_1.isTransformableTo A C (RELAT_1.comp F I) (RELAT_1.comp F J) :=
      th5 hA hB hC hF hF hI hJ (NATTRA_1.isTransformableTo_refl hB hF) hIJtr
    refine ⟨⟨htr, whiskerRight A B t F, htF⟩, whiskerRight A B t F, htF, fun a ha => ?_⟩
    rw [th24 hA hB hC hF ht ha, CAT_1.th76 hA hB hC hF hI ha, CAT_1.th76 hA hB hC hF hJ ha]
    exact hinv (CAT_1.objApply A B F a) (CAT_1.objApply_mem hB hF ha)

/-- Mizar `ISOCAT_1:44`: if `I ~= id A`, then `F * I ~= F` and `I * G ~= G`. -/
theorem th44 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F G I : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B A G)
    (hI : CAT_1.isFunctor A A I)
    (hIeq : NATTRA_1.areNaturallyEquivalent A A I (CAT_1.idFunctor A)) :
    NATTRA_1.areNaturallyEquivalent A B (RELAT_1.comp I F) F ∧
    NATTRA_1.areNaturallyEquivalent B A (RELAT_1.comp G I) G := by
  have h43 := th43 hB hA hA hB hG hF hI (idFunctor_isFunctor hA) hIeq
  rw [comp_idFunctor_left hA hB hF] at h43
  rw [comp_idFunctor_right hB hA hG] at h43
  exact h43

-- ============================================================================
-- Equivalence of Categories (Def10..Def11, Th45..Th51, Def12)
-- ============================================================================

/-- Mizar `ISOCAT_1:def 10`: `A is_equivalent_with B` (`A, B are_equivalent`). -/
def areEquivalentCat (A B : CAT_1.CatStr.{u}) : Prop :=
  ∃ F G, CAT_1.isFunctor A B F ∧ CAT_1.isFunctor B A G ∧
    NATTRA_1.areNaturallyEquivalent A A (RELAT_1.comp F G) (CAT_1.idFunctor A) ∧
    NATTRA_1.areNaturallyEquivalent B B (RELAT_1.comp G F) (CAT_1.idFunctor B)

/-- Mizar `ISOCAT_1:def 10` (reflexivity). -/
theorem areEquivalentCat_refl {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) :
    areEquivalentCat A A := by
  refine ⟨CAT_1.idFunctor A, CAT_1.idFunctor A, idFunctor_isFunctor hA, idFunctor_isFunctor hA, ?_, ?_⟩ <;>
  · rw [comp_idFunctor_left hA hA (idFunctor_isFunctor hA)]
    exact NATTRA_1.areNaturallyEquivalent_refl hA hA (idFunctor_isFunctor hA)

/-- Mizar `ISOCAT_1:def 10` (symmetry). -/
theorem areEquivalentCat_symm {A B : CAT_1.CatStr.{u}} (h : areEquivalentCat A B) :
    areEquivalentCat B A := by
  rcases h with ⟨F, G, hF, hG, hGF, hFG⟩
  exact ⟨G, F, hG, hF, hFG, hGF⟩

/-- Mizar `ISOCAT_1:45`: isomorphic categories are equivalent. -/
theorem th45 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (h : areIsomorphicCat A B) : areEquivalentCat A B := by
  rcases h with ⟨F, hF, hiso⟩
  have hG := invFunctor_isFunctor hA hB hF hiso
  have ⟨hFG, hGF⟩ := th13 hA hB hF hiso
  refine ⟨F, invFunctor F, hF, hG, ?_, ?_⟩
  · rw [hGF]; exact NATTRA_1.areNaturallyEquivalent_refl hA hA (idFunctor_isFunctor hA)
  · rw [hFG]; exact NATTRA_1.areNaturallyEquivalent_refl hB hB (idFunctor_isFunctor hB)

/-- Mizar `ISOCAT_1:46`: equivalence of categories is transitive. -/
theorem th46 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) (hAB : areEquivalentCat A B) (hBC : areEquivalentCat B C) :
    areEquivalentCat A C := by
  rcases hAB with ⟨F, F', hF, hF', hF'F, hFF'⟩
  rcases hBC with ⟨G, G', hG, hG', hG'G, hGG'⟩
  have hGF := CAT_1.th73 hA hB hC hF hG
  have hF'G' := CAT_1.th73 hC hB hA hG' hF'
  refine ⟨RELAT_1.comp F G, RELAT_1.comp G' F', hGF, hF'G', ?_, ?_⟩
  · have h1 : NATTRA_1.areNaturallyEquivalent A B
        (RELAT_1.comp F (RELAT_1.comp G G')) F := by
      have := (th44 hB hA hF' hF (CAT_1.th73 hB hC hB hG hG') hG'G).2
      exact this
    have h2 : NATTRA_1.areNaturallyEquivalent A A
        (RELAT_1.comp (RELAT_1.comp F (RELAT_1.comp G G')) F') (RELAT_1.comp F F') :=
      (th43 hA hA hB hA (idFunctor_isFunctor hA) hF'
        (CAT_1.th73 hA hB hB hF (CAT_1.th73 hB hC hB hG hG')) hF h1).1
    have hassoc : RELAT_1.comp (RELAT_1.comp F G) (RELAT_1.comp G' F') =
        RELAT_1.comp (RELAT_1.comp F (RELAT_1.comp G G')) F' := by
      rw [RELAT_1.th36, RELAT_1.th36, RELAT_1.th36]
    rw [hassoc]
    exact NATTRA_1.th29 hA hA
      (CAT_1.th73 hA hB hA (CAT_1.th73 hA hB hB hF (CAT_1.th73 hB hC hB hG hG')) hF')
      (CAT_1.th73 hA hB hA hF hF') (idFunctor_isFunctor hA) h2 hF'F
  · have h1 : NATTRA_1.areNaturallyEquivalent C B
        (RELAT_1.comp G' (RELAT_1.comp F' F)) G' :=
      (th44 hB hC hG hG' (CAT_1.th73 hB hA hB hF' hF) hFF').2
    have h2 : NATTRA_1.areNaturallyEquivalent C C
        (RELAT_1.comp (RELAT_1.comp G' (RELAT_1.comp F' F)) G) (RELAT_1.comp G' G) :=
      (th43 hC hC hB hC (idFunctor_isFunctor hC) hG
        (CAT_1.th73 hC hB hB hG' (CAT_1.th73 hB hA hB hF' hF)) hG' h1).1
    have hassoc : RELAT_1.comp (RELAT_1.comp G' F') (RELAT_1.comp F G) =
        RELAT_1.comp (RELAT_1.comp G' (RELAT_1.comp F' F)) G := by
      rw [RELAT_1.th36, RELAT_1.th36, RELAT_1.th36]
    rw [hassoc]
    exact NATTRA_1.th29 hC hC
      (CAT_1.th73 hC hB hC (CAT_1.th73 hC hB hB hG' (CAT_1.th73 hB hA hB hF' hF)) hG)
      (CAT_1.th73 hC hB hC hG' hG) (idFunctor_isFunctor hC) h2 hGG'

/-- Mizar `ISOCAT_1:def 11`: `F is an Equivalence of A, B`. -/
def isEquivalenceFunctor (A B : CAT_1.CatStr.{u}) (F : TarskiSet.{u}) : Prop :=
  CAT_1.isFunctor A B F ∧
  ∃ G, CAT_1.isFunctor B A G ∧
    NATTRA_1.areNaturallyEquivalent A A (RELAT_1.comp F G) (CAT_1.idFunctor A) ∧
    NATTRA_1.areNaturallyEquivalent B B (RELAT_1.comp G F) (CAT_1.idFunctor B)

/-- Mizar `ISOCAT_1:47`: `id A` is an `Equivalence of A, A`. -/
theorem th47 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) :
    isEquivalenceFunctor A A (CAT_1.idFunctor A) := by
  refine ⟨idFunctor_isFunctor hA, CAT_1.idFunctor A, idFunctor_isFunctor hA, ?_, ?_⟩ <;>
  · rw [comp_idFunctor_left hA hA (idFunctor_isFunctor hA)]
    exact NATTRA_1.areNaturallyEquivalent_refl hA hA (idFunctor_isFunctor hA)

/-- Mizar `ISOCAT_1:48`: composition of equivalences is an equivalence. -/
theorem th48 {A B C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hC : CAT_1.isCategory C) {F G : TarskiSet.{u}}
    (hF : isEquivalenceFunctor A B F) (hG : isEquivalenceFunctor B C G) :
    isEquivalenceFunctor A C (RELAT_1.comp F G) := by
  rcases hF with ⟨hFfun, F', hF', hF'F, hFF'⟩
  rcases hG with ⟨hGfun, G', hG', hG'G, hGG'⟩
  have hGF := CAT_1.th73 hA hB hC hFfun hGfun
  have hF'G' := CAT_1.th73 hC hB hA hG' hF'
  refine ⟨hGF, RELAT_1.comp G' F', hF'G', ?_, ?_⟩
  · have h1 : NATTRA_1.areNaturallyEquivalent A B
        (RELAT_1.comp F (RELAT_1.comp G G')) F :=
      (th44 hB hA hF' hFfun (CAT_1.th73 hB hC hB hGfun hG') hG'G).2
    have h2 : NATTRA_1.areNaturallyEquivalent A A
        (RELAT_1.comp (RELAT_1.comp F (RELAT_1.comp G G')) F') (RELAT_1.comp F F') :=
      (th43 hA hA hB hA (idFunctor_isFunctor hA) hF'
        (CAT_1.th73 hA hB hB hFfun (CAT_1.th73 hB hC hB hGfun hG')) hFfun h1).1
    have hassoc : RELAT_1.comp (RELAT_1.comp F G) (RELAT_1.comp G' F') =
        RELAT_1.comp (RELAT_1.comp F (RELAT_1.comp G G')) F' := by
      rw [RELAT_1.th36, RELAT_1.th36, RELAT_1.th36]
    rw [hassoc]
    exact NATTRA_1.th29 hA hA
      (CAT_1.th73 hA hB hA (CAT_1.th73 hA hB hB hFfun (CAT_1.th73 hB hC hB hGfun hG')) hF')
      (CAT_1.th73 hA hB hA hFfun hF') (idFunctor_isFunctor hA) h2 hF'F
  · have h1 : NATTRA_1.areNaturallyEquivalent C B
        (RELAT_1.comp G' (RELAT_1.comp F' F)) G' :=
      (th44 hB hC hGfun hG' (CAT_1.th73 hB hA hB hF' hFfun) hFF').2
    have h2 : NATTRA_1.areNaturallyEquivalent C C
        (RELAT_1.comp (RELAT_1.comp G' (RELAT_1.comp F' F)) G) (RELAT_1.comp G' G) :=
      (th43 hC hC hB hC (idFunctor_isFunctor hC) hGfun
        (CAT_1.th73 hC hB hB hG' (CAT_1.th73 hB hA hB hF' hFfun)) hG' h1).1
    have hassoc : RELAT_1.comp (RELAT_1.comp G' F') (RELAT_1.comp F G) =
        RELAT_1.comp (RELAT_1.comp G' (RELAT_1.comp F' F)) G := by
      rw [RELAT_1.th36, RELAT_1.th36, RELAT_1.th36]
    rw [hassoc]
    exact NATTRA_1.th29 hC hC
      (CAT_1.th73 hC hB hC (CAT_1.th73 hC hB hB hG' (CAT_1.th73 hB hA hB hF' hFfun)) hGfun)
      (CAT_1.th73 hC hB hC hG' hGfun) (idFunctor_isFunctor hC) h2 hGG'

/-- Mizar `ISOCAT_1:49`: every equivalence `F : A → B` has a quasi-inverse equivalence `G : B → A`. -/
theorem th49 {A B : CAT_1.CatStr.{u}} {F : TarskiSet.{u}}
    (hF : isEquivalenceFunctor A B F) :
    ∃ G, isEquivalenceFunctor B A G ∧
      NATTRA_1.areNaturallyEquivalent A A (RELAT_1.comp F G) (CAT_1.idFunctor A) ∧
      NATTRA_1.areNaturallyEquivalent B B (RELAT_1.comp G F) (CAT_1.idFunctor B) := by
  rcases hF with ⟨hFfun, G, hGfun, hGF, hFG⟩
  exact ⟨G, ⟨hGfun, F, hFfun, hFG, hGF⟩, hGF, hFG⟩

/-- Mizar `ISOCAT_1:50`: if `G * F ~= id A`, then `F` is faithful. -/
theorem th50 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F G : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B A G)
    (hGF : NATTRA_1.areNaturallyEquivalent A A (RELAT_1.comp F G) (CAT_1.idFunctor A)) :
    CAT_1.isFaithful A B F := by
  have hidGF := NATTRA_1.th28 hA hA (CAT_1.th73 hA hB hA hF hG) (idFunctor_isFunctor hA) hGF
  rcases hidGF with ⟨_, s, hs, hsinv⟩
  intro a a' ha ha' f1 f2 hf1 hf2 hFeq
  have hGFeq : FUNCT_1.apply (RELAT_1.comp F G) f1 = FUNCT_1.apply (RELAT_1.comp F G) f2 := by
    rw [NATTRA_1.th11 hA hB hF hG hf1, NATTRA_1.th11 hA hB hF hG hf2, hFeq]
  have hnat1 := hs.2 a a' ha ha' f1 hf1
  have hnat2 := hs.2 a a' ha ha' f2 hf2
  rw [NATTRA_1.th16 hf1] at hnat1
  rw [NATTRA_1.th16 hf2] at hnat2
  have hcomp_eq : CAT_1.comp A (FUNCT_1.apply s a') f1 = CAT_1.comp A (FUNCT_1.apply s a') f2 := by
    rw [hnat1, hGFeq, ← hnat2]
  have hsa' : CAT_1.isInvertible A a' (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply s a') := by
    have := hsinv a' ha'
    rw [CAT_1.th79 hA ha'] at this
    exact this
  have hmonic : CAT_1.isMonic A a' (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply s a') :=
    (CAT_1.th43 hA ha' (CAT_1.objApply_mem hA (CAT_1.th73 hA hB hA hF hG) ha') hsa').1
  exact hmonic.2 a ha f1 f2 hf1 hf2 hcomp_eq

/-- Mizar `ISOCAT_1:51`: an equivalence functor is full, faithful, and essentially surjective on objects. -/
theorem th51 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : isEquivalenceFunctor A B F) :
    CAT_1.isFull A B F ∧ CAT_1.isFaithful A B F ∧
    ∀ b, b ∈ B.carrier → ∃ a, a ∈ A.carrier ∧ CAT_1.areIsomorphic B b (CAT_1.objApply A B F a) := by
  rcases th49 hF with ⟨G, hG, hGF, hFG⟩
  have hFfun := hF.1
  have hGfun := hG.1
  have hGfaith : CAT_1.isFaithful B A G := th50 hB hA hGfun hFfun hFG
  have hFfaith : CAT_1.isFaithful A B F := th50 hA hB hFfun hGfun hGF
  have hidGF := NATTRA_1.th28 hA hA (CAT_1.th73 hA hB hA hFfun hGfun) (idFunctor_isFunctor hA) hGF
  rcases hidGF with ⟨_, s, hs, hsinv⟩
  refine ⟨?_, hFfaith, ?_⟩
  · -- F is full
    intro a a' ha ha' g hg
    have hGFa : CAT_1.objApply A A (RELAT_1.comp F G) a = CAT_1.objApply B A G (CAT_1.objApply A B F a) :=
      CAT_1.th76 hA hB hA hFfun hGfun ha
    have hGFa' : CAT_1.objApply A A (RELAT_1.comp F G) a' = CAT_1.objApply B A G (CAT_1.objApply A B F a') :=
      CAT_1.th76 hA hB hA hFfun hGfun ha'
    have hGg : CAT_1.isMorphismOf A (CAT_1.objApply A A (RELAT_1.comp F G) a)
        (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply G g) := by
      rw [hGFa, hGFa']
      exact CAT_1.th81 hB hA hGfun hg
    have hsa_inv : CAT_1.isInvertible A a (CAT_1.objApply A A (RELAT_1.comp F G) a) (FUNCT_1.apply s a) := by
      have := hsinv a ha; rw [CAT_1.th79 hA ha] at this; exact this
    have hsa'_inv : CAT_1.isInvertible A a' (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply s a') := by
      have := hsinv a' ha'; rw [CAT_1.th79 hA ha'] at this; exact this
    have hsa_epi := (CAT_1.th43 hA ha (CAT_1.objApply_mem hA (CAT_1.th73 hA hB hA hFfun hGfun) ha) hsa_inv).2
    have ⟨hs'inv_mor, hs'inv_lr, _⟩ := CAT_1.invM_spec hsa'_inv
    let h := FUNCT_1.apply G g
    let f := CAT_1.comp A
      (CAT_1.invM A a' (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply s a'))
      (CAT_1.comp A h (FUNCT_1.apply s a))
    have hhs : CAT_1.isMorphismOf A a (CAT_1.objApply A A (RELAT_1.comp F G) a')
        (CAT_1.comp A h (FUNCT_1.apply s a)) :=
      CAT_1.th23 hA hsa_inv.1 hGg
    have hf : CAT_1.isMorphismOf A a a' f := CAT_1.th23 hA hhs hs'inv_mor
    have hGFa'_mem : CAT_1.objApply A A (RELAT_1.comp F G) a' ∈ A.carrier :=
      CAT_1.objApply_mem hA (CAT_1.th73 hA hB hA hFfun hGfun) ha'
    have hnat := hs.2 a a' ha ha' f hf
    rw [NATTRA_1.th16 hf] at hnat
    have hcomp : CAT_1.comp A h (FUNCT_1.apply s a) =
        CAT_1.comp A (FUNCT_1.apply (RELAT_1.comp F G) f) (FUNCT_1.apply s a) := by
      calc CAT_1.comp A h (FUNCT_1.apply s a)
          = CAT_1.comp A (CAT_1.idM A (CAT_1.objApply A A (RELAT_1.comp F G) a'))
              (CAT_1.comp A h (FUNCT_1.apply s a)) :=
            (CAT_1.th28 hA hGFa'_mem hhs).symm
        _ = CAT_1.comp A
              (CAT_1.comp A (FUNCT_1.apply s a')
                (CAT_1.invM A a' (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply s a')))
              (CAT_1.comp A h (FUNCT_1.apply s a)) := by
            rw [hs'inv_lr]
        _ = CAT_1.comp A (FUNCT_1.apply s a') f :=
            CAT_1.th25 hA hhs hs'inv_mor hsa'_inv.1
        _ = CAT_1.comp A (FUNCT_1.apply (RELAT_1.comp F G) f) (FUNCT_1.apply s a) :=
            hnat
    have hGFf : CAT_1.isMorphismOf A (CAT_1.objApply A A (RELAT_1.comp F G) a)
        (CAT_1.objApply A A (RELAT_1.comp F G) a') (FUNCT_1.apply (RELAT_1.comp F G) f) :=
      CAT_1.th81 hA hA (CAT_1.th73 hA hB hA hFfun hGfun) hf
    have heq_h : h = FUNCT_1.apply (RELAT_1.comp F G) f :=
      hsa_epi.2 (CAT_1.objApply A A (RELAT_1.comp F G) a') hGFa'_mem h
        (FUNCT_1.apply (RELAT_1.comp F G) f) hGg hGFf hcomp
    have hGeq : FUNCT_1.apply G g = FUNCT_1.apply G (FUNCT_1.apply F f) :=
      heq_h.trans (NATTRA_1.th11 hA hB hFfun hGfun hf)
    refine ⟨f, hf, hGfaith (CAT_1.objApply A B F a) (CAT_1.objApply A B F a')
      (CAT_1.objApply_mem hB hFfun ha) (CAT_1.objApply_mem hB hFfun ha')
      g (FUNCT_1.apply F f) hg (CAT_1.th81 hA hB hFfun hf) hGeq⟩
  · -- essentially surjective on objects
    intro b hb
    have hidFG := NATTRA_1.th28 hB hB (CAT_1.th73 hB hA hB hGfun hFfun) (idFunctor_isFunctor hB) hFG
    rcases hidFG with ⟨⟨htr, _⟩, t, ht, htinv⟩
    refine ⟨CAT_1.objApply B A G b, CAT_1.objApply_mem hA hGfun hb, ?_⟩
    have h6 := th6 htr ht.1 htinv hb
    rw [CAT_1.th79 hB hb, CAT_1.th76 hB hA hB hGfun hFfun hb] at h6
    exact h6

/-- Mizar `ISOCAT_1:def 12`: `IdMap C`, the function `o ↦ id o` from `C.carrier` to `C.carrier'`. -/
noncomputable def IdMap (C : CAT_1.CatStr.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory C then
    Classical.choose (CAT_3.mk_func (I := C.carrier) h.2.1
      (fun o => CAT_1.idM C o)
      (fun o ho => (CAT_1.mem_Hom.mp (CAT_1.th27 h ho)).1))
  else (∅ : TarskiSet.{u})

/-- Mizar `ISOCAT_1:def 12` (specification): `IdMap C` is a function `C.carrier → C.carrier'` with `(IdMap C).o = id o`. -/
theorem IdMap_spec {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    FUNCT_2.isFunctionOf (IdMap C) C.carrier C.carrier' ∧
    ∀ o, o ∈ C.carrier → FUNCT_1.apply (IdMap C) o = CAT_1.idM C o := by
  classical
  unfold IdMap
  rw [dite_eq_left hC]
  exact Classical.choose_spec (CAT_3.mk_func (I := C.carrier) hC.2.1
    (fun o => CAT_1.idM C o)
    (fun o ho => (CAT_1.mem_Hom.mp (CAT_1.th27 hC ho)).1))

/-- Mizar `ISOCAT_1:def 12` (uniqueness). -/
theorem IdMap_unique {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f C.carrier C.carrier')
    (hpt : ∀ o, o ∈ C.carrier → FUNCT_1.apply f o = CAT_1.idM C o) :
    f = IdMap C := by
  have ⟨hId, hIdpt⟩ := IdMap_spec hC
  have hffn := FUNCT_2.functionOf_isFunction hf
  have hIdfn := FUNCT_2.functionOf_isFunction hId
  have hfdom : RELAT_1.dom f = C.carrier := FUNCT_2.functionOf_dom_eq hf hC.2.1
  have hIddom : RELAT_1.dom (IdMap C) = C.carrier := FUNCT_2.functionOf_dom_eq hId hC.2.1
  exact FUNCT_1.th2 hffn hIdfn (hfdom.trans hIddom.symm)
    (fun o ho => (hpt o (hfdom ▸ ho)).trans (hIdpt o (hfdom ▸ ho)).symm)

end ISOCAT_1
