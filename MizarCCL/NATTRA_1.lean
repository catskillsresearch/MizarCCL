module

public import MizarCCL.CAT_1
public import MizarCCL.CAT_2
public import MizarCCL.CAT_3
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.REALSET1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1

/-
Copyright (c) 1991-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/nattra_1.miz.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Natural Transformations. Discrete Categories (NATTRA_1)

1-1 Lean 4 rendering of Mizar article NATTRA_1 (vendor/mml/nattra_1.miz).
All 18 active definitions (Def2..Def19; Def1 canceled), 2 registrations, and
all 47 active theorems (th1, th2, th4..th48; th3 canceled) are formalized
in pure TarskiSet without Mathlib.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

namespace NATTRA_1

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem func_ext {I A F1 F2 : TarskiSet.{u}}
    (h1 : FUNCT_2.isFunctionOf F1 I A) (h2 : FUNCT_2.isFunctionOf F2 I A)
    (hA : A ≠ (∅ : TarskiSet.{u}))
    (heq : ∀ x, x ∈ I → FUNCT_1.apply F1 x = FUNCT_1.apply F2 x) : F1 = F2 := by
  have hd1 := FUNCT_2.functionOf_dom_eq h1 hA
  have hd2 := FUNCT_2.functionOf_dom_eq h2 hA
  exact FUNCT_1.th2 h1.1.1 h2.1.1 (hd1.trans hd2.symm) (fun x hx => heq x (hd1 ▸ hx))

private theorem hom_ne_of_mem {C : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (hf : f ∈ CAT_1.Hom C a b) : CAT_1.Hom C a b ≠ (∅ : TarskiSet.{u}) := by
  intro he
  exact (XBOOLE_0.empty_iff f).mp (he ▸ hf)

private theorem mem_prod_elim {A B z : TarskiSet.{u}} (hz : z ∈ ZFMISC_1.product A B) :
    ∃ x y, x ∈ A ∧ y ∈ B ∧ z = TARSKI.pair x y :=
  ZFMISC_1.th84 (fun _ h => h) hz

private theorem mem_restrict_pair {R X z : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hz : z ∈ RELAT_1.restrict R X) : ∃ x y, z = TARSKI.pair x y ∧ x ∈ X ∧ TARSKI.pair x y ∈ R := by
  have hmemR : z ∈ R := RELAT_1.th59 z hz
  rcases hR z hmemR with ⟨x, y, rfl⟩
  have hx : x ∈ X := by
    have hdom := RELAT_1.pair_mem_dom hz
    rw [RELAT_1.th61] at hdom
    exact ((XBOOLE_0.def4 _ _ _).mp hdom).2
  exact ⟨x, y, rfl, hx, hmemR⟩

private theorem catStr_eq {A B : CAT_1.CatStr.{u}}
    (hO : A.carrier = B.carrier) (hM : A.carrier' = B.carrier')
    (hS : A.Source = B.Source) (hT : A.Target = B.Target) (hC : A.Comp = B.Comp) : A = B := by
  cases A with
  | mk gA compA hcompA =>
    cases gA with
    | mk tsA srcA tgtA hsrcA htgtA =>
      cases tsA with
      | mk osA c'A =>
        cases osA with
        | mk cA =>
          cases B with
          | mk gB compB hcompB =>
            cases gB with
            | mk tsB srcB tgtB hsrcB htgtB =>
              cases tsB with
              | mk osB c'B =>
                cases osB with
                | mk cB =>
                  simp only at hO hM hS hT hC
                  subst hO; subst hM; subst hS; subst hT; subst hC
                  rfl

-- ============================================================================
-- Preliminaries on Product Functions, Restrictions, and Subcategories (Th1..Th17)
-- ============================================================================

/-- Mizar NATTRA_1:1: [:f, g:] | [:Y1, Y2:] = [:f|Y1, g|Y2:]. -/
theorem th1 {A1 A2 B1 B2 Y1 Y2 f g : TarskiSet.{u}}
    (hB1 : B1 ≠ (∅ : TarskiSet.{u})) (hB2 : B2 ≠ (∅ : TarskiSet.{u}))
    (hY1 : Y1 ⊆ A1) (hY2 : Y2 ⊆ A2)
    (hf : FUNCT_2.isFunctionOf f A1 B1) (hg : FUNCT_2.isFunctionOf g A2 B2) :
    RELAT_1.restrict (FUNCT_3.productFunc f g) (ZFMISC_1.product Y1 Y2) =
      FUNCT_3.productFunc (RELAT_1.restrict f Y1) (RELAT_1.restrict g Y2) := by
  have hfnL : FUNCT_1.isFunction (RELAT_1.restrict (FUNCT_3.productFunc f g) (ZFMISC_1.product Y1 Y2)) :=
    FUNCT_1.restrict_isFunction (FUNCT_3.productFunc_isFunction f g)
  have hfnR : FUNCT_1.isFunction (FUNCT_3.productFunc (RELAT_1.restrict f Y1) (RELAT_1.restrict g Y2)) :=
    FUNCT_3.productFunc_isFunction _ _
  have hdomf : RELAT_1.dom f = A1 := FUNCT_2.functionOf_dom_eq hf hB1
  have hdomg : RELAT_1.dom g = A2 := FUNCT_2.functionOf_dom_eq hg hB2
  have hdomfY : RELAT_1.dom (RELAT_1.restrict f Y1) = Y1 := by
    rw [RELAT_1.th61, hdomf, XBOOLE_0.inter_comm, XBOOLE_1.th28 hY1]
  have hdomgY : RELAT_1.dom (RELAT_1.restrict g Y2) = Y2 := by
    rw [RELAT_1.th61, hdomg, XBOOLE_0.inter_comm, XBOOLE_1.th28 hY2]
  have hdomfg : RELAT_1.dom (FUNCT_3.productFunc f g) = ZFMISC_1.product A1 A2 := by
    rw [FUNCT_3.productFunc_dom, hdomf, hdomg]
  have hdomL : RELAT_1.dom (RELAT_1.restrict (FUNCT_3.productFunc f g) (ZFMISC_1.product Y1 Y2)) =
      ZFMISC_1.product Y1 Y2 := by
    rw [RELAT_1.th61, hdomfg, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 (ZFMISC_1.th96 hY1 hY2)
  have hdomR : RELAT_1.dom (FUNCT_3.productFunc (RELAT_1.restrict f Y1) (RELAT_1.restrict g Y2)) =
      ZFMISC_1.product Y1 Y2 := by
    rw [FUNCT_3.productFunc_dom, hdomfY, hdomgY]
  apply FUNCT_1.th2 hfnL hfnR (hdomL.trans hdomR.symm)
  intro z hz
  rw [hdomL] at hz
  rcases mem_prod_elim hz with ⟨x, y, hx, hy, rfl⟩
  have hxz : x ∈ RELAT_1.dom f := hdomf.symm ▸ hY1 x hx
  have hyz : y ∈ RELAT_1.dom g := hdomg.symm ▸ hY2 y hy
  rw [FUNCT_1.th49 (FUNCT_3.productFunc_isFunction f g).2 hz]
  have hL : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) :=
    FUNCT_3.th65 ((ZFMISC_1.th87).mpr ⟨hxz, hyz⟩)
  have hR : FUNCT_1.apply (FUNCT_3.productFunc (RELAT_1.restrict f Y1) (RELAT_1.restrict g Y2)) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply (RELAT_1.restrict f Y1) x) (FUNCT_1.apply (RELAT_1.restrict g Y2) y) :=
    FUNCT_3.th65 ((ZFMISC_1.th87).mpr ⟨hdomfY.symm ▸ hx, hdomgY.symm ▸ hy⟩)
  rw [hL, hR, FUNCT_1.th49 hf.1.1.2 hx, FUNCT_1.th49 hg.1.1.2 hy]

/-- Mizar NATTRA_1:2: for F = f||Y1, G = g||Y2, |:F, G:| = |:f, g:| || [:Y1, Y2:]. -/
theorem th2 {A1 A2 Y1 Y2 f g F G : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f (ZFMISC_1.product A1 A1) A1)
    (hg : PARTFUN1.isPartFunc g (ZFMISC_1.product A2 A2) A2)
    (_hF : PARTFUN1.isPartFunc F (ZFMISC_1.product Y1 Y1) Y1)
    (_hG : PARTFUN1.isPartFunc G (ZFMISC_1.product Y2 Y2) Y2)
    (hFeq : F = REALSET1.restrictBinOp f Y1) (hGeq : G = REALSET1.restrictBinOp g Y2) :
    FUNCT_4.productPair F G =
      REALSET1.restrictBinOp (FUNCT_4.productPair f g) (ZFMISC_1.product Y1 Y2) := by
  have hfnL : FUNCT_1.isFunction (FUNCT_4.productPair F G) := FUNCT_4.productPair_isFunction F G
  have hfnR : FUNCT_1.isFunction (REALSET1.restrictBinOp (FUNCT_4.productPair f g) (ZFMISC_1.product Y1 Y2)) :=
    REALSET1.restrictBinOp_isFunction (FUNCT_4.productPair_isFunction f g) _
  have hdom : RELAT_1.dom (FUNCT_4.productPair F G) =
      RELAT_1.dom (REALSET1.restrictBinOp (FUNCT_4.productPair f g) (ZFMISC_1.product Y1 Y2)) := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      rcases ((FUNCT_4.def3 F G).1 z).mp hz with ⟨x1, y1, x2, y2, rfl, h1, h2⟩
      rw [hFeq, REALSET1.def2, RELAT_1.th57] at h1
      rw [hGeq, REALSET1.def2, RELAT_1.th57] at h2
      rcases (ZFMISC_1.th87).mp h1.1 with ⟨hx1, hy1⟩
      rcases (ZFMISC_1.th87).mp h2.1 with ⟨hx2, hy2⟩
      rw [REALSET1.def2, RELAT_1.th57]
      refine ⟨(ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx1, hx2⟩, (ZFMISC_1.th87).mpr ⟨hy1, hy2⟩⟩, ?_⟩
      exact (FUNCT_4.th54 f g x1 x2 y1 y2).mpr ⟨h1.2, h2.2⟩
    · intro hz
      rw [REALSET1.def2, RELAT_1.th57] at hz
      rcases mem_prod_elim hz.1 with ⟨p, q, hp, hq, rfl⟩
      rcases mem_prod_elim hp with ⟨x1, x2, hx1, hx2, rfl⟩
      rcases mem_prod_elim hq with ⟨y1, y2, hy1, hy2, rfl⟩
      have ⟨h1, h2⟩ := (FUNCT_4.th54 f g x1 x2 y1 y2).mp hz.2
      apply (FUNCT_4.th54 F G x1 x2 y1 y2).mpr
      rw [hFeq, hGeq, REALSET1.def2, REALSET1.def2, RELAT_1.th57, RELAT_1.th57]
      exact ⟨⟨(ZFMISC_1.th87).mpr ⟨hx1, hy1⟩, h1⟩, ⟨(ZFMISC_1.th87).mpr ⟨hx2, hy2⟩, h2⟩⟩
  apply FUNCT_1.th2 hfnL hfnR hdom
  intro z hz
  rcases ((FUNCT_4.def3 F G).1 z).mp hz with ⟨x1, y1, x2, y2, rfl, h1, h2⟩
  have h1' := h1
  have h2' := h2
  rw [hFeq, REALSET1.def2, RELAT_1.th57] at h1'
  rw [hGeq, REALSET1.def2, RELAT_1.th57] at h2'
  rcases (ZFMISC_1.th87).mp h1'.1 with ⟨hx1, hy1⟩
  rcases (ZFMISC_1.th87).mp h2'.1 with ⟨hx2, hy2⟩
  have hzY : TARSKI.pair (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) ∈
      ZFMISC_1.product (ZFMISC_1.product Y1 Y2) (ZFMISC_1.product Y1 Y2) :=
    (ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx1, hx2⟩, (ZFMISC_1.th87).mpr ⟨hy1, hy2⟩⟩
  rw [FUNCT_4.th55 hz, REALSET1.def2,
      FUNCT_1.th49 (FUNCT_4.productPair_isFunction f g).2 hzY,
      FUNCT_4.th55 ((FUNCT_4.th54 f g x1 x2 y1 y2).mpr ⟨h1'.2, h2'.2⟩),
      hFeq, hGeq, REALSET1.def2, REALSET1.def2,
      FUNCT_1.th49 hf.1.2 h1'.1, FUNCT_1.th49 hg.1.2 h2'.1]

-- Mizar NATTRA_1:3 is canceled.

/-- Mizar NATTRA_1:4: any two morphisms of 1Cat(o, m) are equal. -/
theorem th4 {o m f g : TarskiSet.{u}}
    (hf : f ∈ (CAT_1.oneCat o m).carrier') (hg : g ∈ (CAT_1.oneCat o m).carrier') : f = g := by
  have h1 : f = m := (TARSKI.def1 m f).mp hf
  have h2 : g = m := (TARSKI.def1 m g).mp hg
  exact h1.trans h2.symm

/-- Mizar NATTRA_1:5: [[id a, id a], id a] ∈ the Comp of A. -/
theorem th5 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) {a : TarskiSet.{u}}
    (ha : a ∈ A.carrier) :
    TARSKI.pair (TARSKI.pair (CAT_1.idM A a) (CAT_1.idM A a)) (CAT_1.idM A a) ∈ A.Comp := by
  have hid : CAT_1.isMorphismOf A a a (CAT_1.idM A a) := CAT_1.th27 hA ha
  have ⟨hidM, hidd, hidc⟩ := CAT_1.mem_Hom.mp hid
  have hdom : TARSKI.pair (CAT_1.idM A a) (CAT_1.idM A a) ∈ RELAT_1.dom A.Comp :=
    (CAT_1.th15 hA hidM hidM).mp (hidd.trans hidc.symm)
  have hcomp : CAT_1.comp A (CAT_1.idM A a) (CAT_1.idM A a) = CAT_1.idM A a :=
    CAT_1.th28 hA ha hid
  have hpair : TARSKI.pair (TARSKI.pair (CAT_1.idM A a) (CAT_1.idM A a))
      (CAT_1.comp A (CAT_1.idM A a) (CAT_1.idM A a)) ∈ A.Comp :=
    (@FUNCT_1.def2 A.Comp (TARSKI.pair (CAT_1.idM A a) (CAT_1.idM A a))).1 hdom
  rw [hcomp] at hpair
  exact hpair

/-- Mizar NATTRA_1:6: the Comp of 1Cat(o, m) = {[[m, m], m]}. -/
theorem th6 (o m : TarskiSet.{u}) :
    (CAT_1.oneCat o m).Comp = TARSKI.singleton (TARSKI.pair (TARSKI.pair m m) m) := by
  have h1C := CAT_1.oneCat_isCategory o m
  have ho : o ∈ (CAT_1.oneCat o m).carrier := (TARSKI.def1 o o).mpr rfl
  have hid : CAT_1.idM (CAT_1.oneCat o m) o = m :=
    (TARSKI.def1 m _).mp (CAT_1.mem_Hom.mp (CAT_1.th27 h1C ho)).1
  have hmem : TARSKI.pair (TARSKI.pair m m) m ∈ (CAT_1.oneCat o m).Comp := by
    have h5 := th5 h1C ho; rw [hid] at h5; exact h5
  apply TARSKI.extensionality
  intro z
  constructor
  · intro hz
    have hsub := (CAT_1.oneCat o m).hComp.2 z hz
    rcases mem_prod_elim hsub with ⟨p, q, hp, hq, rfl⟩
    rcases mem_prod_elim hp with ⟨m1, m2, hm1, hm2, rfl⟩
    have hm1' : m1 = m := (TARSKI.def1 m m1).mp hm1
    have hm2' : m2 = m := (TARSKI.def1 m m2).mp hm2
    have hq' : q = m := (TARSKI.def1 m q).mp hq
    subst hm1'; subst hm2'; subst hq'
    exact (TARSKI.def1 _ _).mpr rfl
  · intro hz
    rw [(TARSKI.def1 _ z).mp hz]; exact hmem

/-- Mizar NATTRA_1:7: 1Cat(a, id a) is Subcategory of A. -/
theorem th7 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) {a : TarskiSet.{u}}
    (ha : a ∈ A.carrier) :
    CAT_2.isSubcategory (CAT_1.oneCat a (CAT_1.idM A a)) A := by
  have h1C := CAT_1.oneCat_isCategory a (CAT_1.idM A a)
  have hid : CAT_1.isMorphismOf A a a (CAT_1.idM A a) := CAT_1.th27 hA ha
  refine ⟨h1C, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [(TARSKI.def1 a x).mp hx]; exact ha
  · intro b c hb hc f hf
    have hb' : b = a := (TARSKI.def1 a b).mp hb
    have hc' : c = a := (TARSKI.def1 a c).mp hc
    have hf' : f = CAT_1.idM A a := (TARSKI.def1 _ f).mp (CAT_1.mem_Hom.mp hf).1
    subst hb'; subst hc'; subst hf'
    exact hid
  · intro z hz
    rw [th6, TARSKI.def1] at hz
    rw [hz]; exact th5 hA ha
  · intro b hb
    have hb' : b = a := (TARSKI.def1 a b).mp hb
    subst hb'
    exact (TARSKI.def1 _ _).mp (CAT_1.mem_Hom.mp (CAT_1.th27 h1C hb)).1

/-- Mizar NATTRA_1:8: for a subcategory C of A, Source, Target, and Comp of C are
the restrictions of those of A to the carrier' of C. -/
theorem th8 {A C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hsub : CAT_2.isSubcategory C A) :
    C.Source = RELAT_1.restrict A.Source C.carrier' ∧
    C.Target = RELAT_1.restrict A.Target C.carrier' ∧
    C.Comp = REALSET1.restrictBinOp A.Comp C.carrier' := by
  have hC := hsub.1
  have hMsub : C.carrier' ⊆ A.carrier' := CAT_2.th7 hsub
  have hS : C.Source = RELAT_1.restrict A.Source C.carrier' := by
    have hdomL : RELAT_1.dom C.Source = C.carrier' := FUNCT_2.functionOf_dom_eq C.source_fun hC.1
    have hdomR : RELAT_1.dom (RELAT_1.restrict A.Source C.carrier') = C.carrier' := by
      rw [RELAT_1.th61, FUNCT_2.functionOf_dom_eq A.source_fun hA.1, XBOOLE_0.inter_comm, XBOOLE_1.th28 hMsub]
    apply FUNCT_1.th2 C.source_fun.1.1 (FUNCT_1.restrict_isFunction A.source_fun.1.1) (hdomL.trans hdomR.symm)
    intro f hf
    rw [hdomL] at hf
    rw [FUNCT_1.th49 A.source_fun.1.1.2 hf]
    have h := (CAT_2.th9 hsub hf).1
    unfold CAT_1.dom GRAPH_1.dom at h
    rw [ite_eq_left ⟨hC.2.1, hC.1⟩, ite_eq_left ⟨hA.2.1, hA.1⟩] at h
    exact h
  have hT : C.Target = RELAT_1.restrict A.Target C.carrier' := by
    have hdomL : RELAT_1.dom C.Target = C.carrier' := FUNCT_2.functionOf_dom_eq C.target_fun hC.1
    have hdomR : RELAT_1.dom (RELAT_1.restrict A.Target C.carrier') = C.carrier' := by
      rw [RELAT_1.th61, FUNCT_2.functionOf_dom_eq A.target_fun hA.1, XBOOLE_0.inter_comm, XBOOLE_1.th28 hMsub]
    apply FUNCT_1.th2 C.target_fun.1.1 (FUNCT_1.restrict_isFunction A.target_fun.1.1) (hdomL.trans hdomR.symm)
    intro f hf
    rw [hdomL] at hf
    rw [FUNCT_1.th49 A.target_fun.1.1.2 hf]
    have h := (CAT_2.th9 hsub hf).2
    unfold CAT_1.cod GRAPH_1.cod at h
    rw [ite_eq_left ⟨hC.2.1, hC.1⟩, ite_eq_left ⟨hA.2.1, hA.1⟩] at h
    exact h
  have hComp : C.Comp = REALSET1.restrictBinOp A.Comp C.carrier' := by
    have hfnR := REALSET1.restrictBinOp_isFunction A.hComp.1 C.carrier'
    have hdomEq : RELAT_1.dom C.Comp = RELAT_1.dom (REALSET1.restrictBinOp A.Comp C.carrier') := by
      apply TARSKI.extensionality
      intro z
      constructor
      · intro hz
        have hzsub := C.hComp.2
        rcases (RELAT_1.dom_iff C.Comp z).mp hz with ⟨y, hy⟩
        have hpairM : z ∈ ZFMISC_1.product C.carrier' C.carrier' :=
          ((ZFMISC_1.th87).mp (hzsub _ hy)).1
        rw [REALSET1.def2, RELAT_1.th57]
        exact ⟨hpairM, RELAT_1.pair_mem_dom (hsub.2.2.2.1 _ hy)⟩
      · intro hz
        rw [REALSET1.def2, RELAT_1.th57] at hz
        rcases mem_prod_elim hz.1 with ⟨g, f, hg, hf, rfl⟩
        have hdomA : CAT_1.dom A g = CAT_1.cod A f :=
          (CAT_1.th15 hA (hMsub _ hf) (hMsub _ hg)).mpr hz.2
        have hdomC : CAT_1.dom C g = CAT_1.cod C f := by
          rw [(CAT_2.th9 hsub hg).1, (CAT_2.th9 hsub hf).2]; exact hdomA
        exact (CAT_1.th15 hC hf hg).mp hdomC
    apply FUNCT_1.th2 C.hComp.1 hfnR hdomEq
    intro z hz
    have hzR := hdomEq ▸ hz
    rw [REALSET1.def2, RELAT_1.th57] at hzR
    rw [REALSET1.def2, FUNCT_1.th49 A.hComp.1.2 hzR.1]
    have hpairC : TARSKI.pair z (FUNCT_1.apply C.Comp z) ∈ C.Comp := (@FUNCT_1.def2 C.Comp z).1 hz
    have hpairA : TARSKI.pair z (FUNCT_1.apply C.Comp z) ∈ A.Comp := hsub.2.2.2.1 _ hpairC
    have hpairA2 : TARSKI.pair z (FUNCT_1.apply A.Comp z) ∈ A.Comp := (@FUNCT_1.def2 A.Comp z).1 hzR.2
    exact A.hComp.1.2 z _ _ hpairA hpairA2
  exact ⟨hS, hT, hComp⟩

/-- Mizar NATTRA_1:9: constructing a subcategory from subsets O, M closed under identities and restrictions. -/
theorem th9 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    {O M DOM COD COMP : TarskiSet.{u}}
    (hO_ne : O ≠ (∅ : TarskiSet.{u})) (hO_sub : O ⊆ A.carrier)
    (hM_ne : M ≠ (∅ : TarskiSet.{u})) (hM_sub : M ⊆ A.carrier')
    (hid : ∀ o, o ∈ O → CAT_1.idM A o ∈ M)
    (hDOM_fn : FUNCT_2.isFunctionOf DOM M O) (hDOM_eq : DOM = RELAT_1.restrict A.Source M)
    (hCOD_fn : FUNCT_2.isFunctionOf COD M O) (hCOD_eq : COD = RELAT_1.restrict A.Target M)
    (hCOMP_pf : PARTFUN1.isPartFunc COMP (ZFMISC_1.product M M) M)
    (hCOMP_eq : COMP = REALSET1.restrictBinOp A.Comp M) :
    CAT_2.isSubcategory
      { carrier := O, carrier' := M, Source := DOM, Target := COD, Comp := COMP,
        source_fun := hDOM_fn, target_fun := hCOD_fn, hComp := hCOMP_pf } A := by
  let C : CAT_1.CatStr.{u} :=
    { carrier := O, carrier' := M, Source := DOM, Target := COD, Comp := COMP,
      source_fun := hDOM_fn, target_fun := hCOD_fn, hComp := hCOMP_pf }
  have hdomC : ∀ f, f ∈ M → CAT_1.dom C f = CAT_1.dom A f := fun f hf => by
    unfold CAT_1.dom GRAPH_1.dom
    rw [ite_eq_left ⟨hM_ne, hO_ne⟩, ite_eq_left ⟨hA.2.1, hA.1⟩]
    change FUNCT_1.apply DOM f = FUNCT_1.apply A.Source f
    rw [hDOM_eq, FUNCT_1.th49 A.source_fun.1.1.2 hf]
  have hcodC : ∀ f, f ∈ M → CAT_1.cod C f = CAT_1.cod A f := fun f hf => by
    unfold CAT_1.cod GRAPH_1.cod
    rw [ite_eq_left ⟨hM_ne, hO_ne⟩, ite_eq_left ⟨hA.2.1, hA.1⟩]
    change FUNCT_1.apply COD f = FUNCT_1.apply A.Target f
    rw [hCOD_eq, FUNCT_1.th49 A.target_fun.1.1.2 hf]
  have hcompDom : ∀ f g, f ∈ M → g ∈ M →
      (TARSKI.pair g f ∈ RELAT_1.dom COMP ↔ CAT_1.dom C g = CAT_1.cod C f) := by
    intro f g hf hg
    rw [hCOMP_eq, REALSET1.def2, RELAT_1.th57, hdomC g hg, hcodC f hf]
    constructor
    · intro h; exact (CAT_1.th15 hA (hM_sub _ hf) (hM_sub _ hg)).mpr h.2
    · intro h
      exact ⟨(ZFMISC_1.th87).mpr ⟨hg, hf⟩, (CAT_1.th15 hA (hM_sub _ hf) (hM_sub _ hg)).mp h⟩
  have hcompEq : ∀ f g, f ∈ M → g ∈ M → CAT_1.dom C g = CAT_1.cod C f →
      CAT_1.comp C g f = CAT_1.comp A g f := by
    intro f g hf hg _
    change FUNCT_1.apply COMP (TARSKI.pair g f) = FUNCT_1.apply A.Comp (TARSKI.pair g f)
    rw [hCOMP_eq, REALSET1.def2, FUNCT_1.th49 A.hComp.1.2 ((ZFMISC_1.th87).mpr ⟨hg, hf⟩)]
  have hcompMem : ∀ f g, f ∈ M → g ∈ M → CAT_1.dom C g = CAT_1.cod C f →
      CAT_1.comp C g f ∈ M := by
    intro f g hf hg hdc
    have hd := (hcompDom f g hf hg).mpr hdc
    have hpair : TARSKI.pair (TARSKI.pair g f) (CAT_1.comp C g f) ∈ COMP :=
      (@FUNCT_1.def2 COMP (TARSKI.pair g f)).1 hd
    exact ((ZFMISC_1.th87).mp (hCOMP_pf.2 _ hpair)).2
  have hCcat : CAT_1.isCategory C := by
    refine ⟨hO_ne, hM_ne, ?_, ?_, ?_, ?_, ?_⟩
    · exact hcompDom
    · intro f g hf hg hdc
      have hgfM := hcompMem f g hf hg hdc
      rw [hdomC _ hgfM, hcodC _ hgfM, hcompEq f g hf hg hdc, hdomC f hf, hcodC g hg]
      have hdcA : CAT_1.dom A g = CAT_1.cod A f := by rw [← hdomC g hg, ← hcodC f hf]; exact hdc
      exact hA.2.2.2.1 f g (hM_sub _ hf) (hM_sub _ hg) hdcA
    · intro f g h hf hg hh hhg hgf
      have hgfM := hcompMem f g hf hg hgf
      have hhgM := hcompMem g h hg hh hhg
      have hdc1 : CAT_1.dom C h = CAT_1.cod C (CAT_1.comp C g f) := by
        rw [hcodC _ hgfM, hcompEq f g hf hg hgf,
            (hA.2.2.2.1 f g (hM_sub _ hf) (hM_sub _ hg) (by rw [← hdomC g hg, ← hcodC f hf]; exact hgf)).2,
            ← hcodC g hg]
        exact hhg
      have hdc2 : CAT_1.dom C (CAT_1.comp C h g) = CAT_1.cod C f := by
        rw [hdomC _ hhgM, hcompEq g h hg hh hhg,
            (hA.2.2.2.1 g h (hM_sub _ hg) (hM_sub _ hh) (by rw [← hdomC h hh, ← hcodC g hg]; exact hhg)).1,
            ← hdomC g hg]
        exact hgf
      rw [hcompEq _ h hgfM hh hdc1, hcompEq f g hf hg hgf,
          hcompEq f _ hf hhgM hdc2, hcompEq g h hg hh hhg]
      exact hA.2.2.2.2.1 f g h (hM_sub _ hf) (hM_sub _ hg) (hM_sub _ hh)
        (by rw [← hdomC h hh, ← hcodC g hg]; exact hhg)
        (by rw [← hdomC g hg, ← hcodC f hf]; exact hgf)
    · intro b hb
      have hidbM := hid b hb
      have hidbA := CAT_1.th27 hA (hO_sub _ hb)
      have ⟨_, hd, hc⟩ := CAT_1.mem_Hom.mp hidbA
      have hmem : CAT_1.idM A b ∈ CAT_1.Hom C b b :=
        CAT_1.mem_Hom.mpr ⟨hidbM, (hdomC _ hidbM).trans hd, (hcodC _ hidbM).trans hc⟩
      exact hom_ne_of_mem hmem
    · intro a ha
      have hidaM := hid a ha
      have hidaA := CAT_1.th27 hA (hO_sub _ ha)
      have ⟨_, hd, hc⟩ := CAT_1.mem_Hom.mp hidaA
      refine ⟨CAT_1.idM A a, CAT_1.mem_Hom.mpr ⟨hidaM, (hdomC _ hidaM).trans hd, (hcodC _ hidaM).trans hc⟩,
        fun b _ => ⟨fun g hg => ?_, fun f hf => ?_⟩⟩
      · have ⟨hgM, hgd, hgc⟩ := CAT_1.mem_Hom.mp hg
        rw [hcompEq _ g hidaM hgM (hgd.trans ((hcodC _ hidaM).trans hc).symm)]
        exact CAT_1.th29 hA (hO_sub _ ha) (CAT_1.mem_Hom.mpr ⟨hM_sub _ hgM, (hdomC _ hgM).symm.trans hgd, (hcodC _ hgM).symm.trans hgc⟩)
      · have ⟨hfM, hfd, hfc⟩ := CAT_1.mem_Hom.mp hf
        rw [hcompEq f _ hfM hidaM (((hdomC _ hidaM).trans hd).trans hfc.symm)]
        exact CAT_1.th28 hA (hO_sub _ ha) (CAT_1.mem_Hom.mpr ⟨hM_sub _ hfM, (hdomC _ hfM).symm.trans hfd, (hcodC _ hfM).symm.trans hfc⟩)
  refine ⟨hCcat, hO_sub, ?_, ?_, ?_⟩
  · intro b c _ _ f hf
    have ⟨hfM, hfd, hfc⟩ := CAT_1.mem_Hom.mp hf
    exact CAT_1.mem_Hom.mpr ⟨hM_sub _ hfM, (hdomC _ hfM).symm.trans hfd, (hcodC _ hfM).symm.trans hfc⟩
  · intro z hz
    change z ∈ COMP at hz
    rw [hCOMP_eq, REALSET1.def2] at hz
    exact RELAT_1.th59 z hz
  · intro b hb
    have hidbM := hid b hb
    have hidbA := CAT_1.th27 hA (hO_sub _ hb)
    have ⟨_, hd, hc⟩ := CAT_1.mem_Hom.mp hidbA
    have hidbC : CAT_1.isMorphismOf C b b (CAT_1.idM A b) :=
      CAT_1.mem_Hom.mpr ⟨hidbM, (hdomC _ hidbM).trans hd, (hcodC _ hidbM).trans hc⟩
    have hidbC' : CAT_1.isMorphismOf C b b (CAT_1.idM C b) := CAT_1.th27 hCcat hb
    have h1 := CAT_1.th28 hCcat hb hidbC
    have h2 : CAT_1.comp C (CAT_1.idM C b) (CAT_1.idM A b) = CAT_1.idM C b := by
      have ⟨hM, hdd, hcc⟩ := CAT_1.mem_Hom.mp hidbC'
      rw [hcompEq _ _ hidbM hM (hdd.trans ((hcodC _ hidbM).trans hc).symm)]
      exact CAT_1.th29 hA (hO_sub _ hb)
        (CAT_1.mem_Hom.mpr ⟨hM_sub _ hM, (hdomC _ hM).symm.trans hdd, (hcodC _ hM).symm.trans hcc⟩)
    exact h2.symm.trans h1

/-- Mizar NATTRA_1:10: a subcategory with the same objects and morphisms equals the ambient category. -/
theorem th10 {C A : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hsub : CAT_2.isSubcategory A C)
    (hO : A.carrier = C.carrier) (hM : A.carrier' = C.carrier') : A = C := by
  have ⟨hS, hT, hComp⟩ := th8 hC hsub
  have hSeq : A.Source = C.Source := by
    rw [hS, hM]
    exact RELAT_1.th68 C.source_fun.1.1.1 (FUNCT_2.functionOf_dom_eq C.source_fun hC.1 ▸ fun _ h => h)
  have hTeq : A.Target = C.Target := by
    rw [hT, hM]
    exact RELAT_1.th68 C.target_fun.1.1.1 (FUNCT_2.functionOf_dom_eq C.target_fun hC.1 ▸ fun _ h => h)
  have hCompeq : A.Comp = C.Comp := by
    rw [hComp, hM, REALSET1.def2]
    exact RELAT_1.th68 C.hComp.1.1 (RELSET_1.relationOf_defined C.hComp.2)
  exact catStr_eq hO hM hSeq hTeq hCompeq

-- Mizar NATTRA_1:def 1 is canceled.

/-- Mizar NATTRA_1:11: (G * F) /. f = G /. (F /. f). -/
theorem th11 {A B C : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F G a b f : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hG : CAT_1.isFunctor B C G)
    (hf : CAT_1.isMorphismOf A a b f) :
    FUNCT_1.apply (RELAT_1.comp F G) f = FUNCT_1.apply G (FUNCT_1.apply F f) := by
  have hfM : f ∈ A.carrier' := (CAT_1.mem_Hom.mp hf).1
  have hFdom : RELAT_1.dom F = A.carrier' := FUNCT_2.functionOf_dom_eq hF.1 hB.2.1
  exact FUNCT_1.th13 hF.1.1.1.2 hG.1.1.1.2 (hFdom.symm ▸ hfM)

/-- Mizar NATTRA_1:12: two functors agreeing on all morphisms of Hom(a, b) are equal. -/
theorem th12 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F1 F2 : TarskiSet.{u}} (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (heq : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → ∀ f, CAT_1.isMorphismOf A a b f →
      FUNCT_1.apply F1 f = FUNCT_1.apply F2 f) : F1 = F2 := by
  apply func_ext hF1.1 hF2.1 hB.2.1
  intro f hf
  exact heq (CAT_1.dom A f) (CAT_1.cod A f) (CAT_1.dom_mem hA.1 hf) (CAT_1.cod_mem hA.1 hf) f
    (CAT_1.mem_Hom.mpr ⟨hf, rfl, rfl⟩)

/-- Mizar NATTRA_1:13: F /. (g * f) = (F /. g) * (F /. f). -/
theorem th13 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F a b c f g : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F)
    (hf : CAT_1.isMorphismOf A a b f) (hg : CAT_1.isMorphismOf A b c g) :
    FUNCT_1.apply F (CAT_1.comp A g f) = CAT_1.comp B (FUNCT_1.apply F g) (FUNCT_1.apply F f) := by
  have ⟨hfM, _, hfc⟩ := CAT_1.mem_Hom.mp hf
  have ⟨hgM, hgd, _⟩ := CAT_1.mem_Hom.mp hg
  exact (CAT_1.th64 hA hB hF hfM hgM (hgd.trans hfc.symm)).2

/-- Mizar NATTRA_1:14: if F /. (id c) = id d, then F.c = d. -/
theorem th14 {A B : CAT_1.CatStr.{u}} (_hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F c d : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F)
    (hc : c ∈ A.carrier) (hd : d ∈ B.carrier)
    (heq : FUNCT_1.apply F (CAT_1.idM A c) = CAT_1.idM B d) :
    CAT_1.objApply A B F c = d := by
  have h1 : FUNCT_1.apply F (CAT_1.idM A c) = CAT_1.idM B (CAT_1.objApply A B F c) :=
    CAT_1.th71 hB hF hc
  exact CAT_1.th59 hB (CAT_1.objApply_mem hB hF hc) hd (h1.symm.trans heq)

/-- Mizar NATTRA_1:15: F /. (id a) = id (F.a). -/
theorem th15 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F a : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) (ha : a ∈ A.carrier) :
    FUNCT_1.apply F (CAT_1.idM A a) = CAT_1.idM B (CAT_1.objApply A B F a) :=
  CAT_1.th71 hB hF ha

/-- Mizar NATTRA_1:16: (id A) /. f = f. -/
theorem th16 {A : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (hf : CAT_1.isMorphismOf A a b f) :
    FUNCT_1.apply (CAT_1.idFunctor A) f = f :=
  FUNCT_1.th18 (CAT_1.mem_Hom.mp hf).1

/-- Mizar NATTRA_1:17: if Hom(a, b) meets Hom(c, d), then a = c and b = d. -/
theorem th17 {A : CAT_1.CatStr.{u}} {a b c d : TarskiSet.{u}}
    (h : XBOOLE_0.meets (CAT_1.Hom A a b) (CAT_1.Hom A c d)) : a = c ∧ b = d := by
  rcases (XBOOLE_0.th3 _ _).mp h with ⟨f, hf1, hf2⟩
  have ⟨_, hd1, hc1⟩ := CAT_1.mem_Hom.mp hf1
  have ⟨_, hd2, hc2⟩ := CAT_1.mem_Hom.mp hf2
  exact ⟨hd1.symm.trans hd2, hc1.symm.trans hc2⟩

-- ============================================================================
-- Transformations of Functors (Def2..Def6, Th18..Th22)
-- ============================================================================

/-- Mizar NATTRA_1:def 2: F1 is_transformable_to F2. -/
def isTransformableTo (A B : CAT_1.CatStr.{u}) (F1 F2 : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ A.carrier →
    CAT_1.Hom B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) ≠ (∅ : TarskiSet.{u})

theorem isTransformableTo_refl {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    isTransformableTo A B F F := fun _a ha =>
  hom_ne_of_mem (CAT_1.th27 hB (CAT_1.objApply_mem hB hF ha))

/-- Mizar NATTRA_1:18: is_transformable_to is transitive. -/
theorem th18 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F F1 F2 : TarskiSet.{u}}
    (h1 : isTransformableTo A B F F1) (h2 : isTransformableTo A B F1 F2) :
    isTransformableTo A B F F2 := fun a ha => by
  rcases CAT_1.isMorphismOf_exists (h1 a ha) with ⟨f, hf⟩
  rcases CAT_1.isMorphismOf_exists (h2 a ha) with ⟨g, hg⟩
  exact hom_ne_of_mem (CAT_1.th23 hB hf hg)

/-- Mizar NATTRA_1:def 3: t is a transformation of F1, F2. -/
def isTransformation (A B : CAT_1.CatStr.{u}) (F1 F2 t : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf t A.carrier B.carrier' ∧
  ∀ a, a ∈ A.carrier →
    CAT_1.isMorphismOf B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t a)

theorem isTransformation_exists {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F1 F2 : TarskiSet.{u}} (htr : isTransformableTo A B F1 F2) :
    ∃ t, isTransformation A B F1 F2 t := by
  classical
  have hval : ∀ a, a ∈ A.carrier →
      (if h : a ∈ A.carrier then Classical.choose (CAT_1.isMorphismOf_exists (htr a h))
       else Classical.choose (XBOOLE_0.th7 hB.2.1)) ∈ B.carrier' := by
    intro a ha
    rw [dite_eq_left ha]
    exact (CAT_1.mem_Hom.mp (Classical.choose_spec (CAT_1.isMorphismOf_exists (htr a ha)))).1
  rcases CAT_3.mk_func hB.2.1 _ hval with ⟨t, htfn, htapp⟩
  refine ⟨t, htfn, fun a ha => ?_⟩
  rw [htapp a ha, dite_eq_left ha]
  exact Classical.choose_spec (CAT_1.isMorphismOf_exists (htr a ha))

/-- Mizar NATTRA_1:def 4: id F, the identity transformation of F. -/
noncomputable def idTrans (A B : CAT_1.CatStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory B ∧ CAT_1.isFunctor A B F then
    Classical.choose (CAT_3.mk_func (I := A.carrier) h.1.2.1
      (fun a => if ha : a ∈ A.carrier then CAT_1.idM B (CAT_1.objApply A B F a)
        else Classical.choose (XBOOLE_0.th7 h.1.2.1))
      (fun _a ha => by
        rw [dite_eq_left ha]
        exact (CAT_1.mem_Hom.mp (CAT_1.th27 h.1 (CAT_1.objApply_mem h.1 h.2 ha))).1))
  else (∅ : TarskiSet.{u})

theorem idTrans_spec {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    isTransformation A B F F (idTrans A B F) ∧
    ∀ a, a ∈ A.carrier → FUNCT_1.apply (idTrans A B F) a = CAT_1.idM B (CAT_1.objApply A B F a) := by
  classical
  unfold idTrans
  rw [dite_eq_left ⟨hB, hF⟩]
  have ⟨hfn, happ⟩ := Classical.choose_spec (CAT_3.mk_func (I := A.carrier) hB.2.1
    (fun a => if ha : a ∈ A.carrier then CAT_1.idM B (CAT_1.objApply A B F a)
      else Classical.choose (XBOOLE_0.th7 hB.2.1))
    (fun a ha => by
      rw [dite_eq_left ha]
      exact (CAT_1.mem_Hom.mp (CAT_1.th27 hB (CAT_1.objApply_mem hB hF ha))).1))
  have hpt : ∀ a, a ∈ A.carrier →
      FUNCT_1.apply (Classical.choose _) a = CAT_1.idM B (CAT_1.objApply A B F a) := fun a ha => by
    rw [happ a ha, dite_eq_left ha]
  refine ⟨⟨hfn, fun a ha => ?_⟩, hpt⟩
  rw [hpt a ha]
  exact CAT_1.th27 hB (CAT_1.objApply_mem hB hF ha)

/-- Mizar NATTRA_1:def 5: component t.a of a transformation t at object a. -/
noncomputable def transApp (t a : TarskiSet.{u}) : TarskiSet.{u} := FUNCT_1.apply t a

/-- Mizar NATTRA_1:def 6: vertical composition t2 * t1 of transformations. -/
noncomputable def compTrans (A B : CAT_1.CatStr.{u}) (t2 t1 : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory B then
    Classical.choose (CAT_3.mk_func (I := A.carrier) h.2.1
      (fun a => if FUNCT_1.apply t2 a ∈ B.carrier' ∧ FUNCT_1.apply t1 a ∈ B.carrier' ∧
          CAT_1.dom B (FUNCT_1.apply t2 a) = CAT_1.cod B (FUNCT_1.apply t1 a) then
        CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)
      else Classical.choose (XBOOLE_0.th7 h.2.1))
      (fun a _ => CAT_3.comp_any_mem h (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)))
  else (∅ : TarskiSet.{u})

theorem compTrans_spec {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F F1 F2 t1 t2 : TarskiSet.{u}}
    (ht1 : isTransformation A B F F1 t1) (ht2 : isTransformation A B F1 F2 t2) :
    isTransformation A B F F2 (compTrans A B t2 t1) ∧
    ∀ a, a ∈ A.carrier →
      FUNCT_1.apply (compTrans A B t2 t1) a =
        CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a) := by
  classical
  unfold compTrans
  rw [dite_eq_left hB]
  have ⟨hfn, happ⟩ := Classical.choose_spec (CAT_3.mk_func (I := A.carrier) hB.2.1
    (fun a => if FUNCT_1.apply t2 a ∈ B.carrier' ∧ FUNCT_1.apply t1 a ∈ B.carrier' ∧
        CAT_1.dom B (FUNCT_1.apply t2 a) = CAT_1.cod B (FUNCT_1.apply t1 a) then
      CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)
    else Classical.choose (XBOOLE_0.th7 hB.2.1))
    (fun a _ => CAT_3.comp_any_mem hB (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)))
  let val := Classical.choose (CAT_3.mk_func (I := A.carrier) hB.2.1
    (fun a => if FUNCT_1.apply t2 a ∈ B.carrier' ∧ FUNCT_1.apply t1 a ∈ B.carrier' ∧
        CAT_1.dom B (FUNCT_1.apply t2 a) = CAT_1.cod B (FUNCT_1.apply t1 a) then
      CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)
    else Classical.choose (XBOOLE_0.th7 hB.2.1))
    (fun a _ => CAT_3.comp_any_mem hB (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)))
  change isTransformation A B F F2 val ∧ ∀ a, a ∈ A.carrier → FUNCT_1.apply val a = CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a)
  have hpt : ∀ a, a ∈ A.carrier →
      FUNCT_1.apply val a =
        CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a) := by
    intro a ha
    have ⟨h1M, _, h1c⟩ := CAT_1.mem_Hom.mp (ht1.2 a ha)
    have ⟨h2M, h2d, _⟩ := CAT_1.mem_Hom.mp (ht2.2 a ha)
    rw [happ a ha, ite_eq_left ⟨h2M, h1M, h2d.trans h1c.symm⟩]
  refine ⟨⟨hfn, fun a ha => ?_⟩, hpt⟩
  rw [hpt a ha]
  exact CAT_1.th23 hB (ht1.2 a ha) (ht2.2 a ha)

/-- Mizar NATTRA_1:19: two transformations agreeing at all objects of A are equal. -/
theorem th19 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F1 F2 t1 t2 : TarskiSet.{u}}
    (ht1 : isTransformation A B F1 F2 t1) (ht2 : isTransformation A B F1 F2 t2)
    (heq : ∀ a, a ∈ A.carrier → FUNCT_1.apply t1 a = FUNCT_1.apply t2 a) : t1 = t2 :=
  func_ext ht1.1 ht2.1 hB.2.1 heq

/-- Mizar NATTRA_1:20: (id F).a = id (F.a). -/
theorem th20 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F a : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (ha : a ∈ A.carrier) :
    FUNCT_1.apply (idTrans A B F) a = CAT_1.idM B (CAT_1.objApply A B F a) :=
  (idTrans_spec hB hF).2 a ha

/-- Mizar NATTRA_1:21: (id F2) * t = t and t * (id F1) = t. -/
theorem th21 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F1 F2 t : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (ht : isTransformation A B F1 F2 t) :
    compTrans A B (idTrans A B F2) t = t ∧ compTrans A B t (idTrans A B F1) = t := by
  have ⟨hid1, hid1p⟩ := idTrans_spec hB hF1
  have ⟨hid2, hid2p⟩ := idTrans_spec hB hF2
  have ⟨hL, hLp⟩ := compTrans_spec hB ht hid2
  have ⟨hR, hRp⟩ := compTrans_spec hB hid1 ht
  constructor
  · apply th19 hB hL ht
    intro a ha
    rw [hLp a ha, hid2p a ha]
    exact CAT_1.th28 hB (CAT_1.objApply_mem hB hF2 ha) (ht.2 a ha)
  · apply th19 hB hR ht
    intro a ha
    rw [hRp a ha, hid1p a ha]
    exact CAT_1.th29 hB (CAT_1.objApply_mem hB hF1 ha) (ht.2 a ha)

/-- Mizar NATTRA_1:22: associativity of vertical composition of transformations. -/
theorem th22 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F F1 F2 F3 t1 t2 t3 : TarskiSet.{u}}
    (ht1 : isTransformation A B F F1 t1) (ht2 : isTransformation A B F1 F2 t2)
    (ht3 : isTransformation A B F2 F3 t3) :
    compTrans A B (compTrans A B t3 t2) t1 = compTrans A B t3 (compTrans A B t2 t1) := by
  have ⟨h32, h32p⟩ := compTrans_spec hB ht2 ht3
  have ⟨h21, h21p⟩ := compTrans_spec hB ht1 ht2
  have ⟨hL, hLp⟩ := compTrans_spec hB ht1 h32
  have ⟨hR, hRp⟩ := compTrans_spec hB h21 ht3
  apply th19 hB hL hR
  intro a ha
  rw [hLp a ha, h32p a ha, hRp a ha, h21p a ha]
  exact CAT_1.th25 hB (ht1.2 a ha) (ht2.2 a ha) (ht3.2 a ha)

-- ============================================================================
-- Natural Transformations (Def7..Def9, Th23..Th26)
-- ============================================================================

/-- Naturality condition for a transformation t from F1 to F2. -/
def isNaturality (A B : CAT_1.CatStr.{u}) (F1 F2 t : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ A.carrier → b ∈ A.carrier → ∀ f, CAT_1.isMorphismOf A a b f →
    CAT_1.comp B (FUNCT_1.apply t b) (FUNCT_1.apply F1 f) =
      CAT_1.comp B (FUNCT_1.apply F2 f) (FUNCT_1.apply t a)

/-- Mizar NATTRA_1:def 7: F1 is_naturally_transformable_to F2. -/
def isNaturallyTransformableTo (A B : CAT_1.CatStr.{u}) (F1 F2 : TarskiSet.{u}) : Prop :=
  isTransformableTo A B F1 F2 ∧
  ∃ t, isTransformation A B F1 F2 t ∧ isNaturality A B F1 F2 t

/-- Mizar NATTRA_1:def 8: t is a natural_transformation of F1, F2. -/
def isNaturalTransformation (A B : CAT_1.CatStr.{u}) (F1 F2 t : TarskiSet.{u}) : Prop :=
  isTransformation A B F1 F2 t ∧ isNaturality A B F1 F2 t

theorem idTrans_isNaturalTransformation {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    isNaturalTransformation A B F F (idTrans A B F) := by
  have ⟨htr, hpt⟩ := idTrans_spec hB hF
  refine ⟨htr, fun a b ha hb f hf => ?_⟩
  rw [hpt a ha, hpt b hb]
  have hFf : CAT_1.isMorphismOf B (CAT_1.objApply A B F a) (CAT_1.objApply A B F b) (FUNCT_1.apply F f) :=
    CAT_1.th81 hA hB hF hf
  rw [CAT_1.th28 hB (CAT_1.objApply_mem hB hF hb) hFf, CAT_1.th29 hB (CAT_1.objApply_mem hB hF ha) hFf]

theorem isNaturallyTransformableTo_refl {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    isNaturallyTransformableTo A B F F :=
  ⟨isTransformableTo_refl hB hF, idTrans A B F, idTrans_isNaturalTransformation hA hB hF⟩

/-- Mizar NATTRA_1:def 9 (coherence): vertical composition of natural transformations is natural. -/
theorem compTrans_isNaturalTransformation {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F F1 F2 t1 t2 : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (ht1 : isNaturalTransformation A B F F1 t1) (ht2 : isNaturalTransformation A B F1 F2 t2) :
    isNaturalTransformation A B F F2 (compTrans A B t2 t1) := by
  have ⟨htr, hpt⟩ := compTrans_spec hB ht1.1 ht2.1
  refine ⟨htr, fun a b ha hb f hf => ?_⟩
  rw [hpt a ha, hpt b hb]
  have hFf := CAT_1.th81 hA hB hF hf
  have hF1f := CAT_1.th81 hA hB hF1 hf
  have hF2f := CAT_1.th81 hA hB hF2 hf
  rw [CAT_1.th25 hB hFf (ht1.1.2 b hb) (ht2.1.2 b hb),
      ht1.2 a b ha hb f hf,
      ← CAT_1.th25 hB (ht1.1.2 a ha) hF1f (ht2.1.2 b hb),
      ht2.2 a b ha hb f hf,
      CAT_1.th25 hB (ht1.1.2 a ha) (ht2.1.2 a ha) hF2f]

/-- Mizar NATTRA_1:23: is_naturally_transformable_to is transitive. -/
theorem th23 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F F1 F2 : TarskiSet.{u}}
    (hF : CAT_1.isFunctor A B F) (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (h1 : isNaturallyTransformableTo A B F F1) (h2 : isNaturallyTransformableTo A B F1 F2) :
    isNaturallyTransformableTo A B F F2 := by
  rcases h1 with ⟨htr1, t1, ht1⟩
  rcases h2 with ⟨htr2, t2, ht2⟩
  exact ⟨th18 hB htr1 htr2, compTrans A B t2 t1,
    compTrans_isNaturalTransformation hA hB hF hF1 hF2 ht1 ht2⟩

/-- Mizar NATTRA_1:24: (id F2) * t = t and t * (id F1) = t for natural transformations. -/
theorem th24 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F1 F2 t : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (ht : isNaturalTransformation A B F1 F2 t) :
    compTrans A B (idTrans A B F2) t = t ∧ compTrans A B t (idTrans A B F1) = t :=
  th21 hB hF1 hF2 ht.1

/-- Mizar NATTRA_1:25: (t2 * t1).a = (t2.a) * (t1.a) for natural transformations. -/
theorem th25 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F F1 F2 t1 t2 a : TarskiSet.{u}}
    (ht1 : isNaturalTransformation A B F F1 t1) (ht2 : isNaturalTransformation A B F1 F2 t2)
    (ha : a ∈ A.carrier) :
    FUNCT_1.apply (compTrans A B t2 t1) a =
      CAT_1.comp B (FUNCT_1.apply t2 a) (FUNCT_1.apply t1 a) :=
  (compTrans_spec hB ht1.1 ht2.1).2 a ha

/-- Mizar NATTRA_1:26: associativity of vertical composition for natural transformations. -/
theorem th26 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {F F1 F2 F3 t t1 t3 : TarskiSet.{u}}
    (ht : isNaturalTransformation A B F F1 t) (ht1 : isNaturalTransformation A B F1 F2 t1)
    (ht3 : isNaturalTransformation A B F2 F3 t3) :
    compTrans A B (compTrans A B t3 t1) t = compTrans A B t3 (compTrans A B t1 t) :=
  th22 hB ht.1 ht1.1 ht3.1

-- ============================================================================
-- Natural Equivalences (Def10..Def14, Th27..Th31)
-- ============================================================================

/-- Mizar NATTRA_1:def 10: a transformation t of F1, F2 is invertible. -/
def isInvertibleTrans (A B : CAT_1.CatStr.{u}) (F1 F2 t : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ A.carrier →
    CAT_1.isInvertible B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t a)

/-- Mizar NATTRA_1:def 11: F1, F2 are_naturally_equivalent. -/
def areNaturallyEquivalent (A B : CAT_1.CatStr.{u}) (F1 F2 : TarskiSet.{u}) : Prop :=
  isNaturallyTransformableTo A B F1 F2 ∧
  ∃ t, isNaturalTransformation A B F1 F2 t ∧ isInvertibleTrans A B F1 F2 t

theorem areNaturallyEquivalent_refl {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    areNaturallyEquivalent A B F F := by
  refine ⟨isNaturallyTransformableTo_refl hA hB hF, idTrans A B F,
    idTrans_isNaturalTransformation hA hB hF, fun a ha => ?_⟩
  rw [th20 hB hF ha]
  exact CAT_1.th44 hB (CAT_1.objApply_mem hB hF ha)

/-- Mizar NATTRA_1:def 12: inverse transformation t1" of an invertible transformation t1. -/
noncomputable def invTrans (A B : CAT_1.CatStr.{u}) (F1 F2 t1 : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory B ∧ isInvertibleTrans A B F1 F2 t1 then
    Classical.choose (CAT_3.mk_func (I := A.carrier) h.1.2.1
      (fun a => if ha : a ∈ A.carrier then
        CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)
      else Classical.choose (XBOOLE_0.th7 h.1.2.1))
      (fun a ha => by
        rw [dite_eq_left ha]
        exact (CAT_1.mem_Hom.mp (CAT_1.invM_spec (h.2 a ha)).1).1))
  else (∅ : TarskiSet.{u})

theorem invTrans_spec {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F1 F2 t1 : TarskiSet.{u}} (hinv : isInvertibleTrans A B F1 F2 t1) :
    isTransformation A B F2 F1 (invTrans A B F1 F2 t1) ∧
    ∀ a, a ∈ A.carrier →
      FUNCT_1.apply (invTrans A B F1 F2 t1) a =
        CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a) := by
  classical
  unfold invTrans
  rw [dite_eq_left ⟨hB, hinv⟩]
  have ⟨hfn, happ⟩ := Classical.choose_spec (CAT_3.mk_func (I := A.carrier) hB.2.1
    (fun a => if ha : a ∈ A.carrier then
      CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)
    else Classical.choose (XBOOLE_0.th7 hB.2.1))
    (fun a ha => by
      rw [dite_eq_left ha]
      exact (CAT_1.mem_Hom.mp (CAT_1.invM_spec (hinv a ha)).1).1))
  have hpt : ∀ a, a ∈ A.carrier →
      FUNCT_1.apply (Classical.choose _) a =
        CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a) :=
    fun a ha => by rw [happ a ha, dite_eq_left ha]
  refine ⟨⟨hfn, fun a ha => ?_⟩, hpt⟩
  rw [hpt a ha]
  exact (CAT_1.invM_spec (hinv a ha)).1

/-- Mizar NATTRA_1:def 13 (coherence): inverse of an invertible natural transformation is natural. -/
theorem invTrans_isNaturalTransformation {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F1 F2 t1 : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (ht1 : isNaturalTransformation A B F1 F2 t1) (hinv : isInvertibleTrans A B F1 F2 t1) :
    isNaturalTransformation A B F2 F1 (invTrans A B F1 F2 t1) := by
  have ⟨htr, hpt⟩ := invTrans_spec hB hinv
  refine ⟨htr, fun a b ha hb f hf => ?_⟩
  rw [hpt a ha, hpt b hb]
  have hF1f := CAT_1.th81 hA hB hF1 hf
  have hF2f := CAT_1.th81 hA hB hF2 hf
  have ⟨hta_inv, hta_lr, hta_rl⟩ := CAT_1.invM_spec (hinv a ha)
  have ⟨htb_inv, htb_lr, htb_rl⟩ := CAT_1.invM_spec (hinv b hb)
  have hnat := ht1.2 a b ha hb f hf
  -- tb⁻¹ * F2(f) = tb⁻¹ * F2(f) * (ta * ta⁻¹) = tb⁻¹ * (F2(f) * ta) * ta⁻¹
  -- = tb⁻¹ * (tb * F1(f)) * ta⁻¹ = (tb⁻¹ * tb) * F1(f) * ta⁻¹ = F1(f) * ta⁻¹
  calc CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
        (FUNCT_1.apply F2 f)
      = CAT_1.comp B
          (CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
            (FUNCT_1.apply F2 f))
          (CAT_1.idM B (CAT_1.objApply A B F2 a)) :=
        (CAT_1.th29 hB (CAT_1.objApply_mem hB hF2 ha) (CAT_1.th23 hB hF2f htb_inv)).symm
    _ = CAT_1.comp B
          (CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
            (FUNCT_1.apply F2 f))
          (CAT_1.comp B (FUNCT_1.apply t1 a)
            (CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a))) := by
        rw [hta_lr]
    _ = CAT_1.comp B
          (CAT_1.comp B
            (CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
              (FUNCT_1.apply F2 f))
            (FUNCT_1.apply t1 a))
          (CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)) := by
        rw [CAT_1.th25 hB hta_inv (ht1.1.2 a ha) (CAT_1.th23 hB hF2f htb_inv)]
    _ = CAT_1.comp B
          (CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
            (CAT_1.comp B (FUNCT_1.apply F2 f) (FUNCT_1.apply t1 a)))
          (CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)) := by
        rw [← CAT_1.th25 hB (ht1.1.2 a ha) hF2f htb_inv]
    _ = CAT_1.comp B
          (CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
            (CAT_1.comp B (FUNCT_1.apply t1 b) (FUNCT_1.apply F1 f)))
          (CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)) := by
        rw [← hnat]
    _ = CAT_1.comp B
          (CAT_1.comp B
            (CAT_1.comp B (CAT_1.invM B (CAT_1.objApply A B F1 b) (CAT_1.objApply A B F2 b) (FUNCT_1.apply t1 b))
              (FUNCT_1.apply t1 b))
            (FUNCT_1.apply F1 f))
          (CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)) := by
        rw [CAT_1.th25 hB hF1f (ht1.1.2 b hb) htb_inv]
    _ = CAT_1.comp B (FUNCT_1.apply F1 f)
          (CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a)) := by
        rw [htb_rl, CAT_1.th28 hB (CAT_1.objApply_mem hB hF1 hb) hF1f]

/-- Mizar NATTRA_1:27: (t1").a = (t1.a)". -/
theorem th27 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F1 F2 t1 a : TarskiSet.{u}}
    (hinv : isInvertibleTrans A B F1 F2 t1) (ha : a ∈ A.carrier) :
    FUNCT_1.apply (invTrans A B F1 F2 t1) a =
      CAT_1.invM B (CAT_1.objApply A B F1 a) (CAT_1.objApply A B F2 a) (FUNCT_1.apply t1 a) :=
  (invTrans_spec hB hinv).2 a ha

/-- Mizar NATTRA_1:28: natural equivalence is symmetric. -/
theorem th28 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F1 F2 : TarskiSet.{u}} (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (heq : areNaturallyEquivalent A B F1 F2) : areNaturallyEquivalent A B F2 F1 := by
  rcases heq with ⟨_, t, ht, hinv⟩
  have htinv := invTrans_isNaturalTransformation hA hB hF1 hF2 ht hinv
  have htr : isTransformableTo A B F2 F1 := fun a ha => hom_ne_of_mem (htinv.1.2 a ha)
  refine ⟨⟨htr, invTrans A B F1 F2 t, htinv⟩, invTrans A B F1 F2 t, htinv, fun a ha => ?_⟩
  rw [th27 hB hinv ha]
  exact CAT_1.th46 (hinv a ha)

/-- Mizar NATTRA_1:29: natural equivalence is transitive. -/
theorem th29 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F1 F2 F3 : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2) (hF3 : CAT_1.isFunctor A B F3)
    (h12 : areNaturallyEquivalent A B F1 F2) (h23 : areNaturallyEquivalent A B F2 F3) :
    areNaturallyEquivalent A B F1 F3 := by
  rcases h12 with ⟨hnt12, t1, ht1, hinv1⟩
  rcases h23 with ⟨hnt23, t2, ht2, hinv2⟩
  refine ⟨th23 hA hB hF1 hF2 hF3 hnt12 hnt23, compTrans A B t2 t1,
    compTrans_isNaturalTransformation hA hB hF1 hF2 hF3 ht1 ht2, fun a ha => ?_⟩
  rw [th25 hB ht1 ht2 ha]
  exact CAT_1.th45 hB (CAT_1.objApply_mem hB hF1 ha) (CAT_1.objApply_mem hB hF2 ha)
    (CAT_1.objApply_mem hB hF3 ha) (hinv1 a ha) (hinv2 a ha)

/-- Mizar NATTRA_1:def 14: t is a natural_equivalence of F1, F2. -/
def isNaturalEquivalence (A B : CAT_1.CatStr.{u}) (F1 F2 t : TarskiSet.{u}) : Prop :=
  isNaturalTransformation A B F1 F2 t ∧ isInvertibleTrans A B F1 F2 t

/-- Mizar NATTRA_1:30: id F is a natural equivalence of F, F. -/
theorem th30 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    isNaturalEquivalence A B F F (idTrans A B F) := by
  refine ⟨idTrans_isNaturalTransformation hA hB hF, fun a ha => ?_⟩
  rw [th20 hB hF ha]
  exact CAT_1.th44 hB (CAT_1.objApply_mem hB hF ha)

/-- Mizar NATTRA_1:31: composition of natural equivalences is a natural equivalence. -/
theorem th31 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F1 F2 F3 t t' : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2) (hF3 : CAT_1.isFunctor A B F3)
    (ht : isNaturalEquivalence A B F1 F2 t) (ht' : isNaturalEquivalence A B F2 F3 t') :
    isNaturalEquivalence A B F1 F3 (compTrans A B t' t) := by
  refine ⟨compTrans_isNaturalTransformation hA hB hF1 hF2 hF3 ht.1 ht'.1, fun a ha => ?_⟩
  rw [th25 hB ht.1 ht'.1 ha]
  exact CAT_1.th45 hB (CAT_1.objApply_mem hB hF1 ha) (CAT_1.objApply_mem hB hF2 ha)
    (CAT_1.objApply_mem hB hF3 ha) (ht.2 a ha) (ht'.2 a ha)

-- ============================================================================
-- Functor Category Functors(A, B) (Def15..Def17, Th32..Th36)
-- ============================================================================

/-- Mizar NATTRA_1:def 15: X is a NatTrans-DOMAIN of A, B. -/
def isNatTransDomain (A B : CAT_1.CatStr.{u}) (X : TarskiSet.{u}) : Prop :=
  X ≠ (∅ : TarskiSet.{u}) ∧
  ∀ x, x ∈ X → ∃ F1 F2 t,
    CAT_1.isFunctor A B F1 ∧ CAT_1.isFunctor A B F2 ∧
    isNaturalTransformation A B F1 F2 t ∧
    x = TARSKI.pair (TARSKI.pair F1 F2) t ∧
    isNaturallyTransformableTo A B F1 F2

/-- Mizar NATTRA_1:def 16: NatTrans(A, B), the set of all natural transformations [[F1, F2], t]. -/
noncomputable def NatTrans (A B : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product
      (ZFMISC_1.product (CAT_2.Funct A B) (CAT_2.Funct A B))
      (FUNCT_2.Funcs A.carrier B.carrier'))
    (fun x => ∃ F1 F2 t,
      CAT_1.isFunctor A B F1 ∧ CAT_1.isFunctor A B F2 ∧
      isNaturalTransformation A B F1 F2 t ∧
      x = TARSKI.pair (TARSKI.pair F1 F2) t ∧
      isNaturallyTransformableTo A B F1 F2))

theorem mem_NatTrans_iff {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) {x : TarskiSet.{u}} :
    x ∈ NatTrans A B ↔ ∃ F1 F2 t,
      CAT_1.isFunctor A B F1 ∧ CAT_1.isFunctor A B F2 ∧
      isNaturalTransformation A B F1 F2 t ∧
      x = TARSKI.pair (TARSKI.pair F1 F2) t ∧
      isNaturallyTransformableTo A B F1 F2 := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product
      (ZFMISC_1.product (CAT_2.Funct A B) (CAT_2.Funct A B))
      (FUNCT_2.Funcs A.carrier B.carrier'))
    (fun x => ∃ F1 F2 t,
      CAT_1.isFunctor A B F1 ∧ CAT_1.isFunctor A B F2 ∧
      isNaturalTransformation A B F1 F2 t ∧
      x = TARSKI.pair (TARSKI.pair F1 F2) t ∧
      isNaturallyTransformableTo A B F1 F2)) x
  change x ∈ Classical.choose _ ↔ _
  rw [hsp]
  constructor
  · exact fun h => h.2
  · rintro ⟨F1, F2, t, hF1, hF2, ht, rfl, hnt⟩
    refine ⟨?_, F1, F2, t, hF1, hF2, ht, rfl, hnt⟩
    apply (ZFMISC_1.th87).mpr
    refine ⟨(ZFMISC_1.th87).mpr ⟨(CAT_2.def2 hB).mpr hF1, (CAT_2.def2 hB).mpr hF2⟩, ?_⟩
    exact FUNCT_2.th8 ht.1.1 (fun hE => False.elim (hB.2.1 hE))

theorem NatTrans_isNatTransDomain {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) : isNatTransDomain A B (NatTrans A B) := by
  refine ⟨?_, fun x hx => (mem_NatTrans_iff hB).mp hx⟩
  rcases XBOOLE_0.th7 (CAT_2.Funct_ne_empty hA hB) with ⟨F, hFmem⟩
  have hF : CAT_1.isFunctor A B F := (CAT_2.def2 hB).mp hFmem
  have hmem : TARSKI.pair (TARSKI.pair F F) (idTrans A B F) ∈ NatTrans A B :=
    (mem_NatTrans_iff hB).mpr ⟨F, F, idTrans A B F, hF, hF,
      idTrans_isNaturalTransformation hA hB hF, rfl, isNaturallyTransformableTo_refl hA hB hF⟩
  intro he
  exact (XBOOLE_0.empty_iff _).mp (he ▸ hmem)

/-- Mizar NATTRA_1:32: F1 is_naturally_transformable_to F2 ↔ [[F1, F2], t1] ∈ NatTrans(A, B)
(for a natural transformation t1 of F1, F2). -/
theorem th32 {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B)
    {F1 F2 t1 : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor A B F1) (hF2 : CAT_1.isFunctor A B F2)
    (ht1 : isNaturalTransformation A B F1 F2 t1) :
    isNaturallyTransformableTo A B F1 F2 ↔
      TARSKI.pair (TARSKI.pair F1 F2) t1 ∈ NatTrans A B := by
  rw [mem_NatTrans_iff hB]
  constructor
  · intro hnt; exact ⟨F1, F2, t1, hF1, hF2, ht1, rfl, hnt⟩
  · rintro ⟨G1, G2, s, _, _, _, heq, hnt⟩
    have ⟨hpair, _⟩ := XTUPLE_0.th1 heq
    have ⟨h1, h2⟩ := XTUPLE_0.th1 hpair
    subst G1; subst G2
    exact hnt

noncomputable def functorsCompDom (A B : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (NatTrans A B) (NatTrans A B))
    (fun p => XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.fst p)) =
              XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.snd p))))

private theorem mem_functorsCompDom {A B : CAT_1.CatStr.{u}} {p : TarskiSet.{u}} :
    p ∈ functorsCompDom A B ↔
      p ∈ ZFMISC_1.product (NatTrans A B) (NatTrans A B) ∧
      XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.fst p)) =
        XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.snd p)) :=
  Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product (NatTrans A B) (NatTrans A B))
    (fun p => XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.fst p)) =
              XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.snd p)))) p

noncomputable def functorsDom (A B : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (NatTrans A B) (fun f => XTUPLE_0.fst (XTUPLE_0.fst f)))

noncomputable def functorsCod (A B : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (NatTrans A B) (fun f => XTUPLE_0.snd (XTUPLE_0.fst f)))

noncomputable def functorsComp (A B : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (functorsCompDom A B) (fun p =>
    TARSKI.pair
      (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.snd p)))
                   (XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst p))))
      (compTrans A B (XTUPLE_0.snd (XTUPLE_0.fst p)) (XTUPLE_0.snd (XTUPLE_0.snd p)))))

theorem functorsDom_isFunctionOf {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) :
    FUNCT_2.isFunctionOf (functorsDom A B) (NatTrans A B) (CAT_2.Funct A B) := by
  unfold functorsDom
  let fn := Classical.choose (FUNCT_1.sch_Lambda (NatTrans A B) (fun f => XTUPLE_0.fst (XTUPLE_0.fst f)))
  change FUNCT_2.isFunctionOf fn (NatTrans A B) (CAT_2.Funct A B)
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (NatTrans A B) (fun f => XTUPLE_0.fst (XTUPLE_0.fst f)))
  have hrel : RELSET_1.isRelationOf fn (NatTrans A B) (CAT_2.Funct A B) := by
    intro z hz
    rcases hfn.1 z hz with ⟨f, y, rfl⟩
    have hf : f ∈ NatTrans A B := hdom ▸ RELAT_1.pair_mem_dom hz
    have hy : y = XTUPLE_0.fst (XTUPLE_0.fst f) :=
      (hfn.2 f y _ hz ((@FUNCT_1.def2 _ f).1 (hdom.symm ▸ hf))).trans (happ f hf)
    rcases (mem_NatTrans_iff hB).mp hf with ⟨F1, F2, t, hF1, _, _, rfl, _⟩
    rw [hy, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]
    exact (ZFMISC_1.th87).mpr ⟨hf, (CAT_2.def2 hB).mpr hF1⟩
  refine ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hEmpty => ?_⟩
  apply TARSKI.extensionality
  intro z
  constructor
  · intro hz
    have hf : XTUPLE_0.fst z ∈ NatTrans A B := by
      rcases hfn.1 z hz with ⟨f, y, rfl⟩
      rw [XTUPLE_0.fst_pair]; exact hdom ▸ RELAT_1.pair_mem_dom hz
    rcases (mem_NatTrans_iff hB).mp hf with ⟨F1, _, _, hF1, _, _, _, _⟩
    exact False.elim ((XBOOLE_0.empty_iff F1).mp (hEmpty ▸ (CAT_2.def2 hB).mpr hF1))
  · intro hz; exact False.elim ((XBOOLE_0.empty_iff z).mp hz)

theorem functorsCod_isFunctionOf {A B : CAT_1.CatStr.{u}} (hB : CAT_1.isCategory B) :
    FUNCT_2.isFunctionOf (functorsCod A B) (NatTrans A B) (CAT_2.Funct A B) := by
  unfold functorsCod
  let fn := Classical.choose (FUNCT_1.sch_Lambda (NatTrans A B) (fun f => XTUPLE_0.snd (XTUPLE_0.fst f)))
  change FUNCT_2.isFunctionOf fn (NatTrans A B) (CAT_2.Funct A B)
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (NatTrans A B) (fun f => XTUPLE_0.snd (XTUPLE_0.fst f)))
  have hrel : RELSET_1.isRelationOf fn (NatTrans A B) (CAT_2.Funct A B) := by
    intro z hz
    rcases hfn.1 z hz with ⟨f, y, rfl⟩
    have hf : f ∈ NatTrans A B := hdom ▸ RELAT_1.pair_mem_dom hz
    have hy : y = XTUPLE_0.snd (XTUPLE_0.fst f) :=
      (hfn.2 f y _ hz ((@FUNCT_1.def2 _ f).1 (hdom.symm ▸ hf))).trans (happ f hf)
    rcases (mem_NatTrans_iff hB).mp hf with ⟨F1, F2, t, _, hF2, _, rfl, _⟩
    rw [hy, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact (ZFMISC_1.th87).mpr ⟨hf, (CAT_2.def2 hB).mpr hF2⟩
  refine ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hEmpty => ?_⟩
  apply TARSKI.extensionality
  intro z
  constructor
  · intro hz
    have hf : XTUPLE_0.fst z ∈ NatTrans A B := by
      rcases hfn.1 z hz with ⟨f, y, rfl⟩
      rw [XTUPLE_0.fst_pair]; exact hdom ▸ RELAT_1.pair_mem_dom hz
    rcases (mem_NatTrans_iff hB).mp hf with ⟨_, F2, _, _, hF2, _, _, _⟩
    exact False.elim ((XBOOLE_0.empty_iff F2).mp (hEmpty ▸ (CAT_2.def2 hB).mpr hF2))
  · intro hz; exact False.elim ((XBOOLE_0.empty_iff z).mp hz)

theorem functorsComp_isPartFunc {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) :
    PARTFUN1.isPartFunc (functorsComp A B)
      (ZFMISC_1.product (NatTrans A B) (NatTrans A B)) (NatTrans A B) := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (functorsCompDom A B) (fun p =>
      TARSKI.pair
        (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.snd p)))
                     (XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst p))))
        (compTrans A B (XTUPLE_0.snd (XTUPLE_0.fst p)) (XTUPLE_0.snd (XTUPLE_0.snd p)))))
  change PARTFUN1.isPartFunc (Classical.choose _) _ _
  refine ⟨hfn, fun z hz => ?_⟩
  rcases hfn.1 z hz with ⟨p, y, rfl⟩
  have hp : p ∈ functorsCompDom A B := hdom ▸ RELAT_1.pair_mem_dom hz
  have hy := (hfn.2 p y _ hz ((@FUNCT_1.def2 _ p).1 (hdom.symm ▸ hp))).trans (happ p hp)
  have ⟨hpProd, hpEq⟩ := mem_functorsCompDom.mp hp
  rcases mem_prod_elim hpProd with ⟨g, f, hg, hf, rfl⟩
  rcases (mem_NatTrans_iff hB).mp hf with ⟨F, F1, t, hF, hF1, ht, rfl, hnt1⟩
  rcases (mem_NatTrans_iff hB).mp hg with ⟨G1, F2, t1, _, hF2, ht1, rfl, hnt2⟩
  have hEq : G1 = F1 := by
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair,
        XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hpEq
    exact hpEq
  subst hEq
  rw [hy]; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact (ZFMISC_1.th87).mpr ⟨hpProd, (mem_NatTrans_iff hB).mpr
    ⟨F, F2, compTrans A B t1 t, hF, hF2,
      compTrans_isNaturalTransformation hA hB hF hF1 hF2 ht ht1, rfl,
      th23 hA hB hF hF1 hF2 hnt1 hnt2⟩⟩

/-- Mizar NATTRA_1:def 17: Functors(A, B), the functor category [A, B]. -/
noncomputable def Functors (A B : CAT_1.CatStr.{u}) (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) : CAT_1.CatStr.{u} where
  carrier := CAT_2.Funct A B
  carrier' := NatTrans A B
  Source := functorsDom A B
  Target := functorsCod A B
  Comp := functorsComp A B
  source_fun := functorsDom_isFunctionOf hB
  target_fun := functorsCod_isFunctionOf hB
  hComp := functorsComp_isPartFunc hA hB

theorem Functors_dom {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {f : TarskiSet.{u}} (hf : f ∈ NatTrans A B) :
    CAT_1.dom (Functors A B hA hB) f = XTUPLE_0.fst (XTUPLE_0.fst f) := by
  unfold CAT_1.dom GRAPH_1.dom Functors functorsDom
  rw [ite_eq_left ⟨(NatTrans_isNatTransDomain hA hB).1, CAT_2.Funct_ne_empty hA hB⟩]
  exact (Classical.choose_spec (FUNCT_1.sch_Lambda (NatTrans A B)
    (fun x => XTUPLE_0.fst (XTUPLE_0.fst x)))).2.2 f hf

theorem Functors_cod {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {f : TarskiSet.{u}} (hf : f ∈ NatTrans A B) :
    CAT_1.cod (Functors A B hA hB) f = XTUPLE_0.snd (XTUPLE_0.fst f) := by
  unfold CAT_1.cod GRAPH_1.cod Functors functorsCod
  rw [ite_eq_left ⟨(NatTrans_isNatTransDomain hA hB).1, CAT_2.Funct_ne_empty hA hB⟩]
  exact (Classical.choose_spec (FUNCT_1.sch_Lambda (NatTrans A B)
    (fun x => XTUPLE_0.snd (XTUPLE_0.fst x)))).2.2 f hf

theorem Functors_comp_dom_iff {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {f g : TarskiSet.{u}}
    (hf : f ∈ NatTrans A B) (hg : g ∈ NatTrans A B) :
    TARSKI.pair g f ∈ RELAT_1.dom (Functors A B hA hB).Comp ↔
      CAT_1.dom (Functors A B hA hB) g = CAT_1.cod (Functors A B hA hB) f := by
  have ⟨_, hdom, _⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (functorsCompDom A B) (fun p =>
      TARSKI.pair
        (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.snd p)))
                     (XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst p))))
        (compTrans A B (XTUPLE_0.snd (XTUPLE_0.fst p)) (XTUPLE_0.snd (XTUPLE_0.snd p)))))
  change TARSKI.pair g f ∈ RELAT_1.dom (Classical.choose _) ↔ _
  rw [hdom, mem_functorsCompDom, Functors_dom hA hB hg, Functors_cod hA hB hf,
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.th87).mpr ⟨hg, hf⟩, h⟩⟩

theorem Functors_comp_eq {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F F1 F2 t t1 : TarskiSet.{u}}
    (hf : TARSKI.pair (TARSKI.pair F F1) t ∈ NatTrans A B)
    (hg : TARSKI.pair (TARSKI.pair F1 F2) t1 ∈ NatTrans A B) :
    CAT_1.comp (Functors A B hA hB) (TARSKI.pair (TARSKI.pair F1 F2) t1)
      (TARSKI.pair (TARSKI.pair F F1) t) =
      TARSKI.pair (TARSKI.pair F F2) (compTrans A B t1 t) := by
  have ⟨_, _, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (functorsCompDom A B) (fun p =>
      TARSKI.pair
        (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst (XTUPLE_0.snd p)))
                     (XTUPLE_0.snd (XTUPLE_0.fst (XTUPLE_0.fst p))))
        (compTrans A B (XTUPLE_0.snd (XTUPLE_0.fst p)) (XTUPLE_0.snd (XTUPLE_0.snd p)))))
  have hp : TARSKI.pair (TARSKI.pair (TARSKI.pair F1 F2) t1) (TARSKI.pair (TARSKI.pair F F1) t) ∈
      functorsCompDom A B := by
    rw [mem_functorsCompDom]
    refine ⟨(ZFMISC_1.th87).mpr ⟨hg, hf⟩, ?_⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair,
        XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  change FUNCT_1.apply (Classical.choose _) _ = _
  rw [happ _ hp]; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem Functors_isCategory {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) : CAT_1.isCategory (Functors A B hA hB) := by
  let C := Functors A B hA hB
  refine ⟨CAT_2.Funct_ne_empty hA hB, (NatTrans_isNatTransDomain hA hB).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg; exact Functors_comp_dom_iff hA hB hf hg
  · intro f g hf hg hdc
    rcases (mem_NatTrans_iff hB).mp hf with ⟨F, F1, t, hF, hF1, ht, rfl, hnt1⟩
    rcases (mem_NatTrans_iff hB).mp hg with ⟨G1, F2, t1, hG1, hF2, ht1, rfl, hnt2⟩
    have hEq : G1 = F1 := by
      rw [Functors_dom hA hB hg, Functors_cod hA hB hf] at hdc; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hdc
      exact hdc
    subst hEq
    have hgf_mem : TARSKI.pair (TARSKI.pair F F2) (compTrans A B t1 t) ∈ NatTrans A B :=
      (mem_NatTrans_iff hB).mpr ⟨F, F2, compTrans A B t1 t, hF, hF2,
        compTrans_isNaturalTransformation hA hB hF hF1 hF2 ht ht1, rfl,
        th23 hA hB hF hF1 hF2 hnt1 hnt2⟩
    rw [Functors_comp_eq hA hB hf hg, Functors_dom hA hB hgf_mem, Functors_cod hA hB hgf_mem,
        Functors_dom hA hB hf, Functors_cod hA hB hg]
    simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, and_self]
  · intro f g h hf hg hh hhg hgf
    rcases (mem_NatTrans_iff hB).mp hf with ⟨F, F1, t, hF, hF1, ht, rfl, hnt1⟩
    rcases (mem_NatTrans_iff hB).mp hg with ⟨G1, F2, t1, _, hF2, ht1, rfl, hnt2⟩
    rcases (mem_NatTrans_iff hB).mp hh with ⟨G2, F3, t2, _, hF3, ht2, rfl, hnt3⟩
    have hEq1 : G1 = F1 := by
      rw [Functors_dom hA hB hg, Functors_cod hA hB hf] at hgf; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hgf
      exact hgf
    subst G1
    have hEq2 : G2 = F2 := by
      rw [Functors_dom hA hB hh, Functors_cod hA hB hg] at hhg; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hhg
      exact hhg
    subst G2
    have hgf_mem : TARSKI.pair (TARSKI.pair F F2) (compTrans A B t1 t) ∈ NatTrans A B :=
      (mem_NatTrans_iff hB).mpr ⟨F, F2, compTrans A B t1 t, hF, hF2,
        compTrans_isNaturalTransformation hA hB hF hF1 hF2 ht ht1, rfl,
        th23 hA hB hF hF1 hF2 hnt1 hnt2⟩
    have hhg_mem : TARSKI.pair (TARSKI.pair F1 F3) (compTrans A B t2 t1) ∈ NatTrans A B :=
      (mem_NatTrans_iff hB).mpr ⟨F1, F3, compTrans A B t2 t1, hF1, hF3,
        compTrans_isNaturalTransformation hA hB hF1 hF2 hF3 ht1 ht2, rfl,
        th23 hA hB hF1 hF2 hF3 hnt2 hnt3⟩
    rw [Functors_comp_eq hA hB hf hg, Functors_comp_eq hA hB hgf_mem hh,
        Functors_comp_eq hA hB hg hh, Functors_comp_eq hA hB hf hhg_mem,
        th26 hB ht ht1 ht2]
  · intro F hFmem
    have hF : CAT_1.isFunctor A B F := (CAT_2.def2 hB).mp hFmem
    have hid_mem : TARSKI.pair (TARSKI.pair F F) (idTrans A B F) ∈ NatTrans A B :=
      (mem_NatTrans_iff hB).mpr ⟨F, F, idTrans A B F, hF, hF,
        idTrans_isNaturalTransformation hA hB hF, rfl, isNaturallyTransformableTo_refl hA hB hF⟩
    have hid_hom : TARSKI.pair (TARSKI.pair F F) (idTrans A B F) ∈ CAT_1.Hom C F F :=
      CAT_1.mem_Hom.mpr ⟨hid_mem,
        by rw [Functors_dom hA hB hid_mem]; simp only [XTUPLE_0.fst_pair],
        by rw [Functors_cod hA hB hid_mem]; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩
    exact hom_ne_of_mem hid_hom
  · intro F hFmem
    have hF : CAT_1.isFunctor A B F := (CAT_2.def2 hB).mp hFmem
    have hid_mem : TARSKI.pair (TARSKI.pair F F) (idTrans A B F) ∈ NatTrans A B :=
      (mem_NatTrans_iff hB).mpr ⟨F, F, idTrans A B F, hF, hF,
        idTrans_isNaturalTransformation hA hB hF, rfl, isNaturallyTransformableTo_refl hA hB hF⟩
    have hid_hom : CAT_1.isMorphismOf C F F (TARSKI.pair (TARSKI.pair F F) (idTrans A B F)) :=
      CAT_1.mem_Hom.mpr ⟨hid_mem,
        by rw [Functors_dom hA hB hid_mem]; simp only [XTUPLE_0.fst_pair],
        by rw [Functors_cod hA hB hid_mem]; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩
    refine ⟨TARSKI.pair (TARSKI.pair F F) (idTrans A B F), hid_hom, fun G _ => ⟨fun g hg => ?_, fun f hf => ?_⟩⟩
    · have ⟨hgM, hgd, hgc⟩ := CAT_1.mem_Hom.mp hg
      rcases (mem_NatTrans_iff hB).mp hgM with ⟨G1, G2, t, hG1, hG2, ht, rfl, _⟩
      have h1 : G1 = F := by rw [Functors_dom hA hB hgM] at hgd; simp only [XTUPLE_0.fst_pair] at hgd; exact hgd
      have h2 : G2 = G := by rw [Functors_cod hA hB hgM] at hgc; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hgc; exact hgc
      subst G1; subst G2
      rw [Functors_comp_eq hA hB hid_mem hgM, (th24 hB hF hG2 ht).2]
    · have ⟨hfM, hfd, hfc⟩ := CAT_1.mem_Hom.mp hf
      rcases (mem_NatTrans_iff hB).mp hfM with ⟨G1, G2, t, hG1, hG2, ht, rfl, _⟩
      have h1 : G1 = G := by rw [Functors_dom hA hB hfM] at hfd; simp only [XTUPLE_0.fst_pair] at hfd; exact hfd
      have h2 : G2 = F := by rw [Functors_cod hA hB hfM] at hfc; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hfc; exact hfc
      subst G1; subst G2
      rw [Functors_comp_eq hA hB hfM hid_mem, (th24 hB hG1 hF ht).1]

theorem Functors_idM {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A)
    (hB : CAT_1.isCategory B) {F : TarskiSet.{u}} (hF : CAT_1.isFunctor A B F) :
    CAT_1.idM (Functors A B hA hB) F = TARSKI.pair (TARSKI.pair F F) (idTrans A B F) := by
  have hCat := Functors_isCategory hA hB
  have hFmem : F ∈ (Functors A B hA hB).carrier := (CAT_2.def2 hB).mpr hF
  have hid_mem : TARSKI.pair (TARSKI.pair F F) (idTrans A B F) ∈ NatTrans A B :=
    (mem_NatTrans_iff hB).mpr ⟨F, F, idTrans A B F, hF, hF,
      idTrans_isNaturalTransformation hA hB hF, rfl, isNaturallyTransformableTo_refl hA hB hF⟩
  have hid_hom : CAT_1.isMorphismOf (Functors A B hA hB) F F
      (TARSKI.pair (TARSKI.pair F F) (idTrans A B F)) :=
    CAT_1.mem_Hom.mpr ⟨hid_mem,
      by rw [Functors_dom hA hB hid_mem]; simp only [XTUPLE_0.fst_pair],
      by rw [Functors_cod hA hB hid_mem]; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩
  have hidC := CAT_1.th27 hCat hFmem
  have ⟨hM, hdd, hcc⟩ := CAT_1.mem_Hom.mp hidC
  rcases (mem_NatTrans_iff hB).mp hM with ⟨G1, G2, t, hG1, hG2, ht, heq, _⟩
  have h1 : G1 = F := by rw [heq, Functors_dom hA hB (heq ▸ hM)] at hdd; simp only [XTUPLE_0.fst_pair] at hdd; exact hdd
  have h2 : G2 = F := by rw [heq, Functors_cod hA hB (heq ▸ hM)] at hcc; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hcc; exact hcc
  subst G1; subst G2
  have hL : CAT_1.comp (Functors A B hA hB) (CAT_1.idM (Functors A B hA hB) F)
      (TARSKI.pair (TARSKI.pair F F) (idTrans A B F)) =
      TARSKI.pair (TARSKI.pair F F) (idTrans A B F) :=
    CAT_1.th28 hCat hFmem hid_hom
  have hR : CAT_1.comp (Functors A B hA hB) (CAT_1.idM (Functors A B hA hB) F)
      (TARSKI.pair (TARSKI.pair F F) (idTrans A B F)) =
      CAT_1.idM (Functors A B hA hB) F := by
    rw [heq, Functors_comp_eq hA hB hid_mem (heq ▸ hM), (th24 hB hF hF ht).2]
  exact hR.symm.trans hL

/-- Mizar NATTRA_1:33: for f = [[F, F1], t] in Functors(A, B), dom f = F and cod f = F1. -/
theorem th33 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F F1 t f : TarskiSet.{u}}
    (hf : f ∈ (Functors A B hA hB).carrier') (heq : f = TARSKI.pair (TARSKI.pair F F1) t) :
    CAT_1.dom (Functors A B hA hB) f = F ∧ CAT_1.cod (Functors A B hA hB) f = F1 := by
  rw [Functors_dom hA hB hf, Functors_cod hA hB hf, heq]
  simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, and_self]

/-- Mizar NATTRA_1:34: every morphism f : a → b in Functors(A, B) has the form [[F, F1], t]. -/
theorem th34 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {a b f : TarskiSet.{u}} (hf : CAT_1.isMorphismOf (Functors A B hA hB) a b f) :
    ∃ F F1 t, CAT_1.isFunctor A B F ∧ CAT_1.isFunctor A B F1 ∧
      isNaturalTransformation A B F F1 t ∧ a = F ∧ b = F1 ∧
      f = TARSKI.pair (TARSKI.pair F F1) t := by
  have ⟨hfM, hfd, hfc⟩ := CAT_1.mem_Hom.mp hf
  rcases (mem_NatTrans_iff hB).mp hfM with ⟨F, F1, t, hF, hF1, ht, rfl, _⟩
  have ⟨h1, h2⟩ := th33 hA hB hfM rfl
  exact ⟨F, F1, t, hF, hF1, ht, hfd.symm.trans h1, hfc.symm.trans h2, rfl⟩

/-- Mizar NATTRA_1:35: [g, f] ∈ dom Comp(Functors(A, B)) ↔ F1 = F2. -/
theorem th35 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F F1 F2 F3 t t' f g : TarskiSet.{u}}
    (hf : f ∈ (Functors A B hA hB).carrier') (hg : g ∈ (Functors A B hA hB).carrier')
    (hfeq : f = TARSKI.pair (TARSKI.pair F F1) t)
    (hgeq : g = TARSKI.pair (TARSKI.pair F2 F3) t') :
    TARSKI.pair g f ∈ RELAT_1.dom (Functors A B hA hB).Comp ↔ F1 = F2 := by
  rw [Functors_comp_dom_iff hA hB hf hg, (th33 hA hB hg hgeq).1, (th33 hA hB hf hfeq).2]
  exact eq_comm

/-- Mizar NATTRA_1:36: g (*) f = [[F, F2], t1 * t] in Functors(A, B). -/
theorem th36 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    {F F1 F2 t t1 f g : TarskiSet.{u}}
    (hf : f ∈ (Functors A B hA hB).carrier') (hg : g ∈ (Functors A B hA hB).carrier')
    (hfeq : f = TARSKI.pair (TARSKI.pair F F1) t)
    (hgeq : g = TARSKI.pair (TARSKI.pair F1 F2) t1) :
    CAT_1.comp (Functors A B hA hB) g f =
      TARSKI.pair (TARSKI.pair F F2) (compTrans A B t1 t) := by
  subst hfeq; subst hgeq
  exact Functors_comp_eq hA hB hf hg

-- ============================================================================
-- Discrete Categories and IdCat(C) (Def18..Def19, Th37..Th48)
-- ============================================================================

/-- Mizar NATTRA_1:def 18: a category C is discrete. -/
def isDiscrete (C : CAT_1.CatStr.{u}) : Prop :=
  ∀ f, f ∈ C.carrier' → ∃ a, a ∈ C.carrier ∧ f = CAT_1.idM C a

/-- Mizar NATTRA_1:37: in a discrete category A, Hom(a, a) = {id a}. -/
theorem th37 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hd : isDiscrete A)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    CAT_1.Hom A a a = TARSKI.singleton (CAT_1.idM A a) := by
  apply TARSKI.extensionality
  intro f
  rw [TARSKI.def1]
  constructor
  · intro hf
    have ⟨hfM, hfd, _⟩ := CAT_1.mem_Hom.mp hf
    rcases hd f hfM with ⟨b, hb, rfl⟩
    have hbd : b = a := (CAT_1.mem_Hom.mp (CAT_1.th27 hA hb)).2.1.symm.trans hfd
    rw [hbd]
  · rintro rfl
    exact CAT_1.th27 hA ha

/-- Mizar NATTRA_1:38: A is discrete ↔ (∀ a, Hom(a,a) is finite of card 1) ∧ (∀ a ≠ b, Hom(a,b) = ∅). -/
theorem th38 {A : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) :
    isDiscrete A ↔
      (∀ a, a ∈ A.carrier → FINSET_1.isFinite (CAT_1.Hom A a a) ∧
        CARD_1.card (CAT_1.Hom A a a) = CARD_1.num1) ∧
      (∀ a b, a ∈ A.carrier → b ∈ A.carrier → a ≠ b → CAT_1.Hom A a b = (∅ : TarskiSet.{u})) := by
  constructor
  · intro hd
    refine ⟨fun a ha => ?_, fun a b ha hb hne => ?_⟩
    · rw [th37 hA hd ha]
      exact ⟨FINSET_1.singleton_isFinite _, CARD_1.th30 _⟩
    · apply TARSKI.extensionality
      intro f
      constructor
      · intro hf
        have ⟨hfM, hfd, hfc⟩ := CAT_1.mem_Hom.mp hf
        rcases hd f hfM with ⟨c, hc, rfl⟩
        have ⟨_, hcd, hcc⟩ := CAT_1.mem_Hom.mp (CAT_1.th27 hA hc)
        exact False.elim (hne ((hfd.symm.trans hcd).trans (hcc.symm.trans hfc)))
      · intro hf; exact False.elim ((XBOOLE_0.empty_iff f).mp hf)
  · rintro ⟨h1, h2⟩ f hfM
    have ha : CAT_1.dom A f ∈ A.carrier := CAT_1.dom_mem hA.1 hfM
    have hb : CAT_1.cod A f ∈ A.carrier := CAT_1.cod_mem hA.1 hfM
    have hab : CAT_1.dom A f = CAT_1.cod A f :=
      Classical.byContradiction fun hne => by
      have hf_hom : f ∈ CAT_1.Hom A (CAT_1.dom A f) (CAT_1.cod A f) :=
        CAT_1.mem_Hom.mpr ⟨hfM, rfl, rfl⟩
      exact (XBOOLE_0.empty_iff f).mp (h2 _ _ ha hb hne ▸ hf_hom)
    have ⟨_, hcard⟩ := h1 (CAT_1.dom A f) ha
    rcases (CARD_2.th42 _).mp hcard with ⟨x, hx⟩
    have hf_hom : f ∈ CAT_1.Hom A (CAT_1.dom A f) (CAT_1.dom A f) :=
      CAT_1.mem_Hom.mpr ⟨hfM, rfl, hab.symm⟩
    have hid_hom : CAT_1.idM A (CAT_1.dom A f) ∈ CAT_1.Hom A (CAT_1.dom A f) (CAT_1.dom A f) :=
      CAT_1.th27 hA ha
    rw [hx, TARSKI.def1] at hf_hom hid_hom
    exact ⟨CAT_1.dom A f, ha, hf_hom.trans hid_hom.symm⟩

/-- Mizar NATTRA_1:39: 1Cat(o, m) is discrete. -/
theorem th39 (o m : TarskiSet.{u}) : isDiscrete (CAT_1.oneCat o m) := by
  intro f hf
  have h1C := CAT_1.oneCat_isCategory o m
  have ho : o ∈ (CAT_1.oneCat o m).carrier := (TARSKI.def1 o o).mpr rfl
  have hid_mem : CAT_1.idM (CAT_1.oneCat o m) o ∈ (CAT_1.oneCat o m).carrier' :=
    (CAT_1.mem_Hom.mp (CAT_1.th27 h1C ho)).1
  exact ⟨o, ho, th4 hf hid_mem⟩

/-- Mizar NATTRA_1 registration 1: existence of a discrete category. -/
theorem discrete_category_exists : ∃ C : CAT_1.CatStr.{u}, CAT_1.isCategory C ∧ isDiscrete C :=
  ⟨CAT_1.oneCat (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}), CAT_1.oneCat_isCategory _ _, th39 _ _⟩

/-- Mizar NATTRA_1:40: any subcategory of a discrete category is discrete. -/
theorem th40 {A C : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hd : isDiscrete A)
    (hsub : CAT_2.isSubcategory C A) : isDiscrete C := by
  intro f hf
  have hfA : f ∈ A.carrier' := CAT_2.th7 hsub f hf
  rcases hd f hfA with ⟨a, ha, rfl⟩
  have hdomA : CAT_1.dom A (CAT_1.idM A a) = a := (CAT_1.mem_Hom.mp (CAT_1.th27 hA ha)).2.1
  have haC : a ∈ C.carrier := by
    rw [← hdomA, ← (CAT_2.th9 hsub hf).1]
    exact CAT_1.dom_mem hsub.1.1 hf
  exact ⟨a, haC, (hsub.2.2.2.2 a haC).symm⟩

/-- Mizar NATTRA_1:41: the product of two discrete categories is discrete. -/
theorem th41 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hdA : isDiscrete A) (hdB : isDiscrete B) :
    isDiscrete (CAT_2.prodCat hA hB) := by
  intro f hf
  rcases mem_prod_elim hf with ⟨f1, f2, hf1, hf2, rfl⟩
  rcases hdA f1 hf1 with ⟨a, ha, rfl⟩
  rcases hdB f2 hf2 with ⟨b, hb, rfl⟩
  refine ⟨TARSKI.pair a b, (ZFMISC_1.th87).mpr ⟨ha, hb⟩, ?_⟩
  exact (CAT_2.th31 hA hB ha hb).symm

/-- Mizar NATTRA_1:42: for discrete A, if F1 is_transformable_to F2 (B → A), then F1 = F2. -/
theorem th42 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hdA : isDiscrete A) {F1 F2 : TarskiSet.{u}}
    (hF1 : CAT_1.isFunctor B A F1) (hF2 : CAT_1.isFunctor B A F2)
    (htr : isTransformableTo B A F1 F2) : F1 = F2 := by
  have hobj : ∀ b, b ∈ B.carrier → CAT_1.objApply B A F1 b = CAT_1.objApply B A F2 b := by
    intro b hb
    rcases CAT_1.isMorphismOf_exists (htr b hb) with ⟨g, hg⟩
    have ⟨hgM, hgd, hgc⟩ := CAT_1.mem_Hom.mp hg
    rcases hdA g hgM with ⟨c, hc, rfl⟩
    have ⟨_, hcd, hcc⟩ := CAT_1.mem_Hom.mp (CAT_1.th27 hA hc)
    exact (hgd.symm.trans hcd).trans (hcc.symm.trans hgc)
  apply th12 hB hA hF1 hF2
  intro a b ha hb f hf
  have h1 := CAT_1.th81 hB hA hF1 hf
  have h2 := CAT_1.th81 hB hA hF2 hf
  have ⟨h1M, h1d, _⟩ := CAT_1.mem_Hom.mp h1
  have ⟨h2M, h2d, _⟩ := CAT_1.mem_Hom.mp h2
  rcases hdA _ h1M with ⟨c1, hc1, h1eq⟩
  rcases hdA _ h2M with ⟨c2, hc2, h2eq⟩
  have hc1a : c1 = CAT_1.objApply B A F1 a := by
    have := (CAT_1.mem_Hom.mp (CAT_1.th27 hA hc1)).2.1
    rw [← h1eq, h1d] at this; exact this.symm
  have hc2a : c2 = CAT_1.objApply B A F2 a := by
    have := (CAT_1.mem_Hom.mp (CAT_1.th27 hA hc2)).2.1
    rw [← h2eq, h2d] at this; exact this.symm
  rw [h1eq, h2eq, hc1a, hc2a, hobj a ha]

/-- Mizar NATTRA_1:43: for discrete A, every transformation t : F ⇒ F (B → A) equals id F. -/
theorem th43 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hdA : isDiscrete A)
    {F t : TarskiSet.{u}} (hF : CAT_1.isFunctor B A F)
    (ht : isTransformation B A F F t) : t = idTrans B A F := by
  apply th19 hA ht (idTrans_spec hA hF).1
  intro b hb
  rw [th20 hA hF hb]
  have hmem := ht.2 b hb
  unfold CAT_1.isMorphismOf at hmem
  rw [th37 hA hdA (CAT_1.objApply_mem hA hF hb), TARSKI.def1] at hmem
  exact hmem

/-- Mizar NATTRA_1:44: if A is discrete, then Functors(B, A) is discrete. -/
theorem th44 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B)
    (hdA : isDiscrete A) : isDiscrete (Functors B A hB hA) := by
  intro f hf
  rcases (mem_NatTrans_iff hA).mp hf with ⟨F1, F2, t, hF1, hF2, ht, rfl, hnt⟩
  have hEq : F1 = F2 := th42 hA hB hdA hF1 hF2 hnt.1
  subst hEq
  have htEq : t = idTrans B A F1 := th43 hA hdA hF1 ht.1
  subst htEq
  exact ⟨F1, (CAT_2.def2 hA).mpr hF1, (Functors_idM hB hA hF1).symm⟩

/-- Carrier of morphisms of IdCat(C): {id a | a ∈ carrier C}. -/
noncomputable def idMorphs (C : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation C.carrier' (fun f => ∃ a, a ∈ C.carrier ∧ f = CAT_1.idM C a))

theorem mem_idMorphs_iff {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f : TarskiSet.{u}} :
    f ∈ idMorphs C ↔ ∃ a, a ∈ C.carrier ∧ f = CAT_1.idM C a := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation C.carrier'
    (fun f => ∃ a, a ∈ C.carrier ∧ f = CAT_1.idM C a)) f
  change f ∈ Classical.choose _ ↔ _
  rw [hsp]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).1, a, ha, rfl⟩

private theorem idMorphs_sub {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    idMorphs C ⊆ C.carrier' := by
  intro f hf
  rcases (mem_idMorphs_iff hC).mp hf with ⟨a, ha, rfl⟩
  exact (CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).1

private theorem idMorphs_ne_empty {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    idMorphs C ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hC.1 with ⟨a, ha⟩
  intro he
  exact (XBOOLE_0.empty_iff _).mp (he ▸ (mem_idMorphs_iff hC).mpr ⟨a, ha, rfl⟩)

theorem idCat_source_isFn {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict C.Source (idMorphs C)) (idMorphs C) C.carrier := by
  have hfn := FUNCT_1.restrict_isFunction (X := idMorphs C) C.source_fun.1.1
  have hdom : RELAT_1.dom (RELAT_1.restrict C.Source (idMorphs C)) = idMorphs C := by
    rw [RELAT_1.th61, FUNCT_2.functionOf_dom_eq C.source_fun hC.1, XBOOLE_0.inter_comm, XBOOLE_1.th28 (idMorphs_sub hC)]
  have hrel : RELSET_1.isRelationOf (RELAT_1.restrict C.Source (idMorphs C)) (idMorphs C) C.carrier := by
    intro z hz
    rcases mem_restrict_pair C.source_fun.1.1.1 hz with ⟨x, y, rfl, hx, hxy⟩
    exact (ZFMISC_1.th87).mpr ⟨hx, ((ZFMISC_1.th87).mp (C.source_fun.1.2 _ hxy)).2⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hE => False.elim (hC.1 hE)⟩

theorem idCat_target_isFn {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict C.Target (idMorphs C)) (idMorphs C) C.carrier := by
  have hfn := FUNCT_1.restrict_isFunction (X := idMorphs C) C.target_fun.1.1
  have hdom : RELAT_1.dom (RELAT_1.restrict C.Target (idMorphs C)) = idMorphs C := by
    rw [RELAT_1.th61, FUNCT_2.functionOf_dom_eq C.target_fun hC.1, XBOOLE_0.inter_comm, XBOOLE_1.th28 (idMorphs_sub hC)]
  have hrel : RELSET_1.isRelationOf (RELAT_1.restrict C.Target (idMorphs C)) (idMorphs C) C.carrier := by
    intro z hz
    rcases mem_restrict_pair C.target_fun.1.1.1 hz with ⟨x, y, rfl, hx, hxy⟩
    exact (ZFMISC_1.th87).mpr ⟨hx, ((ZFMISC_1.th87).mp (C.target_fun.1.2 _ hxy)).2⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hE => False.elim (hC.1 hE)⟩

theorem idCat_comp_isPF {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    PARTFUN1.isPartFunc (REALSET1.restrictBinOp C.Comp (idMorphs C))
      (ZFMISC_1.product (idMorphs C) (idMorphs C)) (idMorphs C) := by
  refine ⟨REALSET1.restrictBinOp_isFunction C.hComp.1 (idMorphs C), fun z hz => ?_⟩
  rw [REALSET1.def2] at hz
  rcases mem_restrict_pair C.hComp.1.1 hz with ⟨p, y, rfl, hp, hpy⟩
  rcases mem_prod_elim hp with ⟨g, f, hg, hf, rfl⟩
  rcases (mem_idMorphs_iff hC).mp hf with ⟨a, ha, rfl⟩
  rcases (mem_idMorphs_iff hC).mp hg with ⟨b, hb, rfl⟩
  have hdom : TARSKI.pair (CAT_1.idM C b) (CAT_1.idM C a) ∈ RELAT_1.dom C.Comp :=
    RELAT_1.pair_mem_dom hpy
  have hba : b = a := by
    have h1 := (CAT_1.th15 hC (idMorphs_sub hC _ hf) (idMorphs_sub hC _ hg)).mpr hdom
    rw [(CAT_1.mem_Hom.mp (CAT_1.th27 hC hb)).2.1, (CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).2.2] at h1
    exact h1
  subst hba
  have hy : y = CAT_1.idM C b := by
    have hpair := th5 hC hb
    exact C.hComp.1.2 _ y _ hpy hpair
  exact (ZFMISC_1.th87).mpr ⟨hp, hy ▸ (mem_idMorphs_iff hC).mpr ⟨b, hb, rfl⟩⟩

/-- Mizar NATTRA_1:def 19: IdCat(C), the discrete identity subcategory of C. -/
noncomputable def IdCat (C : CAT_1.CatStr.{u}) (hC : CAT_1.isCategory C) : CAT_1.CatStr.{u} where
  carrier := C.carrier
  carrier' := idMorphs C
  Source := RELAT_1.restrict C.Source (idMorphs C)
  Target := RELAT_1.restrict C.Target (idMorphs C)
  Comp := REALSET1.restrictBinOp C.Comp (idMorphs C)
  source_fun := idCat_source_isFn hC
  target_fun := idCat_target_isFn hC
  hComp := idCat_comp_isPF hC

theorem IdCat_isSubcategory {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    CAT_2.isSubcategory (IdCat C hC) C :=
  th9 hC hC.1 (fun _ h => h) (idMorphs_ne_empty hC) (idMorphs_sub hC)
    (fun o ho => (mem_idMorphs_iff hC).mpr ⟨o, ho, rfl⟩)
    (idCat_source_isFn hC) rfl (idCat_target_isFn hC) rfl (idCat_comp_isPF hC) rfl

theorem IdCat_isDiscrete {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    isDiscrete (IdCat C hC) := by
  have hsub := IdCat_isSubcategory hC
  intro f hf
  rcases (mem_idMorphs_iff hC).mp hf with ⟨a, ha, rfl⟩
  exact ⟨a, ha, (hsub.2.2.2.2 a ha).symm⟩

/-- Mizar NATTRA_1 registration 2: every category has a strict discrete subcategory. -/
theorem discrete_subcategory_exists {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ∃ E : CAT_1.CatStr.{u}, CAT_2.isSubcategory E C ∧ isDiscrete E :=
  ⟨IdCat C hC, IdCat_isSubcategory hC, IdCat_isDiscrete hC⟩

/-- Mizar NATTRA_1:45: if C is discrete, then IdCat(C) = C. -/
theorem th45 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hd : isDiscrete C) :
    IdCat C hC = C := by
  apply th10 hC (IdCat_isSubcategory hC) rfl
  apply TARSKI.extensionality
  intro f
  constructor
  · exact idMorphs_sub hC f
  · intro hf; exact (mem_idMorphs_iff hC).mpr (hd f hf)

/-- Mizar NATTRA_1:46: IdCat(IdCat(C)) = IdCat(C). -/
theorem th46 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    IdCat (IdCat C hC) (IdCat_isSubcategory hC).1 = IdCat C hC :=
  th45 (IdCat_isSubcategory hC).1 (IdCat_isDiscrete hC)

/-- Mizar NATTRA_1:47: IdCat(1Cat(o, m)) = 1Cat(o, m). -/
theorem th47 (o m : TarskiSet.{u}) :
    IdCat (CAT_1.oneCat o m) (CAT_1.oneCat_isCategory o m) = CAT_1.oneCat o m :=
  th45 (CAT_1.oneCat_isCategory o m) (th39 o m)

/-- Mizar NATTRA_1:48: IdCat([:A, B:]) = [:IdCat(A), IdCat(B):]. -/
theorem th48 {A B : CAT_1.CatStr.{u}} (hA : CAT_1.isCategory A) (hB : CAT_1.isCategory B) :
    IdCat (CAT_2.prodCat hA hB) (CAT_2.prodCat_isCategory hA hB) =
      CAT_2.prodCat (IdCat_isSubcategory hA).1 (IdCat_isSubcategory hB).1 := by
  have hAB := CAT_2.prodCat_isCategory hA hB
  have hIA := IdCat_isSubcategory hA
  have hIB := IdCat_isSubcategory hB
  have hIAcat := hIA.1
  have hIBcat := hIB.1
  have hM : idMorphs (CAT_2.prodCat hA hB) = ZFMISC_1.product (idMorphs A) (idMorphs B) := by
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      rcases (mem_idMorphs_iff hAB).mp hz with ⟨p, hp, rfl⟩
      rcases mem_prod_elim hp with ⟨a, b, ha, hb, rfl⟩
      rw [CAT_2.th31 hA hB ha hb]
      exact (ZFMISC_1.th87).mpr ⟨(mem_idMorphs_iff hA).mpr ⟨a, ha, rfl⟩, (mem_idMorphs_iff hB).mpr ⟨b, hb, rfl⟩⟩
    · intro hz
      rcases mem_prod_elim hz with ⟨f, g, hf, hg, rfl⟩
      rcases (mem_idMorphs_iff hA).mp hf with ⟨a, ha, rfl⟩
      rcases (mem_idMorphs_iff hB).mp hg with ⟨b, hb, rfl⟩
      exact (mem_idMorphs_iff hAB).mpr ⟨TARSKI.pair a b, (ZFMISC_1.th87).mpr ⟨ha, hb⟩,
        (CAT_2.th31 hA hB ha hb).symm⟩
  have hS : (IdCat (CAT_2.prodCat hA hB) hAB).Source =
      (CAT_2.prodCat hIAcat hIBcat).Source := by
    change RELAT_1.restrict (FUNCT_3.productFunc A.Source B.Source) (idMorphs (CAT_2.prodCat hA hB)) =
      FUNCT_3.productFunc (RELAT_1.restrict A.Source (idMorphs A)) (RELAT_1.restrict B.Source (idMorphs B))
    rw [hM]
    exact th1 hA.1 hB.1 (idMorphs_sub hA) (idMorphs_sub hB) A.source_fun B.source_fun
  have hT : (IdCat (CAT_2.prodCat hA hB) hAB).Target =
      (CAT_2.prodCat hIAcat hIBcat).Target := by
    change RELAT_1.restrict (FUNCT_3.productFunc A.Target B.Target) (idMorphs (CAT_2.prodCat hA hB)) =
      FUNCT_3.productFunc (RELAT_1.restrict A.Target (idMorphs A)) (RELAT_1.restrict B.Target (idMorphs B))
    rw [hM]
    exact th1 hA.1 hB.1 (idMorphs_sub hA) (idMorphs_sub hB) A.target_fun B.target_fun
  have hComp : (IdCat (CAT_2.prodCat hA hB) hAB).Comp =
      (CAT_2.prodCat hIAcat hIBcat).Comp := by
    change REALSET1.restrictBinOp (FUNCT_4.productPair A.Comp B.Comp) (idMorphs (CAT_2.prodCat hA hB)) =
      FUNCT_4.productPair (REALSET1.restrictBinOp A.Comp (idMorphs A))
        (REALSET1.restrictBinOp B.Comp (idMorphs B))
    rw [hM]
    exact (th2 A.hComp B.hComp (idCat_comp_isPF hA) (idCat_comp_isPF hB) rfl rfl).symm
  have hO : (IdCat (CAT_2.prodCat hA hB) hAB).carrier =
      (CAT_2.prodCat hIAcat hIBcat).carrier := rfl
  have hM' : (IdCat (CAT_2.prodCat hA hB) hAB).carrier' =
      (CAT_2.prodCat hIAcat hIBcat).carrier' := hM
  exact catStr_eq hO hM' hS hT hComp

end NATTRA_1

end
