module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.CAT_1
public import MizarCCL.OPPCAT_1

/-!
# CAT_3 — Products and Coproducts in Categories

Lean 4 translation of vendor/mml/cat_3.miz (index 197 of 368).

Translates both schemes (sch_LambdaIdx, sch_FuncIdxcorrectness), all 18
definitions (doms, cods, famOpp, oppFam, famCompR, famCompL, famComp,
isRetraction, isCoretraction, functorMor, termMor, initMor,
isProjectionsFamily, isProductWrt, isProduct2, isInjectionsFamily,
isCoproductWrt, isCoproduct2), and all 86 theorems (th1–th86, 0 canceled).
-/

@[expose] public section

namespace CAT_3

open TarskiSet
open scoped XBOOLE_0

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem func_dom {I A F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I A) (hA : A ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom F = I :=
  FUNCT_2.functionOf_dom_eq hF hA

private theorem func_ext {I A F1 F2 : TarskiSet.{u}}
    (h1 : FUNCT_2.isFunctionOf F1 I A) (h2 : FUNCT_2.isFunctionOf F2 I A)
    (hA : A ≠ (∅ : TarskiSet.{u}))
    (heq : ∀ x, x ∈ I → FUNCT_1.apply F1 x = FUNCT_1.apply F2 x) : F1 = F2 := by
  have hd1 := func_dom h1 hA
  have hd2 := func_dom h2 hA
  exact FUNCT_1.th2 h1.1.1 h2.1.1 (hd1.trans hd2.symm) (fun x hx => heq x (hd1 ▸ hx))

theorem func_apply_mem {I A F x : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I A) (hA : A ≠ (∅ : TarskiSet.{u})) (hx : x ∈ I) :
    FUNCT_1.apply F x ∈ A := by
  have hd := func_dom hF hA
  exact FUNCT_2.functionOf_rng_sub hF _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨x, hd ▸ hx, rfl⟩)

theorem mk_func {I A : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u}))
    (f : TarskiSet.{u} → TarskiSet.{u}) (hf : ∀ x, x ∈ I → f x ∈ A) :
    ∃ F, FUNCT_2.isFunctionOf F I A ∧ ∀ x, x ∈ I → FUNCT_1.apply F x = f x := by
  rcases FUNCT_1.sch_Lambda I f with ⟨F, hFfn, hFdom, hFval⟩
  have hrel : RELSET_1.isRelationOf F I A := by
    intro z hz
    rcases hFfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ I := hFdom ▸ RELAT_1.pair_mem_dom hz
    have hpair : TARSKI.pair x (FUNCT_1.apply F x) ∈ F :=
      (@FUNCT_1.def2 F x).1 (hFdom.symm ▸ hx)
    have hy : y = f x := (hFfn.2 x y (FUNCT_1.apply F x) hz hpair).trans (hFval x hx)
    exact (ZFMISC_1.th87).mpr ⟨hx, hy ▸ hf x hx⟩
  have hFq : FUNCT_2.isQuasiTotal F I A :=
    ⟨fun _ => hFdom, fun hAe => False.elim (_hA hAe)⟩
  refine ⟨F, ⟨⟨hFfn, hrel⟩, hFq⟩, hFval⟩

private theorem mapsTo_isFunctionOf {I A a : TarskiSet.{u}} (ha : a ∈ A) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo I a) I A := by
  have hfn := FUNCOP_1.mapsTo_isFunction I a
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo I a) = I := (FUNCOP_1.th13 I a).1
  have hrel : RELSET_1.isRelationOf (FUNCOP_1.mapsTo I a) I A := by
    intro z hz
    rcases hfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ I := hdom ▸ RELAT_1.pair_mem_dom hz
    have hpair : TARSKI.pair x (FUNCT_1.apply (FUNCOP_1.mapsTo I a) x) ∈ FUNCOP_1.mapsTo I a :=
      (@FUNCT_1.def2 (FUNCOP_1.mapsTo I a) x).1 (hdom.symm ▸ hx)
    have hy : y = a := (hfn.2 x y _ hz hpair).trans (FUNCOP_1.th7 hx)
    exact (ZFMISC_1.th87).mpr ⟨hx, hy ▸ ha⟩
  have hFq : FUNCT_2.isQuasiTotal (FUNCOP_1.mapsTo I a) I A :=
    ⟨fun _ => hdom, fun hAe => False.elim ((XBOOLE_0.empty_iff a).mp (hAe ▸ ha))⟩
  exact ⟨⟨hfn, hrel⟩, hFq⟩

private theorem pairMapsTo_isFn {A p1 p2 : TarskiSet.{u}} (x1 x2 : TarskiSet.{u})
    (hp1 : p1 ∈ A) (hp2 : p2 ∈ A) :
    FUNCT_2.isFunctionOf (FUNCT_4.pairMapsTo x1 x2 p1 p2) (TARSKI.upair x1 x2) A :=
  @FUNCT_4.pairMapsTo_isFunctionOf A x1 x2 p1 p2 hp1 hp2

private theorem oppComp {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdom : CAT_1.dom C f = CAT_1.cod C g) :
    CAT_1.comp (OPPCAT_1.oppCat C) g f = CAT_1.comp C f g := by
  have hdomO : CAT_1.dom (OPPCAT_1.oppCat C) g = CAT_1.cod (OPPCAT_1.oppCat C) f := by
    rw [OPPCAT_1.oppCat_dom hC hg, OPPCAT_1.oppCat_cod hC hf]; exact hdom.symm
  exact OPPCAT_1.oppCat_comp_eq hC hf hg hdomO

private theorem oppIdM {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a : TarskiSet.{u}}
    (ha : a ∈ C.carrier) : CAT_1.idM C a = CAT_1.idM (OPPCAT_1.oppCat C) a :=
  OPPCAT_1.th20 hC ha

theorem cat_obj_ne {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    C.carrier ≠ (∅ : TarskiSet.{u}) := hC.1

theorem cat_mor_ne {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    C.carrier' ≠ (∅ : TarskiSet.{u}) := hC.2.1

theorem dom_mem {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') : CAT_1.dom C f ∈ C.carrier :=
  CAT_1.dom_mem hC.1 hf

theorem cod_mem {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') : CAT_1.cod C f ∈ C.carrier :=
  CAT_1.cod_mem hC.1 hf

private theorem comp_mem {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {g f : TarskiSet.{u}} (hg : g ∈ C.carrier') (hf : f ∈ C.carrier')
    (hdom : CAT_1.dom C g = CAT_1.cod C f) : CAT_1.comp C g f ∈ C.carrier' :=
  (CAT_1.mem_Hom.mp (CAT_1.th23 hC (CAT_1.mem_Hom.mpr ⟨hf, rfl, rfl⟩)
    (CAT_1.mem_Hom.mpr ⟨hg, hdom, rfl⟩))).1

private theorem idM_mem {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) : CAT_1.idM C a ∈ C.carrier' :=
  (CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).1

private theorem idM_dom {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) : CAT_1.dom C (CAT_1.idM C a) = a :=
  (CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).2.1

private theorem idM_cod {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) : CAT_1.cod C (CAT_1.idM C a) = a :=
  (CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).2.2

private theorem hom_nonempty_of_mem {C : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (hf : f ∈ CAT_1.Hom C a b) : CAT_1.Hom C a b ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff f).mp (h ▸ hf)

-- ============================================================================
-- Section 1: Indexed Families & Schemes (sch_LambdaIdx, Th1–Th3, Def1–Def7, Th4–Th21)
-- ============================================================================

/-- Mizar CAT_3:sch 1 (LambdaIdx). -/
theorem sch_LambdaIdx {I A : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u}) (hF : ∀ x, x ∈ I → F x ∈ A) :
    ∃ G, FUNCT_2.isFunctionOf G I A ∧ ∀ x, x ∈ I → FUNCT_1.apply G x = F x :=
  mk_func hA F hF

/-- Mizar CAT_3:1: two functions I → A agreeing on all x ∈ I are equal. -/
theorem th1 {I A F1 F2 : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u}))
    (h1 : FUNCT_2.isFunctionOf F1 I A) (h2 : FUNCT_2.isFunctionOf F2 I A)
    (heq : ∀ x, x ∈ I → FUNCT_1.apply F1 x = FUNCT_1.apply F2 x) : F1 = F2 :=
  func_ext h1 h2 hA heq

/-- Mizar CAT_3:sch 2 (FuncIdxcorrectness). -/
theorem sch_FuncIdxcorrectness {I A : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u}) (hF : ∀ x, x ∈ I → F x ∈ A) :
    (∃ G, FUNCT_2.isFunctionOf G I A ∧ ∀ x, x ∈ I → FUNCT_1.apply G x = F x) ∧
    (∀ F1 F2, FUNCT_2.isFunctionOf F1 I A → FUNCT_2.isFunctionOf F2 I A →
      (∀ x, x ∈ I → FUNCT_1.apply F1 x = F x) →
      (∀ x, x ∈ I → FUNCT_1.apply F2 x = F x) → F1 = F2) :=
  ⟨sch_LambdaIdx hA F hF, fun _F1 _F2 h1 h2 ha1 ha2 =>
    th1 hA h1 h2 (fun x hx => (ha1 x hx).trans (ha2 x hx).symm)⟩

/-- Mizar CAT_3:2: for x ∈ I, (I --> a).x = a. -/
theorem th2 {I a x : TarskiSet.{u}} (hx : x ∈ I) :
    FUNCT_1.apply (FUNCOP_1.mapsTo I a) x = a :=
  FUNCOP_1.th7 hx

/-- Mizar CAT_3:3: for x1 ≠ x2, ((x1, x2) --> (y1, y2)).x1 = y1 ∧ ((x1, x2) --> (y1, y2)).x2 = y2. -/
theorem th3 {x1 x2 y1 y2 : TarskiSet.{u}} (hne : x1 ≠ x2) :
    FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 y1 y2) x1 = y1 ∧
    FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 y1 y2) x2 = y2 :=
  ⟨(FUNCT_4.th63 x1 x2 y1 y2).1 hne, (FUNCT_4.th63 x1 x2 y1 y2).2⟩

/-- Mizar CAT_3:def 1: doms F : I → Ob(C), (doms F).x = dom (F.x). -/
noncomputable def doms (C : CAT_1.CatStr.{u}) (I F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory C ∧ FUNCT_2.isFunctionOf F I C.carrier' then
    Classical.choose (mk_func h.1.1 (fun x => CAT_1.dom C (FUNCT_1.apply F x))
      (fun x hx => dom_mem h.1 (func_apply_mem h.2 h.1.2.1 hx)))
  else (∅ : TarskiSet.{u})

theorem doms_spec {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    FUNCT_2.isFunctionOf (doms C I F) I C.carrier ∧
      ∀ x, x ∈ I → FUNCT_1.apply (doms C I F) x = CAT_1.dom C (FUNCT_1.apply F x) := by
  classical
  unfold doms; rw [dite_eq_left ⟨hC, hF⟩]
  exact Classical.choose_spec (mk_func hC.1 (fun x => CAT_1.dom C (FUNCT_1.apply F x))
    (fun x hx => dom_mem hC (func_apply_mem hF hC.2.1 hx)))

/-- Mizar CAT_3:def 2: cods F : I → Ob(C), (cods F).x = cod (F.x). -/
noncomputable def cods (C : CAT_1.CatStr.{u}) (I F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory C ∧ FUNCT_2.isFunctionOf F I C.carrier' then
    Classical.choose (mk_func h.1.1 (fun x => CAT_1.cod C (FUNCT_1.apply F x))
      (fun x hx => cod_mem h.1 (func_apply_mem h.2 h.1.2.1 hx)))
  else (∅ : TarskiSet.{u})

theorem cods_spec {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    FUNCT_2.isFunctionOf (cods C I F) I C.carrier ∧
      ∀ x, x ∈ I → FUNCT_1.apply (cods C I F) x = CAT_1.cod C (FUNCT_1.apply F x) := by
  classical
  unfold cods; rw [dite_eq_left ⟨hC, hF⟩]
  exact Classical.choose_spec (mk_func hC.1 (fun x => CAT_1.cod C (FUNCT_1.apply F x))
    (fun x hx => cod_mem hC (func_apply_mem hF hC.2.1 hx)))

/-- Mizar CAT_3:4: doms (I --> f) = I --> dom f. -/
theorem th4 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    doms C I (FUNCOP_1.mapsTo I f) = FUNCOP_1.mapsTo I (CAT_1.dom C f) := by
  have hF := mapsTo_isFunctionOf (I := I) hf
  have ⟨hd, hval⟩ := doms_spec hC hF
  apply th1 hC.1 hd (mapsTo_isFunctionOf (dom_mem hC hf))
  intro x hx; rw [hval x hx, th2 hx, th2 hx]

/-- Mizar CAT_3:5: cods (I --> f) = I --> cod f. -/
theorem th5 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    cods C I (FUNCOP_1.mapsTo I f) = FUNCOP_1.mapsTo I (CAT_1.cod C f) := by
  have hF := mapsTo_isFunctionOf (I := I) hf
  have ⟨hc, hval⟩ := cods_spec hC hF
  apply th1 hC.1 hc (mapsTo_isFunctionOf (cod_mem hC hf))
  intro x hx; rw [hval x hx, th2 hx, th2 hx]

/-- Mizar CAT_3:6: doms ((x1, x2) --> (p1, p2)) = (x1, x2) --> (dom p1, dom p2). -/
theorem th6 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {x1 x2 p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier') :
    doms C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) =
      FUNCT_4.pairMapsTo x1 x2 (CAT_1.dom C p1) (CAT_1.dom C p2) := by
  have hF := pairMapsTo_isFn x1 x2 hp1 hp2
  have ⟨hd, hval⟩ := doms_spec hC hF
  have hR := pairMapsTo_isFn x1 x2 (dom_mem hC hp1) (dom_mem hC hp2)
  apply th1 hC.1 hd hR
  intro x hx
  rw [hval x hx]
  by_cases h12 : x1 = x2
  · subst h12
    have hxx : x = x1 := by rcases (TARSKI.def2 x1 x1 x).mp hx with rfl | rfl <;> rfl
    subst hxx
    rw [(FUNCT_4.th63 x x p1 p2).2, (FUNCT_4.th63 x x (CAT_1.dom C p1) (CAT_1.dom C p2)).2]
  · rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
    · rw [(th3 h12).1, (th3 h12).1]
    · rw [(th3 h12).2, (th3 h12).2]

/-- Mizar CAT_3:7: cods ((x1, x2) --> (p1, p2)) = (x1, x2) --> (cod p1, cod p2). -/
theorem th7 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {x1 x2 p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier') :
    cods C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) =
      FUNCT_4.pairMapsTo x1 x2 (CAT_1.cod C p1) (CAT_1.cod C p2) := by
  have hF := pairMapsTo_isFn x1 x2 hp1 hp2
  have ⟨hc, hval⟩ := cods_spec hC hF
  have hR := pairMapsTo_isFn x1 x2 (cod_mem hC hp1) (cod_mem hC hp2)
  apply th1 hC.1 hc hR
  intro x hx
  rw [hval x hx]
  by_cases h12 : x1 = x2
  · subst h12
    have hxx : x = x1 := by rcases (TARSKI.def2 x1 x1 x).mp hx with rfl | rfl <;> rfl
    subst hxx
    rw [(FUNCT_4.th63 x x p1 p2).2, (FUNCT_4.th63 x x (CAT_1.cod C p1) (CAT_1.cod C p2)).2]
  · rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
    · rw [(th3 h12).1, (th3 h12).1]
    · rw [(th3 h12).2, (th3 h12).2]

/-- Mizar CAT_3:def 3: F opp : I → Mor(C opp), (F opp).x = (F.x) opp. -/
noncomputable def famOpp (_C : CAT_1.CatStr.{u}) (_I F : TarskiSet.{u}) : TarskiSet.{u} := F

/-- Mizar CAT_3:def 4: opp F : I → Mor(C), (opp F).x = opp (F.x). -/
noncomputable def oppFam (_C : CAT_1.CatStr.{u}) (_I F : TarskiSet.{u}) : TarskiSet.{u} := F

theorem famOpp_spec (C : CAT_1.CatStr.{u}) (I F : TarskiSet.{u})
    (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    FUNCT_2.isFunctionOf (famOpp C I F) I (OPPCAT_1.oppCat C).carrier' ∧
      ∀ x, x ∈ I → FUNCT_1.apply (famOpp C I F) x = OPPCAT_1.morOpp C (FUNCT_1.apply F x) :=
  ⟨hF, fun _ _ => rfl⟩

theorem oppFam_spec (C : CAT_1.CatStr.{u}) (I F : TarskiSet.{u})
    (hF : FUNCT_2.isFunctionOf F I (OPPCAT_1.oppCat C).carrier') :
    FUNCT_2.isFunctionOf (oppFam C I F) I C.carrier' ∧
      ∀ x, x ∈ I → FUNCT_1.apply (oppFam C I F) x = OPPCAT_1.oppMor C (FUNCT_1.apply F x) :=
  ⟨hF, fun _ _ => rfl⟩

/-- Mizar CAT_3:8: (I --> f) opp = I --> f opp. -/
theorem th8 (C : CAT_1.CatStr.{u}) (I f : TarskiSet.{u}) :
    famOpp C I (FUNCOP_1.mapsTo I f) = FUNCOP_1.mapsTo I (OPPCAT_1.morOpp C f) := rfl

/-- Mizar CAT_3:9: ((x1, x2) --> (p1, p2)) opp = (x1, x2) --> (p1 opp, p2 opp). -/
theorem th9 (C : CAT_1.CatStr.{u}) (x1 x2 p1 p2 : TarskiSet.{u}) :
    famOpp C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) =
      FUNCT_4.pairMapsTo x1 x2 (OPPCAT_1.morOpp C p1) (OPPCAT_1.morOpp C p2) := rfl

/-- Mizar CAT_3:10: F opp opp = F. -/
theorem th10 (C : CAT_1.CatStr.{u}) (I F : TarskiSet.{u}) :
    famOpp (OPPCAT_1.oppCat C) I (famOpp C I F) = F := rfl

/-- Mizar CAT_3:11: opp (I --> f) = I --> opp f. -/
theorem th11 (C : CAT_1.CatStr.{u}) (I f : TarskiSet.{u}) :
    oppFam C I (FUNCOP_1.mapsTo I f) = FUNCOP_1.mapsTo I (OPPCAT_1.oppMor C f) := rfl

/-- Mizar CAT_3:12: opp ((x1, x2) --> (p1, p2)) = (x1, x2) --> (opp p1, opp p2). -/
theorem th12 (C : CAT_1.CatStr.{u}) (x1 x2 p1 p2 : TarskiSet.{u}) :
    oppFam C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) =
      FUNCT_4.pairMapsTo x1 x2 (OPPCAT_1.oppMor C p1) (OPPCAT_1.oppMor C p2) := rfl

/-- Mizar CAT_3:13: opp (F opp) = F. -/
theorem th13 (C : CAT_1.CatStr.{u}) (I F : TarskiSet.{u}) :
    oppFam C I (famOpp C I F) = F := rfl

private theorem doms_famOpp {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {I F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    doms (OPPCAT_1.oppCat C) I (famOpp C I F) = cods C I F := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have ⟨hdO, hvalO⟩ := doms_spec hCo (famOpp_spec C I F hF).1
  have ⟨hcC, hvalC⟩ := cods_spec hC hF
  apply th1 hC.1 hdO hcC
  intro x hx
  rw [hvalO x hx, hvalC x hx]
  exact OPPCAT_1.oppCat_dom hC (func_apply_mem hF hC.2.1 hx)

private theorem cods_famOpp {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {I F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    cods (OPPCAT_1.oppCat C) I (famOpp C I F) = doms C I F := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have ⟨hcO, hvalO⟩ := cods_spec hCo (famOpp_spec C I F hF).1
  have ⟨hdC, hvalC⟩ := doms_spec hC hF
  apply th1 hC.1 hcO hdC
  intro x hx
  rw [hvalO x hx, hvalC x hx]
  exact OPPCAT_1.oppCat_cod hC (func_apply_mem hF hC.2.1 hx)

open Classical in
theorem comp_any_mem {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (g f : TarskiSet.{u}) :
    (if g ∈ C.carrier' ∧ f ∈ C.carrier' ∧ CAT_1.dom C g = CAT_1.cod C f then
      CAT_1.comp C g f
    else Classical.choose (XBOOLE_0.th7 hC.2.1)) ∈ C.carrier' := by
  classical
  split
  · next h => exact comp_mem hC h.1 h.2.1 h.2.2
  · exact Classical.choose_spec (XBOOLE_0.th7 hC.2.1)

/-- Mizar CAT_3:def 5: F * f : I → Mor(C), (F * f).x = (F.x) (*) f. -/
noncomputable def famCompR (C : CAT_1.CatStr.{u}) (I F f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory C then
    Classical.choose (mk_func (I := I) h.2.1
      (fun x => if FUNCT_1.apply F x ∈ C.carrier' ∧ f ∈ C.carrier' ∧
          CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f then
        CAT_1.comp C (FUNCT_1.apply F x) f
      else Classical.choose (XBOOLE_0.th7 h.2.1))
      (fun x _ => comp_any_mem h (FUNCT_1.apply F x) f))
  else (∅ : TarskiSet.{u})

theorem famCompR_spec {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F f : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hf : f ∈ C.carrier')
    (hdom : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f) :
    FUNCT_2.isFunctionOf (famCompR C I F f) I C.carrier' ∧
      ∀ x, x ∈ I → FUNCT_1.apply (famCompR C I F f) x = CAT_1.comp C (FUNCT_1.apply F x) f := by
  classical
  unfold famCompR; rw [dite_eq_left hC]
  have hsp := Classical.choose_spec (mk_func (I := I) hC.2.1
    (fun x => if FUNCT_1.apply F x ∈ C.carrier' ∧ f ∈ C.carrier' ∧
        CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f then
      CAT_1.comp C (FUNCT_1.apply F x) f
    else Classical.choose (XBOOLE_0.th7 hC.2.1))
    (fun x _ => comp_any_mem hC (FUNCT_1.apply F x) f))
  refine ⟨hsp.1, fun x hx => ?_⟩
  rw [hsp.2 x hx, ite_eq_left ⟨func_apply_mem hF hC.2.1 hx, hf, hdom x hx⟩]

/-- Mizar CAT_3:def 6: f * F : I → Mor(C), (f * F).x = f (*) (F.x). -/
noncomputable def famCompL (C : CAT_1.CatStr.{u}) (I f F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory C then
    Classical.choose (mk_func (I := I) h.2.1
      (fun x => if f ∈ C.carrier' ∧ FUNCT_1.apply F x ∈ C.carrier' ∧
          CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x) then
        CAT_1.comp C f (FUNCT_1.apply F x)
      else Classical.choose (XBOOLE_0.th7 h.2.1))
      (fun x _ => comp_any_mem h f (FUNCT_1.apply F x)))
  else (∅ : TarskiSet.{u})

theorem famCompL_spec {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I f F : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hF : FUNCT_2.isFunctionOf F I C.carrier')
    (hcod : ∀ x, x ∈ I → CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x)) :
    FUNCT_2.isFunctionOf (famCompL C I f F) I C.carrier' ∧
      ∀ x, x ∈ I → FUNCT_1.apply (famCompL C I f F) x = CAT_1.comp C f (FUNCT_1.apply F x) := by
  classical
  unfold famCompL; rw [dite_eq_left hC]
  have hsp := Classical.choose_spec (mk_func (I := I) hC.2.1
    (fun x => if f ∈ C.carrier' ∧ FUNCT_1.apply F x ∈ C.carrier' ∧
        CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x) then
      CAT_1.comp C f (FUNCT_1.apply F x)
    else Classical.choose (XBOOLE_0.th7 hC.2.1))
    (fun x _ => comp_any_mem hC f (FUNCT_1.apply F x)))
  refine ⟨hsp.1, fun x hx => ?_⟩
  rw [hsp.2 x hx, ite_eq_left ⟨hf, func_apply_mem hF hC.2.1 hx, hcod x hx⟩]

/-- Mizar CAT_3:def 7: F "*" G : I → Mor(C), (F "*" G).x = (F.x) (*) (G.x). -/
noncomputable def famComp (C : CAT_1.CatStr.{u}) (I F G : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : CAT_1.isCategory C then
    Classical.choose (mk_func (I := I) h.2.1
      (fun x => if FUNCT_1.apply F x ∈ C.carrier' ∧ FUNCT_1.apply G x ∈ C.carrier' ∧
          CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C (FUNCT_1.apply G x) then
        CAT_1.comp C (FUNCT_1.apply F x) (FUNCT_1.apply G x)
      else Classical.choose (XBOOLE_0.th7 h.2.1))
      (fun x _ => comp_any_mem h (FUNCT_1.apply F x) (FUNCT_1.apply G x)))
  else (∅ : TarskiSet.{u})

theorem famComp_spec {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F G : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hG : FUNCT_2.isFunctionOf G I C.carrier')
    (hdc : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C (FUNCT_1.apply G x)) :
    FUNCT_2.isFunctionOf (famComp C I F G) I C.carrier' ∧
      ∀ x, x ∈ I → FUNCT_1.apply (famComp C I F G) x =
        CAT_1.comp C (FUNCT_1.apply F x) (FUNCT_1.apply G x) := by
  classical
  unfold famComp; rw [dite_eq_left hC]
  have hsp := Classical.choose_spec (mk_func (I := I) hC.2.1
    (fun x => if FUNCT_1.apply F x ∈ C.carrier' ∧ FUNCT_1.apply G x ∈ C.carrier' ∧
        CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C (FUNCT_1.apply G x) then
      CAT_1.comp C (FUNCT_1.apply F x) (FUNCT_1.apply G x)
    else Classical.choose (XBOOLE_0.th7 hC.2.1))
    (fun x _ => comp_any_mem hC (FUNCT_1.apply F x) (FUNCT_1.apply G x)))
  refine ⟨hsp.1, fun x hx => ?_⟩
  rw [hsp.2 x hx, ite_eq_left ⟨func_apply_mem hF hC.2.1 hx, func_apply_mem hG hC.2.1 hx, hdc x hx⟩]

/-- Mizar CAT_3:14: for x1 ≠ x2, ((x1, x2) --> (p1, p2)) * f = (x1, x2) --> (p1(*)f, p2(*)f). -/
theorem th14 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {x1 x2 p1 p2 f : TarskiSet.{u}} (hne : x1 ≠ x2)
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier') (hf : f ∈ C.carrier')
    (h1 : CAT_1.dom C p1 = CAT_1.cod C f) (h2 : CAT_1.dom C p2 = CAT_1.cod C f) :
    famCompR C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) f =
      FUNCT_4.pairMapsTo x1 x2 (CAT_1.comp C p1 f) (CAT_1.comp C p2 f) := by
  have hF := pairMapsTo_isFn x1 x2 hp1 hp2
  have hdom : ∀ x, x ∈ TARSKI.upair x1 x2 →
      CAT_1.dom C (FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 p1 p2) x) = CAT_1.cod C f := by
    intro x hx
    rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
    · rw [(th3 hne).1]; exact h1
    · rw [(th3 hne).2]; exact h2
  have ⟨hL, hval⟩ := famCompR_spec hC hF hf hdom
  have hR := pairMapsTo_isFn x1 x2 (comp_mem hC hp1 hf h1) (comp_mem hC hp2 hf h2)
  apply th1 hC.2.1 hL hR
  intro x hx
  rw [hval x hx]
  rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
  · rw [(th3 hne).1, (th3 hne).1]
  · rw [(th3 hne).2, (th3 hne).2]

/-- Mizar CAT_3:15: for x1 ≠ x2, f * ((x1, x2) --> (p1, p2)) = (x1, x2) --> (f(*)p1, f(*)p2). -/
theorem th15 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {x1 x2 p1 p2 f : TarskiSet.{u}} (hne : x1 ≠ x2)
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier') (hf : f ∈ C.carrier')
    (h1 : CAT_1.dom C f = CAT_1.cod C p1) (h2 : CAT_1.dom C f = CAT_1.cod C p2) :
    famCompL C (TARSKI.upair x1 x2) f (FUNCT_4.pairMapsTo x1 x2 p1 p2) =
      FUNCT_4.pairMapsTo x1 x2 (CAT_1.comp C f p1) (CAT_1.comp C f p2) := by
  have hF := pairMapsTo_isFn x1 x2 hp1 hp2
  have hcod : ∀ x, x ∈ TARSKI.upair x1 x2 →
      CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 p1 p2) x) := by
    intro x hx
    rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
    · rw [(th3 hne).1]; exact h1
    · rw [(th3 hne).2]; exact h2
  have ⟨hL, hval⟩ := famCompL_spec hC hf hF hcod
  have hR := pairMapsTo_isFn x1 x2 (comp_mem hC hf hp1 h1) (comp_mem hC hf hp2 h2)
  apply th1 hC.2.1 hL hR
  intro x hx
  rw [hval x hx]
  rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
  · rw [(th3 hne).1, (th3 hne).1]
  · rw [(th3 hne).2, (th3 hne).2]

/-- Mizar CAT_3:16: doms F = I --> cod f → doms (F * f) = I --> dom f ∧ cods (F * f) = cods F. -/
theorem th16 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F f : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hf : f ∈ C.carrier')
    (hdomF : doms C I F = FUNCOP_1.mapsTo I (CAT_1.cod C f)) :
    doms C I (famCompR C I F f) = FUNCOP_1.mapsTo I (CAT_1.dom C f) ∧
    cods C I (famCompR C I F f) = cods C I F := by
  have ⟨_, hdF⟩ := doms_spec hC hF
  have ⟨hcF, hvcF⟩ := cods_spec hC hF
  have hdom : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f := fun x hx => by
    rw [← hdF x hx, hdomF, th2 hx]
  have ⟨hFf, hvFf⟩ := famCompR_spec hC hF hf hdom
  have ⟨hdFf, hvdFf⟩ := doms_spec hC hFf
  have ⟨hcFf, hvcFf⟩ := cods_spec hC hFf
  constructor
  · apply th1 hC.1 hdFf (mapsTo_isFunctionOf (dom_mem hC hf))
    intro x hx
    rw [hvdFf x hx, hvFf x hx, th2 hx]
    exact (CAT_1.th17 hC hf (func_apply_mem hF hC.2.1 hx) (hdom x hx)).1
  · apply th1 hC.1 hcFf hcF
    intro x hx
    rw [hvcFf x hx, hvFf x hx, hvcF x hx]
    exact (CAT_1.th17 hC hf (func_apply_mem hF hC.2.1 hx) (hdom x hx)).2

/-- Mizar CAT_3:17: cods F = I --> dom f → doms (f * F) = doms F ∧ cods (f * F) = I --> cod f. -/
theorem th17 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F f : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hf : f ∈ C.carrier')
    (hcodF : cods C I F = FUNCOP_1.mapsTo I (CAT_1.dom C f)) :
    doms C I (famCompL C I f F) = doms C I F ∧
    cods C I (famCompL C I f F) = FUNCOP_1.mapsTo I (CAT_1.cod C f) := by
  have ⟨hdF, hvdF⟩ := doms_spec hC hF
  have ⟨_, hvcF⟩ := cods_spec hC hF
  have hcod : ∀ x, x ∈ I → CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x) := fun x hx => by
    rw [← hvcF x hx, hcodF, th2 hx]
  have ⟨hfF, hvfF⟩ := famCompL_spec hC hf hF hcod
  have ⟨hdfF, hvdfF⟩ := doms_spec hC hfF
  have ⟨hcfF, hvcfF⟩ := cods_spec hC hfF
  constructor
  · apply th1 hC.1 hdfF hdF
    intro x hx
    rw [hvdfF x hx, hvfF x hx, hvdF x hx]
    exact (CAT_1.th17 hC (func_apply_mem hF hC.2.1 hx) hf (hcod x hx)).1
  · apply th1 hC.1 hcfF (mapsTo_isFunctionOf (cod_mem hC hf))
    intro x hx
    rw [hvcfF x hx, hvfF x hx, th2 hx]
    exact (CAT_1.th17 hC (func_apply_mem hF hC.2.1 hx) hf (hcod x hx)).2

/-- Mizar CAT_3:18: doms F = cods G → doms (F "*" G) = doms G ∧ cods (F "*" G) = cods F. -/
theorem th18 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F G : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hG : FUNCT_2.isFunctionOf G I C.carrier')
    (hdc : doms C I F = cods C I G) :
    doms C I (famComp C I F G) = doms C I G ∧ cods C I (famComp C I F G) = cods C I F := by
  have ⟨_, hvdF⟩ := doms_spec hC hF
  have ⟨hcF, hvcF⟩ := cods_spec hC hF
  have ⟨hdG, hvdG⟩ := doms_spec hC hG
  have ⟨_, hvcG⟩ := cods_spec hC hG
  have hpt : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C (FUNCT_1.apply G x) := fun x hx => by
    rw [← hvdF x hx, ← hvcG x hx, hdc]
  have ⟨hFG, hvFG⟩ := famComp_spec hC hF hG hpt
  have ⟨hdFG, hvdFG⟩ := doms_spec hC hFG
  have ⟨hcFG, hvcFG⟩ := cods_spec hC hFG
  constructor
  · apply th1 hC.1 hdFG hdG
    intro x hx
    rw [hvdFG x hx, hvFG x hx, hvdG x hx]
    exact (CAT_1.th17 hC (func_apply_mem hG hC.2.1 hx) (func_apply_mem hF hC.2.1 hx) (hpt x hx)).1
  · apply th1 hC.1 hcFG hcF
    intro x hx
    rw [hvcFG x hx, hvFG x hx, hvcF x hx]
    exact (CAT_1.th17 hC (func_apply_mem hG hC.2.1 hx) (func_apply_mem hF hC.2.1 hx) (hpt x hx)).2

/-- Mizar CAT_3:19: for x1 ≠ x2, ((x1,x2)-->(p1,p2)) "*" ((x1,x2)-->(q1,q2)) = (x1,x2)-->(p1(*)q1,p2(*)q2). -/
theorem th19 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {x1 x2 p1 p2 q1 q2 : TarskiSet.{u}} (hne : x1 ≠ x2)
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier')
    (hq1 : q1 ∈ C.carrier') (hq2 : q2 ∈ C.carrier')
    (h1 : CAT_1.dom C p1 = CAT_1.cod C q1) (h2 : CAT_1.dom C p2 = CAT_1.cod C q2) :
    famComp C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) (FUNCT_4.pairMapsTo x1 x2 q1 q2) =
      FUNCT_4.pairMapsTo x1 x2 (CAT_1.comp C p1 q1) (CAT_1.comp C p2 q2) := by
  have hP := pairMapsTo_isFn x1 x2 hp1 hp2
  have hQ := pairMapsTo_isFn x1 x2 hq1 hq2
  have hpt : ∀ x, x ∈ TARSKI.upair x1 x2 →
      CAT_1.dom C (FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 p1 p2) x) =
      CAT_1.cod C (FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 q1 q2) x) := by
    intro x hx
    rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
    · rw [(th3 hne).1, (th3 hne).1]; exact h1
    · rw [(th3 hne).2, (th3 hne).2]; exact h2
  have ⟨hL, hvL⟩ := famComp_spec hC hP hQ hpt
  have hR := pairMapsTo_isFn x1 x2 (comp_mem hC hp1 hq1 h1) (comp_mem hC hp2 hq2 h2)
  apply th1 hC.2.1 hL hR
  intro x hx
  rw [hvL x hx]
  rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
  · rw [(th3 hne).1, (th3 hne).1, (th3 hne).1]
  · rw [(th3 hne).2, (th3 hne).2, (th3 hne).2]

/-- Mizar CAT_3:20: F * f = F "*" (I --> f). -/
theorem th20 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F f : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hf : f ∈ C.carrier')
    (hdom : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f) :
    famCompR C I F f = famComp C I F (FUNCOP_1.mapsTo I f) := by
  have ⟨hL, hvL⟩ := famCompR_spec hC hF hf hdom
  have ⟨hR, hvR⟩ := famComp_spec hC hF (mapsTo_isFunctionOf hf) (fun x hx => by rw [th2 hx]; exact hdom x hx)
  apply th1 hC.2.1 hL hR
  intro x hx; rw [hvL x hx, hvR x hx, th2 hx]

/-- Mizar CAT_3:21: f * F = (I --> f) "*" F. -/
theorem th21 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I f F : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hF : FUNCT_2.isFunctionOf F I C.carrier')
    (hcod : ∀ x, x ∈ I → CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x)) :
    famCompL C I f F = famComp C I (FUNCOP_1.mapsTo I f) F := by
  have ⟨hL, hvL⟩ := famCompL_spec hC hf hF hcod
  have ⟨hR, hvR⟩ := famComp_spec hC (mapsTo_isFunctionOf hf) hF (fun x hx => by rw [th2 hx]; exact hcod x hx)
  apply th1 hC.2.1 hL hR
  intro x hx; rw [hvL x hx, hvR x hx, th2 hx]

-- ============================================================================
-- Section 2: Retractions, Coretractions, Functors, Terminal/Initial Morphisms
-- (Def8–Def12, Th22–Th40)
-- ============================================================================

/-- Mizar CAT_3:def 8: f : a → b is a retraction (has a right inverse g : b → a). -/
def isRetraction (C : CAT_1.CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  CAT_1.isMorphismOf C a b f ∧ ∃ g, CAT_1.isMorphismOf C b a g ∧ CAT_1.comp C f g = CAT_1.idM C b

/-- Mizar CAT_3:def 9: f : a → b is a coretraction (has a left inverse g : b → a). -/
def isCoretraction (C : CAT_1.CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  CAT_1.isMorphismOf C a b f ∧ ∃ g, CAT_1.isMorphismOf C b a g ∧ CAT_1.comp C g f = CAT_1.idM C a

/-- Mizar CAT_3:22: retraction implies epi. -/
theorem th22 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hret : isRetraction C a b f) :
    CAT_1.isEpi C a b f := by
  rcases hret with ⟨hf, g, hg, hfg⟩
  refine ⟨hf, fun c _ g1 g2 hg1 hg2 heq => ?_⟩
  have h1 := congrArg (fun x => CAT_1.comp C x g) heq
  rw [CAT_1.th25 hC hg hf hg1, CAT_1.th25 hC hg hf hg2, hfg,
      CAT_1.th29 hC hb hg1, CAT_1.th29 hC hb hg2] at h1
  exact h1

/-- Mizar CAT_3:23: coretraction implies monic. -/
theorem th23 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hcor : isCoretraction C a b f) :
    CAT_1.isMonic C a b f := by
  rcases hcor with ⟨hf, g, hg, hgf⟩
  refine ⟨hf, fun c _ f1 f2 hf1 hf2 heq => ?_⟩
  have h1 := congrArg (CAT_1.comp C g) heq
  rw [← CAT_1.th25 hC hf1 hf hg, ← CAT_1.th25 hC hf2 hf hg, hgf,
      CAT_1.th28 hC ha hf1, CAT_1.th28 hC ha hf2] at h1
  exact h1

/-- Mizar CAT_3:24: composition of retractions is a retraction. -/
theorem th24 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b c f g : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hf : isRetraction C a b f) (hg : isRetraction C b c g) :
    isRetraction C a c (CAT_1.comp C g f) := by
  rcases hf with ⟨hfM, f', hf', hff'⟩
  rcases hg with ⟨hgM, g', hg', hgg'⟩
  refine ⟨CAT_1.th23 hC hfM hgM, CAT_1.comp C f' g', CAT_1.th23 hC hg' hf', ?_⟩
  rw [CAT_1.th25 hC (CAT_1.th23 hC hg' hf') hfM hgM,
      ← CAT_1.th25 hC hg' hf' hfM, hff', CAT_1.th28 hC hb hg', hgg']

/-- Mizar CAT_3:25: composition of coretractions is a coretraction. -/
theorem th25 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b c f g : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hf : isCoretraction C a b f) (hg : isCoretraction C b c g) :
    isCoretraction C a c (CAT_1.comp C g f) := by
  rcases hf with ⟨hfM, f', hf', hf'f⟩
  rcases hg with ⟨hgM, g', hg', hg'g⟩
  refine ⟨CAT_1.th23 hC hfM hgM, CAT_1.comp C f' g', CAT_1.th23 hC hg' hf', ?_⟩
  rw [← CAT_1.th25 hC hfM hgM (CAT_1.th23 hC hg' hf'),
      CAT_1.th25 hC hgM hg' hf', hg'g, CAT_1.th29 hC hb hf', hf'f]

/-- Mizar CAT_3:26: g * f retraction → g retraction. -/
theorem th26 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : CAT_1.isMorphismOf C a b f) (hg : CAT_1.isMorphismOf C b c g)
    (hret : isRetraction C a c (CAT_1.comp C g f)) :
    isRetraction C b c g := by
  rcases hret with ⟨_, h, hh, hEq⟩
  refine ⟨hg, CAT_1.comp C f h, CAT_1.th23 hC hh hf, ?_⟩
  rw [← CAT_1.th25 hC hh hf hg]; exact hEq

/-- Mizar CAT_3:27: g * f coretraction → f coretraction. -/
theorem th27 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : CAT_1.isMorphismOf C a b f) (hg : CAT_1.isMorphismOf C b c g)
    (hcor : isCoretraction C a c (CAT_1.comp C g f)) :
    isCoretraction C a b f := by
  rcases hcor with ⟨_, h, hh, hEq⟩
  refine ⟨hf, CAT_1.comp C h g, CAT_1.th23 hC hg hh, ?_⟩
  rw [CAT_1.th25 hC hf hg hh]; exact hEq

/-- Mizar CAT_3:28: retraction + monic → invertible. -/
theorem th28 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hret : isRetraction C a b f) (hmon : CAT_1.isMonic C a b f) :
    CAT_1.isInvertible C a b f := by
  rcases hret with ⟨hf, g, hg, hfg⟩
  have hgf : CAT_1.comp C g f = CAT_1.idM C a := by
    apply hmon.2 a ha (CAT_1.comp C g f) (CAT_1.idM C a) (CAT_1.th23 hC hf hg) (CAT_1.th27 hC ha)
    rw [← CAT_1.th25 hC hf hg hf, hfg, CAT_1.th28 hC hb hf, CAT_1.th29 hC ha hf]
  exact ⟨hf, g, hg, hfg, hgf⟩

/-- Mizar CAT_3:29: coretraction + epi → invertible. -/
theorem th29 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hcor : isCoretraction C a b f) (hepi : CAT_1.isEpi C a b f) :
    CAT_1.isInvertible C a b f := by
  rcases hcor with ⟨hf, g, hg, hgf⟩
  have hfg : CAT_1.comp C f g = CAT_1.idM C b := by
    apply hepi.2 b hb (CAT_1.comp C f g) (CAT_1.idM C b) (CAT_1.th23 hC hg hf) (CAT_1.th27 hC hb)
    rw [CAT_1.th25 hC hf hg hf, hgf, CAT_1.th29 hC ha hf, CAT_1.th28 hC hb hf]
  exact ⟨hf, g, hg, hfg, hgf⟩

/-- Mizar CAT_3:30: invertible ↔ retraction ∧ coretraction. -/
theorem th30 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    CAT_1.isInvertible C a b f ↔ isRetraction C a b f ∧ isCoretraction C a b f := by
  constructor
  · rintro ⟨hf, g, hg, hfg, hgf⟩
    exact ⟨⟨hf, g, hg, hfg⟩, ⟨hf, g, hg, hgf⟩⟩
  · rintro ⟨hret, hcor⟩
    exact th28 hC ha hb hret (th23 hC ha hcor)

/-- Mizar CAT_3:def 10: T/.f (image of morphism f under functor T). -/
noncomputable def functorMor (T f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply T f

/-- Mizar CAT_3:31: functor preserves retractions. -/
theorem th31 {C D : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {T a b f : TarskiSet.{u}} (hT : CAT_1.isFunctor C D T)
    (_ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (hret : isRetraction C a b f) :
    isRetraction D (CAT_1.objApply C D T a) (CAT_1.objApply C D T b) (functorMor T f) := by
  rcases hret with ⟨hf, g, hg, hfg⟩
  have hTf : CAT_1.isMorphismOf D (CAT_1.objApply C D T a) (CAT_1.objApply C D T b) (FUNCT_1.apply T f) :=
    CAT_1.th81 hC hD hT hf
  have hTg : CAT_1.isMorphismOf D (CAT_1.objApply C D T b) (CAT_1.objApply C D T a) (FUNCT_1.apply T g) :=
    CAT_1.th81 hC hD hT hg
  refine ⟨hTf, FUNCT_1.apply T g, hTg, ?_⟩
  have ⟨hfM, hfd, _⟩ := CAT_1.mem_Hom.mp hf
  have ⟨hgM, _, hgc⟩ := CAT_1.mem_Hom.mp hg
  unfold functorMor
  rw [← (CAT_1.th64 hC hD hT hgM hfM (hfd.trans hgc.symm)).2, hfg, CAT_1.th71 hD hT hb]

/-- Mizar CAT_3:32: functor preserves coretractions. -/
theorem th32 {C D : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {T a b f : TarskiSet.{u}} (hT : CAT_1.isFunctor C D T)
    (ha : a ∈ C.carrier) (_hb : b ∈ C.carrier) (hcor : isCoretraction C a b f) :
    isCoretraction D (CAT_1.objApply C D T a) (CAT_1.objApply C D T b) (functorMor T f) := by
  rcases hcor with ⟨hf, g, hg, hgf⟩
  have hTf : CAT_1.isMorphismOf D (CAT_1.objApply C D T a) (CAT_1.objApply C D T b) (FUNCT_1.apply T f) :=
    CAT_1.th81 hC hD hT hf
  have hTg : CAT_1.isMorphismOf D (CAT_1.objApply C D T b) (CAT_1.objApply C D T a) (FUNCT_1.apply T g) :=
    CAT_1.th81 hC hD hT hg
  refine ⟨hTf, FUNCT_1.apply T g, hTg, ?_⟩
  have ⟨hfM, _, hfc⟩ := CAT_1.mem_Hom.mp hf
  have ⟨hgM, hgd, _⟩ := CAT_1.mem_Hom.mp hg
  unfold functorMor
  rw [← (CAT_1.th64 hC hD hT hfM hgM (hgd.trans hfc.symm)).2, hgf, CAT_1.th71 hD hT ha]

/-- Mizar CAT_3:33: f is retraction in C ↔ f opp is coretraction in C opp. -/
theorem th33 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (hb : b ∈ C.carrier) :
    isRetraction C a b f ↔
      isCoretraction (OPPCAT_1.oppCat C) (OPPCAT_1.objOpp C b) (OPPCAT_1.objOpp C a) (OPPCAT_1.morOpp C f) := by
  constructor
  · rintro ⟨hf, g, hg, hfg⟩
    refine ⟨OPPCAT_1.homMorOpp_isMorphismOf hC hf, OPPCAT_1.morOpp C g,
      OPPCAT_1.homMorOpp_isMorphismOf hC hg, ?_⟩
    rw [← OPPCAT_1.th16 hC hg hf]; exact hfg.trans (OPPCAT_1.th20 hC hb)
  · rintro ⟨hfO, g, hgO, hgfO⟩
    have hf : CAT_1.isMorphismOf C a b f := OPPCAT_1.th15 hC hfO
    have hg : CAT_1.isMorphismOf C b a g := OPPCAT_1.th15 hC hgO
    refine ⟨hf, g, hg, ?_⟩
    have h1 : CAT_1.comp C f g = CAT_1.comp (OPPCAT_1.oppCat C) g f := OPPCAT_1.th16 hC hg hf
    exact h1.trans (hgfO.trans (OPPCAT_1.th20 hC hb).symm)

/-- Mizar CAT_3:34: f is coretraction in C ↔ f opp is retraction in C opp. -/
theorem th34 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) :
    isCoretraction C a b f ↔
      isRetraction (OPPCAT_1.oppCat C) (OPPCAT_1.objOpp C b) (OPPCAT_1.objOpp C a) (OPPCAT_1.morOpp C f) := by
  constructor
  · rintro ⟨hf, g, hg, hgf⟩
    refine ⟨OPPCAT_1.homMorOpp_isMorphismOf hC hf, OPPCAT_1.morOpp C g,
      OPPCAT_1.homMorOpp_isMorphismOf hC hg, ?_⟩
    rw [← OPPCAT_1.th16 hC hf hg]; exact hgf.trans (OPPCAT_1.th20 hC ha)
  · rintro ⟨hfO, g, hgO, hfgO⟩
    have hf : CAT_1.isMorphismOf C a b f := OPPCAT_1.th15 hC hfO
    have hg : CAT_1.isMorphismOf C b a g := OPPCAT_1.th15 hC hgO
    refine ⟨hf, g, hg, ?_⟩
    have h1 : CAT_1.comp C g f = CAT_1.comp (OPPCAT_1.oppCat C) f g := OPPCAT_1.th16 hC hf hg
    exact h1.trans (hfgO.trans (OPPCAT_1.th20 hC ha).symm)

/-- Mizar CAT_3:def 11: term(a, b), the unique morphism a → b when b is terminal. -/
noncomputable def termMor (C : CAT_1.CatStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : a ∈ C.carrier ∧ CAT_1.isTerminal C b then
    Classical.choose (h.2 a h.1)
  else (∅ : TarskiSet.{u})

theorem termMor_spec {C : CAT_1.CatStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : CAT_1.isTerminal C b) :
    CAT_1.isMorphismOf C a b (termMor C a b) ∧
      ∀ f, CAT_1.isMorphismOf C a b f → termMor C a b = f := by
  classical
  unfold termMor; rw [dite_eq_left ⟨ha, hb⟩]
  have ⟨hm, huniq⟩ := Classical.choose_spec (hb a ha)
  exact ⟨hm, fun f hf => huniq f hf⟩

/-- Mizar CAT_3:35: b terminal → dom(term(a, b)) = a ∧ cod(term(a, b)) = b. -/
theorem th35 {C : CAT_1.CatStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : CAT_1.isTerminal C b) :
    CAT_1.dom C (termMor C a b) = a ∧ CAT_1.cod C (termMor C a b) = b :=
  (CAT_1.mem_Hom.mp (termMor_spec ha hb).1).2

/-- Mizar CAT_3:36: b terminal ∧ dom f = a ∧ cod f = b → term(a, b) = f. -/
theorem th36 {C : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : CAT_1.isTerminal C b) (hf : f ∈ C.carrier')
    (hdom : CAT_1.dom C f = a) (hcod : CAT_1.cod C f = b) :
    termMor C a b = f :=
  (termMor_spec ha hb).2 f (CAT_1.mem_Hom.mpr ⟨hf, hdom, hcod⟩)

/-- Mizar CAT_3:37: for f : a → b with b terminal, term(a, b) = f. -/
theorem th37 {C : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : CAT_1.isTerminal C b) (hf : CAT_1.isMorphismOf C a b f) :
    termMor C a b = f :=
  (termMor_spec ha hb).2 f hf

/-- Mizar CAT_3:def 12: init(a, b), the unique morphism a → b when a is initial. -/
noncomputable def initMor (C : CAT_1.CatStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : b ∈ C.carrier ∧ CAT_1.isInitial C a then
    Classical.choose (h.2 b h.1)
  else (∅ : TarskiSet.{u})

theorem initMor_spec {C : CAT_1.CatStr.{u}} {a b : TarskiSet.{u}}
    (ha : CAT_1.isInitial C a) (hb : b ∈ C.carrier) :
    CAT_1.isMorphismOf C a b (initMor C a b) ∧
      ∀ f, CAT_1.isMorphismOf C a b f → initMor C a b = f := by
  classical
  unfold initMor; rw [dite_eq_left ⟨hb, ha⟩]
  have ⟨hm, huniq⟩ := Classical.choose_spec (ha b hb)
  exact ⟨hm, fun f hf => huniq f hf⟩

/-- Mizar CAT_3:38: a initial → dom(init(a, b)) = a ∧ cod(init(a, b)) = b. -/
theorem th38 {C : CAT_1.CatStr.{u}} {a b : TarskiSet.{u}}
    (ha : CAT_1.isInitial C a) (hb : b ∈ C.carrier) :
    CAT_1.dom C (initMor C a b) = a ∧ CAT_1.cod C (initMor C a b) = b :=
  (CAT_1.mem_Hom.mp (initMor_spec ha hb).1).2

/-- Mizar CAT_3:39: a initial ∧ dom f = a ∧ cod f = b → init(a, b) = f. -/
theorem th39 {C : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (ha : CAT_1.isInitial C a) (hb : b ∈ C.carrier) (hf : f ∈ C.carrier')
    (hdom : CAT_1.dom C f = a) (hcod : CAT_1.cod C f = b) :
    initMor C a b = f :=
  (initMor_spec ha hb).2 f (CAT_1.mem_Hom.mpr ⟨hf, hdom, hcod⟩)

/-- Mizar CAT_3:40: for f : a → b with a initial, init(a, b) = f. -/
theorem th40 {C : CAT_1.CatStr.{u}} {a b f : TarskiSet.{u}}
    (ha : CAT_1.isInitial C a) (hb : b ∈ C.carrier) (hf : CAT_1.isMorphismOf C a b f) :
    initMor C a b = f :=
  (initMor_spec ha hb).2 f hf

-- ============================================================================
-- Section 3: Projections Families & Products (Def13–Def15, Th41–Th61)
-- ============================================================================

/-- Mizar CAT_3:def 13: F is a Projections_family of a, I. -/
def isProjectionsFamily (C : CAT_1.CatStr.{u}) (a I F : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf F I C.carrier' ∧ doms C I F = FUNCOP_1.mapsTo I a

/-- Mizar CAT_3:41: for F a Projections_family of a, I and x ∈ I, dom(F.x) = a. -/
theorem th41 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a I F x : TarskiSet.{u}}
    (hF : isProjectionsFamily C a I F) (hx : x ∈ I) :
    CAT_1.dom C (FUNCT_1.apply F x) = a := by
  have ⟨_, hval⟩ := doms_spec hC hF.1
  rw [← hval x hx, hF.2, th2 hx]

/-- Mizar CAT_3:42: any function ∅ → Mor(C) is a Projections_family of a, ∅. -/
theorem th42 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a F : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hF : FUNCT_2.isFunctionOf F (∅ : TarskiSet.{u}) C.carrier') :
    isProjectionsFamily C a (∅ : TarskiSet.{u}) F := by
  refine ⟨hF, th1 hC.1 (doms_spec hC hF).1 (mapsTo_isFunctionOf ha) fun x hx =>
    ((XBOOLE_0.empty_iff x).mp hx).elim⟩

/-- Mizar CAT_3:43: dom f = a → (y .--> f) is a Projections_family of a, {y}. -/
theorem th43 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a y f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hdom : CAT_1.dom C f = a) :
    isProjectionsFamily C a (TARSKI.singleton y) (FUNCOP_1.mapsTo (TARSKI.singleton y) f) := by
  refine ⟨mapsTo_isFunctionOf hf, ?_⟩
  rw [th4 hC hf, hdom]

/-- Mizar CAT_3:44: dom p1 = a ∧ dom p2 = a → (x1, x2) --> (p1, p2) is a Projections_family of a, {x1, x2}. -/
theorem th44 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a x1 x2 p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier')
    (h1 : CAT_1.dom C p1 = a) (h2 : CAT_1.dom C p2 = a) :
    isProjectionsFamily C a (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) := by
  have hF := pairMapsTo_isFn x1 x2 hp1 hp2
  refine ⟨hF, ?_⟩
  rw [th6 hC hp1 hp2, h1, h2]
  exact th1 hC.1 (pairMapsTo_isFn x1 x2 (h1 ▸ dom_mem hC hp1) (h2 ▸ dom_mem hC hp2))
    (mapsTo_isFunctionOf (h1 ▸ dom_mem hC hp1)) fun x hx => by
      rw [th2 hx]
      by_cases h12 : x1 = x2
      · subst h12
        have hxx : x = x1 := by rcases (TARSKI.def2 x1 x1 x).mp hx with rfl | rfl <;> rfl
        subst hxx; exact (FUNCT_4.th63 x x a a).2
      · rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
        · exact (th3 h12).1
        · exact (th3 h12).2

/-- Mizar CAT_3:45: F Projections_family of a, I ∧ cod f = a → F * f Projections_family of dom f, I. -/
theorem th45 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a I F f : TarskiSet.{u}}
    (hF : isProjectionsFamily C a I F) (hf : f ∈ C.carrier') (hcod : CAT_1.cod C f = a) :
    isProjectionsFamily C (CAT_1.dom C f) I (famCompR C I F f) := by
  have hdom : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f := fun x hx =>
    (th41 hC hF hx).trans hcod.symm
  exact ⟨(famCompR_spec hC hF.1 hf hdom).1, (th16 hC hF.1 hf (hcod.symm ▸ hF.2)).1⟩

/-- Mizar CAT_3:46: doms F = cods G ∧ G Projections_family of a, I → F "*" G Projections_family of a, I. -/
theorem th46 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a I F G : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') (hG : isProjectionsFamily C a I G)
    (hdc : doms C I F = cods C I G) :
    isProjectionsFamily C a I (famComp C I F G) := by
  have ⟨_, hvdF⟩ := doms_spec hC hF
  have ⟨_, hvcG⟩ := cods_spec hC hG.1
  have hpt : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C (FUNCT_1.apply G x) := fun x hx => by
    rw [← hvdF x hx, ← hvcG x hx, hdc]
  exact ⟨(famComp_spec hC hF hG.1 hpt).1, (th18 hC hF hG.1 hdc).1.trans hG.2⟩

/-- Mizar CAT_3:47: for F a Projections_family of cod f, I, (f opp) * (F opp) = (F * f) opp. -/
theorem th47 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hF : isProjectionsFamily C (CAT_1.cod C f) I F) :
    famCompL (OPPCAT_1.oppCat C) I (OPPCAT_1.morOpp C f) (famOpp C I F) =
      famOpp C I (famCompR C I F f) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hdom : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f := fun x hx => th41 hC hF hx
  have hcodO : ∀ x, x ∈ I →
      CAT_1.dom (OPPCAT_1.oppCat C) (OPPCAT_1.morOpp C f) =
      CAT_1.cod (OPPCAT_1.oppCat C) (FUNCT_1.apply (famOpp C I F) x) := fun x hx => by
    change CAT_1.dom (OPPCAT_1.oppCat C) f = CAT_1.cod (OPPCAT_1.oppCat C) (FUNCT_1.apply F x)
    rw [OPPCAT_1.oppCat_dom hC hf, OPPCAT_1.oppCat_cod hC (func_apply_mem hF.1 hC.2.1 hx)]
    exact (hdom x hx).symm
  have ⟨hL, hvL⟩ := famCompL_spec hCo hf (famOpp_spec C I F hF.1).1 hcodO
  have ⟨hR, hvR⟩ := famCompR_spec hC hF.1 hf hdom
  apply th1 hCo.2.1 hL (famOpp_spec C I _ hR).1
  intro x hx
  rw [hvL x hx]
  change CAT_1.comp (OPPCAT_1.oppCat C) f (FUNCT_1.apply F x) = FUNCT_1.apply (famCompR C I F f) x
  rw [hvR x hx]
  exact oppComp hC (func_apply_mem hF.1 hC.2.1 hx) hf (hdom x hx)

/-- Mizar CAT_3:def 14: a is_a_product_wrt F. -/
def isProductWrt (C : CAT_1.CatStr.{u}) (a I F : TarskiSet.{u}) : Prop :=
  isProjectionsFamily C a I F ∧
  ∀ b, b ∈ C.carrier → ∀ F', isProjectionsFamily C b I F' →
    cods C I F = cods C I F' →
    ∃ h, h ∈ CAT_1.Hom C b a ∧
      ∀ k, k ∈ CAT_1.Hom C b a →
        ((∀ x, x ∈ I → CAT_1.comp C (FUNCT_1.apply F x) k = FUNCT_1.apply F' x) ↔ h = k)

/-- Mizar CAT_3:48: uniqueness of products up to isomorphism. -/
theorem th48 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c d I F F' : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hPc : isProductWrt C c I F) (hPd : isProductWrt C d I F')
    (hcod : cods C I F = cods C I F') :
    CAT_1.areIsomorphic C c d := by
  rcases hPd.2 c hc F hPc.1 hcod.symm with ⟨h1, hh1, huniq1⟩
  rcases hPc.2 d hd F' hPd.1 hcod with ⟨h2, hh2, huniq2⟩
  rcases hPc.2 c hc F hPc.1 rfl with ⟨hc0, hhc0, huniqc⟩
  rcases hPd.2 d hd F' hPd.1 rfl with ⟨hd0, hhd0, huniqd⟩
  have h1_eq : ∀ x, x ∈ I → CAT_1.comp C (FUNCT_1.apply F' x) h1 = FUNCT_1.apply F x :=
    (huniq1 h1 hh1).mpr rfl
  have h2_eq : ∀ x, x ∈ I → CAT_1.comp C (FUNCT_1.apply F x) h2 = FUNCT_1.apply F' x :=
    (huniq2 h2 hh2).mpr rfl
  have h21_id : CAT_1.comp C h2 h1 = CAT_1.idM C c := by
    have hcomp_hom : CAT_1.comp C h2 h1 ∈ CAT_1.Hom C c c := CAT_1.th23 hC hh1 hh2
    have hcomp_eq : hc0 = CAT_1.comp C h2 h1 := (huniqc _ hcomp_hom).mp fun x hx => by
      have hFx := func_apply_mem hPc.1.1 hC.2.1 hx
      have ⟨hh1M, _, hh1c⟩ := CAT_1.mem_Hom.mp hh1
      have ⟨hh2M, hh2d, hh2c⟩ := CAT_1.mem_Hom.mp hh2
      rw [CAT_1.th18 hC hh1M hh2M hFx ((th41 hC hPc.1 hx).trans hh2c.symm) (hh2d.trans hh1c.symm),
          h2_eq x hx, h1_eq x hx]
    have hid_eq : hc0 = CAT_1.idM C c := (huniqc _ (CAT_1.th27 hC hc)).mp fun x hx =>
      CAT_1.th22 hC hc (func_apply_mem hPc.1.1 hC.2.1 hx) (th41 hC hPc.1 hx)
    exact hcomp_eq.symm.trans hid_eq
  have h12_id : CAT_1.comp C h1 h2 = CAT_1.idM C d := by
    have hcomp_hom : CAT_1.comp C h1 h2 ∈ CAT_1.Hom C d d := CAT_1.th23 hC hh2 hh1
    have hcomp_eq : hd0 = CAT_1.comp C h1 h2 := (huniqd _ hcomp_hom).mp fun x hx => by
      have hF'x := func_apply_mem hPd.1.1 hC.2.1 hx
      have ⟨hh1M, hh1d, hh1c⟩ := CAT_1.mem_Hom.mp hh1
      have ⟨hh2M, _, hh2c⟩ := CAT_1.mem_Hom.mp hh2
      rw [CAT_1.th18 hC hh2M hh1M hF'x ((th41 hC hPd.1 hx).trans hh1c.symm) (hh1d.trans hh2c.symm),
          h1_eq x hx, h2_eq x hx]
    have hid_eq : hd0 = CAT_1.idM C d := (huniqd _ (CAT_1.th27 hC hd)).mp fun x hx =>
      CAT_1.th22 hC hd (func_apply_mem hPd.1.1 hC.2.1 hx) (th41 hC hPd.1 hx)
    exact hcomp_eq.symm.trans hid_eq
  exact CAT_1.th48.mpr ⟨hom_nonempty_of_mem hh1, hom_nonempty_of_mem hh2, h1, h2, hh1, hh2, h12_id, h21_id⟩

/-- Mizar CAT_3:49: projections of a product with nonempty pairwise hom-sets are retractions. -/
theorem th49 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c I F x d f : TarskiSet.{u}}
    (hP : isProductWrt C c I F)
    (hhom : ∀ x1 x2, x1 ∈ I → x2 ∈ I →
      CAT_1.Hom C (CAT_1.cod C (FUNCT_1.apply F x1)) (CAT_1.cod C (FUNCT_1.apply F x2)) ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ I) (hd : d = CAT_1.cod C (FUNCT_1.apply F x)) (hf : f = FUNCT_1.apply F x) :
    isRetraction C c d f := by
  classical
  have hFx := func_apply_mem hP.1.1 hC.2.1 hx
  have hdC : d ∈ C.carrier := hd ▸ cod_mem hC hFx
  have hfM : CAT_1.isMorphismOf C c d f :=
    CAT_1.mem_Hom.mpr ⟨hf ▸ hFx, hf ▸ th41 hC hP.1 hx, hf ▸ hd.symm⟩
  -- Build F' : I → Mor(C) with F'.x = id d and F'.y ∈ Hom(d, cod(F.y)) for y ≠ x
  let gfn : TarskiSet.{u} → TarskiSet.{u} := fun y =>
    if y = x then CAT_1.idM C d
    else if hy : y ∈ I then
      Classical.choose (CAT_1.isMorphismOf_exists (hd.symm ▸ hhom x y hx hy))
    else CAT_1.idM C d
  have hgfn_hom : ∀ y, y ∈ I → CAT_1.isMorphismOf C d (CAT_1.cod C (FUNCT_1.apply F y)) (gfn y) := by
    intro y hy
    change (if y = x then CAT_1.idM C d
      else if hy' : y ∈ I then
        Classical.choose (CAT_1.isMorphismOf_exists (hd.symm ▸ hhom x y hx hy'))
      else CAT_1.idM C d) ∈ CAT_1.Hom C d (CAT_1.cod C (FUNCT_1.apply F y))
    by_cases hyx : y = x
    · rw [ite_eq_left hyx, hyx, ← hd]; exact CAT_1.th27 hC hdC
    · rw [ite_eq_right hyx, dite_eq_left hy]
      exact Classical.choose_spec (CAT_1.isMorphismOf_exists (hd.symm ▸ hhom x y hx hy))
  rcases mk_func hC.2.1 gfn (fun y hy => (CAT_1.mem_Hom.mp (hgfn_hom y hy)).1) with ⟨F', hF'fn, hF'val⟩
  have hF'proj : isProjectionsFamily C d I F' := by
    refine ⟨hF'fn, th1 hC.1 (doms_spec hC hF'fn).1 (mapsTo_isFunctionOf hdC) fun y hy => ?_⟩
    rw [(doms_spec hC hF'fn).2 y hy, hF'val y hy, th2 hy]
    exact (CAT_1.mem_Hom.mp (hgfn_hom y hy)).2.1
  have hcodEq : cods C I F = cods C I F' := by
    apply th1 hC.1 (cods_spec hC hP.1.1).1 (cods_spec hC hF'fn).1
    intro y hy
    rw [(cods_spec hC hP.1.1).2 y hy, (cods_spec hC hF'fn).2 y hy, hF'val y hy]
    exact (CAT_1.mem_Hom.mp (hgfn_hom y hy)).2.2.symm
  rcases hP.2 d hdC F' hF'proj hcodEq with ⟨h, hh, huniq⟩
  refine ⟨hfM, h, hh, ?_⟩
  have hcomp := (huniq h hh).mpr rfl x hx
  rw [hf, hcomp, hF'val x hx]
  change (if x = x then CAT_1.idM C d else _) = CAT_1.idM C d
  rw [ite_eq_left rfl]

/-- Mizar CAT_3:50: a is_a_product_wrt F (over I = ∅) ↔ a is terminal. -/
theorem th50 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a F : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hF : FUNCT_2.isFunctionOf F (∅ : TarskiSet.{u}) C.carrier') :
    isProductWrt C a (∅ : TarskiSet.{u}) F ↔ CAT_1.isTerminal C a := by
  constructor
  · intro hP b hb
    rcases mk_func hC.2.1 (fun _ => CAT_1.idM C a) (fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim) with ⟨F', hF'fn, _⟩
    have hF'proj := th42 hC hb hF'fn
    have hcodEq : cods C (∅ : TarskiSet.{u}) F = cods C (∅ : TarskiSet.{u}) F' :=
      th1 hC.1 (cods_spec hC hF).1 (cods_spec hC hF'fn).1 (fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim)
    rcases hP.2 b hb F' hF'proj hcodEq with ⟨h, hh, huniq⟩
    exact ⟨h, hh, fun k hk => (huniq k hk).mp (fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim)⟩
  · intro hterm
    refine ⟨th42 hC ha hF, fun b hb F' _ _ => ?_⟩
    rcases hterm b hb with ⟨h, hh, huniq⟩
    exact ⟨h, hh, fun k hk => ⟨fun _ => huniq k hk, fun _ x hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩⟩

/-- Mizar CAT_3:51: composing a product family on the right with an isomorphism yields a product. -/
theorem th51 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b I F f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hP : isProductWrt C a I F) (hinv : CAT_1.isInvertible C b a f) :
    isProductWrt C b I (famCompR C I F f) := by
  rcases hinv with ⟨hfM, g, hgM, hfg, hgf⟩
  have ⟨hfC, hfd, hfc⟩ := CAT_1.mem_Hom.mp hfM
  have ⟨hgC, hgd, hgc⟩ := CAT_1.mem_Hom.mp hgM
  have hFf_proj : isProjectionsFamily C b I (famCompR C I F f) := hfd ▸ th45 hC hP.1 hfC hfc
  have hcodEq : cods C I (famCompR C I F f) = cods C I F := (th16 hC hP.1.1 hfC (hfc.symm ▸ hP.1.2)).2
  have hdom : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C f := fun x hx =>
    (th41 hC hP.1 hx).trans hfc.symm
  have ⟨_, hvFf⟩ := famCompR_spec hC hP.1.1 hfC hdom
  refine ⟨hFf_proj, fun c hc F' hF' hcod => ?_⟩
  rcases hP.2 c hc F' hF' (hcodEq.symm.trans hcod) with ⟨h, hh, huniq⟩
  refine ⟨CAT_1.comp C g h, CAT_1.th23 hC hh hgM, fun k hk => ?_⟩
  constructor
  · intro hall
    have hfk : CAT_1.comp C f k ∈ CAT_1.Hom C c a := CAT_1.th23 hC hk hfM
    have hfk_eq : h = CAT_1.comp C f k := (huniq _ hfk).mp fun x hx => by
      have hFx := func_apply_mem hP.1.1 hC.2.1 hx
      have ⟨hkC, _, hkc⟩ := CAT_1.mem_Hom.mp hk
      rw [CAT_1.th18 hC hkC hfC hFx (hdom x hx) (hfd.trans hkc.symm), ← hvFf x hx]
      exact hall x hx
    rw [hfk_eq, ← CAT_1.th25 hC hk hfM hgM, hgf, CAT_1.th28 hC hb hk]
  · intro hEq x hx
    rw [← hEq, hvFf x hx]
    have hFx := func_apply_mem hP.1.1 hC.2.1 hx
    have ⟨hhC, _, hhc⟩ := CAT_1.mem_Hom.mp hh
    rw [← CAT_1.th18 hC (comp_mem hC hgC hhC (hgd.trans hhc.symm)) hfC hFx (hdom x hx)
          (hfd.trans ((CAT_1.th17 hC hhC hgC (hgd.trans hhc.symm)).2.trans hgc).symm),
        ← CAT_1.th25 hC hh hgM hfM, hfg, CAT_1.th28 hC ha hh]
    exact (huniq h hh).mpr rfl x hx

/-- Mizar CAT_3:52: a is_a_product_wrt (y .--> id a). -/
theorem th52 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a y : TarskiSet.{u}}
    (ha : a ∈ C.carrier) :
    isProductWrt C a (TARSKI.singleton y) (FUNCOP_1.mapsTo (TARSKI.singleton y) (CAT_1.idM C a)) := by
  have hidM := idM_mem hC ha
  refine ⟨th43 hC hidM (idM_dom hC ha), fun b hb F' hF' hcod => ?_⟩
  have hy : y ∈ TARSKI.singleton y := (TARSKI.def1 y y).mpr rfl
  have hF'y_mem := func_apply_mem hF'.1 hC.2.1 hy
  have hF'y_dom : CAT_1.dom C (FUNCT_1.apply F' y) = b := th41 hC hF' hy
  have hF'y_cod : CAT_1.cod C (FUNCT_1.apply F' y) = a := by
    have h1 := (cods_spec hC hF'.1).2 y hy
    rw [← hcod, th5 hC hidM, idM_cod hC ha, th2 hy] at h1
    exact h1.symm
  have hF'y_hom : FUNCT_1.apply F' y ∈ CAT_1.Hom C b a :=
    CAT_1.mem_Hom.mpr ⟨hF'y_mem, hF'y_dom, hF'y_cod⟩
  refine ⟨FUNCT_1.apply F' y, hF'y_hom, fun k hk => ?_⟩
  constructor
  · intro hall
    have h1 := hall y hy
    rw [th2 hy, CAT_1.th28 hC ha hk] at h1
    exact h1.symm
  · intro hEq x hx
    rw [(TARSKI.def1 y x).mp hx, ← hEq, th2 hy, CAT_1.th28 hC ha hF'y_hom]

/-- Mizar CAT_3:53: a product of terminal objects is terminal. -/
theorem th53 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a I F : TarskiSet.{u}}
    (_ha : a ∈ C.carrier) (hP : isProductWrt C a I F)
    (hterm : ∀ x, x ∈ I → CAT_1.isTerminal C (CAT_1.cod C (FUNCT_1.apply F x))) :
    CAT_1.isTerminal C a := by
  intro b hb
  rcases mk_func hC.2.1 (fun x => termMor C b (CAT_1.cod C (FUNCT_1.apply F x)))
    (fun x hx => (CAT_1.mem_Hom.mp (termMor_spec hb (hterm x hx)).1).1) with ⟨F', hF'fn, hF'val⟩
  have hF'proj : isProjectionsFamily C b I F' := by
    refine ⟨hF'fn, th1 hC.1 (doms_spec hC hF'fn).1 (mapsTo_isFunctionOf hb) fun x hx => ?_⟩
    rw [(doms_spec hC hF'fn).2 x hx, hF'val x hx, th2 hx]
    exact (th35 hb (hterm x hx)).1
  have hcodEq : cods C I F = cods C I F' := by
    apply th1 hC.1 (cods_spec hC hP.1.1).1 (cods_spec hC hF'fn).1
    intro x hx
    rw [(cods_spec hC hP.1.1).2 x hx, (cods_spec hC hF'fn).2 x hx, hF'val x hx]
    exact (th35 hb (hterm x hx)).2.symm
  rcases hP.2 b hb F' hF'proj hcodEq with ⟨h, hh, huniq⟩
  refine ⟨h, hh, fun k hk => ?_⟩
  refine (huniq k hk).mp fun x hx => ?_
  rw [hF'val x hx]
  have hFx_hom : CAT_1.isMorphismOf C a (CAT_1.cod C (FUNCT_1.apply F x)) (FUNCT_1.apply F x) :=
    CAT_1.mem_Hom.mpr ⟨func_apply_mem hP.1.1 hC.2.1 hx, th41 hC hP.1 hx, rfl⟩
  exact (th37 hb (hterm x hx) (CAT_1.th23 hC hk hFx_hom)).symm

/-- Mizar CAT_3:def 15: c is_a_product_wrt p1, p2 (binary product). -/
def isProduct2 (C : CAT_1.CatStr.{u}) (c p1 p2 : TarskiSet.{u}) : Prop :=
  p1 ∈ C.carrier' ∧ p2 ∈ C.carrier' ∧ CAT_1.dom C p1 = c ∧ CAT_1.dom C p2 = c ∧
  ∀ d, d ∈ C.carrier → ∀ f g,
    f ∈ CAT_1.Hom C d (CAT_1.cod C p1) → g ∈ CAT_1.Hom C d (CAT_1.cod C p2) →
    ∃ h, h ∈ CAT_1.Hom C d c ∧
      ∀ k, k ∈ CAT_1.Hom C d c →
        ((CAT_1.comp C p1 k = f ∧ CAT_1.comp C p2 k = g) ↔ h = k)

/-- Mizar CAT_3:54: for x1 ≠ x2, c is_a_product_wrt p1, p2 ↔ c is_a_product_wrt (x1, x2) --> (p1, p2). -/
theorem th54 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c x1 x2 p1 p2 : TarskiSet.{u}}
    (hne : x1 ≠ x2) (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier') :
    isProduct2 C c p1 p2 ↔
      isProductWrt C c (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) := by
  have hx1 : x1 ∈ TARSKI.upair x1 x2 := (TARSKI.def2 x1 x2 x1).mpr (Or.inl rfl)
  have hx2 : x2 ∈ TARSKI.upair x1 x2 := (TARSKI.def2 x1 x2 x2).mpr (Or.inr rfl)
  constructor
  · rintro ⟨_, _, hdp1, hdp2, huniv⟩
    refine ⟨th44 hC hp1 hp2 hdp1 hdp2, fun d hd F' hF' hcod => ?_⟩
    have hf1 : FUNCT_1.apply F' x1 ∈ CAT_1.Hom C d (CAT_1.cod C p1) := by
      refine CAT_1.mem_Hom.mpr ⟨func_apply_mem hF'.1 hC.2.1 hx1, th41 hC hF' hx1, ?_⟩
      have hc1 := (cods_spec hC hF'.1).2 x1 hx1
      rw [← hcod, th7 hC hp1 hp2, (th3 hne).1] at hc1
      exact hc1.symm
    have hf2 : FUNCT_1.apply F' x2 ∈ CAT_1.Hom C d (CAT_1.cod C p2) := by
      refine CAT_1.mem_Hom.mpr ⟨func_apply_mem hF'.1 hC.2.1 hx2, th41 hC hF' hx2, ?_⟩
      have hc2 := (cods_spec hC hF'.1).2 x2 hx2
      rw [← hcod, th7 hC hp1 hp2, (th3 hne).2] at hc2
      exact hc2.symm
    rcases huniv d hd _ _ hf1 hf2 with ⟨h, hh, huniq⟩
    refine ⟨h, hh, fun k hk => ?_⟩
    rw [← huniq k hk]
    constructor
    · intro hall
      have h1 := hall x1 hx1; rw [(th3 hne).1] at h1
      have h2 := hall x2 hx2; rw [(th3 hne).2] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ x hx
      rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
      · rw [(th3 hne).1]; exact h1
      · rw [(th3 hne).2]; exact h2
  · rintro ⟨hproj, huniv⟩
    have hdp1 : CAT_1.dom C p1 = c := by
      have h1 : FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 p1 p2) x1 = p1 := (th3 hne).1
      rw [← h1]; exact th41 hC hproj hx1
    have hdp2 : CAT_1.dom C p2 = c := by
      have h2 : FUNCT_1.apply (FUNCT_4.pairMapsTo x1 x2 p1 p2) x2 = p2 := (th3 hne).2
      rw [← h2]; exact th41 hC hproj hx2
    refine ⟨hp1, hp2, hdp1, hdp2, fun d hd f g hf hg => ?_⟩
    have ⟨hfC, hfd, hfc⟩ := CAT_1.mem_Hom.mp hf
    have ⟨hgC, hgd, hgc⟩ := CAT_1.mem_Hom.mp hg
    have hF'proj := th44 hC (x1 := x1) (x2 := x2) hfC hgC hfd hgd
    have hcodEq : cods C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) =
        cods C (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 f g) := by
      rw [th7 hC hp1 hp2, th7 hC hfC hgC, hfc, hgc]
    rcases huniv d hd _ hF'proj hcodEq with ⟨h, hh, huniq⟩
    refine ⟨h, hh, fun k hk => ?_⟩
    rw [← huniq k hk]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
      · rw [(th3 hne).1, (th3 hne).1]; exact h1
      · rw [(th3 hne).2, (th3 hne).2]; exact h2
    · intro hall
      have h1 := hall x1 hx1; rw [(th3 hne).1, (th3 hne).1] at h1
      have h2 := hall x2 hx2; rw [(th3 hne).2, (th3 hne).2] at h2
      exact ⟨h1, h2⟩

/-- Mizar CAT_3:55: binary product universal property stated in terms of typed Hom morphisms. -/
theorem th55 {C : CAT_1.CatStr.{u}} {a b c p1 p2 : TarskiSet.{u}}
    (hp1 : CAT_1.isMorphismOf C c a p1) (hp2 : CAT_1.isMorphismOf C c b p2) :
    isProduct2 C c p1 p2 ↔
      ∀ d, d ∈ C.carrier →
        CAT_1.Hom C d a ≠ (∅ : TarskiSet.{u}) → CAT_1.Hom C d b ≠ (∅ : TarskiSet.{u}) →
        CAT_1.Hom C d c ≠ (∅ : TarskiSet.{u}) ∧
        ∀ f g, CAT_1.isMorphismOf C d a f → CAT_1.isMorphismOf C d b g →
          ∃ h, CAT_1.isMorphismOf C d c h ∧
            ∀ k, CAT_1.isMorphismOf C d c k →
              ((CAT_1.comp C p1 k = f ∧ CAT_1.comp C p2 k = g) ↔ h = k) := by
  have ⟨hp1C, hp1d, hp1c⟩ := CAT_1.mem_Hom.mp hp1
  have ⟨hp2C, hp2d, hp2c⟩ := CAT_1.mem_Hom.mp hp2
  constructor
  · rintro ⟨_, _, _, _, huniv⟩ d hd hda hdb
    rcases CAT_1.isMorphismOf_exists hda with ⟨f0, hf0⟩
    rcases CAT_1.isMorphismOf_exists hdb with ⟨g0, hg0⟩
    rcases huniv d hd f0 g0 (hp1c.symm ▸ hf0) (hp2c.symm ▸ hg0) with ⟨h0, hh0, _⟩
    refine ⟨hom_nonempty_of_mem hh0, fun f g hf hg => huniv d hd f g (hp1c.symm ▸ hf) (hp2c.symm ▸ hg)⟩
  · intro hall
    refine ⟨hp1C, hp2C, hp1d, hp2d, fun d hd f g hf hg => ?_⟩
    have hf' : CAT_1.isMorphismOf C d a f := hp1c ▸ hf
    have hg' : CAT_1.isMorphismOf C d b g := hp2c ▸ hg
    exact (hall d hd (hom_nonempty_of_mem hf') (hom_nonempty_of_mem hg')).2 f g hf' hg'

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := fun h => by
  have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
    unfold FUNCT_3.one; exact (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [← h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

/-- Mizar CAT_3:56: binary products of the same pair of objects are isomorphic. -/
theorem th56 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c d p1 p2 q1 q2 : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hPc : isProduct2 C c p1 p2) (hPd : isProduct2 C d q1 q2)
    (h1 : CAT_1.cod C p1 = CAT_1.cod C q1) (h2 : CAT_1.cod C p2 = CAT_1.cod C q2) :
    CAT_1.areIsomorphic C c d := by
  have hPc' := (th54 hC zero_ne_one hPc.1 hPc.2.1).mp hPc
  have hPd' := (th54 hC zero_ne_one hPd.1 hPd.2.1).mp hPd
  have hcodEq : cods C (TARSKI.upair ∅ FUNCT_3.one) (FUNCT_4.pairMapsTo ∅ FUNCT_3.one p1 p2) =
      cods C (TARSKI.upair ∅ FUNCT_3.one) (FUNCT_4.pairMapsTo ∅ FUNCT_3.one q1 q2) := by
    rw [th7 hC hPc.1 hPc.2.1, th7 hC hPd.1 hPd.2.1, h1, h2]
  exact th48 hC hc hd hPc' hPd' hcodEq

/-- Mizar CAT_3:57: binary product projections with nonempty Hom(a,b) and Hom(b,a) are retractions. -/
theorem th57 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b c p1 p2 : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hp1 : CAT_1.isMorphismOf C c a p1) (hp2 : CAT_1.isMorphismOf C c b p2)
    (hP : isProduct2 C c p1 p2)
    (hab : CAT_1.Hom C a b ≠ (∅ : TarskiSet.{u})) (hba : CAT_1.Hom C b a ≠ (∅ : TarskiSet.{u})) :
    isRetraction C c a p1 ∧ isRetraction C c b p2 := by
  have ⟨_, _, _, _, huniv⟩ := hP
  have ⟨_, _, hp1c⟩ := CAT_1.mem_Hom.mp hp1
  have ⟨_, _, hp2c⟩ := CAT_1.mem_Hom.mp hp2
  rcases CAT_1.isMorphismOf_exists hab with ⟨fab, hfab⟩
  rcases CAT_1.isMorphismOf_exists hba with ⟨fba, hfba⟩
  constructor
  · rcases huniv a ha (CAT_1.idM C a) fab (hp1c.symm ▸ CAT_1.th27 hC ha) (hp2c.symm ▸ hfab) with ⟨h, hh, huniq⟩
    exact ⟨hp1, h, hh, ((huniq h hh).mpr rfl).1⟩
  · rcases huniv b hb fba (CAT_1.idM C b) (hp1c.symm ▸ hfba) (hp2c.symm ▸ CAT_1.th27 hC hb) with ⟨h, hh, huniq⟩
    exact ⟨hp2, h, hh, ((huniq h hh).mpr rfl).2⟩

/-- Mizar CAT_3:58: if p1(*)h = p1 and p2(*)h = p2 for h : c → c, then h = id c. -/
theorem th58 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c p1 p2 h : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hP : isProduct2 C c p1 p2)
    (hh : h ∈ CAT_1.Hom C c c) (h1 : CAT_1.comp C p1 h = p1) (h2 : CAT_1.comp C p2 h = p2) :
    h = CAT_1.idM C c := by
  have ⟨hp1C, hp2C, hp1d, hp2d, huniv⟩ := hP
  have hp1H : p1 ∈ CAT_1.Hom C c (CAT_1.cod C p1) := CAT_1.mem_Hom.mpr ⟨hp1C, hp1d, rfl⟩
  have hp2H : p2 ∈ CAT_1.Hom C c (CAT_1.cod C p2) := CAT_1.mem_Hom.mpr ⟨hp2C, hp2d, rfl⟩
  rcases huniv c hc p1 p2 hp1H hp2H with ⟨h0, hh0, huniq⟩
  have heq1 : h0 = h := (huniq h hh).mp ⟨h1, h2⟩
  have heq2 : h0 = CAT_1.idM C c := (huniq (CAT_1.idM C c) (CAT_1.th27 hC hc)).mp
    ⟨CAT_1.th22 hC hc hp1C hp1d, CAT_1.th22 hC hc hp2C hp2d⟩
  exact heq1.symm.trans heq2

/-- Mizar CAT_3:59: composing a binary product with an isomorphism f : d → c yields a product. -/
theorem th59 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c d p1 p2 f : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hP : isProduct2 C c p1 p2) (hinv : CAT_1.isInvertible C d c f) :
    isProduct2 C d (CAT_1.comp C p1 f) (CAT_1.comp C p2 f) := by
  have ⟨hfC, _, hfc⟩ := CAT_1.mem_Hom.mp hinv.1
  have hP1 := th51 hC hc hd ((th54 hC zero_ne_one hP.1 hP.2.1).mp hP) hinv
  rw [th14 hC zero_ne_one hP.1 hP.2.1 hfC (hP.2.2.1.trans hfc.symm) (hP.2.2.2.1.trans hfc.symm)] at hP1
  exact (th54 hC zero_ne_one (comp_mem hC hP.1 hfC (hP.2.2.1.trans hfc.symm))
    (comp_mem hC hP.2.1 hfC (hP.2.2.2.1.trans hfc.symm))).mpr hP1

/-- Mizar CAT_3:60: if c is product of p1, p2 and cod p2 is terminal, then c ≅ cod p1. -/
theorem th60 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c p1 p2 : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hP : isProduct2 C c p1 p2)
    (hterm : CAT_1.isTerminal C (CAT_1.cod C p2)) :
    CAT_1.areIsomorphic C c (CAT_1.cod C p1) := by
  have ⟨hp1C, hp2C, hp1d, hp2d, huniv⟩ := hP
  have ha : CAT_1.cod C p1 ∈ C.carrier := cod_mem hC hp1C
  have hp1H : CAT_1.isMorphismOf C c (CAT_1.cod C p1) p1 := CAT_1.mem_Hom.mpr ⟨hp1C, hp1d, rfl⟩
  have hta : termMor C (CAT_1.cod C p1) (CAT_1.cod C p2) ∈ CAT_1.Hom C (CAT_1.cod C p1) (CAT_1.cod C p2) :=
    (termMor_spec ha hterm).1
  rcases huniv (CAT_1.cod C p1) ha (CAT_1.idM C (CAT_1.cod C p1))
    (termMor C (CAT_1.cod C p1) (CAT_1.cod C p2)) (CAT_1.th27 hC ha) hta with ⟨h, hh, huniq⟩
  have hp1h : CAT_1.comp C p1 h = CAT_1.idM C (CAT_1.cod C p1) := ((huniq h hh).mpr rfl).1
  have hhp1 : CAT_1.comp C h p1 = CAT_1.idM C c := by
    apply th58 hC hc hP (CAT_1.th23 hC hp1H hh)
    · rw [← CAT_1.th25 hC hp1H hh hp1H, hp1h, CAT_1.th28 hC ha hp1H]
    · have hp2H : CAT_1.isMorphismOf C c (CAT_1.cod C p2) p2 := CAT_1.mem_Hom.mpr ⟨hp2C, hp2d, rfl⟩
      have hcomp := CAT_1.th23 hC (CAT_1.th23 hC hp1H hh) hp2H
      rw [← th37 hc hterm hcomp, th37 hc hterm hp2H]
  exact CAT_1.th48.mpr ⟨hom_nonempty_of_mem hp1H, hom_nonempty_of_mem hh, p1, h, hp1H, hh, hp1h, hhp1⟩

/-- Mizar CAT_3:61: if c is product of p1, p2 and cod p1 is terminal, then c ≅ cod p2. -/
theorem th61 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c p1 p2 : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hP : isProduct2 C c p1 p2)
    (hterm : CAT_1.isTerminal C (CAT_1.cod C p1)) :
    CAT_1.areIsomorphic C c (CAT_1.cod C p2) := by
  have hPswap : isProduct2 C c p2 p1 := by
    refine ⟨hP.2.1, hP.1, hP.2.2.2.1, hP.2.2.1, fun d hd g f hg hf => ?_⟩
    rcases hP.2.2.2.2 d hd f g hf hg with ⟨h, hh, huniq⟩
    exact ⟨h, hh, fun k hk => ⟨fun ⟨h2, h1⟩ => (huniq k hk).mp ⟨h1, h2⟩,
      fun heq => let ⟨h1, h2⟩ := (huniq k hk).mpr heq; ⟨h2, h1⟩⟩⟩
  exact th60 hC hc hPswap hterm

-- ============================================================================
-- Section 4: Injections Families & Coproducts (Def16–Def18, Th62–Th86)
-- ============================================================================

/-- Mizar CAT_3:def 16: F is an Injections_family of c, I. -/
def isInjectionsFamily (C : CAT_1.CatStr.{u}) (c I F : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf F I C.carrier' ∧ cods C I F = FUNCOP_1.mapsTo I c

/-- Mizar CAT_3:62: for F an Injections_family of c, I and x ∈ I, cod(F.x) = c. -/
theorem th62 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c I F x : TarskiSet.{u}}
    (hF : isInjectionsFamily C c I F) (hx : x ∈ I) :
    CAT_1.cod C (FUNCT_1.apply F x) = c := by
  have ⟨_, hval⟩ := cods_spec hC hF.1
  rw [← hval x hx, hF.2, th2 hx]

/-- Mizar CAT_3:63: any function ∅ → Mor(C) is an Injections_family of a, ∅. -/
theorem th63 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a F : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hF : FUNCT_2.isFunctionOf F (∅ : TarskiSet.{u}) C.carrier') :
    isInjectionsFamily C a (∅ : TarskiSet.{u}) F :=
  ⟨hF, th1 hC.1 (cods_spec hC hF).1 (mapsTo_isFunctionOf ha) fun x hx =>
    ((XBOOLE_0.empty_iff x).mp hx).elim⟩

/-- Mizar CAT_3:64: cod f = a → (y .--> f) is an Injections_family of a, {y}. -/
theorem th64 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a y f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hcod : CAT_1.cod C f = a) :
    isInjectionsFamily C a (TARSKI.singleton y) (FUNCOP_1.mapsTo (TARSKI.singleton y) f) := by
  refine ⟨mapsTo_isFunctionOf hf, ?_⟩
  rw [th5 hC hf, hcod]

/-- Mizar CAT_3:65: cod p1 = c ∧ cod p2 = c → (x1, x2) --> (p1, p2) is an Injections_family of c, {x1, x2}. -/
theorem th65 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c x1 x2 p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ C.carrier') (hp2 : p2 ∈ C.carrier')
    (h1 : CAT_1.cod C p1 = c) (h2 : CAT_1.cod C p2 = c) :
    isInjectionsFamily C c (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 p1 p2) := by
  have hF := pairMapsTo_isFn x1 x2 hp1 hp2
  refine ⟨hF, ?_⟩
  rw [th7 hC hp1 hp2, h1, h2]
  exact th1 hC.1 (pairMapsTo_isFn x1 x2 (h1 ▸ cod_mem hC hp1) (h2 ▸ cod_mem hC hp2))
    (mapsTo_isFunctionOf (h1 ▸ cod_mem hC hp1)) fun x hx => by
      rw [th2 hx]
      by_cases h12 : x1 = x2
      · subst h12
        have hxx : x = x1 := by rcases (TARSKI.def2 x1 x1 x).mp hx with rfl | rfl <;> rfl
        subst hxx; exact (FUNCT_4.th63 x x c c).2
      · rcases (TARSKI.def2 x1 x2 x).mp hx with rfl | rfl
        · exact (th3 h12).1
        · exact (th3 h12).2

/-- Mizar CAT_3:66: F Injections_family of b, I ∧ dom f = b → f * F Injections_family of cod f, I. -/
theorem th66 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {b I F f : TarskiSet.{u}}
    (hF : isInjectionsFamily C b I F) (hf : f ∈ C.carrier') (hdom : CAT_1.dom C f = b) :
    isInjectionsFamily C (CAT_1.cod C f) I (famCompL C I f F) := by
  have hcod : ∀ x, x ∈ I → CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x) := fun x hx =>
    hdom.trans (th62 hC hF hx).symm
  exact ⟨(famCompL_spec hC hf hF.1 hcod).1, (th17 hC hF.1 hf (hdom.symm ▸ hF.2)).2⟩

/-- Mizar CAT_3:67: F Injections_family of b, I ∧ doms F = cods G → F "*" G Injections_family of b, I. -/
theorem th67 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {b I F G : TarskiSet.{u}}
    (hF : isInjectionsFamily C b I F) (hG : FUNCT_2.isFunctionOf G I C.carrier')
    (hdc : doms C I F = cods C I G) :
    isInjectionsFamily C b I (famComp C I F G) := by
  have ⟨_, hvdF⟩ := doms_spec hC hF.1
  have ⟨_, hvcG⟩ := cods_spec hC hG
  have hpt : ∀ x, x ∈ I → CAT_1.dom C (FUNCT_1.apply F x) = CAT_1.cod C (FUNCT_1.apply G x) := fun x hx => by
    rw [← hvdF x hx, ← hvcG x hx, hdc]
  exact ⟨(famComp_spec hC hF.1 hG hpt).1, (th18 hC hF.1 hG hdc).2.trans hF.2⟩

/-- Mizar CAT_3:68: F Projections_family of c, I ↔ F opp Injections_family of c opp, I. -/
theorem th68 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c I F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    isProjectionsFamily C c I F ↔
      isInjectionsFamily (OPPCAT_1.oppCat C) (OPPCAT_1.objOpp C c) I (famOpp C I F) := by
  unfold isProjectionsFamily isInjectionsFamily
  rw [cods_famOpp hC hF]
  exact ⟨fun ⟨_, h⟩ => ⟨hF, h⟩, fun ⟨_, h⟩ => ⟨hF, h⟩⟩

/-- Mizar CAT_3:69: F Injections_family of c, I in C opp ↔ opp F Projections_family of opp c, I in C. -/
theorem th69 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c I F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I (OPPCAT_1.oppCat C).carrier') :
    isInjectionsFamily (OPPCAT_1.oppCat C) c I F ↔
      isProjectionsFamily C (OPPCAT_1.oppObj C c) I (oppFam C I F) :=
  (th68 hC hF).symm

/-- Mizar CAT_3:70: for F Injections_family of dom f, I, (F opp) * (f opp) = (f * F) opp. -/
theorem th70 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {I F f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hF : isInjectionsFamily C (CAT_1.dom C f) I F) :
    famCompR (OPPCAT_1.oppCat C) I (famOpp C I F) (OPPCAT_1.morOpp C f) =
      famOpp C I (famCompL C I f F) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hcod : ∀ x, x ∈ I → CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x) := fun x hx =>
    (th62 hC hF hx).symm
  have hdomO : ∀ x, x ∈ I →
      CAT_1.dom (OPPCAT_1.oppCat C) (FUNCT_1.apply (famOpp C I F) x) =
      CAT_1.cod (OPPCAT_1.oppCat C) (OPPCAT_1.morOpp C f) := fun x hx => by
    change CAT_1.dom (OPPCAT_1.oppCat C) (FUNCT_1.apply F x) = CAT_1.cod (OPPCAT_1.oppCat C) f
    rw [OPPCAT_1.oppCat_dom hC (func_apply_mem hF.1 hC.2.1 hx), OPPCAT_1.oppCat_cod hC hf]
    exact (hcod x hx).symm
  have ⟨hL, hvL⟩ := famCompR_spec hCo (famOpp_spec C I F hF.1).1 hf hdomO
  have ⟨hR, hvR⟩ := famCompL_spec hC hf hF.1 hcod
  apply th1 hCo.2.1 hL (famOpp_spec C I _ hR).1
  intro x hx
  rw [hvL x hx]
  change CAT_1.comp (OPPCAT_1.oppCat C) (FUNCT_1.apply F x) f = FUNCT_1.apply (famCompL C I f F) x
  rw [hvR x hx]
  exact oppComp hC hf (func_apply_mem hF.1 hC.2.1 hx) (hcod x hx)

/-- Mizar CAT_3:def 17: c is_a_coproduct_wrt F. -/
def isCoproductWrt (C : CAT_1.CatStr.{u}) (c I F : TarskiSet.{u}) : Prop :=
  isInjectionsFamily C c I F ∧
  ∀ d, d ∈ C.carrier → ∀ F', isInjectionsFamily C d I F' →
    doms C I F = doms C I F' →
    ∃ h, h ∈ CAT_1.Hom C c d ∧
      ∀ k, k ∈ CAT_1.Hom C c d →
        ((∀ x, x ∈ I → CAT_1.comp C k (FUNCT_1.apply F x) = FUNCT_1.apply F' x) ↔ h = k)

/-- Mizar CAT_3:71: c is_a_product_wrt F in C ↔ c opp is_a_coproduct_wrt F opp in C opp. -/
theorem th71 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c I F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    isProductWrt C c I F ↔
      isCoproductWrt (OPPCAT_1.oppCat C) (OPPCAT_1.objOpp C c) I (famOpp C I F) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  constructor
  · rintro ⟨hproj, huniv⟩
    refine ⟨(th68 hC hF).mp hproj, fun d hd F' hF' hdomEq => ?_⟩
    have hF'proj : isProjectionsFamily C d I F' := (th69 hC hF'.1).mp hF'
    have hcodEq : cods C I F = cods C I F' := by
      rw [← doms_famOpp hC hF, ← doms_famOpp hC hF'.1]; exact hdomEq
    rcases huniv d hd F' hF'proj hcodEq with ⟨h, hh, huniq⟩
    refine ⟨h, OPPCAT_1.homMorOpp_isMorphismOf hC hh, fun k hk => ?_⟩
    have hkC : k ∈ CAT_1.Hom C d c := OPPCAT_1.th15 hC hk
    rw [← huniq k hkC]
    constructor
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, _, hkc⟩ := CAT_1.mem_Hom.mp hkC
      have hcomp := oppComp hC hFx hkM ((th41 hC hproj hx).trans hkc.symm)
      rw [← hcomp]; exact hall x hx
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, _, hkc⟩ := CAT_1.mem_Hom.mp hkC
      have hcomp := oppComp hC hFx hkM ((th41 hC hproj hx).trans hkc.symm)
      change CAT_1.comp (OPPCAT_1.oppCat C) k (FUNCT_1.apply F x) = FUNCT_1.apply F' x
      rw [hcomp]; exact hall x hx
  · rintro ⟨hinj, huniv⟩
    have hproj : isProjectionsFamily C c I F := (th68 hC hF).mpr hinj
    refine ⟨hproj, fun d hd F' hF' hcodEq => ?_⟩
    have hF'inj : isInjectionsFamily (OPPCAT_1.oppCat C) d I F' := (th68 hC hF'.1).mp hF'
    have hdomEq : doms (OPPCAT_1.oppCat C) I (famOpp C I F) = doms (OPPCAT_1.oppCat C) I F' := by
      change doms (OPPCAT_1.oppCat C) I (famOpp C I F) = doms (OPPCAT_1.oppCat C) I (famOpp C I F')
      rw [doms_famOpp hC hF, doms_famOpp hC hF'.1]; exact hcodEq
    rcases huniv d hd F' hF'inj hdomEq with ⟨h, hh, huniq⟩
    have hhC : h ∈ CAT_1.Hom C d c := OPPCAT_1.th15 hC hh
    refine ⟨h, hhC, fun k hk => ?_⟩
    have hkO : k ∈ CAT_1.Hom (OPPCAT_1.oppCat C) c d := OPPCAT_1.homMorOpp_isMorphismOf hC hk
    rw [← huniq k hkO]
    constructor
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, _, hkc⟩ := CAT_1.mem_Hom.mp hk
      have hcomp := oppComp hC hFx hkM ((th41 hC hproj hx).trans hkc.symm)
      change CAT_1.comp (OPPCAT_1.oppCat C) k (FUNCT_1.apply F x) = FUNCT_1.apply F' x
      rw [hcomp]; exact hall x hx
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, _, hkc⟩ := CAT_1.mem_Hom.mp hk
      have hcomp := oppComp hC hFx hkM ((th41 hC hproj hx).trans hkc.symm)
      rw [← hcomp]; exact hall x hx


private theorem isCoproductWrt_iff_opp {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {c I F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F I C.carrier') :
    isCoproductWrt C c I F ↔ isProductWrt (OPPCAT_1.oppCat C) c I F := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  constructor
  · rintro ⟨hinj, huniv⟩
    have hproj : isProjectionsFamily (OPPCAT_1.oppCat C) c I F := by
      refine ⟨hF, ?_⟩
      change doms (OPPCAT_1.oppCat C) I (famOpp C I F) = FUNCOP_1.mapsTo I c
      rw [doms_famOpp hC hF]; exact hinj.2
    refine ⟨hproj, fun d hd F' hF' hcodEq => ?_⟩
    have hF'inj : isInjectionsFamily C d I F' := by
      refine ⟨hF'.1, ?_⟩
      rw [← doms_famOpp hC hF'.1]; exact hF'.2
    have hdomEq : doms C I F = doms C I F' := by
      rw [← cods_famOpp hC hF, ← cods_famOpp hC hF'.1]; exact hcodEq
    rcases huniv d hd F' hF'inj hdomEq with ⟨h, hh, huniq⟩
    refine ⟨h, OPPCAT_1.homMorOpp_isMorphismOf hC hh, fun k hk => ?_⟩
    have hkC : k ∈ CAT_1.Hom C c d := OPPCAT_1.th15 hC hk
    rw [← huniq k hkC]
    constructor
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, hkd, _⟩ := CAT_1.mem_Hom.mp hkC
      have hcomp := oppComp hC hkM hFx (hkd.trans (th62 hC hinj hx).symm)
      rw [← hcomp]; exact hall x hx
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, hkd, _⟩ := CAT_1.mem_Hom.mp hkC
      have hcomp := oppComp hC hkM hFx (hkd.trans (th62 hC hinj hx).symm)
      rw [hcomp]; exact hall x hx
  · rintro ⟨hproj, huniv⟩
    have hinj : isInjectionsFamily C c I F := by
      refine ⟨hF, ?_⟩
      rw [← doms_famOpp hC hF]; exact hproj.2
    refine ⟨hinj, fun d hd F' hF' hdomEq => ?_⟩
    have hF'proj : isProjectionsFamily (OPPCAT_1.oppCat C) d I F' := by
      refine ⟨hF'.1, ?_⟩
      change doms (OPPCAT_1.oppCat C) I (famOpp C I F') = FUNCOP_1.mapsTo I d
      rw [doms_famOpp hC hF'.1]; exact hF'.2
    have hcodEq : cods (OPPCAT_1.oppCat C) I F = cods (OPPCAT_1.oppCat C) I F' := by
      change cods (OPPCAT_1.oppCat C) I (famOpp C I F) = cods (OPPCAT_1.oppCat C) I (famOpp C I F')
      rw [cods_famOpp hC hF, cods_famOpp hC hF'.1]; exact hdomEq
    rcases huniv d hd F' hF'proj hcodEq with ⟨h, hh, huniq⟩
    have hhC : h ∈ CAT_1.Hom C c d := OPPCAT_1.th15 hC hh
    refine ⟨h, hhC, fun k hk => ?_⟩
    have hkO : k ∈ CAT_1.Hom (OPPCAT_1.oppCat C) d c := OPPCAT_1.homMorOpp_isMorphismOf hC hk
    rw [← huniq k hkO]
    constructor
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, hkd, _⟩ := CAT_1.mem_Hom.mp hk
      have hcomp := oppComp hC hkM hFx (hkd.trans (th62 hC hinj hx).symm)
      rw [hcomp]; exact hall x hx
    · intro hall x hx
      have hFx := func_apply_mem hF hC.2.1 hx
      have ⟨hkM, hkd, _⟩ := CAT_1.mem_Hom.mp hk
      have hcomp := oppComp hC hkM hFx (hkd.trans (th62 hC hinj hx).symm)
      rw [← hcomp]; exact hall x hx

private theorem oppCat_areIsomorphic {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    CAT_1.areIsomorphic (OPPCAT_1.oppCat C) a b ↔ CAT_1.areIsomorphic C a b := by
  constructor
  · rintro ⟨f, hf, hinv⟩
    have hfC : CAT_1.isMorphismOf C b a f := OPPCAT_1.th15 hC hf
    have hinvC : CAT_1.isInvertible C b a f := (OPPCAT_1.th24 hC hb ha hfC).mp ⟨hf, hinv⟩
    exact CAT_1.areIsomorphic_symm ⟨f, hfC, hinvC.2⟩
  · rintro ⟨f, hf, hinv⟩
    have hinvO := (OPPCAT_1.th24 hC ha hb hf).mpr ⟨hf, hinv⟩
    exact CAT_1.areIsomorphic_symm ⟨f, OPPCAT_1.homMorOpp_isMorphismOf hC hf, hinvO.2⟩

/-- Mizar CAT_3:72: uniqueness of coproducts up to isomorphism. -/
theorem th72 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c d I F F' : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hCc : isCoproductWrt C c I F) (hCd : isCoproductWrt C d I F')
    (hdom : doms C I F = doms C I F') :
    CAT_1.areIsomorphic C c d := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hPc := (isCoproductWrt_iff_opp hC hCc.1.1).mp hCc
  have hPd := (isCoproductWrt_iff_opp hC hCd.1.1).mp hCd
  have hcodO : cods (OPPCAT_1.oppCat C) I F = cods (OPPCAT_1.oppCat C) I F' := by
    change cods (OPPCAT_1.oppCat C) I (famOpp C I F) = cods (OPPCAT_1.oppCat C) I (famOpp C I F')
    rw [cods_famOpp hC hCc.1.1, cods_famOpp hC hCd.1.1]; exact hdom
  exact (oppCat_areIsomorphic hC hc hd).mp (th48 hCo hc hd hPc hPd hcodO)

/-- Mizar CAT_3:73: injections of a coproduct with nonempty pairwise hom-sets are coretractions. -/
theorem th73 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c I F x d f : TarskiSet.{u}}
    (hCop : isCoproductWrt C c I F)
    (hhom : ∀ x1 x2, x1 ∈ I → x2 ∈ I →
      CAT_1.Hom C (CAT_1.dom C (FUNCT_1.apply F x1)) (CAT_1.dom C (FUNCT_1.apply F x2)) ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ I) (hd : d = CAT_1.dom C (FUNCT_1.apply F x)) (hf : f = FUNCT_1.apply F x) :
    isCoretraction C d c f := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hP := (isCoproductWrt_iff_opp hC hCop.1.1).mp hCop
  have hFx := func_apply_mem hCop.1.1 hC.2.1 hx
  have hdC : d ∈ C.carrier := hd ▸ dom_mem hC hFx
  have hhomO : ∀ x1 x2, x1 ∈ I → x2 ∈ I →
      CAT_1.Hom (OPPCAT_1.oppCat C) (CAT_1.cod (OPPCAT_1.oppCat C) (FUNCT_1.apply F x1))
        (CAT_1.cod (OPPCAT_1.oppCat C) (FUNCT_1.apply F x2)) ≠ (∅ : TarskiSet.{u}) := by
    intro x1 x2 hx1 hx2
    rw [OPPCAT_1.oppCat_cod hC (func_apply_mem hCop.1.1 hC.2.1 hx1),
        OPPCAT_1.oppCat_cod hC (func_apply_mem hCop.1.1 hC.2.1 hx2),
        ← OPPCAT_1.th5 hC]
    exact hhom x2 x1 hx2 hx1
  have hdO : d = CAT_1.cod (OPPCAT_1.oppCat C) (FUNCT_1.apply F x) := by
    rw [OPPCAT_1.oppCat_cod hC hFx]; exact hd
  have hretO : isRetraction (OPPCAT_1.oppCat C) c d f := th49 hCo hP hhomO hx hdO hf
  exact (th34 hC hdC).mpr hretO

/-- Mizar CAT_3:74: composing a coproduct family on the left with an isomorphism yields a coproduct. -/
theorem th74 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b I F f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hCop : isCoproductWrt C a I F) (hinv : CAT_1.isInvertible C a b f) :
    isCoproductWrt C b I (famCompL C I f F) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have ⟨hfC, hfd, _⟩ := CAT_1.mem_Hom.mp hinv.1
  have hP := (isCoproductWrt_iff_opp hC hCop.1.1).mp hCop
  have hinvO := (OPPCAT_1.th24 hC ha hb hinv.1).mpr hinv
  have hPb : isProductWrt (OPPCAT_1.oppCat C) b I (famCompR (OPPCAT_1.oppCat C) I F f) :=
    th51 hCo ha hb hP hinvO
  have hEq : famCompR (OPPCAT_1.oppCat C) I F f = famCompL C I f F :=
    th70 hC hfC (hfd.symm ▸ hCop.1)
  rw [hEq] at hPb
  have hcod : ∀ x, x ∈ I → CAT_1.dom C f = CAT_1.cod C (FUNCT_1.apply F x) := fun x hx =>
    hfd.trans (th62 hC hCop.1 hx).symm
  exact (isCoproductWrt_iff_opp hC (famCompL_spec hC hfC hCop.1.1 hcod).1).mpr hPb

/-- Mizar CAT_3:75: a is_a_coproduct_wrt F (over I = ∅) ↔ a is initial. -/
theorem th75 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a F : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hF : FUNCT_2.isFunctionOf F (∅ : TarskiSet.{u}) C.carrier') :
    isCoproductWrt C a (∅ : TarskiSet.{u}) F ↔ CAT_1.isInitial C a := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  rw [isCoproductWrt_iff_opp hC hF, th50 hCo ha hF, ← OPPCAT_1.th25 hC]

/-- Mizar CAT_3:76: a is_a_coproduct_wrt (y .--> id a). -/
theorem th76 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a y : TarskiSet.{u}}
    (ha : a ∈ C.carrier) :
    isCoproductWrt C a (TARSKI.singleton y) (FUNCOP_1.mapsTo (TARSKI.singleton y) (CAT_1.idM C a)) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hF : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo (TARSKI.singleton y) (CAT_1.idM C a))
      (TARSKI.singleton y) C.carrier' := mapsTo_isFunctionOf (idM_mem hC ha)
  rw [isCoproductWrt_iff_opp hC hF, oppIdM hC ha]
  exact th52 hCo ha

/-- Mizar CAT_3:77: a coproduct of initial objects is initial. -/
theorem th77 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a I F : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hCop : isCoproductWrt C a I F)
    (hinit : ∀ x, x ∈ I → CAT_1.isInitial C (CAT_1.dom C (FUNCT_1.apply F x))) :
    CAT_1.isInitial C a := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hP := (isCoproductWrt_iff_opp hC hCop.1.1).mp hCop
  have hterm : ∀ x, x ∈ I → CAT_1.isTerminal (OPPCAT_1.oppCat C) (CAT_1.cod (OPPCAT_1.oppCat C) (FUNCT_1.apply F x)) := by
    intro x hx
    rw [OPPCAT_1.oppCat_cod hC (func_apply_mem hCop.1.1 hC.2.1 hx)]
    exact (OPPCAT_1.th25 hC).mp (hinit x hx)
  exact (OPPCAT_1.th25 hC).mpr (th53 hCo ha hP hterm)

/-- Mizar CAT_3:def 18: c is_a_coproduct_wrt i1, i2 (binary coproduct). -/
def isCoproduct2 (C : CAT_1.CatStr.{u}) (c i1 i2 : TarskiSet.{u}) : Prop :=
  i1 ∈ C.carrier' ∧ i2 ∈ C.carrier' ∧ CAT_1.cod C i1 = c ∧ CAT_1.cod C i2 = c ∧
  ∀ d, d ∈ C.carrier → ∀ f g,
    f ∈ CAT_1.Hom C (CAT_1.dom C i1) d → g ∈ CAT_1.Hom C (CAT_1.dom C i2) d →
    ∃ h, h ∈ CAT_1.Hom C c d ∧
      ∀ k, k ∈ CAT_1.Hom C c d →
        ((CAT_1.comp C k i1 = f ∧ CAT_1.comp C k i2 = g) ↔ h = k)

/-- Mizar CAT_3:78: c is_a_product_wrt p1, p2 in C ↔ c opp is_a_coproduct_wrt p1 opp, p2 opp in C opp. -/
theorem th78 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c p1 p2 : TarskiSet.{u}} :
    isProduct2 C c p1 p2 ↔
      isCoproduct2 (OPPCAT_1.oppCat C) (OPPCAT_1.objOpp C c) (OPPCAT_1.morOpp C p1) (OPPCAT_1.morOpp C p2) := by
  constructor
  · rintro ⟨hp1, hp2, hd1, hd2, huniv⟩
    refine ⟨hp1, hp2, (OPPCAT_1.oppCat_cod hC hp1).trans hd1, (OPPCAT_1.oppCat_cod hC hp2).trans hd2,
      fun d hd f g hf hg => ?_⟩
    rw [OPPCAT_1.oppCat_dom hC hp1] at hf
    rw [OPPCAT_1.oppCat_dom hC hp2] at hg
    have hfC : f ∈ CAT_1.Hom C d (CAT_1.cod C p1) := OPPCAT_1.th15 hC hf
    have hgC : g ∈ CAT_1.Hom C d (CAT_1.cod C p2) := OPPCAT_1.th15 hC hg
    rcases huniv d hd f g hfC hgC with ⟨h, hh, huniq⟩
    refine ⟨h, OPPCAT_1.homMorOpp_isMorphismOf hC hh, fun k hk => ?_⟩
    have hkC : k ∈ CAT_1.Hom C d c := OPPCAT_1.th15 hC hk
    have ⟨hkM, _, hkc⟩ := CAT_1.mem_Hom.mp hkC
    rw [← huniq k hkC,
        oppComp hC hp1 hkM (hd1.trans hkc.symm),
        oppComp hC hp2 hkM (hd2.trans hkc.symm)]
  · rintro ⟨hp1, hp2, hc1, hc2, huniv⟩
    have hd1 : CAT_1.dom C p1 = c := (OPPCAT_1.oppCat_cod hC hp1).symm.trans hc1
    have hd2 : CAT_1.dom C p2 = c := (OPPCAT_1.oppCat_cod hC hp2).symm.trans hc2
    refine ⟨hp1, hp2, hd1, hd2, fun d hd f g hf hg => ?_⟩
    have hfO : f ∈ CAT_1.Hom (OPPCAT_1.oppCat C) (CAT_1.dom (OPPCAT_1.oppCat C) p1) d := by
      rw [OPPCAT_1.oppCat_dom hC hp1]; exact OPPCAT_1.homMorOpp_isMorphismOf hC hf
    have hgO : g ∈ CAT_1.Hom (OPPCAT_1.oppCat C) (CAT_1.dom (OPPCAT_1.oppCat C) p2) d := by
      rw [OPPCAT_1.oppCat_dom hC hp2]; exact OPPCAT_1.homMorOpp_isMorphismOf hC hg
    rcases huniv d hd f g hfO hgO with ⟨h, hh, huniq⟩
    have hhC : h ∈ CAT_1.Hom C d c := OPPCAT_1.th15 hC hh
    refine ⟨h, hhC, fun k hk => ?_⟩
    have hkO : k ∈ CAT_1.Hom (OPPCAT_1.oppCat C) c d := OPPCAT_1.homMorOpp_isMorphismOf hC hk
    have ⟨hkM, _, hkc⟩ := CAT_1.mem_Hom.mp hk
    rw [← huniq k hkO,
        oppComp hC hp1 hkM (hd1.trans hkc.symm),
        oppComp hC hp2 hkM (hd2.trans hkc.symm)]

private theorem isCoproduct2_iff_opp {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {c i1 i2 : TarskiSet.{u}} :
    isCoproduct2 C c i1 i2 ↔ isProduct2 (OPPCAT_1.oppCat C) c i1 i2 := by
  constructor
  · rintro ⟨hi1, hi2, hc1, hc2, huniv⟩
    refine ⟨hi1, hi2, (OPPCAT_1.oppCat_dom hC hi1).trans hc1, (OPPCAT_1.oppCat_dom hC hi2).trans hc2,
      fun d hd f g hf hg => ?_⟩
    rw [OPPCAT_1.oppCat_cod hC hi1] at hf
    rw [OPPCAT_1.oppCat_cod hC hi2] at hg
    have hfC : f ∈ CAT_1.Hom C (CAT_1.dom C i1) d := OPPCAT_1.th15 hC hf
    have hgC : g ∈ CAT_1.Hom C (CAT_1.dom C i2) d := OPPCAT_1.th15 hC hg
    rcases huniv d hd f g hfC hgC with ⟨h, hh, huniq⟩
    refine ⟨h, OPPCAT_1.homMorOpp_isMorphismOf hC hh, fun k hk => ?_⟩
    have hkC : k ∈ CAT_1.Hom C c d := OPPCAT_1.th15 hC hk
    have ⟨hkM, hkd, _⟩ := CAT_1.mem_Hom.mp hkC
    rw [← huniq k hkC,
        oppComp hC hkM hi1 (hkd.trans hc1.symm),
        oppComp hC hkM hi2 (hkd.trans hc2.symm)]
  · rintro ⟨hi1, hi2, hd1, hd2, huniv⟩
    have hc1 : CAT_1.cod C i1 = c := (OPPCAT_1.oppCat_dom hC hi1).symm.trans hd1
    have hc2 : CAT_1.cod C i2 = c := (OPPCAT_1.oppCat_dom hC hi2).symm.trans hd2
    refine ⟨hi1, hi2, hc1, hc2, fun d hd f g hf hg => ?_⟩
    have hfO : f ∈ CAT_1.Hom (OPPCAT_1.oppCat C) d (CAT_1.cod (OPPCAT_1.oppCat C) i1) := by
      rw [OPPCAT_1.oppCat_cod hC hi1]; exact OPPCAT_1.homMorOpp_isMorphismOf hC hf
    have hgO : g ∈ CAT_1.Hom (OPPCAT_1.oppCat C) d (CAT_1.cod (OPPCAT_1.oppCat C) i2) := by
      rw [OPPCAT_1.oppCat_cod hC hi2]; exact OPPCAT_1.homMorOpp_isMorphismOf hC hg
    rcases huniv d hd f g hfO hgO with ⟨h, hh, huniq⟩
    have hhC : h ∈ CAT_1.Hom C c d := OPPCAT_1.th15 hC hh
    refine ⟨h, hhC, fun k hk => ?_⟩
    have hkO : k ∈ CAT_1.Hom (OPPCAT_1.oppCat C) d c := OPPCAT_1.homMorOpp_isMorphismOf hC hk
    have ⟨hkM, hkd, _⟩ := CAT_1.mem_Hom.mp hk
    rw [← huniq k hkO,
        oppComp hC hkM hi1 (hkd.trans hc1.symm),
        oppComp hC hkM hi2 (hkd.trans hc2.symm)]

/-- Mizar CAT_3:79: for x1 ≠ x2, c is_a_coproduct_wrt i1, i2 ↔ c is_a_coproduct_wrt (x1, x2) --> (i1, i2). -/
theorem th79 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c x1 x2 i1 i2 : TarskiSet.{u}}
    (hne : x1 ≠ x2) (hi1 : i1 ∈ C.carrier') (hi2 : i2 ∈ C.carrier') :
    isCoproduct2 C c i1 i2 ↔
      isCoproductWrt C c (TARSKI.upair x1 x2) (FUNCT_4.pairMapsTo x1 x2 i1 i2) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  rw [isCoproduct2_iff_opp hC, isCoproductWrt_iff_opp hC (pairMapsTo_isFn x1 x2 hi1 hi2)]
  exact th54 hCo hne hi1 hi2

/-- Mizar CAT_3:80: binary coproducts of the same pair of objects are isomorphic. -/
theorem th80 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c d i1 i2 j1 j2 : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hCc : isCoproduct2 C c i1 i2) (hCd : isCoproduct2 C d j1 j2)
    (h1 : CAT_1.dom C i1 = CAT_1.dom C j1) (h2 : CAT_1.dom C i2 = CAT_1.dom C j2) :
    CAT_1.areIsomorphic C c d := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hPc := (isCoproduct2_iff_opp hC).mp hCc
  have hPd := (isCoproduct2_iff_opp hC).mp hCd
  have hc1 : CAT_1.cod (OPPCAT_1.oppCat C) i1 = CAT_1.cod (OPPCAT_1.oppCat C) j1 := by
    rw [OPPCAT_1.oppCat_cod hC hCc.1, OPPCAT_1.oppCat_cod hC hCd.1]; exact h1
  have hc2 : CAT_1.cod (OPPCAT_1.oppCat C) i2 = CAT_1.cod (OPPCAT_1.oppCat C) j2 := by
    rw [OPPCAT_1.oppCat_cod hC hCc.2.1, OPPCAT_1.oppCat_cod hC hCd.2.1]; exact h2
  exact (oppCat_areIsomorphic hC hc hd).mp (th56 hCo hc hd hPc hPd hc1 hc2)

/-- Mizar CAT_3:81: binary coproduct universal property in terms of typed Hom morphisms. -/
theorem th81 {C : CAT_1.CatStr.{u}} {a b c i1 i2 : TarskiSet.{u}}
    (hi1 : CAT_1.isMorphismOf C a c i1) (hi2 : CAT_1.isMorphismOf C b c i2) :
    isCoproduct2 C c i1 i2 ↔
      ∀ d, d ∈ C.carrier →
        CAT_1.Hom C a d ≠ (∅ : TarskiSet.{u}) → CAT_1.Hom C b d ≠ (∅ : TarskiSet.{u}) →
        CAT_1.Hom C c d ≠ (∅ : TarskiSet.{u}) ∧
        ∀ f g, CAT_1.isMorphismOf C a d f → CAT_1.isMorphismOf C b d g →
          ∃ h, CAT_1.isMorphismOf C c d h ∧
            ∀ k, CAT_1.isMorphismOf C c d k →
              ((CAT_1.comp C k i1 = f ∧ CAT_1.comp C k i2 = g) ↔ h = k) := by
  have ⟨hi1C, hi1d, hi1c⟩ := CAT_1.mem_Hom.mp hi1
  have ⟨hi2C, hi2d, hi2c⟩ := CAT_1.mem_Hom.mp hi2
  constructor
  · rintro ⟨_, _, _, _, huniv⟩ d hd had hbd
    rcases CAT_1.isMorphismOf_exists had with ⟨f0, hf0⟩
    rcases CAT_1.isMorphismOf_exists hbd with ⟨g0, hg0⟩
    rcases huniv d hd f0 g0 (hi1d.symm ▸ hf0) (hi2d.symm ▸ hg0) with ⟨h0, hh0, _⟩
    refine ⟨hom_nonempty_of_mem hh0, fun f g hf hg => huniv d hd f g (hi1d.symm ▸ hf) (hi2d.symm ▸ hg)⟩
  · intro hall
    refine ⟨hi1C, hi2C, hi1c, hi2c, fun d hd f g hf hg => ?_⟩
    have hf' : CAT_1.isMorphismOf C a d f := hi1d ▸ hf
    have hg' : CAT_1.isMorphismOf C b d g := hi2d ▸ hg
    exact (hall d hd (hom_nonempty_of_mem hf') (hom_nonempty_of_mem hg')).2 f g hf' hg'

/-- Mizar CAT_3:82: binary coproduct injections with nonempty Hom(a,b) and Hom(b,a) are coretractions. -/
theorem th82 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {a b c i1 i2 : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hi1 : CAT_1.isMorphismOf C a c i1) (hi2 : CAT_1.isMorphismOf C b c i2)
    (hCop : isCoproduct2 C c i1 i2)
    (hab : CAT_1.Hom C a b ≠ (∅ : TarskiSet.{u})) (hba : CAT_1.Hom C b a ≠ (∅ : TarskiSet.{u})) :
    isCoretraction C a c i1 ∧ isCoretraction C b c i2 := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hP := (isCoproduct2_iff_opp hC).mp hCop
  have habO : CAT_1.Hom (OPPCAT_1.oppCat C) a b ≠ (∅ : TarskiSet.{u}) := by
    rw [← OPPCAT_1.th5 hC]; exact hba
  have hbaO : CAT_1.Hom (OPPCAT_1.oppCat C) b a ≠ (∅ : TarskiSet.{u}) := by
    rw [← OPPCAT_1.th5 hC]; exact hab
  have ⟨hr1, hr2⟩ := th57 hCo ha hb (OPPCAT_1.homMorOpp_isMorphismOf hC hi1)
    (OPPCAT_1.homMorOpp_isMorphismOf hC hi2) hP habO hbaO
  exact ⟨(th34 hC ha).mpr hr1, (th34 hC hb).mpr hr2⟩

/-- Mizar CAT_3:83: if h(*)i1 = i1 and h(*)i2 = i2 for h : c → c, then h = id c. -/
theorem th83 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c i1 i2 h : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hCop : isCoproduct2 C c i1 i2)
    (hh : h ∈ CAT_1.Hom C c c) (h1 : CAT_1.comp C h i1 = i1) (h2 : CAT_1.comp C h i2 = i2) :
    h = CAT_1.idM C c := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hP := (isCoproduct2_iff_opp hC).mp hCop
  have ⟨hhM, hhd, _⟩ := CAT_1.mem_Hom.mp hh
  have h1O : CAT_1.comp (OPPCAT_1.oppCat C) i1 h = i1 := by
    rw [oppComp hC hhM hCop.1 (hhd.trans hCop.2.2.1.symm)]; exact h1
  have h2O : CAT_1.comp (OPPCAT_1.oppCat C) i2 h = i2 := by
    rw [oppComp hC hhM hCop.2.1 (hhd.trans hCop.2.2.2.1.symm)]; exact h2
  have heq := th58 hCo hc hP (OPPCAT_1.homMorOpp_isMorphismOf hC hh) h1O h2O
  rw [← oppIdM hC hc] at heq
  exact heq

/-- Mizar CAT_3:84: composing a binary coproduct with an isomorphism f : c → d yields a coproduct. -/
theorem th84 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c d i1 i2 f : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hCop : isCoproduct2 C c i1 i2) (hinv : CAT_1.isInvertible C c d f) :
    isCoproduct2 C d (CAT_1.comp C f i1) (CAT_1.comp C f i2) := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have ⟨hfC, hfd, _⟩ := CAT_1.mem_Hom.mp hinv.1
  have hP := (isCoproduct2_iff_opp hC).mp hCop
  have hinvO := (OPPCAT_1.th24 hC hc hd hinv.1).mpr hinv
  have hPd := th59 hCo hc hd hP hinvO
  rw [oppComp hC hfC hCop.1 (hfd.trans hCop.2.2.1.symm),
      oppComp hC hfC hCop.2.1 (hfd.trans hCop.2.2.2.1.symm)] at hPd
  exact (isCoproduct2_iff_opp hC).mpr hPd

/-- Mizar CAT_3:85: if c is coproduct of i1, i2 and dom i2 is initial, then dom i1 ≅ c. -/
theorem th85 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c i1 i2 : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hCop : isCoproduct2 C c i1 i2)
    (hinit : CAT_1.isInitial C (CAT_1.dom C i2)) :
    CAT_1.areIsomorphic C (CAT_1.dom C i1) c := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hP := (isCoproduct2_iff_opp hC).mp hCop
  have hterm : CAT_1.isTerminal (OPPCAT_1.oppCat C) (CAT_1.cod (OPPCAT_1.oppCat C) i2) := by
    rw [OPPCAT_1.oppCat_cod hC hCop.2.1]; exact (OPPCAT_1.th25 hC).mp hinit
  have hisoO := th60 hCo hc hP hterm
  rw [OPPCAT_1.oppCat_cod hC hCop.1] at hisoO
  exact CAT_1.areIsomorphic_symm ((oppCat_areIsomorphic hC hc (dom_mem hC hCop.1)).mp hisoO)

/-- Mizar CAT_3:86: if c is coproduct of i1, i2 and dom i1 is initial, then dom i2 ≅ c. -/
theorem th86 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {c i1 i2 : TarskiSet.{u}}
    (hc : c ∈ C.carrier) (hCop : isCoproduct2 C c i1 i2)
    (hinit : CAT_1.isInitial C (CAT_1.dom C i1)) :
    CAT_1.areIsomorphic C (CAT_1.dom C i2) c := by
  have hCo := OPPCAT_1.oppCat_isCategory hC
  have hP := (isCoproduct2_iff_opp hC).mp hCop
  have hterm : CAT_1.isTerminal (OPPCAT_1.oppCat C) (CAT_1.cod (OPPCAT_1.oppCat C) i1) := by
    rw [OPPCAT_1.oppCat_cod hC hCop.1]; exact (OPPCAT_1.th25 hC).mp hinit
  have hisoO := th61 hCo hc hP hterm
  rw [OPPCAT_1.oppCat_cod hC hCop.2.1] at hisoO
  exact CAT_1.areIsomorphic_symm ((oppCat_areIsomorphic hC hc (dom_mem hC hCop.2.1)).mp hisoO)

end CAT_3

end
