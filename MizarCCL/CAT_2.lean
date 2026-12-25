module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.GRAPH_1
public import MizarCCL.CAT_1

/-!
# CAT_2 — Subcategories and Products of Categories

Faithful translation of Mizar MML `CAT_2` (Czesław Byliński).
Covers constant functors (`B --> c`), functor domains `Funct(C, D)`,
subcategories, inclusion functors `incl(E)`, full subcategories,
product categories `[:C, D:]`, curried bifunctors `S ?- c` and `S -? c'`,
projection functors `pr1(C, D)`, `pr2(C, D)`, paired functors `<:T, T':>`,
product functors `[:T, T':]`, and all 41 non-canceled theorems
(`th5`–`th23`, `th25`, `th27`–`th41`, `th44`–`th45`, `th47`–`th48`, `th50`).
-/

@[expose] public section

namespace CAT_2

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_Funcs_iff {A B f : TarskiSet.{u}} (hB : B ≠ ∅) :
    f ∈ FUNCT_2.Funcs A B ↔ FUNCT_2.isFunctionOf f A B := by
  rw [FUNCT_2.def2]
  constructor
  · rintro ⟨g, hfn, rfl, hdom, hrng⟩
    have hrel : RELSET_1.isRelationOf f A B := by
      intro z hz
      rcases hfn.1 z hz with ⟨x, y, rfl⟩
      have hx : x ∈ A := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
      have hy : y ∈ B := hrng y ((RELAT_1.rng_iff f y).mpr ⟨x, hz⟩)
      exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hB⟩
  · intro hf
    exact ⟨f, hf.1.1, rfl, hf.2.1 hB, FUNCT_2.functionOf_rng_sub hf⟩

private theorem restrict_isFunction {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunction (RELAT_1.restrict f X) :=
  ⟨fun z hz => hf.1 z (RELAT_1.th59 z hz),
   fun x y1 y2 h1 h2 => hf.2 x y1 y2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩

private theorem restrict_apply_eq {f X x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) (hxX : x ∈ X) :
    FUNCT_1.apply (RELAT_1.restrict f X) x = FUNCT_1.apply f x := by
  have hr := restrict_isFunction (X := X) hf
  have hdom : x ∈ RELAT_1.dom (RELAT_1.restrict f X) := by
    rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hxX⟩
  have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ RELAT_1.restrict f X :=
    (RELAT_1.def11 f X x (FUNCT_1.apply f x)).mpr ⟨hxX, FUNCT_1.def2.1 hx⟩
  exact hr.2 x _ _ (FUNCT_1.def2.1 hdom) hpair

private theorem dom_eq_apply {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (f : TarskiSet.{u}) :
    CAT_1.dom C f = FUNCT_1.apply C.Source f :=
  GRAPH_1.def1 hC.2.1 hC.1 f

private theorem cod_eq_apply {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (f : TarskiSet.{u}) :
    CAT_1.cod C f = FUNCT_1.apply C.Target f :=
  GRAPH_1.def2 hC.2.1 hC.1 f

private theorem idM_inj {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (heq : CAT_1.idM C a = CAT_1.idM C b) : a = b := by
  have h1 := (CAT_1.mem_Hom.mp (CAT_1.th27 hC ha)).2.1
  have h2 := (CAT_1.mem_Hom.mp (CAT_1.th27 hC hb)).2.1
  rw [← h1, heq, h2]

theorem productFunc_isFunctionOf {f1 f2 X1 X2 Y1 Y2 : TarskiSet.{u}}
    (hY1 : Y1 ≠ ∅) (hY2 : Y2 ≠ ∅)
    (hf1 : FUNCT_2.isFunctionOf f1 X1 Y1) (hf2 : FUNCT_2.isFunctionOf f2 X2 Y2) :
    FUNCT_2.isFunctionOf (FUNCT_3.productFunc f1 f2)
      (ZFMISC_1.product X1 X2) (ZFMISC_1.product Y1 Y2) := by
  have hfun := FUNCT_3.productFunc_isFunction f1 f2
  have hdom : RELAT_1.dom (FUNCT_3.productFunc f1 f2) = ZFMISC_1.product X1 X2 := by
    rw [FUNCT_3.productFunc_dom, hf1.2.1 hY1, hf2.2.1 hY2]
  have hrel : RELSET_1.isRelationOf (FUNCT_3.productFunc f1 f2)
      (ZFMISC_1.product X1 X2) (ZFMISC_1.product Y1 Y2) := by
    intro z hz
    rcases hfun.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product X1 X2 := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    rcases (ZFMISC_1.def2 X1 X2 p).mp hp with ⟨x1, x2, hx1, hx2, rfl⟩
    have hy : y = TARSKI.pair (FUNCT_1.apply f1 x1) (FUNCT_1.apply f2 x2) := by
      have h1 := hfun.2 _ y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
      rw [h1]
      exact FUNCT_3.def8 (hf1.2.1 hY1 ▸ hx1) (hf2.2.1 hY2 ▸ hx2)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hp, ZFMISC_1.th87.mpr ⟨FUNCT_2.th5 hf1 hY1 hx1, FUNCT_2.th5 hf2 hY2 hx2⟩⟩
  have hYne : ZFMISC_1.product Y1 Y2 ≠ ∅ := by
    intro h
    have ⟨y1, hy1⟩ : ∃ y1, y1 ∈ Y1 :=
      Classical.byContradiction fun hn => hY1 (XBOOLE_0.empty_eq fun ⟨a, ha⟩ => hn ⟨a, ha⟩)
    have ⟨y2, hy2⟩ : ∃ y2, y2 ∈ Y2 :=
      Classical.byContradiction fun hn => hY2 (XBOOLE_0.empty_eq fun ⟨b, hb⟩ => hn ⟨b, hb⟩)
    have hp : TARSKI.pair y1 y2 ∈ ZFMISC_1.product Y1 Y2 := ZFMISC_1.th87.mpr ⟨hy1, hy2⟩
    rw [h] at hp; exact (XBOOLE_0.empty_iff _).mp hp
  exact ⟨⟨hfun, hrel⟩, fun _ => hdom, fun h => absurd h hYne⟩

-- ============================================================================
-- Section 1: Constant Functors and Functor Domains (Def1–Def3, Th5)
-- ============================================================================

/-- Mizar `CAT_2:def 1`: constant functor `B --> c = (the carrier' of B) --> (id c)`. -/
noncomputable def constFunctor (B C : CAT_1.CatStr.{u}) (c : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo B.carrier' (CAT_1.idM C c)

theorem constFunctor_isFunctor {B C : CAT_1.CatStr.{u}}
    (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {c : TarskiSet.{u}} (hc : c ∈ C.carrier) :
    CAT_1.isFunctor B C (constFunctor B C c) := by
  have hidC : CAT_1.idM C c ∈ C.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1
  have hfn : FUNCT_2.isFunctionOf (constFunctor B C c) B.carrier' C.carrier' :=
    FUNCOP_1.th45 B.carrier' C.carrier' (CAT_1.idM C c) hidC
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro b hb
    have hidB : CAT_1.idM B b ∈ B.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hb).1).1
    exact ⟨c, hc, FUNCOP_1.th7 hidB⟩
  · intro f hf
    have hdomB : CAT_1.dom B f ∈ B.carrier := CAT_1.dom_mem hB.1 hf
    have hcodB : CAT_1.cod B f ∈ B.carrier := CAT_1.cod_mem hB.1 hf
    have hidDom : CAT_1.idM B (CAT_1.dom B f) ∈ B.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hdomB).1).1
    have hidCod : CAT_1.idM B (CAT_1.cod B f) ∈ B.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hcodB).1).1
    unfold constFunctor
    rw [FUNCOP_1.th7 hidDom, FUNCOP_1.th7 hidCod, FUNCOP_1.th7 hf,
        (CAT_1.mem_Hom.mp (CAT_1.th27 hC hc)).2.1, (CAT_1.mem_Hom.mp (CAT_1.th27 hC hc)).2.2]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdom
    have hfg : CAT_1.comp B g f ∈ B.carrier' := CAT_1.comp_mem hdom
    unfold constFunctor
    rw [FUNCOP_1.th7 hfg, FUNCOP_1.th7 hg, FUNCOP_1.th7 hf]
    exact (CAT_1.th28 hC hc (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).symm

/-- Mizar `CAT_2:5`: `(Obj (B --> c)).b = c`. -/
theorem th5 {B C : CAT_1.CatStr.{u}}
    (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C)
    {c b : TarskiSet.{u}} (hc : c ∈ C.carrier) (hb : b ∈ B.carrier) :
    FUNCT_1.apply (CAT_1.Obj B C (constFunctor B C c)) b = c := by
  have hidB : CAT_1.idM B b ∈ B.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hb).1).1
  exact CAT_1.th67 hC (constFunctor_isFunctor hB hC hc) hb hc (FUNCOP_1.th7 hidB)

/-- Mizar `CAT_2:def 2`: `Funct(C, D)` — the set of all functors from `C` to `D`. -/
noncomputable def Funct (C D : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FUNCT_2.Funcs C.carrier' D.carrier')
    (fun T => CAT_1.isFunctor C D T))

theorem def2 {C D : CAT_1.CatStr.{u}} (hD : CAT_1.isCategory D) {x : TarskiSet.{u}} :
    x ∈ Funct C D ↔ CAT_1.isFunctor C D x := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation
    (FUNCT_2.Funcs C.carrier' D.carrier') (fun T => CAT_1.isFunctor C D T)) x
  constructor
  · intro h; exact (hsp.mp h).2
  · intro h; exact hsp.mpr ⟨(mem_Funcs_iff hD.2.1).mpr h.1, h⟩

theorem Funct_ne_empty {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) :
    Funct C D ≠ ∅ := by
  intro h
  have ⟨d, hd⟩ : ∃ d, d ∈ D.carrier :=
    Classical.byContradiction fun hne => hD.1 (XBOOLE_0.empty_eq fun ⟨d, hd⟩ => hne ⟨d, hd⟩)
  have hm : constFunctor C D d ∈ Funct C D := (def2 hD).mpr (constFunctor_isFunctor hC hD hd)
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

/-- Mizar `CAT_2:def 3`: `FUNCTOR-DOMAIN of C, D`. -/
def isFunctorDomain (C D F : TarskiSet.{u}) (C' D' : CAT_1.CatStr.{u}) : Prop :=
  let _ := (C, D)
  F ≠ ∅ ∧ ∀ x, x ∈ F → CAT_1.isFunctor C' D' x

theorem Funct_isFunctorDomain {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) :
    Funct C D ≠ ∅ ∧ ∀ x, x ∈ Funct C D → CAT_1.isFunctor C D x :=
  ⟨Funct_ne_empty hC hD, fun _ hx => (def2 hD).mp hx⟩

-- ============================================================================
-- Section 2: Subcategories and Inclusion Functors (Def4–Def6, Th6–Th22)
-- ============================================================================

/-- Mizar `CAT_2:def 4`: `E is Subcategory of C`. -/
def isSubcategory (E C : CAT_1.CatStr.{u}) : Prop :=
  CAT_1.isCategory E ∧
  E.carrier ⊆ C.carrier ∧
  (∀ a b, a ∈ E.carrier → b ∈ E.carrier → CAT_1.Hom E a b ⊆ CAT_1.Hom C a b) ∧
  E.Comp ⊆ C.Comp ∧
  (∀ a, a ∈ E.carrier → CAT_1.idM E a = CAT_1.idM C a)

/-- Mizar `CAT_2:6`: every object of a subcategory `E` of `C` is an object of `C`. -/
theorem th6 {E C : CAT_1.CatStr.{u}} (hsub : isSubcategory E C) {e : TarskiSet.{u}}
    (he : e ∈ E.carrier) : e ∈ C.carrier :=
  hsub.2.1 e he

/-- Mizar `CAT_2:7`: `the carrier' of E ⊆ the carrier' of C`. -/
theorem th7 {E C : CAT_1.CatStr.{u}} (hsub : isSubcategory E C) :
    E.carrier' ⊆ C.carrier' := by
  intro f hf
  have hd : CAT_1.dom E f ∈ E.carrier := CAT_1.dom_mem hsub.1.1 hf
  have hc : CAT_1.cod E f ∈ E.carrier := CAT_1.cod_mem hsub.1.1 hf
  have hfHom : f ∈ CAT_1.Hom E (CAT_1.dom E f) (CAT_1.cod E f) :=
    (CAT_1.mem_Hom).mpr ⟨hf, rfl, rfl⟩
  exact ((CAT_1.mem_Hom).mp (hsub.2.2.1 _ _ hd hc f hfHom)).1

/-- Mizar `CAT_2:8`: every morphism of `E` is a morphism of `C`. -/
theorem th8 {E C : CAT_1.CatStr.{u}} (hsub : isSubcategory E C) {f : TarskiSet.{u}}
    (hf : f ∈ E.carrier') : f ∈ C.carrier' :=
  th7 hsub f hf

/-- Mizar `CAT_2:9`: `dom_E f = dom_C f ∧ cod_E f = cod_C f`. -/
theorem th9 {E C : CAT_1.CatStr.{u}} (hsub : isSubcategory E C) {f : TarskiSet.{u}}
    (hf : f ∈ E.carrier') :
    CAT_1.dom E f = CAT_1.dom C f ∧ CAT_1.cod E f = CAT_1.cod C f := by
  have hd : CAT_1.dom E f ∈ E.carrier := CAT_1.dom_mem hsub.1.1 hf
  have hc : CAT_1.cod E f ∈ E.carrier := CAT_1.cod_mem hsub.1.1 hf
  have hfHom : f ∈ CAT_1.Hom E (CAT_1.dom E f) (CAT_1.cod E f) :=
    (CAT_1.mem_Hom).mpr ⟨hf, rfl, rfl⟩
  have ⟨_, hdom, hcod⟩ := (CAT_1.mem_Hom).mp (hsub.2.2.1 _ _ hd hc f hfHom)
  exact ⟨hdom.symm, hcod.symm⟩

/-- Mizar `CAT_2:10`: a morphism of `a, b` in `E` is a morphism of `a, b` in `C`. -/
theorem th10 {E C : CAT_1.CatStr.{u}} (hsub : isSubcategory E C)
    {a b f : TarskiSet.{u}} (ha : a ∈ E.carrier) (hb : b ∈ E.carrier)
    (hf : CAT_1.isMorphismOf E a b f) :
    CAT_1.isMorphismOf C a b f :=
  hsub.2.2.1 a b ha hb f hf

/-- Mizar `CAT_2:11`: composition in `E` agrees with composition in `C`. -/
theorem th11 {E C : CAT_1.CatStr.{u}} (_hC : CAT_1.isCategory C) (hsub : isSubcategory E C)
    {f g : TarskiSet.{u}} (hf : f ∈ E.carrier') (hg : g ∈ E.carrier')
    (hdom : CAT_1.dom E g = CAT_1.cod E f) :
    CAT_1.comp E g f = CAT_1.comp C g f := by
  have hEdom : TARSKI.pair g f ∈ RELAT_1.dom E.Comp :=
    (hsub.1.2.2.1 f g hf hg).mpr hdom
  have hpairE : TARSKI.pair (TARSKI.pair g f) (CAT_1.comp E g f) ∈ E.Comp :=
    FUNCT_1.def2.1 hEdom
  have hpairC : TARSKI.pair (TARSKI.pair g f) (CAT_1.comp E g f) ∈ C.Comp :=
    hsub.2.2.2.1 _ hpairE
  have hCdom : TARSKI.pair g f ∈ RELAT_1.dom C.Comp :=
    (RELAT_1.dom_iff C.Comp _).mpr ⟨_, hpairC⟩
  have hCfn := C.hComp.1
  exact hCfn.2 _ _ _ hpairC (FUNCT_1.def2.1 hCdom)

/-- Mizar `CAT_2:12`: `C is Subcategory of C`. -/
theorem th12 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) : isSubcategory C C :=
  ⟨hC, fun _ h => h, fun _ _ _ _ _ h => h, fun _ h => h, fun _ _ => rfl⟩

/-- Mizar `CAT_2:13`: `id E` is a functor from `E` to `C`. -/
theorem th13 {E C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hsub : isSubcategory E C) :
    CAT_1.isFunctor E C (RELAT_1.id E.carrier') := by
  have hid_fn : FUNCT_2.isFunctionOf (RELAT_1.id E.carrier') E.carrier' C.carrier' := by
    have hfun : FUNCT_1.isFunction (RELAT_1.id E.carrier') := ⟨RELAT_1.id_isRelation E.carrier', fun x y1 y2 h1 h2 => ((RELAT_1.def10 E.carrier' x y1).mp h1).2.symm.trans ((RELAT_1.def10 E.carrier' x y2).mp h2).2⟩
    have hdom : RELAT_1.dom (RELAT_1.id E.carrier') = E.carrier' := by
      apply TARSKI.extensionality; intro x; rw [RELAT_1.dom_iff]
      exact ⟨fun ⟨y, hy⟩ => ((RELAT_1.def10 _ _ _).mp hy).1, fun hx => ⟨x, (RELAT_1.def10 _ _ _).mpr ⟨hx, rfl⟩⟩⟩
    have hrel : RELSET_1.isRelationOf (RELAT_1.id E.carrier') E.carrier' C.carrier' := by
      intro z hz
      rcases hfun.1 z hz with ⟨x, y, rfl⟩
      have ⟨hx, hxy⟩ := (RELAT_1.def10 E.carrier' x y).mp hz
      rw [← hxy]
      exact ZFMISC_1.th87.mpr ⟨hx, th8 hsub hx⟩
    exact ⟨⟨hfun, hrel⟩, fun _ => hdom, fun h => absurd h hC.2.1⟩
  refine ⟨hid_fn, ?_, ?_, ?_⟩
  · intro a ha
    have hidE : CAT_1.idM E a ∈ E.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hsub.1.2.2.2.2.2.2 ha).1).1
    exact ⟨a, th6 hsub ha, (FUNCT_1.th18 hidE).trans (hsub.2.2.2.2 a ha)⟩
  · intro f hf
    have hdE := CAT_1.dom_mem hsub.1.1 hf
    have hcE := CAT_1.cod_mem hsub.1.1 hf
    have hidD := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hsub.1.2.2.2.2.2.2 hdE).1).1
    have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hsub.1.2.2.2.2.2.2 hcE).1).1
    rw [FUNCT_1.th18 hidD, FUNCT_1.th18 hidC, FUNCT_1.th18 hf,
        hsub.2.2.2.2 _ hdE, hsub.2.2.2.2 _ hcE, (th9 hsub hf).1, (th9 hsub hf).2]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdom
    have hdc := (hsub.1.2.2.1 f g hf hg).mp hdom
    have hfg := CAT_1.comp_mem hdom
    rw [FUNCT_1.th18 hfg, FUNCT_1.th18 hg, FUNCT_1.th18 hf]
    exact th11 hC hsub hf hg hdc

/-- Mizar `CAT_2:def 5`: `incl(E) = id E` as a functor `E → C`. -/
noncomputable def incl (E : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  RELAT_1.id E.carrier'

/-- Mizar `CAT_2:14`: `(Obj incl E).a = a`. -/
theorem th14 {E C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hsub : isSubcategory E C)
    {a : TarskiSet.{u}} (ha : a ∈ E.carrier) :
    FUNCT_1.apply (CAT_1.Obj E C (incl E)) a = a := by
  have hidE : CAT_1.idM E a ∈ E.carrier' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hsub.1.2.2.2.2.2.2 ha).1).1
  exact CAT_1.th67 hC (th13 hC hsub) ha (th6 hsub ha)
    ((FUNCT_1.th18 hidE).trans (hsub.2.2.2.2 a ha))

/-- Mizar `CAT_2:15`: `(incl E).a = a` (object application). -/
theorem th15 {E C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hsub : isSubcategory E C)
    {a : TarskiSet.{u}} (ha : a ∈ E.carrier) :
    CAT_1.objApply E C (incl E) a = a :=
  th14 hC hsub ha

/-- Mizar `CAT_2:16`: `incl E` is faithful. -/
theorem th16 {E C : CAT_1.CatStr.{u}} (hsub : isSubcategory E C) :
    CAT_1.isFaithful E C (incl E) := by
  intro _ _ _ _ _ _ hf hg heq
  have _ := hsub
  rw [incl, FUNCT_1.th18 (CAT_1.mem_Hom.mp hf).1, FUNCT_1.th18 (CAT_1.mem_Hom.mp hg).1] at heq
  exact heq

/-- Mizar `CAT_2:17`: `incl E` is full iff `∀ a b ∈ E, Hom_E(a, b) = Hom_C(a, b)`. -/
theorem th17 {E C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hsub : isSubcategory E C) :
    CAT_1.isFull E C (incl E) ↔
      ∀ a b, a ∈ E.carrier → b ∈ E.carrier → CAT_1.Hom E a b = CAT_1.Hom C a b := by
  constructor
  · intro hfull a b ha hb
    apply TARSKI.extensionality; intro g
    constructor
    · exact hsub.2.2.1 a b ha hb g
    · intro hgC
      have hgM : CAT_1.isMorphismOf C (CAT_1.objApply E C (incl E) a)
          (CAT_1.objApply E C (incl E) b) g := by
        rw [th15 hC hsub ha, th15 hC hsub hb]
        exact hgC
      rcases hfull a b ha hb g hgM with ⟨f, hfE, hfg⟩
      rw [incl, FUNCT_1.th18 (CAT_1.mem_Hom.mp hfE).1] at hfg
      rw [hfg]
      exact hfE
  · intro hhom a b ha hb g hgC
    rw [th15 hC hsub ha, th15 hC hsub hb] at hgC
    have hgE : CAT_1.isMorphismOf E a b g := by
      change g ∈ CAT_1.Hom E a b
      rw [hhom a b ha hb]; exact hgC
    exact ⟨g, hgE, (FUNCT_1.th18 (CAT_1.mem_Hom.mp hgE).1).symm⟩

/-- Mizar `CAT_2:def 6`: `E is full` subcategory of `C`. -/
def isFullSubcategory (E C : CAT_1.CatStr.{u}) : Prop :=
  isSubcategory E C ∧
  ∀ a b, a ∈ E.carrier → b ∈ E.carrier → CAT_1.Hom E a b = CAT_1.Hom C a b

/-- Mizar `CAT_2:18`: `E is full ↔ incl E is full`. -/
theorem th18 {E C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hsub : isSubcategory E C) :
    isFullSubcategory E C ↔ CAT_1.isFull E C (incl E) :=
  ⟨fun hf => (th17 hC hsub).mpr hf.2, fun hf => ⟨hsub, (th17 hC hsub).mp hf⟩⟩

/-- Set of morphisms of the full subcategory induced by `O ⊆ C.carrier`:
    `{f ∈ C.carrier' | dom f ∈ O ∧ cod f ∈ O}` (= `⋃ {Hom(a, b) | a ∈ O, b ∈ O}`). -/
noncomputable def fullSubcatMorphs (C : CAT_1.CatStr.{u}) (O : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation C.carrier'
    (fun f => CAT_1.dom C f ∈ O ∧ CAT_1.cod C f ∈ O))

theorem mem_fullSubcatMorphs_iff {C : CAT_1.CatStr.{u}} {O f : TarskiSet.{u}} :
    f ∈ fullSubcatMorphs C O ↔
      f ∈ C.carrier' ∧ CAT_1.dom C f ∈ O ∧ CAT_1.cod C f ∈ O :=
  Classical.choose_spec (XBOOLE_0.sch_separation C.carrier'
    (fun f => CAT_1.dom C f ∈ O ∧ CAT_1.cod C f ∈ O)) f

/-- Mizar `CAT_2:19`: for non-empty `O ⊆ C.carrier`, `fullSubcatMorphs C O` is a
    non-empty subset of `C.carrier'`. -/
theorem th19 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {O : TarskiSet.{u}} (hOne : O ≠ ∅) (hOsub : O ⊆ C.carrier) :
    fullSubcatMorphs C O ≠ ∅ ∧ fullSubcatMorphs C O ⊆ C.carrier' := by
  refine ⟨?_, fun f hf => (mem_fullSubcatMorphs_iff.mp hf).1⟩
  intro h
  have ⟨a, haO⟩ : ∃ a, a ∈ O :=
    Classical.byContradiction fun hne => hOne (XBOOLE_0.empty_eq fun ⟨a, ha⟩ => hne ⟨a, ha⟩)
  have haC := hOsub a haO
  have hid := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 haC).1
  have hm : CAT_1.idM C a ∈ fullSubcatMorphs C O :=
    mem_fullSubcatMorphs_iff.mpr ⟨hid.1, hid.2.1.symm ▸ haO, hid.2.2.symm ▸ haO⟩
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

/-- Mizar `CAT_2:20`: restricting `Source`, `Target`, `Comp` of `C` to `M = fullSubcatMorphs C O`
    gives well-typed functions `M → O` and a partial function `[:M, M:] ⇀ M`. -/
theorem th20 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {O : TarskiSet.{u}} (hOne : O ≠ ∅) (hOsub : O ⊆ C.carrier) :
    let M := fullSubcatMorphs C O
    FUNCT_2.isFunctionOf (RELAT_1.restrict C.Source M) M O ∧
    FUNCT_2.isFunctionOf (RELAT_1.restrict C.Target M) M O ∧
    PARTFUN1.isPartFunc (RELAT_1.restrict C.Comp (ZFMISC_1.product M M))
      (ZFMISC_1.product M M) M := by
  intro M
  have ⟨_, hMsub⟩ := th19 hC hOne hOsub
  have hSdom : RELAT_1.dom (RELAT_1.restrict C.Source M) = M := by
    rw [RELAT_1.th61, C.source_fun.2.1 hC.1]
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hMsub
  have hTdom : RELAT_1.dom (RELAT_1.restrict C.Target M) = M := by
    rw [RELAT_1.th61, C.target_fun.2.1 hC.1]
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hMsub
  have hSfun := restrict_isFunction (X := M) C.source_fun.1.1
  have hTfun := restrict_isFunction (X := M) C.target_fun.1.1
  have hCfun := restrict_isFunction (X := ZFMISC_1.product M M) C.hComp.1
  refine ⟨⟨⟨hSfun, ?_⟩, fun _ => hSdom, fun h => absurd h hOne⟩,
          ⟨⟨hTfun, ?_⟩, fun _ => hTdom, fun h => absurd h hOne⟩,
          ⟨hCfun, ?_⟩⟩
  · intro z hz
    rcases hSfun.1 z hz with ⟨f, y, rfl⟩
    have ⟨hfM, hfS⟩ := (RELAT_1.def11 C.Source M f y).mp hz
    have hfC := (mem_fullSubcatMorphs_iff.mp hfM).1
    have hy : y = CAT_1.dom C f := by
      rw [dom_eq_apply hC]
      exact C.source_fun.1.1.2 f y _ hfS (FUNCT_1.def2.1 (C.source_fun.2.1 hC.1 ▸ hfC))
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hfM, (mem_fullSubcatMorphs_iff.mp hfM).2.1⟩
  · intro z hz
    rcases hTfun.1 z hz with ⟨f, y, rfl⟩
    have ⟨hfM, hfT⟩ := (RELAT_1.def11 C.Target M f y).mp hz
    have hfC := (mem_fullSubcatMorphs_iff.mp hfM).1
    have hy : y = CAT_1.cod C f := by
      rw [cod_eq_apply hC]
      exact C.target_fun.1.1.2 f y _ hfT (FUNCT_1.def2.1 (C.target_fun.2.1 hC.1 ▸ hfC))
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hfM, (mem_fullSubcatMorphs_iff.mp hfM).2.2⟩
  · intro z hz
    rcases hCfun.1 z hz with ⟨p, y, rfl⟩
    have ⟨hpMM, hpC⟩ := (RELAT_1.def11 C.Comp (ZFMISC_1.product M M) p y).mp hz
    rcases (ZFMISC_1.def2 M M p).mp hpMM with ⟨g, f, hgM, hfM, rfl⟩
    have hgC := (mem_fullSubcatMorphs_iff.mp hgM).1
    have hfC := (mem_fullSubcatMorphs_iff.mp hfM).1
    have hdom : TARSKI.pair g f ∈ RELAT_1.dom C.Comp := (RELAT_1.dom_iff C.Comp _).mpr ⟨y, hpC⟩
    have hy : y = CAT_1.comp C g f :=
      C.hComp.1.2 _ y _ hpC (FUNCT_1.def2.1 hdom)
    have hgfC := CAT_1.comp_mem hdom
    have hdc := (hC.2.2.1 f g hfC hgC).mp hdom
    have htr := hC.2.2.2.1 f g hfC hgC hdc
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hpMM, mem_fullSubcatMorphs_iff.mpr
      ⟨hgfC, htr.1.symm ▸ (mem_fullSubcatMorphs_iff.mp hfM).2.1,
             htr.2.symm ▸ (mem_fullSubcatMorphs_iff.mp hgM).2.2⟩⟩

/-- Mizar `CAT_2:21`: `CatStr(# O, M, Source|M, Target|M, Comp||M #)` is a full subcategory of `C`. -/
theorem th21 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {O : TarskiSet.{u}} (hOne : O ≠ ∅) (hOsub : O ⊆ C.carrier)
    (B : CAT_1.CatStr.{u})
    (hBO : B.carrier = O)
    (hBM : B.carrier' = fullSubcatMorphs C O)
    (hBS : B.Source = RELAT_1.restrict C.Source (fullSubcatMorphs C O))
    (hBT : B.Target = RELAT_1.restrict C.Target (fullSubcatMorphs C O))
    (hBC : B.Comp = RELAT_1.restrict C.Comp (ZFMISC_1.product (fullSubcatMorphs C O) (fullSubcatMorphs C O))) :
    isFullSubcategory B C := by
  have ⟨hMne, hMsub⟩ := th19 hC hOne hOsub
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := by
    show B.carrier ≠ ∅; rw [hBO]; exact hOne
  have hBnv : ¬ STRUCT_0.isVoid B.toTwoSorted := by
    show B.carrier' ≠ ∅; rw [hBM]; exact hMne
  have hdomEq : ∀ f, f ∈ B.carrier' → CAT_1.dom B f = CAT_1.dom C f := by
    intro f hf
    have hfM : f ∈ fullSubcatMorphs C O := hBM ▸ hf
    rw [CAT_1.dom, GRAPH_1.def1 hBnv hBne f, hBS, dom_eq_apply hC]
    exact restrict_apply_eq C.source_fun.1.1
      (C.source_fun.2.1 hC.1 ▸ hMsub f hfM) hfM
  have hcodEq : ∀ f, f ∈ B.carrier' → CAT_1.cod B f = CAT_1.cod C f := by
    intro f hf
    have hfM : f ∈ fullSubcatMorphs C O := hBM ▸ hf
    rw [CAT_1.cod, GRAPH_1.def2 hBnv hBne f, hBT, cod_eq_apply hC]
    exact restrict_apply_eq C.target_fun.1.1
      (C.target_fun.2.1 hC.1 ▸ hMsub f hfM) hfM
  have hcompDom : ∀ f g, f ∈ B.carrier' → g ∈ B.carrier' →
      (TARSKI.pair g f ∈ RELAT_1.dom B.Comp ↔ CAT_1.dom B g = CAT_1.cod B f) := by
    intro f g hf hg
    have hfM : f ∈ fullSubcatMorphs C O := hBM ▸ hf
    have hgM : g ∈ fullSubcatMorphs C O := hBM ▸ hg
    rw [hBC, RELAT_1.th61, XBOOLE_0.def4, hdomEq g hg, hcodEq f hf]
    constructor
    · intro ⟨h1, _⟩; exact (hC.2.2.1 f g (hMsub f hfM) (hMsub g hgM)).mp h1
    · intro h; exact ⟨(hC.2.2.1 f g (hMsub f hfM) (hMsub g hgM)).mpr h, ZFMISC_1.th87.mpr ⟨hgM, hfM⟩⟩
  have hcompEq : ∀ f g, f ∈ B.carrier' → g ∈ B.carrier' →
      CAT_1.dom B g = CAT_1.cod B f → CAT_1.comp B g f = CAT_1.comp C g f := by
    intro f g hf hg hdc
    have hfM : f ∈ fullSubcatMorphs C O := hBM ▸ hf
    have hgM : g ∈ fullSubcatMorphs C O := hBM ▸ hg
    have hdomC : TARSKI.pair g f ∈ RELAT_1.dom C.Comp :=
      (hC.2.2.1 f g (hMsub f hfM) (hMsub g hgM)).mpr (hdomEq g hg ▸ hcodEq f hf ▸ hdc)
    unfold CAT_1.comp; rw [hBC]
    exact restrict_apply_eq C.hComp.1 hdomC (ZFMISC_1.th87.mpr ⟨hgM, hfM⟩)
  have hHomEq : ∀ a b, a ∈ B.carrier → b ∈ B.carrier → CAT_1.Hom B a b = CAT_1.Hom C a b := by
    intro a b ha hb
    apply TARSKI.extensionality; intro f
    rw [CAT_1.mem_Hom, CAT_1.mem_Hom]
    constructor
    · intro ⟨hf, hd, hc⟩
      exact ⟨hMsub f (hBM ▸ hf), hdomEq f hf ▸ hd, hcodEq f hf ▸ hc⟩
    · intro ⟨hfC, hd, hc⟩
      have hfM : f ∈ fullSubcatMorphs C O :=
        mem_fullSubcatMorphs_iff.mpr ⟨hfC, hd.symm ▸ (hBO ▸ ha), hc.symm ▸ (hBO ▸ hb)⟩
      have hfB : f ∈ B.carrier' := hBM.symm ▸ hfM
      exact ⟨hfB, (hdomEq f hfB).trans hd, (hcodEq f hfB).trans hc⟩
  have hBcat : CAT_1.isCategory B := by
    refine ⟨hBne, hBnv, hcompDom, ?_, ?_, ?_, ?_⟩
    · intro f g hf hg hdc
      have htr := hC.2.2.2.1 f g (hMsub f (hBM ▸ hf)) (hMsub g (hBM ▸ hg))
        (hdomEq g hg ▸ hcodEq f hf ▸ hdc)
      have hgfB : CAT_1.comp B g f ∈ B.carrier' :=
        CAT_1.comp_mem ((hcompDom f g hf hg).mpr hdc)
      rw [hdomEq _ hgfB, hcodEq _ hgfB, hcompEq f g hf hg hdc, hdomEq f hf, hcodEq g hg]
      exact htr
    · intro f g h hf hg hh hhg hgf
      have hfC := hMsub f (hBM ▸ hf)
      have hgC := hMsub g (hBM ▸ hg)
      have hhC := hMsub h (hBM ▸ hh)
      have hgfB : CAT_1.comp B g f ∈ B.carrier' :=
        CAT_1.comp_mem ((hcompDom f g hf hg).mpr hgf)
      have hhgB : CAT_1.comp B h g ∈ B.carrier' :=
        CAT_1.comp_mem ((hcompDom g h hg hh).mpr hhg)
      have htr1 := hC.2.2.2.1 f g hfC hgC (hdomEq g hg ▸ hcodEq f hf ▸ hgf)
      have htr2 := hC.2.2.2.1 g h hgC hhC (hdomEq h hh ▸ hcodEq g hg ▸ hhg)
      have hdom1 : CAT_1.dom B h = CAT_1.cod B (CAT_1.comp B g f) := by
        rw [hdomEq h hh, hcodEq _ hgfB, hcompEq f g hf hg hgf, htr1.2, ← hcodEq g hg, ← hdomEq h hh]
        exact hhg
      have hdom2 : CAT_1.dom B (CAT_1.comp B h g) = CAT_1.cod B f := by
        rw [hdomEq _ hhgB, hcompEq g h hg hh hhg, htr2.1, ← hdomEq g hg, hgf]
      rw [hcompEq _ h hgfB hh hdom1, hcompEq f g hf hg hgf,
          hcompEq f _ hf hhgB hdom2, hcompEq g h hg hh hhg]
      exact hC.2.2.2.2.1 f g h hfC hgC hhC
        (hdomEq h hh ▸ hcodEq g hg ▸ hhg) (hdomEq g hg ▸ hcodEq f hf ▸ hgf)
    · intro b hb
      rw [hHomEq b b hb hb]
      exact hC.2.2.2.2.2.1 b (hOsub b (hBO ▸ hb))
    · intro a ha
      have haC := hOsub a (hBO ▸ ha)
      have hid := CAT_1.idM_spec hC.2.2.2.2.2.2 haC
      have hidB : CAT_1.isMorphismOf B a a (CAT_1.idM C a) := by
        change CAT_1.idM C a ∈ CAT_1.Hom B a a; rw [hHomEq a a ha ha]; exact hid.1
      have hidBm := CAT_1.mem_Hom.mp hidB
      refine ⟨CAT_1.idM C a, hidB, fun b hb => ⟨?_, ?_⟩⟩
      · intro g hg
        have hgm := CAT_1.mem_Hom.mp hg
        rw [hcompEq _ g hidBm.1 hgm.1 (hgm.2.1.trans hidBm.2.2.symm)]
        exact (hid.2 b (hOsub b (hBO ▸ hb))).1 g (by change g ∈ CAT_1.Hom C a b; rw [← hHomEq a b ha hb]; exact hg)
      · intro f hf
        have hfm := CAT_1.mem_Hom.mp hf
        rw [hcompEq f _ hfm.1 hidBm.1 (hidBm.2.1.trans hfm.2.2.symm)]
        exact (hid.2 b (hOsub b (hBO ▸ hb))).2 f (by change f ∈ CAT_1.Hom C b a; rw [← hHomEq b a hb ha]; exact hf)
  have hidEq : ∀ a, a ∈ B.carrier → CAT_1.idM B a = CAT_1.idM C a := by
    intro a ha
    have haC := hOsub a (hBO ▸ ha)
    have hid := CAT_1.idM_spec hC.2.2.2.2.2.2 haC
    have hidB : CAT_1.isMorphismOf B a a (CAT_1.idM C a) := by
      change CAT_1.idM C a ∈ CAT_1.Hom B a a; rw [hHomEq a a ha ha]; exact hid.1
    have hidBm := CAT_1.mem_Hom.mp hidB
    exact (CAT_1.idM_unique hBcat.2.2.2.2.2.2 ha hidB (fun b hb => ⟨fun g hg => by
      have hgm := CAT_1.mem_Hom.mp hg
      rw [hcompEq _ g hidBm.1 hgm.1 (hgm.2.1.trans hidBm.2.2.symm)]
      exact (hid.2 b (hOsub b (hBO ▸ hb))).1 g (by change g ∈ CAT_1.Hom C a b; rw [← hHomEq a b ha hb]; exact hg),
      fun f hf => by
      have hfm := CAT_1.mem_Hom.mp hf
      rw [hcompEq f _ hfm.1 hidBm.1 (hidBm.2.1.trans hfm.2.2.symm)]
      exact (hid.2 b (hOsub b (hBO ▸ hb))).2 f (by change f ∈ CAT_1.Hom C b a; rw [← hHomEq b a hb ha]; exact hf)⟩)).symm
  exact ⟨⟨hBcat, fun x hx => hOsub x (hBO ▸ hx),
          fun a b ha hb => fun x hx => hHomEq a b ha hb ▸ hx,
          fun z hz => by rw [hBC] at hz; exact RELAT_1.th59 z hz,
          hidEq⟩, hHomEq⟩

/-- Mizar `CAT_2:22`: converse of `th21` — every full subcategory of `C` has
    `M = fullSubcatMorphs C O` and restricted `Source`, `Target`, `Comp`. -/
theorem th22 {C B : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    (hfull : isFullSubcategory B C) :
    B.carrier' = fullSubcatMorphs C B.carrier ∧
    B.Source = RELAT_1.restrict C.Source B.carrier' ∧
    B.Target = RELAT_1.restrict C.Target B.carrier' ∧
    B.Comp = RELAT_1.restrict C.Comp (ZFMISC_1.product B.carrier' B.carrier') := by
  have hsub := hfull.1
  have hBM : B.carrier' = fullSubcatMorphs C B.carrier := by
    apply TARSKI.extensionality; intro f
    rw [mem_fullSubcatMorphs_iff]
    constructor
    · intro hf
      have ⟨hd, hc⟩ := th9 hsub hf
      exact ⟨th8 hsub hf, hd ▸ CAT_1.dom_mem hsub.1.1 hf, hc ▸ CAT_1.cod_mem hsub.1.1 hf⟩
    · intro ⟨hfC, hdO, hcO⟩
      have hfHom : f ∈ CAT_1.Hom C (CAT_1.dom C f) (CAT_1.cod C f) :=
        (CAT_1.mem_Hom).mpr ⟨hfC, rfl, rfl⟩
      rw [← hfull.2 _ _ hdO hcO] at hfHom
      exact ((CAT_1.mem_Hom).mp hfHom).1
  have hBS : B.Source = RELAT_1.restrict C.Source B.carrier' := by
    have hdom1 := B.source_fun.2.1 hsub.1.1
    have hdom2 : RELAT_1.dom (RELAT_1.restrict C.Source B.carrier') = B.carrier' := by
      rw [RELAT_1.th61, C.source_fun.2.1 hC.1]
      rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 (th7 hsub)
    apply FUNCT_1.th2 B.source_fun.1.1
      (restrict_isFunction C.source_fun.1.1)
      (hdom1.trans hdom2.symm)
    intro f hf
    have hfB : f ∈ B.carrier' := hdom1 ▸ hf
    rw [restrict_apply_eq C.source_fun.1.1
      (C.source_fun.2.1 hC.1 ▸ th8 hsub hfB) hfB]
    rw [← dom_eq_apply hsub.1, ← dom_eq_apply hC]
    exact (th9 hsub hfB).1
  have hBT : B.Target = RELAT_1.restrict C.Target B.carrier' := by
    have hdom1 := B.target_fun.2.1 hsub.1.1
    have hdom2 : RELAT_1.dom (RELAT_1.restrict C.Target B.carrier') = B.carrier' := by
      rw [RELAT_1.th61, C.target_fun.2.1 hC.1]
      rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 (th7 hsub)
    apply FUNCT_1.th2 B.target_fun.1.1
      (restrict_isFunction C.target_fun.1.1)
      (hdom1.trans hdom2.symm)
    intro f hf
    have hfB : f ∈ B.carrier' := hdom1 ▸ hf
    rw [restrict_apply_eq C.target_fun.1.1
      (C.target_fun.2.1 hC.1 ▸ th8 hsub hfB) hfB]
    rw [← cod_eq_apply hsub.1, ← cod_eq_apply hC]
    exact (th9 hsub hfB).2
  have hBC : B.Comp = RELAT_1.restrict C.Comp (ZFMISC_1.product B.carrier' B.carrier') := by
    have hdomEq : RELAT_1.dom B.Comp =
        RELAT_1.dom (RELAT_1.restrict C.Comp (ZFMISC_1.product B.carrier' B.carrier')) := by
      rw [RELAT_1.th61]
      apply TARSKI.extensionality; intro p
      rw [XBOOLE_0.def4]
      constructor
      · intro hp
        rcases (RELAT_1.dom_iff B.Comp p).mp hp with ⟨y, hy⟩
        have hMM := (ZFMISC_1.th87.mp (B.hComp.2 _ hy)).1
        exact ⟨(RELAT_1.dom_iff C.Comp p).mpr ⟨y, hsub.2.2.2.1 _ hy⟩, hMM⟩
      · intro ⟨hpC, hpMM⟩
        rcases (ZFMISC_1.def2 B.carrier' B.carrier' p).mp hpMM with ⟨g, f, hg, hf, rfl⟩
        have hdcC := (hC.2.2.1 f g (th8 hsub hf) (th8 hsub hg)).mp hpC
        have hdcB : CAT_1.dom B g = CAT_1.cod B f := by
          rw [(th9 hsub hg).1, (th9 hsub hf).2]; exact hdcC
        exact (hsub.1.2.2.1 f g hf hg).mpr hdcB
    apply FUNCT_1.th2 B.hComp.1
      (restrict_isFunction C.hComp.1) hdomEq
    intro p hp
    have hp' : p ∈ RELAT_1.dom C.Comp ∩ ZFMISC_1.product B.carrier' B.carrier' := by
      rw [← RELAT_1.th61, ← hdomEq]; exact hp
    have ⟨hpC, hpMM⟩ := (XBOOLE_0.def4 _ _ _).mp hp'
    rcases (ZFMISC_1.def2 B.carrier' B.carrier' p).mp hpMM with ⟨g, f, hg, hf, rfl⟩
    rw [restrict_apply_eq C.hComp.1 hpC hpMM]
    exact th11 hC hsub hf hg ((hsub.1.2.2.1 f g hf hg).mp hp)
  exact ⟨hBM, hBS, hBT, hBC⟩

-- ============================================================================
-- Section 3: Product Categories [:C, D:] (Def7, Th23–Th33)
-- ============================================================================

private theorem prod_ne_empty {A B : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ≠ ∅) :
    ZFMISC_1.product A B ≠ ∅ := by
  intro h
  have ⟨a, ha⟩ : ∃ a, a ∈ A :=
    Classical.byContradiction fun hn => hA (XBOOLE_0.empty_eq fun ⟨a, ha⟩ => hn ⟨a, ha⟩)
  have ⟨b, hb⟩ : ∃ b, b ∈ B :=
    Classical.byContradiction fun hn => hB (XBOOLE_0.empty_eq fun ⟨b, hb⟩ => hn ⟨b, hb⟩)
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product A B := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  rw [h] at hp
  exact (XBOOLE_0.empty_iff _).mp hp

/-- Mizar `CAT_2:def 7`: product category `[:C, D:]`. -/
noncomputable def prodCat {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) : CAT_1.CatStr.{u} where
  carrier := ZFMISC_1.product C.carrier D.carrier
  carrier' := ZFMISC_1.product C.carrier' D.carrier'
  Source := FUNCT_3.productFunc C.Source D.Source
  Target := FUNCT_3.productFunc C.Target D.Target
  source_fun := productFunc_isFunctionOf hC.1 hD.1 C.source_fun D.source_fun
  target_fun := productFunc_isFunctionOf hC.1 hD.1 C.target_fun D.target_fun
  Comp := FUNCT_4.productPair C.Comp D.Comp
  hComp := FUNCT_4.th59 C.hComp D.hComp

private theorem prodCat_dom {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {f g : TarskiSet.{u}} (hf : f ∈ C.carrier') (hg : g ∈ D.carrier') :
    CAT_1.dom (prodCat hC hD) (TARSKI.pair f g) =
      TARSKI.pair (CAT_1.dom C f) (CAT_1.dom D g) := by
  have hne : ¬ STRUCT_0.isEmpty (prodCat hC hD).toOneSorted := prod_ne_empty hC.1 hD.1
  have hnv : ¬ STRUCT_0.isVoid (prodCat hC hD).toTwoSorted := prod_ne_empty hC.2.1 hD.2.1
  rw [CAT_1.dom, GRAPH_1.def1 hnv hne, dom_eq_apply hC, dom_eq_apply hD]
  exact FUNCT_3.def8 (C.source_fun.2.1 hC.1 ▸ hf) (D.source_fun.2.1 hD.1 ▸ hg)

private theorem prodCat_cod {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {f g : TarskiSet.{u}} (hf : f ∈ C.carrier') (hg : g ∈ D.carrier') :
    CAT_1.cod (prodCat hC hD) (TARSKI.pair f g) =
      TARSKI.pair (CAT_1.cod C f) (CAT_1.cod D g) := by
  have hne : ¬ STRUCT_0.isEmpty (prodCat hC hD).toOneSorted := prod_ne_empty hC.1 hD.1
  have hnv : ¬ STRUCT_0.isVoid (prodCat hC hD).toTwoSorted := prod_ne_empty hC.2.1 hD.2.1
  rw [CAT_1.cod, GRAPH_1.def2 hnv hne, cod_eq_apply hC, cod_eq_apply hD]
  exact FUNCT_3.def8 (C.target_fun.2.1 hC.1 ▸ hf) (D.target_fun.2.1 hD.1 ▸ hg)

/-- Registration: `[:C, D:]` is a `Category`. -/
theorem prodCat_isCategory {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) :
    CAT_1.isCategory (prodCat hC hD) := by
  have hne : ¬ STRUCT_0.isEmpty (prodCat hC hD).toOneSorted := prod_ne_empty hC.1 hD.1
  have hnv : ¬ STRUCT_0.isVoid (prodCat hC hD).toTwoSorted := prod_ne_empty hC.2.1 hD.2.1
  have hlike : CAT_1.isCategoryLike (prodCat hC hD) := by
    intro fg fg' hfg hfg'
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg').mp hfg' with ⟨f', g', hf', hg', rfl⟩
    change TARSKI.pair (TARSKI.pair f' g') (TARSKI.pair f g) ∈
      RELAT_1.dom (FUNCT_4.productPair C.Comp D.Comp) ↔ _
    rw [FUNCT_4.th54, prodCat_dom hC hD hf' hg', prodCat_cod hC hD hf hg,
        hC.2.2.1 f f' hf hf', hD.2.2.1 g g' hg hg']
    exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => XTUPLE_0.th1 h⟩
  have hcompPair : ∀ f f' g g', f ∈ C.carrier' → f' ∈ C.carrier' →
      g ∈ D.carrier' → g' ∈ D.carrier' →
      CAT_1.dom C f' = CAT_1.cod C f → CAT_1.dom D g' = CAT_1.cod D g →
      CAT_1.comp (prodCat hC hD) (TARSKI.pair f' g') (TARSKI.pair f g) =
        TARSKI.pair (CAT_1.comp C f' f) (CAT_1.comp D g' g) := by
    intro f f' g g' hf hf' hg hg' hdf hdg
    have hdom : TARSKI.pair (TARSKI.pair f' g') (TARSKI.pair f g) ∈
        RELAT_1.dom (FUNCT_4.productPair C.Comp D.Comp) :=
      (FUNCT_4.th54 _ _ _ _ _ _).mpr ⟨(hC.2.2.1 f f' hf hf').mpr hdf, (hD.2.2.1 g g' hg hg').mpr hdg⟩
    exact FUNCT_4.th55 hdom
  refine ⟨hne, hnv, hlike, ?_, ?_, ?_, ?_⟩
  · -- transitive
    intro fg fg' hfg hfg' hdc
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg').mp hfg' with ⟨f', g', hf', hg', rfl⟩
    rw [prodCat_dom hC hD hf' hg', prodCat_cod hC hD hf hg] at hdc
    have ⟨hdf, hdg⟩ := XTUPLE_0.th1 hdc
    have hf'f := CAT_1.comp_mem ((hC.2.2.1 f f' hf hf').mpr hdf)
    have hg'g := CAT_1.comp_mem ((hD.2.2.1 g g' hg hg').mpr hdg)
    have htrC := hC.2.2.2.1 f f' hf hf' hdf
    have htrD := hD.2.2.2.1 g g' hg hg' hdg
    rw [hcompPair f f' g g' hf hf' hg hg' hdf hdg,
        prodCat_dom hC hD hf'f hg'g, prodCat_cod hC hD hf'f hg'g,
        prodCat_dom hC hD hf hg, prodCat_cod hC hD hf' hg',
        htrC.1, htrC.2, htrD.1, htrD.2]
    exact ⟨rfl, rfl⟩
  · -- associative
    intro fg1 fg2 fg3 h1 h2 h3 h32 h21
    rcases (ZFMISC_1.def2 _ _ fg1).mp h1 with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg2).mp h2 with ⟨f2, g2, hf2, hg2, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg3).mp h3 with ⟨f3, g3, hf3, hg3, rfl⟩
    rw [prodCat_dom hC hD hf3 hg3, prodCat_cod hC hD hf2 hg2] at h32
    rw [prodCat_dom hC hD hf2 hg2, prodCat_cod hC hD hf1 hg1] at h21
    have ⟨hf32, hg32⟩ := XTUPLE_0.th1 h32
    have ⟨hf21, hg21⟩ := XTUPLE_0.th1 h21
    have hf21m := CAT_1.comp_mem ((hC.2.2.1 f1 f2 hf1 hf2).mpr hf21)
    have hg21m := CAT_1.comp_mem ((hD.2.2.1 g1 g2 hg1 hg2).mpr hg21)
    have hf32m := CAT_1.comp_mem ((hC.2.2.1 f2 f3 hf2 hf3).mpr hf32)
    have hg32m := CAT_1.comp_mem ((hD.2.2.1 g2 g3 hg2 hg3).mpr hg32)
    have htrC1 := hC.2.2.2.1 f1 f2 hf1 hf2 hf21
    have htrD1 := hD.2.2.2.1 g1 g2 hg1 hg2 hg21
    have htrC2 := hC.2.2.2.1 f2 f3 hf2 hf3 hf32
    have htrD2 := hD.2.2.2.1 g2 g3 hg2 hg3 hg32
    rw [hcompPair f1 f2 g1 g2 hf1 hf2 hg1 hg2 hf21 hg21,
        hcompPair _ f3 _ g3 hf21m hf3 hg21m hg3 (hf32.trans htrC1.2.symm) (hg32.trans htrD1.2.symm),
        hcompPair f2 f3 g2 g3 hf2 hf3 hg2 hg3 hf32 hg32,
        hcompPair f1 _ g1 _ hf1 hf32m hg1 hg32m (htrC2.1.trans hf21) (htrD2.1.trans hg21),
        hC.2.2.2.2.1 f1 f2 f3 hf1 hf2 hf3 hf32 hf21,
        hD.2.2.2.2.1 g1 g2 g3 hg1 hg2 hg3 hg32 hg21]
  · -- reflexive
    intro ab hab
    rcases (ZFMISC_1.def2 _ _ ab).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 ha).1
    have hidD := CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hb).1
    intro he
    have hm : TARSKI.pair (CAT_1.idM C a) (CAT_1.idM D b) ∈
        CAT_1.Hom (prodCat hC hD) (TARSKI.pair a b) (TARSKI.pair a b) :=
      CAT_1.mem_Hom.mpr ⟨ZFMISC_1.th87.mpr ⟨hidC.1, hidD.1⟩,
        by rw [prodCat_dom hC hD hidC.1 hidD.1, hidC.2.1, hidD.2.1],
        by rw [prodCat_cod hC hD hidC.1 hidD.1, hidC.2.2, hidD.2.2]⟩
    rw [he] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  · -- with_identities
    intro ab hab
    rcases (ZFMISC_1.def2 _ _ ab).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hidC := CAT_1.idM_spec hC.2.2.2.2.2.2 ha
    have hidD := CAT_1.idM_spec hD.2.2.2.2.2.2 hb
    have hidCm := CAT_1.mem_Hom.mp hidC.1
    have hidDm := CAT_1.mem_Hom.mp hidD.1
    have hidP : CAT_1.isMorphismOf (prodCat hC hD) (TARSKI.pair a b) (TARSKI.pair a b)
        (TARSKI.pair (CAT_1.idM C a) (CAT_1.idM D b)) :=
      CAT_1.mem_Hom.mpr ⟨ZFMISC_1.th87.mpr ⟨hidCm.1, hidDm.1⟩,
        by rw [prodCat_dom hC hD hidCm.1 hidDm.1, hidCm.2.1, hidDm.2.1],
        by rw [prodCat_cod hC hD hidCm.1 hidDm.1, hidCm.2.2, hidDm.2.2]⟩
    refine ⟨TARSKI.pair (CAT_1.idM C a) (CAT_1.idM D b), hidP, fun cd hcd => ?_⟩
    rcases (ZFMISC_1.def2 _ _ cd).mp hcd with ⟨c, d, hc, hd, rfl⟩
    constructor
    · intro fg hfg
      have hfgm := CAT_1.mem_Hom.mp hfg
      rcases (ZFMISC_1.def2 _ _ fg).mp hfgm.1 with ⟨f, g, hf, hg, rfl⟩
      rw [prodCat_dom hC hD hf hg] at hfgm
      rw [prodCat_cod hC hD hf hg] at hfgm
      have ⟨hfa, hgb⟩ := XTUPLE_0.th1 hfgm.2.1
      have ⟨hfc, hgd⟩ := XTUPLE_0.th1 hfgm.2.2
      rw [hcompPair _ f _ g hidCm.1 hf hidDm.1 hg (hfa.trans hidCm.2.2.symm) (hgb.trans hidDm.2.2.symm),
          (hidC.2 c hc).1 f (CAT_1.mem_Hom.mpr ⟨hf, hfa, hfc⟩),
          (hidD.2 d hd).1 g (CAT_1.mem_Hom.mpr ⟨hg, hgb, hgd⟩)]
    · intro fg hfg
      have hfgm := CAT_1.mem_Hom.mp hfg
      rcases (ZFMISC_1.def2 _ _ fg).mp hfgm.1 with ⟨f, g, hf, hg, rfl⟩
      rw [prodCat_dom hC hD hf hg] at hfgm
      rw [prodCat_cod hC hD hf hg] at hfgm
      have ⟨hfc, hgd⟩ := XTUPLE_0.th1 hfgm.2.1
      have ⟨hfa, hgb⟩ := XTUPLE_0.th1 hfgm.2.2
      rw [hcompPair f _ g _ hf hidCm.1 hg hidDm.1 (hidCm.2.1.trans hfa.symm) (hidDm.2.1.trans hgb.symm),
          (hidC.2 c hc).2 f (CAT_1.mem_Hom.mpr ⟨hf, hfc, hfa⟩),
          (hidD.2 d hd).2 g (CAT_1.mem_Hom.mpr ⟨hg, hgd, hgb⟩)]

/-- Mizar `CAT_2:23`: components of `[:C, D:]`. -/
theorem th23 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) :
    (prodCat hC hD).carrier = ZFMISC_1.product C.carrier D.carrier ∧
    (prodCat hC hD).carrier' = ZFMISC_1.product C.carrier' D.carrier' ∧
    (prodCat hC hD).Source = FUNCT_3.productFunc C.Source D.Source ∧
    (prodCat hC hD).Target = FUNCT_3.productFunc C.Target D.Target ∧
    (prodCat hC hD).Comp = FUNCT_4.productPair C.Comp D.Comp :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Mizar `CAT_2:25`: every object of `[:C, D:]` is a pair `[c, d]`. -/
theorem th25 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {cd : TarskiSet.{u}} (hcd : cd ∈ (prodCat hC hD).carrier) :
    ∃ c d, c ∈ C.carrier ∧ d ∈ D.carrier ∧ cd = TARSKI.pair c d :=
  (ZFMISC_1.def2 _ _ cd).mp hcd

/-- Mizar `CAT_2:27`: every morphism of `[:C, D:]` is a pair `[f, g]`. -/
theorem th27 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {fg : TarskiSet.{u}} (hfg : fg ∈ (prodCat hC hD).carrier') :
    ∃ f g, f ∈ C.carrier' ∧ g ∈ D.carrier' ∧ fg = TARSKI.pair f g :=
  (ZFMISC_1.def2 _ _ fg).mp hfg

/-- Mizar `CAT_2:28`: `dom [f, g] = [dom f, dom g] ∧ cod [f, g] = [cod f, cod g]`. -/
theorem th28 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {f g : TarskiSet.{u}} (hf : f ∈ C.carrier') (hg : g ∈ D.carrier') :
    CAT_1.dom (prodCat hC hD) (TARSKI.pair f g) = TARSKI.pair (CAT_1.dom C f) (CAT_1.dom D g) ∧
    CAT_1.cod (prodCat hC hD) (TARSKI.pair f g) = TARSKI.pair (CAT_1.cod C f) (CAT_1.cod D g) :=
  ⟨prodCat_dom hC hD hf hg, prodCat_cod hC hD hf hg⟩

/-- Mizar `CAT_2:29`: `dom f' = cod f ∧ dom g' = cod g → [f', g'] (*) [f, g] = [f' (*) f, g' (*) g]`. -/
theorem th29 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {f f' g g' : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hf' : f' ∈ C.carrier')
    (hg : g ∈ D.carrier') (hg' : g' ∈ D.carrier')
    (hdf : CAT_1.dom C f' = CAT_1.cod C f) (hdg : CAT_1.dom D g' = CAT_1.cod D g) :
    CAT_1.comp (prodCat hC hD) (TARSKI.pair f' g') (TARSKI.pair f g) =
      TARSKI.pair (CAT_1.comp C f' f) (CAT_1.comp D g' g) := by
  have hdom : TARSKI.pair (TARSKI.pair f' g') (TARSKI.pair f g) ∈
      RELAT_1.dom (FUNCT_4.productPair C.Comp D.Comp) :=
    (FUNCT_4.th54 _ _ _ _ _ _).mpr ⟨(hC.2.2.1 f f' hf hf').mpr hdf, (hD.2.2.1 g g' hg hg').mpr hdg⟩
  exact FUNCT_4.th55 hdom

/-- Mizar `CAT_2:30`: `dom [f', g'] = cod [f, g] → [f', g'] (*) [f, g] = [f' (*) f, g' (*) g]`. -/
theorem th30 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {f f' g g' : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hf' : f' ∈ C.carrier')
    (hg : g ∈ D.carrier') (hg' : g' ∈ D.carrier')
    (hdc : CAT_1.dom (prodCat hC hD) (TARSKI.pair f' g') =
           CAT_1.cod (prodCat hC hD) (TARSKI.pair f g)) :
    CAT_1.comp (prodCat hC hD) (TARSKI.pair f' g') (TARSKI.pair f g) =
      TARSKI.pair (CAT_1.comp C f' f) (CAT_1.comp D g' g) := by
  rw [prodCat_dom hC hD hf' hg', prodCat_cod hC hD hf hg] at hdc
  have ⟨hdf, hdg⟩ := XTUPLE_0.th1 hdc
  exact th29 hC hD hf hf' hg hg' hdf hdg

/-- Mizar `CAT_2:31`: `id [c, d] = [id c, id d]`. -/
theorem th31 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {c d : TarskiSet.{u}} (hc : c ∈ C.carrier) (hd : d ∈ D.carrier) :
    CAT_1.idM (prodCat hC hD) (TARSKI.pair c d) =
      TARSKI.pair (CAT_1.idM C c) (CAT_1.idM D d) := by
  have hCD := prodCat_isCategory hC hD
  have hidC := CAT_1.idM_spec hC.2.2.2.2.2.2 hc
  have hidD := CAT_1.idM_spec hD.2.2.2.2.2.2 hd
  have hidCm := CAT_1.mem_Hom.mp hidC.1
  have hidDm := CAT_1.mem_Hom.mp hidD.1
  have hidP : CAT_1.isMorphismOf (prodCat hC hD) (TARSKI.pair c d) (TARSKI.pair c d)
      (TARSKI.pair (CAT_1.idM C c) (CAT_1.idM D d)) :=
    CAT_1.mem_Hom.mpr ⟨ZFMISC_1.th87.mpr ⟨hidCm.1, hidDm.1⟩,
      by rw [prodCat_dom hC hD hidCm.1 hidDm.1, hidCm.2.1, hidDm.2.1],
      by rw [prodCat_cod hC hD hidCm.1 hidDm.1, hidCm.2.2, hidDm.2.2]⟩
  exact (CAT_1.idM_unique hCD.2.2.2.2.2.2 (ZFMISC_1.th87.mpr ⟨hc, hd⟩) hidP (fun ab hab => by
    rcases (ZFMISC_1.def2 _ _ ab).mp hab with ⟨a, b, ha, hb, rfl⟩
    refine ⟨fun fg hfg => ?_, fun fg hfg => ?_⟩
    · have hfgm := CAT_1.mem_Hom.mp hfg
      rcases (ZFMISC_1.def2 _ _ fg).mp hfgm.1 with ⟨f, g, hf, hg, rfl⟩
      rw [prodCat_dom hC hD hf hg, prodCat_cod hC hD hf hg] at hfgm
      have ⟨hfc, hgd⟩ := XTUPLE_0.th1 hfgm.2.1
      have ⟨hfa, hgb⟩ := XTUPLE_0.th1 hfgm.2.2
      rw [th29 hC hD hidCm.1 hf hidDm.1 hg (hfc.trans hidCm.2.2.symm) (hgd.trans hidDm.2.2.symm),
          (hidC.2 a ha).1 f (CAT_1.mem_Hom.mpr ⟨hf, hfc, hfa⟩),
          (hidD.2 b hb).1 g (CAT_1.mem_Hom.mpr ⟨hg, hgd, hgb⟩)]
    · have hfgm := CAT_1.mem_Hom.mp hfg
      rcases (ZFMISC_1.def2 _ _ fg).mp hfgm.1 with ⟨f, g, hf, hg, rfl⟩
      rw [prodCat_dom hC hD hf hg, prodCat_cod hC hD hf hg] at hfgm
      have ⟨hfa, hgb⟩ := XTUPLE_0.th1 hfgm.2.1
      have ⟨hfc, hgd⟩ := XTUPLE_0.th1 hfgm.2.2
      rw [th29 hC hD hf hidCm.1 hg hidDm.1 (hidCm.2.1.trans hfc.symm) (hidDm.2.1.trans hgd.symm),
          (hidC.2 a ha).2 f (CAT_1.mem_Hom.mpr ⟨hf, hfa, hfc⟩),
          (hidD.2 b hb).2 g (CAT_1.mem_Hom.mpr ⟨hg, hgb, hgd⟩)])).symm

/-- Mizar `CAT_2:32`: `Hom([c, d], [c', d']) = [:Hom(c, c'), Hom(d, d'):]`. -/
theorem th32 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {c c' d d' : TarskiSet.{u}} :
    CAT_1.Hom (prodCat hC hD) (TARSKI.pair c d) (TARSKI.pair c' d') =
      ZFMISC_1.product (CAT_1.Hom C c c') (CAT_1.Hom D d d') := by
  apply TARSKI.extensionality; intro fg
  rw [CAT_1.mem_Hom]
  constructor
  · intro ⟨hfg, hdom, hcod⟩
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    rw [prodCat_dom hC hD hf hg] at hdom
    rw [prodCat_cod hC hD hf hg] at hcod
    have ⟨hfc, hgd⟩ := XTUPLE_0.th1 hdom
    have ⟨hfc', hgd'⟩ := XTUPLE_0.th1 hcod
    exact ZFMISC_1.th87.mpr ⟨CAT_1.mem_Hom.mpr ⟨hf, hfc, hfc'⟩, CAT_1.mem_Hom.mpr ⟨hg, hgd, hgd'⟩⟩
  · intro hp
    rcases (ZFMISC_1.def2 _ _ fg).mp hp with ⟨f, g, hfH, hgH, rfl⟩
    have ⟨hf, hfc, hfc'⟩ := CAT_1.mem_Hom.mp hfH
    have ⟨hg, hgd, hgd'⟩ := CAT_1.mem_Hom.mp hgH
    exact ⟨ZFMISC_1.th87.mpr ⟨hf, hg⟩,
      by rw [prodCat_dom hC hD hf hg, hfc, hgd],
      by rw [prodCat_cod hC hD hf hg, hfc', hgd']⟩

/-- Mizar `CAT_2:33`: `[f, g]` is a morphism from `[c, d]` to `[c', d']`. -/
theorem th33 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {c c' d d' f g : TarskiSet.{u}}
    (hf : CAT_1.isMorphismOf C c c' f) (hg : CAT_1.isMorphismOf D d d' g) :
    CAT_1.isMorphismOf (prodCat hC hD) (TARSKI.pair c d) (TARSKI.pair c' d') (TARSKI.pair f g) := by
  change TARSKI.pair f g ∈ CAT_1.Hom (prodCat hC hD) (TARSKI.pair c d) (TARSKI.pair c' d')
  rw [th32 hC hD]
  exact ZFMISC_1.th87.mpr ⟨hf, hg⟩

-- ============================================================================
-- Section 4: Curried Bifunctors S ?- c and S -? c' (Def8–Def9, Th34–Th41)
-- ============================================================================

private theorem curry_apply_isFunctionOf {A B E S a : TarskiSet.{u}}
    (hB : B ≠ ∅) (hE : E ≠ ∅)
    (hS : FUNCT_2.isFunctionOf S (ZFMISC_1.product A B) E) (ha : a ∈ A) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply (FUNCT_5.curry S) a) B E := by
  have ⟨b0, hb0⟩ : ∃ b0, b0 ∈ B :=
    Classical.byContradiction fun hn => hB (XBOOLE_0.empty_eq fun ⟨b, hb⟩ => hn ⟨b, hb⟩)
  have hdomS : RELAT_1.dom S = ZFMISC_1.product A B := hS.2.1 hE
  have hpair0 : TARSKI.pair a b0 ∈ RELAT_1.dom S := hdomS.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb0⟩
  have haDom : a ∈ RELAT_1.dom (FUNCT_5.curry S) :=
    (FUNCT_5.def1 S).1.symm ▸ (XTUPLE_0.def4 (RELAT_1.dom S) a).mpr ⟨b0, hpair0⟩
  have hfun : FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_5.curry S) a) := FUNCT_5.th30 haDom
  have h31 := FUNCT_5.th31 hS.1.1 haDom rfl
  have hdom : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry S) a) = B := by
    apply TARSKI.extensionality; intro b
    rw [h31.1, FUNCT_5.currySliceDom_iff, hdomS]
    exact ⟨fun h => (ZFMISC_1.th87.mp h).2, fun hb => ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩
  have hrel : RELSET_1.isRelationOf (FUNCT_1.apply (FUNCT_5.curry S) a) B E := by
    intro z hz
    rcases hfun.1 z hz with ⟨b, y, rfl⟩
    have hb : b ∈ B := hdom ▸ (RELAT_1.dom_iff _ b).mpr ⟨y, hz⟩
    have hy : y = FUNCT_1.apply S (TARSKI.pair a b) :=
      (hfun.2 b y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hb))).trans (FUNCT_5.th69 hE hS ha hb).symm
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hb, FUNCT_2.th5 hS hE (ZFMISC_1.th87.mpr ⟨ha, hb⟩)⟩
  exact ⟨⟨hfun, hrel⟩, fun _ => hdom, fun h => absurd h hE⟩

private theorem curry'_apply_isFunctionOf {A B E S b : TarskiSet.{u}}
    (hA : A ≠ ∅) (hE : E ≠ ∅)
    (hS : FUNCT_2.isFunctionOf S (ZFMISC_1.product A B) E) (hb : b ∈ B) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply (FUNCT_5.curry' S) b) A E := by
  have ⟨a0, ha0⟩ : ∃ a0, a0 ∈ A :=
    Classical.byContradiction fun hn => hA (XBOOLE_0.empty_eq fun ⟨a, ha⟩ => hn ⟨a, ha⟩)
  have hdomS : RELAT_1.dom S = ZFMISC_1.product A B := hS.2.1 hE
  have hpair0 : TARSKI.pair a0 b ∈ RELAT_1.dom S := hdomS.symm ▸ ZFMISC_1.th87.mpr ⟨ha0, hb⟩
  have hbDom : b ∈ RELAT_1.dom (FUNCT_5.curry' S) := by
    rw [FUNCT_5.def3, (FUNCT_5.def1 _).1, XTUPLE_0.def4]
    exact ⟨a0, (FUNCT_4.th42 S a0 b).mp hpair0⟩
  have hfun : FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_5.curry' S) b) := FUNCT_5.th33 hbDom
  have h31 := FUNCT_5.th31 (FUNCT_4.swapDom_isFunction S) hbDom rfl
  have hdom : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry' S) b) = A := by
    apply TARSKI.extensionality; intro a
    rw [FUNCT_5.def3, h31.1, FUNCT_5.currySliceDom_iff, ← FUNCT_4.th42, hdomS]
    exact ⟨fun h => (ZFMISC_1.th87.mp h).1, fun ha => ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩
  have hrel : RELSET_1.isRelationOf (FUNCT_1.apply (FUNCT_5.curry' S) b) A E := by
    intro z hz
    rcases hfun.1 z hz with ⟨a, y, rfl⟩
    have ha : a ∈ A := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨y, hz⟩
    have hy : y = FUNCT_1.apply S (TARSKI.pair a b) :=
      (hfun.2 a y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ ha))).trans (FUNCT_5.th70 hE hS ha hb).symm
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨ha, FUNCT_2.th5 hS hE (ZFMISC_1.th87.mpr ⟨ha, hb⟩)⟩
  exact ⟨⟨hfun, hrel⟩, fun _ => hdom, fun h => absurd h hE⟩

/-- Mizar `CAT_2:34`: `(curry S).(id c)` is a functor from `C'` to `D`. -/
theorem th34 {C C' D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C') (hD : CAT_1.isCategory D)
    {S c : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hC hC') D S) (hc : c ∈ C.carrier) :
    CAT_1.isFunctor C' D (FUNCT_1.apply (FUNCT_5.curry S) (CAT_1.idM C c)) := by
  have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
  have hfn := curry_apply_isFunctionOf hC'.2.1 hD.2.1 hS.1 hidC.1
  have happ : ∀ f, f ∈ C'.carrier' →
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry S) (CAT_1.idM C c)) f =
        FUNCT_1.apply S (TARSKI.pair (CAT_1.idM C c) f) :=
    fun f hf => (FUNCT_5.th69 hD.2.1 hS.1 hidC.1 hf).symm
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro c' hc'
    have hidC' := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hc').1
    rw [happ _ hidC'.1, ← th31 hC hC' hc hc']
    exact hS.2.1 (TARSKI.pair c c') (ZFMISC_1.th87.mpr ⟨hc, hc'⟩)
  · intro f hf
    have hdom' := CAT_1.dom_mem hC'.1 hf
    have hcod' := CAT_1.cod_mem hC'.1 hf
    have hidDom' := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hdom').1
    have hidCod' := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hcod').1
    have hSf := hS.2.2.1 (TARSKI.pair (CAT_1.idM C c) f) (ZFMISC_1.th87.mpr ⟨hidC.1, hf⟩)
    rw [prodCat_dom hC hC' hidC.1 hf, prodCat_cod hC hC' hidC.1 hf,
        hidC.2.1, hidC.2.2, th31 hC hC' hc hdom', th31 hC hC' hc hcod'] at hSf
    rw [happ _ hidDom'.1, happ _ hidCod'.1, happ f hf]
    exact hSf
  · intro f g hf hg hdom
    have hdc := (hC'.2.2.1 f g hf hg).mp hdom
    have hgf := CAT_1.comp_mem hdom
    have hCC' := prodCat_isCategory hC hC'
    have hdomP : TARSKI.pair (TARSKI.pair (CAT_1.idM C c) g) (TARSKI.pair (CAT_1.idM C c) f) ∈
        RELAT_1.dom (prodCat hC hC').Comp := by
      rw [hCC'.2.2.1 _ _ (ZFMISC_1.th87.mpr ⟨hidC.1, hf⟩) (ZFMISC_1.th87.mpr ⟨hidC.1, hg⟩),
          prodCat_dom hC hC' hidC.1 hg, prodCat_cod hC hC' hidC.1 hf, hidC.2.1, hidC.2.2, hdc]
    have hcompP : CAT_1.comp (prodCat hC hC') (TARSKI.pair (CAT_1.idM C c) g)
        (TARSKI.pair (CAT_1.idM C c) f) = TARSKI.pair (CAT_1.idM C c) (CAT_1.comp C' g f) := by
      rw [th29 hC hC' hidC.1 hidC.1 hf hg (hidC.2.1.trans hidC.2.2.symm) hdc,
          CAT_1.th28 hC hc (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1]
    rw [happ _ hgf, happ g hg, happ f hf, ← hcompP]
    exact hS.2.2.2 _ _ (ZFMISC_1.th87.mpr ⟨hidC.1, hf⟩) (ZFMISC_1.th87.mpr ⟨hidC.1, hg⟩) hdomP

/-- Mizar `CAT_2:35`: `(curry' S).(id c')` is a functor from `C` to `D`. -/
theorem th35 {C C' D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C') (hD : CAT_1.isCategory D)
    {S c' : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hC hC') D S) (hc' : c' ∈ C'.carrier) :
    CAT_1.isFunctor C D (FUNCT_1.apply (FUNCT_5.curry' S) (CAT_1.idM C' c')) := by
  have hidC' := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hc').1
  have hfn := curry'_apply_isFunctionOf hC.2.1 hD.2.1 hS.1 hidC'.1
  have happ : ∀ f, f ∈ C.carrier' →
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry' S) (CAT_1.idM C' c')) f =
        FUNCT_1.apply S (TARSKI.pair f (CAT_1.idM C' c')) :=
    fun f hf => (FUNCT_5.th70 hD.2.1 hS.1 hf hidC'.1).symm
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro c hc
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
    rw [happ _ hidC.1, ← th31 hC hC' hc hc']
    exact hS.2.1 (TARSKI.pair c c') (ZFMISC_1.th87.mpr ⟨hc, hc'⟩)
  · intro f hf
    have hdom := CAT_1.dom_mem hC.1 hf
    have hcod := CAT_1.cod_mem hC.1 hf
    have hidDom := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdom).1
    have hidCod := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcod).1
    have hSf := hS.2.2.1 (TARSKI.pair f (CAT_1.idM C' c')) (ZFMISC_1.th87.mpr ⟨hf, hidC'.1⟩)
    rw [prodCat_dom hC hC' hf hidC'.1, prodCat_cod hC hC' hf hidC'.1,
        hidC'.2.1, hidC'.2.2, th31 hC hC' hdom hc', th31 hC hC' hcod hc'] at hSf
    rw [happ _ hidDom.1, happ _ hidCod.1, happ f hf]
    exact hSf
  · intro f g hf hg hdom
    have hdc := (hC.2.2.1 f g hf hg).mp hdom
    have hgf := CAT_1.comp_mem hdom
    have hCC' := prodCat_isCategory hC hC'
    have hdomP : TARSKI.pair (TARSKI.pair g (CAT_1.idM C' c')) (TARSKI.pair f (CAT_1.idM C' c')) ∈
        RELAT_1.dom (prodCat hC hC').Comp := by
      rw [hCC'.2.2.1 _ _ (ZFMISC_1.th87.mpr ⟨hf, hidC'.1⟩) (ZFMISC_1.th87.mpr ⟨hg, hidC'.1⟩),
          prodCat_dom hC hC' hg hidC'.1, prodCat_cod hC hC' hf hidC'.1, hidC'.2.1, hidC'.2.2, hdc]
    have hcompP : CAT_1.comp (prodCat hC hC') (TARSKI.pair g (CAT_1.idM C' c'))
        (TARSKI.pair f (CAT_1.idM C' c')) = TARSKI.pair (CAT_1.comp C g f) (CAT_1.idM C' c') := by
      rw [th29 hC hC' hf hg hidC'.1 hidC'.1 hdc (hidC'.2.1.trans hidC'.2.2.symm),
          CAT_1.th28 hC' hc' (CAT_1.idM_spec hC'.2.2.2.2.2.2 hc').1]
    rw [happ _ hgf, happ g hg, happ f hf, ← hcompP]
    exact hS.2.2.2 _ _ (ZFMISC_1.th87.mpr ⟨hf, hidC'.1⟩) (ZFMISC_1.th87.mpr ⟨hg, hidC'.1⟩) hdomP

/-- Mizar `CAT_2:def 8`: `S ?- c = (curry S).(id c)`. -/
noncomputable def curriedL (C : CAT_1.CatStr.{u}) (S c : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_5.curry S) (CAT_1.idM C c)

/-- Mizar `CAT_2:36`: `(S ?- c).f = S.(id c, f)`. -/
theorem th36 {C C' D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C') (hD : CAT_1.isCategory D)
    {S c f : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hC hC') D S) (hc : c ∈ C.carrier) (hf : f ∈ C'.carrier') :
    FUNCT_1.apply (curriedL C S c) f = FUNCT_1.apply S (TARSKI.pair (CAT_1.idM C c) f) :=
  (FUNCT_5.th69 hD.2.1 hS.1 (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1 hf).symm

/-- Mizar `CAT_2:37`: `(Obj (S ?- c)).c' = (Obj S).(c, c')`. -/
theorem th37 {C C' D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C') (hD : CAT_1.isCategory D)
    {S c c' : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hC hC') D S) (hc : c ∈ C.carrier) (hc' : c' ∈ C'.carrier) :
    FUNCT_1.apply (CAT_1.Obj C' D (curriedL C S c)) c' =
      FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') D S) (TARSKI.pair c c') := by
  have hCC' := prodCat_isCategory hC hC'
  have hObjMem : FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') D S) (TARSKI.pair c c') ∈ D.carrier :=
    FUNCT_2.th5 ((CAT_1.Obj_spec hD hS.2.1).1) hD.1 (ZFMISC_1.th87.mpr ⟨hc, hc'⟩)
  have hObjId : FUNCT_1.apply S (CAT_1.idM (prodCat hC hC') (TARSKI.pair c c')) =
      CAT_1.idM D (FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') D S) (TARSKI.pair c c')) :=
    CAT_1.th68 hD hS (ZFMISC_1.th87.mpr ⟨hc, hc'⟩)
  have hidC' := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hc').1
  refine CAT_1.th67 hD (th34 hC hC' hD hS hc) hc' hObjMem ?_
  rw [th36 hC hC' hD hS hc hidC'.1, ← th31 hC hC' hc hc']
  exact hObjId

/-- Mizar `CAT_2:def 9`: `S -? c' = (curry' S).(id c')`. -/
noncomputable def curriedR (C' : CAT_1.CatStr.{u}) (S c' : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_5.curry' S) (CAT_1.idM C' c')

/-- Mizar `CAT_2:38`: `(S -? c').f = S.(f, id c')`. -/
theorem th38 {C C' D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C') (hD : CAT_1.isCategory D)
    {S c' f : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hC hC') D S) (hc' : c' ∈ C'.carrier) (hf : f ∈ C.carrier') :
    FUNCT_1.apply (curriedR C' S c') f = FUNCT_1.apply S (TARSKI.pair f (CAT_1.idM C' c')) :=
  (FUNCT_5.th70 hD.2.1 hS.1 hf (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hc').1).1).symm

/-- Mizar `CAT_2:39`: `(Obj (S -? c')).c = (Obj S).(c, c')`. -/
theorem th39 {C C' D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C') (hD : CAT_1.isCategory D)
    {S c c' : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hC hC') D S) (hc : c ∈ C.carrier) (hc' : c' ∈ C'.carrier) :
    FUNCT_1.apply (CAT_1.Obj C D (curriedR C' S c')) c =
      FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') D S) (TARSKI.pair c c') := by
  have hCC' := prodCat_isCategory hC hC'
  have hObjMem : FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') D S) (TARSKI.pair c c') ∈ D.carrier :=
    FUNCT_2.th5 ((CAT_1.Obj_spec hD hS.2.1).1) hD.1 (ZFMISC_1.th87.mpr ⟨hc, hc'⟩)
  have hObjId : FUNCT_1.apply S (CAT_1.idM (prodCat hC hC') (TARSKI.pair c c')) =
      CAT_1.idM D (FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') D S) (TARSKI.pair c c')) :=
    CAT_1.th68 hD hS (ZFMISC_1.th87.mpr ⟨hc, hc'⟩)
  have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
  refine CAT_1.th67 hD (th35 hC hC' hD hS hc') hc hObjMem ?_
  rw [th38 hC hC' hD hS hc' hidC.1, ← th31 hC hC' hc hc']
  exact hObjId

/-- Mizar `CAT_2:40`: bifunctor construction from compatible families `L : C → Funct(B, D)`
    and `M : B → Funct(C, D)`. -/
theorem th40 {B C D : CAT_1.CatStr.{u}}
    (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {L M : TarskiSet.{u}}
    (hL : FUNCT_2.isFunctionOf L C.carrier (Funct B D))
    (hM : FUNCT_2.isFunctionOf M B.carrier (Funct C D))
    (hid : ∀ c b, c ∈ C.carrier → b ∈ B.carrier →
      FUNCT_1.apply (FUNCT_1.apply M b) (CAT_1.idM C c) =
        FUNCT_1.apply (FUNCT_1.apply L c) (CAT_1.idM B b))
    (hnat : ∀ f g, f ∈ B.carrier' → g ∈ C.carrier' →
      CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.cod B f)) g)
                   (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.dom C g)) f) =
      CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f)
                   (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g)) :
    ∃ S, CAT_1.isFunctor (prodCat hB hC) D S ∧
      ∀ f g, f ∈ B.carrier' → g ∈ C.carrier' →
        FUNCT_1.apply S (TARSKI.pair f g) =
          CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f)
                       (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g) := by
  have hLF : ∀ c, c ∈ C.carrier → CAT_1.isFunctor B D (FUNCT_1.apply L c) :=
    fun c hc => (def2 hD).mp (FUNCT_2.th5 hL (Funct_ne_empty hB hD) hc)
  have hMF : ∀ b, b ∈ B.carrier → CAT_1.isFunctor C D (FUNCT_1.apply M b) :=
    fun b hb => (def2 hD).mp (FUNCT_2.th5 hM (Funct_ne_empty hC hD) hb)
  have hLval : ∀ c f, c ∈ C.carrier → f ∈ B.carrier' →
      FUNCT_1.apply (FUNCT_1.apply L c) f ∈ D.carrier' :=
    fun c f hc hf => FUNCT_2.th5 (hLF c hc).1 hD.2.1 hf
  have hMval : ∀ b g, b ∈ B.carrier → g ∈ C.carrier' →
      FUNCT_1.apply (FUNCT_1.apply M b) g ∈ D.carrier' :=
    fun b g hb hg => FUNCT_2.th5 (hMF b hb).1 hD.2.1 hg
  have hcomp_ok : ∀ f g, f ∈ B.carrier' → g ∈ C.carrier' →
      CAT_1.dom D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f) =
        CAT_1.cod D (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g) := by
    intro f g hf hg
    have hdb := CAT_1.dom_mem hB.1 hf
    have hcc := CAT_1.cod_mem hC.1 hg
    have h1 := ((hLF _ hcc).2.2.1 f hf).1
    have h2 := ((hMF _ hdb).2.2.1 g hg).2
    have h3 : CAT_1.idM D (CAT_1.dom D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f)) =
        CAT_1.idM D (CAT_1.cod D (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g)) :=
      h1.symm.trans ((hid _ _ hcc hdb).symm.trans h2)
    exact idM_inj hD (CAT_1.dom_mem hD.1 (hLval _ f hcc hf))
      (CAT_1.cod_mem hD.1 (hMval _ g hdb hg)) h3
  have hcomp_ok' : ∀ f g, f ∈ B.carrier' → g ∈ C.carrier' →
      CAT_1.dom D (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.cod B f)) g) =
        CAT_1.cod D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.dom C g)) f) := by
    intro f g hf hg
    have hcb := CAT_1.cod_mem hB.1 hf
    have hdc := CAT_1.dom_mem hC.1 hg
    have h1 := ((hMF _ hcb).2.2.1 g hg).1
    have h2 := ((hLF _ hdc).2.2.1 f hf).2
    have h3 : CAT_1.idM D (CAT_1.dom D (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.cod B f)) g)) =
        CAT_1.idM D (CAT_1.cod D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.dom C g)) f)) :=
      h1.symm.trans ((hid _ _ hdc hcb).trans h2)
    exact idM_inj hD (CAT_1.dom_mem hD.1 (hMval _ g hcb hg))
      (CAT_1.cod_mem hD.1 (hLval _ f hdc hf)) h3
  rcases FUNCT_1.sch_Lambda (ZFMISC_1.product B.carrier' C.carrier')
    (fun p => CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C (XTUPLE_0.snd p))) (XTUPLE_0.fst p))
                           (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B (XTUPLE_0.fst p))) (XTUPLE_0.snd p)))
    with ⟨S, hSfn, hSdom, hSapp⟩
  have hSval : ∀ f g, f ∈ B.carrier' → g ∈ C.carrier' →
      FUNCT_1.apply S (TARSKI.pair f g) =
        CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f)
                     (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g) := by
    intro f g hf hg
    rw [hSapp _ (ZFMISC_1.th87.mpr ⟨hf, hg⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hSfun : FUNCT_2.isFunctionOf S (ZFMISC_1.product B.carrier' C.carrier') D.carrier' := by
    have hrel : RELSET_1.isRelationOf S (ZFMISC_1.product B.carrier' C.carrier') D.carrier' := by
      intro z hz
      rcases hSfn.1 z hz with ⟨p, y, rfl⟩
      have hp : p ∈ ZFMISC_1.product B.carrier' C.carrier' := hSdom ▸ (RELAT_1.dom_iff S p).mpr ⟨y, hz⟩
      rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨f, g, hf, hg, rfl⟩
      have hy : y = FUNCT_1.apply S (TARSKI.pair f g) :=
        hSfn.2 _ y _ hz (FUNCT_1.def2.1 (hSdom.symm ▸ hp))
      rw [hy, hSval f g hf hg]
      have hdomD : TARSKI.pair (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f)
          (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g) ∈ RELAT_1.dom D.Comp :=
        (hD.2.2.1 _ _ (hMval _ g (CAT_1.dom_mem hB.1 hf) hg)
                      (hLval _ f (CAT_1.cod_mem hC.1 hg) hf)).mpr (hcomp_ok f g hf hg)
      exact ZFMISC_1.th87.mpr ⟨hp, CAT_1.comp_mem hdomD⟩
    exact ⟨⟨hSfn, hrel⟩, fun _ => hSdom, fun h => absurd h hD.2.1⟩
  have hSid : ∀ b c, b ∈ B.carrier → c ∈ C.carrier →
      FUNCT_1.apply S (CAT_1.idM (prodCat hB hC) (TARSKI.pair b c)) =
        FUNCT_1.apply (FUNCT_1.apply L c) (CAT_1.idM B b) := by
    intro b c hb hc
    have hidB := CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hb).1
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
    rw [th31 hB hC hb hc, hSval _ _ hidB.1 hidC.1, hidC.2.2, hidB.2.1, hid c b hc hb]
    rcases (hLF c hc).2.1 b hb with ⟨d, hd, hLd⟩
    rw [hLd]
    exact CAT_1.th28 hD hd (CAT_1.idM_spec hD.2.2.2.2.2.2 hd).1
  refine ⟨S, ⟨hSfun, ?_, ?_, ?_⟩, hSval⟩
  · -- preserves identities
    intro bc hbc
    rcases (ZFMISC_1.def2 _ _ bc).mp hbc with ⟨b, c, hb, hc, rfl⟩
    rw [hSid b c hb hc]
    exact (hLF c hc).2.1 b hb
  · -- preserves dom and cod
    intro fg hfg
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    have hdb := CAT_1.dom_mem hB.1 hf
    have hcb := CAT_1.cod_mem hB.1 hf
    have hdc := CAT_1.dom_mem hC.1 hg
    have hcc := CAT_1.cod_mem hC.1 hg
    have htr := hD.2.2.2.1 _ _ (hMval _ g hdb hg) (hLval _ f hcc hf) (hcomp_ok f g hf hg)
    rw [prodCat_dom hB hC hf hg, prodCat_cod hB hC hf hg,
        hSid _ _ hdb hdc, hSid _ _ hcb hcc, hSval f g hf hg, htr.1, htr.2,
        ← hid _ _ hdc hdb]
    exact ⟨((hMF _ hdb).2.2.1 g hg).1, ((hLF _ hcc).2.2.1 f hf).2⟩
  · -- preserves composition
    intro fg1 fg2 hfg1 hfg2 hdomP
    rcases (ZFMISC_1.def2 _ _ fg1).mp hfg1 with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg2).mp hfg2 with ⟨f2, g2, hf2, hg2, rfl⟩
    have hBC := prodCat_isCategory hB hC
    have hdcP := (hBC.2.2.1 _ _ hfg1 hfg2).mp hdomP
    rw [prodCat_dom hB hC hf2 hg2, prodCat_cod hB hC hf1 hg1] at hdcP
    have ⟨hf21, hg21⟩ := XTUPLE_0.th1 hdcP
    have hdomB : TARSKI.pair f2 f1 ∈ RELAT_1.dom B.Comp := (hB.2.2.1 f1 f2 hf1 hf2).mpr hf21
    have hdomC : TARSKI.pair g2 g1 ∈ RELAT_1.dom C.Comp := (hC.2.2.1 g1 g2 hg1 hg2).mpr hg21
    have hf21m := CAT_1.comp_mem hdomB
    have hg21m := CAT_1.comp_mem hdomC
    have htrB := hB.2.2.2.1 f1 f2 hf1 hf2 hf21
    have htrC := hC.2.2.2.1 g1 g2 hg1 hg2 hg21
    have hdb1 := CAT_1.dom_mem hB.1 hf1
    have hcb1 := CAT_1.cod_mem hB.1 hf1
    have hcc1 := CAT_1.cod_mem hC.1 hg1
    have hcc2 := CAT_1.cod_mem hC.1 hg2
    rw [th29 hB hC hf1 hf2 hg1 hg2 hf21 hg21,
        hSval _ _ hf21m hg21m, htrC.2, htrB.1,
        (hLF _ hcc2).2.2.2 f1 f2 hf1 hf2 hdomB,
        (hMF _ hdb1).2.2.2 g1 g2 hg1 hg2 hdomC,
        hSval f2 g2 hf2 hg2, hSval f1 g1 hf1 hg1, hf21]
    -- Let a = L(cod g2)(f2), b = L(cod g2)(f1), c = M(dom f1)(g2), d = M(dom f1)(g1).
    -- Goal: (a * b) * (c * d) = (a * M(cod f1)(g2)) * (L(cod g1)(f1) * d).
    -- By nat(f1, g2) & hg21: b * c = M(cod f1)(g2) * L(cod g1)(f1)!
    let a := FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g2)) f2
    let b := FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g2)) f1
    let c := FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f1)) g2
    let d := FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f1)) g1
    let c' := FUNCT_1.apply (FUNCT_1.apply M (CAT_1.cod B f1)) g2
    let b' := FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g1)) f1
    change CAT_1.comp D (CAT_1.comp D a b) (CAT_1.comp D c d) =
      CAT_1.comp D (CAT_1.comp D a c') (CAT_1.comp D b' d)
    have ha : a ∈ D.carrier' := hLval _ f2 hcc2 hf2
    have hb : b ∈ D.carrier' := hLval _ f1 hcc2 hf1
    have hc : c ∈ D.carrier' := hMval _ g2 hdb1 hg2
    have hd : d ∈ D.carrier' := hMval _ g1 hdb1 hg1
    have hc' : c' ∈ D.carrier' := hMval _ g2 hcb1 hg2
    have hb' : b' ∈ D.carrier' := hLval _ f1 hcc1 hf1
    have hab : CAT_1.dom D a = CAT_1.cod D b := by
      have h1 := ((hLF _ hcc2).2.2.1 f2 hf2).1
      have h2 := ((hLF _ hcc2).2.2.1 f1 hf1).2
      rw [hf21] at h1
      exact idM_inj hD (CAT_1.dom_mem hD.1 ha) (CAT_1.cod_mem hD.1 hb) (h1.symm.trans h2)
    have hcd : CAT_1.dom D c = CAT_1.cod D d := by
      have h1 := ((hMF _ hdb1).2.2.1 g2 hg2).1
      have h2 := ((hMF _ hdb1).2.2.1 g1 hg1).2
      rw [hg21] at h1
      exact idM_inj hD (CAT_1.dom_mem hD.1 hc) (CAT_1.cod_mem hD.1 hd) (h1.symm.trans h2)
    have hbc : CAT_1.dom D b = CAT_1.cod D c := hcomp_ok f1 g2 hf1 hg2
    have hnat1 : CAT_1.comp D b c = CAT_1.comp D c' b' := by
      have h := hnat f1 g2 hf1 hg2
      rw [hg21] at h
      exact h.symm
    have hcd_m : CAT_1.comp D c d ∈ D.carrier' := CAT_1.comp_mem ((hD.2.2.1 d c hd hc).mpr hcd)
    have hbc_m : CAT_1.comp D b c ∈ D.carrier' := CAT_1.comp_mem ((hD.2.2.1 c b hc hb).mpr hbc)
    have hb'd : CAT_1.dom D b' = CAT_1.cod D d := hcomp_ok f1 g1 hf1 hg1
    have hc'b' : CAT_1.dom D c' = CAT_1.cod D b' := by
      have h := hcomp_ok' f1 g2 hf1 hg2; rwa [hg21] at h
    have hac' : CAT_1.dom D a = CAT_1.cod D c' := by
      have h := hcomp_ok f2 g2 hf2 hg2; rwa [hf21] at h
    have htr_cd := hD.2.2.2.1 d c hd hc hcd
    have htr_bc := hD.2.2.2.1 c b hc hb hbc
    have htr_b'd := hD.2.2.2.1 d b' hd hb' hb'd
    have htr_c'b' := hD.2.2.2.1 b' c' hb' hc' hc'b'
    have hb'd_m := CAT_1.comp_mem ((hD.2.2.1 d b' hd hb').mpr hb'd)
    calc CAT_1.comp D (CAT_1.comp D a b) (CAT_1.comp D c d)
        = CAT_1.comp D a (CAT_1.comp D b (CAT_1.comp D c d)) :=
          (hD.2.2.2.2.1 _ b a hcd_m hb ha hab (hbc.trans htr_cd.2.symm)).symm
      _ = CAT_1.comp D a (CAT_1.comp D (CAT_1.comp D b c) d) := by
          rw [hD.2.2.2.2.1 d c b hd hc hb hbc hcd]
      _ = CAT_1.comp D a (CAT_1.comp D (CAT_1.comp D c' b') d) := by rw [hnat1]
      _ = CAT_1.comp D a (CAT_1.comp D c' (CAT_1.comp D b' d)) := by
          rw [← hD.2.2.2.2.1 d b' c' hd hb' hc' hc'b' hb'd]
      _ = CAT_1.comp D (CAT_1.comp D a c') (CAT_1.comp D b' d) :=
          hD.2.2.2.2.1 _ c' a hb'd_m hc' ha hac' (hc'b'.trans htr_b'd.2.symm)

/-- Mizar `CAT_2:41`: converse of `th40` — if a bifunctor `S` has `S -? c = L.c` and
    `S ?- b = M.b`, then the compatibility / interchange law holds. -/
theorem th41 {B C D : CAT_1.CatStr.{u}}
    (hB : CAT_1.isCategory B) (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {L M S : TarskiSet.{u}}
    (hS : CAT_1.isFunctor (prodCat hB hC) D S)
    (hSL : ∀ c, c ∈ C.carrier → curriedR C S c = FUNCT_1.apply L c)
    (hSM : ∀ b, b ∈ B.carrier → curriedL B S b = FUNCT_1.apply M b)
    {f g : TarskiSet.{u}} (hf : f ∈ B.carrier') (hg : g ∈ C.carrier') :
    CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.cod B f)) g)
                 (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.dom C g)) f) =
    CAT_1.comp D (FUNCT_1.apply (FUNCT_1.apply L (CAT_1.cod C g)) f)
                 (FUNCT_1.apply (FUNCT_1.apply M (CAT_1.dom B f)) g) := by
  have hdb := CAT_1.dom_mem hB.1 hf
  have hcb := CAT_1.cod_mem hB.1 hf
  have hdc := CAT_1.dom_mem hC.1 hg
  have hcc := CAT_1.cod_mem hC.1 hg
  have hid_db := CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hdb).1
  have hid_cb := CAT_1.mem_Hom.mp (CAT_1.idM_spec hB.2.2.2.2.2.2 hcb).1
  have hid_dc := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdc).1
  have hid_cc := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcc).1
  rw [← hSM _ hcb, ← hSL _ hdc, ← hSL _ hcc, ← hSM _ hdb,
      th36 hB hC hD hS hcb hg, th38 hB hC hD hS hdc hf,
      th38 hB hC hD hS hcc hf, th36 hB hC hD hS hdb hg]
  have hBC := prodCat_isCategory hB hC
  have hdom1 : TARSKI.pair (TARSKI.pair (CAT_1.idM B (CAT_1.cod B f)) g)
      (TARSKI.pair f (CAT_1.idM C (CAT_1.dom C g))) ∈ RELAT_1.dom (prodCat hB hC).Comp := by
    rw [hBC.2.2.1 _ _ (ZFMISC_1.th87.mpr ⟨hf, hid_dc.1⟩) (ZFMISC_1.th87.mpr ⟨hid_cb.1, hg⟩),
        prodCat_dom hB hC hid_cb.1 hg, prodCat_cod hB hC hf hid_dc.1, hid_cb.2.1, hid_dc.2.2]
  have hdom2 : TARSKI.pair (TARSKI.pair f (CAT_1.idM C (CAT_1.cod C g)))
      (TARSKI.pair (CAT_1.idM B (CAT_1.dom B f)) g) ∈ RELAT_1.dom (prodCat hB hC).Comp := by
    rw [hBC.2.2.1 _ _ (ZFMISC_1.th87.mpr ⟨hid_db.1, hg⟩) (ZFMISC_1.th87.mpr ⟨hf, hid_cc.1⟩),
        prodCat_dom hB hC hf hid_cc.1, prodCat_cod hB hC hid_db.1 hg, hid_db.2.2, hid_cc.2.1]
  rw [← hS.2.2.2 _ _ (ZFMISC_1.th87.mpr ⟨hf, hid_dc.1⟩) (ZFMISC_1.th87.mpr ⟨hid_cb.1, hg⟩) hdom1,
      ← hS.2.2.2 _ _ (ZFMISC_1.th87.mpr ⟨hid_db.1, hg⟩) (ZFMISC_1.th87.mpr ⟨hf, hid_cc.1⟩) hdom2,
      th29 hB hC hf hid_cb.1 hid_dc.1 hg hid_cb.2.1 hid_dc.2.2.symm,
      th29 hB hC hid_db.1 hf hg hid_cc.1 hid_db.2.2.symm hid_cc.2.1,
      CAT_1.th28 hB hcb (CAT_1.mem_Hom.mpr ⟨hf, rfl, rfl⟩),
      CAT_1.th29 hC hdc (CAT_1.mem_Hom.mpr ⟨hg, rfl, rfl⟩),
      CAT_1.th29 hB hdb (CAT_1.mem_Hom.mpr ⟨hf, rfl, rfl⟩),
      CAT_1.th28 hC hcc (CAT_1.mem_Hom.mpr ⟨hg, rfl, rfl⟩)]

-- ============================================================================
-- Section 5: Projection, Paired, and Product Functors (Def10–Def13, Th44–Th50)
-- ============================================================================

/-- Mizar `CAT_2:def 10`: first projection functor `pr1(C, D) : [:C, D:] → C`. -/
noncomputable def pr1Cat (C D : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  FUNCT_3.pr1 C.carrier' D.carrier'

/-- Mizar `CAT_2:def 11`: second projection functor `pr2(C, D) : [:C, D:] → D`. -/
noncomputable def pr2Cat (C D : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  FUNCT_3.pr2 C.carrier' D.carrier'

theorem pr1Cat_isFunctor {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) :
    CAT_1.isFunctor (prodCat hC hD) C (pr1Cat C D) := by
  have hfn : FUNCT_2.isFunctionOf (pr1Cat C D) (ZFMISC_1.product C.carrier' D.carrier') C.carrier' :=
    FUNCT_3.pr1_isFunctionOf C.carrier' D.carrier'
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro cd hcd
    rcases (ZFMISC_1.def2 _ _ cd).mp hcd with ⟨c, d, hc, hd, rfl⟩
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
    have hidD := CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hd).1
    rw [th31 hC hD hc hd]
    exact ⟨c, hc, FUNCT_3.def4 hidC.1 hidD.1⟩
  · intro fg hfg
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    have hdc := CAT_1.dom_mem hC.1 hf
    have hcc := CAT_1.cod_mem hC.1 hf
    have hdd := CAT_1.dom_mem hD.1 hg
    have hcd := CAT_1.cod_mem hD.1 hg
    have hid_dc := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdc).1).1
    have hid_cc := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcc).1).1
    have hid_dd := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hdd).1).1
    have hid_cd := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hcd).1).1
    rw [prodCat_dom hC hD hf hg, prodCat_cod hC hD hf hg,
        th31 hC hD hdc hdd, th31 hC hD hcc hcd]
    exact ⟨by change BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _ = CAT_1.idM C (CAT_1.dom C (BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _)); rw [FUNCT_3.def4 hid_dc hid_dd, FUNCT_3.def4 hf hg],
           by change BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _ = CAT_1.idM C (CAT_1.cod C (BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _)); rw [FUNCT_3.def4 hid_cc hid_cd, FUNCT_3.def4 hf hg]⟩
  · intro fg1 fg2 h1 h2 hdom
    rcases (ZFMISC_1.def2 _ _ fg1).mp h1 with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg2).mp h2 with ⟨f2, g2, hf2, hg2, rfl⟩
    have hCD := prodCat_isCategory hC hD
    have hdc := (hCD.2.2.1 _ _ h1 h2).mp hdom
    rw [prodCat_dom hC hD hf2 hg2, prodCat_cod hC hD hf1 hg1] at hdc
    have ⟨hf21, hg21⟩ := XTUPLE_0.th1 hdc
    have hf21m := CAT_1.comp_mem ((hC.2.2.1 f1 f2 hf1 hf2).mpr hf21)
    have hg21m := CAT_1.comp_mem ((hD.2.2.1 g1 g2 hg1 hg2).mpr hg21)
    rw [th29 hC hD hf1 hf2 hg1 hg2 hf21 hg21]
    change BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _ = CAT_1.comp C (BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _) (BINOP_1.apply2 (FUNCT_3.pr1 _ _) _ _)
    rw [FUNCT_3.def4 hf21m hg21m, FUNCT_3.def4 hf2 hg2, FUNCT_3.def4 hf1 hg1]

theorem pr2Cat_isFunctor {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) :
    CAT_1.isFunctor (prodCat hC hD) D (pr2Cat C D) := by
  have hfn : FUNCT_2.isFunctionOf (pr2Cat C D) (ZFMISC_1.product C.carrier' D.carrier') D.carrier' :=
    FUNCT_3.pr2_isFunctionOf C.carrier' D.carrier'
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro cd hcd
    rcases (ZFMISC_1.def2 _ _ cd).mp hcd with ⟨c, d, hc, hd, rfl⟩
    have hidC := CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1
    have hidD := CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hd).1
    rw [th31 hC hD hc hd]
    exact ⟨d, hd, FUNCT_3.def5 hidC.1 hidD.1⟩
  · intro fg hfg
    rcases (ZFMISC_1.def2 _ _ fg).mp hfg with ⟨f, g, hf, hg, rfl⟩
    have hdc := CAT_1.dom_mem hC.1 hf
    have hcc := CAT_1.cod_mem hC.1 hf
    have hdd := CAT_1.dom_mem hD.1 hg
    have hcd := CAT_1.cod_mem hD.1 hg
    have hid_dc := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdc).1).1
    have hid_cc := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcc).1).1
    have hid_dd := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hdd).1).1
    have hid_cd := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hcd).1).1
    rw [prodCat_dom hC hD hf hg, prodCat_cod hC hD hf hg,
        th31 hC hD hdc hdd, th31 hC hD hcc hcd]
    exact ⟨by change BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _ = CAT_1.idM D (CAT_1.dom D (BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _)); rw [FUNCT_3.def5 hid_dc hid_dd, FUNCT_3.def5 hf hg],
           by change BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _ = CAT_1.idM D (CAT_1.cod D (BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _)); rw [FUNCT_3.def5 hid_cc hid_cd, FUNCT_3.def5 hf hg]⟩
  · intro fg1 fg2 h1 h2 hdom
    rcases (ZFMISC_1.def2 _ _ fg1).mp h1 with ⟨f1, g1, hf1, hg1, rfl⟩
    rcases (ZFMISC_1.def2 _ _ fg2).mp h2 with ⟨f2, g2, hf2, hg2, rfl⟩
    have hCD := prodCat_isCategory hC hD
    have hdc := (hCD.2.2.1 _ _ h1 h2).mp hdom
    rw [prodCat_dom hC hD hf2 hg2, prodCat_cod hC hD hf1 hg1] at hdc
    have ⟨hf21, hg21⟩ := XTUPLE_0.th1 hdc
    have hf21m := CAT_1.comp_mem ((hC.2.2.1 f1 f2 hf1 hf2).mpr hf21)
    have hg21m := CAT_1.comp_mem ((hD.2.2.1 g1 g2 hg1 hg2).mpr hg21)
    rw [th29 hC hD hf1 hf2 hg1 hg2 hf21 hg21]
    change BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _ = CAT_1.comp D (BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _) (BINOP_1.apply2 (FUNCT_3.pr2 _ _) _ _)
    rw [FUNCT_3.def5 hf21m hg21m, FUNCT_3.def5 hf2 hg2, FUNCT_3.def5 hf1 hg1]

/-- Mizar `CAT_2:44`: `(Obj pr1(C, D)).(c, d) = c`. -/
theorem th44 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {c d : TarskiSet.{u}} (hc : c ∈ C.carrier) (hd : d ∈ D.carrier) :
    FUNCT_1.apply (CAT_1.Obj (prodCat hC hD) C (pr1Cat C D)) (TARSKI.pair c d) = c := by
  have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1
  have hidD := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hd).1).1
  refine CAT_1.th67 hC (pr1Cat_isFunctor hC hD) (ZFMISC_1.th87.mpr ⟨hc, hd⟩) hc ?_
  rw [th31 hC hD hc hd]
  exact FUNCT_3.def4 hidC hidD

/-- Mizar `CAT_2:45`: `(Obj pr2(C, D)).(c, d) = d`. -/
theorem th45 {C D : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D)
    {c d : TarskiSet.{u}} (hc : c ∈ C.carrier) (hd : d ∈ D.carrier) :
    FUNCT_1.apply (CAT_1.Obj (prodCat hC hD) D (pr2Cat C D)) (TARSKI.pair c d) = d := by
  have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1
  have hidD := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hD.2.2.2.2.2.2 hd).1).1
  refine CAT_1.th67 hD (pr2Cat_isFunctor hC hD) (ZFMISC_1.th87.mpr ⟨hc, hd⟩) hd ?_
  rw [th31 hC hD hc hd]
  exact FUNCT_3.def5 hidC hidD

/-- Mizar `CAT_2:def 12` registration: `<:T, T':>` is a functor `C → [:D, D':]`. -/
theorem complex_isFunctor {C D D' : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) (hD' : CAT_1.isCategory D')
    {T T' : TarskiSet.{u}}
    (hT : CAT_1.isFunctor C D T) (hT' : CAT_1.isFunctor C D' T') :
    CAT_1.isFunctor C (prodCat hD hD') (FUNCT_3.complex T T') := by
  have hdom : RELAT_1.dom (FUNCT_3.complex T T') = C.carrier' := by
    rw [FUNCT_3.complex_dom, hT.1.2.1 hD.2.1, hT'.1.2.1 hD'.2.1, XBOOLE_1.th28 (fun _ h => h)]
  have hfn : FUNCT_2.isFunctionOf (FUNCT_3.complex T T') C.carrier'
      (ZFMISC_1.product D.carrier' D'.carrier') := by
    have hfun := FUNCT_3.complex_isFunction T T'
    have hrng := FUNCT_3.th60 hT.1 hT'.1
    have hrel : RELSET_1.isRelationOf (FUNCT_3.complex T T') C.carrier'
        (ZFMISC_1.product D.carrier' D'.carrier') := by
      intro z hz
      rcases hfun.1 z hz with ⟨x, y, rfl⟩
      have hx : x ∈ C.carrier' := hdom ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hz⟩
      have hy : y ∈ ZFMISC_1.product D.carrier' D'.carrier' :=
        hrng y ((RELAT_1.rng_iff _ y).mpr ⟨x, hz⟩)
      exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    exact ⟨⟨hfun, hrel⟩, fun _ => hdom, fun h => absurd h (prod_ne_empty hD.2.1 hD'.2.1)⟩
  have happ : ∀ f, f ∈ C.carrier' →
      FUNCT_1.apply (FUNCT_3.complex T T') f =
        TARSKI.pair (FUNCT_1.apply T f) (FUNCT_1.apply T' f) :=
    fun f hf => FUNCT_3.def7 (hdom.symm ▸ hf)
  refine ⟨hfn, ?_, ?_, ?_⟩
  · intro c hc
    have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1
    rcases hT.2.1 c hc with ⟨d, hd, hTd⟩
    rcases hT'.2.1 c hc with ⟨d', hd', hT'd'⟩
    refine ⟨TARSKI.pair d d', ZFMISC_1.th87.mpr ⟨hd, hd'⟩, ?_⟩
    rw [happ _ hidC, hTd, hT'd', th31 hD hD' hd hd']
  · intro f hf
    have hdC := CAT_1.dom_mem hC.1 hf
    have hcC := CAT_1.cod_mem hC.1 hf
    have hidD := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hdC).1).1
    have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hcC).1).1
    have hTf := FUNCT_2.th5 hT.1 hD.2.1 hf
    have hT'f := FUNCT_2.th5 hT'.1 hD'.2.1 hf
    rw [happ _ hidD, happ _ hidC, happ f hf,
        prodCat_dom hD hD' hTf hT'f, prodCat_cod hD hD' hTf hT'f,
        th31 hD hD' (CAT_1.dom_mem hD.1 hTf) (CAT_1.dom_mem hD'.1 hT'f),
        th31 hD hD' (CAT_1.cod_mem hD.1 hTf) (CAT_1.cod_mem hD'.1 hT'f),
        (hT.2.2.1 f hf).1, (hT.2.2.1 f hf).2, (hT'.2.2.1 f hf).1, (hT'.2.2.1 f hf).2]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdomC
    have hgf := CAT_1.comp_mem hdomC
    have hTf := FUNCT_2.th5 hT.1 hD.2.1 hf
    have hTg := FUNCT_2.th5 hT.1 hD.2.1 hg
    have hT'f := FUNCT_2.th5 hT'.1 hD'.2.1 hf
    have hT'g := FUNCT_2.th5 hT'.1 hD'.2.1 hg
    have hdc := (hC.2.2.1 f g hf hg).mp hdomC
    have hdD : CAT_1.dom D (FUNCT_1.apply T g) = CAT_1.cod D (FUNCT_1.apply T f) := by
      have h1 := (hT.2.2.1 g hg).1; have h2 := (hT.2.2.1 f hf).2; rw [hdc] at h1
      exact idM_inj hD (CAT_1.dom_mem hD.1 hTg) (CAT_1.cod_mem hD.1 hTf) (h1.symm.trans h2)
    have hdD' : CAT_1.dom D' (FUNCT_1.apply T' g) = CAT_1.cod D' (FUNCT_1.apply T' f) := by
      have h1 := (hT'.2.2.1 g hg).1; have h2 := (hT'.2.2.1 f hf).2; rw [hdc] at h1
      exact idM_inj hD' (CAT_1.dom_mem hD'.1 hT'g) (CAT_1.cod_mem hD'.1 hT'f) (h1.symm.trans h2)
    rw [happ _ hgf, happ g hg, happ f hf,
        hT.2.2.2 f g hf hg hdomC, hT'.2.2.2 f g hf hg hdomC,
        th29 hD hD' hTf hTg hT'f hT'g hdD hdD']

/-- Mizar `CAT_2:47`: `(Obj <:T, T':>).c = [(Obj T).c, (Obj T').c]`. -/
theorem th47 {C D D' : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hD : CAT_1.isCategory D) (hD' : CAT_1.isCategory D')
    {T T' c : TarskiSet.{u}}
    (hT : CAT_1.isFunctor C D T) (hT' : CAT_1.isFunctor C D' T') (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C (prodCat hD hD') (FUNCT_3.complex T T')) c =
      TARSKI.pair (FUNCT_1.apply (CAT_1.Obj C D T) c) (FUNCT_1.apply (CAT_1.Obj C D' T') c) := by
  have hDD' := prodCat_isCategory hD hD'
  have hTc : FUNCT_1.apply (CAT_1.Obj C D T) c ∈ D.carrier :=
    FUNCT_2.th5 ((CAT_1.Obj_spec hD hT.2.1).1) hD.1 hc
  have hT'c : FUNCT_1.apply (CAT_1.Obj C D' T') c ∈ D'.carrier :=
    FUNCT_2.th5 ((CAT_1.Obj_spec hD' hT'.2.1).1) hD'.1 hc
  have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1
  have hdom : RELAT_1.dom (FUNCT_3.complex T T') = C.carrier' := by
    rw [FUNCT_3.complex_dom, hT.1.2.1 hD.2.1, hT'.1.2.1 hD'.2.1, XBOOLE_1.th28 (fun _ h => h)]
  refine CAT_1.th67 hDD' (complex_isFunctor hC hD hD' hT hT') hc (ZFMISC_1.th87.mpr ⟨hTc, hT'c⟩) ?_
  rw [FUNCT_3.def7 (hdom.symm ▸ hidC), CAT_1.th68 hD hT hc, CAT_1.th68 hD' hT' hc,
      th31 hD hD' hTc hT'c]

/-- Mizar `CAT_2:48`: `[:T, T':] = <:T * pr1(C, C'), T' * pr2(C, C'):>`. -/
theorem th48 {C C' D D' : CAT_1.CatStr.{u}}
    (hD : CAT_1.isCategory D) (hD' : CAT_1.isCategory D')
    {T T' : TarskiSet.{u}}
    (hT : CAT_1.isFunctor C D T) (hT' : CAT_1.isFunctor C' D' T') :
    FUNCT_3.productFunc T T' =
      FUNCT_3.complex (RELAT_1.comp (pr1Cat C C') T) (RELAT_1.comp (pr2Cat C C') T') := by
  have h := FUNCT_3.th66 hT.1.1.1 hT'.1.1.1
  rwa [hT.1.2.1 hD.2.1, hT'.1.2.1 hD'.2.1] at h

/-- Mizar `CAT_2:def 13` registration: `[:T, T':]` is a functor `[:C, C':] → [:D, D':]`. -/
theorem productFunc_isFunctor {C C' D D' : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C')
    (hD : CAT_1.isCategory D) (hD' : CAT_1.isCategory D')
    {T T' : TarskiSet.{u}}
    (hT : CAT_1.isFunctor C D T) (hT' : CAT_1.isFunctor C' D' T') :
    CAT_1.isFunctor (prodCat hC hC') (prodCat hD hD') (FUNCT_3.productFunc T T') := by
  rw [th48 hD hD' hT hT']
  exact complex_isFunctor (prodCat_isCategory hC hC') hD hD'
    (CAT_1.th73 (prodCat_isCategory hC hC') hC hD (pr1Cat_isFunctor hC hC') hT)
    (CAT_1.th73 (prodCat_isCategory hC hC') hC' hD' (pr2Cat_isFunctor hC hC') hT')

/-- Mizar `CAT_2:50`: `(Obj [:T, T':]).(c, c') = [(Obj T).c, (Obj T').c']`. -/
theorem th50 {C C' D D' : CAT_1.CatStr.{u}}
    (hC : CAT_1.isCategory C) (hC' : CAT_1.isCategory C')
    (hD : CAT_1.isCategory D) (hD' : CAT_1.isCategory D')
    {T T' c c' : TarskiSet.{u}}
    (hT : CAT_1.isFunctor C D T) (hT' : CAT_1.isFunctor C' D' T')
    (hc : c ∈ C.carrier) (hc' : c' ∈ C'.carrier) :
    FUNCT_1.apply (CAT_1.Obj (prodCat hC hC') (prodCat hD hD') (FUNCT_3.productFunc T T'))
      (TARSKI.pair c c') =
      TARSKI.pair (FUNCT_1.apply (CAT_1.Obj C D T) c) (FUNCT_1.apply (CAT_1.Obj C' D' T') c') := by
  have hDD' := prodCat_isCategory hD hD'
  have hTc : FUNCT_1.apply (CAT_1.Obj C D T) c ∈ D.carrier :=
    FUNCT_2.th5 ((CAT_1.Obj_spec hD hT.2.1).1) hD.1 hc
  have hT'c' : FUNCT_1.apply (CAT_1.Obj C' D' T') c' ∈ D'.carrier :=
    FUNCT_2.th5 ((CAT_1.Obj_spec hD' hT'.2.1).1) hD'.1 hc'
  have hidC := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC.2.2.2.2.2.2 hc).1).1
  have hidC' := (CAT_1.mem_Hom.mp (CAT_1.idM_spec hC'.2.2.2.2.2.2 hc').1).1
  refine CAT_1.th67 hDD' (productFunc_isFunctor hC hC' hD hD' hT hT')
    (ZFMISC_1.th87.mpr ⟨hc, hc'⟩) (ZFMISC_1.th87.mpr ⟨hTc, hT'c'⟩) ?_
  rw [th31 hC hC' hc hc']
  change BINOP_1.apply2 (FUNCT_3.productFunc T T') (CAT_1.idM C c) (CAT_1.idM C' c') = _
  rw [FUNCT_3.def8 (hT.1.2.1 hD.2.1 ▸ hidC) (hT'.1.2.1 hD'.2.1 ▸ hidC'),
      CAT_1.th68 hD hT hc, CAT_1.th68 hD' hT' hc', th31 hD hD' hTc hT'c']

end CAT_2

