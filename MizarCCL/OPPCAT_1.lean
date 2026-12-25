/-
Copyright (c) 1991-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.CAT_1
public import MizarCCL.FUNCT_4

/-!
# OPPCAT_1 — Opposite Categories and Contravariant Functors

1–1 translation of Mizar's `OPPCAT_1` (`vendor/mml/oppcat_1.miz`,
*Opposite Categories and Contravariant Functors*, by Czesław Byliński).

Covers:
- Definitions (`Def1`–`Def12`): `oppCat` (`C opp`), `objOpp` (`c opp`), `oppObj` (`opp c`),
  `morOpp` (`f opp`), `oppMor` (`opp f`), `homMorOpp`, `oppHomMor`,
  `slashStar` (`/*S`), `isContravariantFunctor` (`Contravariant_Functor of C, D`),
  `starLeft` (`*'S`), `starRight` (`S*'`), `idStar` (`id* C`), `starId` (`*id C`).
- Registration: `oppCat_isCategory` (`C opp` is a `Category`).
- All 70 active theorems (`th2`–`th13`, `th15`–`th72`, skipping Mizar-canceled `th1` and `th14`).
-/

@[expose] public section

namespace OPPCAT_1

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 PARTFUN1 FUNCT_2 FUNCT_4
open STRUCT_0 GRAPH_1 CAT_1

universe u

-- ============================================================================
-- Helper lemmas
-- ============================================================================

private theorem isFunctionOf_comp {f g X Y Z : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hY : Y ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z :=
  ⟨⟨FUNCT_1.comp_isFunction hf.1.1 hg.1.1, RELSET_1.comp_isRelationOf hf.1.2 hg.1.2⟩,
   FUNCT_2.th13 hf.1.2 hf.2 hg.1.2 hg.2 (fun h => absurd h hY)⟩

private theorem comp_apply {f g X Y Z x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) := by
  have hdom : RELAT_1.dom f = X :=
    hf.2.1 hY
  exact FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hf).2
    (FUNCT_2.functionOf_isFunction hg).2 (hdom.symm ▸ hx)

-- ============================================================================
-- Opposite Category & Basic Definitions (Def1–Def7, Registration)
-- ============================================================================

/-- Mizar `OPPCAT_1` (redefine): `~f` is a `PartFunc of [:Y, X:], Z`. -/
theorem swapDom_isPartFunc {X Y Z f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f (ZFMISC_1.product X Y) Z) :
    PARTFUN1.isPartFunc (FUNCT_4.swapDom f) (ZFMISC_1.product Y X) Z :=
  FUNCT_4.th48 hf

/-- Mizar `OPPCAT_1:def 1`: `C opp`, the opposite category of `C`. -/
noncomputable def oppCat (C : CatStr.{u}) : CatStr.{u} where
  carrier := C.carrier
  carrier' := C.carrier'
  Source := C.Target
  Target := C.Source
  source_fun := C.target_fun
  target_fun := C.source_fun
  Comp := FUNCT_4.swapDom C.Comp
  hComp := FUNCT_4.th48 C.hComp

/-- Mizar `OPPCAT_1:def 2`: `c opp` (object of `C` viewed as an object of `C opp`). -/
abbrev objOpp (_C : CatStr.{u}) (c : TarskiSet.{u}) : TarskiSet.{u} := c

/-- Mizar `OPPCAT_1:def 3`: `opp c` (object of `C opp` viewed as an object of `C`). -/
abbrev oppObj (_C : CatStr.{u}) (c : TarskiSet.{u}) : TarskiSet.{u} := c

theorem oppCat_dom {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    CAT_1.dom (oppCat C) f = CAT_1.cod C f := by
  have hnv : STRUCT_0.isNonVoid C.toTwoSorted := fun h =>
    (XBOOLE_0.empty_iff f).mp (h ▸ hf)
  have hnv' : STRUCT_0.isNonVoid (oppCat C).toTwoSorted := hnv
  have hne' : ¬ STRUCT_0.isEmpty (oppCat C).toOneSorted := hC.1
  rw [CAT_1.dom, GRAPH_1.def1 hnv' hne', CAT_1.cod, GRAPH_1.def2 hnv hC.1]
  rfl

theorem oppCat_cod {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    CAT_1.cod (oppCat C) f = CAT_1.dom C f := by
  have hnv : STRUCT_0.isNonVoid C.toTwoSorted := fun h =>
    (XBOOLE_0.empty_iff f).mp (h ▸ hf)
  have hnv' : STRUCT_0.isNonVoid (oppCat C).toTwoSorted := hnv
  have hne' : ¬ STRUCT_0.isEmpty (oppCat C).toOneSorted := hC.1
  rw [CAT_1.cod, GRAPH_1.def2 hnv' hne', CAT_1.dom, GRAPH_1.def1 hnv hC.1]
  rfl

theorem oppCat_comp_eq {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier')
    (hdom : CAT_1.dom (oppCat C) g = CAT_1.cod (oppCat C) f) :
    CAT_1.comp (oppCat C) g f = CAT_1.comp C f g := by
  have hdomC : CAT_1.dom C f = CAT_1.cod C g := by
    rw [← oppCat_cod hC hf, ← oppCat_dom hC hg]
    exact hdom.symm
  have hpairC : TARSKI.pair f g ∈ RELAT_1.dom C.Comp :=
    (CAT_1.th15 hC hg hf).mp hdomC
  have hpairO : TARSKI.pair g f ∈ RELAT_1.dom (FUNCT_4.swapDom C.Comp) :=
    (FUNCT_4.th42 C.Comp f g).mp hpairC
  exact FUNCT_4.th43 hpairO

/-- Mizar `OPPCAT_1` registration: `C opp` is a `Category` (Category-like, transitive,
associative, reflexive, with_identities). -/
theorem oppCat_isCategory {C : CatStr.{u}} (hC : isCategory C) :
    isCategory (oppCat C) := by
  have hne : ¬ STRUCT_0.isEmpty (oppCat C).toOneSorted := hC.1
  have hnv : ¬ STRUCT_0.isVoid (oppCat C).toTwoSorted := hC.2.1
  have hCatLike : isCategoryLike (oppCat C) := by
    intro f g hf hg
    change TARSKI.pair g f ∈ RELAT_1.dom (FUNCT_4.swapDom C.Comp) ↔
      CAT_1.dom (oppCat C) g = CAT_1.cod (oppCat C) f
    rw [← FUNCT_4.th42 C.Comp f g, oppCat_dom hC hg, oppCat_cod hC hf]
    constructor
    · intro h
      exact ((CAT_1.th15 hC hg hf).mpr h).symm
    · intro h
      exact (CAT_1.th15 hC hg hf).mp h.symm
  have hTrans : isTransitive (oppCat C) := by
    intro f g hf hg hdom
    have hdomC : CAT_1.dom C f = CAT_1.cod C g := by
      rw [← oppCat_cod hC hf, ← oppCat_dom hC hg]
      exact hdom.symm
    have hfg_mem : CAT_1.comp C f g ∈ C.carrier' :=
      CAT_1.comp_mem ((CAT_1.th15 hC hg hf).mp hdomC)
    rw [oppCat_comp_eq hC hf hg hdom, oppCat_dom hC hfg_mem, oppCat_cod hC hfg_mem,
      oppCat_dom hC hf, oppCat_cod hC hg]
    have htr := hC.2.2.2.1 g f hg hf hdomC
    exact ⟨htr.2, htr.1⟩
  have hAssoc : isAssociative (oppCat C) := by
    intro f g h hf hg hh hhg hgf
    have hfgC : CAT_1.dom C f = CAT_1.cod C g := by
      rw [← oppCat_cod hC hf, ← oppCat_dom hC hg]
      exact hgf.symm
    have hghC : CAT_1.dom C g = CAT_1.cod C h := by
      rw [← oppCat_cod hC hg, ← oppCat_dom hC hh]
      exact hhg.symm
    have hgf_mem : CAT_1.comp (oppCat C) g f ∈ C.carrier' := by
      rw [oppCat_comp_eq hC hf hg hgf]
      exact CAT_1.comp_mem ((CAT_1.th15 hC hg hf).mp hfgC)
    have hhg_mem : CAT_1.comp (oppCat C) h g ∈ C.carrier' := by
      rw [oppCat_comp_eq hC hg hh hhg]
      exact CAT_1.comp_mem ((CAT_1.th15 hC hh hg).mp hghC)
    have hdom1 : CAT_1.dom (oppCat C) h = CAT_1.cod (oppCat C) (CAT_1.comp (oppCat C) g f) := by
      rw [(hTrans f g hf hg hgf).2]
      exact hhg
    have hdom2 : CAT_1.dom (oppCat C) (CAT_1.comp (oppCat C) h g) = CAT_1.cod (oppCat C) f := by
      rw [(hTrans g h hg hh hhg).1]
      exact hgf
    rw [oppCat_comp_eq hC hgf_mem hh hdom1, oppCat_comp_eq hC hf hg hgf,
      oppCat_comp_eq hC hf hhg_mem hdom2, oppCat_comp_eq hC hg hh hhg]
    exact (hC.2.2.2.2.1 h g f hh hg hf hfgC hghC).symm
  have hRefl : isReflexive (oppCat C) := by
    intro b hb
    have hne_hom := hC.2.2.2.2.2.1 b hb
    intro hemp
    apply hne_hom
    apply TARSKI.extensionality
    intro f
    constructor
    · intro hf
      have ⟨hfc, hdom, hcod⟩ := CAT_1.mem_Hom.mp hf
      have hmemO : f ∈ CAT_1.Hom (oppCat C) b b :=
        CAT_1.mem_Hom.mpr ⟨hfc, (oppCat_dom hC hfc).trans hcod, (oppCat_cod hC hfc).trans hdom⟩
      rw [hemp] at hmemO
      exact hmemO
    · intro hf
      exact absurd hf (XBOOLE_0.empty_iff f).mp
  have hId : withIdentities (oppCat C) := by
    intro a ha
    rcases hC.2.2.2.2.2.2 a ha with ⟨i, hi, hispec⟩
    have ⟨hic, hidom, hicod⟩ := CAT_1.mem_Hom.mp hi
    have hiO : isMorphismOf (oppCat C) a a i :=
      CAT_1.mem_Hom.mpr ⟨hic, (oppCat_dom hC hic).trans hicod, (oppCat_cod hC hic).trans hidom⟩
    refine ⟨i, hiO, ?_⟩
    intro b hb
    constructor
    · intro g hg
      have ⟨hgc, hgdom, hgcod⟩ := CAT_1.mem_Hom.mp hg
      have hgC : isMorphismOf C b a g :=
        CAT_1.mem_Hom.mpr ⟨hgc, (oppCat_cod hC hgc).symm.trans hgcod,
          (oppCat_dom hC hgc).symm.trans hgdom⟩
      have hdomO : CAT_1.dom (oppCat C) g = CAT_1.cod (oppCat C) i := by
        rw [hgdom, (CAT_1.th5 hiO).2]
      rw [oppCat_comp_eq hC hic hgc hdomO]
      exact (hispec b hb).2 g hgC
    · intro f hf
      have ⟨hfc, hfdom, hfcod⟩ := CAT_1.mem_Hom.mp hf
      have hfC : isMorphismOf C a b f :=
        CAT_1.mem_Hom.mpr ⟨hfc, (oppCat_cod hC hfc).symm.trans hfcod,
          (oppCat_dom hC hfc).symm.trans hfdom⟩
      have hdomO : CAT_1.dom (oppCat C) i = CAT_1.cod (oppCat C) f := by
        rw [(CAT_1.th5 hiO).1, hfcod]
      rw [oppCat_comp_eq hC hfc hic hdomO]
      exact (hispec b hb).1 f hfC
  exact ⟨hne, hnv, hCatLike, hTrans, hAssoc, hRefl, hId⟩

-- (th1 canceled in Mizar)

/-- Mizar `OPPCAT_1:2`: `c opp opp = c`. -/
theorem th2 (C : CatStr.{u}) (c : TarskiSet.{u}) :
    objOpp (oppCat C) (objOpp C c) = c := rfl

/-- Mizar `OPPCAT_1:3`: `opp (c opp) = c`. -/
theorem th3 (C : CatStr.{u}) (c : TarskiSet.{u}) :
    oppObj C (objOpp C c) = c := rfl

/-- Mizar `OPPCAT_1:4`: `(opp c) opp = c`. -/
theorem th4 (C : CatStr.{u}) (c : TarskiSet.{u}) :
    objOpp C (oppObj C c) = c := rfl

/-- Mizar `OPPCAT_1:5`: `Hom(a, b) = Hom(b opp, a opp)`. -/
theorem th5 {C : CatStr.{u}} (hC : isCategory C) (a b : TarskiSet.{u}) :
    CAT_1.Hom C a b = CAT_1.Hom (oppCat C) (objOpp C b) (objOpp C a) := by
  apply TARSKI.extensionality
  intro f
  constructor
  · intro hf
    have ⟨hfc, hdom, hcod⟩ := CAT_1.mem_Hom.mp hf
    exact CAT_1.mem_Hom.mpr ⟨hfc, (oppCat_dom hC hfc).trans hcod, (oppCat_cod hC hfc).trans hdom⟩
  · intro hf
    have ⟨hfc, hdom, hcod⟩ := CAT_1.mem_Hom.mp hf
    exact CAT_1.mem_Hom.mpr ⟨hfc, (oppCat_cod hC hfc).symm.trans hcod,
      (oppCat_dom hC hfc).symm.trans hdom⟩

/-- Mizar `OPPCAT_1:6`: for `a, b` objects of `C opp`, `Hom(a, b) = Hom(opp b, opp a)`. -/
theorem th6 {C : CatStr.{u}} (hC : isCategory C) (a b : TarskiSet.{u}) :
    CAT_1.Hom (oppCat C) a b = CAT_1.Hom C (oppObj C b) (oppObj C a) :=
  (th5 hC b a).symm

/-- Mizar `OPPCAT_1:def 4`: `f opp` (morphism of `C` viewed as a morphism of `C opp`). -/
abbrev morOpp (_C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := f

/-- Mizar `OPPCAT_1:def 5`: `opp f` (morphism of `C opp` viewed as a morphism of `C`). -/
abbrev oppMor (_C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := f

/-- Mizar `OPPCAT_1:def 6`: `f opp` as a morphism of `b opp, a opp` in `C opp`. -/
abbrev homMorOpp (_C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem homMorOpp_isMorphismOf {C : CatStr.{u}} (hC : isCategory C)
    {a b f : TarskiSet.{u}} (hf : isMorphismOf C a b f) :
    isMorphismOf (oppCat C) (objOpp C b) (objOpp C a) (homMorOpp C f) := by
  unfold isMorphismOf homMorOpp
  rw [← th5 hC a b]
  exact hf

/-- Mizar `OPPCAT_1:def 7`: `opp f` as a morphism of `b, a` in `C`. -/
abbrev oppHomMor (_C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem oppHomMor_isMorphismOf {C : CatStr.{u}} (hC : isCategory C)
    {a b f : TarskiSet.{u}} (hf : isMorphismOf (oppCat C) (objOpp C a) (objOpp C b) f) :
    isMorphismOf C b a (oppHomMor C f) := by
  unfold isMorphismOf oppHomMor
  rw [th5 hC b a]
  exact hf

/-- Mizar `OPPCAT_1:7`: `f opp opp = f`. -/
theorem th7 (C : CatStr.{u}) (f : TarskiSet.{u}) :
    morOpp (oppCat C) (morOpp C f) = f := rfl

/-- Mizar `OPPCAT_1:8`: `opp (f opp) = f`. -/
theorem th8 (C : CatStr.{u}) (f : TarskiSet.{u}) :
    oppMor C (morOpp C f) = f := rfl

/-- Mizar `OPPCAT_1:9`: `(opp f) opp = f`. -/
theorem th9 (C : CatStr.{u}) (f : TarskiSet.{u}) :
    morOpp C (oppMor C f) = f := rfl

/-- Mizar `OPPCAT_1:10`: `dom (f opp) = cod f & cod (f opp) = dom f`. -/
theorem th10 {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    CAT_1.dom (oppCat C) (morOpp C f) = CAT_1.cod C f ∧
    CAT_1.cod (oppCat C) (morOpp C f) = CAT_1.dom C f :=
  ⟨oppCat_dom hC hf, oppCat_cod hC hf⟩

/-- Mizar `OPPCAT_1:11`: `dom (opp f) = cod f & cod (opp f) = dom f`. -/
theorem th11 {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ (oppCat C).carrier') :
    CAT_1.dom C (oppMor C f) = CAT_1.cod (oppCat C) f ∧
    CAT_1.cod C (oppMor C f) = CAT_1.dom (oppCat C) f :=
  ⟨(oppCat_cod hC hf).symm, (oppCat_dom hC hf).symm⟩

/-- Mizar `OPPCAT_1:12`: `(dom f) opp = cod (f opp) & (cod f) opp = dom (f opp)`. -/
theorem th12 {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ C.carrier') :
    objOpp C (CAT_1.dom C f) = CAT_1.cod (oppCat C) (morOpp C f) ∧
    objOpp C (CAT_1.cod C f) = CAT_1.dom (oppCat C) (morOpp C f) :=
  ⟨(oppCat_cod hC hf).symm, (oppCat_dom hC hf).symm⟩

/-- Mizar `OPPCAT_1:13`: `opp (dom f) = cod (opp f) & opp (cod f) = dom (opp f)`. -/
theorem th13 {C : CatStr.{u}} (hC : isCategory C) {f : TarskiSet.{u}}
    (hf : f ∈ (oppCat C).carrier') :
    oppObj C (CAT_1.dom (oppCat C) f) = CAT_1.cod C (oppMor C f) ∧
    oppObj C (CAT_1.cod (oppCat C) f) = CAT_1.dom C (oppMor C f) :=
  ⟨oppCat_dom hC hf, oppCat_cod hC hf⟩

-- (th14 canceled in Mizar)

/-- Mizar `OPPCAT_1:15`: if `f` is a morphism of `a, b` in `C opp`, then `opp f` is a
morphism of `opp b, opp a` in `C`. -/
theorem th15 {C : CatStr.{u}} (hC : isCategory C) {a b f : TarskiSet.{u}}
    (hf : isMorphismOf (oppCat C) a b f) :
    isMorphismOf C (oppObj C b) (oppObj C a) (oppMor C f) := by
  unfold isMorphismOf oppMor
  rw [← th6 hC a b]
  exact hf

/-- Mizar `OPPCAT_1:16`: `(g (*) f) opp = (f opp) (*) (g opp)`. -/
theorem th16 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) :
    morOpp C (CAT_1.comp C g f) = CAT_1.comp (oppCat C) (morOpp C f) (morOpp C g) := by
  have hfc : f ∈ C.carrier' := (CAT_1.mem_Hom.mp hf).1
  have hgc : g ∈ C.carrier' := (CAT_1.mem_Hom.mp hg).1
  have hdomO : CAT_1.dom (oppCat C) f = CAT_1.cod (oppCat C) g := by
    rw [oppCat_dom hC hfc, oppCat_cod hC hgc, (CAT_1.th5 hf).2, (CAT_1.th5 hg).1]
  exact (oppCat_comp_eq hC hgc hfc hdomO).symm

/-- Mizar `OPPCAT_1:17`: `(g (*) f) opp = (f opp) (*) (g opp)`. -/
theorem th17 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) :
    morOpp C (CAT_1.comp C g f) = CAT_1.comp (oppCat C) (morOpp C f) (morOpp C g) :=
  th16 hC hf hg

/-- Mizar `OPPCAT_1:18`: for `f, g` in `C opp` with `dom g = cod f`,
`opp (g (*) f) = (opp f) (*) (opp g)`. -/
theorem th18 {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ (oppCat C).carrier') (hg : g ∈ (oppCat C).carrier')
    (hdom : CAT_1.dom (oppCat C) g = CAT_1.cod (oppCat C) f) :
    oppMor C (CAT_1.comp (oppCat C) g f) = CAT_1.comp C (oppMor C f) (oppMor C g) :=
  oppCat_comp_eq hC hf hg hdom

/-- Mizar `OPPCAT_1:19`: `(g * f) opp = (f opp) (*) (g opp)`. -/
theorem th19 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) :
    morOpp C (CAT_1.comp C g f) = CAT_1.comp (oppCat C) (morOpp C f) (morOpp C g) :=
  th16 hC hf hg

/-- Mizar `OPPCAT_1:20`: `(id a) opp = id (a opp)`. -/
theorem th20 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}}
    (ha : a ∈ C.carrier) :
    morOpp C (CAT_1.idM C a) = CAT_1.idM (oppCat C) (objOpp C a) := by
  have hCo := oppCat_isCategory hC
  have hida : isMorphismOf C a a (CAT_1.idM C a) := CAT_1.th27 hC ha
  have hidaO : isMorphismOf (oppCat C) a a (CAT_1.idM C a) := homMorOpp_isMorphismOf hC hida
  have hidO : isMorphismOf (oppCat C) a a (CAT_1.idM (oppCat C) a) := CAT_1.th27 hCo ha
  have h1 : CAT_1.comp (oppCat C) (CAT_1.idM (oppCat C) a) (CAT_1.idM C a) = CAT_1.idM C a :=
    CAT_1.th28 hCo ha hidaO
  have h2 : CAT_1.comp (oppCat C) (CAT_1.idM (oppCat C) a) (CAT_1.idM C a) =
      CAT_1.idM (oppCat C) a := by
    have hdomO : CAT_1.dom (oppCat C) (CAT_1.idM (oppCat C) a) =
        CAT_1.cod (oppCat C) (CAT_1.idM C a) := by
      rw [(CAT_1.th5 hidO).1, (CAT_1.th5 hidaO).2]
    rw [oppCat_comp_eq hC (CAT_1.Hom_subset C a a _ hida)
      (CAT_1.Hom_subset (oppCat C) a a _ hidO) hdomO]
    exact CAT_1.th28 hC ha (th15 hC hidO)
  exact h1.symm.trans h2

private theorem oppCat_idM {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}}
    (ha : a ∈ C.carrier) : CAT_1.idM C a = CAT_1.idM (oppCat C) a :=
  th20 hC ha

private theorem oppCat_compM {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) :
    CAT_1.comp C g f = CAT_1.comp (oppCat C) f g :=
  th16 hC hf hg

/-- Mizar `OPPCAT_1:21`: `opp (id a) = id (opp a)`. -/
theorem th21 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}}
    (ha : a ∈ (oppCat C).carrier) :
    oppMor C (CAT_1.idM (oppCat C) a) = CAT_1.idM C (oppObj C a) :=
  (th20 hC ha).symm

-- ============================================================================
-- Monic, Epi, Invertible, Initial, Terminal in C opp (Th22–Th26)
-- ============================================================================

/-- Mizar `OPPCAT_1:22`: `f opp is monic iff f is epi`. -/
theorem th22 {C : CatStr.{u}} (hC : isCategory C) {a b f : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) :
    CAT_1.isMonic (oppCat C) (objOpp C b) (objOpp C a) (morOpp C f) ↔
    CAT_1.isEpi C a b f := by
  constructor
  · intro hmon
    refine ⟨hf, fun c hc g1 g2 hg1 hg2 heq => ?_⟩
    have hg1O : isMorphismOf (oppCat C) c b g1 := homMorOpp_isMorphismOf hC hg1
    have hg2O : isMorphismOf (oppCat C) c b g2 := homMorOpp_isMorphismOf hC hg2
    have heqO : CAT_1.comp (oppCat C) f g1 = CAT_1.comp (oppCat C) f g2 := by
      rw [← oppCat_compM hC hf hg1, ← oppCat_compM hC hf hg2]
      exact heq
    exact hmon.2 c hc g1 g2 hg1O hg2O heqO
  · intro hepi
    refine ⟨homMorOpp_isMorphismOf hC hf, fun c hc g1 g2 hg1 hg2 heq => ?_⟩
    have hg1C : isMorphismOf C b c g1 := th15 hC hg1
    have hg2C : isMorphismOf C b c g2 := th15 hC hg2
    have heqC : CAT_1.comp C g1 f = CAT_1.comp C g2 f := by
      rw [oppCat_compM hC hf hg1C, oppCat_compM hC hf hg2C]
      exact heq
    exact hepi.2 c hc g1 g2 hg1C hg2C heqC

/-- Mizar `OPPCAT_1:23`: `f opp is epi iff f is monic`. -/
theorem th23 {C : CatStr.{u}} (hC : isCategory C) {b c f : TarskiSet.{u}}
    (hf : isMorphismOf C b c f) :
    CAT_1.isEpi (oppCat C) (objOpp C c) (objOpp C b) (morOpp C f) ↔
    CAT_1.isMonic C b c f := by
  constructor
  · intro hepi
    refine ⟨hf, fun a ha g1 g2 hg1 hg2 heq => ?_⟩
    have hg1O : isMorphismOf (oppCat C) b a g1 := homMorOpp_isMorphismOf hC hg1
    have hg2O : isMorphismOf (oppCat C) b a g2 := homMorOpp_isMorphismOf hC hg2
    have heqO : CAT_1.comp (oppCat C) g1 f = CAT_1.comp (oppCat C) g2 f := by
      rw [← oppCat_compM hC hg1 hf, ← oppCat_compM hC hg2 hf]
      exact heq
    exact hepi.2 a ha g1 g2 hg1O hg2O heqO
  · intro hmon
    refine ⟨homMorOpp_isMorphismOf hC hf, fun a ha g1 g2 hg1 hg2 heq => ?_⟩
    have hg1C : isMorphismOf C a b g1 := th15 hC hg1
    have hg2C : isMorphismOf C a b g2 := th15 hC hg2
    have heqC : CAT_1.comp C f g1 = CAT_1.comp C f g2 := by
      rw [oppCat_compM hC hg1C hf, oppCat_compM hC hg2C hf]
      exact heq
    exact hmon.2 a ha g1 g2 hg1C hg2C heqC

/-- Mizar `OPPCAT_1:24`: `f opp is invertible iff f is invertible`. -/
theorem th24 {C : CatStr.{u}} (hC : isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (hf : isMorphismOf C a b f) :
    CAT_1.isInvertible (oppCat C) (objOpp C b) (objOpp C a) (morOpp C f) ↔
    CAT_1.isInvertible C a b f := by
  constructor
  · intro ⟨_, g, hg, hfg, hgf⟩
    have hgC : isMorphismOf C b a g := th15 hC hg
    refine ⟨hf, g, hgC, ?_, ?_⟩
    · rw [oppCat_compM hC hgC hf, hgf, ← oppCat_idM hC hb]
    · rw [oppCat_compM hC hf hgC, hfg, ← oppCat_idM hC ha]
  · intro ⟨_, g, hg, hfg, hgf⟩
    have hgO : isMorphismOf (oppCat C) a b g := homMorOpp_isMorphismOf hC hg
    refine ⟨homMorOpp_isMorphismOf hC hf, g, hgO, ?_, ?_⟩
    · rw [← oppCat_compM hC hf hg, hgf, oppCat_idM hC ha]
    · rw [← oppCat_compM hC hg hf, hfg, oppCat_idM hC hb]

/-- Mizar `OPPCAT_1:25`: `c is initial iff c opp is terminal`. -/
theorem th25 {C : CatStr.{u}} (hC : isCategory C) {c : TarskiSet.{u}} :
    CAT_1.isInitial C c ↔ CAT_1.isTerminal (oppCat C) (objOpp C c) := by
  constructor
  · intro hinit b hb
    rcases hinit b hb with ⟨f, hf, huniq⟩
    refine ⟨f, homMorOpp_isMorphismOf hC hf, fun g hg => ?_⟩
    exact huniq g (th15 hC hg)
  · intro hterm b hb
    rcases hterm b hb with ⟨f, hf, huniq⟩
    refine ⟨f, th15 hC hf, fun g hg => ?_⟩
    exact huniq g (homMorOpp_isMorphismOf hC hg)

/-- Mizar `OPPCAT_1:26`: `c opp is initial iff c is terminal`. -/
theorem th26 {C : CatStr.{u}} (hC : isCategory C) {c : TarskiSet.{u}} :
    CAT_1.isInitial (oppCat C) (objOpp C c) ↔ CAT_1.isTerminal C c := by
  constructor
  · intro hinit b hb
    rcases hinit b hb with ⟨f, hf, huniq⟩
    refine ⟨f, th15 hC hf, fun g hg => ?_⟩
    exact huniq g (homMorOpp_isMorphismOf hC hg)
  · intro hterm b hb
    rcases hterm b hb with ⟨f, hf, huniq⟩
    refine ⟨f, homMorOpp_isMorphismOf hC hf, fun g hg => ?_⟩
    exact huniq g (th15 hC hg)

-- ============================================================================
-- /*S and Contravariant Functors (Def8–Def9, Th27–Th38)
-- ============================================================================

/-- Mizar `OPPCAT_1:def 8`: `/*S`, the morphism map `C -> B` induced by `S : C opp -> B`. -/
abbrev slashStar (_C _B : CatStr.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} := S

theorem slashStar_isFunctionOf {C B : CatStr.{u}} {S : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S (oppCat C).carrier' B.carrier') :
    FUNCT_2.isFunctionOf (slashStar C B S) C.carrier' B.carrier' := hS

theorem slashStar_def {C B : CatStr.{u}} (S f : TarskiSet.{u}) :
    FUNCT_1.apply (slashStar C B S) f = FUNCT_1.apply S (morOpp C f) := rfl

theorem slashStar_unique {C B : CatStr.{u}} {S T : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S (oppCat C).carrier' B.carrier')
    (hT : FUNCT_2.isFunctionOf T C.carrier' B.carrier')
    (heq : ∀ f, f ∈ C.carrier' → FUNCT_1.apply T f = FUNCT_1.apply S (morOpp C f)) :
    T = slashStar C B S :=
  FUNCT_2.th12 hT hS heq

/-- Mizar `OPPCAT_1:27`: `(/*S).(opp f) = S.f`. -/
theorem th27 (C B : CatStr.{u}) (S f : TarskiSet.{u}) :
    FUNCT_1.apply (slashStar C B S) (oppMor C f) = FUNCT_1.apply S f := rfl

private theorem slashStar_id_functor {C B : CatStr.{u}} (hC : isCategory C)
    {S : TarskiSet.{u}} (hS : isFunctor (oppCat C) B S) :
    ∀ c, c ∈ C.carrier → ∃ d, d ∈ B.carrier ∧
      FUNCT_1.apply (slashStar C B S) (CAT_1.idM C c) = CAT_1.idM B d := by
  intro c hc
  rcases CAT_1.th62 hS hc with ⟨d, hd, hSd⟩
  refine ⟨d, hd, ?_⟩
  change FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM B d
  rw [oppCat_idM hC hc]
  exact hSd

/-- Mizar `OPPCAT_1:28`: for a functor `S : C opp -> B`, `(Obj /*S).c = (Obj S).(c opp)`. -/
theorem th28 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isFunctor (oppCat C) B S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C B (slashStar C B S)) c =
      FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) (objOpp C c) := by
  have hd_mem : FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) (objOpp C c) ∈ B.carrier :=
    CAT_1.objApply_mem hB hS hc
  have heq : FUNCT_1.apply (slashStar C B S) (CAT_1.idM C c) =
      CAT_1.idM B (FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) (objOpp C c)) := by
    change FUNCT_1.apply S (CAT_1.idM C c) = _
    rw [oppCat_idM hC hc]
    exact CAT_1.th68 hB hS hc
  exact CAT_1.th66 hB (slashStar_id_functor hC hS) hc hd_mem heq

/-- Mizar `OPPCAT_1:29`: for a functor `S : C opp -> B`, `(Obj /*S).(opp c) = (Obj S).c`. -/
theorem th29 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isFunctor (oppCat C) B S) (hc : c ∈ (oppCat C).carrier) :
    FUNCT_1.apply (CAT_1.Obj C B (slashStar C B S)) (oppObj C c) =
      FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) c :=
  th28 hC hB hS hc

/-- Mizar `OPPCAT_1:def 9`: `Contravariant_Functor of C, D`. -/
def isContravariantFunctor (C D : CatStr.{u}) (S : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf S C.carrier' D.carrier' ∧
  (∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM D d) ∧
  (∀ f, f ∈ C.carrier' →
    FUNCT_1.apply S (CAT_1.idM C (CAT_1.dom C f)) =
      CAT_1.idM D (CAT_1.cod D (FUNCT_1.apply S f)) ∧
    FUNCT_1.apply S (CAT_1.idM C (CAT_1.cod C f)) =
      CAT_1.idM D (CAT_1.dom D (FUNCT_1.apply S f))) ∧
  (∀ f g, f ∈ C.carrier' → g ∈ C.carrier' → CAT_1.dom C g = CAT_1.cod C f →
    FUNCT_1.apply S (CAT_1.comp C g f) =
      CAT_1.comp D (FUNCT_1.apply S f) (FUNCT_1.apply S g))

/-- Mizar `OPPCAT_1:30`: for a contravariant functor `S`, `S.(id c) = id d -> (Obj S).c = d`. -/
theorem th30 {C D : CatStr.{u}} (hD : isCategory D) {S c d : TarskiSet.{u}}
    (hS : isContravariantFunctor C D S) (hc : c ∈ C.carrier) (hd : d ∈ D.carrier)
    (heq : FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM D d) :
    FUNCT_1.apply (CAT_1.Obj C D S) c = d :=
  CAT_1.th66 hD hS.2.1 hc hd heq

/-- Mizar `OPPCAT_1:31`: for a contravariant functor `S`, `S.(id c) = id ((Obj S).c)`. -/
theorem th31 {C D : CatStr.{u}} (hD : isCategory D) {S c : TarskiSet.{u}}
    (hS : isContravariantFunctor C D S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM D (FUNCT_1.apply (CAT_1.Obj C D S) c) := by
  rcases hS.2.1 c hc with ⟨d, hd, hSd⟩
  rw [th30 hD hS hc hd hSd]
  exact hSd

/-- Mizar `OPPCAT_1:32`: for a contravariant functor `S`,
`(Obj S).(dom f) = cod (S.f) & (Obj S).(cod f) = dom (S.f)`. -/
theorem th32 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {S f : TarskiSet.{u}} (hS : isContravariantFunctor C D S) (hf : f ∈ C.carrier') :
    FUNCT_1.apply (CAT_1.Obj C D S) (CAT_1.dom C f) = CAT_1.cod D (FUNCT_1.apply S f) ∧
    FUNCT_1.apply (CAT_1.Obj C D S) (CAT_1.cod C f) = CAT_1.dom D (FUNCT_1.apply S f) := by
  have hSf : FUNCT_1.apply S f ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hf
  have h2 := hS.2.2.1 f hf
  exact ⟨th30 hD hS (CAT_1.dom_mem hC.1 hf) (CAT_1.cod_mem hD.1 hSf) h2.1,
         th30 hD hS (CAT_1.cod_mem hC.1 hf) (CAT_1.dom_mem hD.1 hSf) h2.2⟩

/-- Mizar `OPPCAT_1:33`: for a contravariant functor `S`, `dom g = cod f -> dom (S.f) = cod (S.g)`. -/
theorem th33 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {S f g : TarskiSet.{u}} (hS : isContravariantFunctor C D S)
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdom : CAT_1.dom C g = CAT_1.cod C f) :
    CAT_1.dom D (FUNCT_1.apply S f) = CAT_1.cod D (FUNCT_1.apply S g) := by
  rw [← (th32 hC hD hS hf).2, ← (th32 hC hD hS hg).1, hdom]

/-- Mizar `OPPCAT_1:34`: for a functor `S : C opp -> B`, `/*S` is a contravariant functor `C -> B`. -/
theorem th34 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S : TarskiSet.{u}} (hS : isFunctor (oppCat C) B S) :
    isContravariantFunctor C B (slashStar C B S) := by
  have hCo := oppCat_isCategory hC
  refine ⟨hS.1, slashStar_id_functor hC hS, ?_, ?_⟩
  · intro f hf
    change FUNCT_1.apply S (CAT_1.idM C (CAT_1.dom C f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM C (CAT_1.cod C f)) = _
    rw [oppCat_idM hC (CAT_1.dom_mem hC.1 hf), oppCat_idM hC (CAT_1.cod_mem hC.1 hf)]
    change FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.dom C f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.cod C f)) = _
    rw [← oppCat_cod hC hf, ← oppCat_dom hC hf]
    have h63 := CAT_1.th63 hS hf
    exact ⟨h63.2, h63.1⟩
  · intro f g hf hg hdom
    have hdomO : CAT_1.dom (oppCat C) f = CAT_1.cod (oppCat C) g := by
      rw [oppCat_dom hC hf, oppCat_cod hC hg]
      exact hdom.symm
    change FUNCT_1.apply S (CAT_1.comp C g f) = _
    rw [← oppCat_comp_eq hC hg hf hdomO]
    exact (CAT_1.th64 hCo hB hS hg hf hdomO).2

/-- Existence of a Contravariant_Functor between any two categories (Mizar `Def9` existence). -/
theorem exists_isContravariantFunctor {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D) :
    ∃ S, isContravariantFunctor C D S := by
  rcases CAT_1.exists_isFunctor (oppCat_isCategory hC) hD with ⟨S, hS⟩
  exact ⟨slashStar C D S, th34 hC hD hS⟩

/-- Mizar `OPPCAT_1:35`: the composition of two contravariant functors is a covariant functor. -/
theorem th35 {C B D : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S1 S2 : TarskiSet.{u}}
    (hS1 : isContravariantFunctor C B S1) (hS2 : isContravariantFunctor B D S2) :
    isFunctor C D (RELAT_1.comp S1 S2) := by
  have hcomp_fn : FUNCT_2.isFunctionOf (RELAT_1.comp S1 S2) C.carrier' D.carrier' :=
    isFunctionOf_comp hS1.1 hS2.1 hB.2.1
  apply CAT_1.th61 hC hcomp_fn
  · intro c hc
    rcases hS1.2.1 c hc with ⟨b, hb, h1⟩
    rcases hS2.2.1 b hb with ⟨d, hd, h2⟩
    have hidc : CAT_1.idM C c ∈ C.carrier' := CAT_1.Hom_subset C c c _ (CAT_1.th27 hC hc)
    exact ⟨d, hd, by rw [comp_apply hS1.1 hS2.1 hB.2.1 hidc, h1, h2]⟩
  · intro f hf
    have hS1f : FUNCT_1.apply S1 f ∈ B.carrier' := CAT_1.functor_apply_mem hB hS1.1 hf
    have hdom_id : CAT_1.idM C (CAT_1.dom C f) ∈ C.carrier' :=
      CAT_1.Hom_subset C _ _ _ (CAT_1.th27 hC (CAT_1.dom_mem hC.1 hf))
    have hcod_id : CAT_1.idM C (CAT_1.cod C f) ∈ C.carrier' :=
      CAT_1.Hom_subset C _ _ _ (CAT_1.th27 hC (CAT_1.cod_mem hC.1 hf))
    rw [comp_apply hS1.1 hS2.1 hB.2.1 hdom_id, comp_apply hS1.1 hS2.1 hB.2.1 hcod_id,
      comp_apply hS1.1 hS2.1 hB.2.1 hf]
    rw [(hS1.2.2.1 f hf).1, (hS1.2.2.1 f hf).2]
    exact ⟨(hS2.2.2.1 _ hS1f).2, (hS2.2.2.1 _ hS1f).1⟩
  · intro f g hf hg hdom
    have hS1f : FUNCT_1.apply S1 f ∈ B.carrier' := CAT_1.functor_apply_mem hB hS1.1 hf
    have hS1g : FUNCT_1.apply S1 g ∈ B.carrier' := CAT_1.functor_apply_mem hB hS1.1 hg
    have hgf : CAT_1.comp C g f ∈ C.carrier' :=
      CAT_1.comp_mem ((CAT_1.th15 hC hf hg).mp hdom)
    have hdomB : CAT_1.dom B (FUNCT_1.apply S1 f) = CAT_1.cod B (FUNCT_1.apply S1 g) :=
      th33 hC hB hS1 hf hg hdom
    rw [comp_apply hS1.1 hS2.1 hB.2.1 hgf, comp_apply hS1.1 hS2.1 hB.2.1 hg,
      comp_apply hS1.1 hS2.1 hB.2.1 hf]
    rw [hS1.2.2.2 f g hf hg hdom]
    exact hS2.2.2.2 _ _ hS1g hS1f hdomB

private theorem slashStar_id_contra {C B : CatStr.{u}} (hC : isCategory C)
    {S : TarskiSet.{u}} (hS : isContravariantFunctor (oppCat C) B S) :
    ∀ c, c ∈ C.carrier → ∃ d, d ∈ B.carrier ∧
      FUNCT_1.apply (slashStar C B S) (CAT_1.idM C c) = CAT_1.idM B d := by
  intro c hc
  rcases hS.2.1 c hc with ⟨d, hd, hSd⟩
  refine ⟨d, hd, ?_⟩
  change FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM B d
  rw [oppCat_idM hC hc]
  exact hSd

/-- Mizar `OPPCAT_1:36`: for a contravariant functor `S : C opp -> B`,
`(Obj /*S).c = (Obj S).(c opp)`. -/
theorem th36 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isContravariantFunctor (oppCat C) B S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C B (slashStar C B S)) c =
      FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) (objOpp C c) := by
  have hd_mem : FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) (objOpp C c) ∈ B.carrier :=
    FUNCT_2.th5 (CAT_1.Obj_spec hB hS.2.1).1 hB.1 hc
  have heq : FUNCT_1.apply (slashStar C B S) (CAT_1.idM C c) =
      CAT_1.idM B (FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) (objOpp C c)) := by
    change FUNCT_1.apply S (CAT_1.idM C c) = _
    rw [oppCat_idM hC hc]
    exact th31 hB hS hc
  exact CAT_1.th66 hB (slashStar_id_contra hC hS) hc hd_mem heq

/-- Mizar `OPPCAT_1:37`: for a contravariant functor `S : C opp -> B`,
`(Obj /*S).(opp c) = (Obj S).c`. -/
theorem th37 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isContravariantFunctor (oppCat C) B S)
    (hc : c ∈ (oppCat C).carrier) :
    FUNCT_1.apply (CAT_1.Obj C B (slashStar C B S)) (oppObj C c) =
      FUNCT_1.apply (CAT_1.Obj (oppCat C) B S) c :=
  th36 hC hB hS hc

/-- Mizar `OPPCAT_1:38`: for a contravariant functor `S : C opp -> B`,
`/*S` is a covariant functor `C -> B`. -/
theorem th38 {C B : CatStr.{u}} (hC : isCategory C)
    {S : TarskiSet.{u}} (hS : isContravariantFunctor (oppCat C) B S) :
    isFunctor C B (slashStar C B S) := by
  apply CAT_1.th61 hC hS.1 (slashStar_id_contra hC hS)
  · intro f hf
    change FUNCT_1.apply S (CAT_1.idM C (CAT_1.dom C f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM C (CAT_1.cod C f)) = _
    rw [oppCat_idM hC (CAT_1.dom_mem hC.1 hf), oppCat_idM hC (CAT_1.cod_mem hC.1 hf)]
    change FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.dom C f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.cod C f)) = _
    rw [← oppCat_cod hC hf, ← oppCat_dom hC hf]
    have h2 := hS.2.2.1 f hf
    exact ⟨h2.2, h2.1⟩
  · intro f g hf hg hdom
    have hdomO : CAT_1.dom (oppCat C) f = CAT_1.cod (oppCat C) g := by
      rw [oppCat_dom hC hf, oppCat_cod hC hg]
      exact hdom.symm
    change FUNCT_1.apply S (CAT_1.comp C g f) = _
    rw [← oppCat_comp_eq hC hg hf hdomO]
    exact hS.2.2.2 g f hg hf hdomO

-- ============================================================================
-- *'S and S*' (Def10–Def11, Th39–Th64)
-- ============================================================================

/-- Mizar `OPPCAT_1:def 10`: `*'S`, the morphism map `C opp -> B` induced by `S : C -> B`. -/
abbrev starLeft (_C _B : CatStr.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} := S

theorem starLeft_isFunctionOf {C B : CatStr.{u}} {S : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S C.carrier' B.carrier') :
    FUNCT_2.isFunctionOf (starLeft C B S) (oppCat C).carrier' B.carrier' := hS

theorem starLeft_def {C B : CatStr.{u}} (S f : TarskiSet.{u}) :
    FUNCT_1.apply (starLeft C B S) f = FUNCT_1.apply S (oppMor C f) := rfl

theorem starLeft_unique {C B : CatStr.{u}} {S T : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S C.carrier' B.carrier')
    (hT : FUNCT_2.isFunctionOf T (oppCat C).carrier' B.carrier')
    (heq : ∀ f, f ∈ (oppCat C).carrier' → FUNCT_1.apply T f = FUNCT_1.apply S (oppMor C f)) :
    T = starLeft C B S :=
  FUNCT_2.th12 hT hS heq

/-- Mizar `OPPCAT_1:def 11`: `S*'`, the morphism map `C -> B opp` induced by `S : C -> B`. -/
abbrev starRight (_C _B : CatStr.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} := S

theorem starRight_isFunctionOf {C B : CatStr.{u}} {S : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S C.carrier' B.carrier') :
    FUNCT_2.isFunctionOf (starRight C B S) C.carrier' (oppCat B).carrier' := hS

theorem starRight_def {C B : CatStr.{u}} (S f : TarskiSet.{u}) :
    FUNCT_1.apply (starRight C B S) f = morOpp B (FUNCT_1.apply S f) := rfl

theorem starRight_unique {C B : CatStr.{u}} {S T : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S C.carrier' B.carrier')
    (hT : FUNCT_2.isFunctionOf T C.carrier' (oppCat B).carrier')
    (heq : ∀ f, f ∈ C.carrier' → FUNCT_1.apply T f = morOpp B (FUNCT_1.apply S f)) :
    T = starRight C B S :=
  FUNCT_2.th12 hT hS heq

/-- Mizar `OPPCAT_1:39`: `(*'S).(f opp) = S.f`. -/
theorem th39 (C B : CatStr.{u}) (S f : TarskiSet.{u}) :
    FUNCT_1.apply (starLeft C B S) (morOpp C f) = FUNCT_1.apply S f := rfl

private theorem starLeft_id_functor {C B : CatStr.{u}} (hC : isCategory C)
    {S : TarskiSet.{u}} (hS : isFunctor C B S) :
    ∀ c, c ∈ (oppCat C).carrier → ∃ d, d ∈ B.carrier ∧
      FUNCT_1.apply (starLeft C B S) (CAT_1.idM (oppCat C) c) = CAT_1.idM B d := by
  intro c hc
  rcases CAT_1.th62 hS hc with ⟨d, hd, hSd⟩
  refine ⟨d, hd, ?_⟩
  change FUNCT_1.apply S (CAT_1.idM (oppCat C) c) = CAT_1.idM B d
  rw [← oppCat_idM hC hc]
  exact hSd

/-- Mizar `OPPCAT_1:40`: for a functor `S : C -> B`, `(Obj *'S).c = (Obj S).(opp c)`. -/
theorem th40 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isFunctor C B S) (hc : c ∈ (oppCat C).carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) B (starLeft C B S)) c =
      FUNCT_1.apply (CAT_1.Obj C B S) (oppObj C c) := by
  have hd_mem : FUNCT_1.apply (CAT_1.Obj C B S) (oppObj C c) ∈ B.carrier :=
    CAT_1.objApply_mem hB hS hc
  have heq : FUNCT_1.apply (starLeft C B S) (CAT_1.idM (oppCat C) c) =
      CAT_1.idM B (FUNCT_1.apply (CAT_1.Obj C B S) (oppObj C c)) := by
    change FUNCT_1.apply S (CAT_1.idM (oppCat C) c) = _
    rw [← oppCat_idM hC hc]
    exact CAT_1.th68 hB hS hc
  exact CAT_1.th66 hB (starLeft_id_functor hC hS) hc hd_mem heq

/-- Mizar `OPPCAT_1:41`: for a functor `S : C -> B`, `(Obj *'S).(c opp) = (Obj S).c`. -/
theorem th41 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isFunctor C B S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) B (starLeft C B S)) (objOpp C c) =
      FUNCT_1.apply (CAT_1.Obj C B S) c :=
  th40 hC hB hS hc

private theorem starRight_id_functor {C B : CatStr.{u}} (hB : isCategory B)
    {S : TarskiSet.{u}} (hS : isFunctor C B S) :
    ∀ c, c ∈ C.carrier → ∃ d, d ∈ (oppCat B).carrier ∧
      FUNCT_1.apply (starRight C B S) (CAT_1.idM C c) = CAT_1.idM (oppCat B) d := by
  intro c hc
  rcases CAT_1.th62 hS hc with ⟨d, hd, hSd⟩
  refine ⟨d, hd, ?_⟩
  change FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM (oppCat B) d
  rw [← oppCat_idM hB hd]
  exact hSd

/-- Mizar `OPPCAT_1:42`: for a functor `S : C -> B`, `(Obj S*').c = ((Obj S).c) opp`. -/
theorem th42 {C B : CatStr.{u}} (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isFunctor C B S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C (oppCat B) (starRight C B S)) c =
      objOpp B (FUNCT_1.apply (CAT_1.Obj C B S) c) := by
  have hBo := oppCat_isCategory hB
  have hd_mem : FUNCT_1.apply (CAT_1.Obj C B S) c ∈ B.carrier :=
    CAT_1.objApply_mem hB hS hc
  have heq : FUNCT_1.apply (starRight C B S) (CAT_1.idM C c) =
      CAT_1.idM (oppCat B) (objOpp B (FUNCT_1.apply (CAT_1.Obj C B S) c)) := by
    change FUNCT_1.apply S (CAT_1.idM C c) = _
    rw [← oppCat_idM hB hd_mem]
    exact CAT_1.th68 hB hS hc
  exact CAT_1.th66 hBo (starRight_id_functor hB hS) hc hd_mem heq

private theorem starLeft_id_contra {C B : CatStr.{u}} (hC : isCategory C)
    {S : TarskiSet.{u}} (hS : isContravariantFunctor C B S) :
    ∀ c, c ∈ (oppCat C).carrier → ∃ d, d ∈ B.carrier ∧
      FUNCT_1.apply (starLeft C B S) (CAT_1.idM (oppCat C) c) = CAT_1.idM B d := by
  intro c hc
  rcases hS.2.1 c hc with ⟨d, hd, hSd⟩
  refine ⟨d, hd, ?_⟩
  change FUNCT_1.apply S (CAT_1.idM (oppCat C) c) = CAT_1.idM B d
  rw [← oppCat_idM hC hc]
  exact hSd

/-- Mizar `OPPCAT_1:43`: for a contravariant functor `S : C -> B`,
`(Obj *'S).c = (Obj S).(opp c)`. -/
theorem th43 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isContravariantFunctor C B S) (hc : c ∈ (oppCat C).carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) B (starLeft C B S)) c =
      FUNCT_1.apply (CAT_1.Obj C B S) (oppObj C c) := by
  have hd_mem : FUNCT_1.apply (CAT_1.Obj C B S) (oppObj C c) ∈ B.carrier :=
    FUNCT_2.th5 (CAT_1.Obj_spec hB hS.2.1).1 hB.1 hc
  have heq : FUNCT_1.apply (starLeft C B S) (CAT_1.idM (oppCat C) c) =
      CAT_1.idM B (FUNCT_1.apply (CAT_1.Obj C B S) (oppObj C c)) := by
    change FUNCT_1.apply S (CAT_1.idM (oppCat C) c) = _
    rw [← oppCat_idM hC hc]
    exact th31 hB hS hc
  exact CAT_1.th66 hB (starLeft_id_contra hC hS) hc hd_mem heq

/-- Mizar `OPPCAT_1:44`: for a contravariant functor `S : C -> B`,
`(Obj *'S).(c opp) = (Obj S).c`. -/
theorem th44 {C B : CatStr.{u}} (hC : isCategory C) (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isContravariantFunctor C B S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) B (starLeft C B S)) (objOpp C c) =
      FUNCT_1.apply (CAT_1.Obj C B S) c :=
  th43 hC hB hS hc

private theorem starRight_id_contra {C B : CatStr.{u}} (hB : isCategory B)
    {S : TarskiSet.{u}} (hS : isContravariantFunctor C B S) :
    ∀ c, c ∈ C.carrier → ∃ d, d ∈ (oppCat B).carrier ∧
      FUNCT_1.apply (starRight C B S) (CAT_1.idM C c) = CAT_1.idM (oppCat B) d := by
  intro c hc
  rcases hS.2.1 c hc with ⟨d, hd, hSd⟩
  refine ⟨d, hd, ?_⟩
  change FUNCT_1.apply S (CAT_1.idM C c) = CAT_1.idM (oppCat B) d
  rw [← oppCat_idM hB hd]
  exact hSd

/-- Mizar `OPPCAT_1:45`: for a contravariant functor `S : C -> B`,
`(Obj S*').c = ((Obj S).c) opp`. -/
theorem th45 {C B : CatStr.{u}} (hB : isCategory B)
    {S c : TarskiSet.{u}} (hS : isContravariantFunctor C B S) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C (oppCat B) (starRight C B S)) c =
      objOpp B (FUNCT_1.apply (CAT_1.Obj C B S) c) := by
  have hBo := oppCat_isCategory hB
  have hd_mem : FUNCT_1.apply (CAT_1.Obj C B S) c ∈ B.carrier :=
    FUNCT_2.th5 (CAT_1.Obj_spec hB hS.2.1).1 hB.1 hc
  have heq : FUNCT_1.apply (starRight C B S) (CAT_1.idM C c) =
      CAT_1.idM (oppCat B) (objOpp B (FUNCT_1.apply (CAT_1.Obj C B S) c)) := by
    change FUNCT_1.apply S (CAT_1.idM C c) = _
    rw [← oppCat_idM hB hd_mem]
    exact th31 hB hS hc
  exact CAT_1.th66 hBo (starRight_id_contra hB hS) hc hd_mem heq

/-- Mizar `OPPCAT_1:46`: `(*'F*').(f opp) = (F.f) opp`. -/
theorem th46 (C D : CatStr.{u}) (F f : TarskiSet.{u}) :
    FUNCT_1.apply (starRight (oppCat C) D (starLeft C D F)) (morOpp C f) =
      morOpp D (FUNCT_1.apply F f) := rfl

/-- Mizar `OPPCAT_1:47`: `/*(*'S) = S`. -/
theorem th47 (C D : CatStr.{u}) (S : TarskiSet.{u}) :
    slashStar C D (starLeft C D S) = S := rfl

/-- Mizar `OPPCAT_1:48`: `*'(/*S) = S`. -/
theorem th48 (C D : CatStr.{u}) (S : TarskiSet.{u}) :
    starLeft C D (slashStar C D S) = S := rfl

/-- Mizar `OPPCAT_1:49`: `(*'S)*' = *'(S*')`. -/
theorem th49 (C D : CatStr.{u}) (S : TarskiSet.{u}) :
    starRight (oppCat C) D (starLeft C D S) =
      starLeft C (oppCat D) (starRight C D S) := rfl

/-- Mizar `OPPCAT_1:50`: `(S*')*' = S`. -/
theorem th50 (C D : CatStr.{u}) (S : TarskiSet.{u}) :
    starRight C (oppCat D) (starRight C D S) = S := rfl

/-- Mizar `OPPCAT_1:51`: `*'(*'S) = S`. -/
theorem th51 (C D : CatStr.{u}) (S : TarskiSet.{u}) :
    starLeft (oppCat C) D (starLeft C D S) = S := rfl

/-- Mizar `OPPCAT_1:52`: `*'(T * S) = T * (*'S)`. -/
theorem th52 (C B D : CatStr.{u}) (S T : TarskiSet.{u}) :
    starLeft C D (RELAT_1.comp S T) = RELAT_1.comp (starLeft C B S) T := rfl

/-- Mizar `OPPCAT_1:53`: `(T * S)*' = (T*') * S`. -/
theorem th53 (C B D : CatStr.{u}) (S T : TarskiSet.{u}) :
    starRight C D (RELAT_1.comp S T) = RELAT_1.comp S (starRight B D T) := rfl

/-- Mizar `OPPCAT_1:54`: `*'(F2 * F1)*' = (*'F2*') * (*'F1*')`. -/
theorem th54 (C B D : CatStr.{u}) (F1 F2 : TarskiSet.{u}) :
    starRight (oppCat C) D (starLeft C D (RELAT_1.comp F1 F2)) =
      RELAT_1.comp (starRight (oppCat C) B (starLeft C B F1))
        (starRight (oppCat B) D (starLeft B D F2)) := rfl

/-- Mizar `OPPCAT_1:55`: for a contravariant functor `S : C -> D`,
`*'S` is a covariant functor `C opp -> D`. -/
theorem th55 {C D : CatStr.{u}} (hC : isCategory C)
    {S : TarskiSet.{u}} (hS : isContravariantFunctor C D S) :
    isFunctor (oppCat C) D (starLeft C D S) := by
  have hCo := oppCat_isCategory hC
  apply CAT_1.th61 hCo hS.1 (starLeft_id_contra hC hS)
  · intro f hf
    change FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.dom (oppCat C) f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.cod (oppCat C) f)) = _
    rw [oppCat_dom hC hf, oppCat_cod hC hf,
      ← th20 hC (CAT_1.cod_mem hC.1 hf), ← oppCat_idM hC (CAT_1.dom_mem hC.1 hf)]
    have h2 := hS.2.2.1 f hf
    exact ⟨h2.2, h2.1⟩
  · intro f g hf hg hdom
    have hdomC : CAT_1.dom C f = CAT_1.cod C g := by
      rw [← oppCat_cod hC hf, ← oppCat_dom hC hg]
      exact hdom.symm
    change FUNCT_1.apply S (CAT_1.comp (oppCat C) g f) = _
    rw [oppCat_comp_eq hC hf hg hdom]
    exact hS.2.2.2 g f hg hf hdomC

/-- Mizar `OPPCAT_1:56`: for a contravariant functor `S : C -> D`,
`S*'` is a covariant functor `C -> D opp`. -/
theorem th56 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {S : TarskiSet.{u}} (hS : isContravariantFunctor C D S) :
    isFunctor C (oppCat D) (starRight C D S) := by
  apply CAT_1.th61 (D := oppCat D) hC hS.1 (starRight_id_contra hD hS)
  · intro f hf
    have hSf : FUNCT_1.apply S f ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hf
    change FUNCT_1.apply S (CAT_1.idM C (CAT_1.dom C f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM C (CAT_1.cod C f)) = _
    rw [oppCat_dom hD hSf, oppCat_cod hD hSf,
      ← th20 hD (CAT_1.cod_mem hD.1 hSf), ← oppCat_idM hD (CAT_1.dom_mem hD.1 hSf)]
    exact hS.2.2.1 f hf
  · intro f g hf hg hdom
    have hSf : FUNCT_1.apply S f ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hf
    have hSg : FUNCT_1.apply S g ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hg
    have hdomD : CAT_1.dom (oppCat D) (FUNCT_1.apply S g) =
        CAT_1.cod (oppCat D) (FUNCT_1.apply S f) := by
      rw [oppCat_dom hD hSg, oppCat_cod hD hSf]
      exact (th33 hC hD hS hf hg hdom).symm
    change FUNCT_1.apply S (CAT_1.comp C g f) = _
    rw [oppCat_comp_eq hD hSf hSg hdomD]
    exact hS.2.2.2 f g hf hg hdom

/-- Mizar `OPPCAT_1:57`: for a functor `S : C -> D`,
`*'S` is a contravariant functor `C opp -> D`. -/
theorem th57 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {S : TarskiSet.{u}} (hS : isFunctor C D S) :
    isContravariantFunctor (oppCat C) D (starLeft C D S) := by
  refine ⟨hS.1, starLeft_id_functor hC hS, ?_, ?_⟩
  · intro f hf
    change FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.dom (oppCat C) f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM (oppCat C) (CAT_1.cod (oppCat C) f)) = _
    rw [oppCat_dom hC hf, oppCat_cod hC hf,
      ← th20 hC (CAT_1.cod_mem hC.1 hf), ← oppCat_idM hC (CAT_1.dom_mem hC.1 hf)]
    have h63 := CAT_1.th63 hS hf
    exact ⟨h63.2, h63.1⟩
  · intro f g hf hg hdom
    have hdomC : CAT_1.dom C f = CAT_1.cod C g := by
      rw [← oppCat_cod hC hf, ← oppCat_dom hC hg]
      exact hdom.symm
    change FUNCT_1.apply S (CAT_1.comp (oppCat C) g f) = _
    rw [oppCat_comp_eq hC hf hg hdom]
    exact (CAT_1.th64 hC hD hS hg hf hdomC).2

/-- Mizar `OPPCAT_1:58`: for a functor `S : C -> D`,
`S*'` is a contravariant functor `C -> D opp`. -/
theorem th58 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {S : TarskiSet.{u}} (hS : isFunctor C D S) :
    isContravariantFunctor C (oppCat D) (starRight C D S) := by
  refine ⟨hS.1, starRight_id_functor hD hS, ?_, ?_⟩
  · intro f hf
    have hSf : FUNCT_1.apply S f ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hf
    change FUNCT_1.apply S (CAT_1.idM C (CAT_1.dom C f)) = _ ∧
      FUNCT_1.apply S (CAT_1.idM C (CAT_1.cod C f)) = _
    rw [oppCat_cod hD hSf, oppCat_dom hD hSf,
      ← th20 hD (CAT_1.dom_mem hD.1 hSf), ← oppCat_idM hD (CAT_1.cod_mem hD.1 hSf)]
    exact CAT_1.th63 hS hf
  · intro f g hf hg hdom
    have hSf : FUNCT_1.apply S f ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hf
    have hSg : FUNCT_1.apply S g ∈ D.carrier' := CAT_1.functor_apply_mem hD hS.1 hg
    have h64 := CAT_1.th64 hC hD hS hf hg hdom
    have hdomO : CAT_1.dom (oppCat D) (FUNCT_1.apply S f) =
        CAT_1.cod (oppCat D) (FUNCT_1.apply S g) := by
      rw [oppCat_dom hD hSf, oppCat_cod hD hSg]
      exact h64.1.symm
    change FUNCT_1.apply S (CAT_1.comp C g f) = _
    rw [oppCat_comp_eq hD hSg hSf hdomO]
    exact h64.2

/-- Mizar `OPPCAT_1:59`: composition of a contravariant functor `S1 : C -> B`
followed by a covariant functor `S2 : B -> D` is a contravariant functor `C -> D`. -/
theorem th59 {C B D : CatStr.{u}} (hC : isCategory C) (hB : isCategory B) (hD : isCategory D)
    {S1 S2 : TarskiSet.{u}}
    (hS1 : isContravariantFunctor C B S1) (hS2 : isFunctor B D S2) :
    isContravariantFunctor C D (RELAT_1.comp S1 S2) := by
  have h1 : isFunctor (oppCat C) B (starLeft C B S1) := th55 hC hS1
  have hcomp : isFunctor (oppCat C) D (RELAT_1.comp (starLeft C B S1) S2) :=
    CAT_1.th73 (oppCat_isCategory hC) hB hD h1 hS2
  exact th34 hC hD hcomp

/-- Mizar `OPPCAT_1:60`: composition of a covariant functor `S1 : C -> B`
followed by a contravariant functor `S2 : B -> D` is a contravariant functor `C -> D`. -/
theorem th60 {C B D : CatStr.{u}} (hC : isCategory C) (hB : isCategory B) (hD : isCategory D)
    {S1 S2 : TarskiSet.{u}}
    (hS1 : isFunctor C B S1) (hS2 : isContravariantFunctor B D S2) :
    isContravariantFunctor C D (RELAT_1.comp S1 S2) := by
  have h1 : isContravariantFunctor (oppCat C) B (starLeft C B S1) := th57 hC hB hS1
  have hcomp : isFunctor (oppCat C) D (RELAT_1.comp (starLeft C B S1) S2) :=
    th35 (oppCat_isCategory hC) hB h1 hS2
  exact th34 hC hD hcomp

/-- Mizar `OPPCAT_1:61`: for a functor `F : C -> D`, `(Obj *'F*').(c opp) = ((Obj F).c) opp`. -/
theorem th61 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F c : TarskiSet.{u}} (hF : isFunctor C D F) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) (oppCat D) (starRight (oppCat C) D (starLeft C D F)))
      (objOpp C c) = objOpp D (FUNCT_1.apply (CAT_1.Obj C D F) c) := by
  have h1 := th45 hD (th57 hC hD hF) hc
  rw [h1]
  exact congrArg (objOpp D) (th41 hC hD hF hc)

/-- Mizar `OPPCAT_1:62`: for a contravariant functor `F : C -> D`,
`(Obj *'F*').(c opp) = ((Obj F).c) opp`. -/
theorem th62 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F c : TarskiSet.{u}} (hF : isContravariantFunctor C D F) (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) (oppCat D) (starRight (oppCat C) D (starLeft C D F)))
      (objOpp C c) = objOpp D (FUNCT_1.apply (CAT_1.Obj C D F) c) := by
  have h1 := th42 hD (th55 hC hF) hc
  rw [h1]
  exact congrArg (objOpp D) (th44 hC hD hF hc)

/-- Mizar `OPPCAT_1:63`: for a functor `F : C -> D`, `*'F*'` is a functor `C opp -> D opp`. -/
theorem th63 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isFunctor C D F) :
    isFunctor (oppCat C) (oppCat D) (starRight (oppCat C) D (starLeft C D F)) :=
  th56 (oppCat_isCategory hC) hD (th57 hC hD hF)

/-- Mizar `OPPCAT_1:64`: for a contravariant functor `F : C -> D`,
`*'F*'` is a contravariant functor `C opp -> D opp`. -/
theorem th64 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {F : TarskiSet.{u}} (hF : isContravariantFunctor C D F) :
    isContravariantFunctor (oppCat C) (oppCat D) (starRight (oppCat C) D (starLeft C D F)) :=
  th58 (oppCat_isCategory hC) hD (th55 hC hF)

-- ============================================================================
-- id* C and *id C (Def12, Th65–Th72)
-- ============================================================================

/-- Mizar `OPPCAT_1:def 12a`: `id* C = (id C)*'`, canonical contravariant functor `C -> C opp`. -/
noncomputable def idStar (C : CatStr.{u}) : TarskiSet.{u} :=
  starRight C C (CAT_1.idFunctor C)

theorem idStar_isContravariantFunctor {C : CatStr.{u}} (hC : isCategory C) :
    isContravariantFunctor C (oppCat C) (idStar C) :=
  th58 hC hC (CAT_1.th74 hC)

/-- Mizar `OPPCAT_1:def 12b`: `*id C = *'(id C)`, canonical contravariant functor `C opp -> C`. -/
noncomputable def starId (C : CatStr.{u}) : TarskiSet.{u} :=
  starLeft C C (CAT_1.idFunctor C)

theorem starId_isContravariantFunctor {C : CatStr.{u}} (hC : isCategory C) :
    isContravariantFunctor (oppCat C) C (starId C) :=
  th57 hC hC (CAT_1.th74 hC)

/-- Mizar `OPPCAT_1:65`: `(id* C).f = f opp`. -/
theorem th65 {C : CatStr.{u}} {f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    FUNCT_1.apply (idStar C) f = morOpp C f :=
  FUNCT_1.th18 hf

/-- Mizar `OPPCAT_1:66`: `(Obj id* C).c = c opp`. -/
theorem th66 {C : CatStr.{u}} (hC : isCategory C) {c : TarskiSet.{u}} (hc : c ∈ C.carrier) :
    FUNCT_1.apply (CAT_1.Obj C (oppCat C) (idStar C)) c = objOpp C c := by
  rw [idStar, CAT_1.idFunctor, th42 hC (CAT_1.th74 hC) hc]
  exact CAT_1.th67 hC (CAT_1.th74 hC) hc hc (FUNCT_1.th18 (CAT_1.Hom_subset C c c _ (CAT_1.th27 hC hc)))

/-- Mizar `OPPCAT_1:67`: `(*id C).f = opp f`. -/
theorem th67 {C : CatStr.{u}} {f : TarskiSet.{u}} (hf : f ∈ (oppCat C).carrier') :
    FUNCT_1.apply (starId C) f = oppMor C f :=
  FUNCT_1.th18 hf

/-- Mizar `OPPCAT_1:68`: `(Obj *id C).c = opp c`. -/
theorem th68 {C : CatStr.{u}} (hC : isCategory C) {c : TarskiSet.{u}}
    (hc : c ∈ (oppCat C).carrier) :
    FUNCT_1.apply (CAT_1.Obj (oppCat C) C (starId C)) c = oppObj C c := by
  rw [starId, CAT_1.idFunctor, th40 hC hC (CAT_1.th74 hC) hc]
  exact CAT_1.th67 hC (CAT_1.th74 hC) hc hc (FUNCT_1.th18 (CAT_1.Hom_subset C c c _ (CAT_1.th27 hC hc)))

/-- Mizar `OPPCAT_1:69`: `*'S = S * (*id C) & S*' = (id* D) * S`. -/
theorem th69 {C D : CatStr.{u}} (hD : isCategory D)
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S C.carrier' D.carrier') :
    starLeft C D S = RELAT_1.comp (starId C) S ∧
    starRight C D S = RELAT_1.comp S (idStar D) := by
  have hSdom : RELAT_1.dom S ⊆ C.carrier' := RELSET_1.relationOf_defined hS.1.2
  have hSrng : RELAT_1.rng S ⊆ D.carrier' := RELSET_1.relationOf_valued hS.1.2
  have hSrel : RELAT_1.isRelation S := hS.1.1.1
  have _ := hD
  exact ⟨(RELAT_1.th51 hSrel hSdom).symm, (RELAT_1.th53 hSrel hSrng).symm⟩

/-- Mizar `OPPCAT_1:70`: `g * f = (f opp) * (g opp)`. -/
theorem th70 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) :
    CAT_1.comp C g f = CAT_1.comp (oppCat C) (morOpp C f) (morOpp C g) :=
  th16 hC hf hg

/-- Mizar `OPPCAT_1:71`: `id a = id (a opp)`. -/
theorem th71 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}}
    (ha : a ∈ C.carrier) :
    CAT_1.idM C a = CAT_1.idM (oppCat C) (objOpp C a) :=
  th20 hC ha

/-- Mizar `OPPCAT_1:72`: `id a = id (opp a)`. -/
theorem th72 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}}
    (ha : a ∈ (oppCat C).carrier) :
    CAT_1.idM (oppCat C) a = CAT_1.idM C (oppObj C a) :=
  th21 hC ha

end OPPCAT_1
