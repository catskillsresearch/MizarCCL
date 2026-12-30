/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.GRAPH_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.WELLORD2

/-!
# CAT_1 — Introduction to Categories and Functors

1–1 translation of Mizar's `CAT_1` (`vendor/mml/cat_1.miz`,
*Introduction to Categories and Functors*, by Czesław Byliński).

Covers:
- Structure `CatStr` extending `GRAPH_1.MultiGraphStruct` with partial composition `Comp`
- Modes & definitions: `isObject`, `isMorphism`, `dom`, `cod`, `comp` (`g(*)f` / `g*f`),
  `Hom`, `isMorphismOf`, `isCategoryLike`, `isTransitive`, `isAssociative`,
  `isReflexive`, `withIdentities`, `oneCat` (`1Cat(o,m)`), `isCategory`, `idM` (`id a`),
  `isMonic`, `isEpi`, `isInvertible`, `invM` (`f"`), `isTerminal`, `isInitial`,
  `areIsomorphic`, `isFunctor`, `Obj`, `objApply`, `idFunctor` (`id C`),
  `isIsomorphicFunctor`, `isFull`, `isFaithful`, `homFunctor` (`hom(T,c,c')`).
- Cluster registrations and all 85 active theorems (`th1`–`th90`, skipping Mizar-canceled
  `th3`, `th10`, `th19`, `th20`, `th26`).
-/

@[expose] public section

namespace CAT_1

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 PARTFUN1 FUNCT_2 FUNCOP_1
open STRUCT_0 GRAPH_1

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem nonempty_exists {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

private theorem isFunctionOf_comp {f g X Y Z : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hY : Y ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z :=
  ⟨⟨FUNCT_1.comp_isFunction hf.1.1 hg.1.1, RELSET_1.comp_isRelationOf hf.1.2 hg.1.2⟩,
   FUNCT_2.th13 hf.1.2 hf.2 hg.1.2 hg.2 (fun h => absurd h hY)⟩

-- ============================================================================
-- Structure of a Category
-- ============================================================================

/-- Mizar `CAT_1`: `CatStr` extending `MultiGraphStruct` with partial composition. -/
structure CatStr extends GRAPH_1.MultiGraphStruct.{u} where
  Comp : TarskiSet.{u}
  hComp : PARTFUN1.isPartFunc Comp (ZFMISC_1.product carrier' carrier') carrier'

/-- Mizar `CAT_1`: `Object of C` is `Element of C`. -/
def isObject (C : CatStr.{u}) (a : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement a C.carrier

/-- Mizar `CAT_1`: `Morphism of C` is `Element of the carrier' of C`. -/
def isMorphism (C : CatStr.{u}) (f : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement f C.carrier'

/-- Domain of a morphism in `C` (inherited from `GRAPH_1.dom`). -/
noncomputable def dom (C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  GRAPH_1.dom C.toMultiGraphStruct f

/-- Codomain of a morphism in `C` (inherited from `GRAPH_1.cod`). -/
noncomputable def cod (C : CatStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  GRAPH_1.cod C.toMultiGraphStruct f

theorem dom_mem {C : CatStr.{u}} (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') : dom C f ∈ C.carrier := by
  have hnv : STRUCT_0.isNonVoid C.toTwoSorted := fun h => not_mem_empty f (h ▸ hf)
  rw [dom, GRAPH_1.def1 hnv hCne]
  exact FUNCT_2.th5 C.source_fun hCne hf

theorem cod_mem {C : CatStr.{u}} (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    {f : TarskiSet.{u}} (hf : f ∈ C.carrier') : cod C f ∈ C.carrier := by
  have hnv : STRUCT_0.isNonVoid C.toTwoSorted := fun h => not_mem_empty f (h ▸ hf)
  rw [cod, GRAPH_1.def2 hnv hCne]
  exact FUNCT_2.th5 C.target_fun hCne hf

/-- Mizar `CAT_1:def 1`: `g(*)f = (the Comp of C).(g, f)`.
Also serves as `CAT_1:def 10` (`g * f`). -/
noncomputable def comp (C : CatStr.{u}) (g f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply C.Comp (TARSKI.pair g f)

theorem comp_mem {C : CatStr.{u}} {f g : TarskiSet.{u}}
    (hdom : TARSKI.pair g f ∈ RELAT_1.dom C.Comp) :
    comp C g f ∈ C.carrier' :=
  PARTFUN1.th4 C.hComp.1 (RELSET_1.relationOf_valued C.hComp.2) hdom

/-- Mizar `CAT_1:def 2` (after `canceled 2`, Def3): `Hom(a,b)`. -/
noncomputable def Hom (C : CatStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation C.carrier' (fun f => dom C f = a ∧ cod C f = b))

theorem mem_Hom {C : CatStr.{u}} {a b f : TarskiSet.{u}} :
    f ∈ Hom C a b ↔ f ∈ C.carrier' ∧ dom C f = a ∧ cod C f = b :=
  Classical.choose_spec
    (XBOOLE_0.sch_separation C.carrier' (fun f => dom C f = a ∧ cod C f = b)) f

theorem Hom_subset (C : CatStr.{u}) (a b : TarskiSet.{u}) :
    Hom C a b ⊆ C.carrier' := fun _ hx => (mem_Hom.mp hx).1

/-- Mizar `CAT_1:1`: `f in Hom(a,b) iff dom f = a & cod f = b`. -/
theorem th1 {C : CatStr.{u}} {a b f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    f ∈ Hom C a b ↔ dom C f = a ∧ cod C f = b :=
  ⟨fun h => (mem_Hom.mp h).2, fun h => mem_Hom.mpr ⟨hf, h⟩⟩

/-- Mizar `CAT_1:2`: `Hom(dom f, cod f) <> {}`. -/
theorem th2 {C : CatStr.{u}} {f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    Hom C (dom C f) (cod C f) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hmem : f ∈ Hom C (dom C f) (cod C f) := (th1 hf).mpr ⟨rfl, rfl⟩
  rw [h] at hmem
  exact not_mem_empty f hmem

/-- Mizar `CAT_1:def 4`: `Morphism of a, b` (element of `Hom(a,b)`). -/
def isMorphismOf (C : CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  f ∈ Hom C a b

theorem isMorphismOf_exists {C : CatStr.{u}} {a b : TarskiSet.{u}}
    (h : Hom C a b ≠ (∅ : TarskiSet.{u})) :
    ∃ f, isMorphismOf C a b f :=
  nonempty_exists h

-- (th3 canceled in Mizar)

/-- Mizar `CAT_1:4`: every morphism `f` of `C` is a morphism of `dom f, cod f`. -/
theorem th4 {C : CatStr.{u}} {f : TarskiSet.{u}} (hf : f ∈ C.carrier') :
    isMorphismOf C (dom C f) (cod C f) f :=
  (th1 hf).mpr ⟨rfl, rfl⟩

/-- Mizar `CAT_1:5`: for `f` a morphism of `a,b`, `dom f = a & cod f = b`. -/
theorem th5 {C : CatStr.{u}} {a b f : TarskiSet.{u}} (hf : isMorphismOf C a b f) :
    dom C f = a ∧ cod C f = b :=
  (mem_Hom.mp hf).2

/-- Mizar `CAT_1:6`: if `f` is a morphism of `a,b` and `h` of `c,d` with `f = h`, then `a = c & b = d`. -/
theorem th6 {C : CatStr.{u}} {a b c d f h : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hh : isMorphismOf C c d h) (heq : f = h) :
    a = c ∧ b = d := by
  have h1 := th5 hf
  have h2 := th5 hh
  subst heq
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- Mizar `CAT_1:7`: if `Hom(a,b) = {f}`, then every morphism `g` of `a,b` equals `f`. -/
theorem th7 {C : CatStr.{u}} {a b f g : TarskiSet.{u}}
    (hHom : Hom C a b = TARSKI.singleton f) (hg : isMorphismOf C a b g) :
    f = g := by
  have hg' : g ∈ TARSKI.singleton f := hHom ▸ hg
  exact ((TARSKI.def1 f g).mp hg').symm

/-- Mizar `CAT_1:8`: if `Hom(a,b) <> {}` and every morphism `g` of `a,b` equals `f`, then `Hom(a,b) = {f}`. -/
theorem th8 {C : CatStr.{u}} {a b f : TarskiSet.{u}}
    (hf : isMorphismOf C a b f)
    (huniq : ∀ g, isMorphismOf C a b g → f = g) :
    Hom C a b = TARSKI.singleton f := by
  apply TARSKI.extensionality
  intro x
  constructor
  · intro hx
    exact (TARSKI.def1 f x).mpr (huniq x hx).symm
  · intro hx
    rw [(TARSKI.def1 f x).mp hx]
    exact hf

/-- Mizar `CAT_1:9`: if `Hom(a,b)` and `Hom(c,d)` are equipotent and `Hom(a,b) = {f}`,
then there exists `h` in `Hom(c,d)` with `Hom(c,d) = {h}`. -/
theorem th9 {C : CatStr.{u}} {a b c d f : TarskiSet.{u}}
    (heq : TARSKI.are_equipotent (Hom C a b) (Hom C c d))
    (hHom : Hom C a b = TARSKI.singleton f) :
    ∃ h, isMorphismOf C c d h ∧ Hom C c d = TARSKI.singleton h := by
  rcases (WELLORD2.are_equipotent_fun (Hom C a b) (Hom C c d)).mp heq with
    ⟨F, hFfun, _, hFdom, hFrng⟩
  have hf_dom : f ∈ RELAT_1.dom F := by
    rw [hFdom, hHom]
    exact (TARSKI.def1 f f).mpr rfl
  let h := FUNCT_1.apply F f
  have hh_rng : h ∈ RELAT_1.rng F := (FUNCT_1.def3 hFfun.2).mpr ⟨f, hf_dom, rfl⟩
  have hh_mem : h ∈ Hom C c d := hFrng ▸ hh_rng
  refine ⟨h, hh_mem, ?_⟩
  apply TARSKI.extensionality
  intro y
  constructor
  · intro hy
    rw [← hFrng] at hy
    rcases (FUNCT_1.def3 hFfun.2).mp hy with ⟨x, hx_dom, hxy⟩
    rw [hFdom, hHom] at hx_dom
    have hxf : x = f := (TARSKI.def1 f x).mp hx_dom
    subst hxf
    exact (TARSKI.def1 h y).mpr hxy
  · intro hy
    rw [(TARSKI.def1 h y).mp hy]
    exact hh_mem

-- ============================================================================
-- Category Axioms & 1Cat(o, m)
-- ============================================================================

/-- Mizar `CAT_1:def 5a`: `C is Category-like`. -/
def isCategoryLike (C : CatStr.{u}) : Prop :=
  ∀ f g, f ∈ C.carrier' → g ∈ C.carrier' →
    (TARSKI.pair g f ∈ RELAT_1.dom C.Comp ↔ dom C g = cod C f)

/-- Mizar `CAT_1:def 5b`: `C is transitive`. -/
def isTransitive (C : CatStr.{u}) : Prop :=
  ∀ f g, f ∈ C.carrier' → g ∈ C.carrier' → dom C g = cod C f →
    dom C (comp C g f) = dom C f ∧ cod C (comp C g f) = cod C g

/-- Mizar `CAT_1:def 5c`: `C is associative`. -/
def isAssociative (C : CatStr.{u}) : Prop :=
  ∀ f g h, f ∈ C.carrier' → g ∈ C.carrier' → h ∈ C.carrier' →
    dom C h = cod C g → dom C g = cod C f →
    comp C h (comp C g f) = comp C (comp C h g) f

/-- Mizar `CAT_1:def 5d`: `C is reflexive`. -/
def isReflexive (C : CatStr.{u}) : Prop :=
  ∀ b, b ∈ C.carrier → Hom C b b ≠ (∅ : TarskiSet.{u})

/-- Mizar `CAT_1:def 5e`: `C is with_identities`. -/
def withIdentities (C : CatStr.{u}) : Prop :=
  ∀ a, a ∈ C.carrier →
    ∃ i, isMorphismOf C a a i ∧
      ∀ b, b ∈ C.carrier →
        (∀ g, isMorphismOf C a b g → comp C g i = g) ∧
        (∀ f, isMorphismOf C b a f → comp C i f = f)

/-- Mizar `CAT_1`: `Category` mode. -/
def isCategory (C : CatStr.{u}) : Prop :=
  ¬ STRUCT_0.isEmpty C.toOneSorted ∧
  ¬ STRUCT_0.isVoid C.toTwoSorted ∧
  isCategoryLike C ∧
  isTransitive C ∧
  isAssociative C ∧
  isReflexive C ∧
  withIdentities C

/-- Mizar `CAT_1:def 6`: `1Cat(o, m)`, the one-object one-morphism category. -/
noncomputable def oneCat (o m : TarskiSet.{u}) : CatStr.{u} where
  carrier := TARSKI.singleton o
  carrier' := TARSKI.singleton m
  Source := FUNCOP_1.mapsTo (TARSKI.singleton m) o
  Target := FUNCOP_1.mapsTo (TARSKI.singleton m) o
  source_fun := FUNCOP_1.mapsTo_isFunctionOf_singleton (TARSKI.singleton m) o
  target_fun := FUNCOP_1.mapsTo_isFunctionOf_singleton (TARSKI.singleton m) o
  Comp := FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair m m)) m
  hComp := by
    have hfun := FUNCOP_1.mapsTo_isFunction (TARSKI.singleton (TARSKI.pair m m)) m
    refine PARTFUN1.partFunc_of hfun ?_ ?_
    · intro x hx
      rw [FUNCOP_1.mapsTo_dom] at hx
      rw [(TARSKI.def1 _ x).mp hx]
      exact ZFMISC_1.th87.mpr
        ⟨(TARSKI.def1 m m).mpr rfl, (TARSKI.def1 m m).mpr rfl⟩
    · intro y hy
      rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, hxy⟩
      rw [FUNCOP_1.mapsTo_dom] at hx
      rw [FUNCOP_1.th7 hx] at hxy
      rw [hxy]
      exact (TARSKI.def1 m m).mpr rfl

/-- Registration: `1Cat(o, m)` is non-empty, trivial, non-void, trivial'. -/
theorem oneCat_nonempty (o m : TarskiSet.{u}) :
    ¬ STRUCT_0.isEmpty (oneCat o m).toOneSorted := by
  intro h
  have : o ∈ (∅ : TarskiSet.{u}) := h ▸ (TARSKI.def1 o o).mpr rfl
  exact not_mem_empty o this

theorem oneCat_nonvoid (o m : TarskiSet.{u}) :
    ¬ STRUCT_0.isVoid (oneCat o m).toTwoSorted := by
  intro h
  have : m ∈ (∅ : TarskiSet.{u}) := h ▸ (TARSKI.def1 m m).mpr rfl
  exact not_mem_empty m this

theorem oneCat_trivial (o m : TarskiSet.{u}) :
    STRUCT_0.isTrivial (oneCat o m).toOneSorted := by
  intro x y hx hy
  exact ((TARSKI.def1 o x).mp hx).trans ((TARSKI.def1 o y).mp hy).symm

theorem oneCat_trivial' (o m : TarskiSet.{u}) :
    ZFMISC_1.isTrivial (oneCat o m).carrier' := by
  intro x y hx hy
  exact ((TARSKI.def1 m x).mp hx).trans ((TARSKI.def1 m y).mp hy).symm

/-- Registration: non-empty trivial non-void `CatStr` is transitive and reflexive. -/
theorem trivial_isTransitive {C : CatStr.{u}}
    (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    (hTriv : STRUCT_0.isTrivial C.toOneSorted)
    (hCatLike : isCategoryLike C) :
    isTransitive C := by
  intro f g hf hg hdom
  have hcomp_dom : TARSKI.pair g f ∈ RELAT_1.dom C.Comp := (hCatLike f g hf hg).mpr hdom
  have hgf : comp C g f ∈ C.carrier' := comp_mem hcomp_dom
  exact ⟨hTriv _ _ (dom_mem hCne hgf) (dom_mem hCne hf),
         hTriv _ _ (cod_mem hCne hgf) (cod_mem hCne hg)⟩

theorem trivial_isReflexive {C : CatStr.{u}}
    (hCne : ¬ STRUCT_0.isEmpty C.toOneSorted)
    (hCnv : ¬ STRUCT_0.isVoid C.toTwoSorted)
    (hTriv : STRUCT_0.isTrivial C.toOneSorted) :
    isReflexive C := by
  intro b hb
  rcases nonempty_exists hCnv with ⟨f, hf⟩
  have hmem : f ∈ Hom C b b :=
    (th1 hf).mpr ⟨hTriv _ _ (dom_mem hCne hf) hb, hTriv _ _ (cod_mem hCne hf) hb⟩
  intro hempty
  rw [hempty] at hmem
  exact not_mem_empty f hmem

/-- Registration: non-void trivial' non-empty `CatStr` is associative and with_identities. -/
theorem trivial'_isAssociative {C : CatStr.{u}}
    (hTriv' : ZFMISC_1.isTrivial C.carrier')
    (hCatLike : isCategoryLike C)
    (hTrans : isTransitive C) :
    isAssociative C := by
  intro f g h hf hg hh hhg hgf
  have hgf_mem : comp C g f ∈ C.carrier' := comp_mem ((hCatLike f g hf hg).mpr hgf)
  have hhg_mem : comp C h g ∈ C.carrier' := comp_mem ((hCatLike g h hg hh).mpr hhg)
  have h1 : comp C h (comp C g f) ∈ C.carrier' := by
    apply comp_mem
    rw [hCatLike _ _ hgf_mem hh]
    rw [(hTrans f g hf hg hgf).2]
    exact hhg
  have h2 : comp C (comp C h g) f ∈ C.carrier' := by
    apply comp_mem
    rw [hCatLike _ _ hf hhg_mem]
    rw [(hTrans g h hg hh hhg).1]
    exact hgf
  exact hTriv' _ _ h1 h2

theorem trivial'_withIdentities {C : CatStr.{u}}
    (hTriv' : ZFMISC_1.isTrivial C.carrier')
    (hRefl : isReflexive C)
    (hCatLike : isCategoryLike C) :
    withIdentities C := by
  intro a ha
  rcases nonempty_exists (hRefl a ha) with ⟨i, hi⟩
  have hi_mem : i ∈ C.carrier' := Hom_subset C a a i hi
  have hi_dc := th5 hi
  refine ⟨i, hi, fun b _ => ⟨?_, ?_⟩⟩
  · intro g hg
    have hg_mem : g ∈ C.carrier' := Hom_subset C a b g hg
    have hdom_gi : TARSKI.pair g i ∈ RELAT_1.dom C.Comp :=
      (hCatLike i g hi_mem hg_mem).mpr ((th5 hg).1.trans hi_dc.2.symm)
    exact hTriv' _ _ (comp_mem hdom_gi) hg_mem
  · intro f hf
    have hf_mem : f ∈ C.carrier' := Hom_subset C b a f hf
    have hdom_if : TARSKI.pair i f ∈ RELAT_1.dom C.Comp :=
      (hCatLike f i hf_mem hi_mem).mpr (hi_dc.1.trans (th5 hf).2.symm)
    exact hTriv' _ _ (comp_mem hdom_if) hf_mem

/-- Registration: `1Cat(o, m)` is Category-like and a Category. -/
theorem oneCat_isCategoryLike (o m : TarskiSet.{u}) :
    isCategoryLike (oneCat o m) := by
  intro f g hf hg
  have hf' : f = m := (TARSKI.def1 m f).mp hf
  have hg' : g = m := (TARSKI.def1 m g).mp hg
  rw [hf', hg']
  constructor
  · intro _
    rfl
  · intro _
    change TARSKI.pair m m ∈
      RELAT_1.dom (FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair m m)) m)
    rw [FUNCOP_1.mapsTo_dom]
    exact (TARSKI.def1 _ _).mpr rfl

theorem oneCat_isCategory (o m : TarskiSet.{u}) : isCategory (oneCat o m) := by
  have hne := oneCat_nonempty o m
  have hnv := oneCat_nonvoid o m
  have htriv := oneCat_trivial o m
  have htriv' := oneCat_trivial' o m
  have hcl := oneCat_isCategoryLike o m
  have htrans := trivial_isTransitive hne htriv hcl
  have hrefl := trivial_isReflexive hne hnv htriv
  have hassoc := trivial'_isAssociative htriv' hcl htrans
  have hid := trivial'_withIdentities htriv' hrefl hcl
  exact ⟨hne, hnv, hcl, htrans, hassoc, hrefl, hid⟩

/-- Registration: existence of a Category. -/
theorem exists_isCategory : ∃ C : CatStr.{u}, isCategory C :=
  ⟨oneCat ∅ ∅, oneCat_isCategory ∅ ∅⟩

/-- Registration: in a reflexive CatStr, `Hom(a, a)` is non-empty. -/
theorem Hom_self_nonempty {C : CatStr.{u}} (hRefl : isReflexive C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    Hom C a a ≠ (∅ : TarskiSet.{u}) :=
  hRefl a ha

-- ============================================================================
-- Identity Morphism `id a`
-- ============================================================================

/-- Mizar `CAT_1:def id`: `id a`, the unique identity morphism of object `a`. -/
noncomputable def idM (C : CatStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ i, isMorphismOf C a a i ∧
      ∀ b, b ∈ C.carrier →
        (∀ g, isMorphismOf C a b g → comp C g i = g) ∧
        (∀ f, isMorphismOf C b a f → comp C i f = f)
  then Classical.choose h
  else ∅

theorem idM_spec {C : CatStr.{u}} (hId : withIdentities C) {a : TarskiSet.{u}}
    (ha : a ∈ C.carrier) :
    isMorphismOf C a a (idM C a) ∧
    ∀ b, b ∈ C.carrier →
      (∀ g, isMorphismOf C a b g → comp C g (idM C a) = g) ∧
      (∀ f, isMorphismOf C b a f → comp C (idM C a) f = f) := by
  have hex := hId a ha
  classical
  unfold idM
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem idM_unique {C : CatStr.{u}} (hId : withIdentities C) {a i : TarskiSet.{u}}
    (ha : a ∈ C.carrier)
    (hi : isMorphismOf C a a i)
    (hspec : ∀ b, b ∈ C.carrier →
      (∀ g, isMorphismOf C a b g → comp C g i = g) ∧
      (∀ f, isMorphismOf C b a f → comp C i f = f)) :
    i = idM C a := by
  have hid := idM_spec hId ha
  have h1 : comp C (idM C a) i = idM C a := (hspec a ha).1 (idM C a) hid.1
  have h2 : comp C (idM C a) i = i := (hid.2 a ha).2 i hi
  exact h2.symm.trans h1

-- (th10 canceled in Mizar)

-- ============================================================================
-- Theorems about 1Cat(o, m) (Th11–Th14)
-- ============================================================================

/-- Mizar `CAT_1:11`: in `1Cat(o, m)`, every morphism `f` is in `Hom(a, b)`. -/
theorem th11 {o m a b f : TarskiSet.{u}}
    (ha : a ∈ (oneCat o m).carrier) (hb : b ∈ (oneCat o m).carrier)
    (hf : f ∈ (oneCat o m).carrier') :
    f ∈ Hom (oneCat o m) a b := by
  have hne := oneCat_nonempty o m
  have htriv := oneCat_trivial o m
  exact (th1 hf).mpr ⟨htriv _ _ (dom_mem hne hf) ha, htriv _ _ (cod_mem hne hf) hb⟩

/-- Mizar `CAT_1:12`: in `1Cat(o, m)`, every morphism `f` is a morphism of `a, b`. -/
theorem th12 {o m a b f : TarskiSet.{u}}
    (ha : a ∈ (oneCat o m).carrier) (hb : b ∈ (oneCat o m).carrier)
    (hf : f ∈ (oneCat o m).carrier') :
    isMorphismOf (oneCat o m) a b f :=
  th11 ha hb hf

/-- Mizar `CAT_1:13`: in `1Cat(o, m)`, `Hom(a, b) <> {}`. -/
theorem th13 {o m a b : TarskiSet.{u}}
    (ha : a ∈ (oneCat o m).carrier) (hb : b ∈ (oneCat o m).carrier) :
    Hom (oneCat o m) a b ≠ (∅ : TarskiSet.{u}) := by
  have hm : m ∈ (oneCat o m).carrier' := (TARSKI.def1 m m).mpr rfl
  have hmem := th11 ha hb hm
  intro h
  rw [h] at hmem
  exact not_mem_empty m hmem

/-- Mizar `CAT_1:14`: in `1Cat(o, m)`, any two morphisms `f` of `a,b` and `g` of `c,d` are equal. -/
theorem th14 {o m a b c d f g : TarskiSet.{u}}
    (hf : isMorphismOf (oneCat o m) a b f) (hg : isMorphismOf (oneCat o m) c d g) :
    f = g :=
  oneCat_trivial' o m f g (Hom_subset _ a b f hf) (Hom_subset _ c d g hg)

-- ============================================================================
-- Basic Category Theorems (Th15–Th30)
-- ============================================================================

/-- Mizar `CAT_1:15`: `dom g = cod f iff [g,f] in dom (the Comp of C)`. -/
theorem th15 {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') :
    dom C g = cod C f ↔ TARSKI.pair g f ∈ RELAT_1.dom C.Comp :=
  (hC.2.2.1 f g hf hg).symm

/-- Mizar `CAT_1:16`: `dom g = cod f -> g(*)f = (the Comp of C).(g,f)`. -/
theorem th16 {C : CatStr.{u}} {f g : TarskiSet.{u}} (_h : dom C g = cod C f) :
    comp C g f = FUNCT_1.apply C.Comp (TARSKI.pair g f) :=
  rfl

/-- Mizar `CAT_1:17`: `dom g = cod f -> dom(g(*)f) = dom f & cod(g(*)f) = cod g`. -/
theorem th17 {C : CatStr.{u}} (hC : isCategory C) {f g : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdom : dom C g = cod C f) :
    dom C (comp C g f) = dom C f ∧ cod C (comp C g f) = cod C g :=
  hC.2.2.2.1 f g hf hg hdom

/-- Mizar `CAT_1:18`: associativity of composition. -/
theorem th18 {C : CatStr.{u}} (hC : isCategory C) {f g h : TarskiSet.{u}}
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hh : h ∈ C.carrier')
    (hhg : dom C h = cod C g) (hgf : dom C g = cod C f) :
    comp C h (comp C g f) = comp C (comp C h g) f :=
  hC.2.2.2.2.1 f g h hf hg hh hhg hgf

-- (th19, th20 canceled in Mizar)

/-- Mizar `CAT_1:21`: `cod f = b -> (id b)(*)f = f`. -/
theorem th21 {C : CatStr.{u}} (hC : isCategory C) {b f : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hf : f ∈ C.carrier') (hcod : cod C f = b) :
    comp C (idM C b) f = f := by
  have hdom_mem : dom C f ∈ C.carrier := dom_mem hC.1 hf
  have hf_hom : isMorphismOf C (dom C f) b f := (th1 hf).mpr ⟨rfl, hcod⟩
  exact ((idM_spec hC.2.2.2.2.2.2 hb).2 (dom C f) hdom_mem).2 f hf_hom

/-- Mizar `CAT_1:22`: `dom g = b -> g(*)(id b) = g`. -/
theorem th22 {C : CatStr.{u}} (hC : isCategory C) {b g : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hg : g ∈ C.carrier') (hdom : dom C g = b) :
    comp C g (idM C b) = g := by
  have hcod_mem : cod C g ∈ C.carrier := cod_mem hC.1 hg
  have hg_hom : isMorphismOf C b (cod C g) g := (th1 hg).mpr ⟨hdom, rfl⟩
  exact ((idM_spec hC.2.2.2.2.2.2 hb).2 (cod C g) hcod_mem).1 g hg_hom

/-- Mizar `CAT_1:23`: `f in Hom(a,b) & g in Hom(b,c) -> g(*)f in Hom(a,c)`. -/
theorem th23 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) :
    isMorphismOf C a c (comp C g f) := by
  have hf_mem : f ∈ C.carrier' := Hom_subset C a b f hf
  have hg_mem : g ∈ C.carrier' := Hom_subset C b c g hg
  have hfdc := th5 hf
  have hgdc := th5 hg
  have hdom : dom C g = cod C f := hgdc.1.trans hfdc.2.symm
  have hgf_mem : comp C g f ∈ C.carrier' :=
    comp_mem ((hC.2.2.1 f g hf_mem hg_mem).mpr hdom)
  have hdc := th17 hC hf_mem hg_mem hdom
  exact (th1 hgf_mem).mpr ⟨hdc.1.trans hfdc.1, hdc.2.trans hgdc.2⟩

/-- Mizar `CAT_1:24`: `Hom(a,b) <> {} & Hom(b,c) <> {} -> Hom(a,c) <> {}`. -/
theorem th24 {C : CatStr.{u}} (hC : isCategory C) {a b c : TarskiSet.{u}}
    (hab : Hom C a b ≠ (∅ : TarskiSet.{u}))
    (hbc : Hom C b c ≠ (∅ : TarskiSet.{u})) :
    Hom C a c ≠ (∅ : TarskiSet.{u}) := by
  rcases nonempty_exists hab with ⟨f, hf⟩
  rcases nonempty_exists hbc with ⟨g, hg⟩
  have hgf : comp C g f ∈ Hom C a c := th23 hC hf hg
  intro h
  rw [h] at hgf
  exact not_mem_empty _ hgf

/-- Mizar `CAT_1:25`: `(h*g)*f = h*(g*f)`. -/
theorem th25 {C : CatStr.{u}} (hC : isCategory C) {a b c d f g h : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g) (hh : isMorphismOf C c d h) :
    comp C (comp C h g) f = comp C h (comp C g f) := by
  have hf_mem : f ∈ C.carrier' := Hom_subset C a b f hf
  have hg_mem : g ∈ C.carrier' := Hom_subset C b c g hg
  have hh_mem : h ∈ C.carrier' := Hom_subset C c d h hh
  have hhg : dom C h = cod C g := (th5 hh).1.trans (th5 hg).2.symm
  have hgf : dom C g = cod C f := (th5 hg).1.trans (th5 hf).2.symm
  exact (th18 hC hf_mem hg_mem hh_mem hhg hgf).symm

-- (th26 canceled in Mizar)

/-- Mizar `CAT_1:27`: `id a in Hom(a, a)`. -/
theorem th27 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    idM C a ∈ Hom C a a :=
  (idM_spec hC.2.2.2.2.2.2 ha).1

/-- Mizar `CAT_1:28`: `(id b)*f = f` for `f` a morphism of `a, b`. -/
theorem th28 {C : CatStr.{u}} (hC : isCategory C) {a b f : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hf : isMorphismOf C a b f) :
    comp C (idM C b) f = f :=
  th21 hC hb (Hom_subset C a b f hf) (th5 hf).2

/-- Mizar `CAT_1:29`: `g*(id b) = g` for `g` a morphism of `b, c`. -/
theorem th29 {C : CatStr.{u}} (hC : isCategory C) {b c g : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hg : isMorphismOf C b c g) :
    comp C g (idM C b) = g :=
  th22 hC hb (Hom_subset C b c g hg) (th5 hg).1

/-- Mizar `CAT_1:30`: `(id a)*(id a) = id a`. -/
theorem th30 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    comp C (idM C a) (idM C a) = idM C a :=
  th28 hC ha (th27 hC ha)

-- ============================================================================
-- Monics, Epis, Invertibles (Th31–Th47)
-- ============================================================================

/-- Mizar `CAT_1:def m`: `g is monic`. -/
def isMonic (C : CatStr.{u}) (b c g : TarskiSet.{u}) : Prop :=
  isMorphismOf C b c g ∧
  ∀ a, a ∈ C.carrier → ∀ f1 f2, isMorphismOf C a b f1 → isMorphismOf C a b f2 →
    comp C g f1 = comp C g f2 → f1 = f2

/-- Mizar `CAT_1:def e`: `f is epi`. -/
def isEpi (C : CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  isMorphismOf C a b f ∧
  ∀ c, c ∈ C.carrier → ∀ g1 g2, isMorphismOf C b c g1 → isMorphismOf C b c g2 →
    comp C g1 f = comp C g2 f → g1 = g2

/-- Mizar `CAT_1:def i`: `f is invertible`. -/
def isInvertible (C : CatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  isMorphismOf C a b f ∧
  ∃ g, isMorphismOf C b a g ∧ comp C f g = idM C b ∧ comp C g f = idM C a

/-- Mizar `CAT_1:31`: characterization of `g is monic`. -/
theorem th31 {C : CatStr.{u}} {b c g : TarskiSet.{u}} (hg : isMorphismOf C b c g) :
    isMonic C b c g ↔
    ∀ a, a ∈ C.carrier → ∀ f1 f2, isMorphismOf C a b f1 → isMorphismOf C a b f2 →
      comp C g f1 = comp C g f2 → f1 = f2 :=
  ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩

/-- Mizar `CAT_1:32`: composition of monics is monic. -/
theorem th32 {C : CatStr.{u}} (hC : isCategory C) {b c d g h : TarskiSet.{u}}
    (hg : isMonic C b c g) (hh : isMonic C c d h) :
    isMonic C b d (comp C h g) := by
  refine ⟨th23 hC hg.1 hh.1, ?_⟩
  intro a ha f1 f2 hf1 hf2 heq
  rw [th25 hC hf1 hg.1 hh.1, th25 hC hf2 hg.1 hh.1] at heq
  have h1 := hh.2 a ha (comp C g f1) (comp C g f2) (th23 hC hf1 hg.1) (th23 hC hf2 hg.1) heq
  exact hg.2 a ha f1 f2 hf1 hf2 h1

/-- Mizar `CAT_1:33`: if `h*g` is monic, then `g` is monic. -/
theorem th33 {C : CatStr.{u}} (hC : isCategory C) {b c d g h : TarskiSet.{u}}
    (hg : isMorphismOf C b c g) (hh : isMorphismOf C c d h)
    (hhg : isMonic C b d (comp C h g)) :
    isMonic C b c g := by
  refine ⟨hg, ?_⟩
  intro a ha f1 f2 hf1 hf2 heq
  apply hhg.2 a ha f1 f2 hf1 hf2
  rw [th25 hC hf1 hg hh, th25 hC hf2 hg hh, heq]

/-- Mizar `CAT_1:34`: if `h*g = id b`, then `g` is monic. -/
theorem th34 {C : CatStr.{u}} (hC : isCategory C) {a b g h : TarskiSet.{u}}
    (hb : b ∈ C.carrier)
    (hh : isMorphismOf C a b h) (hg : isMorphismOf C b a g)
    (heq : comp C h g = idM C b) :
    isMonic C b a g := by
  refine ⟨hg, ?_⟩
  intro c _ f1 f2 hf1 hf2 hgf
  have h1 : comp C (comp C h g) f1 = comp C (comp C h g) f2 := by
    rw [th25 hC hf1 hg hh, th25 hC hf2 hg hh, hgf]
  rw [heq, th28 hC hb hf1, th28 hC hb hf2] at h1
  exact h1

/-- Mizar `CAT_1:35`: `id b` is monic. -/
theorem th35 {C : CatStr.{u}} (hC : isCategory C) {b : TarskiSet.{u}} (hb : b ∈ C.carrier) :
    isMonic C b b (idM C b) := by
  refine ⟨th27 hC hb, ?_⟩
  intro a _ f1 f2 hf1 hf2 heq
  rw [th28 hC hb hf1, th28 hC hb hf2] at heq
  exact heq

/-- Mizar `CAT_1:36`: characterization of `f is epi`. -/
theorem th36 {C : CatStr.{u}} {a b f : TarskiSet.{u}} (hf : isMorphismOf C a b f) :
    isEpi C a b f ↔
    ∀ c, c ∈ C.carrier → ∀ g1 g2, isMorphismOf C b c g1 → isMorphismOf C b c g2 →
      comp C g1 f = comp C g2 f → g1 = g2 :=
  ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- Mizar `CAT_1:37`: composition of epis is epi. -/
theorem th37 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isEpi C a b f) (hg : isEpi C b c g) :
    isEpi C a c (comp C g f) := by
  refine ⟨th23 hC hf.1 hg.1, ?_⟩
  intro d hd h1 h2 hh1 hh2 heq
  rw [← th25 hC hf.1 hg.1 hh1, ← th25 hC hf.1 hg.1 hh2] at heq
  have h1' := hf.2 d hd (comp C h1 g) (comp C h2 g) (th23 hC hg.1 hh1) (th23 hC hg.1 hh2) heq
  exact hg.2 d hd h1 h2 hh1 hh2 h1'

/-- Mizar `CAT_1:38`: if `g*f` is epi, then `g` is epi. -/
theorem th38 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (hf : isMorphismOf C a b f) (hg : isMorphismOf C b c g)
    (hgf : isEpi C a c (comp C g f)) :
    isEpi C b c g := by
  refine ⟨hg, ?_⟩
  intro d hd h1 h2 hh1 hh2 heq
  apply hgf.2 d hd h1 h2 hh1 hh2
  rw [← th25 hC hf hg hh1, ← th25 hC hf hg hh2, heq]

/-- Mizar `CAT_1:39`: if `h*g = id b`, then `h` is epi. -/
theorem th39 {C : CatStr.{u}} (hC : isCategory C) {a b g h : TarskiSet.{u}}
    (hb : b ∈ C.carrier)
    (hh : isMorphismOf C a b h) (hg : isMorphismOf C b a g)
    (heq : comp C h g = idM C b) :
    isEpi C a b h := by
  refine ⟨hh, ?_⟩
  intro c _ f1 f2 hf1 hf2 hhf
  have h1 : comp C f1 (comp C h g) = comp C f2 (comp C h g) := by
    rw [← th25 hC hg hh hf1, ← th25 hC hg hh hf2, hhf]
  rw [heq, th29 hC hb hf1, th29 hC hb hf2] at h1
  exact h1

/-- Mizar `CAT_1:40`: `id b` is epi. -/
theorem th40 {C : CatStr.{u}} (hC : isCategory C) {b : TarskiSet.{u}} (hb : b ∈ C.carrier) :
    isEpi C b b (idM C b) := by
  refine ⟨th27 hC hb, ?_⟩
  intro c _ g1 g2 hg1 hg2 heq
  rw [th29 hC hb hg1, th29 hC hb hg2] at heq
  exact heq

/-- Mizar `CAT_1:41`: characterization of `f is invertible`. -/
theorem th41 {C : CatStr.{u}} {a b f : TarskiSet.{u}} (hf : isMorphismOf C a b f) :
    isInvertible C a b f ↔
    Hom C b a ≠ (∅ : TarskiSet.{u}) ∧
    ∃ g, isMorphismOf C b a g ∧ comp C f g = idM C b ∧ comp C g f = idM C a := by
  constructor
  · intro h
    rcases h.2 with ⟨g, hg, hfg, hgf⟩
    refine ⟨?_, g, hg, hfg, hgf⟩
    intro hempty
    exact not_mem_empty g (hempty ▸ hg)
  · intro ⟨_, g, hg, hfg, hgf⟩
    exact ⟨hf, g, hg, hfg, hgf⟩

/-- Mizar `CAT_1:42`: uniqueness of two-sided inverse. -/
theorem th42 {C : CatStr.{u}} (hC : isCategory C) {a b f g1 g2 : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : isMorphismOf C a b f)
    (hg1 : isMorphismOf C b a g1) (hg2 : isMorphismOf C b a g2)
    (h1 : comp C f g1 = idM C b) (h2 : comp C g2 f = idM C a) :
    g1 = g2 := by
  calc g1 = comp C (idM C a) g1 := (th28 hC ha hg1).symm
    _ = comp C (comp C g2 f) g1 := by rw [h2]
    _ = comp C g2 (comp C f g1) := th25 hC hg1 hf hg2
    _ = comp C g2 (idM C b) := by rw [h1]
    _ = g2 := th29 hC hb hg2

/-- Mizar `CAT_1:def 11`: `f"`, the inverse of an invertible morphism `f`. -/
noncomputable def invM (C : CatStr.{u}) (a b f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ g, isMorphismOf C b a g ∧ comp C f g = idM C b ∧ comp C g f = idM C a
  then Classical.choose h
  else ∅

theorem invM_spec {C : CatStr.{u}} {a b f : TarskiSet.{u}}
    (hinv : isInvertible C a b f) :
    isMorphismOf C b a (invM C a b f) ∧
    comp C f (invM C a b f) = idM C b ∧
    comp C (invM C a b f) f = idM C a := by
  have hex := hinv.2
  classical
  unfold invM
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem invM_unique {C : CatStr.{u}} (hC : isCategory C) {a b f g : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hinv : isInvertible C a b f)
    (hg : isMorphismOf C b a g)
    (hfg : comp C f g = idM C b) :
    g = invM C a b f := by
  have hsp := invM_spec hinv
  exact th42 hC ha hb hinv.1 hg hsp.1 hfg hsp.2.2

/-- Mizar `CAT_1:43`: invertible morphism is monic and epi. -/
theorem th43 {C : CatStr.{u}} (hC : isCategory C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hinv : isInvertible C a b f) :
    isMonic C a b f ∧ isEpi C a b f := by
  rcases hinv.2 with ⟨g, hg, hfg, hgf⟩
  exact ⟨th34 hC ha hg hinv.1 hgf, th39 hC hb hinv.1 hg hfg⟩

/-- Mizar `CAT_1:44`: `id a` is invertible. -/
theorem th44 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    isInvertible C a a (idM C a) :=
  ⟨th27 hC ha, idM C a, th27 hC ha, th30 hC ha, th30 hC ha⟩

/-- Mizar `CAT_1:45`: composition of invertibles is invertible. -/
theorem th45 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (_ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (_hc : c ∈ C.carrier)
    (hf : isInvertible C a b f) (hg : isInvertible C b c g) :
    isInvertible C a c (comp C g f) := by
  have hf' := invM_spec hf
  have hg' := invM_spec hg
  refine ⟨th23 hC hf.1 hg.1, comp C (invM C a b f) (invM C b c g),
    th23 hC hg'.1 hf'.1, ?_, ?_⟩
  · calc comp C (comp C g f) (comp C (invM C a b f) (invM C b c g))
      _ = comp C g (comp C f (comp C (invM C a b f) (invM C b c g))) :=
          th25 hC (th23 hC hg'.1 hf'.1) hf.1 hg.1
      _ = comp C g (comp C (comp C f (invM C a b f)) (invM C b c g)) := by
          rw [th25 hC hg'.1 hf'.1 hf.1]
      _ = comp C g (comp C (idM C b) (invM C b c g)) := by rw [hf'.2.1]
      _ = comp C g (invM C b c g) := by rw [th28 hC hb hg'.1]
      _ = idM C c := hg'.2.1
  · calc comp C (comp C (invM C a b f) (invM C b c g)) (comp C g f)
      _ = comp C (invM C a b f) (comp C (invM C b c g) (comp C g f)) :=
          th25 hC (th23 hC hf.1 hg.1) hg'.1 hf'.1
      _ = comp C (invM C a b f) (comp C (comp C (invM C b c g) g) f) := by
          rw [th25 hC hf.1 hg.1 hg'.1]
      _ = comp C (invM C a b f) (comp C (idM C b) f) := by rw [hg'.2.2]
      _ = comp C (invM C a b f) f := by rw [th28 hC hb hf.1]
      _ = idM C a := hf'.2.2

/-- Mizar `CAT_1:46`: if `f` is invertible, then `f"` is invertible. -/
theorem th46 {C : CatStr.{u}} {a b f : TarskiSet.{u}}
    (hf : isInvertible C a b f) :
    isInvertible C b a (invM C a b f) := by
  have hsp := invM_spec hf
  exact ⟨hsp.1, f, hf.1, hsp.2.2, hsp.2.1⟩

/-- Mizar `CAT_1:47`: `(g*f)" = f" * g"`. -/
theorem th47 {C : CatStr.{u}} (hC : isCategory C) {a b c f g : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (hc : c ∈ C.carrier)
    (hf : isInvertible C a b f) (hg : isInvertible C b c g) :
    invM C a c (comp C g f) = comp C (invM C a b f) (invM C b c g) := by
  have hf' := invM_spec hf
  have hg' := invM_spec hg
  have hgf := th45 hC ha hb hc hf hg
  symm
  apply invM_unique hC ha hc hgf (th23 hC hg'.1 hf'.1)
  calc comp C (comp C g f) (comp C (invM C a b f) (invM C b c g))
    _ = comp C g (comp C f (comp C (invM C a b f) (invM C b c g))) :=
        th25 hC (th23 hC hg'.1 hf'.1) hf.1 hg.1
    _ = comp C g (comp C (comp C f (invM C a b f)) (invM C b c g)) := by
        rw [th25 hC hg'.1 hf'.1 hf.1]
    _ = comp C g (comp C (idM C b) (invM C b c g)) := by rw [hf'.2.1]
    _ = comp C g (invM C b c g) := by rw [th28 hC hb hg'.1]
    _ = idM C c := hg'.2.1

-- ============================================================================
-- Terminal, Initial, Isomorphic Objects (Th48–Th60)
-- ============================================================================

/-- Mizar `CAT_1:def 12`: `a is terminal`. -/
def isTerminal (C : CatStr.{u}) (a : TarskiSet.{u}) : Prop :=
  ∀ b, b ∈ C.carrier → ∃ f, isMorphismOf C b a f ∧ ∀ g, isMorphismOf C b a g → f = g

/-- Mizar `CAT_1:def 13`: `a is initial`. -/
def isInitial (C : CatStr.{u}) (a : TarskiSet.{u}) : Prop :=
  ∀ b, b ∈ C.carrier → ∃ f, isMorphismOf C a b f ∧ ∀ g, isMorphismOf C a b g → f = g

/-- Mizar `CAT_1:def 14`: `a, b are_isomorphic`. -/
def areIsomorphic (C : CatStr.{u}) (a b : TarskiSet.{u}) : Prop :=
  ∃ f, isInvertible C a b f

theorem areIsomorphic_refl {C : CatStr.{u}} (hC : isCategory C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    areIsomorphic C a a :=
  ⟨idM C a, th44 hC ha⟩

theorem areIsomorphic_symm {C : CatStr.{u}} {a b : TarskiSet.{u}}
    (h : areIsomorphic C a b) :
    areIsomorphic C b a := by
  rcases h with ⟨f, hf⟩
  exact ⟨invM C a b f, th46 hf⟩

/-- Mizar `CAT_1:48`: characterization of `a, b are_isomorphic`. -/
theorem th48 {C : CatStr.{u}} {a b : TarskiSet.{u}} :
    areIsomorphic C a b ↔
    Hom C a b ≠ (∅ : TarskiSet.{u}) ∧ Hom C b a ≠ (∅ : TarskiSet.{u}) ∧
    ∃ f f', isMorphismOf C a b f ∧ isMorphismOf C b a f' ∧
      comp C f f' = idM C b ∧ comp C f' f = idM C a := by
  constructor
  · rintro ⟨f, hf, f', hf', h1, h2⟩
    refine ⟨?_, ?_, f, f', hf, hf', h1, h2⟩
    · intro hem; exact not_mem_empty f (hem ▸ hf)
    · intro hem; exact not_mem_empty f' (hem ▸ hf')
  · rintro ⟨_, _, f, f', hf, hf', h1, h2⟩
    exact ⟨f, hf, f', hf', h1, h2⟩

/-- Mizar `CAT_1:49`: `a is initial iff forall b, ex f, Hom(a,b) = {f}`. -/
theorem th49 {C : CatStr.{u}} {a : TarskiSet.{u}} :
    isInitial C a ↔
    ∀ b, b ∈ C.carrier → ∃ f, isMorphismOf C a b f ∧ Hom C a b = TARSKI.singleton f := by
  constructor
  · intro h b hb
    rcases h b hb with ⟨f, hf, huniq⟩
    exact ⟨f, hf, th8 hf huniq⟩
  · intro h b hb
    rcases h b hb with ⟨f, hf, hHom⟩
    exact ⟨f, hf, fun g hg => th7 hHom hg⟩

/-- Mizar `CAT_1:50`: if `a` is initial, every endomorphism of `a` equals `id a`. -/
theorem th50 {C : CatStr.{u}} (hC : isCategory C) {a h : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hinit : isInitial C a) (hh : isMorphismOf C a a h) :
    idM C a = h := by
  rcases hinit a ha with ⟨f, _, huniq⟩
  exact (huniq (idM C a) (th27 hC ha)).symm.trans (huniq h hh)

/-- Mizar `CAT_1:51`: any two initial objects are isomorphic. -/
theorem th51 {C : CatStr.{u}} (hC : isCategory C) {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hia : isInitial C a) (hib : isInitial C b) :
    areIsomorphic C a b := by
  rcases hia b hb with ⟨f, hf, _⟩
  rcases hib a ha with ⟨g, hg, _⟩
  refine ⟨f, hf, g, hg, ?_, ?_⟩
  · exact (th50 hC hb hib (th23 hC hg hf)).symm
  · exact (th50 hC ha hia (th23 hC hf hg)).symm

/-- Mizar `CAT_1:52`: if `a` is initial and `a, b` are isomorphic, then `b` is initial. -/
theorem th52 {C : CatStr.{u}} (hC : isCategory C) {a b : TarskiSet.{u}}
    (hb : b ∈ C.carrier) (hia : isInitial C a) (hiso : areIsomorphic C a b) :
    isInitial C b := by
  rcases hiso with ⟨f, hf⟩
  have hf' := invM_spec hf
  intro c hc
  rcases hia c hc with ⟨g, hg, huniq⟩
  refine ⟨comp C g (invM C a b f), th23 hC hf'.1 hg, ?_⟩
  intro h hh
  have heq : comp C h f = g := (huniq (comp C h f) (th23 hC hf.1 hh)).symm
  calc comp C g (invM C a b f)
    _ = comp C (comp C h f) (invM C a b f) := by rw [heq]
    _ = comp C h (comp C f (invM C a b f)) := th25 hC hf'.1 hf.1 hh
    _ = comp C h (idM C b) := by rw [hf'.2.1]
    _ = h := th29 hC hb hh

/-- Mizar `CAT_1:53`: `b is terminal iff forall a, ex f, Hom(a,b) = {f}`. -/
theorem th53 {C : CatStr.{u}} {b : TarskiSet.{u}} :
    isTerminal C b ↔
    ∀ a, a ∈ C.carrier → ∃ f, isMorphismOf C a b f ∧ Hom C a b = TARSKI.singleton f := by
  constructor
  · intro h a ha
    rcases h a ha with ⟨f, hf, huniq⟩
    exact ⟨f, hf, th8 hf huniq⟩
  · intro h a ha
    rcases h a ha with ⟨f, hf, hHom⟩
    exact ⟨f, hf, fun g hg => th7 hHom hg⟩

/-- Mizar `CAT_1:54`: if `a` is terminal, every endomorphism of `a` equals `id a`. -/
theorem th54 {C : CatStr.{u}} (hC : isCategory C) {a h : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hterm : isTerminal C a) (hh : isMorphismOf C a a h) :
    idM C a = h := by
  rcases hterm a ha with ⟨f, _, huniq⟩
  exact (huniq (idM C a) (th27 hC ha)).symm.trans (huniq h hh)

/-- Mizar `CAT_1:55`: any two terminal objects are isomorphic. -/
theorem th55 {C : CatStr.{u}} (hC : isCategory C) {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hta : isTerminal C a) (htb : isTerminal C b) :
    areIsomorphic C a b := by
  rcases htb a ha with ⟨f, hf, _⟩
  rcases hta b hb with ⟨g, hg, _⟩
  refine ⟨f, hf, g, hg, ?_, ?_⟩
  · exact (th54 hC hb htb (th23 hC hg hf)).symm
  · exact (th54 hC ha hta (th23 hC hf hg)).symm

/-- Mizar `CAT_1:56`: if `b` is terminal and `a, b` are isomorphic, then `a` is terminal. -/
theorem th56 {C : CatStr.{u}} (hC : isCategory C) {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (htb : isTerminal C b) (hiso : areIsomorphic C a b) :
    isTerminal C a := by
  rcases hiso with ⟨f, hf⟩
  have hf' := invM_spec hf
  intro c hc
  rcases htb c hc with ⟨g, hg, huniq⟩
  refine ⟨comp C (invM C a b f) g, th23 hC hg hf'.1, ?_⟩
  intro h hh
  have heq : comp C f h = g := (huniq (comp C f h) (th23 hC hh hf.1)).symm
  calc comp C (invM C a b f) g
    _ = comp C (invM C a b f) (comp C f h) := by rw [heq]
    _ = comp C (comp C (invM C a b f) f) h := (th25 hC hh hf.1 hf'.1).symm
    _ = comp C (idM C a) h := by rw [hf'.2.2]
    _ = h := th28 hC ha hh

/-- Mizar `CAT_1:57`: if `a` is terminal, every morphism `f` of `a, b` is monic. -/
theorem th57 {C : CatStr.{u}} {a b f : TarskiSet.{u}}
    (hta : isTerminal C a) (hf : isMorphismOf C a b f) :
    isMonic C a b f := by
  refine ⟨hf, ?_⟩
  intro c hc f1 f2 hf1 hf2 _
  rcases hta c hc with ⟨g, _, huniq⟩
  exact (huniq f1 hf1).symm.trans (huniq f2 hf2)

/-- Mizar `CAT_1:58`: `dom (id a) = a & cod (id a) = a`. -/
theorem th58 {C : CatStr.{u}} (hC : isCategory C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    dom C (idM C a) = a ∧ cod C (idM C a) = a :=
  th5 (th27 hC ha)

/-- Mizar `CAT_1:59`: `id a = id b -> a = b`. -/
theorem th59 {C : CatStr.{u}} (hC : isCategory C) {a b : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (heq : idM C a = idM C b) :
    a = b := by
  have h1 := (th58 hC ha).1
  have h2 := (th58 hC hb).1
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Mizar `CAT_1:60`: transitivity of `are_isomorphic`. -/
theorem th60 {C : CatStr.{u}} (hC : isCategory C) {a b c : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (hc : c ∈ C.carrier)
    (hab : areIsomorphic C a b) (hbc : areIsomorphic C b c) :
    areIsomorphic C a c := by
  rcases hab with ⟨f, hf⟩
  rcases hbc with ⟨g, hg⟩
  exact ⟨comp C g f, th45 hC ha hb hc hf hg⟩

-- ============================================================================
-- Functors (Def15–Def22, Th61–Th90)
-- ============================================================================

/-- Mizar `CAT_1:def 15`: `Functor of C, D`. -/
def isFunctor (C D : CatStr.{u}) (T : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf T C.carrier' D.carrier' ∧
  (∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply T (idM C c) = idM D d) ∧
  (∀ f, f ∈ C.carrier' →
    FUNCT_1.apply T (idM C (dom C f)) = idM D (dom D (FUNCT_1.apply T f)) ∧
    FUNCT_1.apply T (idM C (cod C f)) = idM D (cod D (FUNCT_1.apply T f))) ∧
  (∀ f g, f ∈ C.carrier' → g ∈ C.carrier' →
    TARSKI.pair g f ∈ RELAT_1.dom C.Comp →
    FUNCT_1.apply T (comp C g f) = comp D (FUNCT_1.apply T g) (FUNCT_1.apply T f))

theorem functor_apply_mem {C D : CatStr.{u}} (hD : isCategory D) {T f : TarskiSet.{u}}
    (hT : FUNCT_2.isFunctionOf T C.carrier' D.carrier') (hf : f ∈ C.carrier') :
    FUNCT_1.apply T f ∈ D.carrier' :=
  FUNCT_2.th5 hT hD.2.1 hf

/-- Mizar `CAT_1:61`: criterion for `T` to be a Functor of `C, D`. -/
theorem th61 {C D : CatStr.{u}} (hC : isCategory C) {T : TarskiSet.{u}}
    (hT : FUNCT_2.isFunctionOf T C.carrier' D.carrier')
    (h1 : ∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply T (idM C c) = idM D d)
    (h2 : ∀ f, f ∈ C.carrier' →
      FUNCT_1.apply T (idM C (dom C f)) = idM D (dom D (FUNCT_1.apply T f)) ∧
      FUNCT_1.apply T (idM C (cod C f)) = idM D (cod D (FUNCT_1.apply T f)))
    (h3 : ∀ f g, f ∈ C.carrier' → g ∈ C.carrier' → dom C g = cod C f →
      FUNCT_1.apply T (comp C g f) = comp D (FUNCT_1.apply T g) (FUNCT_1.apply T f)) :
    isFunctor C D T := by
  refine ⟨hT, h1, h2, ?_⟩
  intro f g hf hg hdom
  exact h3 f g hf hg ((th15 hC hf hg).mpr hdom)

/-- Mizar `CAT_1:62`: functors map identities to identities. -/
theorem th62 {C D : CatStr.{u}} {T c : TarskiSet.{u}}
    (hT : isFunctor C D T) (hc : c ∈ C.carrier) :
    ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply T (idM C c) = idM D d :=
  hT.2.1 c hc

/-- Mizar `CAT_1:63`: functors preserve `id (dom f)` and `id (cod f)`. -/
theorem th63 {C D : CatStr.{u}} {T f : TarskiSet.{u}}
    (hT : isFunctor C D T) (hf : f ∈ C.carrier') :
    FUNCT_1.apply T (idM C (dom C f)) = idM D (dom D (FUNCT_1.apply T f)) ∧
    FUNCT_1.apply T (idM C (cod C f)) = idM D (cod D (FUNCT_1.apply T f)) :=
  hT.2.2.1 f hf

/-- Mizar `CAT_1:64`: functors preserve composability and composition. -/
theorem th64 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T f g : TarskiSet.{u}} (hT : isFunctor C D T)
    (hf : f ∈ C.carrier') (hg : g ∈ C.carrier') (hdom : dom C g = cod C f) :
    dom D (FUNCT_1.apply T g) = cod D (FUNCT_1.apply T f) ∧
    FUNCT_1.apply T (comp C g f) = comp D (FUNCT_1.apply T g) (FUNCT_1.apply T f) := by
  have hTf : FUNCT_1.apply T f ∈ D.carrier' := functor_apply_mem hD hT.1 hf
  have hTg : FUNCT_1.apply T g ∈ D.carrier' := functor_apply_mem hD hT.1 hg
  have hid_eq : idM D (dom D (FUNCT_1.apply T g)) = idM D (cod D (FUNCT_1.apply T f)) := by
    rw [← (th63 hT hg).1, ← (th63 hT hf).2, hdom]
  have hdomD : dom D (FUNCT_1.apply T g) = cod D (FUNCT_1.apply T f) :=
    th59 hD (dom_mem hD.1 hTg) (cod_mem hD.1 hTf) hid_eq
  exact ⟨hdomD, hT.2.2.2 f g hf hg ((th15 hC hf hg).mp hdom)⟩

/-- Mizar `CAT_1:65`: criterion for `T` to be a functor given an object map `F`. -/
theorem th65 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T F : TarskiSet.{u}}
    (hT : FUNCT_2.isFunctionOf T C.carrier' D.carrier')
    (hF : FUNCT_2.isFunctionOf F C.carrier D.carrier)
    (h1 : ∀ c, c ∈ C.carrier → FUNCT_1.apply T (idM C c) = idM D (FUNCT_1.apply F c))
    (h2 : ∀ f, f ∈ C.carrier' →
      FUNCT_1.apply F (dom C f) = dom D (FUNCT_1.apply T f) ∧
      FUNCT_1.apply F (cod C f) = cod D (FUNCT_1.apply T f))
    (h3 : ∀ f g, f ∈ C.carrier' → g ∈ C.carrier' → dom C g = cod C f →
      FUNCT_1.apply T (comp C g f) = comp D (FUNCT_1.apply T g) (FUNCT_1.apply T f)) :
    isFunctor C D T := by
  apply th61 hC hT
  · intro c hc
    exact ⟨FUNCT_1.apply F c, FUNCT_2.th5 hF hD.1 hc, h1 c hc⟩
  · intro f hf
    have hdom_mem : dom C f ∈ C.carrier := dom_mem hC.1 hf
    have hcod_mem : cod C f ∈ C.carrier := cod_mem hC.1 hf
    have h2f := h2 f hf
    exact ⟨(h1 _ hdom_mem).trans (by rw [h2f.1]),
           (h1 _ hcod_mem).trans (by rw [h2f.2])⟩
  · exact h3

/-- Existence of a Functor between any two categories (constant functor). -/
theorem exists_isFunctor {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D) :
    ∃ T, isFunctor C D T := by
  rcases nonempty_exists hD.1 with ⟨d, hd⟩
  let T := FUNCOP_1.mapsTo C.carrier' (idM D d)
  have hidd : idM D d ∈ D.carrier' := Hom_subset D d d _ (th27 hD hd)
  have hT : FUNCT_2.isFunctionOf T C.carrier' D.carrier' :=
    FUNCOP_1.th46 hidd
  refine ⟨T, th61 hC hT ?_ ?_ ?_⟩
  · intro c hc
    have hidc : idM C c ∈ C.carrier' := Hom_subset C c c _ (th27 hC hc)
    exact ⟨d, hd, FUNCOP_1.th7 hidc⟩
  · intro f hf
    have hdom_id : idM C (dom C f) ∈ C.carrier' :=
      Hom_subset C _ _ _ (th27 hC (dom_mem hC.1 hf))
    have hcod_id : idM C (cod C f) ∈ C.carrier' :=
      Hom_subset C _ _ _ (th27 hC (cod_mem hC.1 hf))
    have hTf : FUNCT_1.apply T f = idM D d := FUNCOP_1.th7 hf
    rw [FUNCOP_1.th7 hdom_id, FUNCOP_1.th7 hcod_id, hTf, (th58 hD hd).1, (th58 hD hd).2]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdom
    have hgf : comp C g f ∈ C.carrier' := comp_mem ((th15 hC hf hg).mp hdom)
    rw [FUNCOP_1.th7 hgf, FUNCOP_1.th7 hg, FUNCOP_1.th7 hf, th30 hD hd]

/-- Mizar `CAT_1:def 16`: `Obj(F)`, the object map induced by a morphism map `F`. -/
noncomputable def Obj (C D : CatStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ G, FUNCT_2.isFunctionOf G C.carrier D.carrier ∧
      ∀ c, c ∈ C.carrier → ∀ d, d ∈ D.carrier →
        FUNCT_1.apply F (idM C c) = idM D d → FUNCT_1.apply G c = d
  then Classical.choose h
  else ∅

theorem Obj_exists {C D : CatStr.{u}} (hD : isCategory D) {F : TarskiSet.{u}}
    (h1 : ∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply F (idM C c) = idM D d) :
    ∃ G, FUNCT_2.isFunctionOf G C.carrier D.carrier ∧
      ∀ c, c ∈ C.carrier → ∀ d, d ∈ D.carrier →
        FUNCT_1.apply F (idM C c) = idM D d → FUNCT_1.apply G c = d := by
  have hEx := FUNCT_2.sch_FuncEx1 C.carrier D.carrier
    (fun c d => FUNCT_1.apply F (idM C c) = idM D d)
    (fun c hc => h1 c hc)
  rcases hEx with ⟨G, hG, hGspec⟩
  refine ⟨G, hG, ?_⟩
  intro c hc d hd hFd
  have hGc_mem : FUNCT_1.apply G c ∈ D.carrier := FUNCT_2.th5 hG hD.1 hc
  have hGc_eq : FUNCT_1.apply F (idM C c) = idM D (FUNCT_1.apply G c) := hGspec c hc
  exact th59 hD hGc_mem hd (hGc_eq.symm.trans hFd)

theorem Obj_spec {C D : CatStr.{u}} (hD : isCategory D) {F : TarskiSet.{u}}
    (h1 : ∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply F (idM C c) = idM D d) :
    FUNCT_2.isFunctionOf (Obj C D F) C.carrier D.carrier ∧
    ∀ c, c ∈ C.carrier → ∀ d, d ∈ D.carrier →
      FUNCT_1.apply F (idM C c) = idM D d → FUNCT_1.apply (Obj C D F) c = d := by
  have hex := Obj_exists hD h1
  classical
  unfold Obj
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem Obj_unique {C D : CatStr.{u}} (hD : isCategory D) {F G : TarskiSet.{u}}
    (h1 : ∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply F (idM C c) = idM D d)
    (hG : FUNCT_2.isFunctionOf G C.carrier D.carrier)
    (hGspec : ∀ c, c ∈ C.carrier → ∀ d, d ∈ D.carrier →
      FUNCT_1.apply F (idM C c) = idM D d → FUNCT_1.apply G c = d) :
    G = Obj C D F := by
  have hsp := Obj_spec hD h1
  apply FUNCT_2.th12 hG hsp.1
  intro c hc
  rcases h1 c hc with ⟨d, hd, hFd⟩
  exact (hGspec c hc d hd hFd).trans (hsp.2 c hc d hd hFd).symm

/-- Mizar `CAT_1:66`: characterizing property of `Obj T`. -/
theorem th66 {C D : CatStr.{u}} (hD : isCategory D) {T c d : TarskiSet.{u}}
    (h1 : ∀ c, c ∈ C.carrier → ∃ d, d ∈ D.carrier ∧ FUNCT_1.apply T (idM C c) = idM D d)
    (hc : c ∈ C.carrier) (hd : d ∈ D.carrier)
    (heq : FUNCT_1.apply T (idM C c) = idM D d) :
    FUNCT_1.apply (Obj C D T) c = d :=
  (Obj_spec hD h1).2 c hc d hd heq

/-- Mizar `CAT_1:67`: for a functor `T`, `T.(id c) = id d -> (Obj T).c = d`. -/
theorem th67 {C D : CatStr.{u}} (hD : isCategory D) {T c d : TarskiSet.{u}}
    (hT : isFunctor C D T) (hc : c ∈ C.carrier) (hd : d ∈ D.carrier)
    (heq : FUNCT_1.apply T (idM C c) = idM D d) :
    FUNCT_1.apply (Obj C D T) c = d :=
  th66 hD hT.2.1 hc hd heq

/-- Mizar `CAT_1:68`: `T.(id c) = id ((Obj T).c)`. -/
theorem th68 {C D : CatStr.{u}} (hD : isCategory D) {T c : TarskiSet.{u}}
    (hT : isFunctor C D T) (hc : c ∈ C.carrier) :
    FUNCT_1.apply T (idM C c) = idM D (FUNCT_1.apply (Obj C D T) c) := by
  rcases th62 hT hc with ⟨d, hd, hTd⟩
  rw [th67 hD hT hc hd hTd]
  exact hTd

/-- Mizar `CAT_1:69`: `(Obj T).(dom f) = dom (T.f) & (Obj T).(cod f) = cod (T.f)`. -/
theorem th69 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T f : TarskiSet.{u}} (hT : isFunctor C D T) (hf : f ∈ C.carrier') :
    FUNCT_1.apply (Obj C D T) (dom C f) = dom D (FUNCT_1.apply T f) ∧
    FUNCT_1.apply (Obj C D T) (cod C f) = cod D (FUNCT_1.apply T f) := by
  have hTf : FUNCT_1.apply T f ∈ D.carrier' := functor_apply_mem hD hT.1 hf
  have h63 := th63 hT hf
  exact ⟨th67 hD hT (dom_mem hC.1 hf) (dom_mem hD.1 hTf) h63.1,
         th67 hD hT (cod_mem hC.1 hf) (cod_mem hD.1 hTf) h63.2⟩

/-- Mizar `CAT_1:def 17`: `T.c = (Obj T).c` (application of a functor to an object). -/
noncomputable def objApply (C D : CatStr.{u}) (T c : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (Obj C D T) c

theorem objApply_mem {C D : CatStr.{u}} (hD : isCategory D) {T c : TarskiSet.{u}}
    (hT : isFunctor C D T) (hc : c ∈ C.carrier) :
    objApply C D T c ∈ D.carrier :=
  FUNCT_2.th5 (Obj_spec hD hT.2.1).1 hD.1 hc

/-- Mizar `CAT_1:70`: `T.(id c) = id d -> T.c = d`. -/
theorem th70 {C D : CatStr.{u}} (hD : isCategory D) {T c d : TarskiSet.{u}}
    (hT : isFunctor C D T) (hc : c ∈ C.carrier) (hd : d ∈ D.carrier)
    (heq : FUNCT_1.apply T (idM C c) = idM D d) :
    objApply C D T c = d :=
  th67 hD hT hc hd heq

/-- Mizar `CAT_1:71`: `T.(id c) = id (T.c)`. -/
theorem th71 {C D : CatStr.{u}} (hD : isCategory D) {T c : TarskiSet.{u}}
    (hT : isFunctor C D T) (hc : c ∈ C.carrier) :
    FUNCT_1.apply T (idM C c) = idM D (objApply C D T c) :=
  th68 hD hT hc

/-- Mizar `CAT_1:72`: `T.(dom f) = dom (T.f) & T.(cod f) = cod (T.f)`. -/
theorem th72 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T f : TarskiSet.{u}} (hT : isFunctor C D T) (hf : f ∈ C.carrier') :
    objApply C D T (dom C f) = dom D (FUNCT_1.apply T f) ∧
    objApply C D T (cod C f) = cod D (FUNCT_1.apply T f) :=
  th69 hC hD hT hf

/-- Mizar `CAT_1:73`: composition of functors `S * T` (`RELAT_1.comp T S`) is a functor. -/
theorem th73 {B C D : CatStr.{u}} (hB : isCategory B) (hC : isCategory C) (hD : isCategory D)
    {T S : TarskiSet.{u}} (hT : isFunctor B C T) (hS : isFunctor C D S) :
    isFunctor B D (RELAT_1.comp T S) := by
  have hST_fn : FUNCT_2.isFunctionOf (RELAT_1.comp T S) B.carrier' D.carrier' :=
    isFunctionOf_comp hT.1 hS.1 hC.2.1
  have hTdom : RELAT_1.dom T = B.carrier' := FUNCT_2.functionOf_dom_eq hT.1 hC.2.1
  have happly : ∀ f, f ∈ B.carrier' →
      FUNCT_1.apply (RELAT_1.comp T S) f = FUNCT_1.apply S (FUNCT_1.apply T f) := by
    intro f hf
    exact FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hT.1).2 (FUNCT_2.functionOf_isFunction hS.1).2 (hTdom.symm ▸ hf)
  apply th61 hB hST_fn
  · intro b hb
    rcases th62 hT hb with ⟨c, hc, hTbc⟩
    rcases th62 hS hc with ⟨d, hd, hScd⟩
    have hidb : idM B b ∈ B.carrier' := Hom_subset B b b _ (th27 hB hb)
    exact ⟨d, hd, by rw [happly _ hidb, hTbc, hScd]⟩
  · intro f hf
    have hTf : FUNCT_1.apply T f ∈ C.carrier' := functor_apply_mem hC hT.1 hf
    have hdom_id : idM B (dom B f) ∈ B.carrier' :=
      Hom_subset B _ _ _ (th27 hB (dom_mem hB.1 hf))
    have hcod_id : idM B (cod B f) ∈ B.carrier' :=
      Hom_subset B _ _ _ (th27 hB (cod_mem hB.1 hf))
    rw [happly _ hdom_id, happly _ hcod_id, happly _ hf]
    rw [(th63 hT hf).1, (th63 hT hf).2]
    exact th63 hS hTf
  · intro f g hf hg hdom
    have hTf : FUNCT_1.apply T f ∈ C.carrier' := functor_apply_mem hC hT.1 hf
    have hTg : FUNCT_1.apply T g ∈ C.carrier' := functor_apply_mem hC hT.1 hg
    have hgf : comp B g f ∈ B.carrier' := comp_mem ((th15 hB hf hg).mp hdom)
    have h64T := th64 hB hC hT hf hg hdom
    have h64S := th64 hC hD hS hTf hTg h64T.1
    rw [happly _ hgf, happly _ hg, happly _ hf, h64T.2, h64S.2]

private theorem id_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X := by
  have hdom : RELAT_1.dom (RELAT_1.id X) = X := (RELAT_1.th45 (X := X)).1
  have hrng : RELAT_1.rng (RELAT_1.id X) = X := (RELAT_1.th45 (X := X)).2
  have hrng_sub : RELAT_1.rng (RELAT_1.id X) ⊆ X := by rw [hrng]
  exact FUNCT_2.functionOf_of (FUNCT_1.id_isFunction X) hdom hrng_sub

/-- Mizar `CAT_1:74`: `id (the carrier' of C)` is a functor of `C, C`. -/
theorem th74 {C : CatStr.{u}} (hC : isCategory C) :
    isFunctor C C (RELAT_1.id C.carrier') := by
  apply th61 hC (id_isFunctionOf C.carrier')
  · intro c hc
    have hidc : idM C c ∈ C.carrier' := Hom_subset C c c _ (th27 hC hc)
    exact ⟨c, hc, FUNCT_1.th18 hidc⟩
  · intro f hf
    have hdom_id : idM C (dom C f) ∈ C.carrier' :=
      Hom_subset C _ _ _ (th27 hC (dom_mem hC.1 hf))
    have hcod_id : idM C (cod C f) ∈ C.carrier' :=
      Hom_subset C _ _ _ (th27 hC (cod_mem hC.1 hf))
    rw [FUNCT_1.th18 hdom_id, FUNCT_1.th18 hcod_id, FUNCT_1.th18 hf]
    exact ⟨rfl, rfl⟩
  · intro f g hf hg hdom
    have hgf : comp C g f ∈ C.carrier' := comp_mem ((th15 hC hf hg).mp hdom)
    rw [FUNCT_1.th18 hgf, FUNCT_1.th18 hg, FUNCT_1.th18 hf]

/-- Mizar `CAT_1:75`: `(Obj (S*T)).b = (Obj S).((Obj T).b)`. -/
theorem th75 {B C D : CatStr.{u}} (hB : isCategory B) (hC : isCategory C) (hD : isCategory D)
    {T S b : TarskiSet.{u}} (hT : isFunctor B C T) (hS : isFunctor C D S)
    (hb : b ∈ B.carrier) :
    FUNCT_1.apply (Obj B D (RELAT_1.comp T S)) b =
    FUNCT_1.apply (Obj C D S) (FUNCT_1.apply (Obj B C T) b) := by
  have hST := th73 hB hC hD hT hS
  have hTdom : RELAT_1.dom T = B.carrier' := FUNCT_2.functionOf_dom_eq hT.1 hC.2.1
  have hidb : idM B b ∈ B.carrier' := Hom_subset B b b _ (th27 hB hb)
  have hTb : FUNCT_1.apply (Obj B C T) b ∈ C.carrier := objApply_mem hC hT hb
  have hSTb : FUNCT_1.apply (Obj C D S) (FUNCT_1.apply (Obj B C T) b) ∈ D.carrier :=
    objApply_mem hD hS hTb
  apply th67 hD hST hb hSTb
  rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hT.1).2 (FUNCT_2.functionOf_isFunction hS.1).2 (hTdom.symm ▸ hidb)]
  rw [th68 hC hT hb, th68 hD hS hTb]

/-- Mizar `CAT_1:76`: `(S*T).b = S.(T.b)`. -/
theorem th76 {B C D : CatStr.{u}} (hB : isCategory B) (hC : isCategory C) (hD : isCategory D)
    {T S b : TarskiSet.{u}} (hT : isFunctor B C T) (hS : isFunctor C D S)
    (hb : b ∈ B.carrier) :
    objApply B D (RELAT_1.comp T S) b = objApply C D S (objApply B C T b) :=
  th75 hB hC hD hT hS hb

/-- Mizar `CAT_1:def 18`: `id C = id (the carrier' of C)`. -/
noncomputable def idFunctor (C : CatStr.{u}) : TarskiSet.{u} :=
  RELAT_1.id C.carrier'

theorem idFunctor_isFunctor {C : CatStr.{u}} (hC : isCategory C) :
    isFunctor C C (idFunctor C) :=
  th74 hC

/-- Mizar `CAT_1:77`: `(Obj (id C)).c = c`. -/
theorem th77 {C : CatStr.{u}} (hC : isCategory C) {c : TarskiSet.{u}} (hc : c ∈ C.carrier) :
    FUNCT_1.apply (Obj C C (idFunctor C)) c = c := by
  have hidc : idM C c ∈ C.carrier' := Hom_subset C c c _ (th27 hC hc)
  apply th67 hC (idFunctor_isFunctor hC) hc hc
  exact FUNCT_1.th18 hidc

/-- Mizar `CAT_1:78`: `Obj (id C) = id (the carrier of C)`. -/
theorem th78 {C : CatStr.{u}} (hC : isCategory C) :
    Obj C C (idFunctor C) = RELAT_1.id C.carrier := by
  apply FUNCT_2.th12 (Obj_spec hC (idFunctor_isFunctor hC).2.1).1 (id_isFunctionOf C.carrier)
  intro c hc
  rw [th77 hC hc, FUNCT_1.th18 hc]

/-- Mizar `CAT_1:79`: `(id C).c = c`. -/
theorem th79 {C : CatStr.{u}} (hC : isCategory C) {c : TarskiSet.{u}} (hc : c ∈ C.carrier) :
    objApply C C (idFunctor C) c = c :=
  th77 hC hc

-- ============================================================================
-- Isomorphic, Full, Faithful Functors & `hom(T, c, c')` (Th80–Th90)
-- ============================================================================

/-- Mizar `CAT_1:def 19`: `T is isomorphic`. -/
def isIsomorphicFunctor (C D : CatStr.{u}) (T : TarskiSet.{u}) : Prop :=
  FUNCT_1.isOneToOne T ∧
  RELAT_1.rng T = D.carrier' ∧
  RELAT_1.rng (Obj C D T) = D.carrier

/-- Mizar `CAT_1:def 20`: `T is full`. -/
def isFull (C D : CatStr.{u}) (T : TarskiSet.{u}) : Prop :=
  ∀ c c', c ∈ C.carrier → c' ∈ C.carrier →
    ∀ g, isMorphismOf D (objApply C D T c) (objApply C D T c') g →
      ∃ f, isMorphismOf C c c' f ∧ g = FUNCT_1.apply T f

/-- Mizar `CAT_1:def 21`: `T is faithful`. -/
def isFaithful (C _D : CatStr.{u}) (T : TarskiSet.{u}) : Prop :=
  ∀ c c', c ∈ C.carrier → c' ∈ C.carrier →
    ∀ f1 f2, isMorphismOf C c c' f1 → isMorphismOf C c c' f2 →
      FUNCT_1.apply T f1 = FUNCT_1.apply T f2 → f1 = f2

/-- Mizar `CAT_1:80`: `id C` is isomorphic. -/
theorem th80 {C : CatStr.{u}} (hC : isCategory C) :
    isIsomorphicFunctor C C (idFunctor C) := by
  refine ⟨FUNCT_1.id_isOneToOne C.carrier', (RELAT_1.th45 (X := C.carrier')).2, ?_⟩
  rw [th78 hC]
  exact (RELAT_1.th45 (X := C.carrier)).2

/-- Mizar `CAT_1:81`: `f in Hom(c, c') -> T.f in Hom(T.c, T.c')`. -/
theorem th81 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T c c' f : TarskiSet.{u}} (hT : isFunctor C D T)
    (hf : f ∈ Hom C c c') :
    FUNCT_1.apply T f ∈ Hom D (objApply C D T c) (objApply C D T c') := by
  have hf_mem : f ∈ C.carrier' := Hom_subset C c c' f hf
  have hTf : FUNCT_1.apply T f ∈ D.carrier' := functor_apply_mem hD hT.1 hf_mem
  have hfdc := th5 hf
  have h72 := th72 hC hD hT hf_mem
  rw [hfdc.1, hfdc.2] at h72
  exact (th1 hTf).mpr ⟨h72.1.symm, h72.2.symm⟩

/-- Mizar `CAT_1:82`: for `f` a morphism of `c, c'`, `T.f in Hom(T.c, T.c')`. -/
theorem th82 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T c c' f : TarskiSet.{u}} (hT : isFunctor C D T)
    (hf : isMorphismOf C c c' f) :
    FUNCT_1.apply T f ∈ Hom D (objApply C D T c) (objApply C D T c') :=
  th81 hC hD hT hf

/-- Mizar `CAT_1:83`: for `f` a morphism of `c, c'`, `T.f` is a morphism of `T.c, T.c'`. -/
theorem th83 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T c c' f : TarskiSet.{u}} (hT : isFunctor C D T)
    (hf : isMorphismOf C c c' f) :
    isMorphismOf D (objApply C D T c) (objApply C D T c') (FUNCT_1.apply T f) :=
  th81 hC hD hT hf

/-- Mizar `CAT_1:84`: `Hom(c, c') <> {} -> Hom(T.c, T.c') <> {}`. -/
theorem th84 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T c c' : TarskiSet.{u}} (hT : isFunctor C D T)
    (h : Hom C c c' ≠ (∅ : TarskiSet.{u})) :
    Hom D (objApply C D T c) (objApply C D T c') ≠ (∅ : TarskiSet.{u}) := by
  rcases nonempty_exists h with ⟨f, hf⟩
  have hTf := th81 hC hD hT hf
  intro hem
  rw [hem] at hTf
  exact not_mem_empty _ hTf

/-- Mizar `CAT_1:85`: composition of full functors is full. -/
theorem th85 {B C D : CatStr.{u}} (hB : isCategory B) (hC : isCategory C) (hD : isCategory D)
    {T S : TarskiSet.{u}} (hT : isFunctor B C T) (hS : isFunctor C D S)
    (hTfull : isFull B C T) (hSfull : isFull C D S) :
    isFull B D (RELAT_1.comp T S) := by
  intro b b' hb hb' g hg
  rw [th76 hB hC hD hT hS hb, th76 hB hC hD hT hS hb'] at hg
  have hTb : objApply B C T b ∈ C.carrier := objApply_mem hC hT hb
  have hTb' : objApply B C T b' ∈ C.carrier := objApply_mem hC hT hb'
  rcases hSfull (objApply B C T b) (objApply B C T b') hTb hTb' g hg with ⟨h, hh, hgh⟩
  rcases hTfull b b' hb hb' h hh with ⟨f, hf, hhf⟩
  have hTdom : RELAT_1.dom T = B.carrier' := FUNCT_2.functionOf_dom_eq hT.1 hC.2.1
  have hf_mem : f ∈ B.carrier' := Hom_subset B b b' f hf
  refine ⟨f, hf, ?_⟩
  rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hT.1).2 (FUNCT_2.functionOf_isFunction hS.1).2 (hTdom.symm ▸ hf_mem), ← hhf, hgh]

/-- Mizar `CAT_1:86`: composition of faithful functors is faithful. -/
theorem th86 {B C D : CatStr.{u}} (hB : isCategory B) (hC : isCategory C) (_hD : isCategory D)
    {T S : TarskiSet.{u}} (hT : isFunctor B C T) (hS : isFunctor C D S)
    (hTfaith : isFaithful B C T) (hSfaith : isFaithful C D S) :
    isFaithful B D (RELAT_1.comp T S) := by
  intro b b' hb hb' f1 f2 hf1 hf2 heq
  have hTdom : RELAT_1.dom T = B.carrier' := FUNCT_2.functionOf_dom_eq hT.1 hC.2.1
  have hf1_mem : f1 ∈ B.carrier' := Hom_subset B b b' f1 hf1
  have hf2_mem : f2 ∈ B.carrier' := Hom_subset B b b' f2 hf2
  rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hT.1).2 (FUNCT_2.functionOf_isFunction hS.1).2 (hTdom.symm ▸ hf1_mem),
      FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hT.1).2 (FUNCT_2.functionOf_isFunction hS.1).2 (hTdom.symm ▸ hf2_mem)] at heq
  have hTf1 := th83 hB hC hT hf1
  have hTf2 := th83 hB hC hT hf2
  have hTf_eq := hSfaith (objApply B C T b) (objApply B C T b')
    (objApply_mem hC hT hb) (objApply_mem hC hT hb') _ _ hTf1 hTf2 heq
  exact hTfaith b b' hb hb' f1 f2 hf1 hf2 hTf_eq

/-- Mizar `CAT_1:87`: `T .: Hom(c, c') c= Hom(T.c, T.c')`. -/
theorem th87 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T c c' : TarskiSet.{u}} (hT : isFunctor C D T) :
    RELAT_1.image T (Hom C c c') ⊆ Hom D (objApply C D T c) (objApply C D T c') := by
  intro y hy
  rcases RELAT_1.th110.mp hy with ⟨x, _, hxy, hx⟩
  have hTfun := FUNCT_2.functionOf_isFunction hT.1
  have hTx : y = FUNCT_1.apply T x := ((FUNCT_1.th1 hTfun.2).mp hxy).2
  rw [hTx]
  exact th81 hC hD hT hx

/-- Mizar `CAT_1:def 22`: `hom(T, c, c') = T | Hom(c, c')`. -/
noncomputable def homFunctor (C _D : CatStr.{u}) (T c c' : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict T (Hom C c c')

theorem homFunctor_dom {C D : CatStr.{u}} (hD : isCategory D)
    {T c c' : TarskiSet.{u}} (hT : isFunctor C D T) :
    RELAT_1.dom (homFunctor C D T c c') = Hom C c c' := by
  have hTdom : RELAT_1.dom T = C.carrier' := FUNCT_2.functionOf_dom_eq hT.1 hD.2.1
  rw [homFunctor, RELAT_1.th61, hTdom, XBOOLE_0.inter_comm]
  exact XBOOLE_1.th28 (Hom_subset C c c')

theorem homFunctor_isFunctionOf {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T c c' : TarskiSet.{u}} (hT : isFunctor C D T) :
    FUNCT_2.isFunctionOf (homFunctor C D T c c')
      (Hom C c c') (Hom D (objApply C D T c) (objApply C D T c')) := by
  have hTfun : FUNCT_1.isFunction T := FUNCT_2.functionOf_isFunction hT.1
  have hfun : FUNCT_1.isFunction (homFunctor C D T c c') :=
    FUNCT_1.restrict_isFunction hTfun
  have hdom : RELAT_1.dom (homFunctor C D T c c') = Hom C c c' := homFunctor_dom hD hT
  have hrng : RELAT_1.rng (homFunctor C D T c c') ⊆
      Hom D (objApply C D T c) (objApply C D T c') := by
    intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨f, hf_dom, rfl⟩
    have hf : f ∈ Hom C c c' := hdom ▸ hf_dom
    rw [homFunctor, FUNCT_1.th47 (FUNCT_2.functionOf_isFunction hT.1).2 (hdom.symm ▸ hf)]
    exact th81 hC hD hT hf
  exact FUNCT_2.functionOf_of hfun hdom hrng

/-- Mizar `CAT_1:88`: `hom(T, c, c').f = T.f`. -/
theorem th88 {C D : CatStr.{u}} (hD : isCategory D) {T c c' f : TarskiSet.{u}}
    (hT : isFunctor C D T) (hf : isMorphismOf C c c' f) :
    FUNCT_1.apply (homFunctor C D T c c') f = FUNCT_1.apply T f := by
  have hdom := homFunctor_dom hD (c := c) (c' := c') hT
  exact FUNCT_1.th47 (FUNCT_2.functionOf_isFunction hT.1).2 (hdom.symm ▸ hf)

/-- Mizar `CAT_1:89`: `T is full iff forall c c', rng hom(T, c, c') = Hom(T.c, T.c')`. -/
theorem th89 {C D : CatStr.{u}} (hC : isCategory C) (hD : isCategory D)
    {T : TarskiSet.{u}} (hT : isFunctor C D T) :
    isFull C D T ↔
    ∀ c c', c ∈ C.carrier → c' ∈ C.carrier →
      RELAT_1.rng (homFunctor C D T c c') = Hom D (objApply C D T c) (objApply C D T c') := by
  constructor
  · intro hfull c c' hc hc'
    have hfn := homFunctor_isFunctionOf hC hD (c := c) (c' := c') hT
    have hdom := homFunctor_dom hD (c := c) (c' := c') hT
    apply TARSKI.extensionality
    intro g
    constructor
    · intro hg
      rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mp hg with ⟨f, hf_dom, rfl⟩
      have hf : isMorphismOf C c c' f := by unfold isMorphismOf; exact hdom ▸ hf_dom
      rw [th88 hD hT hf]
      exact th81 hC hD hT hf
    · intro hg
      rcases hfull c c' hc hc' g hg with ⟨f, hf, hgf⟩
      refine (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mpr ⟨f, hdom.symm ▸ hf, ?_⟩
      rw [th88 hD hT hf, ← hgf]
  · intro hrng c c' hc hc' g hg
    have hfn := homFunctor_isFunctionOf hC hD (c := c) (c' := c') hT
    have hdom := homFunctor_dom hD (c := c) (c' := c') hT
    have hg' : g ∈ RELAT_1.rng (homFunctor C D T c c') := (hrng c c' hc hc') ▸ hg
    rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mp hg' with ⟨f, hf_dom, hfg⟩
    have hf : isMorphismOf C c c' f := by unfold isMorphismOf; exact hdom ▸ hf_dom
    exact ⟨f, hf, by rw [hfg, th88 hD hT hf]⟩

/-- Mizar `CAT_1:90`: `T is faithful iff forall c c', hom(T, c, c') is one-to-one`. -/
theorem th90 {C D : CatStr.{u}} (hD : isCategory D)
    {T : TarskiSet.{u}} (hT : isFunctor C D T) :
    isFaithful C D T ↔
    ∀ c c', c ∈ C.carrier → c' ∈ C.carrier →
      FUNCT_1.isOneToOne (homFunctor C D T c c') := by
  constructor
  · intro hfaith c c' hc hc'
    have hdom := homFunctor_dom hD (c := c) (c' := c') hT
    intro f1 f2 hf1_dom hf2_dom heq
    have hf1 : isMorphismOf C c c' f1 := by unfold isMorphismOf; exact hdom ▸ hf1_dom
    have hf2 : isMorphismOf C c c' f2 := by unfold isMorphismOf; exact hdom ▸ hf2_dom
    rw [th88 hD hT hf1, th88 hD hT hf2] at heq
    exact hfaith c c' hc hc' f1 f2 hf1 hf2 heq
  · intro hinj c c' hc hc' f1 f2 hf1 hf2 heq
    have hdom := homFunctor_dom hD (c := c) (c' := c') hT
    apply hinj c c' hc hc' f1 f2 (hdom.symm ▸ hf1) (hdom.symm ▸ hf2)
    rw [th88 hD hT hf1, th88 hD hT hf2, heq]

end CAT_1
