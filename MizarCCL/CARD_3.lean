module

public import MizarCCL.GRFUNC_1
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.ORDERS_1
public import MizarCCL.FUNCT_5
public import MizarCCL.PBOOLE

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/card_3.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# König's Theorem

1–1 Lean rendering of Mizar article `CARD_3`
(`vendor/mml/card_3.miz`, Mizar 7.13.01 / MML 4.181.1147).

Covers:
- `isCardinalYielding`, `isCardinalFunction`, `Card`, `disjoin`,
  `Union`, `product`, `pi`, `Sum`, `Product` (`def1`–`def8`);
- Schemes `sch_CFLambda` and `sch_FuncSeparation`;
- König's theorem (`th41`) and chain union cardinality (`th45`–`th46`);
- `sproduct`, `withCommonDomain`, `DOM`, `productInv`, `isProductLike`,
  `isCountable`, `isDenumerable`, `proj`, `down` (`def9`–`def16`);
- All 106 noncanceled theorem slots (`th1`–`th72`, `th74`, `th77`–`th109`;
  slots 73 and 75–76 are canceled in the source), lemmas `lm1`, `lm2`,
  `lmX`, and registrations.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace CARD_3

private theorem eq_of_mem {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem card_rng_sub_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) :=
  (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, TARSKI.subset_refl _⟩

private theorem dotArrow_dom (x y : TarskiSet.{u}) :
    RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x :=
  FUNCOP_1.mapsTo_dom _ _

private theorem dotArrow_apply {x y z : TarskiSet.{u}} (hz : z ∈ TARSKI.singleton x) :
    FUNCT_1.apply (FUNCOP_1.dotArrow x y) z = y :=
  FUNCOP_1.th7 hz

private theorem def10_mp {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}}
    (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hne =>
    h (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => hne ⟨x, hx⟩)

private theorem mem_union_iff {X x : TarskiSet.{u}} :
    x ∈ TARSKI.union X ↔ ∃ Y, x ∈ Y ∧ Y ∈ X :=
  TARSKI.def4 X x

/-! ## Cardinal-yielding functions, `Card`, `disjoin`, `Union`, `product` (`Def1`–`Def5`) -/

/-- `CARD_3:def 1` (`Def1`): `IT is Cardinal-yielding`. -/
def isCardinalYielding (IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.dom IT → CARD_1.isCardinal (FUNCT_1.apply IT x)

theorem def1 (IT : TarskiSet.{u}) :
    isCardinalYielding IT ↔
      ∀ x, x ∈ RELAT_1.dom IT → CARD_1.isCardinal (FUNCT_1.apply IT x) := Iff.rfl

/-- Mode `Cardinal-Function`: `Cardinal-yielding Function`. -/
def isCardinalFunction (F : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction F ∧ isCardinalYielding F

theorem empty_isCardinalYielding : isCardinalYielding (∅ : TarskiSet.{u}) :=
  fun x hx => ((XBOOLE_0.empty_iff x).mp (RELAT_1.th38.1 ▸ hx)).elim

theorem restrict_isCardinalYielding {ff X : TarskiSet.{u}}
    (hff : isCardinalFunction ff) :
    isCardinalYielding (RELAT_1.restrict ff X) := by
  intro x hx
  rw [RELAT_1.th61, XBOOLE_0.def4] at hx
  rw [FUNCT_1.th49 hff.1.2 hx.2]
  exact hff.2 x hx.1

theorem mapsTo_isCardinalYielding {X K : TarskiSet.{u}}
    (hK : CARD_1.isCardinal K) :
    isCardinalYielding (FUNCOP_1.mapsTo X K) := by
  intro x hx
  rw [FUNCOP_1.mapsTo_dom] at hx
  rw [FUNCOP_1.th7 hx]; exact hK

/-- `CARD_3:sch 1` (`CFLambda`). -/
theorem sch_CFLambda (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, x ∈ A → CARD_1.isCardinal (F x)) :
    ∃ ff, isCardinalFunction ff ∧ RELAT_1.dom ff = A ∧
      ∀ x, x ∈ A → FUNCT_1.apply ff x = F x := by
  obtain ⟨ff, hff, hdom, happ⟩ := FUNCT_1.sch_Lambda A F
  refine ⟨ff, ⟨hff, fun x hx => ?_⟩, hdom, happ⟩
  rw [hdom] at hx; rw [happ x hx]; exact hF x hx

/-- `CARD_3:def 2` (`Def2`): `Card f`. -/
noncomputable def Card (f : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom f) (fun x => CARD_1.card (FUNCT_1.apply f x))

theorem Card_isCardinalFunction (f : TarskiSet.{u}) :
    isCardinalFunction (Card f) := by
  refine ⟨(PBOOLE.msLambda_isManySortedSet _ _).1, fun x hx => ?_⟩
  unfold Card at hx ⊢
  rw [(PBOOLE.msLambda_isManySortedSet _ _).2] at hx
  rw [PBOOLE.msLambda_apply _ hx]
  exact CARD_1.card_isCardinal _

theorem def2 (f : TarskiSet.{u}) :
    RELAT_1.dom (Card f) = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply (Card f) x = CARD_1.card (FUNCT_1.apply f x) :=
  ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun _ hx => PBOOLE.msLambda_apply _ hx⟩

/-- `CARD_3:def 3` (`Def3`): `disjoin f`. -/
noncomputable def disjoin (f : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom f)
    (fun x => ZFMISC_1.product (FUNCT_1.apply f x) (TARSKI.singleton x))

theorem disjoin_isFunction (f : TarskiSet.{u}) :
    FUNCT_1.isFunction (disjoin f) := (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def3 (f : TarskiSet.{u}) :
    RELAT_1.dom (disjoin f) = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom f →
        FUNCT_1.apply (disjoin f) x =
          ZFMISC_1.product (FUNCT_1.apply f x) (TARSKI.singleton x) :=
  ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun _ hx => PBOOLE.msLambda_apply _ hx⟩

/-- `CARD_3:def 4`: `Union f = union rng f`. -/
noncomputable def Union (f : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng f)

theorem def4 (f : TarskiSet.{u}) : Union f = TARSKI.union (RELAT_1.rng f) := rfl

/-- `CARD_3:def 5` (`Def5`): Cartesian product `product f`. -/
noncomputable def product (f : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (FUNCT_2.Funcs (RELAT_1.dom f) (Union f)) (fun x =>
    ∃ g, FUNCT_1.isFunction g ∧ x = g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
      ∀ y, y ∈ RELAT_1.dom f → FUNCT_1.apply g y ∈ FUNCT_1.apply f y)

theorem def5 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x : TarskiSet.{u}) :
    x ∈ product f ↔
      ∃ g, FUNCT_1.isFunction g ∧ x = g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
        ∀ y, y ∈ RELAT_1.dom f → FUNCT_1.apply g y ∈ FUNCT_1.apply f y := by
  unfold product
  rw [show x ∈ CLASSES1.sep (FUNCT_2.Funcs (RELAT_1.dom f) (Union f)) _ ↔ _ from
    Classical.choose_spec (CLASSES1.sep_exists _ _) x]
  constructor
  · exact And.right
  · rintro ⟨g, hg, hgx, hdom, happ⟩
    rw [hgx]
    refine ⟨?_, g, hg, rfl, hdom, happ⟩
    rw [FUNCT_2.def2]
    refine ⟨g, hg, rfl, hdom, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    rw [hdom] at hy
    exact mem_union_iff.mpr ⟨FUNCT_1.apply f y, happ y hy,
      (FUNCT_1.def3 hf.2).mpr ⟨y, hy, rfl⟩⟩

/-! ## Basic theorems on `Card`, `disjoin`, `Union`, `product` (`Th1`–`Th11`) -/

/-- `CARD_3:1` (`Th1`): `Card ff = ff` for a `Cardinal-Function`. -/
theorem th1 {ff : TarskiSet.{u}} (hff : isCardinalFunction ff) : Card ff = ff :=
  FUNCT_1.th2 (Card_isCardinalFunction ff).1 hff.1 (def2 ff).1 fun x hx => by
    rw [(def2 ff).1] at hx
    rw [(def2 ff).2 x hx, CARD_1.card_of_cardinal (hff.2 x hx)]

/-- `CARD_3:2` (`Th2`): `Card (X --> Y) = X --> card Y`. -/
theorem th2 (X Y : TarskiSet.{u}) :
    Card (FUNCOP_1.mapsTo X Y) = FUNCOP_1.mapsTo X (CARD_1.card Y) := by
  apply FUNCT_1.th2 (Card_isCardinalFunction _).1 (FUNCOP_1.mapsTo_isFunction _ _)
  · rw [(def2 _).1, FUNCOP_1.mapsTo_dom, FUNCOP_1.mapsTo_dom]
  · intro x hx
    rw [(def2 _).1, FUNCOP_1.mapsTo_dom] at hx
    have hxd : x ∈ RELAT_1.dom (FUNCOP_1.mapsTo X Y) := by rw [FUNCOP_1.mapsTo_dom]; exact hx
    rw [(def2 (FUNCOP_1.mapsTo X Y)).2 x hxd, FUNCOP_1.th7 hx, FUNCOP_1.th7 hx]

/-- `CARD_3:3` (`Th3`): `disjoin ∅ = ∅`. -/
theorem th3 : disjoin (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  RELAT_1.th41 (disjoin_isFunction ∅).1 (Or.inl ((def3 ∅).1.trans RELAT_1.th38.1))

/-- `CARD_3:4` (`Th4`): `disjoin (x .--> X) = x .--> [:X, {x}:]`. -/
theorem th4 (x X : TarskiSet.{u}) :
    disjoin (FUNCOP_1.dotArrow x X) =
      FUNCOP_1.dotArrow x (ZFMISC_1.product X (TARSKI.singleton x)) := by
  have hd : RELAT_1.dom (FUNCOP_1.dotArrow x X) = TARSKI.singleton x :=
    FUNCOP_1.mapsTo_dom _ _
  apply FUNCT_1.th2 (disjoin_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _)
  · rw [(def3 _).1, hd, FUNCOP_1.mapsTo_dom]
  · intro z hz
    rw [(def3 _).1, hd] at hz
    have hzx : z = x := (TARSKI.def1 x z).mp hz
    subst hzx
    rw [(def3 _).2 z (hd.symm ▸ hz), dotArrow_apply hz, FUNCOP_1.th7 hz]

/-- `CARD_3:5` (`Th5`): distinct fibers of `disjoin f` are disjoint. -/
theorem th5 {f x y : TarskiSet.{u}}
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ RELAT_1.dom f) (hne : x ≠ y) :
    XBOOLE_0.misses (FUNCT_1.apply (disjoin f) x) (FUNCT_1.apply (disjoin f) y) := by
  rw [(def3 f).2 x hx, (def3 f).2 y hy]
  apply XBOOLE_0.empty_eq
  rintro ⟨p, hp⟩
  have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ p).mp hp
  obtain ⟨a1, b1, _, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp1
  obtain ⟨a2, b2, _, hb2, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
  have hb1x : b1 = x := (TARSKI.def1 x b1).mp hb1
  have hb2y : b2 = y := (TARSKI.def1 y b2).mp hb2
  exact hne (hb1x ▸ (TARSKI.pair_inj.mp heq).2.trans hb2y)

/-- `CARD_3:6` (`Th6`): `Union (X --> Y) ⊆ Y`. -/
theorem th6 (X Y : TarskiSet.{u}) : Union (FUNCOP_1.mapsTo X Y) ⊆ Y := by
  intro z hz
  obtain ⟨S, hzS, hSrng⟩ := mem_union_iff.mp hz
  have hSY : S = Y := (TARSKI.def1 Y S).mp ((FUNCOP_1.th13 X Y).2 S hSrng)
  exact hSY ▸ hzS

/-- `CARD_3:7` (`Th7`): `X ≠ ∅ → Union (X --> Y) = Y`. -/
theorem th7 {X Y : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    Union (FUNCOP_1.mapsTo X Y) = Y := by
  apply def10_mp (th6 X Y)
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hX
  intro z hz
  refine mem_union_iff.mpr ⟨Y, hz, ?_⟩
  rw [FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X Y).2]
  exact ⟨x, (FUNCOP_1.mapsTo_dom X Y).symm ▸ hx, (FUNCOP_1.th7 hx).symm⟩

/-- `CARD_3:8` (`Th8`): `Union (x .--> Y) = Y`. -/
theorem th8 (x Y : TarskiSet.{u}) : Union (FUNCOP_1.dotArrow x Y) = Y :=
  th7 (fun h => (XBOOLE_0.empty_iff x).mp (h ▸ (TARSKI.def1 x x).mpr rfl))

/-- `CARD_3:9` (`Th9`): membership in `product f` for a function `g`. -/
theorem th9 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    g ∈ product f ↔
      RELAT_1.dom g = RELAT_1.dom f ∧
        ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply g x ∈ FUNCT_1.apply f x := by
  rw [def5 hf g]
  exact ⟨fun ⟨g', _, hgg, hd, ha⟩ => ⟨hgg ▸ hd, fun x hx => hgg ▸ ha x hx⟩,
         fun ⟨hd, ha⟩ => ⟨g, hg, rfl, hd, ha⟩⟩

/-- `CARD_3:10` (`Th10`): `product ∅ = {∅}`. -/
theorem th10 : product (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro x
  rw [def5 FUNCT_1.empty_isFunction x, TARSKI.def1]
  constructor
  · rintro ⟨g, hg, rfl, hd, _⟩
    exact RELAT_1.th41 hg.1 (Or.inl (hd.trans RELAT_1.th38.1))
  · rintro rfl
    exact ⟨∅, FUNCT_1.empty_isFunction, rfl, rfl,
      fun y hy => ((XBOOLE_0.empty_iff y).mp (RELAT_1.th38.1 ▸ hy)).elim⟩

/-- `CARD_3:11` (`Th11`): `Funcs(X, Y) = product (X --> Y)`. -/
theorem th11 (X Y : TarskiSet.{u}) :
    FUNCT_2.Funcs X Y = product (FUNCOP_1.mapsTo X Y) := by
  apply eq_of_mem; intro z
  rw [FUNCT_2.def2, def5 (FUNCOP_1.mapsTo_isFunction X Y) z]
  constructor
  · rintro ⟨g, hg, hgz, hd, hr⟩
    rw [hgz]
    refine ⟨g, hg, rfl, hd.trans (FUNCOP_1.mapsTo_dom X Y).symm, fun y hy => ?_⟩
    rw [FUNCOP_1.mapsTo_dom] at hy
    rw [FUNCOP_1.th7 hy]
    exact hr _ ((FUNCT_1.def3 hg.2).mpr ⟨y, hd.symm ▸ hy, rfl⟩)
  · rintro ⟨g, hg, hgz, hd, ha⟩
    rw [hgz]
    rw [FUNCOP_1.mapsTo_dom] at hd
    refine ⟨g, hg, rfl, hd, fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hw
    rw [hd] at hy
    have := ha y ((FUNCOP_1.mapsTo_dom X Y).symm ▸ hy)
    rwa [FUNCOP_1.th7 hy] at this

/-! ## Projections `pi(X, x)` (`Def6`, `Th12`–`Th20`) -/

theorem pi_exists (X x : TarskiSet.{u}) :
    ∃ Y : TarskiSet.{u}, ∀ y, y ∈ Y ↔
      ∃ f, FUNCT_1.isFunction f ∧ f ∈ X ∧ y = FUNCT_1.apply f x := by
  let S := CLASSES1.sep X (fun f => FUNCT_1.isFunction f)
  obtain ⟨h, hh, hdom, happ⟩ := FUNCT_1.sch_Lambda S (fun f => FUNCT_1.apply f x)
  refine ⟨RELAT_1.rng h, fun y => ?_⟩
  rw [FUNCT_1.def3 hh.2]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [hdom] at hf
    have hfS := (Classical.choose_spec (CLASSES1.sep_exists X _) f).mp hf
    exact ⟨f, hfS.2, hfS.1, happ f hf⟩
  · rintro ⟨f, hfun, hfX, rfl⟩
    have hfS : f ∈ S := (Classical.choose_spec (CLASSES1.sep_exists X _) f).mpr ⟨hfX, hfun⟩
    exact ⟨f, hdom.symm ▸ hfS, (happ f hfS).symm⟩

/-- `CARD_3:def 6` (`Def6`): projection `pi(X, x)`. -/
noncomputable def pi (X x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (pi_exists X x)

theorem def6 (X x y : TarskiSet.{u}) :
    y ∈ pi X x ↔ ∃ f, FUNCT_1.isFunction f ∧ f ∈ X ∧ y = FUNCT_1.apply f x :=
  Classical.choose_spec (pi_exists X x) y

/-- `CARD_3:12` (`Th12`): `x ∈ dom f ∧ product f ≠ ∅ → pi(product f, x) = f.x`. -/
theorem th12 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hne : product f ≠ (∅ : TarskiSet.{u})) :
    pi (product f) x = FUNCT_1.apply f x := by
  obtain ⟨g0, hg0⟩ := exists_mem_of_ne_empty hne
  obtain ⟨g, hgf, _, hgdom, hga⟩ := (def5 hf g0).mp hg0
  apply eq_of_mem; intro y
  rw [def6]
  constructor
  · rintro ⟨h, hh, hhprod, rfl⟩
    exact ((th9 hf hh).mp hhprod).2 x hx
  · intro hy
    let h := FUNCT_4.override g (FUNCOP_1.dotArrow x y)
    have hh : FUNCT_1.isFunction h := FUNCT_4.override_isFunction g _
    have hdom : RELAT_1.dom h = RELAT_1.dom f := by
      rw [FUNCT_4.override_dom, hgdom, dotArrow_dom]
      exact XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th12 (ZFMISC_1.lm1.mpr hx)
    have hhprod : h ∈ product f := by
      rw [th9 hf hh]
      refine ⟨hdom, fun z hz => ?_⟩
      rcases Classical.em (z = x) with rfl | hzx
      · have hzx' : z ∈ RELAT_1.dom (FUNCOP_1.dotArrow z y) := by
          rw [dotArrow_dom]; exact (TARSKI.def1 z z).mpr rfl
        rw [FUNCT_4.th13 hzx', dotArrow_apply ((TARSKI.def1 z z).mpr rfl)]
        exact hy
      · have hnz : z ∉ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by
          rw [dotArrow_dom, TARSKI.def1]; exact hzx
        rw [FUNCT_4.th11 hnz]
        exact hga z hz
    refine ⟨h, hh, hhprod, ?_⟩
    have hxd : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by
      rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
    rw [FUNCT_4.th13 hxd, dotArrow_apply ((TARSKI.def1 x x).mpr rfl)]

/-- `CARD_3:13` (`Th13`): `pi(∅, x) = ∅`. -/
theorem th13 (x : TarskiSet.{u}) : pi (∅ : TarskiSet.{u}) x = (∅ : TarskiSet.{u}) :=
  XBOOLE_0.empty_eq fun ⟨y, hy⟩ => by
    obtain ⟨f, _, hf0, _⟩ := (def6 ∅ x y).mp hy
    exact (XBOOLE_0.empty_iff f).mp hf0

/-- `CARD_3:14` (`Th14`): `pi({g}, x) = {g.x}` for a function `g`. -/
theorem th14 {g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (x : TarskiSet.{u}) :
    pi (TARSKI.singleton g) x = TARSKI.singleton (FUNCT_1.apply g x) := by
  apply eq_of_mem; intro y
  rw [def6, TARSKI.def1]
  constructor
  · rintro ⟨f, _, hf, rfl⟩; rw [(TARSKI.def1 g f).mp hf]
  · rintro rfl; exact ⟨g, hg, (TARSKI.def1 g g).mpr rfl, rfl⟩

/-- `CARD_3:15` (`Th15`): `pi({f, g}, x) = {f.x, g.x}` for functions `f, g`. -/
theorem th15 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (x : TarskiSet.{u}) :
    pi (TARSKI.upair f g) x = TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  apply eq_of_mem; intro y
  rw [def6, TARSKI.def2]
  constructor
  · rintro ⟨h, _, hh, rfl⟩
    rcases (TARSKI.def2 f g h).mp hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨f, hf, (TARSKI.def2 f g f).mpr (Or.inl rfl), rfl⟩
    · exact ⟨g, hg, (TARSKI.def2 f g g).mpr (Or.inr rfl), rfl⟩

/-- `CARD_3:16` (`Th16`): `pi(X ∪ Y, x) = pi(X, x) ∪ pi(Y, x)`. -/
theorem th16 (X Y x : TarskiSet.{u}) : pi (X ∪ Y) x = pi X x ∪ pi Y x := by
  apply eq_of_mem; intro y
  rw [def6, XBOOLE_0.def3, def6, def6]
  constructor
  · rintro ⟨f, hf, hfu, rfl⟩
    rcases (XBOOLE_0.def3 X Y f).mp hfu with hfX | hfY
    · exact Or.inl ⟨f, hf, hfX, rfl⟩
    · exact Or.inr ⟨f, hf, hfY, rfl⟩
  · rintro (⟨f, hf, hfX, rfl⟩ | ⟨f, hf, hfY, rfl⟩)
    · exact ⟨f, hf, (XBOOLE_0.def3 X Y f).mpr (Or.inl hfX), rfl⟩
    · exact ⟨f, hf, (XBOOLE_0.def3 X Y f).mpr (Or.inr hfY), rfl⟩

/-- `CARD_3:17` (`Th17`): `pi(X ∩ Y, x) ⊆ pi(X, x) ∩ pi(Y, x)`. -/
theorem th17 (X Y x : TarskiSet.{u}) : pi (X ∩ Y) x ⊆ pi X x ∩ pi Y x := by
  intro y hy
  obtain ⟨f, hf, hfXY, rfl⟩ := (def6 _ x y).mp hy
  have ⟨hfX, hfY⟩ := (XBOOLE_0.def4 X Y f).mp hfXY
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨(def6 X x _).mpr ⟨f, hf, hfX, rfl⟩,
    (def6 Y x _).mpr ⟨f, hf, hfY, rfl⟩⟩

/-- `CARD_3:18` (`Th18`): `pi(X, x) \ pi(Y, x) ⊆ pi(X \ Y, x)`. -/
theorem th18 (X Y x : TarskiSet.{u}) : pi X x \ pi Y x ⊆ pi (X \ Y) x := by
  intro y hy
  have ⟨hyX, hnyY⟩ := (XBOOLE_0.def5 _ _ y).mp hy
  obtain ⟨f, hf, hfX, rfl⟩ := (def6 X x y).mp hyX
  have hnfY : f ∉ Y := fun hfY => hnyY ((def6 Y x _).mpr ⟨f, hf, hfY, rfl⟩)
  exact (def6 _ x _).mpr ⟨f, hf, (XBOOLE_0.def5 X Y f).mpr ⟨hfX, hnfY⟩, rfl⟩

/-- `CARD_3:19` (`Th19`): `pi(X, x) ∆ pi(Y, x) ⊆ pi(X ∆ Y, x)`. -/
theorem th19 (X Y x : TarskiSet.{u}) : pi X x ∆ pi Y x ⊆ pi (X ∆ Y) x := by
  rw [XBOOLE_0.def6, XBOOLE_0.def6, th16]
  exact XBOOLE_1.th13 (th18 X Y x) (th18 Y X x)

/-- `CARD_3:20` (`Th20`): `card pi(X, x) ⊆ card X`. -/
theorem th20 (X x : TarskiSet.{u}) : CARD_1.card (pi X x) ⊆ CARD_1.card X := by
  let S := CLASSES1.sep X (fun f => FUNCT_1.isFunction f)
  obtain ⟨h, hh, hdom, happ⟩ := FUNCT_1.sch_Lambda S (fun f => FUNCT_1.apply f x)
  have hrng : RELAT_1.rng h = pi X x := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hh.2, def6]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [hdom] at hf
      have hfS := (Classical.choose_spec (CLASSES1.sep_exists X _) f).mp hf
      exact ⟨f, hfS.2, hfS.1, happ f hf⟩
    · rintro ⟨f, hfun, hfX, rfl⟩
      have hfS : f ∈ S := (Classical.choose_spec (CLASSES1.sep_exists X _) f).mpr ⟨hfX, hfun⟩
      exact ⟨f, hdom.symm ▸ hfS, (happ f hfS).symm⟩
  have h1 : CARD_1.card (pi X x) ⊆ CARD_1.card S := by
    rw [← hrng, ← hdom]; exact card_rng_sub_dom hh
  have h2 : CARD_1.card S ⊆ CARD_1.card X :=
    CARD_1.th11 (fun f hf => ((Classical.choose_spec (CLASSES1.sep_exists X _) f).mp hf).1)
  exact XBOOLE_1.th1 h1 h2

/-! ## Disjoint union, `Sum`, `Product`, and König's theorem (`Th21`–`Th41`, `Def7`–`Def8`) -/

/-- `CARD_3:21` (`Th21`): elements of `Union (disjoin f)` are ordered pairs. -/
theorem th21 {f x : TarskiSet.{u}} (hx : x ∈ Union (disjoin f)) :
    ∃ y z, x = TARSKI.pair y z := by
  obtain ⟨S, hxS, hSrng⟩ := mem_union_iff.mp hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (disjoin_isFunction f).2).mp hSrng
  rw [(def3 f).1] at hi
  rw [(def3 f).2 i hi] at hxS
  obtain ⟨y, z, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ x).mp hxS
  exact ⟨y, z, rfl⟩

/-- `CARD_3:22` (`Th22`): characterization of `x ∈ Union (disjoin f)`. -/
theorem th22 {f x : TarskiSet.{u}} :
    x ∈ Union (disjoin f) ↔
      XTUPLE_0.fst x ∈ FUNCT_1.apply f (XTUPLE_0.snd x) ∧
      XTUPLE_0.snd x ∈ RELAT_1.dom f ∧
      x = TARSKI.pair (XTUPLE_0.fst x) (XTUPLE_0.snd x) := by
  constructor
  · intro hx
    obtain ⟨S, hxS, hSrng⟩ := mem_union_iff.mp hx
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (disjoin_isFunction f).2).mp hSrng
    rw [(def3 f).1] at hi
    rw [(def3 f).2 i hi] at hxS
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ x).mp hxS
    have hbi : b = i := (TARSKI.def1 i b).mp hb
    subst hbi
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨ha, hi, rfl⟩
  · rintro ⟨h1, h2, heq⟩
    rw [heq]
    refine mem_union_iff.mpr ⟨ZFMISC_1.product (FUNCT_1.apply f (XTUPLE_0.snd x))
      (TARSKI.singleton (XTUPLE_0.snd x)), ?_, ?_⟩
    · exact (ZFMISC_1.def2 _ _ _).mpr
        ⟨XTUPLE_0.fst x, XTUPLE_0.snd x, h1, (TARSKI.def1 _ _).mpr rfl, rfl⟩
    · rw [FUNCT_1.def3 (disjoin_isFunction f).2]
      exact ⟨XTUPLE_0.snd x, (def3 f).1.symm ▸ h2, ((def3 f).2 _ h2).symm⟩

/-- `CARD_3:23` (`Th23`): `f ⊆ g → disjoin f ⊆ disjoin g`. -/
theorem th23 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hfg : f ⊆ g) :
    disjoin f ⊆ disjoin g := by
  rw [GRFUNC_1.th2 (disjoin_isFunction f) (disjoin_isFunction g)]
  have hdom : RELAT_1.dom f ⊆ RELAT_1.dom g := (RELAT_1.th11 hfg).1
  refine ⟨(def3 f).1 ▸ (def3 g).1 ▸ hdom, fun x hx => ?_⟩
  rw [(def3 f).1] at hx
  rw [(def3 f).2 x hx, (def3 g).2 x (hdom x hx), ((GRFUNC_1.th2 hf hg).mp hfg).2 x hx]

/-- `CARD_3:24` (`Th24`): `f ⊆ g → Union f ⊆ Union g`. -/
theorem th24 {f g : TarskiSet.{u}} (hfg : f ⊆ g) : Union f ⊆ Union g :=
  ZFMISC_1.th77 ((fun h => (RELAT_1.th11 h).2) hfg)

/-- `CARD_3:25` (`Th25`): `Union (disjoin (Y --> X)) = [:X, Y:]`. -/
theorem th25 (X Y : TarskiSet.{u}) :
    Union (disjoin (FUNCOP_1.mapsTo Y X)) = ZFMISC_1.product X Y := by
  apply eq_of_mem; intro p
  rw [th22, FUNCOP_1.mapsTo_dom]
  constructor
  · rintro ⟨h1, h2, heq⟩
    rw [FUNCOP_1.th7 h2] at h1
    exact (ZFMISC_1.def2 X Y p).mpr ⟨XTUPLE_0.fst p, XTUPLE_0.snd p, h1, h2, heq⟩
  · intro hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X Y p).mp hp
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, FUNCOP_1.th7 hb]
    exact ⟨ha, hb, rfl⟩

/-- `CARD_3:26` (`Th26`): `product f = ∅ ↔ ∅ ∈ rng f`. -/
theorem th26 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    product f = (∅ : TarskiSet.{u}) ↔ (∅ : TarskiSet.{u}) ∈ RELAT_1.rng f := by
  constructor
  · intro h0
    refine Classical.byContradiction fun hne => ?_
    have hnon : ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply f x ≠ (∅ : TarskiSet.{u}) := by
      intro x hx hfx0
      apply hne
      rw [FUNCT_1.def3 hf.2]
      exact ⟨x, hx, hfx0.symm⟩
    obtain ⟨g, hg, happ⟩ := PBOOLE.sch_KuratowskiFunction (RELAT_1.dom f) (FUNCT_1.apply f) hnon
    have hgmem : g ∈ product f := (th9 hf hg.1).mpr ⟨hg.2, happ⟩
    exact (XBOOLE_0.empty_iff g).mp (h0 ▸ hgmem)
  · intro h0
    obtain ⟨x, hx, hfx0⟩ := (FUNCT_1.def3 hf.2).mp h0
    apply XBOOLE_0.empty_eq
    rintro ⟨g, hg⟩
    obtain ⟨g', _, _, _, hga⟩ := (def5 hf g).mp hg
    exact (XBOOLE_0.empty_iff _).mp (hfx0 ▸ hga x hx)

/-- `CARD_3:27` (`Th27`): monotonicity of `product`. -/
theorem th27 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom f = RELAT_1.dom g)
    (hsub : ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply f x ⊆ FUNCT_1.apply g x) :
    product f ⊆ product g := by
  intro x hx
  obtain ⟨h, hh, rfl, hhd, hha⟩ := (def5 hf x).mp hx
  exact (th9 hg hh).mpr ⟨hhd.trans hdom, fun y hy => hsub y (hdom.symm ▸ hy) _ (hha y (hdom.symm ▸ hy))⟩

/-- `CARD_3:28` (`Th28`): `card (F.x) = F.x` for a `Cardinal-Function`. -/
theorem th28 {F x : TarskiSet.{u}} (hF : isCardinalFunction F) (hx : x ∈ RELAT_1.dom F) :
    CARD_1.card (FUNCT_1.apply F x) = FUNCT_1.apply F x :=
  CARD_1.card_of_cardinal (hF.2 x hx)

/-- `CARD_3:29` (`Th29`): `card ((disjoin F).x) = F.x` for a `Cardinal-Function`. -/
theorem th29 {F x : TarskiSet.{u}} (hF : isCardinalFunction F) (hx : x ∈ RELAT_1.dom F) :
    CARD_1.card (FUNCT_1.apply (disjoin F) x) = FUNCT_1.apply F x := by
  rw [(def3 F).2 x hx]
  have heq : TARSKI.are_equipotent
      (ZFMISC_1.product (FUNCT_1.apply F x) (TARSKI.singleton x))
      (FUNCT_1.apply F x) := by
    rw [WELLORD2.are_equipotent_fun]
    obtain ⟨h, hh, hdom, happ⟩ :=
      FUNCT_1.sch_Lambda (ZFMISC_1.product (FUNCT_1.apply F x) (TARSKI.singleton x)) XTUPLE_0.fst
    refine ⟨h, hh, ?_, hdom, ?_⟩
    · rw [FUNCT_1.def4 h]
      intro p1 p2 hp1 hp2 heq
      rw [hdom] at hp1 hp2; rw [happ p1 hp1, happ p2 hp2] at heq
      obtain ⟨a1, b1, _, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ p1).mp hp1
      obtain ⟨a2, b2, _, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ p2).mp hp2
      rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair] at heq
      rw [heq, (TARSKI.def1 x b1).mp hb1, (TARSKI.def1 x b2).mp hb2]
    · apply eq_of_mem; intro a
      rw [FUNCT_1.def3 hh.2]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hdom] at hp; rw [happ p hp]
        obtain ⟨a1, _, ha1, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
        rw [XTUPLE_0.fst_pair]; exact ha1
      · intro ha
        have hp : TARSKI.pair a x ∈ ZFMISC_1.product (FUNCT_1.apply F x) (TARSKI.singleton x) :=
          (ZFMISC_1.def2 _ _ _).mpr ⟨a, x, ha, (TARSKI.def1 x x).mpr rfl, rfl⟩
        refine ⟨TARSKI.pair a x, hdom.symm ▸ hp, ?_⟩
        rw [happ _ hp, XTUPLE_0.fst_pair]
  exact ((CARD_1.th5 _ _).mp heq).trans (th28 hF hx)

/-- `CARD_3:def 7`: cardinal sum `Sum F = card (Union (disjoin F))`. -/
noncomputable def Sum (F : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_1.card (Union (disjoin F))

theorem Sum_isCardinal (F : TarskiSet.{u}) : CARD_1.isCardinal (Sum F) :=
  CARD_1.card_isCardinal _

/-- `CARD_3:def 8`: cardinal product `Product F = card (product F)`. -/
noncomputable def Product (F : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_1.card (product F)

theorem Product_isCardinal (F : TarskiSet.{u}) : CARD_1.isCardinal (Product F) :=
  CARD_1.card_isCardinal _

/-- `CARD_3:30` (`Th30`): monotonicity of `Sum`. -/
theorem th30 {F G : TarskiSet.{u}}
    (hdom : RELAT_1.dom F = RELAT_1.dom G)
    (hsub : ∀ x, x ∈ RELAT_1.dom F → FUNCT_1.apply F x ⊆ FUNCT_1.apply G x) :
    Sum F ⊆ Sum G := by
  apply CARD_1.th11
  intro p hp
  obtain ⟨h1, h2, heq⟩ := th22.mp hp
  exact th22.mpr ⟨hsub _ h2 _ h1, hdom ▸ h2, heq⟩

/-- `CARD_3:31` (`Th31`): `∅ ∈ rng F ↔ Product F = ∅`. -/
theorem th31 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    (∅ : TarskiSet.{u}) ∈ RELAT_1.rng F ↔ Product F = (∅ : TarskiSet.{u}) := by
  rw [← th26 hF]
  unfold Product
  exact ⟨fun h => h ▸ CARD_1.th27, fun h => CARD_1.th26 ((CARD_1.th5 _ _).mpr (h.trans CARD_1.th27.symm))⟩

/-- `CARD_3:32` (`Th32`): monotonicity of `Product`. -/
theorem th32 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hdom : RELAT_1.dom F = RELAT_1.dom G)
    (hsub : ∀ x, x ∈ RELAT_1.dom F → FUNCT_1.apply F x ⊆ FUNCT_1.apply G x) :
    Product F ⊆ Product G :=
  CARD_1.th11 (th27 hF hG hdom hsub)

/-- `CARD_3:33` (`Th33`): `F ⊆ G → Sum F ⊆ Sum G`. -/
theorem th33 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G) (hFG : F ⊆ G) :
    Sum F ⊆ Sum G :=
  CARD_1.th11 (th24 (th23 hF hG hFG))

/-- `CARD_3:34` (`Th34`): `F ⊆ G ∧ ∅ ∉ rng G → Product F ⊆ Product G`. -/
theorem th34 {F G : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hFG : F ⊆ G) (hne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng G) :
    Product F ⊆ Product G := by
  have hGne : product G ≠ (∅ : TarskiSet.{u}) := fun h => hne ((th26 hG).mp h)
  obtain ⟨g0, hg0⟩ := exists_mem_of_ne_empty hGne
  obtain ⟨g, hgf, _, hgdom, hga⟩ := (def5 hG g0).mp hg0
  have hdomsub : RELAT_1.dom F ⊆ RELAT_1.dom G := (RELAT_1.th11 hFG).1
  obtain ⟨H, hH, hdH, happH⟩ := FUNCT_1.sch_Lambda (product F) (fun f => FUNCT_4.override g f)
  have hinj : FUNCT_1.isOneToOne H := by
    rw [FUNCT_1.def4 H]
    intro f1 f2 hf1 hf2 heq
    rw [hdH] at hf1 hf2; rw [happH f1 hf1, happH f2 hf2] at heq
    obtain ⟨f1', hf1', rfl, hd1, _⟩ := (def5 hF f1).mp hf1
    obtain ⟨f2', hf2', rfl, hd2, _⟩ := (def5 hF f2).mp hf2
    have h1 := congrArg (fun k => RELAT_1.restrict k (RELAT_1.dom F)) heq
    rw [← hd1, FUNCT_4.th23 hf1', hd1, ← hd2, FUNCT_4.th23 hf2'] at h1
    exact h1
  have hrng : RELAT_1.rng H ⊆ product G := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := (FUNCT_1.def3 hH.2).mp hy
    rw [hdH] at hf; rw [happH f hf]
    obtain ⟨f', hf', hff, hfd, hfa⟩ := (def5 hF f).mp hf
    rw [hff, th9 hG (FUNCT_4.override_isFunction g f')]
    refine ⟨by rw [FUNCT_4.override_dom, hgdom, hfd]; exact XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th12 hdomsub, ?_⟩
    intro x hx
    rcases Classical.em (x ∈ RELAT_1.dom F) with hxF | hnxF
    · rw [FUNCT_4.th13 (hfd.symm ▸ hxF), ← ((GRFUNC_1.th2 hF hG).mp hFG).2 x hxF]
      exact hfa x hxF
    · rw [FUNCT_4.th11 (hfd.symm ▸ hnxF)]
      exact hga x hx
  have heq : TARSKI.are_equipotent (product F) (RELAT_1.rng H) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨H, hH, hinj, hdH, rfl⟩
  unfold Product
  rw [(CARD_1.th5 _ _).mp heq]
  exact CARD_1.th11 hrng

/-- `CARD_3:35` (`Th35`): `Sum (∅ --> K) = ∅`. -/
theorem th35 (K : TarskiSet.{u}) : Sum (FUNCOP_1.mapsTo (∅ : TarskiSet.{u}) K) = (∅ : TarskiSet.{u}) := by
  unfold Sum
  have h0 : FUNCOP_1.mapsTo (∅ : TarskiSet.{u}) K = (∅ : TarskiSet.{u}) :=
    RELAT_1.th41 (FUNCOP_1.mapsTo_isFunction _ _).1 (Or.inl (FUNCOP_1.th10 K).1)
  rw [h0, th3, def4, RELAT_1.th38.2, ZFMISC_1.th2, CARD_1.th27]

/-- `CARD_3:36` (`Th36`): `Product (∅ --> K) = 1`. -/
theorem th36 (K : TarskiSet.{u}) : Product (FUNCOP_1.mapsTo (∅ : TarskiSet.{u}) K) = CARD_1.num1 := by
  unfold Product
  have h0 : FUNCOP_1.mapsTo (∅ : TarskiSet.{u}) K = (∅ : TarskiSet.{u}) :=
    RELAT_1.th41 (FUNCOP_1.mapsTo_isFunction _ _).1 (Or.inl (FUNCOP_1.th10 K).1)
  rw [h0, th10, CARD_1.th30]

/-- `CARD_3:37` (`Th37`): `Sum (x .--> K) = K` for a cardinal `K`. -/
theorem th37 {x K : TarskiSet.{u}} (hK : CARD_1.isCardinal K) :
    Sum (FUNCOP_1.dotArrow x K) = K := by
  unfold Sum
  rw [th4, th8]
  have hxd : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x K) := by
    rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
  have h1 := th29 (F := FUNCOP_1.dotArrow x K)
    ⟨FUNCOP_1.mapsTo_isFunction _ _, fun z hz => by
      rw [dotArrow_dom] at hz; rw [dotArrow_apply hz]; exact hK⟩ hxd
  rwa [(def3 _).2 x hxd, dotArrow_apply ((TARSKI.def1 x x).mpr rfl)] at h1

/-- `CARD_3:38` (`Th38`): `Product (x .--> K) = K` for a cardinal `K`. -/
theorem th38 {x K : TarskiSet.{u}} (hK : CARD_1.isCardinal K) :
    Product (FUNCOP_1.dotArrow x K) = K := by
  unfold Product
  have heq : TARSKI.are_equipotent (product (FUNCOP_1.dotArrow x K)) K := by
    rw [WELLORD2.are_equipotent_fun]
    obtain ⟨h, hh, hdom, happ⟩ := FUNCT_1.sch_Lambda (product (FUNCOP_1.dotArrow x K))
      (fun g => FUNCT_1.apply g x)
    have hxdom : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x K) := by
      rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
    refine ⟨h, hh, ?_, hdom, ?_⟩
    · rw [FUNCT_1.def4 h]
      intro g1 g2 hg1 hg2 heq
      rw [hdom] at hg1 hg2; rw [happ g1 hg1, happ g2 hg2] at heq
      obtain ⟨g1', hg1', rfl, hd1, _⟩ := (def5 (FUNCOP_1.mapsTo_isFunction _ _) g1).mp hg1
      obtain ⟨g2', hg2', rfl, hd2, _⟩ := (def5 (FUNCOP_1.mapsTo_isFunction _ _) g2).mp hg2
      apply FUNCT_1.th2 hg1' hg2' (hd1.trans hd2.symm)
      intro z hz
      rw [hd1, FUNCOP_1.mapsTo_dom, TARSKI.def1] at hz
      rw [hz]; exact heq
    · apply eq_of_mem; intro y
      rw [FUNCT_1.def3 hh.2]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rw [hdom] at hg; rw [happ g hg]
        obtain ⟨g', _, rfl, _, hga⟩ := (def5 (FUNCOP_1.mapsTo_isFunction _ _) g).mp hg
        have := hga x hxdom
        rwa [FUNCOP_1.th7 ((TARSKI.def1 x x).mpr rfl)] at this
      · intro hy
        have hmem : FUNCOP_1.dotArrow x y ∈ product (FUNCOP_1.dotArrow x K) := by
          unfold FUNCOP_1.dotArrow
          rw [th9 (FUNCOP_1.mapsTo_isFunction _ _) (FUNCOP_1.mapsTo_isFunction _ _)]
          refine ⟨by rw [FUNCOP_1.mapsTo_dom, FUNCOP_1.mapsTo_dom], fun z hz => ?_⟩
          rw [FUNCOP_1.mapsTo_dom] at hz
          rw [FUNCOP_1.th7 hz, FUNCOP_1.th7 hz]; exact hy
        refine ⟨FUNCOP_1.dotArrow x y, hdom.symm ▸ hmem, ?_⟩
        rw [happ _ hmem, dotArrow_apply ((TARSKI.def1 x x).mpr rfl)]
  exact ((CARD_1.th5 _ _).mp heq).trans (CARD_1.card_of_cardinal hK)

/-- `CARD_3:39` (`Th39`): `card (Union f) ⊆ Sum (Card f)`. -/
theorem th39 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_1.card (Union f) ⊆ Sum (Card f) := by
  -- For each x ∈ dom f, pick a bijection h_x : card(f.x) → f.x
  have hbij : ∀ x, x ∈ RELAT_1.dom f →
      ∃ h, FUNCT_1.isFunction h ∧ RELAT_1.dom h = CARD_1.card (FUNCT_1.apply f x) ∧
        RELAT_1.rng h = FUNCT_1.apply f x := by
    intro x _
    obtain ⟨h, hh, _, hd, hr⟩ :=
      (WELLORD2.are_equipotent_fun _ _).mp
        (WELLORD2.are_equipotent_symm (CARD_1.def2 (FUNCT_1.apply f x)))
    exact ⟨h, hh, hd, hr⟩
  obtain ⟨W, _hW, _hdW, hWprop⟩ := CLASSES1.sch_NonUniqFuncEx (RELAT_1.dom f)
    (fun x h => FUNCT_1.isFunction h ∧ RELAT_1.dom h = CARD_1.card (FUNCT_1.apply f x) ∧
      RELAT_1.rng h = FUNCT_1.apply f x) hbij
  obtain ⟨F, hF, hdF, happF⟩ := FUNCT_1.sch_Lambda (Union (disjoin (Card f)))
    (fun p => FUNCT_1.apply (FUNCT_1.apply W (XTUPLE_0.snd p)) (XTUPLE_0.fst p))
  have hrng : Union f ⊆ RELAT_1.rng F := by
    intro y hy
    obtain ⟨S, hyS, hSrng⟩ := mem_union_iff.mp hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hSrng
    obtain ⟨hWx, hdWx, hrWx⟩ := hWprop x hx
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hWx.2).mp (hrWx.symm ▸ hyS)
    have hp : TARSKI.pair a x ∈ Union (disjoin (Card f)) := by
      rw [th22, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, (def2 f).1, (def2 f).2 x hx]
      exact ⟨hdWx ▸ ha, hx, rfl⟩
    rw [FUNCT_1.def3 hF.2]
    refine ⟨TARSKI.pair a x, hdF.symm ▸ hp, ?_⟩
    rw [happF _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have h1 : CARD_1.card (RELAT_1.rng F) ⊆ Sum (Card f) := by
    unfold Sum; rw [← hdF]; exact card_rng_sub_dom hF
  exact XBOOLE_1.th1 (CARD_1.th11 hrng) h1

/-- `CARD_3:40` (`Th40`): `card (Union F) ⊆ Sum F` for a `Cardinal-Function`. -/
theorem th40 {F : TarskiSet.{u}} (hF : isCardinalFunction F) :
    CARD_1.card (Union F) ⊆ Sum F := by
  have h := th39 hF.1
  rwa [th1 hF] at h

/-- `CARD_3:41` (`Th41`, König's theorem):
if `dom F = dom G` and `∀ x ∈ dom F, F.x ∈ G.x`, then `Sum F ∈ Product G`. -/
theorem th41 {F G : TarskiSet.{u}}
    (hF : isCardinalFunction F) (hG : isCardinalFunction G)
    (hdom : RELAT_1.dom F = RELAT_1.dom G)
    (hlt : ∀ x, x ∈ RELAT_1.dom F → FUNCT_1.apply F x ∈ FUNCT_1.apply G x) :
    Sum F ∈ Product G := by
  refine Classical.byContradiction fun hnot => ?_
  have hle : Product G ⊆ Sum F := by
    rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal (Sum_isCardinal F))
        (CARD_1.cardinal_isOrdinal (Product_isCardinal G)) with h | heq | h
    · exact (hnot h).elim
    · exact heq ▸ TARSKI.subset_refl _
    · exact (CARD_1.cardinal_isOrdinal (Sum_isCardinal F)).1 _ h
  -- Product G ≠ ∅ because ∀ x ∈ dom G, G.x ≠ ∅ (F.x ∈ G.x)
  have hGne : product G ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    obtain ⟨x, hx, hGx0⟩ := (FUNCT_1.def3 hG.1.2).mp ((th26 hG.1).mp h0)
    exact (XBOOLE_0.empty_iff _).mp (hGx0 ▸ hlt x (hdom.symm ▸ hx))
  -- Since card (product G) ⊆ card (Union (disjoin F)), there is a surjection
  -- S : Union (disjoin F) → product G
  have hsurj : ∃ S, FUNCT_1.isFunction S ∧ RELAT_1.dom S = Union (disjoin F) ∧
      product G ⊆ RELAT_1.rng S := by
    have hPne : Product G ≠ (∅ : TarskiSet.{u}) := fun h => hGne ((th26 hG.1).mpr ((th31 hG.1).mpr h))
    -- Bijection b1 : Union (disjoin F) → Sum F, and b2 : Product G → product G
    obtain ⟨b1, hb1, _, hdb1, hrb1⟩ :=
      (WELLORD2.are_equipotent_fun _ _).mp (CARD_1.def2 (Union (disjoin F)))
    obtain ⟨b2, hb2, _, hdb2, hrb2⟩ :=
      (WELLORD2.are_equipotent_fun _ _).mp
        (WELLORD2.are_equipotent_symm (CARD_1.def2 (product G)))
    obtain ⟨g0, hg0⟩ := exists_mem_of_ne_empty hGne
    obtain ⟨S, hS, hdS, happS⟩ := FUNCT_1.sch_Lambda (Union (disjoin F))
      (fun p => if FUNCT_1.apply b1 p ∈ Product G then FUNCT_1.apply b2 (FUNCT_1.apply b1 p) else g0)
    refine ⟨S, hS, hdS, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hb2.2).mp (hrb2.symm ▸ hy)
    rw [hdb2] at ha
    have haS : a ∈ Sum F := hle a ha
    have haS' : a ∈ RELAT_1.rng b1 := by rw [hrb1]; exact haS
    obtain ⟨p, hp, hap⟩ := (FUNCT_1.def3 hb1.2).mp haS'
    rw [hdb1] at hp
    rw [FUNCT_1.def3 hS.2]
    refine ⟨p, hdS.symm ▸ hp, ?_⟩
    rw [happS p hp, ← hap]
    have haP : a ∈ Product G := ha
    rw [ite_eq_left haP]
  obtain ⟨S, hS, hdS, hrS⟩ := hsurj
  -- Diagonalization: for each x ∈ dom F, pi(S.:([:F.x, {x}:]), x) has card ≤ F.x < G.x
  have hdiag : ∀ x, x ∈ RELAT_1.dom F →
      ∃ y, y ∈ FUNCT_1.apply G x ∧
        y ∉ pi (RELAT_1.image S (ZFMISC_1.product (FUNCT_1.apply F x) (TARSKI.singleton x))) x := by
    intro x hx
    let D := ZFMISC_1.product (FUNCT_1.apply F x) (TARSKI.singleton x)
    let Im := RELAT_1.image S D
    have h1 : CARD_1.card (pi Im x) ⊆ CARD_1.card Im := th20 Im x
    have h2 : CARD_1.card Im ⊆ CARD_1.card D := by
      have him : Im = RELAT_1.rng (RELAT_1.restrict S D) := RELAT_1.th115.symm
      rw [him]
      have hsub : RELAT_1.dom (RELAT_1.restrict S D) ⊆ D := by
        rw [RELAT_1.th61]; exact fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2
      exact XBOOLE_1.th1 (card_rng_sub_dom (FUNCT_1.restrict_isFunction hS)) (CARD_1.th11 hsub)
    have h3 : CARD_1.card D = FUNCT_1.apply F x := by
      have h3' : D = FUNCT_1.apply (disjoin F) x := ((def3 F).2 x hx).symm
      rw [h3']; exact th29 hF hx
    have hleF : CARD_1.card (pi Im x) ⊆ FUNCT_1.apply F x :=
      h3 ▸ XBOOLE_1.th1 h1 h2
    have hltG : CARD_1.card (pi Im x) ∈ FUNCT_1.apply G x := by
      have hc1 := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal (pi Im x))
      have hcF := CARD_1.cardinal_isOrdinal (hF.2 x hx)
      have hcG := CARD_1.cardinal_isOrdinal (hG.2 x (hdom ▸ hx))
      rcases Classical.em (CARD_1.card (pi Im x) = FUNCT_1.apply F x) with heq | hne
      · exact heq ▸ hlt x hx
      · exact ORDINAL1.th10 hcG.1 (ORDINAL1.th11 hc1.1 hcF ⟨hleF, hne⟩) (hlt x hx)
    refine Classical.byContradiction fun hall => ?_
    have hsubG : FUNCT_1.apply G x ⊆ pi Im x := fun y hy =>
      Classical.byContradiction fun hny => hall ⟨y, hy, hny⟩
    have hcG : FUNCT_1.apply G x ⊆ CARD_1.card (pi Im x) := by
      rw [← th28 hG (hdom ▸ hx)]; exact CARD_1.th11 hsubG
    exact ORDINAL1.not_mem_self _ (hcG _ hltG)
  obtain ⟨g, hg, hgd, hga⟩ := CLASSES1.sch_NonUniqFuncEx (RELAT_1.dom F)
    (fun x y => y ∈ FUNCT_1.apply G x ∧
      y ∉ pi (RELAT_1.image S (ZFMISC_1.product (FUNCT_1.apply F x) (TARSKI.singleton x))) x)
    hdiag
  have hgprod : g ∈ product G :=
    (th9 hG.1 hg).mpr ⟨hgd.trans hdom, fun x hx => (hga x (hdom.symm ▸ hx)).1⟩
  obtain ⟨p, hp, hSp⟩ := (FUNCT_1.def3 hS.2).mp (hrS g hgprod)
  rw [hdS] at hp
  obtain ⟨h1, h2, heq⟩ := th22.mp hp
  have hpD : p ∈ ZFMISC_1.product (FUNCT_1.apply F (XTUPLE_0.snd p))
      (TARSKI.singleton (XTUPLE_0.snd p)) :=
    (ZFMISC_1.def2 _ _ p).mpr ⟨XTUPLE_0.fst p, XTUPLE_0.snd p, h1, (TARSKI.def1 _ _).mpr rfl, heq⟩
  have hgIm : g ∈ RELAT_1.image S (ZFMISC_1.product (FUNCT_1.apply F (XTUPLE_0.snd p))
      (TARSKI.singleton (XTUPLE_0.snd p))) := by
    rw [FUNCT_1.def6 hS.2]
    exact ⟨p, hdS.symm ▸ hp, hpD, hSp⟩
  exact (hga (XTUPLE_0.snd p) h2).2 ((def6 _ _ _).mpr ⟨g, hg, hgIm, rfl⟩)

/-! ## `FuncSeparation`, finite/chain lemmas, and `sproduct` (`Th42`–`Th71`, `Def9`) -/

/-- `CARD_3:sch 2` (`FuncSeparation`). -/
theorem sch_FuncSeparation (X : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = X ∧
      ∀ x, x ∈ X → ∀ y, y ∈ FUNCT_1.apply f x ↔ y ∈ F x ∧ P x y := by
  let G : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    Classical.choose (XBOOLE_0.sch_separation (F x) (P x))
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda X G
  refine ⟨f, hf, hdom, fun x hx y => ?_⟩
  rw [happ x hx]
  exact Classical.choose_spec (XBOOLE_0.sch_separation (F x) (P x)) y

/-- `CARD_3:Lm1`: `x ∈ field R → ∃ y, [x, y] ∈ R ∨ [y, x] ∈ R`. -/
theorem lm1 {R x : TarskiSet.{u}} (hx : x ∈ RELAT_1.field R) :
    ∃ y, TARSKI.pair x y ∈ R ∨ TARSKI.pair y x ∈ R := by
  rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
  · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff R x).mp hd; exact ⟨y, Or.inl hy⟩
  · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff R x).mp hr; exact ⟨y, Or.inr hy⟩

/-- `CARD_3:42` (`Th42`): `X is finite → card X ∈ card omega`. -/
theorem th42 {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    CARD_1.card X ∈ CARD_1.card ORDINAL1.omega := by
  rw [CARD_1.th47]
  obtain ⟨f, hf, hrng, hnat⟩ := hX
  have hle : CARD_1.card X ⊆ CARD_1.card (RELAT_1.dom f) := hrng ▸ card_rng_sub_dom hf
  have hdom_in : CARD_1.card (RELAT_1.dom f) ∈ ORDINAL1.omega := by
    have hord : ORDINAL1.isOrdinal (RELAT_1.dom f) := ORDINAL1.th13 ORDINAL1.def11.1 hnat
    have hle0 : CARD_1.card (RELAT_1.dom f) ⊆ RELAT_1.dom f := CARD_1.th8 hord
    rcases Classical.em (CARD_1.card (RELAT_1.dom f) = RELAT_1.dom f) with heq | hne
    · rw [heq]; exact hnat
    · exact ORDINAL1.th10 ORDINAL1.def11.1.1
        (ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)).1
          hord ⟨hle0, hne⟩) hnat
  rcases Classical.em (CARD_1.card X = CARD_1.card (RELAT_1.dom f)) with heq | hne
  · exact heq ▸ hdom_in
  · exact ORDINAL1.th10 ORDINAL1.def11.1.1
      (ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)).1
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) ⟨hle, hne⟩) hdom_in

/-- `CARD_3:43` (`Th43`): `card A ∈ card B → A ∈ B` for ordinals `A, B`. -/
theorem th43 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (h : CARD_1.card A ∈ CARD_1.card B) : A ∈ B := by
  rcases ORDINAL1.th14 hA hB with hab | rfl | hba
  · exact hab
  · exact (ORDINAL1.not_mem_self _ h).elim
  · have hle : CARD_1.card B ⊆ CARD_1.card A := CARD_1.th11 (hA.1 B hba)
    exact (ORDINAL1.not_mem_self _ (hle _ h)).elim

/-- `CARD_3:44` (`Th44`): `card A ∈ M → A ∈ M` for ordinal `A`, cardinal `M`. -/
theorem th44 {A M : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hM : CARD_1.isCardinal M)
    (h : CARD_1.card A ∈ M) : A ∈ M :=
  th43 hA (CARD_1.cardinal_isOrdinal hM) ((CARD_1.card_of_cardinal hM).symm ▸ h)

/-- `CARD_3:45` (`Th45`): every `⊆`-chain has a cofinal well-ordered subchain. -/
theorem th45 {X : TarskiSet.{u}} (hX : ORDINAL1.isCLinear X) :
    ∃ Y, Y ⊆ X ∧ TARSKI.union Y = TARSKI.union X ∧
      ∀ Z, Z ⊆ Y → Z ≠ (∅ : TarskiSet.{u}) →
        ∃ Z1, Z1 ∈ Z ∧ ∀ Z2, Z2 ∈ Z → Z1 ⊆ Z2 := by
  -- Well-order X via WELLORD2.th17, then keep only strict-maximum elements!
  obtain ⟨R, hRwo⟩ := WELLORD2.th17 X
  let Y := CLASSES1.sep X (fun Z => ∀ W, W ∈ X → W ≠ Z → TARSKI.pair W Z ∈ R → W ⊂ Z)
  have hYX : Y ⊆ X := fun Z hZ => ((Classical.choose_spec (CLASSES1.sep_exists X _) Z).mp hZ).1
  refine ⟨Y, hYX, ?_, ?_⟩
  · apply def10_mp (ZFMISC_1.th77 hYX)
    intro x hx
    obtain ⟨Z0, hxZ0, hZ0X⟩ := mem_union_iff.mp hx
    let S := CLASSES1.sep X (fun Z => x ∈ Z)
    have hSX : S ⊆ X := fun Z hZ => ((Classical.choose_spec (CLASSES1.sep_exists X _) Z).mp hZ).1
    have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h =>
      (XBOOLE_0.empty_iff Z0).mp (h ▸ (Classical.choose_spec (CLASSES1.sep_exists X _) Z0).mpr ⟨hZ0X, hxZ0⟩)
    obtain ⟨Z, hZS, hZmin⟩ := WELLORD1.th5 hRwo hSX hSne
    have ⟨hZX, hxZ⟩ := (Classical.choose_spec (CLASSES1.sep_exists X _) Z).mp hZS
    have hZY : Z ∈ Y := by
      refine (Classical.choose_spec (CLASSES1.sep_exists X _) Z).mpr ⟨hZX, fun W hWX hWZ hWR => ?_⟩
      have hWnx : x ∉ W := by
        intro hxW
        have hWS : W ∈ S := (Classical.choose_spec (CLASSES1.sep_exists X _) W).mpr ⟨hWX, hxW⟩
        exact hWZ (hRwo.2.2.1 W Z hWX hZX hWR (hZmin W hWS))
      rcases hX W Z hWX hZX with hsub | hsub
      · exact ⟨hsub, hWZ⟩
      · exact (hWnx (hsub x hxZ)).elim
    exact mem_union_iff.mpr ⟨Z, hxZ, hZY⟩
  · intro Z hZY hZne
    obtain ⟨Z1, hZ1Z, hZ1min⟩ := WELLORD1.th5 hRwo (XBOOLE_1.th1 hZY hYX) hZne
    refine ⟨Z1, hZ1Z, fun Z2 hZ2Z => ?_⟩
    rcases Classical.em (Z1 = Z2) with rfl | hne
    · exact TARSKI.subset_refl _
    · have hZ2Y := (Classical.choose_spec (CLASSES1.sep_exists X _) Z2).mp (hZY Z2 hZ2Z)
      exact (hZ2Y.2 Z1 (hYX Z1 (hZY Z1 hZ1Z)) hne (hZ1min Z2 hZ2Z)).1

/-- `CARD_3:46` (`Th46`): union of a `⊆`-chain of sets of card `< M` has card `≤ M`. -/
theorem th46 {X M : TarskiSet.{u}} (hM : CARD_1.isCardinal M)
    (hcard : ∀ Z, Z ∈ X → CARD_1.card Z ∈ M) (hlin : ORDINAL1.isCLinear X) :
    CARD_1.card (TARSKI.union X) ⊆ M := by
  obtain ⟨Y, hYX, hUeq, hmin⟩ := th45 hlin
  rw [← hUeq]
  rcases Classical.em (Y = (∅ : TarskiSet.{u})) with rfl | hYne
  · rw [ZFMISC_1.th2, CARD_1.th27]; exact XBOOLE_1.th2
  · have hwoZ : ∀ Z, Z ∈ Y → ∃ R, WELLORD1.wellOrders R Z := fun Z _ => WELLORD2.th17 Z
    obtain ⟨RW, _hRW, _hdRW, hRWp⟩ := CLASSES1.sch_NonUniqFuncEx Y
      (fun Z R => WELLORD1.wellOrders R Z) hwoZ
    let leastZ : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      if hx : x ∈ TARSKI.union Y then
        Classical.choose (hmin (CLASSES1.sep Y (fun Z => x ∈ Z))
          (fun Z hZ => ((Classical.choose_spec (CLASSES1.sep_exists Y _) Z).mp hZ).1)
          (fun h0 => by
            obtain ⟨Z, hxZ, hZY⟩ := mem_union_iff.mp hx
            exact (XBOOLE_0.empty_iff Z).mp
              (h0 ▸ (Classical.choose_spec (CLASSES1.sep_exists Y _) Z).mpr ⟨hZY, hxZ⟩)))
      else (∅ : TarskiSet.{u})
    have hleast : ∀ x, x ∈ TARSKI.union Y →
        leastZ x ∈ Y ∧ x ∈ leastZ x ∧ ∀ Z, Z ∈ Y → x ∈ Z → leastZ x ⊆ Z := by
      intro x hx
      simp only [leastZ, dite_eq_left hx]
      have hspec := Classical.choose_spec (hmin (CLASSES1.sep Y (fun Z => x ∈ Z))
        (fun Z hZ => ((Classical.choose_spec (CLASSES1.sep_exists Y _) Z).mp hZ).1)
        (fun h0 => by
          obtain ⟨Z, hxZ, hZY⟩ := mem_union_iff.mp hx
          exact (XBOOLE_0.empty_iff Z).mp
            (h0 ▸ (Classical.choose_spec (CLASSES1.sep_exists Y _) Z).mpr ⟨hZY, hxZ⟩)))
      have h1 := (Classical.choose_spec (CLASSES1.sep_exists Y _) _).mp hspec.1
      exact ⟨h1.1, h1.2, fun Z hZY hxZ =>
        hspec.2 Z ((Classical.choose_spec (CLASSES1.sep_exists Y _) Z).mpr ⟨hZY, hxZ⟩)⟩
    obtain ⟨RU, hRUrel, hRUchar⟩ := RELAT_1.sch_RelExistence (TARSKI.union Y) (TARSKI.union Y)
      (fun x y => leastZ x ⊂ leastZ y ∨
        (leastZ x = leastZ y ∧ TARSKI.pair x y ∈ FUNCT_1.apply RW (leastZ x)))
    have hRUfield : RELAT_1.field RU = TARSKI.union Y := by
      apply eq_of_mem; intro x; constructor
      · intro hx
        obtain ⟨y, hp | hp⟩ := lm1 hx
        · exact ((hRUchar x y).mp hp).1
        · exact ((hRUchar y x).mp hp).2.1
      · intro hx
        have ⟨hZ, hxZ, _⟩ := hleast x hx
        have hRwo := hRWp _ hZ
        have hxx : TARSKI.pair x x ∈ RU := (hRUchar x x).mpr
          ⟨hx, hx, Or.inr ⟨rfl, hRwo.1 x hxZ⟩⟩
        exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((RELAT_1.dom_iff RU x).mpr ⟨x, hxx⟩))
    have hRUwo : WELLORD1.isWellOrdering RU := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rw [hRUfield] at hx
        have ⟨hZ, hxZ, _⟩ := hleast x hx
        exact (hRUchar x x).mpr ⟨hx, hx, Or.inr ⟨rfl, (hRWp _ hZ).1 x hxZ⟩⟩
      · intro a b c _ _ _ hab hbc
        have ⟨ha, hb, h1⟩ := (hRUchar a b).mp hab
        have ⟨_, hc, h2⟩ := (hRUchar b c).mp hbc
        refine (hRUchar a c).mpr ⟨ha, hc, ?_⟩
        rcases h1 with h1 | ⟨heq1, hr1⟩
        · rcases h2 with h2 | ⟨heq2, _⟩
          · exact Or.inl ⟨XBOOLE_1.th1 h1.1 h2.1, fun heq => h1.2 (def10_mp h1.1 (heq ▸ h2.1))⟩
          · exact Or.inl (heq2 ▸ h1)
        · rcases h2 with h2 | ⟨heq2, hr2⟩
          · exact Or.inl (heq1 ▸ h2)
          · have ⟨hZ, haZ, _⟩ := hleast a ha
            have ⟨_, hbZ, _⟩ := hleast b hb
            have ⟨_, hcZ, _⟩ := hleast c hc
            exact Or.inr ⟨heq1.trans heq2,
              (hRWp _ hZ).2.1 a b c haZ (heq1 ▸ hbZ) (heq1.trans heq2 ▸ hcZ) hr1 (heq1 ▸ hr2)⟩
      · intro a b _ _ hab hba
        have ⟨ha, hb, h1⟩ := (hRUchar a b).mp hab
        have ⟨_, _, h2⟩ := (hRUchar b a).mp hba
        rcases h1 with h1 | ⟨heq1, hr1⟩
        · rcases h2 with h2 | ⟨heq2, _⟩
          · exact (h1.2 (def10_mp h1.1 h2.1)).elim
          · exact (h1.2 heq2.symm).elim
        · rcases h2 with h2 | ⟨_, hr2⟩
          · exact (h2.2 heq1.symm).elim
          · have ⟨hZ, haZ, _⟩ := hleast a ha
            have ⟨_, hbZ, _⟩ := hleast b hb
            exact (hRWp _ hZ).2.2.1 a b haZ (heq1 ▸ hbZ) hr1 (heq1 ▸ hr2)
      · intro a b ha hb hab
        rw [hRUfield] at ha hb
        have ⟨hZa, haZ, _⟩ := hleast a ha
        have ⟨hZb, hbZ, _⟩ := hleast b hb
        rcases Classical.em (leastZ a = leastZ b) with heq | hne
        · rcases (hRWp _ hZa).2.2.2.1 a b haZ (heq ▸ hbZ) hab with h | h
          · exact Or.inl ((hRUchar a b).mpr ⟨ha, hb, Or.inr ⟨heq, h⟩⟩)
          · exact Or.inr ((hRUchar b a).mpr ⟨hb, ha, Or.inr ⟨heq.symm, heq ▸ h⟩⟩)
        · rcases hlin _ _ (hYX _ hZa) (hYX _ hZb) with hsub | hsub
          · exact Or.inl ((hRUchar a b).mpr ⟨ha, hb, Or.inl ⟨hsub, hne⟩⟩)
          · exact Or.inr ((hRUchar b a).mpr ⟨hb, ha, Or.inl ⟨hsub, fun h => hne h.symm⟩⟩)
      · intro S hSf hSne
        rw [hRUfield] at hSf
        let ZS := CLASSES1.sep Y (fun Z => ∃ x, x ∈ S ∧ leastZ x = Z)
        have hZSY : ZS ⊆ Y := fun Z hZ => ((Classical.choose_spec (CLASSES1.sep_exists Y _) Z).mp hZ).1
        have hZSne : ZS ≠ (∅ : TarskiSet.{u}) := by
          obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hSne
          intro h0
          exact (XBOOLE_0.empty_iff (leastZ x)).mp
            (h0 ▸ (Classical.choose_spec (CLASSES1.sep_exists Y _) _).mpr
              ⟨(hleast x (hSf x hx)).1, x, hx, rfl⟩)
        obtain ⟨Z0, hZ0ZS, hZ0m⟩ := hmin ZS hZSY hZSne
        have ⟨hZ0Y, x0, hx0S, hx0Z0⟩ := (Classical.choose_spec (CLASSES1.sep_exists Y _) Z0).mp hZ0ZS
        let S0 := CLASSES1.sep S (fun x => leastZ x = Z0)
        have hRwo := hRWp Z0 hZ0Y
        have hS0f : S0 ⊆ Z0 := fun x hx => by
          have ⟨hxS, hxeq⟩ := (Classical.choose_spec (CLASSES1.sep_exists S _) x).mp hx
          exact hxeq ▸ (hleast x (hSf x hxS)).2.1
        have hS0ne : S0 ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          (XBOOLE_0.empty_iff x0).mp
            (h0 ▸ (Classical.choose_spec (CLASSES1.sep_exists S _) x0).mpr ⟨hx0S, hx0Z0⟩)
        obtain ⟨m, hmS0, hmmin⟩ := WELLORD1.th5 hRwo hS0f hS0ne
        have ⟨hmS, hmeq⟩ := (Classical.choose_spec (CLASSES1.sep_exists S _) m).mp hmS0
        refine ⟨m, hmS, ?_⟩
        apply XBOOLE_0.empty_eq; rintro ⟨b, hb⟩
        have ⟨hbseg, hbS⟩ := (XBOOLE_0.def4 _ _ b).mp hb
        have ⟨hbnm, hbm⟩ := (WELLORD1.th1 RU m b).mp hbseg
        have ⟨_, _, hcase⟩ := (hRUchar b m).mp hbm
        rcases hcase with hlt | ⟨heq, hrbm⟩
        · have hbZS : leastZ b ∈ ZS :=
            (Classical.choose_spec (CLASSES1.sep_exists Y _) _).mpr
              ⟨(hleast b (hSf b hbS)).1, b, hbS, rfl⟩
          exact hlt.2 (def10_mp hlt.1 (hmeq.symm ▸ hZ0m (leastZ b) hbZS))
        · have hbS0 : b ∈ S0 := (Classical.choose_spec (CLASSES1.sep_exists S _) b).mpr ⟨hbS, heq.trans hmeq⟩
          have hmb : TARSKI.pair m b ∈ FUNCT_1.apply RW Z0 := hmmin b hbS0
          exact hbnm (hRwo.2.2.1 b m (hS0f b hbS0) (hS0f m hmS0) (heq.trans hmeq ▸ hrbm) hmb)
    let A := WELLORD2.order_type_of hRUwo
    have hAord : ORDINAL1.isOrdinal A := WELLORD2.order_type_of_ordinal hRUwo
    have hAsubM : A ⊆ M := by
      refine Classical.byContradiction fun hnot => ?_
      have hMinA : M ∈ A := by
        rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal hM) hAord with h | heq | h
        · exact h
        · exact (hnot (heq ▸ TARSKI.subset_refl M)).elim
        · exact (hnot ((CARD_1.cardinal_isOrdinal hM).1 A h)).elim
      obtain ⟨F, hFiso⟩ := WELLORD2.def2 hRUwo
      have hFbij : FUNCT_1.isFunction F ∧ FUNCT_1.isOneToOne F ∧
          RELAT_1.dom F = TARSKI.union Y ∧ RELAT_1.rng F = A := by
        rw [← hRUfield, ← (WELLORD2.def1 A).1]
        exact ⟨hFiso.1, hFiso.2.2.2.1, hFiso.2.1, hFiso.2.2.1⟩
      obtain ⟨a, ha, hFa⟩ := (FUNCT_1.def3 hFbij.1.2).mp (hFbij.2.2.2.symm ▸ hMinA)
      rw [hFbij.2.2.1] at ha
      have himsub : RELAT_1.invimage F M ⊆ leastZ a := by
        intro b hb
        have ⟨hbdom, hFbM⟩ := (FUNCT_1.def7 hFbij.1.2).mp hb
        rw [hFbij.2.2.1] at hbdom
        have hrel : TARSKI.pair (FUNCT_1.apply F b) (FUNCT_1.apply F a) ∈ WELLORD2.RelIncl A := by
          rw [← hFa]
          exact (WELLORD2.RelIncl_char A _ _).mpr
            ⟨ORDINAL1.th10 hAord.1 hFbM hMinA, hMinA, (CARD_1.cardinal_isOrdinal hM).1 _ hFbM⟩
        have hba : TARSKI.pair b a ∈ RU :=
          (hFiso.2.2.2.2 b a).mpr ⟨hRUfield.symm ▸ hbdom, hRUfield.symm ▸ ha, hrel⟩
        have hle : leastZ b ⊆ leastZ a := by
          rcases ((hRUchar b a).mp hba).2.2 with h | ⟨heq, _⟩
          · exact h.1
          · exact heq ▸ TARSKI.subset_refl _
        exact hle b (hleast b hbdom).2.1
      have hMsub : M ⊆ RELAT_1.rng (RELAT_1.restrict F (RELAT_1.invimage F M)) := by
        intro m hm
        have hmA : m ∈ A := ORDINAL1.th10 hAord.1 hm hMinA
        obtain ⟨b, hb, rfl⟩ := (FUNCT_1.def3 hFbij.1.2).mp (hFbij.2.2.2.symm ▸ hmA)
        have hbP : b ∈ RELAT_1.invimage F M := (FUNCT_1.def7 hFbij.1.2).mpr ⟨hb, hm⟩
        rw [FUNCT_1.def3 (FUNCT_1.restrict_isFunction hFbij.1).2]
        exact ⟨b, (RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ b).mpr ⟨hb, hbP⟩),
          (FUNCT_1.th49 hFbij.1.2 hbP).symm⟩
      have hc1 : M ⊆ CARD_1.card (RELAT_1.invimage F M) := by
        have hdomr : RELAT_1.dom (RELAT_1.restrict F (RELAT_1.invimage F M)) ⊆ RELAT_1.invimage F M := by
          rw [RELAT_1.th61]; exact fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2
        have h1 : CARD_1.card M ⊆ CARD_1.card (RELAT_1.invimage F M) :=
          XBOOLE_1.th1 (CARD_1.th11 hMsub)
            (XBOOLE_1.th1 (card_rng_sub_dom (FUNCT_1.restrict_isFunction hFbij.1)) (CARD_1.th11 hdomr))
        rwa [CARD_1.card_of_cardinal hM] at h1
      have hc2 : CARD_1.card (RELAT_1.invimage F M) ⊆ CARD_1.card (leastZ a) := CARD_1.th11 himsub
      have hlt : CARD_1.card (leastZ a) ∈ M := hcard _ (hYX _ (hleast a ha).1)
      exact ORDINAL1.not_mem_self _ (XBOOLE_1.th1 hc1 hc2 _ hlt)
    have heqU : CARD_1.card (TARSKI.union Y) = CARD_1.card A := by
      rw [← hRUfield]; exact (CARD_1.th5 _ _).mp (CARD_1.th6 hRUwo)
    rw [heqU]
    exact XBOOLE_1.th1 (CARD_1.th8 hAord) hAsubM

/-- Registration: `product f` is functional. -/
theorem product_isFunctional {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunctional (product f) := fun x hx => by
  obtain ⟨g, hg, rfl, _, _⟩ := (def5 hf x).mp hx; exact hg

/-- Registration: for non-empty `f`, `product f ≠ ∅`. -/
theorem product_nonempty {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hne : RELAT_1.isEmptyYielding f) : product f ≠ (∅ : TarskiSet.{u}) :=
  fun h => hne ((th26 hf).mp h)

/-- `CARD_3:47` (`Th47`): `a ≠ b → product ((a, b) --> ({c}, {d})) = {(a, b) --> (c, d)}`. -/
theorem th47 {a b c d : TarskiSet.{u}} (hab : a ≠ b) :
    product (FUNCT_4.pairMapsTo a b (TARSKI.singleton c) (TARSKI.singleton d)) =
      TARSKI.singleton (FUNCT_4.pairMapsTo a b c d) := by
  let f := FUNCT_4.pairMapsTo a b (TARSKI.singleton c) (TARSKI.singleton d)
  let g0 := FUNCT_4.pairMapsTo a b c d
  have hf : FUNCT_1.isFunction f := FUNCT_4.pairMapsTo_isFunction _ _ _ _
  have hg0 : FUNCT_1.isFunction g0 := FUNCT_4.pairMapsTo_isFunction _ _ _ _
  have hdf : RELAT_1.dom f = TARSKI.upair a b := (FUNCT_4.th62 a b _ _).1
  have hdg0 : RELAT_1.dom g0 = TARSKI.upair a b := (FUNCT_4.th62 a b c d).1
  have hfa : FUNCT_1.apply f a = TARSKI.singleton c := (FUNCT_4.th63 a b _ _).1 hab
  have hfb : FUNCT_1.apply f b = TARSKI.singleton d := (FUNCT_4.th63 a b _ _).2
  have hga : FUNCT_1.apply g0 a = c := (FUNCT_4.th63 a b c d).1 hab
  have hgb : FUNCT_1.apply g0 b = d := (FUNCT_4.th63 a b c d).2
  apply eq_of_mem; intro x
  rw [def5 hf x, TARSKI.def1]
  constructor
  · rintro ⟨g, hg, hgx, hdg, hga'⟩
    subst hgx
    apply FUNCT_1.th2 hg hg0 (hdg.trans (hdf.trans hdg0.symm))
    intro z hz
    rw [hdg, hdf] at hz
    rcases (TARSKI.def2 a b z).mp hz with hza | hzb
    · rw [hza]
      have := hga' a (hdf.symm ▸ (TARSKI.def2 a b a).mpr (Or.inl rfl))
      rw [hfa, TARSKI.def1] at this; exact this.trans hga.symm
    · rw [hzb]
      have := hga' b (hdf.symm ▸ (TARSKI.def2 a b b).mpr (Or.inr rfl))
      rw [hfb, TARSKI.def1] at this; exact this.trans hgb.symm
  · rintro rfl
    refine ⟨g0, hg0, rfl, hdg0.trans hdf.symm, fun z hz => ?_⟩
    rw [hdf] at hz
    rcases (TARSKI.def2 a b z).mp hz with rfl | rfl
    · rw [hfa, hga]; exact (TARSKI.def1 c c).mpr rfl
    · rw [hfb, hgb]; exact (TARSKI.def1 d d).mpr rfl

/-- `CARD_3:48` (`Th48`): `x ∈ product f → x is Function`. -/
theorem th48 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ product f) :
    FUNCT_1.isFunction x := product_isFunctional hf x hx

/-- `CARD_3:def 9` (`Def9`): subproduct `sproduct f`. -/
noncomputable def sproduct (f : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (PARTFUN1.PFuncs (RELAT_1.dom f) (Union f)) (fun x =>
    ∃ g, FUNCT_1.isFunction g ∧ x = g ∧ RELAT_1.dom g ⊆ RELAT_1.dom f ∧
      ∀ y, y ∈ RELAT_1.dom g → FUNCT_1.apply g y ∈ FUNCT_1.apply f y)

theorem def9 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x : TarskiSet.{u}) :
    x ∈ sproduct f ↔
      ∃ g, FUNCT_1.isFunction g ∧ x = g ∧ RELAT_1.dom g ⊆ RELAT_1.dom f ∧
        ∀ y, y ∈ RELAT_1.dom g → FUNCT_1.apply g y ∈ FUNCT_1.apply f y := by
  unfold sproduct
  rw [show x ∈ CLASSES1.sep (PARTFUN1.PFuncs (RELAT_1.dom f) (Union f)) _ ↔ _ from
    Classical.choose_spec (CLASSES1.sep_exists _ _) x]
  constructor
  · exact And.right
  · rintro ⟨g, hg, hgx, hdom, happ⟩
    rw [hgx]
    refine ⟨?_, g, hg, rfl, hdom, happ⟩
    rw [PARTFUN1.def3]
    refine ⟨g, hg, rfl, hdom, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    exact mem_union_iff.mpr ⟨FUNCT_1.apply f y, happ y hy,
      (FUNCT_1.def3 hf.2).mpr ⟨y, hdom y hy, rfl⟩⟩

theorem sproduct_isFunctional {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunctional (sproduct f) := fun x hx => by
  obtain ⟨g, hg, rfl, _, _⟩ := (def9 hf x).mp hx; exact hg

/-- `CARD_3:49` (`Th49`): membership in `sproduct f` for a function `g`. -/
theorem th49 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    g ∈ sproduct f ↔
      RELAT_1.dom g ⊆ RELAT_1.dom f ∧
        ∀ x, x ∈ RELAT_1.dom g → FUNCT_1.apply g x ∈ FUNCT_1.apply f x := by
  rw [def9 hf g]
  exact ⟨fun ⟨g', _, hgg, hd, ha⟩ => ⟨hgg ▸ hd, fun x hx => hgg ▸ ha x (hgg.symm ▸ hx)⟩,
         fun ⟨hd, ha⟩ => ⟨g, hg, rfl, hd, ha⟩⟩

/-- `CARD_3:50` (`Th50`): `∅ ∈ sproduct f`. -/
theorem th50 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    (∅ : TarskiSet.{u}) ∈ sproduct f :=
  (th49 hf FUNCT_1.empty_isFunction).mpr ⟨by rw [RELAT_1.th38.1]; exact XBOOLE_1.th2,
    fun x hx => ((XBOOLE_0.empty_iff x).mp (RELAT_1.th38.1 ▸ hx)).elim⟩

theorem sproduct_nonempty {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    sproduct f ≠ (∅ : TarskiSet.{u}) := fun h =>
  (XBOOLE_0.empty_iff ∅).mp (h ▸ th50 hf)

/-- `CARD_3:51` (`Th51`): `product f ⊆ sproduct f`. -/
theorem th51 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    product f ⊆ sproduct f := fun x hx => by
  obtain ⟨g, hg, rfl, hd, ha⟩ := (def5 hf x).mp hx
  exact (th49 hf hg).mpr ⟨hd ▸ TARSKI.subset_refl _, fun y hy => ha y (hd ▸ hy)⟩

/-- `CARD_3:52` (`Th52`): elements of `sproduct f` are `PartFunc of dom f, union rng f`. -/
theorem th52 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ sproduct f) :
    PARTFUN1.isPartFunc x (RELAT_1.dom f) (Union f) := by
  obtain ⟨g, hg, hgx, hdom, happ⟩ := (def9 hf x).mp hx
  rw [hgx]
  refine ⟨hg, fun p hp => ?_⟩
  obtain ⟨a, b, rfl⟩ := hg.1 p hp
  have ha : a ∈ RELAT_1.dom g := (RELAT_1.dom_iff g a).mpr ⟨b, hp⟩
  have hb : b = FUNCT_1.apply g a := (FUNCT_1.th1 hg.2).mp hp |>.2
  refine (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, hdom a ha, ?_, rfl⟩
  rw [hb]
  exact mem_union_iff.mpr ⟨FUNCT_1.apply f a, happ a ha,
    (FUNCT_1.def3 hf.2).mpr ⟨a, hdom a ha, rfl⟩⟩

/-- `CARD_3:53` (`Th53`): `g ∈ product f ∧ h ∈ sproduct f → g +* h ∈ product f`. -/
theorem th53 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgp : g ∈ product f) (hhp : h ∈ sproduct f) :
    FUNCT_4.override g h ∈ product f := by
  have ⟨hgd, hga⟩ := (th9 hf hg).mp hgp
  have ⟨hhd, hha⟩ := (th49 hf hh).mp hhp
  rw [th9 hf (FUNCT_4.override_isFunction g h)]
  refine ⟨by rw [FUNCT_4.override_dom, hgd]; exact XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th12 hhd, ?_⟩
  intro x hx
  rcases Classical.em (x ∈ RELAT_1.dom h) with hxh | hnxh
  · rw [FUNCT_4.th13 hxh]; exact hha x hxh
  · rw [FUNCT_4.th11 hnxh]; exact hga x hx

/-- `CARD_3:54` (`Th54`): when `product f ≠ ∅`, `g ∈ sproduct f ↔ ∃ h ∈ product f, g ⊆ h`. -/
theorem th54 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hne : product f ≠ (∅ : TarskiSet.{u})) :
    g ∈ sproduct f ↔ ∃ h, FUNCT_1.isFunction h ∧ h ∈ product f ∧ g ⊆ h := by
  constructor
  · intro hgs
    obtain ⟨h0, hh0⟩ := exists_mem_of_ne_empty hne
    have hh0f := th48 hf hh0
    exact ⟨FUNCT_4.override h0 g, FUNCT_4.override_isFunction h0 g,
      th53 hf hh0f hg hh0 hgs, FUNCT_4.th25 hg⟩
  · rintro ⟨h, hh, hhp, hgh⟩
    have ⟨hhd, hha⟩ := (th9 hf hh).mp hhp
    refine (th49 hf hg).mpr ⟨hhd ▸ (RELAT_1.th11 hgh).1, fun x hx => ?_⟩
    rw [((GRFUNC_1.th2 hg hh).mp hgh).2 x hx]
    exact hha x (hhd ▸ (RELAT_1.th11 hgh).1 x hx)

/-- `CARD_3:55` (`Th55`): `sproduct f ⊆ PFuncs(dom f, union rng f)`. -/
theorem th55 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    sproduct f ⊆ PARTFUN1.PFuncs (RELAT_1.dom f) (Union f) := fun x hx => by
  have hpf := th52 hf hx
  exact (PARTFUN1.def3 _ _ x).mpr ⟨x, hpf.1, rfl,
    RELSET_1.relationOf_defined hpf.2, RELSET_1.relationOf_valued hpf.2⟩

/-- `CARD_3:56` (`Th56`): `f ⊆ g → sproduct f ⊆ sproduct g`. -/
theorem th56 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hfg : f ⊆ g) :
    sproduct f ⊆ sproduct g := fun x hx => by
  obtain ⟨h, hh, rfl, hhd, hha⟩ := (def9 hf x).mp hx
  have hdom : RELAT_1.dom f ⊆ RELAT_1.dom g := (RELAT_1.th11 hfg).1
  refine (th49 hg hh).mpr ⟨XBOOLE_1.th1 hhd hdom, fun y hy => ?_⟩
  rw [← ((GRFUNC_1.th2 hf hg).mp hfg).2 y (hhd y hy)]
  exact hha y hy

/-- `CARD_3:57` (`Th57`): `sproduct ∅ = {∅}`. -/
theorem th57 : sproduct (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro x
  rw [def9 FUNCT_1.empty_isFunction x, TARSKI.def1]
  constructor
  · rintro ⟨g, hg, rfl, hd, _⟩
    exact RELAT_1.th41 hg.1 (Or.inl (XBOOLE_1.th3 (RELAT_1.th38.1 ▸ hd)))
  · rintro rfl
    exact ⟨∅, FUNCT_1.empty_isFunction, rfl, by rw [RELAT_1.th38.1],
      fun y hy => ((XBOOLE_0.empty_iff y).mp (RELAT_1.th38.1 ▸ hy)).elim⟩

/-- `CARD_3:58` (`Th58`): `PFuncs(A, B) = sproduct (A --> B)`. -/
theorem th58 (A B : TarskiSet.{u}) :
    PARTFUN1.PFuncs A B = sproduct (FUNCOP_1.mapsTo A B) := by
  apply eq_of_mem; intro x
  rw [PARTFUN1.def3, def9 (FUNCOP_1.mapsTo_isFunction A B) x]
  constructor
  · rintro ⟨g, hg, hgx, hd, hr⟩
    rw [hgx]
    refine ⟨g, hg, rfl, (FUNCOP_1.mapsTo_dom A B).symm ▸ hd, fun y hy => ?_⟩
    rw [FUNCOP_1.th7 (hd y hy)]
    exact hr _ ((FUNCT_1.def3 hg.2).mpr ⟨y, hy, rfl⟩)
  · rintro ⟨g, hg, hgx, hd, ha⟩
    rw [hgx]
    rw [FUNCOP_1.mapsTo_dom] at hd
    refine ⟨g, hg, rfl, hd, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    have := ha y hy
    rwa [FUNCOP_1.th7 (hd y hy)] at this

/-- `CARD_3:59` (`Th59`): restricting `f` to `{x ∈ A | f.x ≠ ∅}` preserves `sproduct f`. -/
theorem th59 {A B f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hB : B ≠ (∅ : TarskiSet.{u})) :
    sproduct f = sproduct (RELAT_1.restrict f (CLASSES1.sep A (fun x => FUNCT_1.apply f x ≠ (∅ : TarskiSet.{u})))) := by
  let S := CLASSES1.sep A (fun x => FUNCT_1.apply f x ≠ (∅ : TarskiSet.{u}))
  have hf1 : FUNCT_1.isFunction f := hf.1.1
  have hdomf : RELAT_1.dom f = A := hf.2.1 hB
  apply def10_mp _ (th56 (FUNCT_1.restrict_isFunction hf1) hf1 (RELAT_1.th59))
  intro x hx
  obtain ⟨g, hg, hgx, hgd, hga⟩ := (def9 hf1 x).mp hx
  rw [hgx]
  rw [th49 (FUNCT_1.restrict_isFunction hf1) hg]
  have hgdS : RELAT_1.dom g ⊆ RELAT_1.dom (RELAT_1.restrict f S) := by
    rw [RELAT_1.th61]
    intro y hy
    refine (XBOOLE_0.def4 _ _ y).mpr ⟨hgd y hy, ?_⟩
    refine (Classical.choose_spec (CLASSES1.sep_exists A _) y).mpr ⟨hdomf ▸ hgd y hy, fun h0 => ?_⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hga y hy)
  refine ⟨hgdS, fun y hy => ?_⟩
  have hyS : y ∈ S := ((XBOOLE_0.def4 _ _ y).mp (RELAT_1.th61 ▸ hgdS y hy)).2
  rw [FUNCT_1.th49 hf1.2 hyS]
  exact hga y hy

/-- `CARD_3:60` (`Th60`): `x ∈ dom f ∧ y ∈ f.x → x .--> y ∈ sproduct f`. -/
theorem th60 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ FUNCT_1.apply f x) :
    FUNCOP_1.dotArrow x y ∈ sproduct f := by
  unfold FUNCOP_1.dotArrow
  rw [th49 hf (FUNCOP_1.mapsTo_isFunction _ _), FUNCOP_1.mapsTo_dom]
  refine ⟨ZFMISC_1.lm1.mpr hx, fun z hz => ?_⟩
  have hzx : z = x := (TARSKI.def1 x z).mp hz
  subst hzx; rw [FUNCOP_1.th7 hz]; exact hy

/-- `CARD_3:61` (`Th61`): `sproduct f = {∅} ↔ ∀ x ∈ dom f, f.x = ∅`. -/
theorem th61 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    sproduct f = TARSKI.singleton (∅ : TarskiSet.{u}) ↔
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = (∅ : TarskiSet.{u}) := by
  constructor
  · intro heq x hx
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hne
    have hmem : FUNCOP_1.dotArrow x y ∈ sproduct f := th60 hf hx hy
    rw [heq, TARSKI.def1] at hmem
    have hxdom : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by
      rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
    rw [hmem, RELAT_1.th38.1] at hxdom
    exact (XBOOLE_0.empty_iff x).mp hxdom
  · intro hall
    apply eq_of_mem; intro g
    rw [def9 hf g, TARSKI.def1]
    constructor
    · rintro ⟨g', hg', rfl, hgd, hga⟩
      apply RELAT_1.th41 hg'.1; left
      apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      exact (XBOOLE_0.empty_iff _).mp (hall x (hgd x hx) ▸ hga x hx)
    · rintro rfl
      exact ⟨∅, FUNCT_1.empty_isFunction, rfl, by rw [RELAT_1.th38.1]; exact XBOOLE_1.th2,
        fun y hy => ((XBOOLE_0.empty_iff y).mp (RELAT_1.th38.1 ▸ hy)).elim⟩

/-- `CARD_3:62` (`Th62`): union of pairwise-tolerating subset of `sproduct f` is in `sproduct f`. -/
theorem th62 {f A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hA : A ⊆ sproduct f)
    (htol : ∀ h1 h2, FUNCT_1.isFunction h1 → FUNCT_1.isFunction h2 →
      h1 ∈ A → h2 ∈ A → PARTFUN1.tolerates h1 h2) :
    TARSKI.union A ∈ sproduct f := by
  have hfun : FUNCT_1.isFunction (TARSKI.union A) := by
    refine ⟨fun p hp => ?_, fun x y1 y2 h1 h2 => ?_⟩
    · obtain ⟨h, hph, hhA⟩ := mem_union_iff.mp hp
      exact (sproduct_isFunctional hf h (hA h hhA)).1 p hph
    · obtain ⟨h1, hp1, hh1A⟩ := mem_union_iff.mp h1
      obtain ⟨h2, hp2, hh2A⟩ := mem_union_iff.mp h2
      have hf1 := sproduct_isFunctional hf h1 (hA h1 hh1A)
      have hf2 := sproduct_isFunctional hf h2 (hA h2 hh2A)
      have h12 := htol h1 h2 hf1 hf2 hh1A hh2A x
        ((XBOOLE_0.def4 _ _ x).mpr ⟨(RELAT_1.dom_iff h1 x).mpr ⟨y1, hp1⟩,
          (RELAT_1.dom_iff h2 x).mpr ⟨y2, hp2⟩⟩)
      rw [(FUNCT_1.th1 hf1.2).mp hp1 |>.2, (FUNCT_1.th1 hf2.2).mp hp2 |>.2]
      exact h12
  rw [th49 hf hfun]
  constructor
  · intro x hx
    obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ x).mp hx
    obtain ⟨h, hph, hhA⟩ := mem_union_iff.mp hp
    have hhf := sproduct_isFunctional hf h (hA h hhA)
    exact ((th49 hf hhf).mp (hA h hhA)).1 x ((RELAT_1.dom_iff h x).mpr ⟨y, hph⟩)
  · intro x hx
    have hp := FUNCT_1.def2.1 hx
    obtain ⟨h, hph, hhA⟩ := mem_union_iff.mp hp
    have hhf := sproduct_isFunctional hf h (hA h hhA)
    have hxh : x ∈ RELAT_1.dom h := (RELAT_1.dom_iff h x).mpr ⟨_, hph⟩
    have heq : FUNCT_1.apply (TARSKI.union A) x = FUNCT_1.apply h x :=
      ((FUNCT_1.th1 hhf.2).mp hph).2
    rw [heq]
    exact ((th49 hf hhf).mp (hA h hhA)).2 x hxh

/-- `CARD_3:63` (`Th63`): `g tolerates h ∧ g, h ∈ sproduct f → g ∪ h ∈ sproduct f`. -/
theorem th63 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (htol : PARTFUN1.tolerates g h) (hgs : g ∈ sproduct f) (hhs : h ∈ sproduct f) :
    g ∪ h ∈ sproduct f := by
  have hu : g ∪ h = TARSKI.union (TARSKI.upair g h) := ZFMISC_1.th75.symm
  rw [hu]
  refine th62 hf ?_ ?_
  · intro k hk; rcases (TARSKI.def2 g h k).mp hk with rfl | rfl <;> assumption
  · intro h1 h2 _ _ hh1 hh2
    rcases (TARSKI.def2 g h h1).mp hh1 with h1g | h1h <;>
    rcases (TARSKI.def2 g h h2).mp hh2 with h2g | h2h
    · rw [h1g, h2g]; exact PARTFUN1.tolerates_refl g
    · rw [h1g, h2h]; exact htol
    · rw [h1h, h2g]; exact PARTFUN1.tolerates_symm htol
    · rw [h1h, h2h]; exact PARTFUN1.tolerates_refl h

/-- `CARD_3:64` (`Th64`): `x ⊆ h ∧ h ∈ sproduct f → x ∈ sproduct f`. -/
theorem th64 {f h x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hxh : x ⊆ h) (hh : h ∈ sproduct f) : x ∈ sproduct f := by
  have hhf := sproduct_isFunctional hf h hh
  have hxf : FUNCT_1.isFunction x :=
    ⟨RELAT_1.subset_isRelation hhf.1 hxh,
     fun a b1 b2 h1 h2 => hhf.2 a b1 b2 (hxh _ h1) (hxh _ h2)⟩
  have ⟨hhd, hha⟩ := (th49 hf hhf).mp hh
  refine (th49 hf hxf).mpr ⟨XBOOLE_1.th1 (RELAT_1.th11 hxh).1 hhd, fun y hy => ?_⟩
  rw [((GRFUNC_1.th2 hxf hhf).mp hxh).2 y hy]
  exact hha y ((RELAT_1.th11 hxh).1 y hy)

/-- `CARD_3:65` (`Th65`): `g ∈ sproduct f → g | A ∈ sproduct f`. -/
theorem th65 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : g ∈ sproduct f) :
    RELAT_1.restrict g A ∈ sproduct f :=
  th64 hf RELAT_1.th59 hg

/-- `CARD_3:66` (`Th66`): `g ∈ sproduct f → g | A ∈ sproduct (f | A)`. -/
theorem th66 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : g ∈ sproduct f) :
    RELAT_1.restrict g A ∈ sproduct (RELAT_1.restrict f A) := by
  have hgf := sproduct_isFunctional hf g hg
  have ⟨hgd, hga⟩ := (th49 hf hgf).mp hg
  rw [th49 (FUNCT_1.restrict_isFunction hf) (FUNCT_1.restrict_isFunction hgf)]
  refine ⟨by rw [RELAT_1.th61, RELAT_1.th61]; exact XBOOLE_1.th26 hgd, fun x hx => ?_⟩
  rw [RELAT_1.th61, XBOOLE_0.def4] at hx
  rw [FUNCT_1.th49 hgf.2 hx.2, FUNCT_1.th49 hf.2 hx.2]
  exact hga x hx.1

/-- `CARD_3:67` (`Th67`): `h ∈ sproduct (f +* g) → ∃ f', g', f' ∈ sproduct f ∧ g' ∈ sproduct g ∧ h = f' +* g'`. -/
theorem th67 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : h ∈ sproduct (FUNCT_4.override f g)) :
    ∃ f' g', FUNCT_1.isFunction f' ∧ FUNCT_1.isFunction g' ∧
      f' ∈ sproduct f ∧ g' ∈ sproduct g ∧ h = FUNCT_4.override f' g' := by
  have hhf := sproduct_isFunctional (FUNCT_4.override_isFunction f g) h hh
  have ⟨hhd, hha⟩ := (th49 (FUNCT_4.override_isFunction f g) hhf).mp hh
  let f' := RELAT_1.restrict h (RELAT_1.dom f \ RELAT_1.dom g)
  let g' := RELAT_1.restrict h (RELAT_1.dom g)
  have hf' : FUNCT_1.isFunction f' := FUNCT_1.restrict_isFunction hhf
  have hg' : FUNCT_1.isFunction g' := FUNCT_1.restrict_isFunction hhf
  refine ⟨f', g', hf', hg', ?_, ?_, ?_⟩
  · rw [th49 hf hf']
    refine ⟨by rw [RELAT_1.th61]; intro x hx; exact ((XBOOLE_0.def5 _ _ x).mp ((XBOOLE_0.def4 _ _ x).mp hx).2).1,
      fun x hx => ?_⟩
    rw [RELAT_1.th61, XBOOLE_0.def4] at hx
    have ⟨_, hng⟩ := (XBOOLE_0.def5 _ _ x).mp hx.2
    rw [FUNCT_1.th49 hhf.2 hx.2]
    have := hha x hx.1
    rwa [FUNCT_4.th11 hng] at this
  · rw [th49 hg hg']
    refine ⟨by rw [RELAT_1.th61]; intro x hx; exact ((XBOOLE_0.def4 _ _ x).mp hx).2,
      fun x hx => ?_⟩
    rw [RELAT_1.th61, XBOOLE_0.def4] at hx
    rw [FUNCT_1.th49 hhf.2 hx.2]
    have := hha x hx.1
    rwa [FUNCT_4.th13 hx.2] at this
  · have hdom : RELAT_1.dom h = RELAT_1.dom (FUNCT_4.override f' g') := by
      rw [FUNCT_4.override_dom, RELAT_1.th61, RELAT_1.th61]
      apply eq_of_mem; intro x
      rw [XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def5]
      constructor
      · intro hx
        have hfg : x ∈ RELAT_1.dom f ∪ RELAT_1.dom g := FUNCT_4.override_dom f g ▸ hhd x hx
        rcases Classical.em (x ∈ RELAT_1.dom g) with hxg | hnxg
        · exact Or.inr ⟨hx, hxg⟩
        · exact Or.inl ⟨hx, ((XBOOLE_0.def3 _ _ x).mp hfg).resolve_right hnxg, hnxg⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    apply FUNCT_1.th2 hhf (FUNCT_4.override_isFunction f' g') hdom
    intro x hx
    rcases Classical.em (x ∈ RELAT_1.dom g) with hxg | hnxg
    · have hxg' : x ∈ RELAT_1.dom g' := by rw [RELAT_1.th61]; exact (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hxg⟩
      rw [FUNCT_4.th13 hxg', FUNCT_1.th49 hhf.2 hxg]
    · have hnxg' : x ∉ RELAT_1.dom g' := by
        rw [RELAT_1.th61, XBOOLE_0.def4]; exact fun h => hnxg h.2
      have hxf : x ∈ RELAT_1.dom f :=
        ((XBOOLE_0.def3 _ _ x).mp (FUNCT_4.override_dom f g ▸ hhd x hx)).resolve_right hnxg
      rw [FUNCT_4.th11 hnxg', FUNCT_1.th49 hhf.2 ((XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hnxg⟩)]

/-- `CARD_3:68` (`Th68`): `dom g misses dom f' \ dom g' ∧ f' ∈ sproduct f ∧ g' ∈ sproduct g → f' +* g' ∈ sproduct (f +* g)`. -/
theorem th68 {f g f' g' : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf' : FUNCT_1.isFunction f') (hg' : FUNCT_1.isFunction g')
    (hmiss : XBOOLE_0.misses (RELAT_1.dom g) (RELAT_1.dom f' \ RELAT_1.dom g'))
    (hf's : f' ∈ sproduct f) (hg's : g' ∈ sproduct g) :
    FUNCT_4.override f' g' ∈ sproduct (FUNCT_4.override f g) := by
  have ⟨hfd, hfa⟩ := (th49 hf hf').mp hf's
  have ⟨hgd, hga⟩ := (th49 hg hg').mp hg's
  rw [th49 (FUNCT_4.override_isFunction f g) (FUNCT_4.override_isFunction f' g')]
  refine ⟨by rw [FUNCT_4.override_dom, FUNCT_4.override_dom]; exact XBOOLE_1.th13 hfd hgd, fun x hx => ?_⟩
  rw [FUNCT_4.override_dom, XBOOLE_0.def3] at hx
  rcases Classical.em (x ∈ RELAT_1.dom g') with hxg' | hnxg'
  · rw [FUNCT_4.th13 hxg', FUNCT_4.th13 (hgd x hxg')]
    exact hga x hxg'
  · have hxf' : x ∈ RELAT_1.dom f' := hx.resolve_right hnxg'
    have hnxg : x ∉ RELAT_1.dom g := fun hxg =>
      (XBOOLE_0.empty_iff x).mp (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr
        ⟨hxg, (XBOOLE_0.def5 _ _ x).mpr ⟨hxf', hnxg'⟩⟩)
    rw [FUNCT_4.th11 hnxg', FUNCT_4.th11 hnxg]
    exact hfa x hxf'

/-- `CARD_3:69` (`Th69`). -/
theorem th69 {f g f' g' : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf' : FUNCT_1.isFunction f') (hg' : FUNCT_1.isFunction g')
    (hmiss : XBOOLE_0.misses (RELAT_1.dom f') (RELAT_1.dom g \ RELAT_1.dom g'))
    (hf's : f' ∈ sproduct f) (hg's : g' ∈ sproduct g) :
    FUNCT_4.override f' g' ∈ sproduct (FUNCT_4.override f g) := by
  refine th68 hf hg hf' hg' ?_ hf's hg's
  apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
  have ⟨hxg, hxfg⟩ := (XBOOLE_0.def4 _ _ x).mp hx
  have ⟨hxf', hnxg'⟩ := (XBOOLE_0.def5 _ _ x).mp hxfg
  exact (XBOOLE_0.empty_iff x).mp
    (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxf', (XBOOLE_0.def5 _ _ x).mpr ⟨hxg, hnxg'⟩⟩)

/-- `CARD_3:70` (`Th70`): `g ∈ sproduct f ∧ h ∈ sproduct f → g +* h ∈ sproduct f`. -/
theorem th70 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgs : g ∈ sproduct f) (hhs : h ∈ sproduct f) :
    FUNCT_4.override g h ∈ sproduct f := by
  have ⟨hgd, hga⟩ := (th49 hf hg).mp hgs
  have ⟨hhd, hha⟩ := (th49 hf hh).mp hhs
  rw [th49 hf (FUNCT_4.override_isFunction g h)]
  refine ⟨by rw [FUNCT_4.override_dom]; exact XBOOLE_1.th8 hgd hhd, fun x hx => ?_⟩
  rw [FUNCT_4.override_dom, XBOOLE_0.def3] at hx
  rcases Classical.em (x ∈ RELAT_1.dom h) with hxh | hnxh
  · rw [FUNCT_4.th13 hxh]; exact hha x hxh
  · rw [FUNCT_4.th11 hnxh]; exact hga x (hx.resolve_right hnxh)

/-- `CARD_3:71` (`Th71`): `(x1, x2) --> (y1, y2) ∈ sproduct f`. -/
theorem th71 {f x1 x2 y1 y2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx1 : x1 ∈ RELAT_1.dom f) (hy1 : y1 ∈ FUNCT_1.apply f x1)
    (hx2 : x2 ∈ RELAT_1.dom f) (hy2 : y2 ∈ FUNCT_1.apply f x2) :
    FUNCT_4.pairMapsTo x1 x2 y1 y2 ∈ sproduct f :=
  th70 hf (FUNCOP_1.mapsTo_isFunction _ _) (FUNCOP_1.mapsTo_isFunction _ _)
    (th60 hf hx1 hy1) (th60 hf hx2 hy2)

/-! ## `with_common_domain`, `DOM`, `product"`, `product-like` (`Def10`–`Def13`, `Th72`–`Th83`) -/

/-- `CARD_3:def 10` (`Def10`): `IT is with_common_domain`. -/
def withCommonDomain (IT : TarskiSet.{u}) : Prop :=
  ∀ f g, FUNCT_1.isFunction f → FUNCT_1.isFunction g →
    f ∈ IT → g ∈ IT → RELAT_1.dom f = RELAT_1.dom g

theorem def10 (IT : TarskiSet.{u}) :
    withCommonDomain IT ↔
      ∀ f g, FUNCT_1.isFunction f → FUNCT_1.isFunction g →
        f ∈ IT → g ∈ IT → RELAT_1.dom f = RELAT_1.dom g := Iff.rfl

/-- `CARD_3:def 11`: `DOM X = meet { dom f | f ∈ X }`. -/
noncomputable def DOM (X : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (RELAT_1.rng (PBOOLE.msLambda X RELAT_1.dom))

theorem DOM_empty : DOM (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold DOM
  have hr : RELAT_1.rng (PBOOLE.msLambda (∅ : TarskiSet.{u}) RELAT_1.dom) = (∅ : TarskiSet.{u}) := by
    apply XBOOLE_0.empty_eq; rintro ⟨y, hy⟩
    obtain ⟨f, hf, _⟩ := (FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2).mp hy
    rw [(PBOOLE.msLambda_isManySortedSet _ _).2] at hf
    exact (XBOOLE_0.empty_iff f).mp hf
  rw [hr]; exact SETFAM_1.th1

/-- `CARD_3:LmX` & `CARD_3:108` (`Th108`): for functional `with_common_domain` `X`,
`f ∈ X → dom f = DOM X`. -/
theorem lmX {X f : TarskiSet.{u}}
    (hfun : FUNCT_1.isFunctional X) (hcd : withCommonDomain X)
    (hf : FUNCT_1.isFunction f) (hfX : f ∈ X) :
    RELAT_1.dom f = DOM X := by
  unfold DOM
  have hL := PBOOLE.msLambda_isManySortedSet X RELAT_1.dom
  have hr : RELAT_1.rng (PBOOLE.msLambda X RELAT_1.dom) = TARSKI.singleton (RELAT_1.dom f) := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hL.1.2, TARSKI.def1]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [hL.2] at hg
      rw [PBOOLE.msLambda_apply _ hg]
      exact hcd g f (hfun g hg) hf hg hfX
    · rintro rfl
      exact ⟨f, hL.2.symm ▸ hfX, (PBOOLE.msLambda_apply _ hfX).symm⟩
  rw [hr]; exact SETFAM_1.th10.symm

/-- `CARD_3:72` (`Th72`): `DOM {∅} = ∅`. -/
theorem th72 : DOM (TARSKI.singleton (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
  have hfun : FUNCT_1.isFunctional (TARSKI.singleton (∅ : TarskiSet.{u})) := fun x hx =>
    (TARSKI.def1 _ x).mp hx ▸ FUNCT_1.empty_isFunction
  have hcd : withCommonDomain (TARSKI.singleton (∅ : TarskiSet.{u})) := fun f g _ _ hf hg => by
    rw [(TARSKI.def1 _ f).mp hf, (TARSKI.def1 _ g).mp hg]
  exact (lmX hfun hcd FUNCT_1.empty_isFunction ((TARSKI.def1 _ _).mpr rfl)).symm.trans RELAT_1.th38.1

/-! Slot 73 is canceled in `vendor/mml/card_3.miz`. -/

/-- `CARD_3:def 12` (`Def12`): `product" S`. -/
noncomputable def productInv (S : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (DOM S) (fun i => pi S i)

theorem productInv_isFunction (S : TarskiSet.{u}) :
    FUNCT_1.isFunction (productInv S) := (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def12 (S : TarskiSet.{u}) :
    RELAT_1.dom (productInv S) = DOM S ∧
      ∀ i, i ∈ RELAT_1.dom (productInv S) → FUNCT_1.apply (productInv S) i = pi S i := by
  have hd : RELAT_1.dom (productInv S) = DOM S := (PBOOLE.msLambda_isManySortedSet _ _).2
  exact ⟨hd, fun i hi => PBOOLE.msLambda_apply _ (hd ▸ hi)⟩

/-- `CARD_3:74` (`Th74`): for nonempty functional `S`, `(product" S).i = {f.i | f ∈ S}`. -/
theorem th74 {S i y : TarskiSet.{u}}
    (hfun : FUNCT_1.isFunctional S) (hi : i ∈ RELAT_1.dom (productInv S)) :
    y ∈ FUNCT_1.apply (productInv S) i ↔ ∃ f, f ∈ S ∧ y = FUNCT_1.apply f i := by
  rw [(def12 S).2 i hi, def6]
  exact ⟨fun ⟨f, _, hfS, heq⟩ => ⟨f, hfS, heq⟩, fun ⟨f, hfS, heq⟩ => ⟨f, hfun f hfS, hfS, heq⟩⟩

/-- `CARD_3:def 13` (`Def13`): `S is product-like`. -/
def isProductLike (S : TarskiSet.{u}) : Prop :=
  ∃ f, FUNCT_1.isFunction f ∧ S = product f

theorem def13 (S : TarskiSet.{u}) :
    isProductLike S ↔ ∃ f, FUNCT_1.isFunction f ∧ S = product f := Iff.rfl

theorem productLike_isFunctional {S : TarskiSet.{u}} (hS : isProductLike S) :
    FUNCT_1.isFunctional S := by
  obtain ⟨f, hf, rfl⟩ := hS; exact product_isFunctional hf

theorem productLike_withCommonDomain {S : TarskiSet.{u}} (hS : isProductLike S) :
    withCommonDomain S := by
  obtain ⟨f, hf, rfl⟩ := hS
  intro g1 g2 hg1 hg2 h1 h2
  exact ((th9 hf hg1).mp h1).1.trans ((th9 hf hg2).mp h2).1.symm

/-! Slots 75–76 are canceled in `vendor/mml/card_3.miz`. -/

/-- `CARD_3:77` (`Th77`): for functional `with_common_domain` `S`, `S ⊆ product (product" S)`. -/
theorem th77 {S : TarskiSet.{u}}
    (hfun : FUNCT_1.isFunctional S) (hcd : withCommonDomain S) :
    S ⊆ product (productInv S) := by
  intro f hfS
  have hf := hfun f hfS
  rw [th9 (productInv_isFunction S) hf]
  have hd : RELAT_1.dom f = RELAT_1.dom (productInv S) :=
    (lmX hfun hcd hf hfS).trans (def12 S).1.symm
  refine ⟨hd, fun i hi => ?_⟩
  rw [(def12 S).2 i hi, def6]
  exact ⟨f, hf, hfS, rfl⟩

/-- `CARD_3:78` (`Th78`): for nonempty `product-like` `S`, `S = product (product" S)`. -/
theorem th78 {S : TarskiSet.{u}} (hS : isProductLike S) (hne : S ≠ (∅ : TarskiSet.{u})) :
    S = product (productInv S) := by
  obtain ⟨f, hf, rfl⟩ := hS
  have hfun := product_isFunctional hf
  have hcd := productLike_withCommonDomain ⟨f, hf, rfl⟩
  apply def10_mp (th77 hfun hcd)
  obtain ⟨g0, hg0⟩ := exists_mem_of_ne_empty hne
  have hg0f := hfun g0 hg0
  have hd : RELAT_1.dom (productInv (product f)) = RELAT_1.dom f := by
    rw [(def12 _).1, ← lmX hfun hcd hg0f hg0, ((th9 hf hg0f).mp hg0).1]
  have heq : productInv (product f) = f := by
    apply FUNCT_1.th2 (productInv_isFunction _) hf hd
    intro i hi
    rw [(def12 _).2 i hi]
    exact th12 hf (hd ▸ hi) hne
  rw [heq]

/-- `CARD_3:79` (`Th79`): for `s, t ∈ product f`, `s +* (t | A) ∈ product f`. -/
theorem th79 {f s t A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hs : s ∈ product f) (ht : t ∈ product f) :
    FUNCT_4.override s (RELAT_1.restrict t A) ∈ product f :=
  th53 hf (th48 hf hs) (FUNCT_1.restrict_isFunction (th48 hf ht)) hs (th65 hf (th51 hf _ ht))

/-- `CARD_3:80` (`Th80`): for non-empty `f`, every `p ∈ sproduct f` extends to `s ∈ product f`. -/
theorem th80 {f p : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hne : RELAT_1.isEmptyYielding f) (hp : p ∈ sproduct f) :
    ∃ s, s ∈ product f ∧ p ⊆ s := by
  obtain ⟨s, _, hs, hps⟩ := (th54 hf (sproduct_isFunctional hf p hp) (product_nonempty hf hne)).mp hp
  exact ⟨s, hs, hps⟩

/-- `CARD_3:81` (`Th81`): `g ∈ product f → g | A ∈ sproduct f`. -/
theorem th81 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : g ∈ product f) :
    RELAT_1.restrict g A ∈ sproduct f :=
  th65 hf (th51 hf _ hg)

/-- `CARD_3:82` (`Th82`): `(ss +* s | A) | A = s | A` for `s, ss ∈ product f`. -/
theorem th82 {f s ss A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hs : s ∈ product f) (hss : ss ∈ product f) :
    RELAT_1.restrict (FUNCT_4.override ss (RELAT_1.restrict s A)) A =
      RELAT_1.restrict s A := by
  have hsf := th48 hf hs; have hssf := th48 hf hss
  exact FUNCT_4.th88 hssf hsf (by rw [((th9 hf hssf).mp hss).1, ((th9 hf hsf).mp hs).1])

/-- `CARD_3:83` (`Th83`): `x ∈ product M → x * g ∈ product (M * g)`
(in left-to-right `RELAT_1.comp` order: `comp g x ∈ product (comp g M)`). -/
theorem th83 {M x g : TarskiSet.{u}}
    (hM : FUNCT_1.isFunction M) (hx : FUNCT_1.isFunction x) (hg : FUNCT_1.isFunction g)
    (hxM : x ∈ product M) :
    RELAT_1.comp g x ∈ product (RELAT_1.comp g M) := by
  have ⟨hxd, hxa⟩ := (th9 hM hx).mp hxM
  rw [th9 (FUNCT_1.comp_isFunction hg hM) (FUNCT_1.comp_isFunction hg hx)]
  have hdom : RELAT_1.dom (RELAT_1.comp g x) = RELAT_1.dom (RELAT_1.comp g M) := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.th11 hg.2, FUNCT_1.th11 hg.2, hxd]
  refine ⟨hdom, fun y hy => ?_⟩
  have ⟨hyg, hgyM⟩ := (FUNCT_1.th11 hg.2).mp hy
  rw [FUNCT_1.th13 hg.2 hx.2 hyg, FUNCT_1.th13 hg.2 hM.2 hyg]
  exact hxa _ hgyM

/-! ## Finite/infinite cardinals, `countable`, `denumerable`, `proj`, `down`
(`Def14`–`Def16`, `Lm2`, `Th84`–`Th109`) -/

/-- `CARD_3:84` (`Th84`): `X is finite ↔ card X ∈ omega`. -/
theorem th84 (X : TarskiSet.{u}) :
    FINSET_1.isFinite X ↔ CARD_1.card X ∈ ORDINAL1.omega := by
  constructor
  · intro hf; exact CARD_1.th47 ▸ th42 hf
  · intro hlt
    obtain ⟨f, hf, _, hdf, hrf⟩ := (WELLORD2.are_equipotent_fun _ _).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 X))
    exact ⟨f, hf, hrf, hdf.symm ▸ hlt⟩

/-- `CARD_3:85` (`Th85`): for an ordinal `A`, `¬ isFinite A ↔ omega ⊆ A`. -/
theorem th85 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ¬ FINSET_1.isFinite A ↔ ORDINAL1.omega ⊆ A := by
  constructor
  · intro hinf
    rcases ORDINAL1.th14 ORDINAL1.def11.1 hA with h | heq | h
    · exact hA.1 _ h
    · exact heq ▸ TARSKI.subset_refl _
    · exact (hinf ((th84 A).mpr (by
        have hle := CARD_1.th8 hA
        rcases Classical.em (CARD_1.card A = A) with heq | hne
        · rw [heq]; exact h
        · exact ORDINAL1.th10 ORDINAL1.def11.1.1
            (ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)).1 hA ⟨hle, hne⟩) h))).elim
  · intro hsub hfin
    have hcard : CARD_1.card ORDINAL1.omega ⊆ CARD_1.card A := CARD_1.th11 hsub
    have hlt : CARD_1.card A ∈ ORDINAL1.omega := (th84 A).mp hfin
    rw [CARD_1.th47] at hcard
    exact ORDINAL1.not_mem_self _ (hcard _ hlt)

/-- `CARD_3:86` (`Th86`): finite cardinal `N` and infinite cardinal `M` satisfy `N ∈ M ∧ N ⊆ M`. -/
theorem th86 {N M : TarskiSet.{u}}
    (hN : CARD_1.isCardinal N) (hM : CARD_1.isCardinal M)
    (hNf : FINSET_1.isFinite N) (hMi : ¬ FINSET_1.isFinite M) :
    N ∈ M ∧ N ⊆ M := by
  have hNin : N ∈ ORDINAL1.omega := CARD_1.card_of_cardinal hN ▸ (th84 N).mp hNf
  have homM : ORDINAL1.omega ⊆ M := (th85 (CARD_1.cardinal_isOrdinal hM)).mp hMi
  exact ⟨homM N hNin, (CARD_1.cardinal_isOrdinal hM).1 N (homM N hNin)⟩

/-- `CARD_3:87` (`Th87`): `¬ isFinite X ↔ ∃ Y, Y ⊆ X ∧ card Y = omega`. -/
theorem th87 (X : TarskiSet.{u}) :
    ¬ FINSET_1.isFinite X ↔ ∃ Y, Y ⊆ X ∧ CARD_1.card Y = ORDINAL1.omega := by
  constructor
  · intro hinf
    have hsub : ORDINAL1.omega ⊆ CARD_1.card X :=
      (th85 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X))).mp
        (fun h => hinf ((th84 X).mpr (CARD_1.card_projective X ▸ (th84 _).mp h)))
    obtain ⟨f, hf, hinj, hdom, hrng⟩ :=
      (WELLORD2.are_equipotent_fun _ _).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 X))
    let Y := RELAT_1.image f ORDINAL1.omega
    refine ⟨Y, hrng ▸ RELAT_1.th111, ?_⟩
    have hres_dom : RELAT_1.dom (RELAT_1.restrict f ORDINAL1.omega) = ORDINAL1.omega :=
      RELAT_1.th62 (hdom.symm ▸ hsub)
    have hres_rng : RELAT_1.rng (RELAT_1.restrict f ORDINAL1.omega) = Y :=
      RELAT_1.th115
    have heq : TARSKI.are_equipotent ORDINAL1.omega Y :=
      (WELLORD2.are_equipotent_fun _ _).mpr
        ⟨RELAT_1.restrict f ORDINAL1.omega, FUNCT_1.restrict_isFunction hf,
         FUNCT_1.th52 hf.2 hinj, hres_dom, hres_rng⟩
    exact ((CARD_1.th5 _ _).mp heq).symm.trans CARD_1.th47
  · rintro ⟨Y, hYX, hY⟩ hfin
    have hYf : FINSET_1.isFinite Y := FINSET_1.th1 hYX hfin
    have hlt := (th84 Y).mp hYf
    rw [hY] at hlt
    exact ORDINAL1.not_mem_self _ hlt

/-- `CARD_3:88` (`Th88`): `card X = card Y ↔ nextcard X = nextcard Y`. -/
theorem th88 (X Y : TarskiSet.{u}) :
    CARD_1.card X = CARD_1.card Y ↔ CARD_1.nextcard X = CARD_1.nextcard Y := by
  constructor
  · exact CARD_1.th16
  · intro heq
    have hX := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)
    have hY := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)
    rcases ORDINAL1.th14 hX hY with h | h | h
    · have hle : CARD_1.nextcard X ⊆ CARD_1.card Y :=
        (CARD_1.def3 X).2 (CARD_1.card Y) (CARD_1.card_isCardinal Y) h
      rw [heq] at hle
      exact (ORDINAL1.not_mem_self _ (hle _ (CARD_1.def3 Y).1)).elim
    · exact h
    · have hle : CARD_1.nextcard Y ⊆ CARD_1.card X :=
        (CARD_1.def3 Y).2 (CARD_1.card X) (CARD_1.card_isCardinal X) h
      rw [← heq] at hle
      exact (ORDINAL1.not_mem_self _ (hle _ (CARD_1.def3 X).1)).elim

/-- `CARD_3:89` (`Th89`): `nextcard N = nextcard M → M = N` for cardinals. -/
theorem th89 {N M : TarskiSet.{u}}
    (hN : CARD_1.isCardinal N) (hM : CARD_1.isCardinal M)
    (heq : CARD_1.nextcard N = CARD_1.nextcard M) : M = N := by
  have h := (th88 N M).mpr heq
  rw [CARD_1.card_of_cardinal hN, CARD_1.card_of_cardinal hM] at h
  exact h.symm

/-- `CARD_3:90` (`Th90`): `N ∈ M ↔ nextcard N ⊆ M` for cardinals. -/
theorem th90 {N M : TarskiSet.{u}}
    (hN : CARD_1.isCardinal N) (hM : CARD_1.isCardinal M) :
    N ∈ M ↔ CARD_1.nextcard N ⊆ M := by
  constructor
  · intro hlt; exact (CARD_1.def3 N).2 M hM (by rw [CARD_1.card_of_cardinal hN]; exact hlt)
  · intro hsub; exact hsub _ (by have := (CARD_1.def3 N).1; rwa [CARD_1.card_of_cardinal hN] at this)

/-- `CARD_3:91` (`Th91`): `N ∈ nextcard M ↔ N ⊆ M` for cardinals. -/
theorem th91 {N M : TarskiSet.{u}}
    (hN : CARD_1.isCardinal N) (hM : CARD_1.isCardinal M) :
    N ∈ CARD_1.nextcard M ↔ N ⊆ M := by
  constructor
  · intro hlt
    rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal hM) (CARD_1.cardinal_isOrdinal hN) with h | heq | h
    · have hle := (th90 hM hN).mp h
      exact (ORDINAL1.not_mem_self _ (hle _ hlt)).elim
    · exact heq ▸ TARSKI.subset_refl _
    · exact (CARD_1.cardinal_isOrdinal hM).1 N h
  · intro hsub
    have hMlt : M ∈ CARD_1.nextcard M := by have := (CARD_1.def3 M).1; rwa [CARD_1.card_of_cardinal hM] at this
    rcases Classical.em (N = M) with rfl | hne
    · exact hMlt
    · exact ORDINAL1.th10 (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal M)).1
        (ORDINAL1.th11 (CARD_1.cardinal_isOrdinal hN).1 (CARD_1.cardinal_isOrdinal hM) ⟨hsub, hne⟩) hMlt

/-- `CARD_3:92` (`Th92`): `M is finite ∧ (N ⊆ M ∨ N ∈ M) → N is finite`. -/
theorem th92 {M N : TarskiSet.{u}} (hM : CARD_1.isCardinal M)
    (hMf : FINSET_1.isFinite M) (h : N ⊆ M ∨ N ∈ M) : FINSET_1.isFinite N := by
  rcases h with hsub | hmem
  · exact FINSET_1.th1 hsub hMf
  · exact FINSET_1.th1 ((CARD_1.cardinal_isOrdinal hM).1 N hmem) hMf

/-- `CARD_3:def 14` (`Def14`): `X is countable`. -/
def isCountable (X : TarskiSet.{u}) : Prop :=
  CARD_1.card X ⊆ ORDINAL1.omega

theorem def14 (X : TarskiSet.{u}) : isCountable X ↔ CARD_1.card X ⊆ ORDINAL1.omega := Iff.rfl

/-- `CARD_3:def 15`: `X is denumerable`. -/
def isDenumerable (X : TarskiSet.{u}) : Prop :=
  CARD_1.card X = ORDINAL1.omega

theorem def15 (X : TarskiSet.{u}) : isDenumerable X ↔ CARD_1.card X = ORDINAL1.omega := Iff.rfl

theorem denumerable_isCountable {X : TarskiSet.{u}} (h : isDenumerable X) : isCountable X := by
  unfold isCountable; rw [h]

theorem denumerable_isInfinite {X : TarskiSet.{u}} (h : isDenumerable X) : ¬ FINSET_1.isFinite X :=
  (th87 X).mpr ⟨X, TARSKI.subset_refl X, h⟩

theorem finite_isCountable {X : TarskiSet.{u}} (h : FINSET_1.isFinite X) : isCountable X :=
  ORDINAL1.def11.1.1 _ ((th84 X).mp h)

theorem omega_isDenumerable : isDenumerable (ORDINAL1.omega : TarskiSet.{u}) :=
  CARD_1.th47

/-- `CARD_3:Lm2`: subset of countable set is countable. -/
theorem lm2 {X Y : TarskiSet.{u}} (hYX : Y ⊆ X) (hX : isCountable X) : isCountable Y :=
  XBOOLE_1.th1 (CARD_1.th11 hYX) hX

/-- `CARD_3:93` (`Th93`): `X is countable ↔ ∃ f, isFunction f ∧ dom f = omega ∧ X ⊆ rng f`. -/
theorem th93 (X : TarskiSet.{u}) :
    isCountable X ↔ ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = ORDINAL1.omega ∧ X ⊆ RELAT_1.rng f := by
  constructor
  · intro hc
    rcases Classical.em (X = (∅ : TarskiSet.{u})) with rfl | hXne
    · exact ⟨FUNCOP_1.mapsTo ORDINAL1.omega (∅ : TarskiSet.{u}),
        FUNCOP_1.mapsTo_isFunction _ _, FUNCOP_1.mapsTo_dom _ _, XBOOLE_1.th2⟩
    · obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hXne
      obtain ⟨b, hb, _, hdb, hrb⟩ :=
        (WELLORD2.are_equipotent_fun _ _).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 X))
      obtain ⟨f, hf, hdf, happf⟩ := FUNCT_1.sch_Lambda ORDINAL1.omega
        (fun n => if n ∈ CARD_1.card X then FUNCT_1.apply b n else x0)
      refine ⟨f, hf, hdf, fun x hx => ?_⟩
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hb.2).mp (hrb.symm ▸ hx)
      rw [hdb] at hn
      rw [FUNCT_1.def3 hf.2]
      refine ⟨n, hdf.symm ▸ hc n hn, ?_⟩
      rw [happf n (hc n hn), ite_eq_left hn]
  · rintro ⟨f, hf, hdf, hsub⟩
    exact XBOOLE_1.th1 (CARD_1.th11 hsub) (CARD_1.th47 ▸ hdf ▸ card_rng_sub_dom hf)

/-- `CARD_3:94` (`Th94`): `X is countable → X ∩ Y is countable`. -/
theorem th94 {X Y : TarskiSet.{u}} (hX : isCountable X) : isCountable (X ∩ Y) :=
  lm2 XBOOLE_1.th17 hX

/-- `CARD_3:95` (`Th95`): `X is countable → X \ Y is countable`. -/
theorem th95 {X Y : TarskiSet.{u}} (hX : isCountable X) : isCountable (X \ Y) :=
  lm2 XBOOLE_1.th36 hX

/-- `CARD_3:96` (`Th96`): every nonempty countable `A` is the range of a `Function of omega, A`. -/
theorem th96 {A : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u})) (hAc : isCountable A) :
    ∃ f, FUNCT_2.isFunctionOf f ORDINAL1.omega A ∧ RELAT_1.rng f = A := by
  obtain ⟨a0, ha0⟩ := exists_mem_of_ne_empty hAne
  obtain ⟨b, hb, _, hdb, hrb⟩ :=
    (WELLORD2.are_equipotent_fun _ _).mp (WELLORD2.are_equipotent_symm (CARD_1.def2 A))
  obtain ⟨f, hf, hdf, happf⟩ := FUNCT_1.sch_Lambda ORDINAL1.omega
    (fun n => if n ∈ CARD_1.card A then FUNCT_1.apply b n else a0)
  have hrng : RELAT_1.rng f = A := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hf.2]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [hdf] at hn; rw [happf n hn]
      rcases Classical.em (n ∈ CARD_1.card A) with h | h
      · rw [ite_eq_left h]; exact hrb ▸ (FUNCT_1.def3 hb.2).mpr ⟨n, hdb.symm ▸ h, rfl⟩
      · rw [ite_eq_right h]; exact ha0
    · intro hy
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hb.2).mp (hrb.symm ▸ hy)
      rw [hdb] at hn
      refine ⟨n, hdf.symm ▸ hAc n hn, ?_⟩
      rw [happf n (hAc n hn), ite_eq_left hn]
  refine ⟨f, ⟨⟨hf, ?_⟩, ⟨fun _ => hdf, fun h0 => (hAne h0).elim⟩⟩, hrng⟩
  intro p hp
  obtain ⟨x, y, rfl⟩ := hf.1 p hp
  exact (ZFMISC_1.def2 _ _ _).mpr
    ⟨x, y, hdf ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩,
     hrng ▸ (RELAT_1.rng_iff f y).mpr ⟨x, hp⟩, rfl⟩

/-- `CARD_3:97` (`Th97`): `x ∈ product f ∧ y ∈ product g → x +* y ∈ product (f +* g)`. -/
theorem th97 {f g x y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hx : x ∈ product f) (hy : y ∈ product g) :
    FUNCT_4.override x y ∈ product (FUNCT_4.override f g) := by
  have hxf := th48 hf hx; have hyf := th48 hg hy
  have ⟨hxd, hxa⟩ := (th9 hf hxf).mp hx
  have ⟨hyd, hya⟩ := (th9 hg hyf).mp hy
  rw [th9 (FUNCT_4.override_isFunction f g) (FUNCT_4.override_isFunction x y)]
  refine ⟨by rw [FUNCT_4.override_dom, FUNCT_4.override_dom, hxd, hyd], fun z hz => ?_⟩
  rw [FUNCT_4.override_dom, XBOOLE_0.def3] at hz
  rcases Classical.em (z ∈ RELAT_1.dom g) with hzg | hnzg
  · rw [FUNCT_4.th13 (f := x) (g := y) (hyd.symm ▸ hzg), FUNCT_4.th13 (f := f) (g := g) hzg]; exact hya z hzg
  · rw [FUNCT_4.th11 (f := x) (g := y) (hyd.symm ▸ hnzg), FUNCT_4.th11 (f := f) (g := g) hnzg]; exact hxa z (hz.resolve_right hnzg)

/-- `CARD_3:98` (`Th98`): `x ∈ product (f +* g) → x | dom g ∈ product g`. -/
theorem th98 {f g x : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hx : x ∈ product (FUNCT_4.override f g)) :
    RELAT_1.restrict x (RELAT_1.dom g) ∈ product g := by
  have hxf := th48 (FUNCT_4.override_isFunction f g) hx
  have ⟨hxd, hxa⟩ := (th9 (FUNCT_4.override_isFunction f g) hxf).mp hx
  rw [th9 hg (FUNCT_1.restrict_isFunction hxf)]
  have hsub : RELAT_1.dom g ⊆ RELAT_1.dom x := by
    rw [hxd, FUNCT_4.override_dom]; exact fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz)
  refine ⟨RELAT_1.th62 hsub, fun z hz => ?_⟩
  rw [FUNCT_1.th49 hxf.2 hz]
  have := hxa z (FUNCT_4.override_dom f g ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz))
  rwa [FUNCT_4.th13 hz] at this

/-- `CARD_3:99` (`Th99`): `f tolerates g ∧ x ∈ product (f +* g) → x | dom f ∈ product f`. -/
theorem th99 {f g x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g)
    (htol : PARTFUN1.tolerates f g) (hx : x ∈ product (FUNCT_4.override f g)) :
    RELAT_1.restrict x (RELAT_1.dom f) ∈ product f := by
  have hxf := th48 (FUNCT_4.override_isFunction f g) hx
  have ⟨hxd, hxa⟩ := (th9 (FUNCT_4.override_isFunction f g) hxf).mp hx
  rw [th9 hf (FUNCT_1.restrict_isFunction hxf)]
  have hsub : RELAT_1.dom f ⊆ RELAT_1.dom x := by
    rw [hxd, FUNCT_4.override_dom]; exact XBOOLE_1.th7
  refine ⟨RELAT_1.th62 hsub, fun z hz => ?_⟩
  rw [FUNCT_1.th49 hxf.2 hz]
  have := hxa z (FUNCT_4.override_dom f g ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
  rcases Classical.em (z ∈ RELAT_1.dom g) with hzg | hnzg
  · rw [FUNCT_4.th13 hzg, ← htol z ((XBOOLE_0.def4 _ _ z).mpr ⟨hz, hzg⟩)] at this; exact this
  · rw [FUNCT_4.th11 hnzg] at this; exact this

/-- `CARD_3:100` (`Th100`): `f ∈ S → dom f = dom (product" S)`. -/
theorem th100 {S f : TarskiSet.{u}}
    (hfun : FUNCT_1.isFunctional S) (hcd : withCommonDomain S)
    (hf : FUNCT_1.isFunction f) (hfS : f ∈ S) :
    RELAT_1.dom f = RELAT_1.dom (productInv S) :=
  (lmX hfun hcd hf hfS).trans (def12 S).1.symm

/-- `CARD_3:101` (`Th101`): `f ∈ S ∧ i ∈ dom (product" S) → f.i ∈ (product" S).i`. -/
theorem th101 {S f i : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hfS : f ∈ S) (hi : i ∈ RELAT_1.dom (productInv S)) :
    FUNCT_1.apply f i ∈ FUNCT_1.apply (productInv S) i := by
  rw [(def12 S).2 i hi, def6]
  exact ⟨f, hf, hfS, rfl⟩

/-- `CARD_3:102` (`Th102`): `f ∈ S ∧ i ∈ dom f → f.i ∈ (product" S).i`. -/
theorem th102 {S f i : TarskiSet.{u}}
    (hfun : FUNCT_1.isFunctional S) (hcd : withCommonDomain S)
    (hf : FUNCT_1.isFunction f) (hfS : f ∈ S) (hi : i ∈ RELAT_1.dom f) :
    FUNCT_1.apply f i ∈ FUNCT_1.apply (productInv S) i :=
  th101 hf hfS (th100 hfun hcd hf hfS ▸ hi)

/-- `CARD_3:def 16` (`Def16`): coordinate projection `proj(f, x)`. -/
noncomputable def proj (f x : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (product f) (fun y => FUNCT_1.apply y x)

theorem proj_isFunction (f x : TarskiSet.{u}) :
    FUNCT_1.isFunction (proj f x) := (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def16 (f x : TarskiSet.{u}) :
    RELAT_1.dom (proj f x) = product f ∧
      ∀ y, y ∈ RELAT_1.dom (proj f x) → FUNCT_1.apply (proj f x) y = FUNCT_1.apply y x := by
  have hd : RELAT_1.dom (proj f x) = product f := (PBOOLE.msLambda_isManySortedSet _ _).2
  exact ⟨hd, fun y hy => PBOOLE.msLambda_apply _ (hd ▸ hy)⟩

/-- `CARD_3:103` (`Th103`): `f`-compatible `I`-defined function belongs to `sproduct f`. -/
theorem th103 {I f p : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hfd : RELAT_1.dom f = I)
    (hp : FUNCT_1.isFunction p) (hpd : RELAT_1.dom p ⊆ I)
    (hcomp : FUNCT_1.isCompatible p f) : p ∈ sproduct f :=
  (th49 hf hp).mpr ⟨hfd.symm ▸ hpd, (FUNCT_1.def14_compatible).mp hcomp⟩

/-- `CARD_3:104` (`Th104`): `f`-compatible `I`-defined function extends to `s ∈ product f`. -/
theorem th104 {I f p : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hfd : RELAT_1.dom f = I) (hne : RELAT_1.isEmptyYielding f)
    (hp : FUNCT_1.isFunction p) (hpd : RELAT_1.dom p ⊆ I)
    (hcomp : FUNCT_1.isCompatible p f) :
    ∃ s, s ∈ product f ∧ p ⊆ s :=
  th80 hf hne (th103 hf hfd hp hpd hcomp)

/-- `CARD_3:105` (`Th105`): isomorphic relations preserve finiteness. -/
theorem th105 {R S : TarskiSet.{u}}
    (_hR : RELAT_1.isRelation R) (hS : RELAT_1.isRelation S)
    (hiso : WELLORD1.areIsomorphic R S) (hfin : FINSET_1.isFinite R) :
    FINSET_1.isFinite S := by
  obtain ⟨F, hFfun, hFdom, hFrng, _hFinj, _hFrel⟩ := hiso
  have hSf_fin : FINSET_1.isFinite (RELAT_1.field S) := by
    have hRf_fin : FINSET_1.isFinite (RELAT_1.field R) := by
      have hdom_fin : FINSET_1.isFinite (RELAT_1.dom R) := by
        obtain ⟨g, hg, hdg, happg⟩ := FUNCT_1.sch_Lambda R (fun p => XTUPLE_0.fst p)
        have hsub : RELAT_1.dom R ⊆ RELAT_1.rng g := by
          intro a ha
          obtain ⟨b, hab⟩ := (RELAT_1.dom_iff R a).mp ha
          exact (FUNCT_1.def3 hg.2).mpr ⟨TARSKI.pair a b, hdg.symm ▸ hab,
            ((happg _ hab).trans (XTUPLE_0.fst_pair a b)).symm⟩
        exact FINSET_1.th1 hsub (FINSET_1.th8 hg (hdg.symm ▸ hfin))
      have hrng_fin : FINSET_1.isFinite (RELAT_1.rng R) := by
        obtain ⟨g, hg, hdg, happg⟩ := FUNCT_1.sch_Lambda R (fun p => XTUPLE_0.snd p)
        have hsub : RELAT_1.rng R ⊆ RELAT_1.rng g := by
          intro b hb
          obtain ⟨a, hab⟩ := (RELAT_1.rng_iff R b).mp hb
          exact (FUNCT_1.def3 hg.2).mpr ⟨TARSKI.pair a b, hdg.symm ▸ hab,
            ((happg _ hab).trans (XTUPLE_0.snd_pair a b)).symm⟩
        exact FINSET_1.th1 hsub (FINSET_1.th8 hg (hdg.symm ▸ hfin))
      exact FINSET_1.union_isFinite hdom_fin hrng_fin
    rw [← hFrng]
    exact FINSET_1.th8 hFfun (by rw [hFdom]; exact hRf_fin)
  exact ORDERS_1.th86 hS hSf_fin

/-- `CARD_3:106` (`Th106`): `product" {∅} = ∅`. -/
theorem th106 : productInv (TARSKI.singleton (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) :=
  RELAT_1.th41 (productInv_isFunction _).1 (Or.inl ((def12 _).1.trans th72))

/-- `CARD_3:107` (`Th107`): `f`-compatible `ManySortedSet of I` belongs to `product f`. -/
theorem th107 {I f s : TarskiSet.{u}}
    (hf : PBOOLE.isManySortedSet I f) (hs : PBOOLE.isManySortedSet I s)
    (hcomp : FUNCT_1.isCompatible s f) : s ∈ product f :=
  (th9 hf.1 hs.1).mpr ⟨hs.2.trans hf.2.symm, fun x hx =>
    (FUNCT_1.def14_compatible).mp hcomp x (hs.2.symm ▸ hf.2 ▸ hx)⟩

/-- `CARD_3:def 17` (`down M = M`, as element of `product f`). -/
def down (M : TarskiSet.{u}) : TarskiSet.{u} := M

/-- `CARD_3:108` (`Th108`): for functional `with_common_domain` `X`, `f ∈ X → dom f = DOM X`. -/
theorem th108 {X f : TarskiSet.{u}}
    (hfun : FUNCT_1.isFunctional X) (hcd : withCommonDomain X)
    (hf : FUNCT_1.isFunction f) (hfX : f ∈ X) :
    RELAT_1.dom f = DOM X := lmX hfun hcd hf hfX

/-- `CARD_3:109` (`Th109`): for nonempty functional `X`, `(∀ f ∈ X, x ∈ dom f) → x ∈ DOM X`. -/
theorem th109 {X x : TarskiSet.{u}}
    (hXne : X ≠ (∅ : TarskiSet.{u})) (hfun : FUNCT_1.isFunctional X)
    (hall : ∀ f, FUNCT_1.isFunction f → f ∈ X → x ∈ RELAT_1.dom f) :
    x ∈ DOM X := by
  unfold DOM
  have hL := PBOOLE.msLambda_isManySortedSet X RELAT_1.dom
  have hrne : RELAT_1.rng (PBOOLE.msLambda X RELAT_1.dom) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨f, hf⟩ := exists_mem_of_ne_empty hXne
    intro h0
    have hmem : RELAT_1.dom f ∈ RELAT_1.rng (PBOOLE.msLambda X RELAT_1.dom) :=
      (FUNCT_1.def3 hL.1.2).mpr ⟨f, hL.2.symm ▸ hf, (PBOOLE.msLambda_apply _ hf).symm⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  rw [SETFAM_1.def1 hrne]
  intro Y hY
  obtain ⟨f, hf, rfl⟩ := (FUNCT_1.def3 hL.1.2).mp hY
  rw [hL.2] at hf
  rw [PBOOLE.msLambda_apply _ hf]
  exact hall f (hfun f hf) hf

end CARD_3
