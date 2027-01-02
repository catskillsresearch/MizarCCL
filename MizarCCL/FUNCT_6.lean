/-
Copyright (c) 2026 Catskills Research Company. All rights reserved.
Released under the GNU General Public License, version 3, as described in the file LICENSE.
Authors: Lars Ericson
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.GRFUNC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_5
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.CLASSES1
public import MizarCCL.PBOOLE
public import MizarCCL.CARD_3

/-!
# MizarCCL.FUNCT_6

Lean 4 translation of Mizar article `FUNCT_6`
("Cartesian Product of Functions", Andrzej Trybulec, 1989;
`vendor/mml/funct_6.miz`, index 42 in `mizarccl_translation_order.yaml`).

Covers all 60 theorem slots (`th1`–`th60`; no canceled slots), all 10
definitions (`def1`–`def10`: `SubFuncs`, `doms`, `rngs`, `meet`,
`apply2` `f..(x,y)`, `prodFun` `<:f:>`, `Frege`, `FuncsL` `Funcs(f,X)`,
`FuncsR` `Funcs(X,f)`, `commute`), lemmas `lm1`–`lm5`, and registrations.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace FUNCT_6

private theorem eq_of_mem {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem def10_mp {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}}
    (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hne =>
    h (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => hne ⟨x, hx⟩)

private theorem mem_union_iff {X x : TarskiSet.{u}} :
    x ∈ TARSKI.union X ↔ ∃ Y, x ∈ Y ∧ Y ∈ X :=
  TARSKI.def4 X x

private theorem dotArrow_dom (x y : TarskiSet.{u}) :
    RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x :=
  FUNCOP_1.mapsTo_dom _ _

private theorem dotArrow_apply {x y z : TarskiSet.{u}} (hz : z ∈ TARSKI.singleton x) :
    FUNCT_1.apply (FUNCOP_1.dotArrow x y) z = y :=
  FUNCOP_1.th7 hz

private theorem swapDom_mem_dom {f x y : TarskiSet.{u}} :
    TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_4.swapDom f) ↔ TARSKI.pair y x ∈ RELAT_1.dom f := by
  rw [(FUNCT_4.def2 f).1]
  constructor
  · rintro ⟨a, b, hpeq, hab⟩
    have ⟨hxb, hya⟩ := XTUPLE_0.th1 hpeq
    subst hxb; subst hya; exact hab
  · intro h; exact ⟨y, x, rfl, h⟩

private theorem swapDom_apply_pair {f x y : TarskiSet.{u}}
    (h : TARSKI.pair y x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (FUNCT_4.swapDom f) (TARSKI.pair x y) = FUNCT_1.apply f (TARSKI.pair y x) :=
  (FUNCT_4.def2 f).2 y x h

private theorem swapDom_rng_eq {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : ∀ p, p ∈ RELAT_1.dom f → ∃ a b, p = TARSKI.pair a b) :
    RELAT_1.rng (FUNCT_4.swapDom f) = RELAT_1.rng f := by
  apply def10_mp (FUNCT_4.th41 hf)
  intro v hv
  obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hf.2).mp hv
  obtain ⟨a, b, rfl⟩ := hdom p hp
  exact (FUNCT_1.def3 (FUNCT_4.swapDom_isFunction f).2).mpr
    ⟨TARSKI.pair b a, swapDom_mem_dom.mpr hp, (swapDom_apply_pair hp).symm⟩

private theorem uncurry_dom_pairs (f p : TarskiSet.{u})
    (hp : p ∈ RELAT_1.dom (FUNCT_5.uncurry f)) : ∃ a b, p = TARSKI.pair a b := by
  obtain ⟨a, _, b, hpeq, _, _, _, _⟩ := ((FUNCT_5.def2 f).1 p).mp hp
  exact ⟨a, b, hpeq⟩

/-! ## Currying, uncurrying, and `Funcs`/`PFuncs` (`Th1`–`Th17`) -/

/-- `FUNCT_6:1` (`Th1`): `product f ⊆ Funcs(dom f, Union f)`. -/
theorem th1 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_3.product f ⊆ FUNCT_2.Funcs (RELAT_1.dom f) (CARD_3.Union f) := fun x hx => by
  obtain ⟨g, hg, hgx, hdom, happ⟩ := (CARD_3.def5 hf x).mp hx
  rw [hgx, FUNCT_2.def2]
  refine ⟨g, hg, rfl, hdom, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
  rw [hdom] at hy
  exact mem_union_iff.mpr ⟨FUNCT_1.apply f y, happ y hy, (FUNCT_1.def3 hf.2).mpr ⟨y, hy, rfl⟩⟩

/-- `FUNCT_6:2` (`Th2`): `x ∈ dom ~f → ∃ y z, x = [y, z]`. -/
theorem th2 {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (FUNCT_4.swapDom f)) :
    ∃ y z, x = TARSKI.pair y z := by
  obtain ⟨a, b, h, _⟩ := ((FUNCT_4.def2 f).1 x).mp hx
  exact ⟨b, a, h⟩

/-- `FUNCT_6:3` (`Th3`): `~([:X, Y:] --> z) = [:Y, X:] --> z`. -/
theorem th3 (X Y z : TarskiSet.{u}) :
    FUNCT_4.swapDom (FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z) =
      FUNCOP_1.mapsTo (ZFMISC_1.product Y X) z := by
  have hdom : RELAT_1.dom (FUNCT_4.swapDom (FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z)) =
      RELAT_1.dom (FUNCOP_1.mapsTo (ZFMISC_1.product Y X) z) := by
    rw [FUNCOP_1.mapsTo_dom]
    apply eq_of_mem; intro p; constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := th2 hp
      have hba : TARSKI.pair b a ∈ ZFMISC_1.product X Y := by
        have := swapDom_mem_dom.mp hp; rwa [FUNCOP_1.mapsTo_dom] at this
      have ⟨hb, ha⟩ := ZFMISC_1.th87.mp hba
      exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
    · intro hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact swapDom_mem_dom.mpr (by rw [FUNCOP_1.mapsTo_dom]; exact ZFMISC_1.th87.mpr ⟨hb, ha⟩)
  apply FUNCT_1.th2 (FUNCT_4.swapDom_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _) hdom
  intro p hp
  obtain ⟨a, b, rfl⟩ := th2 hp
  have hba : TARSKI.pair b a ∈ RELAT_1.dom (FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z) :=
    swapDom_mem_dom.mp hp
  have hab : TARSKI.pair a b ∈ ZFMISC_1.product Y X := by
    rw [hdom, FUNCOP_1.mapsTo_dom] at hp; exact hp
  have hba' : TARSKI.pair b a ∈ ZFMISC_1.product X Y := by rwa [FUNCOP_1.mapsTo_dom] at hba
  rw [swapDom_apply_pair hba, FUNCOP_1.th7 hba', FUNCOP_1.th7 hab]

/-- `FUNCT_6:4` (`Th4`): `curry f = curry' ~f ∧ uncurry f = ~uncurry' f`. -/
theorem th4 {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) :
    FUNCT_5.curry f = FUNCT_5.curry' (FUNCT_4.swapDom f) ∧
      FUNCT_5.uncurry f = FUNCT_4.swapDom (FUNCT_5.uncurry' f) := by
  constructor
  · rw [FUNCT_5.def3]
    have hdom : RELAT_1.dom (FUNCT_5.curry f) = RELAT_1.dom (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_4.swapDom f))) := by
      rw [(FUNCT_5.def1 f).1, (FUNCT_5.def1 _).1]
      apply eq_of_mem; intro x
      rw [XTUPLE_0.def4, XTUPLE_0.def4]
      constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, ?_⟩
      · exact swapDom_mem_dom.mpr (swapDom_mem_dom.mpr hy)
      · exact swapDom_mem_dom.mp (swapDom_mem_dom.mp hy)
    apply FUNCT_1.th2 (FUNCT_5.curry_isFunction f) (FUNCT_5.curry_isFunction _) hdom
    intro x hx
    have h1 := (FUNCT_5.def1 f).2 x ((FUNCT_5.def1 f).1 ▸ hx)
    have h2 := (FUNCT_5.def1 (FUNCT_4.swapDom (FUNCT_4.swapDom f))).2 x ((FUNCT_5.def1 _).1 ▸ hdom ▸ hx)
    obtain ⟨g1, hg1, heq1, hd1, ha1⟩ := h1
    obtain ⟨g2, hg2, heq2, hd2, ha2⟩ := h2
    rw [heq1, heq2]
    have hdg : RELAT_1.dom g1 = RELAT_1.dom g2 := by
      apply eq_of_mem; intro y
      rw [hd1, hd2, FUNCT_5.currySliceDom_iff, FUNCT_5.currySliceDom_iff]
      exact ⟨fun h => swapDom_mem_dom.mpr (swapDom_mem_dom.mpr h),
             fun h => swapDom_mem_dom.mp (swapDom_mem_dom.mp h)⟩
    apply FUNCT_1.th2 hg1 hg2 hdg
    intro y hy
    have hxy : TARSKI.pair x y ∈ RELAT_1.dom f := (FUNCT_5.currySliceDom_iff f x y).mp (hd1 ▸ hy)
    rw [ha1 y hy, ha2 y (hdg ▸ hy)]
    rw [swapDom_apply_pair (swapDom_mem_dom.mpr hxy), swapDom_apply_pair hxy]
  · rw [FUNCT_5.def4]
    have hdom : RELAT_1.dom (FUNCT_5.uncurry f) = RELAT_1.dom (FUNCT_4.swapDom (FUNCT_4.swapDom (FUNCT_5.uncurry f))) := by
      apply eq_of_mem; intro p; constructor
      · intro hp
        obtain ⟨x, y, rfl⟩ := uncurry_dom_pairs f p hp
        exact swapDom_mem_dom.mpr (swapDom_mem_dom.mpr hp)
      · intro hp
        obtain ⟨a, b, rfl⟩ := th2 hp
        exact swapDom_mem_dom.mp (swapDom_mem_dom.mp hp)
    apply FUNCT_1.th2 (FUNCT_5.uncurry_isFunction f) (FUNCT_4.swapDom_isFunction _) hdom
    intro p hp
    obtain ⟨x, y, rfl⟩ := uncurry_dom_pairs f p hp
    rw [swapDom_apply_pair (swapDom_mem_dom.mpr hp), swapDom_apply_pair hp]

/-- `FUNCT_6:5` (`Th5`): `[:X, Y:] ≠ ∅ → curry ([:X, Y:] --> z) = X --> (Y --> z) ∧ curry' ([:X, Y:] --> z) = Y --> (X --> z)`. -/
theorem th5 {X Y z : TarskiSet.{u}} (hne : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u})) :
    FUNCT_5.curry (FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z) = FUNCOP_1.mapsTo X (FUNCOP_1.mapsTo Y z) ∧
      FUNCT_5.curry' (FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z) = FUNCOP_1.mapsTo Y (FUNCOP_1.mapsTo X z) := by
  have ⟨hX, hY⟩ : X ≠ (∅ : TarskiSet.{u}) ∧ Y ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hne
    obtain ⟨a, b, ha, hb, _⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact ⟨fun h => (XBOOLE_0.empty_iff a).mp (h ▸ ha), fun h => (XBOOLE_0.empty_iff b).mp (h ▸ hb)⟩
  have hmain : ∀ A B : TarskiSet.{u}, A ≠ (∅ : TarskiSet.{u}) → B ≠ (∅ : TarskiSet.{u}) →
      FUNCT_5.curry (FUNCOP_1.mapsTo (ZFMISC_1.product A B) z) = FUNCOP_1.mapsTo A (FUNCOP_1.mapsTo B z) := by
    intro A B _ hB
    have hdom : RELAT_1.dom (FUNCT_5.curry (FUNCOP_1.mapsTo (ZFMISC_1.product A B) z)) =
        RELAT_1.dom (FUNCOP_1.mapsTo A (FUNCOP_1.mapsTo B z)) := by
      rw [(FUNCT_5.def1 _).1, FUNCOP_1.mapsTo_dom, FUNCOP_1.mapsTo_dom]
      apply eq_of_mem; intro x
      rw [XTUPLE_0.def4]
      constructor
      · rintro ⟨y, hy⟩; exact (ZFMISC_1.th87.mp hy).1
      · intro hx; obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hB
        exact ⟨y, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩
    apply FUNCT_1.th2 (FUNCT_5.curry_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _) hdom
    intro x hx
    have hxA : x ∈ A := by rwa [hdom, FUNCOP_1.mapsTo_dom] at hx
    obtain ⟨g, hg, heq, hdg, hag⟩ := (FUNCT_5.def1 _).2 x ((FUNCT_5.def1 _).1 ▸ hx)
    rw [heq, FUNCOP_1.th7 hxA]
    have hd : RELAT_1.dom g = RELAT_1.dom (FUNCOP_1.mapsTo B z) := by
      rw [FUNCOP_1.mapsTo_dom]; apply eq_of_mem; intro y
      rw [hdg, FUNCT_5.currySliceDom_iff, FUNCOP_1.mapsTo_dom, ZFMISC_1.th87]
      exact ⟨And.right, fun hy => ⟨hxA, hy⟩⟩
    apply FUNCT_1.th2 hg (FUNCOP_1.mapsTo_isFunction _ _) hd
    intro y hy
    have hyB : y ∈ B := by rwa [hd, FUNCOP_1.mapsTo_dom] at hy
    rw [hag y hy, FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨hxA, hyB⟩), FUNCOP_1.th7 hyB]
  refine ⟨hmain X Y hX hY, ?_⟩
  rw [FUNCT_5.def3, th3]; exact hmain Y X hY hX

/-- `FUNCT_6:6` (`Th6`): `uncurry (X --> (Y --> z)) = [:X, Y:] --> z ∧ uncurry' (X --> (Y --> z)) = [:Y, X:] --> z`. -/
theorem th6 (X Y z : TarskiSet.{u}) :
    FUNCT_5.uncurry (FUNCOP_1.mapsTo X (FUNCOP_1.mapsTo Y z)) = FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z ∧
      FUNCT_5.uncurry' (FUNCOP_1.mapsTo X (FUNCOP_1.mapsTo Y z)) = FUNCOP_1.mapsTo (ZFMISC_1.product Y X) z := by
  have h1 : FUNCT_5.uncurry (FUNCOP_1.mapsTo X (FUNCOP_1.mapsTo Y z)) = FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z := by
    have hdom : RELAT_1.dom (FUNCT_5.uncurry (FUNCOP_1.mapsTo X (FUNCOP_1.mapsTo Y z))) =
        RELAT_1.dom (FUNCOP_1.mapsTo (ZFMISC_1.product X Y) z) := by
      rw [FUNCOP_1.mapsTo_dom]
      apply eq_of_mem; intro p
      rw [(FUNCT_5.def2 _).1 p]
      constructor
      · rintro ⟨x, g, y, rfl, hx, _, hg, hy⟩
        rw [FUNCOP_1.mapsTo_dom] at hx
        rw [FUNCOP_1.th7 hx] at hg
        rw [hg, FUNCOP_1.mapsTo_dom] at hy
        exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
      · intro hp
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
        refine ⟨x, FUNCOP_1.mapsTo Y z, y, rfl, ?_, FUNCOP_1.mapsTo_isFunction Y z, ?_, ?_⟩
        · rw [FUNCOP_1.mapsTo_dom]; exact hx
        · exact (FUNCOP_1.th7 hx).symm
        · rw [FUNCOP_1.mapsTo_dom]; exact hy
    apply FUNCT_1.th2 (FUNCT_5.uncurry_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _) hdom
    intro p hp
    have hpP : p ∈ ZFMISC_1.product X Y := by rwa [hdom, FUNCOP_1.mapsTo_dom] at hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpP
    have hgx : FUNCOP_1.mapsTo Y z = FUNCT_1.apply (FUNCOP_1.mapsTo X (FUNCOP_1.mapsTo Y z)) x :=
      (FUNCOP_1.th7 hx).symm
    have hu := FUNCT_5.th38 (FUNCOP_1.mapsTo_isFunction Y z) (by rw [FUNCOP_1.mapsTo_dom]; exact hx) hgx (by rw [FUNCOP_1.mapsTo_dom]; exact hy)
    rw [hu.2.1, FUNCOP_1.th7 hy, FUNCOP_1.th7 hpP]
  refine ⟨h1, ?_⟩
  rw [FUNCT_5.def4, h1, th3]

/-- `FUNCT_6:7` (`Th7`): `x ∈ dom f ∧ g = f.x → rng g ⊆ rng uncurry f ∧ rng g ⊆ rng uncurry' f`. -/
theorem th7 {f g x : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hx : x ∈ RELAT_1.dom f) (hgx : g = FUNCT_1.apply f x) :
    RELAT_1.rng g ⊆ RELAT_1.rng (FUNCT_5.uncurry f) ∧
      RELAT_1.rng g ⊆ RELAT_1.rng (FUNCT_5.uncurry' f) := by
  have h1 : RELAT_1.rng g ⊆ RELAT_1.rng (FUNCT_5.uncurry f) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    have hu := FUNCT_5.th38 hg hx hgx hy
    exact (FUNCT_1.def3 (FUNCT_5.uncurry_isFunction f).2).mpr ⟨TARSKI.pair x y, hu.1, hu.2.1.symm⟩
  refine ⟨h1, fun z hz => ?_⟩
  rw [FUNCT_5.def4, swapDom_rng_eq (FUNCT_5.uncurry_isFunction f) (uncurry_dom_pairs f)]
  exact h1 z hz

/-- `FUNCT_6:8` (`Th8`): domain and range of `uncurry (X --> f)` and `uncurry' (X --> f)`. -/
theorem th8 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (X : TarskiSet.{u}) :
    RELAT_1.dom (FUNCT_5.uncurry (FUNCOP_1.mapsTo X f)) = ZFMISC_1.product X (RELAT_1.dom f) ∧
      RELAT_1.rng (FUNCT_5.uncurry (FUNCOP_1.mapsTo X f)) ⊆ RELAT_1.rng f ∧
      RELAT_1.dom (FUNCT_5.uncurry' (FUNCOP_1.mapsTo X f)) = ZFMISC_1.product (RELAT_1.dom f) X ∧
      RELAT_1.rng (FUNCT_5.uncurry' (FUNCOP_1.mapsTo X f)) ⊆ RELAT_1.rng f := by
  have hd1 : RELAT_1.dom (FUNCT_5.uncurry (FUNCOP_1.mapsTo X f)) = ZFMISC_1.product X (RELAT_1.dom f) := by
    apply eq_of_mem; intro p
    rw [(FUNCT_5.def2 _).1 p]
    constructor
    · rintro ⟨x, g, y, rfl, hx, _, hgx, hy⟩
      rw [FUNCOP_1.mapsTo_dom] at hx
      rw [FUNCOP_1.th7 hx] at hgx; rw [hgx] at hy
      exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
    · intro hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ⟨x, f, y, rfl, by rw [FUNCOP_1.mapsTo_dom]; exact hx, hf, (FUNCOP_1.th7 hx).symm, hy⟩
  have hr1 : RELAT_1.rng (FUNCT_5.uncurry (FUNCOP_1.mapsTo X f)) ⊆ RELAT_1.rng f := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.uncurry_isFunction _).2).mp hz
    rw [hd1] at hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    have hu := FUNCT_5.th38 hf (by rw [FUNCOP_1.mapsTo_dom]; exact hx) (FUNCOP_1.th7 hx).symm hy
    rw [hu.2.1]
    exact (FUNCT_1.def3 hf.2).mpr ⟨y, hy, rfl⟩
  have hd2 : RELAT_1.dom (FUNCT_5.uncurry' (FUNCOP_1.mapsTo X f)) = ZFMISC_1.product (RELAT_1.dom f) X := by
    rw [FUNCT_5.def4]
    apply eq_of_mem; intro p; constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := th2 hp
      have hba : TARSKI.pair b a ∈ ZFMISC_1.product X (RELAT_1.dom f) := hd1 ▸ swapDom_mem_dom.mp hp
      have ⟨hb, ha⟩ := ZFMISC_1.th87.mp hba
      exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
    · intro hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact swapDom_mem_dom.mpr (hd1.symm ▸ ZFMISC_1.th87.mpr ⟨hb, ha⟩)
  have hr2 : RELAT_1.rng (FUNCT_5.uncurry' (FUNCOP_1.mapsTo X f)) ⊆ RELAT_1.rng f := by
    rw [FUNCT_5.def4, swapDom_rng_eq (FUNCT_5.uncurry_isFunction _) (uncurry_dom_pairs _)]; exact hr1
  exact ⟨hd1, hr1, hd2, hr2⟩

/-- `FUNCT_6:9` (`Th9`): `X ≠ ∅ → rng uncurry (X --> f) = rng f ∧ rng uncurry' (X --> f) = rng f`. -/
theorem th9 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hX : X ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (FUNCT_5.uncurry (FUNCOP_1.mapsTo X f)) = RELAT_1.rng f ∧
      RELAT_1.rng (FUNCT_5.uncurry' (FUNCOP_1.mapsTo X f)) = RELAT_1.rng f := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hX
  have h7 := th7 hf (by rw [FUNCOP_1.mapsTo_dom]; exact hx) (FUNCOP_1.th7 hx).symm
  have h8 := th8 hf X
  exact ⟨def10_mp h8.2.1 h7.1, def10_mp h8.2.2.2 h7.2⟩

/-- `FUNCT_6:10` (`Th10`): `[:X, Y:] ≠ ∅ ∧ f ∈ Funcs([:X, Y:], Z) → curry f ∈ Funcs(X, Funcs(Y, Z)) ∧ curry' f ∈ Funcs(Y, Funcs(X, Z))`. -/
theorem th10 {f X Y Z : TarskiSet.{u}}
    (hne : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) :
    FUNCT_5.curry f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z) ∧
      FUNCT_5.curry' f ∈ FUNCT_2.Funcs Y (FUNCT_2.Funcs X Z) := by
  obtain ⟨f', hf', hff, hdom, hrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
  rw [hff]

  have h2 : RELAT_1.dom (FUNCT_5.curry f') = X ∧ RELAT_1.dom (FUNCT_5.curry' f') = Y := by
    have ⟨hX, hY⟩ : X ≠ (∅ : TarskiSet.{u}) ∧ Y ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨p, hp⟩ := exists_mem_of_ne_empty hne
      obtain ⟨a, b, ha, hb, _⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ⟨fun h => (XBOOLE_0.empty_iff a).mp (h ▸ ha), fun h => (XBOOLE_0.empty_iff b).mp (h ▸ hb)⟩
    have hA : RELAT_1.dom (FUNCT_5.curry f') = X := by
      rw [(FUNCT_5.def1 f').1, hdom]
      apply eq_of_mem; intro x; rw [XTUPLE_0.def4]
      exact ⟨fun ⟨y, hy⟩ => (ZFMISC_1.th87.mp hy).1,
             fun hx => by obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hY; exact ⟨y, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩
    have hB : RELAT_1.dom (FUNCT_5.curry' f') = Y := by
      rw [FUNCT_5.def3, (FUNCT_5.def1 _).1]
      apply eq_of_mem; intro y; rw [XTUPLE_0.def4]
      exact ⟨fun ⟨x, hx⟩ => (ZFMISC_1.th87.mp (hdom ▸ swapDom_mem_dom.mp hx)).2,
             fun hy => by obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hX
                          exact ⟨x, swapDom_mem_dom.mpr (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)⟩⟩
    exact ⟨hA, hB⟩
  constructor
  · rw [FUNCT_2.def2]
    refine ⟨FUNCT_5.curry f', FUNCT_5.curry_isFunction f', rfl, h2.1, fun w hw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.curry_isFunction f').2).mp hw
    have hxX : x ∈ X := h2.1 ▸ hx
    obtain ⟨g, hg, heq, hdg, hag⟩ := (FUNCT_5.def1 f').2 x ((FUNCT_5.def1 f').1 ▸ hx)
    rw [heq, FUNCT_2.def2]
    have hdgY : RELAT_1.dom g = Y := by
      apply eq_of_mem; intro y; rw [hdg, FUNCT_5.currySliceDom_iff, hdom, ZFMISC_1.th87]
      exact ⟨And.right, fun hy => ⟨hxX, hy⟩⟩
    refine ⟨g, hg, rfl, hdgY, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    rw [hag y hy]
    exact hrng _ ((FUNCT_1.def3 hf'.2).mpr ⟨TARSKI.pair x y, (FUNCT_5.currySliceDom_iff f' x y).mp (hdg ▸ hy), rfl⟩)
  · rw [FUNCT_2.def2]
    refine ⟨FUNCT_5.curry' f', FUNCT_5.curry'_isFunction f', rfl, h2.2, fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.curry'_isFunction f').2).mp hw
    have hyY : y ∈ Y := h2.2 ▸ hy
    rw [FUNCT_5.def3] at hy ⊢
    obtain ⟨g, hg, heq, hdg, hag⟩ := (FUNCT_5.def1 (FUNCT_4.swapDom f')).2 y ((FUNCT_5.def1 _).1 ▸ hy)
    rw [heq, FUNCT_2.def2]
    have hdgX : RELAT_1.dom g = X := by
      apply eq_of_mem; intro x; rw [hdg, FUNCT_5.currySliceDom_iff, swapDom_mem_dom, hdom, ZFMISC_1.th87]
      exact ⟨And.left, fun hx => ⟨hx, hyY⟩⟩
    refine ⟨g, hg, rfl, hdgX, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    have hxy : TARSKI.pair x y ∈ RELAT_1.dom f' := swapDom_mem_dom.mp ((FUNCT_5.currySliceDom_iff _ y x).mp (hdg ▸ hx))
    rw [hag x hx, swapDom_apply_pair hxy]
    exact hrng _ ((FUNCT_1.def3 hf'.2).mpr ⟨TARSKI.pair x y, hxy, rfl⟩)

/-- `FUNCT_6:11` (`Th11`): `f ∈ Funcs(X, Funcs(Y, Z)) → uncurry f ∈ Funcs([:X, Y:], Z) ∧ uncurry' f ∈ Funcs([:Y, X:], Z)`. -/
theorem th11 {f X Y Z : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) :
    FUNCT_5.uncurry f ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z ∧
      FUNCT_5.uncurry' f ∈ FUNCT_2.Funcs (ZFMISC_1.product Y X) Z := by
  obtain ⟨f', hf', hff, hdom, hrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
  rw [hff]
  have hd1 : RELAT_1.dom (FUNCT_5.uncurry f') = ZFMISC_1.product X Y := by
    apply eq_of_mem; intro p; rw [(FUNCT_5.def2 f').1 p]
    constructor
    · rintro ⟨x, g, y, rfl, hx, _, hgx, hy⟩
      have hgm : g ∈ FUNCT_2.Funcs Y Z := hrng g ((FUNCT_1.def3 hf'.2).mpr ⟨x, hx, hgx⟩)
      obtain ⟨g', _, hgg, hdg', _⟩ := (FUNCT_2.def2 _ _ g).mp hgm
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ hx, hdg' ▸ hgg ▸ hy⟩
    · intro hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      have hgm : FUNCT_1.apply f' x ∈ FUNCT_2.Funcs Y Z :=
        hrng _ ((FUNCT_1.def3 hf'.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩)
      obtain ⟨g, hg, hfg, hdg, _⟩ := (FUNCT_2.def2 _ _ _).mp hgm
      exact ⟨x, g, y, rfl, hdom.symm ▸ hx, hg, hfg.symm, hdg.symm ▸ hy⟩
  have hr1 : RELAT_1.rng (FUNCT_5.uncurry f') ⊆ Z := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.uncurry_isFunction f').2).mp hz
    obtain ⟨x, g, y, rfl, hx, _, hgx, hy⟩ := ((FUNCT_5.def2 f').1 p).mp hp
    have hgm : g ∈ FUNCT_2.Funcs Y Z := hrng g ((FUNCT_1.def3 hf'.2).mpr ⟨x, hx, hgx⟩)
    obtain ⟨g', hg', hgg, _, hrg'⟩ := (FUNCT_2.def2 _ _ g).mp hgm
    rw [hgg] at hgx hy
    have hu := FUNCT_5.th38 hg' hx hgx hy
    rw [hu.2.1]
    exact hrg' _ ((FUNCT_1.def3 hg'.2).mpr ⟨y, hy, rfl⟩)
  constructor
  · exact (FUNCT_2.def2 _ _ _).mpr ⟨FUNCT_5.uncurry f', FUNCT_5.uncurry_isFunction f', rfl, hd1, hr1⟩
  · rw [FUNCT_2.def2]
    refine ⟨FUNCT_5.uncurry' f', FUNCT_5.uncurry'_isFunction f', rfl, ?_, ?_⟩
    · rw [FUNCT_5.def4]
      apply eq_of_mem; intro p; constructor
      · intro hp
        obtain ⟨a, b, rfl⟩ := th2 hp
        have ⟨hb, ha⟩ := ZFMISC_1.th87.mp (hd1 ▸ swapDom_mem_dom.mp hp)
        exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
      · intro hp
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
        exact swapDom_mem_dom.mpr (hd1.symm ▸ ZFMISC_1.th87.mpr ⟨hb, ha⟩)
    · rw [FUNCT_5.def4, swapDom_rng_eq (FUNCT_5.uncurry_isFunction f') (uncurry_dom_pairs f')]; exact hr1

/-- `FUNCT_6:12` (`Th12`): converse of `Th10` when `dom f ⊆ [:V1, V2:]`. -/
theorem th12 {f X Y Z V1 V2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hcur : FUNCT_5.curry f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z) ∨
      FUNCT_5.curry' f ∈ FUNCT_2.Funcs Y (FUNCT_2.Funcs X Z))
    (hdom : RELAT_1.dom f ⊆ ZFMISC_1.product V1 V2) :
    f ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z := by
  rcases hcur with h1 | h2
  · have hu := (th11 h1).1
    rwa [(FUNCT_5.th50 hf hdom).1] at hu
  · have hu := (th11 h2).2
    rwa [(FUNCT_5.th50 hf hdom).2] at hu

/-- `FUNCT_6:13` (`Th13`): converse of `Th11` when `rng f ⊆ PFuncs(V1, V2) ∧ dom f = X`. -/
theorem th13 {f X Y Z V1 V2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hunc : FUNCT_5.uncurry f ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z ∨
      FUNCT_5.uncurry' f ∈ FUNCT_2.Funcs (ZFMISC_1.product Y X) Z)
    (hrng : RELAT_1.rng f ⊆ PARTFUN1.PFuncs V1 V2) (hdom : RELAT_1.dom f = X) :
    f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z) := by
  have hu : FUNCT_5.uncurry f ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z := by
    rcases hunc with h | h
    · exact h
    · obtain ⟨u, hu, heq, hdu, hru⟩ := (FUNCT_2.def2 _ _ _).mp h
      rw [(th4 hf).2, FUNCT_2.def2]
      refine ⟨FUNCT_4.swapDom (FUNCT_5.uncurry' f), FUNCT_4.swapDom_isFunction _, rfl, ?_, ?_⟩
      · apply eq_of_mem; intro p; constructor
        · intro hp
          obtain ⟨a, b, rfl⟩ := th2 hp
          have hba : TARSKI.pair b a ∈ ZFMISC_1.product Y X := hdu ▸ heq ▸ swapDom_mem_dom.mp hp
          have ⟨hb, ha⟩ := ZFMISC_1.th87.mp hba
          exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
        · intro hp
          obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
          exact swapDom_mem_dom.mpr (heq.symm ▸ hdu.symm ▸ ZFMISC_1.th87.mpr ⟨hb, ha⟩)
      · rw [swapDom_rng_eq (FUNCT_5.uncurry'_isFunction f) (fun p hp => th2 hp), heq]; exact hru
  obtain ⟨u, _, heq, hdu, hru⟩ := (FUNCT_2.def2 _ _ _).mp hu
  rw [← heq] at hdu hru
  rw [FUNCT_2.def2]
  refine ⟨f, hf, rfl, hdom, fun w hw => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hw
  have hpf := hrng _ hw
  obtain ⟨g, hg, hfg, _, _⟩ := (PARTFUN1.def3 _ _ _).mp hpf
  rw [hfg, FUNCT_2.def2]
  have hdg : RELAT_1.dom g = Y := by
    apply eq_of_mem; intro y; constructor
    · intro hy
      have hxy : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_5.uncurry f) :=
        ((FUNCT_5.def2 f).1 _).mpr ⟨x, g, y, rfl, hx, hg, hfg.symm, hy⟩
      rw [hdu] at hxy
      exact (ZFMISC_1.th87.mp hxy).2
    · intro hy
      have hxy : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_5.uncurry f) :=
        hdu.symm ▸ ZFMISC_1.th87.mpr ⟨hdom ▸ hx, hy⟩
      obtain ⟨x', g', y', hpeq, _, _, hfg', hy'⟩ := ((FUNCT_5.def2 f).1 _).mp hxy
      have ⟨hxx, hyy⟩ := XTUPLE_0.th1 hpeq
      subst hxx; subst hyy
      have hgg : g = g' := hfg.symm.trans hfg'.symm
      exact hgg ▸ hy'
  refine ⟨g, hg, rfl, hdg, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
  have h38 := FUNCT_5.th38 hg hx hfg.symm hy
  rw [← h38.2.1]
  exact hru _ ((FUNCT_1.def3 (FUNCT_5.uncurry_isFunction f).2).mpr ⟨TARSKI.pair x y, h38.1, rfl⟩)

/-- `FUNCT_6:14` (`Th14`): `f ∈ PFuncs([:X, Y:], Z) → curry f ∈ PFuncs(X, PFuncs(Y, Z)) ∧ curry' f ∈ PFuncs(Y, PFuncs(X, Z))`. -/
theorem th14 {f X Y Z : TarskiSet.{u}}
    (hf : f ∈ PARTFUN1.PFuncs (ZFMISC_1.product X Y) Z) :
    FUNCT_5.curry f ∈ PARTFUN1.PFuncs X (PARTFUN1.PFuncs Y Z) ∧
      FUNCT_5.curry' f ∈ PARTFUN1.PFuncs Y (PARTFUN1.PFuncs X Z) := by
  obtain ⟨f', hf', hff, hdom, hrng⟩ := (PARTFUN1.def3 _ _ f).mp hf
  rw [hff]
  constructor
  · rw [PARTFUN1.def3]
    refine ⟨FUNCT_5.curry f', FUNCT_5.curry_isFunction f', rfl, ?_, ?_⟩
    · rw [(FUNCT_5.def1 f').1]
      intro x hx
      obtain ⟨y, hy⟩ := (XTUPLE_0.def4 _ x).mp hx
      exact (ZFMISC_1.th87.mp (hdom _ hy)).1
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.curry_isFunction f').2).mp hw
      obtain ⟨g, hg, heq, hdg, hag⟩ := (FUNCT_5.def1 f').2 x ((FUNCT_5.def1 f').1 ▸ hx)
      rw [heq, PARTFUN1.def3]
      refine ⟨g, hg, rfl, fun y hy => (ZFMISC_1.th87.mp (hdom _ ((FUNCT_5.currySliceDom_iff f' x y).mp (hdg ▸ hy)))).2, fun z hz => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
      rw [hag y hy]
      exact hrng _ ((FUNCT_1.def3 hf'.2).mpr ⟨TARSKI.pair x y, (FUNCT_5.currySliceDom_iff f' x y).mp (hdg ▸ hy), rfl⟩)
  · rw [PARTFUN1.def3]
    refine ⟨FUNCT_5.curry' f', FUNCT_5.curry'_isFunction f', rfl, ?_, ?_⟩
    · rw [FUNCT_5.def3, (FUNCT_5.def1 _).1]
      intro y hy
      obtain ⟨x, hx⟩ := (XTUPLE_0.def4 _ y).mp hy
      exact (ZFMISC_1.th87.mp (hdom _ (swapDom_mem_dom.mp hx))).2
    · intro w hw
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.curry'_isFunction f').2).mp hw
      rw [FUNCT_5.def3] at hy ⊢
      obtain ⟨g, hg, heq, hdg, hag⟩ := (FUNCT_5.def1 (FUNCT_4.swapDom f')).2 y ((FUNCT_5.def1 _).1 ▸ hy)
      rw [heq, PARTFUN1.def3]
      refine ⟨g, hg, rfl, fun x hx => (ZFMISC_1.th87.mp (hdom _ (swapDom_mem_dom.mp ((FUNCT_5.currySliceDom_iff _ y x).mp (hdg ▸ hx))))).1, fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
      have hxy := swapDom_mem_dom.mp ((FUNCT_5.currySliceDom_iff _ y x).mp (hdg ▸ hx))
      rw [hag x hx, swapDom_apply_pair hxy]
      exact hrng _ ((FUNCT_1.def3 hf'.2).mpr ⟨TARSKI.pair x y, hxy, rfl⟩)

/-- `FUNCT_6:15` (`Th15`): `f ∈ PFuncs(X, PFuncs(Y, Z)) → uncurry f ∈ PFuncs([:X, Y:], Z) ∧ uncurry' f ∈ PFuncs([:Y, X:], Z)`. -/
theorem th15 {f X Y Z : TarskiSet.{u}}
    (hf : f ∈ PARTFUN1.PFuncs X (PARTFUN1.PFuncs Y Z)) :
    FUNCT_5.uncurry f ∈ PARTFUN1.PFuncs (ZFMISC_1.product X Y) Z ∧
      FUNCT_5.uncurry' f ∈ PARTFUN1.PFuncs (ZFMISC_1.product Y X) Z := by
  obtain ⟨f', hf', hff, hdom, hrng⟩ := (PARTFUN1.def3 _ _ f).mp hf
  rw [hff]
  have hd1 : RELAT_1.dom (FUNCT_5.uncurry f') ⊆ ZFMISC_1.product X Y := by
    intro p hp
    obtain ⟨x, g, y, rfl, hx, _, hgx, hy⟩ := ((FUNCT_5.def2 f').1 p).mp hp
    have hgm := hrng g ((FUNCT_1.def3 hf'.2).mpr ⟨x, hx, hgx⟩)
    obtain ⟨g', _, hgg, hdg', _⟩ := (PARTFUN1.def3 _ _ g).mp hgm
    exact ZFMISC_1.th87.mpr ⟨hdom x hx, hdg' y (hgg ▸ hy)⟩
  have hr1 : RELAT_1.rng (FUNCT_5.uncurry f') ⊆ Z := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 (FUNCT_5.uncurry_isFunction f').2).mp hz
    obtain ⟨x, g, y, rfl, hx, _, hgx, hy⟩ := ((FUNCT_5.def2 f').1 p).mp hp
    have hgm := hrng g ((FUNCT_1.def3 hf'.2).mpr ⟨x, hx, hgx⟩)
    obtain ⟨g', hg', hgg, _, hrg'⟩ := (PARTFUN1.def3 _ _ g).mp hgm
    rw [hgg] at hgx hy
    have h38 := FUNCT_5.th38 hg' hx hgx hy
    rw [h38.2.1]
    exact hrg' _ ((FUNCT_1.def3 hg'.2).mpr ⟨y, hy, rfl⟩)
  constructor
  · exact (PARTFUN1.def3 _ _ _).mpr ⟨FUNCT_5.uncurry f', FUNCT_5.uncurry_isFunction f', rfl, hd1, hr1⟩
  · rw [PARTFUN1.def3]
    refine ⟨FUNCT_5.uncurry' f', FUNCT_5.uncurry'_isFunction f', rfl, ?_, ?_⟩
    · rw [FUNCT_5.def4]
      intro p hp
      obtain ⟨a, b, rfl⟩ := th2 hp
      have ⟨hb, ha⟩ := ZFMISC_1.th87.mp (hd1 _ (swapDom_mem_dom.mp hp))
      exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
    · rw [FUNCT_5.def4, swapDom_rng_eq (FUNCT_5.uncurry_isFunction f') (uncurry_dom_pairs f')]; exact hr1

/-- `FUNCT_6:16` (`Th16`): converse of `Th14` when `dom f ⊆ [:V1, V2:]`. -/
theorem th16 {f X Y Z V1 V2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hcur : FUNCT_5.curry f ∈ PARTFUN1.PFuncs X (PARTFUN1.PFuncs Y Z) ∨
      FUNCT_5.curry' f ∈ PARTFUN1.PFuncs Y (PARTFUN1.PFuncs X Z))
    (hdom : RELAT_1.dom f ⊆ ZFMISC_1.product V1 V2) :
    f ∈ PARTFUN1.PFuncs (ZFMISC_1.product X Y) Z := by
  rcases hcur with h1 | h2
  · have hu := (th15 h1).1
    rwa [(FUNCT_5.th50 hf hdom).1] at hu
  · have hu := (th15 h2).2
    rwa [(FUNCT_5.th50 hf hdom).2] at hu

/-- `FUNCT_6:17` (`Th17`): converse of `Th15` when `rng f ⊆ PFuncs(V1, V2) ∧ dom f ⊆ X`. -/
theorem th17 {f X Y Z V1 V2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hunc : FUNCT_5.uncurry f ∈ PARTFUN1.PFuncs (ZFMISC_1.product X Y) Z ∨
      FUNCT_5.uncurry' f ∈ PARTFUN1.PFuncs (ZFMISC_1.product Y X) Z)
    (hrng : RELAT_1.rng f ⊆ PARTFUN1.PFuncs V1 V2) (hdom : RELAT_1.dom f ⊆ X) :
    f ∈ PARTFUN1.PFuncs X (PARTFUN1.PFuncs Y Z) := by
  have hu : FUNCT_5.uncurry f ∈ PARTFUN1.PFuncs (ZFMISC_1.product X Y) Z := by
    rcases hunc with h | h
    · exact h
    · obtain ⟨u, _, heq, hdu, hru⟩ := (PARTFUN1.def3 _ _ _).mp h
      rw [(th4 hf).2, PARTFUN1.def3]
      refine ⟨FUNCT_4.swapDom (FUNCT_5.uncurry' f), FUNCT_4.swapDom_isFunction _, rfl, ?_, ?_⟩
      · intro p hp
        obtain ⟨a, b, rfl⟩ := th2 hp
        have ⟨hb, ha⟩ := ZFMISC_1.th87.mp (hdu _ (heq ▸ swapDom_mem_dom.mp hp))
        exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
      · rw [swapDom_rng_eq (FUNCT_5.uncurry'_isFunction f) (fun p hp => th2 hp), heq]; exact hru
  obtain ⟨u, _, heq, hdu, hru⟩ := (PARTFUN1.def3 _ _ _).mp hu
  rw [← heq] at hdu hru
  rw [PARTFUN1.def3]
  refine ⟨f, hf, rfl, hdom, fun w hw => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hw
  obtain ⟨g, hg, hfg, _, _⟩ := (PARTFUN1.def3 _ _ _).mp (hrng _ hw)
  rw [hfg, PARTFUN1.def3]
  refine ⟨g, hg, rfl, ?_, ?_⟩
  · intro y hy
    have hxy : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_5.uncurry f) :=
      ((FUNCT_5.def2 f).1 _).mpr ⟨x, g, y, rfl, hx, hg, hfg.symm, hy⟩
    exact (ZFMISC_1.th87.mp (hdu _ hxy)).2
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg.2).mp hz
    have h38 := FUNCT_5.th38 hg hx hfg.symm hy
    rw [← h38.2.1]
    exact hru _ ((FUNCT_1.def3 (FUNCT_5.uncurry_isFunction f).2).mpr ⟨TARSKI.pair x y, h38.1, rfl⟩)

/-! ## `SubFuncs`, `doms`, `rngs`, `meet`, `f..(x,y)`, and `<:f:>` (`Def1`–`Def6`, `Lm1`, `Th18`–`Th35`) -/

/-- `FUNCT_6:def 1` (`Def1`): `SubFuncs X = {x ∈ X | x is Function}`. -/
noncomputable def SubFuncs (X : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep X FUNCT_1.isFunction

theorem def1 (X x : TarskiSet.{u}) :
    x ∈ SubFuncs X ↔ x ∈ X ∧ FUNCT_1.isFunction x :=
  Classical.choose_spec (CLASSES1.sep_exists X FUNCT_1.isFunction) x

/-- `FUNCT_6:18` (`Th18`): `SubFuncs X ⊆ X`. -/
theorem th18 (X : TarskiSet.{u}) : SubFuncs X ⊆ X := fun x hx =>
  ((def1 X x).mp hx).1

/-- `FUNCT_6:19` (`Th19`): `x ∈ f"(SubFuncs rng f) ↔ x ∈ dom f ∧ f.x is Function`. -/
theorem th19 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x : TarskiSet.{u}) :
    x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) ↔
      x ∈ RELAT_1.dom f ∧ FUNCT_1.isFunction (FUNCT_1.apply f x) := by
  rw [FUNCT_1.def7 hf.2, def1]
  exact ⟨fun ⟨hx, _, hfx⟩ => ⟨hx, hfx⟩,
         fun ⟨hx, hfx⟩ => ⟨hx, (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩, hfx⟩⟩

/-- `FUNCT_6:Lm1`: `(∀ x ∈ X, x is Function) → SubFuncs X = X`. -/
theorem lm1 {X : TarskiSet.{u}} (h : ∀ x, x ∈ X → FUNCT_1.isFunction x) :
    SubFuncs X = X :=
  eq_of_mem fun x => by rw [def1]; exact ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩

/-- `FUNCT_6:20` (`Th20`): `SubFuncs` on `∅`, `{f}`, `{f, g}`, `{f, g, h}`. -/
theorem th20 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    SubFuncs (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
      SubFuncs (TARSKI.singleton f) = TARSKI.singleton f ∧
      SubFuncs (TARSKI.upair f g) = TARSKI.upair f g ∧
      SubFuncs (ENUMSET1.enumset3 f g h) = ENUMSET1.enumset3 f g h :=
  ⟨lm1 fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim,
   lm1 fun x hx => (TARSKI.def1 f x).mp hx ▸ hf,
   lm1 fun x hx => by rcases (TARSKI.def2 f g x).mp hx with rfl | rfl <;> assumption,
   lm1 fun x hx => by rcases (ENUMSET1.def1 f g h x).mp hx with h1 | h2 | h3 <;> simp_all⟩

/-- `FUNCT_6:21` (`Th21`): `Y ⊆ SubFuncs X → SubFuncs Y = Y`. -/
theorem th21 {X Y : TarskiSet.{u}} (h : Y ⊆ SubFuncs X) : SubFuncs Y = Y :=
  lm1 fun x hx => ((def1 X x).mp (h x hx)).2

/-- `FUNCT_6:def 2` (`Def2`): `doms f`. -/
noncomputable def doms (f : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)))
    (fun x => XTUPLE_0.proj1 (FUNCT_1.apply f x))

theorem doms_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (doms f) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def2 (f : TarskiSet.{u}) :
    RELAT_1.dom (doms f) = RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) ∧
      ∀ x, x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) →
        FUNCT_1.apply (doms f) x = XTUPLE_0.proj1 (FUNCT_1.apply f x) :=
  ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun _ hx => PBOOLE.msLambda_apply _ hx⟩

/-- `FUNCT_6:def 3` (`Def3`): `rngs f`. -/
noncomputable def rngs (f : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)))
    (fun x => XTUPLE_0.proj2 (FUNCT_1.apply f x))

theorem rngs_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (rngs f) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def3 (f : TarskiSet.{u}) :
    RELAT_1.dom (rngs f) = RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) ∧
      ∀ x, x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) →
        FUNCT_1.apply (rngs f) x = XTUPLE_0.proj2 (FUNCT_1.apply f x) :=
  ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun _ hx => PBOOLE.msLambda_apply _ hx⟩

/-- `FUNCT_6:def 4` (`Def4`): `meet f = meet (rng f)`. -/
noncomputable def meet (f : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (RELAT_1.rng f)

theorem def4 (f : TarskiSet.{u}) : meet f = SETFAM_1.meet (RELAT_1.rng f) := rfl

/-- `FUNCT_6:22` (`Th22`): `x ∈ dom f ∧ g = f.x → x ∈ dom (doms f) ∧ (doms f).x = dom g ∧ x ∈ dom (rngs f) ∧ (rngs f).x = rng g`. -/
theorem th22 {f g x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hx : x ∈ RELAT_1.dom f) (hgx : g = FUNCT_1.apply f x) :
    x ∈ RELAT_1.dom (doms f) ∧ FUNCT_1.apply (doms f) x = RELAT_1.dom g ∧
      x ∈ RELAT_1.dom (rngs f) ∧ FUNCT_1.apply (rngs f) x = RELAT_1.rng g := by
  have hxinv : x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) :=
    (th19 hf x).mpr ⟨hx, hgx ▸ hg⟩
  refine ⟨(def2 f).1.symm ▸ hxinv, ?_, (def3 f).1.symm ▸ hxinv, ?_⟩
  · rw [(def2 f).2 x hxinv, ← hgx]; rfl
  · rw [(def3 f).2 x hxinv, ← hgx]; rfl

/-- `FUNCT_6:23` (`Th23`): `doms ∅ = ∅ ∧ rngs ∅ = ∅`. -/
theorem th23 : doms (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
    rngs (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hinv : RELAT_1.invimage (∅ : TarskiSet.{u}) (SubFuncs (RELAT_1.rng (∅ : TarskiSet.{u}))) = (∅ : TarskiSet.{u}) :=
    XBOOLE_0.empty_eq fun ⟨x, hx⟩ =>
      (XBOOLE_0.empty_iff x).mp (RELAT_1.th38.1 ▸ ((th19 FUNCT_1.empty_isFunction x).mp hx).1)
  exact ⟨RELAT_1.th41 (doms_isFunction _).1 (Or.inl ((def2 _).1.trans hinv)),
         RELAT_1.th41 (rngs_isFunction _).1 (Or.inl ((def3 _).1.trans hinv))⟩

/-- `FUNCT_6:24` (`Th24`): `doms (X --> f) = X --> dom f ∧ rngs (X --> f) = X --> rng f`. -/
theorem th24 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (X : TarskiSet.{u}) :
    doms (FUNCOP_1.mapsTo X f) = FUNCOP_1.mapsTo X (RELAT_1.dom f) ∧
      rngs (FUNCOP_1.mapsTo X f) = FUNCOP_1.mapsTo X (RELAT_1.rng f) := by
  have hinv : RELAT_1.invimage (FUNCOP_1.mapsTo X f) (SubFuncs (RELAT_1.rng (FUNCOP_1.mapsTo X f))) = X := by
    apply eq_of_mem; intro x
    rw [th19 (FUNCOP_1.mapsTo_isFunction X f) x, FUNCOP_1.mapsTo_dom]
    exact ⟨And.left, fun hx => ⟨hx, by rw [FUNCOP_1.th7 hx]; exact hf⟩⟩
  constructor
  · apply FUNCT_1.th2 (doms_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _)
      ((def2 _).1.trans (hinv.trans (FUNCOP_1.mapsTo_dom _ _).symm))
    intro x hx
    have hxX : x ∈ X := hinv ▸ (def2 _).1 ▸ hx
    rw [(th22 (FUNCOP_1.mapsTo_isFunction X f) hf (by rw [FUNCOP_1.mapsTo_dom]; exact hxX) (FUNCOP_1.th7 hxX).symm).2.1,
        FUNCOP_1.th7 hxX]
  · apply FUNCT_1.th2 (rngs_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _)
      ((def3 _).1.trans (hinv.trans (FUNCOP_1.mapsTo_dom _ _).symm))
    intro x hx
    have hxX : x ∈ X := hinv ▸ (def3 _).1 ▸ hx
    rw [(th22 (FUNCOP_1.mapsTo_isFunction X f) hf (by rw [FUNCOP_1.mapsTo_dom]; exact hxX) (FUNCOP_1.th7 hxX).symm).2.2.2,
        FUNCOP_1.th7 hxX]

/-- `FUNCT_6:25` (`Th25`): `f ≠ ∅ → (x ∈ meet f ↔ ∀ y ∈ dom f, x ∈ f.y)`. -/
theorem th25 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : f ≠ (∅ : TarskiSet.{u})) (x : TarskiSet.{u}) :
    x ∈ meet f ↔ ∀ y, y ∈ RELAT_1.dom f → x ∈ FUNCT_1.apply f y := by
  have hrne : RELAT_1.rng f ≠ (∅ : TarskiSet.{u}) := fun h => hne (RELAT_1.th41 hf.1 (Or.inr h))
  unfold meet
  rw [SETFAM_1.def1 hrne]
  constructor
  · intro hall y hy; exact hall _ ((FUNCT_1.def3 hf.2).mpr ⟨y, hy, rfl⟩)
  · intro hall Y hY
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hf.2).mp hY
    exact hall y hy

/-- `FUNCT_6:26` (`Th26`): `Union (∅ --> Y) = ∅ ∧ meet (∅ --> Y) = ∅`. -/
theorem th26 (Y : TarskiSet.{u}) :
    CARD_3.Union (FUNCOP_1.mapsTo (∅ : TarskiSet.{u}) Y) = (∅ : TarskiSet.{u}) ∧
      meet (FUNCOP_1.mapsTo (∅ : TarskiSet.{u}) Y) = (∅ : TarskiSet.{u}) := by
  unfold CARD_3.Union meet
  rw [(FUNCOP_1.th10 Y).2]
  exact ⟨ZFMISC_1.th2, SETFAM_1.th1⟩

/-- `FUNCT_6:27` (`Th27`): `X ≠ ∅ → Union (X --> Y) = Y ∧ meet (X --> Y) = Y`. -/
theorem th27 {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) (Y : TarskiSet.{u}) :
    CARD_3.Union (FUNCOP_1.mapsTo X Y) = Y ∧ meet (FUNCOP_1.mapsTo X Y) = Y := by
  unfold CARD_3.Union meet
  rw [FUNCOP_1.th8 hX]
  exact ⟨ZFMISC_1.th25, SETFAM_1.th10⟩

/-- `FUNCT_6:def 5` (`Def5`): `f..(x, y) = (uncurry f).(x, y)`. -/
noncomputable def apply2 (f x y : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x y)

theorem def5 (f x y : TarskiSet.{u}) :
    apply2 f x y = FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x y) := rfl

/-- `FUNCT_6:28` (`Th28`): `x ∈ X ∧ y ∈ dom f → (X --> f)..(x, y) = f.y`. -/
theorem th28 {f X x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ X) (hy : y ∈ RELAT_1.dom f) :
    apply2 (FUNCOP_1.mapsTo X f) x y = FUNCT_1.apply f y :=
  (FUNCT_5.th38 hf (by rw [FUNCOP_1.mapsTo_dom]; exact hx) (FUNCOP_1.th7 hx).symm hy).2.1

/-- `FUNCT_6:def 6` (`Def6`): `<:f:> = curry ((uncurry' f) | [:meet (doms f), dom f:])`. -/
noncomputable def prodFun (f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_5.curry (RELAT_1.restrict (FUNCT_5.uncurry' f) (ZFMISC_1.product (meet (doms f)) (RELAT_1.dom f)))

theorem prodFun_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (prodFun f) :=
  FUNCT_5.curry_isFunction _

theorem def6 (f : TarskiSet.{u}) :
    prodFun f = FUNCT_5.curry (RELAT_1.restrict (FUNCT_5.uncurry' f) (ZFMISC_1.product (meet (doms f)) (RELAT_1.dom f))) := rfl

/-- `FUNCT_6:29` (`Th29`): `dom <:f:> = meet (doms f) ∧ rng <:f:> ⊆ product (rngs f)`. -/
theorem th29 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.dom (prodFun f) = meet (doms f) ∧ RELAT_1.rng (prodFun f) ⊆ CARD_3.product (rngs f) := by
  let R := RELAT_1.restrict (FUNCT_5.uncurry' f) (ZFMISC_1.product (meet (doms f)) (RELAT_1.dom f))
  have hR : FUNCT_1.isFunction R := FUNCT_1.restrict_isFunction (FUNCT_5.uncurry'_isFunction f)
  have hd : RELAT_1.dom (prodFun f) = meet (doms f) := by
    unfold prodFun
    rw [(FUNCT_5.def1 R).1]
    apply eq_of_mem; intro x; rw [XTUPLE_0.def4]; constructor
    · rintro ⟨y, hy⟩
      rw [RELAT_1.th61, XBOOLE_0.def4] at hy
      exact (ZFMISC_1.th87.mp hy.2).1
    · intro hx
      have hdne : doms f ≠ (∅ : TarskiSet.{u}) := by
        intro h0
        have hm0 : meet (doms f) = (∅ : TarskiSet.{u}) := by
          unfold meet; rw [h0, RELAT_1.th38.2]; exact SETFAM_1.th1
        exact (XBOOLE_0.empty_iff x).mp (hm0 ▸ hx)
      have hdomne : RELAT_1.dom (doms f) ≠ (∅ : TarskiSet.{u}) := fun h =>
        hdne (RELAT_1.th41 (doms_isFunction f).1 (Or.inl h))
      obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hdomne
      have hyinv : y ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def2 f).1 ▸ hy
      have ⟨hyf, hfy⟩ := (th19 hf y).mp hyinv
      have hxin : x ∈ RELAT_1.dom (FUNCT_1.apply f y) := by
        have := ((th25 (doms_isFunction f) hdne x).mp hx) y hy
        rwa [(th22 hf hfy hyf rfl).2.1] at this
      have hxyu : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_5.uncurry' f) := by
        rw [FUNCT_5.def4, swapDom_mem_dom]
        exact (FUNCT_5.th38 hfy hyf rfl hxin).1
      exact ⟨y, RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hxyu, ZFMISC_1.th87.mpr ⟨hx, hyf⟩⟩⟩
  refine ⟨hd, fun w hw => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (prodFun_isFunction f).2).mp hw
  have hxm : x ∈ meet (doms f) := hd ▸ hx
  obtain ⟨g, hg, heq, hdg, hag⟩ := (FUNCT_5.def1 R).2 x ((FUNCT_5.def1 R).1 ▸ hx)
  rw [show prodFun f = FUNCT_5.curry R from rfl, heq]
  rw [CARD_3.th9 (rngs_isFunction f) hg]
  have hdne : doms f ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hm0 : meet (doms f) = (∅ : TarskiSet.{u}) := by
      unfold meet; rw [h0, RELAT_1.th38.2]; exact SETFAM_1.th1
    exact (XBOOLE_0.empty_iff x).mp (hm0 ▸ hxm)
  have hdomg : RELAT_1.dom g = RELAT_1.dom (rngs f) := by
    rw [(def3 f).1]
    apply eq_of_mem; intro y
    rw [hdg, FUNCT_5.currySliceDom_iff, RELAT_1.th61, XBOOLE_0.def4, ZFMISC_1.th87, FUNCT_5.def4, swapDom_mem_dom, th19 hf y]
    constructor
    · rintro ⟨hu, _, hyf⟩
      obtain ⟨y', g', x', hpeq, _, hg'fun, hg', _⟩ := ((FUNCT_5.def2 f).1 _).mp hu
      have ⟨hyy, _⟩ := XTUPLE_0.th1 hpeq
      subst hyy
      exact ⟨hyf, hg' ▸ hg'fun⟩
    · rintro ⟨hyf, hfy⟩
      have hyd : y ∈ RELAT_1.dom (doms f) := (th22 hf hfy hyf rfl).1
      have hxdom : x ∈ RELAT_1.dom (FUNCT_1.apply f y) := by
        have := ((th25 (doms_isFunction f) hdne x).mp hxm) y hyd
        rwa [(th22 hf hfy hyf rfl).2.1] at this
      exact ⟨(FUNCT_5.th38 hfy hyf rfl hxdom).1, hxm, hyf⟩
  refine ⟨hdomg, fun y hy => ?_⟩
  have hyinv : y ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def3 f).1 ▸ hy
  have ⟨hyf, hfy⟩ := (th19 hf y).mp hyinv
  have hyr := (th22 hf hfy hyf rfl).2.2.2
  have hyd : y ∈ RELAT_1.dom (doms f) := (th22 hf hfy hyf rfl).1
  have hxdom : x ∈ RELAT_1.dom (FUNCT_1.apply f y) := by
    have := ((th25 (doms_isFunction f) hdne x).mp hxm) y hyd
    rwa [(th22 hf hfy hyf rfl).2.1] at this
  have hxyP : TARSKI.pair x y ∈ ZFMISC_1.product (meet (doms f)) (RELAT_1.dom f) :=
    ZFMISC_1.th87.mpr ⟨hxm, hyf⟩
  rw [hag y (hdomg.symm ▸ hy), FUNCT_1.th49 (FUNCT_5.uncurry'_isFunction f).2 hxyP,
      FUNCT_5.def4, swapDom_apply_pair (FUNCT_5.th38 hfy hyf rfl hxdom).1,
      (FUNCT_5.th38 hfy hyf rfl hxdom).2.1, hyr]
  exact (FUNCT_1.def3 hfy.2).mpr ⟨x, hxdom, rfl⟩

/-- `FUNCT_6:30` (`Th30`): `x ∈ dom <:f:> → <:f:>.x is Function`. -/
theorem th30 {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (prodFun f)) :
    FUNCT_1.isFunction (FUNCT_1.apply (prodFun f) x) :=
  FUNCT_5.th30 hx

/-- `FUNCT_6:31` (`Th31`): characterization of `g = <:f:>.x`. -/
theorem th31 {f g x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom (prodFun f)) (hgx : g = FUNCT_1.apply (prodFun f) x) :
    RELAT_1.dom g = RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) ∧
      ∀ y, y ∈ RELAT_1.dom g →
        TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_5.uncurry f) ∧
          FUNCT_1.apply g y = FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair y x) := by
  have hg : FUNCT_1.isFunction g := hgx ▸ th30 hx
  have hgp : g ∈ CARD_3.product (rngs f) :=
    (th29 hf).2 g ((FUNCT_1.def3 (prodFun_isFunction f).2).mpr ⟨x, hx, hgx⟩)
  have hdg : RELAT_1.dom g = RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) :=
    ((CARD_3.th9 (rngs_isFunction f) hg).mp hgp).1.trans (def3 f).1
  refine ⟨hdg, fun y hy => ?_⟩
  have hyinv : y ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := hdg ▸ hy
  have ⟨hyf, hfy⟩ := (th19 hf y).mp hyinv
  have hxm : x ∈ meet (doms f) := (th29 hf).1 ▸ hx
  have hdne : doms f ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hm0 : meet (doms f) = (∅ : TarskiSet.{u}) := by
      unfold meet; rw [h0, RELAT_1.th38.2]; exact SETFAM_1.th1
    exact (XBOOLE_0.empty_iff x).mp (hm0 ▸ hxm)
  have hxdom : x ∈ RELAT_1.dom (FUNCT_1.apply f y) := by
    have := ((th25 (doms_isFunction f) hdne x).mp hxm) y ((th22 hf hfy hyf rfl).1)
    rwa [(th22 hf hfy hyf rfl).2.1] at this
  have h38 := FUNCT_5.th38 hfy hyf rfl hxdom
  refine ⟨h38.1, ?_⟩
  let R := RELAT_1.restrict (FUNCT_5.uncurry' f) (ZFMISC_1.product (meet (doms f)) (RELAT_1.dom f))
  obtain ⟨g', _, heq, _, hag⟩ := (FUNCT_5.def1 R).2 x ((FUNCT_5.def1 R).1 ▸ hx)
  have hgg : g = g' := hgx.trans heq
  rw [hgg, hag y (hgg ▸ hy), FUNCT_1.th49 (FUNCT_5.uncurry'_isFunction f).2
    (ZFMISC_1.th87.mpr ⟨hxm, hyf⟩), FUNCT_5.def4, swapDom_apply_pair h38.1]

/-- `FUNCT_6:32` (`Th32`): `x ∈ dom <:f:> → ∀ g ∈ rng f, x ∈ dom g`. -/
theorem th32 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom (prodFun f)) :
    ∀ g, FUNCT_1.isFunction g → g ∈ RELAT_1.rng f → x ∈ RELAT_1.dom g := by
  intro g hg hgr
  obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hf.2).mp hgr
  have hxm : x ∈ meet (doms f) := (th29 hf).1 ▸ hx
  have hdne : doms f ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hm0 : meet (doms f) = (∅ : TarskiSet.{u}) := by
      unfold meet; rw [h0, RELAT_1.th38.2]; exact SETFAM_1.th1
    exact (XBOOLE_0.empty_iff x).mp (hm0 ▸ hxm)
  have := ((th25 (doms_isFunction f) hdne x).mp hxm) y ((th22 hf hg hy rfl).1)
  rwa [(th22 hf hg hy rfl).2.1] at this

/-- `FUNCT_6:33` (`Th33`): `g ∈ rng f ∧ (∀ g ∈ rng f, x ∈ dom g) → x ∈ dom <:f:>`. -/
theorem th33 {f g x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hg : FUNCT_1.isFunction g) (hgr : g ∈ RELAT_1.rng f)
    (hall : ∀ g', FUNCT_1.isFunction g' → g' ∈ RELAT_1.rng f → x ∈ RELAT_1.dom g') :
    x ∈ RELAT_1.dom (prodFun f) := by
  rw [(th29 hf).1]
  obtain ⟨y0, hy0, hgy0⟩ := (FUNCT_1.def3 hf.2).mp hgr
  have hdne : doms f ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff y0).mp (RELAT_1.th38.1 ▸ h0 ▸ (th22 hf hg hy0 hgy0).1)
  rw [th25 (doms_isFunction f) hdne x]
  intro y hy
  have hyinv : y ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def2 f).1 ▸ hy
  have ⟨hyf, hfy⟩ := (th19 hf y).mp hyinv
  rw [(th22 hf hfy hyf rfl).2.1]
  exact hall _ hfy ((FUNCT_1.def3 hf.2).mpr ⟨y, hyf, rfl⟩)

/-- `FUNCT_6:34` (`Th34`): `x ∈ dom f ∧ g = f.x ∧ y ∈ dom <:f:> ∧ h = <:f:>.y → g.y = h.x`. -/
theorem th34 {f g h x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hg : FUNCT_1.isFunction g)
    (hx : x ∈ RELAT_1.dom f) (hgx : g = FUNCT_1.apply f x)
    (hy : y ∈ RELAT_1.dom (prodFun f)) (hhy : h = FUNCT_1.apply (prodFun f) y) :
    FUNCT_1.apply g y = FUNCT_1.apply h x := by
  have ⟨hdh, hah⟩ := th31 hf hy hhy
  have hxinv : x ∈ RELAT_1.dom h := hdh.symm ▸ (th19 hf x).mpr ⟨hx, hgx ▸ hg⟩
  have hyg : y ∈ RELAT_1.dom g := th32 hf hy g hg ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, hgx⟩)
  rw [(hah x hxinv).2, (FUNCT_5.th38 hg hx hgx hyg).2.1]

/-- `FUNCT_6:35` (`Th35`): `x ∈ dom f ∧ f.x is Function ∧ y ∈ dom <:f:> → f..(x, y) = <:f:>..(y, x)`. -/
theorem th35 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hfx : FUNCT_1.isFunction (FUNCT_1.apply f x))
    (hy : y ∈ RELAT_1.dom (prodFun f)) :
    apply2 f x y = apply2 (prodFun f) y x := by
  have hhy := th30 hy
  have ⟨hdh, hah⟩ := th31 hf hy rfl
  have hxinv : x ∈ RELAT_1.dom (FUNCT_1.apply (prodFun f) y) :=
    hdh.symm ▸ (th19 hf x).mpr ⟨hx, hfx⟩
  unfold apply2
  rw [(FUNCT_5.th38 hhy hy rfl hxinv).2.1, (hah x hxinv).2]

/-! ## `Frege`, product equipotence, `Funcs(f, X)`, `Funcs(X, f)`, and `commute`
(`Def7`–`Def10`, `Lm2`–`Lm5`, `Th36`–`Th60`) -/

/-- `FUNCT_6:def 7` (`Def7`): `Frege f`. -/
noncomputable def Frege (f : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (CARD_3.product (doms f)) (fun g =>
    PBOOLE.msLambda (RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)))
      (fun x => FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x (FUNCT_1.apply g x))))

theorem Frege_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (Frege f) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def7 (f : TarskiSet.{u}) :
    RELAT_1.dom (Frege f) = CARD_3.product (doms f) ∧
      ∀ g, FUNCT_1.isFunction g → g ∈ CARD_3.product (doms f) →
        ∃ h, FUNCT_1.isFunction h ∧ FUNCT_1.apply (Frege f) g = h ∧
          RELAT_1.dom h = RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) ∧
          ∀ x, x ∈ RELAT_1.dom h →
            FUNCT_1.apply h x = FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x (FUNCT_1.apply g x)) := by
  refine ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun g _ hg => ?_⟩
  let h := PBOOLE.msLambda (RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)))
    (fun x => FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x (FUNCT_1.apply g x)))
  have hh := PBOOLE.msLambda_isManySortedSet (RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)))
    (fun x => FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x (FUNCT_1.apply g x)))
  exact ⟨h, hh.1, PBOOLE.msLambda_apply _ hg, hh.2, fun x hx => PBOOLE.msLambda_apply _ (hh.2 ▸ hx)⟩

/-- `FUNCT_6:36` (`Th36`): `g ∈ product (doms f) ∧ x ∈ dom g → (Frege f)..(g, x) = f..(x, g.x)`. -/
theorem th36 {f g x : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hgp : g ∈ CARD_3.product (doms f)) (hx : x ∈ RELAT_1.dom g) :
    apply2 (Frege f) g x = apply2 f x (FUNCT_1.apply g x) := by
  obtain ⟨h, hh, heq, hdh, hah⟩ := (def7 f).2 g hg hgp
  have hxg : x ∈ RELAT_1.dom h := by
    rw [hdh, ← (def2 f).1, ← ((CARD_3.th9 (doms_isFunction f) hg).mp hgp).1]; exact hx
  unfold apply2
  rw [(FUNCT_5.th38 hh ((def7 f).1.symm ▸ hgp) heq.symm hxg).2.1, hah x hxg]

/-- `FUNCT_6:Lm2`: `rng (Frege f) ⊆ product (rngs f)`. -/
theorem lm2 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.rng (Frege f) ⊆ CARD_3.product (rngs f) := by
  intro y hy
  obtain ⟨g, hgdom, rfl⟩ := (FUNCT_1.def3 (Frege_isFunction f).2).mp hy
  have hgp : g ∈ CARD_3.product (doms f) := (def7 f).1 ▸ hgdom
  have hg := CARD_3.th48 (doms_isFunction f) hgp
  obtain ⟨h, hh, heq, hdh, hah⟩ := (def7 f).2 g hg hgp
  rw [heq, CARD_3.th9 (rngs_isFunction f) hh]
  refine ⟨hdh.trans (def3 f).1.symm, fun x hx => ?_⟩
  have hxinv : x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def3 f).1 ▸ hx
  have ⟨hxf, hfx⟩ := (th19 hf x).mp hxinv
  have hxd : x ∈ RELAT_1.dom (doms f) := (def2 f).1.symm ▸ hxinv
  have hgx : FUNCT_1.apply g x ∈ RELAT_1.dom (FUNCT_1.apply f x) := by
    have := ((CARD_3.th9 (doms_isFunction f) hg).mp hgp).2 x hxd
    rwa [(th22 hf hfx hxf rfl).2.1] at this
  rw [hah x (hdh.symm ▸ hxinv), (FUNCT_5.th38 hfx hxf rfl hgx).2.1, (th22 hf hfx hxf rfl).2.2.2]
  exact (FUNCT_1.def3 hfx.2).mpr ⟨FUNCT_1.apply g x, hgx, rfl⟩

/-- `FUNCT_6:37` (`Th37`): pointwise evaluation of `Frege f`. -/
theorem th37 {f g h h9 x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hx : x ∈ RELAT_1.dom f) (hgx : g = FUNCT_1.apply f x)
    (hhp : h ∈ CARD_3.product (doms f)) (hh9 : h9 = FUNCT_1.apply (Frege f) h) :
    FUNCT_1.apply h x ∈ RELAT_1.dom g ∧
      FUNCT_1.apply h9 x = FUNCT_1.apply g (FUNCT_1.apply h x) ∧
      h9 ∈ CARD_3.product (rngs f) := by
  have hh := CARD_3.th48 (doms_isFunction f) hhp
  have h22 := th22 hf hg hx hgx
  have hxin : FUNCT_1.apply h x ∈ RELAT_1.dom g := by
    have := ((CARD_3.th9 (doms_isFunction f) hh).mp hhp).2 x h22.1
    rwa [h22.2.1] at this
  obtain ⟨k, hk, heq, hdk, hak⟩ := (def7 f).2 h hh hhp
  have h9k : h9 = k := hh9.trans heq
  have hxk : x ∈ RELAT_1.dom k := hdk.symm ▸ (def2 f).1 ▸ h22.1
  refine ⟨hxin, ?_, ?_⟩
  · rw [h9k, hak x hxk, (FUNCT_5.th38 hg hx hgx hxin).2.1]
  · exact lm2 hf h9 ((FUNCT_1.def3 (Frege_isFunction f).2).mpr ⟨h, (def7 f).1.symm ▸ hhp, hh9⟩)

/-- `FUNCT_6:Lm3`: `product (rngs f) ⊆ rng (Frege f)`. -/
theorem lm3 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_3.product (rngs f) ⊆ RELAT_1.rng (Frege f) := by
  intro k hk
  have hkf := CARD_3.th48 (rngs_isFunction f) hk
  have ⟨hdk, hak⟩ := (CARD_3.th9 (rngs_isFunction f) hkf).mp hk
  have hex : ∀ x, x ∈ RELAT_1.dom (doms f) →
      ∃ y, y ∈ FUNCT_1.apply (doms f) x ∧ FUNCT_1.apply (FUNCT_1.apply f x) y = FUNCT_1.apply k x := by
    intro x hx
    have hxinv : x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def2 f).1 ▸ hx
    have ⟨hxf, hfx⟩ := (th19 hf x).mp hxinv
    have hkx : FUNCT_1.apply k x ∈ RELAT_1.rng (FUNCT_1.apply f x) := by
      have := hak x ((def3 f).1.symm ▸ hxinv)
      rwa [(th22 hf hfx hxf rfl).2.2.2] at this
    obtain ⟨y, hy, heq⟩ := (FUNCT_1.def3 hfx.2).mp hkx
    exact ⟨y, (th22 hf hfx hxf rfl).2.1.symm ▸ hy, heq.symm⟩
  obtain ⟨g, hg, hdg, hgp⟩ := CLASSES1.sch_NonUniqFuncEx (RELAT_1.dom (doms f))
    (fun x y => y ∈ FUNCT_1.apply (doms f) x ∧ FUNCT_1.apply (FUNCT_1.apply f x) y = FUNCT_1.apply k x) hex
  have hgprod : g ∈ CARD_3.product (doms f) :=
    (CARD_3.th9 (doms_isFunction f) hg).mpr ⟨hdg, fun x hx => (hgp x hx).1⟩
  obtain ⟨h, hh, heq, hdh, hah⟩ := (def7 f).2 g hg hgprod
  have hkh : k = h := by
    apply FUNCT_1.th2 hkf hh (hdk.trans ((def3 f).1.trans hdh.symm))
    intro x hx
    have hxinv : x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def3 f).1 ▸ hdk ▸ hx
    have ⟨hxf, hfx⟩ := (th19 hf x).mp hxinv
    have hxd : x ∈ RELAT_1.dom (doms f) := (def2 f).1.symm ▸ hxinv
    have hgx : FUNCT_1.apply g x ∈ RELAT_1.dom (FUNCT_1.apply f x) :=
      (th22 hf hfx hxf rfl).2.1 ▸ (hgp x hxd).1
    rw [hah x (hdh.symm ▸ hxinv), (FUNCT_5.th38 hfx hxf rfl hgx).2.1, (hgp x hxd).2]
  exact (FUNCT_1.def3 (Frege_isFunction f).2).mpr ⟨g, (def7 f).1.symm ▸ hgprod, hkh.trans heq.symm⟩

/-- `FUNCT_6:38` (`Th38`): `rng (Frege f) = product (rngs f)`. -/
theorem th38 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.rng (Frege f) = CARD_3.product (rngs f) :=
  def10_mp (lm2 hf) (lm3 hf)

/-- `FUNCT_6:39` (`Th39`): when `∅ ∉ rng f`, `Frege f` is one-to-one iff every `g ∈ rng f` is one-to-one. -/
theorem th39 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hne : RELAT_1.isEmptyYielding f) :
    FUNCT_1.isOneToOne (Frege f) ↔ ∀ g, FUNCT_1.isFunction g → g ∈ RELAT_1.rng f → FUNCT_1.isOneToOne g := by
  have hdne : CARD_3.product (doms f) ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hmem0 := (CARD_3.th26 (doms_isFunction f)).mp h0
    obtain ⟨x, hx, heq0⟩ := (FUNCT_1.def3 (doms_isFunction f).2).mp hmem0
    have hxinv : x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def2 f).1 ▸ hx
    have ⟨hxf, hfx⟩ := (th19 hf x).mp hxinv
    have hdx0 : RELAT_1.dom (FUNCT_1.apply f x) = (∅ : TarskiSet.{u}) :=
      (th22 hf hfx hxf rfl).2.1.symm.trans heq0.symm
    have hfx0 : FUNCT_1.apply f x = (∅ : TarskiSet.{u}) := RELAT_1.th41 hfx.1 (Or.inl hdx0)
    exact hne ((FUNCT_1.def3 hf.2).mpr ⟨x, hxf, hfx0.symm⟩)
  constructor
  · intro hinj g hg hgr
    obtain ⟨x, hx, hgx⟩ := (FUNCT_1.def3 hf.2).mp hgr
    rw [FUNCT_1.def4 g]
    intro y1 y2 hy1 hy2 heqy
    obtain ⟨h0, hh0⟩ := exists_mem_of_ne_empty hdne
    have hh0f := CARD_3.th48 (doms_isFunction f) hh0
    have h22 := th22 hf hg hx hgx
    let h1 := FUNCT_4.override h0 (FUNCOP_1.dotArrow x y1)
    let h2 := FUNCT_4.override h0 (FUNCOP_1.dotArrow x y2)
    have hh1 : h1 ∈ CARD_3.product (doms f) :=
      CARD_3.th53 (doms_isFunction f) hh0f (FUNCOP_1.mapsTo_isFunction _ _) hh0
        (CARD_3.th60 (doms_isFunction f) h22.1 (h22.2.1.symm ▸ hy1))
    have hh2 : h2 ∈ CARD_3.product (doms f) :=
      CARD_3.th53 (doms_isFunction f) hh0f (FUNCOP_1.mapsTo_isFunction _ _) hh0
        (CARD_3.th60 (doms_isFunction f) h22.1 (h22.2.1.symm ▸ hy2))
    have hfeq : FUNCT_1.apply (Frege f) h1 = FUNCT_1.apply (Frege f) h2 := by
      obtain ⟨k1, hk1, heq1, hdk1, hak1⟩ := (def7 f).2 h1 (FUNCT_4.override_isFunction _ _) hh1
      obtain ⟨k2, hk2, heq2, hdk2, hak2⟩ := (def7 f).2 h2 (FUNCT_4.override_isFunction _ _) hh2
      rw [heq1, heq2]
      apply FUNCT_1.th2 hk1 hk2 (hdk1.trans hdk2.symm)
      intro z hz
      rw [hak1 z hz, hak2 z (hdk1.trans hdk2.symm ▸ hz)]
      rcases Classical.em (z = x) with rfl | hzx
      · have hxd1 : z ∈ RELAT_1.dom (FUNCOP_1.dotArrow z y1) := by rw [dotArrow_dom]; exact (TARSKI.def1 z z).mpr rfl
        have hxd2 : z ∈ RELAT_1.dom (FUNCOP_1.dotArrow z y2) := by rw [dotArrow_dom]; exact (TARSKI.def1 z z).mpr rfl
        rw [FUNCT_4.th13 hxd1, dotArrow_apply ((TARSKI.def1 z z).mpr rfl),
            FUNCT_4.th13 hxd2, dotArrow_apply ((TARSKI.def1 z z).mpr rfl),
            (FUNCT_5.th38 hg hx hgx hy1).2.1, (FUNCT_5.th38 hg hx hgx hy2).2.1, heqy]
      · have hnz1 : z ∉ RELAT_1.dom (FUNCOP_1.dotArrow x y1) := by rw [dotArrow_dom, TARSKI.def1]; exact hzx
        have hnz2 : z ∉ RELAT_1.dom (FUNCOP_1.dotArrow x y2) := by rw [dotArrow_dom, TARSKI.def1]; exact hzx
        rw [FUNCT_4.th11 hnz1, FUNCT_4.th11 hnz2]
    have hh12 : h1 = h2 := (FUNCT_1.def4 (Frege f)).mp hinj h1 h2 ((def7 f).1.symm ▸ hh1) ((def7 f).1.symm ▸ hh2) hfeq
    have hxd1 : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x y1) := by rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
    have hxd2 : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x y2) := by rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
    have := congrArg (fun k => FUNCT_1.apply k x) hh12
    rwa [FUNCT_4.th13 hxd1, dotArrow_apply ((TARSKI.def1 x x).mpr rfl),
         FUNCT_4.th13 hxd2, dotArrow_apply ((TARSKI.def1 x x).mpr rfl)] at this
  · intro hall
    rw [FUNCT_1.def4 (Frege f)]
    intro h1 h2 hh1 hh2 hfeq
    rw [(def7 f).1] at hh1 hh2
    have hh1f := CARD_3.th48 (doms_isFunction f) hh1
    have hh2f := CARD_3.th48 (doms_isFunction f) hh2
    have ⟨hd1, ha1⟩ := (CARD_3.th9 (doms_isFunction f) hh1f).mp hh1
    have ⟨hd2, ha2⟩ := (CARD_3.th9 (doms_isFunction f) hh2f).mp hh2
    apply FUNCT_1.th2 hh1f hh2f (hd1.trans hd2.symm)
    intro x hx
    rw [hd1] at hx
    have hxinv : x ∈ RELAT_1.invimage f (SubFuncs (RELAT_1.rng f)) := (def2 f).1 ▸ hx
    have ⟨hxf, hfx⟩ := (th19 hf x).mp hxinv
    have h37a := th37 hf hfx hxf rfl hh1 rfl
    have h37b := th37 hf hfx hxf rfl hh2 rfl
    have hinjg := hall _ hfx ((FUNCT_1.def3 hf.2).mpr ⟨x, hxf, rfl⟩)
    exact (FUNCT_1.def4 _).mp hinjg _ _ h37a.1 h37b.1 (h37a.2.1.symm.trans ((congrArg (fun k => FUNCT_1.apply k x) hfeq).trans h37b.2.1))

/-- `FUNCT_6:40` (`Th40`): `<:∅:> = ∅ ∧ Frege ∅ = ∅ .--> ∅`. -/
theorem th40 :
    prodFun (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
      Frege (∅ : TarskiSet.{u}) = FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) := by
  constructor
  · apply RELAT_1.th41 (prodFun_isFunction _).1; left
    rw [(th29 FUNCT_1.empty_isFunction).1, th23.1]; unfold meet; rw [RELAT_1.th38.2]; exact SETFAM_1.th1
  · have hdom : RELAT_1.dom (Frege (∅ : TarskiSet.{u})) = RELAT_1.dom (FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) := by
      rw [(def7 _).1, th23.1, CARD_3.th10, dotArrow_dom]
    apply FUNCT_1.th2 (Frege_isFunction _) (FUNCOP_1.mapsTo_isFunction _ _) hdom
    intro x hx
    have hx0 : x = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ x).mp (dotArrow_dom _ _ ▸ hdom ▸ hx)
    subst hx0
    have h0p : (∅ : TarskiSet.{u}) ∈ CARD_3.product (doms (∅ : TarskiSet.{u})) := (def7 _).1 ▸ hx
    obtain ⟨h, hh, heq, hdh, _⟩ := (def7 _).2 ∅ FUNCT_1.empty_isFunction h0p
    have hh0 : h = (∅ : TarskiSet.{u}) := RELAT_1.th41 hh.1 (Or.inl (hdh.trans ((def2 _).1.symm.trans (th23.1.symm ▸ RELAT_1.th38.1))))
    rw [heq, hh0, FUNCOP_1.th7 ((TARSKI.def1 _ _).mpr rfl)]

/-- `FUNCT_6:41` (`Th41`): `X ≠ ∅ → dom <:X --> f:> = dom f ∧ ∀ x ∈ dom f, <:X --> f:>.x = X --> f.x`. -/
theorem th41 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hX : X ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom (prodFun (FUNCOP_1.mapsTo X f)) = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply (prodFun (FUNCOP_1.mapsTo X f)) x = FUNCOP_1.mapsTo X (FUNCT_1.apply f x) := by
  have hd : RELAT_1.dom (prodFun (FUNCOP_1.mapsTo X f)) = RELAT_1.dom f := by
    rw [(th29 (FUNCOP_1.mapsTo_isFunction X f)).1, (th24 hf X).1, (th27 hX _).2]
  refine ⟨hd, fun x hx => ?_⟩
  have hx' : x ∈ RELAT_1.dom (prodFun (FUNCOP_1.mapsTo X f)) := hd.symm ▸ hx
  have hg := th30 hx'
  have ⟨hdg, _⟩ := th31 (FUNCOP_1.mapsTo_isFunction X f) hx' rfl
  have hdgX : RELAT_1.dom (FUNCT_1.apply (prodFun (FUNCOP_1.mapsTo X f)) x) = X := by
    rw [hdg, ← (def2 _).1, (th24 hf X).1, FUNCOP_1.mapsTo_dom]
  apply FUNCT_1.th2 hg (FUNCOP_1.mapsTo_isFunction _ _) (hdgX.trans (FUNCOP_1.mapsTo_dom _ _).symm)
  intro y hy
  have hyX : y ∈ X := hdgX ▸ hy
  rw [← th34 (FUNCOP_1.mapsTo_isFunction X f) hf (by rw [FUNCOP_1.mapsTo_dom]; exact hyX) (FUNCOP_1.th7 hyX).symm hx' rfl,
      FUNCOP_1.th7 hyX]

/-- `FUNCT_6:42` (`Th42`): `dom (Frege (X --> f)) = Funcs(X, dom f) ∧ rng (Frege (X --> f)) = Funcs(X, rng f) ∧ ∀ g ∈ Funcs(X, dom f), (Frege (X --> f)).g = f * g`
(in left-to-right `RELAT_1.comp` order: `RELAT_1.comp g f`). -/
theorem th42 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (X : TarskiSet.{u}) :
    RELAT_1.dom (Frege (FUNCOP_1.mapsTo X f)) = FUNCT_2.Funcs X (RELAT_1.dom f) ∧
      RELAT_1.rng (Frege (FUNCOP_1.mapsTo X f)) = FUNCT_2.Funcs X (RELAT_1.rng f) ∧
      ∀ g, FUNCT_1.isFunction g → g ∈ FUNCT_2.Funcs X (RELAT_1.dom f) →
        FUNCT_1.apply (Frege (FUNCOP_1.mapsTo X f)) g = RELAT_1.comp g f := by
  have hd : RELAT_1.dom (Frege (FUNCOP_1.mapsTo X f)) = FUNCT_2.Funcs X (RELAT_1.dom f) := by
    rw [(def7 _).1, (th24 hf X).1, CARD_3.th11]
  have hr : RELAT_1.rng (Frege (FUNCOP_1.mapsTo X f)) = FUNCT_2.Funcs X (RELAT_1.rng f) := by
    rw [th38 (FUNCOP_1.mapsTo_isFunction X f), (th24 hf X).2, CARD_3.th11]
  refine ⟨hd, hr, fun g hg hgf => ?_⟩
  have hgp : g ∈ CARD_3.product (doms (FUNCOP_1.mapsTo X f)) := (def7 _).1 ▸ hd.symm ▸ hgf
  obtain ⟨h, hh, heq, hdh, hah⟩ := (def7 _).2 g hg hgp
  rw [heq]
  obtain ⟨g', _, hgg, hdg', hrg'⟩ := (FUNCT_2.def2 _ _ g).mp hgf
  rw [← hgg] at hdg' hrg'
  have hdhX : RELAT_1.dom h = X := by rw [hdh, ← (def2 _).1, (th24 hf X).1, FUNCOP_1.mapsTo_dom]
  have hdc : RELAT_1.dom (RELAT_1.comp g f) = X := by
    rw [← hdg']; apply eq_of_mem; intro x; rw [FUNCT_1.th11 hg.2]
    exact ⟨And.left, fun hx => ⟨hx, hrg' _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  apply FUNCT_1.th2 hh (FUNCT_1.comp_isFunction hg hf) (hdhX.trans hdc.symm)
  intro x hx
  have hxX : x ∈ X := hdhX ▸ hx
  have hgx : FUNCT_1.apply g x ∈ RELAT_1.dom f := hrg' _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hdg'.symm ▸ hxX, rfl⟩)
  rw [hah x hx, (FUNCT_5.th38 hf (by rw [FUNCOP_1.mapsTo_dom]; exact hxX) (FUNCOP_1.th7 hxX).symm hgx).2.1,
      FUNCT_1.th13 hg.2 hf.2 (hdg'.symm ▸ hxX)]

/-- `FUNCT_6:43` (`Th43`): pointwise equipotent families have equipotent products. -/
theorem th43 {f g X : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdf : RELAT_1.dom f = X) (hdg : RELAT_1.dom g = X)
    (heq : ∀ x, x ∈ X → TARSKI.are_equipotent (FUNCT_1.apply f x) (FUNCT_1.apply g x)) :
    TARSKI.are_equipotent (CARD_3.product f) (CARD_3.product g) := by
  have hex : ∀ x, x ∈ X →
      ∃ b, FUNCT_1.isFunction b ∧ FUNCT_1.isOneToOne b ∧
        RELAT_1.dom b = FUNCT_1.apply f x ∧ RELAT_1.rng b = FUNCT_1.apply g x :=
    fun x hx => (WELLORD2.are_equipotent_fun _ _).mp (heq x hx)
  obtain ⟨B, hB, hdB, hBp⟩ := CLASSES1.sch_NonUniqFuncEx X
    (fun x b => FUNCT_1.isFunction b ∧ FUNCT_1.isOneToOne b ∧
      RELAT_1.dom b = FUNCT_1.apply f x ∧ RELAT_1.rng b = FUNCT_1.apply g x) hex
  have hdBinv : RELAT_1.invimage B (SubFuncs (RELAT_1.rng B)) = X := by
    apply eq_of_mem; intro x; rw [th19 hB x, hdB]
    exact ⟨And.left, fun hx => ⟨hx, (hBp x hx).1⟩⟩
  have hdoms : doms B = f := by
    apply FUNCT_1.th2 (doms_isFunction B) hf ((def2 B).1.trans (hdBinv.trans hdf.symm))
    intro x hx
    have hxX : x ∈ X := hdBinv ▸ (def2 B).1 ▸ hx
    rw [(th22 hB (hBp x hxX).1 (hdB.symm ▸ hxX) rfl).2.1, (hBp x hxX).2.2.1]
  have hrngs : rngs B = g := by
    apply FUNCT_1.th2 (rngs_isFunction B) hg ((def3 B).1.trans (hdBinv.trans hdg.symm))
    intro x hx
    have hxX : x ∈ X := hdBinv ▸ (def3 B).1 ▸ hx
    rw [(th22 hB (hBp x hxX).1 (hdB.symm ▸ hxX) rfl).2.2.2, (hBp x hxX).2.2.2]
  rcases Classical.em (RELAT_1.isEmptyYielding B) with hBne | hB0
  · have hinj : FUNCT_1.isOneToOne (Frege B) := (th39 hB hBne).mpr fun b _ hbr => by
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hB.2).mp hbr
      exact (hBp x (hdB ▸ hx)).2.1
    exact (WELLORD2.are_equipotent_fun _ _).mpr
      ⟨Frege B, Frege_isFunction B, hinj, hdoms ▸ (def7 B).1, hrngs ▸ th38 hB⟩
  · have hmem0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng B := Classical.byContradiction hB0
    obtain ⟨x, hx, heq0⟩ := (FUNCT_1.def3 hB.2).mp hmem0
    have hxX : x ∈ X := hdB ▸ hx
    have hfx0 : FUNCT_1.apply f x = (∅ : TarskiSet.{u}) :=
      (hBp x hxX).2.2.1.symm.trans (heq0.symm ▸ RELAT_1.th38.1)
    have hgx0 : FUNCT_1.apply g x = (∅ : TarskiSet.{u}) :=
      (hBp x hxX).2.2.2.symm.trans (heq0.symm ▸ RELAT_1.th38.2)
    have hp1 : CARD_3.product f = (∅ : TarskiSet.{u}) :=
      (CARD_3.th26 hf).mpr ((FUNCT_1.def3 hf.2).mpr ⟨x, hdf.symm ▸ hxX, hfx0.symm⟩)
    have hp2 : CARD_3.product g = (∅ : TarskiSet.{u}) :=
      (CARD_3.th26 hg).mpr ((FUNCT_1.def3 hg.2).mpr ⟨x, hdg.symm ▸ hxX, hgx0.symm⟩)
    rw [hp1, hp2]; exact WELLORD2.are_equipotent_refl _

/-- `FUNCT_6:44` (`Th44`): reindexing along an injection `h` preserves product cardinality. -/
theorem th44 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hdf : RELAT_1.dom f = RELAT_1.dom h) (hdg : RELAT_1.dom g = RELAT_1.rng h)
    (hinj : FUNCT_1.isOneToOne h)
    (heq : ∀ x, x ∈ RELAT_1.dom h → TARSKI.are_equipotent (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply h x))) :
    TARSKI.are_equipotent (CARD_3.product f) (CARD_3.product g) := by
  let gh := RELAT_1.comp h g
  have hgh : FUNCT_1.isFunction gh := FUNCT_1.comp_isFunction hh hg
  have hdgh : RELAT_1.dom gh = RELAT_1.dom h := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 hh.2]
    exact ⟨And.left, fun hx => ⟨hx, hdg.symm ▸ (FUNCT_1.def3 hh.2).mpr ⟨x, hx, rfl⟩⟩⟩
  have heq1 : TARSKI.are_equipotent (CARD_3.product f) (CARD_3.product gh) :=
    th43 hf hgh hdf hdgh fun x hx => by rw [FUNCT_1.th13 hh.2 hg.2 hx]; exact heq x hx
  -- Now prove product gh ≈ product g via k ↦ k ∘ h⁻¹ (i.e. comp (inv h) k)
  obtain ⟨Φ, hΦ, hdΦ, happΦ⟩ := FUNCT_1.sch_Lambda (CARD_3.product g) (fun k => RELAT_1.comp h k)
  have hΦinj : FUNCT_1.isOneToOne Φ := by
    rw [FUNCT_1.def4 Φ]
    intro k1 k2 hk1 hk2 hfeq
    rw [hdΦ] at hk1 hk2; rw [happΦ k1 hk1, happΦ k2 hk2] at hfeq
    have hk1f := CARD_3.th48 hg hk1; have hk2f := CARD_3.th48 hg hk2
    have hdk1 := ((CARD_3.th9 hg hk1f).mp hk1).1
    have hdk2 := ((CARD_3.th9 hg hk2f).mp hk2).1
    apply FUNCT_1.th2 hk1f hk2f (hdk1.trans hdk2.symm)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hh.2).mp (hdg ▸ hdk1 ▸ hy)
    have := congrArg (fun m => FUNCT_1.apply m x) hfeq
    rwa [FUNCT_1.th13 hh.2 hk1f.2 hx, FUNCT_1.th13 hh.2 hk2f.2 hx] at this
  have hΦrng : RELAT_1.rng Φ = CARD_3.product gh := by
    apply eq_of_mem; intro m; rw [FUNCT_1.def3 hΦ.2]; constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hdΦ] at hk; rw [happΦ k hk]
      exact CARD_3.th83 hg (CARD_3.th48 hg hk) hh hk
    · intro hm
      have hmf := CARD_3.th48 hgh hm
      have ⟨hdm, ham⟩ := (CARD_3.th9 hgh hmf).mp hm
      let k := RELAT_1.comp (FUNCT_1.inv h) m
      have hinv := FUNCT_1.inv_isFunction hh hinj
      have hk : FUNCT_1.isFunction k := FUNCT_1.comp_isFunction hinv hmf
      have hdk : RELAT_1.dom k = RELAT_1.dom g := by
        rw [hdg]; apply eq_of_mem; intro y; rw [FUNCT_1.th11 hinv.2, ← (FUNCT_1.th33 hinj).1]
        refine ⟨And.left, fun hy => ⟨hy, ?_⟩⟩
        obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hh.2).mp hy
        rw [hdm, hdgh, (FUNCT_1.th34 hh hinj hx).1]; exact hx
      have hkp : k ∈ CARD_3.product g := by
        rw [CARD_3.th9 hg hk]
        refine ⟨hdk, fun y hy => ?_⟩
        obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hh.2).mp (hdg ▸ hy)
        have hyi : FUNCT_1.apply h x ∈ RELAT_1.dom (FUNCT_1.inv h) :=
          (FUNCT_1.th33 hinj).1 ▸ (FUNCT_1.def3 hh.2).mpr ⟨x, hx, rfl⟩
        rw [FUNCT_1.th13 hinv.2 hmf.2 hyi, (FUNCT_1.th34 hh hinj hx).1]
        have := ham x (hdgh.symm ▸ hx)
        rwa [FUNCT_1.th13 hh.2 hg.2 hx] at this
      refine ⟨k, hdΦ.symm ▸ hkp, ?_⟩
      rw [happΦ k hkp]
      have hdomc : RELAT_1.dom (RELAT_1.comp h k) = RELAT_1.dom m := by
        rw [hdm, hdgh]; apply eq_of_mem; intro x; rw [FUNCT_1.th11 hh.2, hdk, hdg]
        exact ⟨And.left, fun hx => ⟨hx, (FUNCT_1.def3 hh.2).mpr ⟨x, hx, rfl⟩⟩⟩
      apply FUNCT_1.th2 hmf (FUNCT_1.comp_isFunction hh hk) hdomc.symm
      intro x hx
      have hxh : x ∈ RELAT_1.dom h := hdgh ▸ hdm ▸ hx
      have hyi : FUNCT_1.apply h x ∈ RELAT_1.dom (FUNCT_1.inv h) :=
        (FUNCT_1.th33 hinj).1 ▸ (FUNCT_1.def3 hh.2).mpr ⟨x, hxh, rfl⟩
      rw [FUNCT_1.th13 hh.2 hk.2 hxh, FUNCT_1.th13 hinv.2 hmf.2 hyi, (FUNCT_1.th34 hh hinj hxh).1]
  have heq2 : TARSKI.are_equipotent (CARD_3.product g) (CARD_3.product gh) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨Φ, hΦ, hΦinj, hdΦ, hΦrng⟩
  exact WELLORD2.th15 heq1 (WELLORD2.are_equipotent_symm heq2)

/-- `FUNCT_6:45` (`Th45`): permuting the index set preserves product cardinality
(in left-to-right `RELAT_1.comp` order: `RELAT_1.comp P f`). -/
theorem th45 {f P X : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hP : FUNCT_1.isFunction P)
    (hPinj : FUNCT_1.isOneToOne P) (hPdom : RELAT_1.dom P = X) (hPrng : RELAT_1.rng P = X)
    (hdf : RELAT_1.dom f = X) :
    TARSKI.are_equipotent (CARD_3.product f) (CARD_3.product (RELAT_1.comp P f)) := by
  have hcomp := FUNCT_1.comp_isFunction hP hf
  have hdc : RELAT_1.dom (RELAT_1.comp P f) = X := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 hP.2, hPdom, hdf]
    exact ⟨And.left, fun hx => ⟨hx, hPrng ▸ (FUNCT_1.def3 hP.2).mpr ⟨x, hPdom.symm ▸ hx, rfl⟩⟩⟩
  have hinv := FUNCT_1.inv_isFunction hP hPinj
  have hdi : RELAT_1.dom (FUNCT_1.inv P) = X := (FUNCT_1.th33 hPinj).1.symm.trans hPrng
  have hri : RELAT_1.rng (FUNCT_1.inv P) = X := (FUNCT_1.th33 hPinj).2.symm.trans hPdom
  refine th44 hf hcomp hinv (hdf.trans hdi.symm) (hdc.trans hri.symm) (FUNCT_1.th40 hP hPinj) fun x hx => ?_
  have hxX : x ∈ X := hdi ▸ hx
  have hix : FUNCT_1.apply (FUNCT_1.inv P) x ∈ RELAT_1.dom P :=
    hPdom.symm ▸ hri ▸ (FUNCT_1.def3 hinv.2).mpr ⟨x, hx, rfl⟩
  rw [FUNCT_1.th13 hP.2 hf.2 hix, (FUNCT_1.th35 hP hPinj (hPrng.symm ▸ hxX)).1]
  exact WELLORD2.are_equipotent_refl _

/-- `FUNCT_6:def 8` (`Def8`): `Funcs(f, X)`. -/
noncomputable def FuncsL (f X : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom f) (fun x => FUNCT_2.Funcs (FUNCT_1.apply f x) X)

theorem FuncsL_isFunction (f X : TarskiSet.{u}) : FUNCT_1.isFunction (FuncsL f X) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def8 (f X : TarskiSet.{u}) :
    RELAT_1.dom (FuncsL f X) = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply (FuncsL f X) x = FUNCT_2.Funcs (FUNCT_1.apply f x) X :=
  ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun _ hx => PBOOLE.msLambda_apply _ hx⟩

/-- `FUNCT_6:46` (`Th46`): `∅ ∉ rng f → Funcs(f, ∅) = dom f --> ∅`. -/
theorem th46 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : RELAT_1.isEmptyYielding f) :
    FuncsL f (∅ : TarskiSet.{u}) = FUNCOP_1.mapsTo (RELAT_1.dom f) (∅ : TarskiSet.{u}) := by
  apply FUNCT_1.th2 (FuncsL_isFunction f ∅) (FUNCOP_1.mapsTo_isFunction _ _)
    ((def8 f ∅).1.trans (FUNCOP_1.mapsTo_dom _ _).symm)
  intro x hx
  rw [(def8 f ∅).1] at hx
  rw [(def8 f ∅).2 x hx, FUNCOP_1.th7 hx]
  have hfxne : FUNCT_1.apply f x ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hne ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, h0.symm⟩)
  apply XBOOLE_0.empty_eq; rintro ⟨g, hg⟩
  obtain ⟨g', hg', _, hdg, hrg⟩ := (FUNCT_2.def2 _ _ g).mp hg
  obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hfxne
  exact (XBOOLE_0.empty_iff _).mp (hrg _ ((FUNCT_1.def3 hg'.2).mpr ⟨y, hdg.symm ▸ hy, rfl⟩))

/-- `FUNCT_6:47` (`Th47`): `Funcs(∅, X) = ∅`. -/
theorem th47 (X : TarskiSet.{u}) : FuncsL (∅ : TarskiSet.{u}) X = (∅ : TarskiSet.{u}) :=
  RELAT_1.th41 (FuncsL_isFunction ∅ X).1 (Or.inl ((def8 ∅ X).1.trans RELAT_1.th38.1))

/-- `FUNCT_6:48` (`Th48`): `Funcs(X --> Y, Z) = X --> Funcs(Y, Z)`. -/
theorem th48 (X Y Z : TarskiSet.{u}) :
    FuncsL (FUNCOP_1.mapsTo X Y) Z = FUNCOP_1.mapsTo X (FUNCT_2.Funcs Y Z) := by
  apply FUNCT_1.th2 (FuncsL_isFunction _ _) (FUNCOP_1.mapsTo_isFunction _ _)
    ((def8 _ _).1.trans ((FUNCOP_1.mapsTo_dom X Y).trans (FUNCOP_1.mapsTo_dom X _).symm))
  intro x hx
  rw [(def8 _ _).1] at hx
  have hxX : x ∈ X := FUNCOP_1.mapsTo_dom X Y ▸ hx
  rw [(def8 _ _).2 x hx, FUNCOP_1.th7 hxX, FUNCOP_1.th7 hxX]

/-- `FUNCT_6:Lm4`: `[x, y] ∈ dom f ∧ g = (curry f).x ∧ z ∈ dom g → [x, z] ∈ dom f`. -/
theorem lm4 {f g x y z : TarskiSet.{u}}
    (hxy : TARSKI.pair x y ∈ RELAT_1.dom f) (hg : g = FUNCT_1.apply (FUNCT_5.curry f) x)
    (hz : z ∈ RELAT_1.dom g) : TARSKI.pair x z ∈ RELAT_1.dom f := by
  have hx : x ∈ RELAT_1.dom (FUNCT_5.curry f) :=
    (FUNCT_5.def1 f).1.symm ▸ (XTUPLE_0.def4 _ x).mpr ⟨y, hxy⟩
  obtain ⟨g', _, heq, hdg', _⟩ := (FUNCT_5.def1 f).2 x ((FUNCT_5.def1 f).1 ▸ hx)
  exact (FUNCT_5.currySliceDom_iff f x z).mp (hdg' ▸ (hg.trans heq) ▸ hz)

/-- `FUNCT_6:49` (`Th49`): `Funcs(Union (disjoin f), X)` is equipotent to `product (Funcs(f, X))`. -/
theorem th49 {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (X : TarskiSet.{u}) :
    TARSKI.are_equipotent (FUNCT_2.Funcs (CARD_3.Union (CARD_3.disjoin f)) X)
      (CARD_3.product (FuncsL f X)) := by
  let U := CARD_3.Union (CARD_3.disjoin f)
  -- Bijection Φ : Funcs(U, X) → product (FuncsL f X) given by Φ(h)(i) = (y ↦ h([y, i]))
  obtain ⟨Φ, hΦ, hdΦ, happΦ⟩ := FUNCT_1.sch_Lambda (FUNCT_2.Funcs U X) (fun h =>
    PBOOLE.msLambda (RELAT_1.dom f) (fun i =>
      PBOOLE.msLambda (FUNCT_1.apply f i) (fun y => FUNCT_1.apply h (TARSKI.pair y i))))
  have hmemU : ∀ i y, i ∈ RELAT_1.dom f → y ∈ FUNCT_1.apply f i → TARSKI.pair y i ∈ U := by
    intro i y hi hy
    exact mem_union_iff.mpr ⟨FUNCT_1.apply (CARD_3.disjoin f) i,
      (CARD_3.def3 f).2 i hi ▸ ZFMISC_1.th87.mpr ⟨hy, (TARSKI.def1 i i).mpr rfl⟩,
      (FUNCT_1.def3 (CARD_3.disjoin_isFunction f).2).mpr ⟨i, (CARD_3.def3 f).1.symm ▸ hi, rfl⟩⟩
  have hinj : FUNCT_1.isOneToOne Φ := by
    rw [FUNCT_1.def4 Φ]
    intro h1 h2 hh1 hh2 hfeq
    rw [hdΦ] at hh1 hh2; rw [happΦ h1 hh1, happΦ h2 hh2] at hfeq
    obtain ⟨h1', hh1', heq1, hd1, _⟩ := (FUNCT_2.def2 _ _ h1).mp hh1
    obtain ⟨h2', hh2', heq2, hd2, _⟩ := (FUNCT_2.def2 _ _ h2).mp hh2
    rw [heq1, heq2] at hfeq ⊢
    apply FUNCT_1.th2 hh1' hh2' (hd1.trans hd2.symm)
    intro p hp
    rw [hd1] at hp
    obtain ⟨D, hpD, hDr⟩ := mem_union_iff.mp hp
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (CARD_3.disjoin_isFunction f).2).mp hDr
    rw [(CARD_3.def3 f).1] at hi
    rw [(CARD_3.def3 f).2 i hi] at hpD
    obtain ⟨y, i', hy, hi', rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpD
    have hieq : i' = i := (TARSKI.def1 i i').mp hi'
    rw [hieq]
    have h1i := congrArg (fun m => FUNCT_1.apply (FUNCT_1.apply m i) y) hfeq
    rwa [PBOOLE.msLambda_apply _ hi, PBOOLE.msLambda_apply _ hi,
         PBOOLE.msLambda_apply _ hy, PBOOLE.msLambda_apply _ hy] at h1i
  have hrng : RELAT_1.rng Φ = CARD_3.product (FuncsL f X) := by
    apply eq_of_mem; intro k; rw [FUNCT_1.def3 hΦ.2]; constructor
    · rintro ⟨h, hh, rfl⟩
      rw [hdΦ] at hh; rw [happΦ h hh]
      obtain ⟨h', hh', heqh, hdh, hrh⟩ := (FUNCT_2.def2 _ _ h).mp hh
      rw [heqh]
      have hL := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom f)
        (fun i => PBOOLE.msLambda (FUNCT_1.apply f i) (fun y => FUNCT_1.apply h' (TARSKI.pair y i)))
      rw [CARD_3.th9 (FuncsL_isFunction f X) hL.1]
      refine ⟨hL.2.trans (def8 f X).1.symm, fun i hi => ?_⟩
      rw [(def8 f X).1] at hi
      rw [PBOOLE.msLambda_apply _ hi, (def8 f X).2 i hi, FUNCT_2.def2]
      have hLi := PBOOLE.msLambda_isManySortedSet (FUNCT_1.apply f i)
        (fun y => FUNCT_1.apply h' (TARSKI.pair y i))
      refine ⟨_, hLi.1, rfl, hLi.2, fun z hz => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hLi.1.2).mp hz
      rw [hLi.2] at hy; rw [PBOOLE.msLambda_apply _ hy]
      exact hrh _ ((FUNCT_1.def3 hh'.2).mpr ⟨TARSKI.pair y i, hdh.symm ▸ hmemU i y hi hy, rfl⟩)
    · intro hk
      have hkf := CARD_3.th48 (FuncsL_isFunction f X) hk
      have ⟨hdk, hak⟩ := (CARD_3.th9 (FuncsL_isFunction f X) hkf).mp hk
      let h := PBOOLE.msLambda U (fun p => FUNCT_1.apply (FUNCT_1.apply k (XTUPLE_0.snd p)) (XTUPLE_0.fst p))
      have hLh := PBOOLE.msLambda_isManySortedSet U
        (fun p => FUNCT_1.apply (FUNCT_1.apply k (XTUPLE_0.snd p)) (XTUPLE_0.fst p))
      have hhm : h ∈ FUNCT_2.Funcs U X := by
        rw [FUNCT_2.def2]
        refine ⟨h, hLh.1, rfl, hLh.2, fun z hz => ?_⟩
        obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hLh.1.2).mp hz
        rw [hLh.2] at hp; rw [PBOOLE.msLambda_apply _ hp]
        obtain ⟨D, hpD, hDr⟩ := mem_union_iff.mp hp
        obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (CARD_3.disjoin_isFunction f).2).mp hDr
        rw [(CARD_3.def3 f).1] at hi
        rw [(CARD_3.def3 f).2 i hi] at hpD
        obtain ⟨y, i', hy, hi', rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpD
        have hieq : i' = i := (TARSKI.def1 i i').mp hi'
        rw [hieq, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
        have hki : FUNCT_1.apply k i ∈ FUNCT_2.Funcs (FUNCT_1.apply f i) X := by
          have := hak i ((def8 f X).1.symm ▸ hi); rwa [(def8 f X).2 i hi] at this
        obtain ⟨g, hg, hkg, hdg, hrg⟩ := (FUNCT_2.def2 _ _ _).mp hki
        rw [hkg]
        exact hrg _ ((FUNCT_1.def3 hg.2).mpr ⟨y, hdg.symm ▸ hy, rfl⟩)
      refine ⟨h, hdΦ.symm ▸ hhm, ?_⟩
      rw [happΦ h hhm]
      have hL := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom f)
        (fun i => PBOOLE.msLambda (FUNCT_1.apply f i) (fun y => FUNCT_1.apply h (TARSKI.pair y i)))
      apply FUNCT_1.th2 hkf hL.1 (hdk.trans ((def8 f X).1.trans hL.2.symm))
      intro i hi
      have hif : i ∈ RELAT_1.dom f := (def8 f X).1 ▸ hdk ▸ hi
      rw [PBOOLE.msLambda_apply _ hif]
      have hki : FUNCT_1.apply k i ∈ FUNCT_2.Funcs (FUNCT_1.apply f i) X := by
        have := hak i ((def8 f X).1.symm ▸ hif); rwa [(def8 f X).2 i hif] at this
      obtain ⟨g, hg, hkg, hdg, _⟩ := (FUNCT_2.def2 _ _ _).mp hki
      have hLi := PBOOLE.msLambda_isManySortedSet (FUNCT_1.apply f i)
        (fun y => FUNCT_1.apply h (TARSKI.pair y i))
      rw [hkg]
      apply FUNCT_1.th2 hg hLi.1 (hdg.trans hLi.2.symm)
      intro y hy
      have hyi : y ∈ FUNCT_1.apply f i := hdg ▸ hy
      rw [PBOOLE.msLambda_apply _ hyi, PBOOLE.msLambda_apply _ (hmemU i y hif hyi),
          XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, hkg]
  exact (WELLORD2.are_equipotent_fun _ _).mpr ⟨Φ, hΦ, hinj, hdΦ, hrng⟩

/-- `FUNCT_6:def 9` (`Def9`): `Funcs(X, f)`. -/
noncomputable def FuncsR (X f : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom f) (fun x => FUNCT_2.Funcs X (FUNCT_1.apply f x))

theorem FuncsR_isFunction (X f : TarskiSet.{u}) : FUNCT_1.isFunction (FuncsR X f) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def9 (X f : TarskiSet.{u}) :
    RELAT_1.dom (FuncsR X f) = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply (FuncsR X f) x = FUNCT_2.Funcs X (FUNCT_1.apply f x) :=
  ⟨(PBOOLE.msLambda_isManySortedSet _ _).2, fun _ hx => PBOOLE.msLambda_apply _ hx⟩

/-- `FUNCT_6:50` (`Th50`): `Funcs(∅, f) = dom f --> {∅}`. -/
theorem th50 (f : TarskiSet.{u}) :
    FuncsR (∅ : TarskiSet.{u}) f = FUNCOP_1.mapsTo (RELAT_1.dom f) (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  apply FUNCT_1.th2 (FuncsR_isFunction ∅ f) (FUNCOP_1.mapsTo_isFunction _ _)
    ((def9 ∅ f).1.trans (FUNCOP_1.mapsTo_dom _ _).symm)
  intro x hx
  rw [(def9 ∅ f).1] at hx
  rw [(def9 ∅ f).2 x hx, FUNCOP_1.th7 hx]
  apply eq_of_mem; intro g; rw [FUNCT_2.def2, TARSKI.def1]; constructor
  · rintro ⟨g', hg', rfl, hdg, _⟩; exact RELAT_1.th41 hg'.1 (Or.inl hdg)
  · rintro rfl; exact ⟨∅, FUNCT_1.empty_isFunction, rfl, RELAT_1.th38.1, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩

/-- `FUNCT_6:51` (`Th51`): `Funcs(X, ∅) = ∅`. -/
theorem th51 (X : TarskiSet.{u}) : FuncsR X (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  RELAT_1.th41 (FuncsR_isFunction X ∅).1 (Or.inl ((def9 X ∅).1.trans RELAT_1.th38.1))

/-- `FUNCT_6:52` (`Th52`): `Funcs(X, Y --> Z) = Y --> Funcs(X, Z)`. -/
theorem th52 (X Y Z : TarskiSet.{u}) :
    FuncsR X (FUNCOP_1.mapsTo Y Z) = FUNCOP_1.mapsTo Y (FUNCT_2.Funcs X Z) := by
  apply FUNCT_1.th2 (FuncsR_isFunction _ _) (FUNCOP_1.mapsTo_isFunction _ _)
    ((def9 _ _).1.trans ((FUNCOP_1.mapsTo_dom Y Z).trans (FUNCOP_1.mapsTo_dom Y _).symm))
  intro y hy
  rw [(def9 _ _).1] at hy
  have hyY : y ∈ Y := FUNCOP_1.mapsTo_dom Y Z ▸ hy
  rw [(def9 _ _).2 y hy, FUNCOP_1.th7 hyY, FUNCOP_1.th7 hyY]

/-- `FUNCT_6:Lm5` & `FUNCT_6:53` (`Th53`): `product (Funcs(X, f))` is equipotent to `Funcs(X, product f)`. -/
theorem lm5 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    TARSKI.are_equipotent (CARD_3.product (FuncsR X f)) (FUNCT_2.Funcs X (CARD_3.product f)) := by
  -- Φ : Funcs(X, product f) → product (FuncsR X f), Φ(h)(i) = (x ↦ h(x)(i))
  obtain ⟨Φ, hΦ, hdΦ, happΦ⟩ := FUNCT_1.sch_Lambda (FUNCT_2.Funcs X (CARD_3.product f)) (fun h =>
    PBOOLE.msLambda (RELAT_1.dom f) (fun i =>
      PBOOLE.msLambda X (fun x => FUNCT_1.apply (FUNCT_1.apply h x) i)))
  have hinj : FUNCT_1.isOneToOne Φ := by
    rw [FUNCT_1.def4 Φ]
    intro h1 h2 hh1 hh2 hfeq
    rw [hdΦ] at hh1 hh2; rw [happΦ h1 hh1, happΦ h2 hh2] at hfeq
    obtain ⟨h1', hh1', heq1, hd1, hr1⟩ := (FUNCT_2.def2 _ _ h1).mp hh1
    obtain ⟨h2', hh2', heq2, hd2, hr2⟩ := (FUNCT_2.def2 _ _ h2).mp hh2
    rw [heq1, heq2] at hfeq ⊢
    apply FUNCT_1.th2 hh1' hh2' (hd1.trans hd2.symm)
    intro x hx
    have hxX : x ∈ X := hd1 ▸ hx
    have hp1 : FUNCT_1.apply h1' x ∈ CARD_3.product f := hr1 _ ((FUNCT_1.def3 hh1'.2).mpr ⟨x, hx, rfl⟩)
    have hp2 : FUNCT_1.apply h2' x ∈ CARD_3.product f := hr2 _ ((FUNCT_1.def3 hh2'.2).mpr ⟨x, hd2.symm ▸ hxX, rfl⟩)
    have hf1 := CARD_3.th48 hf hp1; have hf2 := CARD_3.th48 hf hp2
    have hd1' := ((CARD_3.th9 hf hf1).mp hp1).1
    have hd2' := ((CARD_3.th9 hf hf2).mp hp2).1
    apply FUNCT_1.th2 hf1 hf2 (hd1'.trans hd2'.symm)
    intro i hi
    have hif : i ∈ RELAT_1.dom f := hd1' ▸ hi
    have := congrArg (fun m => FUNCT_1.apply (FUNCT_1.apply m i) x) hfeq
    rwa [PBOOLE.msLambda_apply _ hif, PBOOLE.msLambda_apply _ hif,
         PBOOLE.msLambda_apply _ hxX, PBOOLE.msLambda_apply _ hxX] at this
  have hrng : RELAT_1.rng Φ = CARD_3.product (FuncsR X f) := by
    apply eq_of_mem; intro k; rw [FUNCT_1.def3 hΦ.2]; constructor
    · rintro ⟨h, hh, rfl⟩
      rw [hdΦ] at hh; rw [happΦ h hh]
      obtain ⟨h', hh', heqh, hdh, hrh⟩ := (FUNCT_2.def2 _ _ h).mp hh
      rw [heqh]
      have hL := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom f)
        (fun i => PBOOLE.msLambda X (fun x => FUNCT_1.apply (FUNCT_1.apply h' x) i))
      rw [CARD_3.th9 (FuncsR_isFunction X f) hL.1]
      refine ⟨hL.2.trans (def9 X f).1.symm, fun i hi => ?_⟩
      rw [(def9 X f).1] at hi
      rw [PBOOLE.msLambda_apply _ hi, (def9 X f).2 i hi, FUNCT_2.def2]
      have hLi := PBOOLE.msLambda_isManySortedSet X
        (fun x => FUNCT_1.apply (FUNCT_1.apply h' x) i)
      refine ⟨_, hLi.1, rfl, hLi.2, fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hLi.1.2).mp hz
      rw [hLi.2] at hx; rw [PBOOLE.msLambda_apply _ hx]
      have hpx : FUNCT_1.apply h' x ∈ CARD_3.product f :=
        hrh _ ((FUNCT_1.def3 hh'.2).mpr ⟨x, hdh.symm ▸ hx, rfl⟩)
      exact ((CARD_3.th9 hf (CARD_3.th48 hf hpx)).mp hpx).2 i hi
    · intro hk
      have hkf := CARD_3.th48 (FuncsR_isFunction X f) hk
      have ⟨hdk, hak⟩ := (CARD_3.th9 (FuncsR_isFunction X f) hkf).mp hk
      let h := PBOOLE.msLambda X (fun x =>
        PBOOLE.msLambda (RELAT_1.dom f) (fun i => FUNCT_1.apply (FUNCT_1.apply k i) x))
      have hLh := PBOOLE.msLambda_isManySortedSet X (fun x =>
        PBOOLE.msLambda (RELAT_1.dom f) (fun i => FUNCT_1.apply (FUNCT_1.apply k i) x))
      have hhm : h ∈ FUNCT_2.Funcs X (CARD_3.product f) := by
        rw [FUNCT_2.def2]
        refine ⟨h, hLh.1, rfl, hLh.2, fun z hz => ?_⟩
        obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hLh.1.2).mp hz
        rw [hLh.2] at hx; rw [PBOOLE.msLambda_apply _ hx]
        have hLx := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom f)
          (fun i => FUNCT_1.apply (FUNCT_1.apply k i) x)
        rw [CARD_3.th9 hf hLx.1]
        refine ⟨hLx.2, fun i hi => ?_⟩
        rw [PBOOLE.msLambda_apply _ hi]
        have hki : FUNCT_1.apply k i ∈ FUNCT_2.Funcs X (FUNCT_1.apply f i) := by
          have := hak i ((def9 X f).1.symm ▸ hi); rwa [(def9 X f).2 i hi] at this
        obtain ⟨g, hg, hkg, hdg, hrg⟩ := (FUNCT_2.def2 _ _ _).mp hki
        rw [hkg]
        exact hrg _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hdg.symm ▸ hx, rfl⟩)
      refine ⟨h, hdΦ.symm ▸ hhm, ?_⟩
      rw [happΦ h hhm]
      have hL := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom f)
        (fun i => PBOOLE.msLambda X (fun x => FUNCT_1.apply (FUNCT_1.apply h x) i))
      apply FUNCT_1.th2 hkf hL.1 (hdk.trans ((def9 X f).1.trans hL.2.symm))
      intro i hi
      have hif : i ∈ RELAT_1.dom f := (def9 X f).1 ▸ hdk ▸ hi
      rw [PBOOLE.msLambda_apply _ hif]
      have hki : FUNCT_1.apply k i ∈ FUNCT_2.Funcs X (FUNCT_1.apply f i) := by
        have := hak i ((def9 X f).1.symm ▸ hif); rwa [(def9 X f).2 i hif] at this
      obtain ⟨g, hg, hkg, hdg, _⟩ := (FUNCT_2.def2 _ _ _).mp hki
      have hLi := PBOOLE.msLambda_isManySortedSet X (fun x => FUNCT_1.apply (FUNCT_1.apply h x) i)
      rw [hkg]
      apply FUNCT_1.th2 hg hLi.1 (hdg.trans hLi.2.symm)
      intro x hx
      have hxX : x ∈ X := hdg ▸ hx
      rw [PBOOLE.msLambda_apply _ hxX, PBOOLE.msLambda_apply _ hxX, PBOOLE.msLambda_apply _ hif, hkg]
  exact WELLORD2.are_equipotent_symm
    ((WELLORD2.are_equipotent_fun _ _).mpr ⟨Φ, hΦ, hinj, hdΦ, hrng⟩)

/-- `FUNCT_6:53` (`Th53`): `product (Funcs(X, f))` is equipotent to `Funcs(X, product f)`. -/
theorem th53 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (X : TarskiSet.{u}) :
    TARSKI.are_equipotent (CARD_3.product (FuncsR X f)) (FUNCT_2.Funcs X (CARD_3.product f)) :=
  lm5 hf

/-- `FUNCT_6:def 10` (`Def10`): `commute f = curry' (uncurry f)`. -/
noncomputable def commute (f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_5.curry' (FUNCT_5.uncurry f)

theorem commute_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (commute f) :=
  FUNCT_5.curry'_isFunction _

theorem commute_isFunctionYielding (f : TarskiSet.{u}) :
    FUNCOP_1.isFunctionYielding (commute f) := fun _ hx => FUNCT_5.th33 hx

theorem def10 (f : TarskiSet.{u}) : commute f = FUNCT_5.curry' (FUNCT_5.uncurry f) := rfl

/-- `FUNCT_6:54` (`Th54`): `x ∈ dom (commute f) → (commute f).x is Function`. -/
theorem th54 {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (commute f)) :
    FUNCT_1.isFunction (FUNCT_1.apply (commute f) x) :=
  FUNCT_5.th33 hx

/-- `FUNCT_6:55` (`Th55`): `A ≠ ∅ ∧ B ≠ ∅ ∧ f ∈ Funcs(A, Funcs(B, C)) → commute f ∈ Funcs(B, Funcs(A, C))`. -/
theorem th55 {A B C f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ FUNCT_2.Funcs A (FUNCT_2.Funcs B C)) :
    commute f ∈ FUNCT_2.Funcs B (FUNCT_2.Funcs A C) := by
  have hAB : ZFMISC_1.product A B ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := exists_mem_of_ne_empty hA
    obtain ⟨b, hb⟩ := exists_mem_of_ne_empty hB
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩)
  exact (th10 hAB (th11 hf).1).2

/-- `FUNCT_6:56` (`Th56`): pointwise evaluation of `commute f`. -/
theorem th56 {A B C f g h x y : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ FUNCT_2.Funcs A (FUNCT_2.Funcs B C))
    (hx : x ∈ A) (hy : y ∈ B)
    (hfx : FUNCT_1.apply f x = g) (hcy : FUNCT_1.apply (commute f) y = h) :
    FUNCT_1.apply h x = FUNCT_1.apply g y ∧
      RELAT_1.dom h = A ∧ RELAT_1.dom g = B ∧
      RELAT_1.rng h ⊆ C ∧ RELAT_1.rng g ⊆ C := by
  obtain ⟨f', hf', hff, hdf, hrf⟩ := (FUNCT_2.def2 _ _ f).mp hf
  rw [hff] at hfx hcy hf
  have hgm : g ∈ FUNCT_2.Funcs B C := hfx ▸ hrf _ ((FUNCT_1.def3 hf'.2).mpr ⟨x, hdf.symm ▸ hx, rfl⟩)
  obtain ⟨g', hg', hgg, hdg, hrg⟩ := (FUNCT_2.def2 _ _ g).mp hgm
  rw [← hgg] at hdg hrg
  have hcm : commute f' ∈ FUNCT_2.Funcs B (FUNCT_2.Funcs A C) := th55 hA hB hf
  obtain ⟨c', hc', hcc, hdc, hrc⟩ := (FUNCT_2.def2 _ _ (commute f')).mp hcm
  have hhm : h ∈ FUNCT_2.Funcs A C := hcy ▸ hcc ▸ hrc _ ((FUNCT_1.def3 hc'.2).mpr ⟨y, hdc.symm ▸ hy, rfl⟩)
  obtain ⟨h', hh', hhh, hdh, hrh⟩ := (FUNCT_2.def2 _ _ h).mp hhm
  rw [← hhh] at hdh hrh
  refine ⟨?_, hdh, hdg, hrh, hrg⟩
  have h38 := FUNCT_5.th38 (hgg.symm ▸ hg') (hdf.symm ▸ hx) hfx.symm (hdg.symm ▸ hy)
  have hyc : y ∈ XTUPLE_0.proj1 (RELAT_1.dom (FUNCT_4.swapDom (FUNCT_5.uncurry f'))) :=
    (XTUPLE_0.def4 _ y).mpr ⟨x, swapDom_mem_dom.mpr h38.1⟩
  obtain ⟨k, _, heq, _, hak⟩ := (FUNCT_5.def1 (FUNCT_4.swapDom (FUNCT_5.uncurry f'))).2 y hyc
  have hhk : h = k := hcy.symm.trans heq
  rw [hhk, hak x (hhk ▸ hdh.symm ▸ hx), swapDom_apply_pair h38.1, h38.2.1]

/-- `FUNCT_6:57` (`Th57`): `commute (commute f) = f` for `f ∈ Funcs(A, Funcs(B, C))`. -/
theorem th57 {A B C f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ FUNCT_2.Funcs A (FUNCT_2.Funcs B C)) :
    commute (commute f) = f := by
  have hcf := th55 hA hB hf
  have hccf := th55 hB hA hcf
  obtain ⟨f', hf', hff, hdf, hrf⟩ := (FUNCT_2.def2 _ _ f).mp hf
  obtain ⟨cc', hcc', hcc, hdcc, hrcc⟩ := (FUNCT_2.def2 _ _ (commute (commute f))).mp hccf
  rw [hcc, hff]
  apply FUNCT_1.th2 hcc' hf' (hdcc.trans hdf.symm)
  intro x hx
  have hxA : x ∈ A := hdcc ▸ hx
  have hx1 : FUNCT_1.apply cc' x ∈ FUNCT_2.Funcs B C :=
    hrcc _ ((FUNCT_1.def3 hcc'.2).mpr ⟨x, hx, rfl⟩)
  have hx2 : FUNCT_1.apply f' x ∈ FUNCT_2.Funcs B C :=
    hrf _ ((FUNCT_1.def3 hf'.2).mpr ⟨x, hdf.symm ▸ hxA, rfl⟩)
  obtain ⟨g1, hg1, heq1, hdg1, _⟩ := (FUNCT_2.def2 _ _ _).mp hx1
  obtain ⟨g2, hg2, heq2, hdg2, _⟩ := (FUNCT_2.def2 _ _ _).mp hx2
  rw [heq1, heq2]
  apply FUNCT_1.th2 hg1 hg2 (hdg1.trans hdg2.symm)
  intro y hy
  have hyB : y ∈ B := hdg1 ▸ hy
  have h56a := th56 hA hB hf hxA hyB (hff.symm ▸ heq2) rfl
  have h56b := th56 hB hA hcf hyB hxA rfl (hcc.symm ▸ heq1)
  exact h56b.1.trans h56a.1

/-- `FUNCT_6:58` (`Th58`): `commute ∅ = ∅`. -/
theorem th58 : commute (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold commute
  rw [FUNCT_5.th43.1, FUNCT_5.th42.2]

/-- `FUNCT_6:59` (`Th59`): for function-yielding `f`, `dom (doms f) = dom f`. -/
theorem th59 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfy : FUNCOP_1.isFunctionYielding f) :
    RELAT_1.dom (doms f) = RELAT_1.dom f := by
  rw [(def2 f).1]
  apply eq_of_mem; intro x; rw [th19 hf x]
  exact ⟨And.left, fun hx => ⟨hx, hfy x hx⟩⟩

/-- `FUNCT_6:60` (`Th60`): for function-yielding `f`, `dom (rngs f) = dom f`. -/
theorem th60 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfy : FUNCOP_1.isFunctionYielding f) :
    RELAT_1.dom (rngs f) = RELAT_1.dom f := by
  rw [(def3 f).1]
  apply eq_of_mem; intro x; rw [th19 hf x]
  exact ⟨And.left, fun hx => ⟨hx, hfy x hx⟩⟩

end FUNCT_6
