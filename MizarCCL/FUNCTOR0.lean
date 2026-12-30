module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_3
public import MizarCCL.ALTCAT_1
public import MizarCCL.ALTCAT_2

/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# FUNCTOR0: Functors for Alternative Categories

Faithful 1-to-1 Lean 4 translation of Mizar MML article `FUNCTOR0`
(`vendor/mml/functor0.miz`) by Andrzej Trybulec (1996).

Covers:
- Preliminaries (`sch_ValOnPair`, `Th1`–`Th14`, and registrations).
- Bifunctions (`Def1`–`Def2`, `Th15`–`Th16`, and registrations).
- Unary transformations `MSUnTrans` (`Def3`–`Def4`, `Th17`–`Th19`, and registrations).
- Functors `BimapStr` / `FunctorStr` (`Def5`–`Def35`, `Th20`–`Th31`, and registrations).
- Composition and restriction of functors (`Def36`–`Def37`, `Th32`–`Th34`, and registrations).
- Inverse functors and (anti-)isomorphism of categories (`Def38`–`Def40`, `Th35`–`Th49`, and registrations).
-/

@[expose] public section

namespace FUNCTOR0

universe u

/-! ## Section 1: Preliminaries (`sch_ValOnPair`, `Th1`–`Th14`) -/

/-- `FUNCTOR0:sch 1` (`ValOnPair`) — evaluating a function defined as a set of pairs
    `{[[o, o'], F(o, o')] : o, o' ∈ X ∧ P(o, o')}` at `(x1, x2)`. -/
theorem sch_ValOnPair {X f x1 x2 : TarskiSet.{u}}
    {F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {P : TarskiSet.{u} → TarskiSet.{u} → Prop}
    (hf : FUNCT_1.isFunction f) (hx1 : x1 ∈ X) (hx2 : x2 ∈ X)
    (hdef : ∀ z, z ∈ f ↔ ∃ o o', o ∈ X ∧ o' ∈ X ∧ P o o' ∧ z = TARSKI.pair (TARSKI.pair o o') (F o o'))
    (hP : P x1 x2) :
    FUNCT_1.apply f (TARSKI.pair x1 x2) = F x1 x2 := by
  have hmem : TARSKI.pair (TARSKI.pair x1 x2) (F x1 x2) ∈ f :=
    (hdef _).mpr ⟨x1, x2, hx1, hx2, hP, rfl⟩
  exact ((FUNCT_1.th1 hf.2).mp hmem).2.symm

/-- `FUNCTOR0:1` (`Th1`) — `{}` is a `Function of A, {}`. -/
private theorem empty_isFunction : FUNCT_1.isFunction (∅ : TarskiSet.{u}) :=
  ⟨fun p hp => False.elim ((XBOOLE_0.empty_iff p).mp hp),
   fun _ _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩

private theorem empty_isFunctionOf_empty (Y : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) Y :=
  ⟨⟨empty_isFunction, fun p hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩,
   fun _ => RELAT_1.th38.1, fun _ => rfl⟩

theorem mapsTo_isFunctionOf {X Y y : TarskiSet.{u}} (hy : y ∈ Y) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo X y) X Y := by
  have hf := FUNCOP_1.mapsTo_isFunction X y
  have hrel : RELSET_1.isRelationOf (FUNCOP_1.mapsTo X y) X Y := fun p hp => by
    rcases hf.1 p hp with ⟨a, b, rfl⟩
    have ⟨ha, hb⟩ := (FUNCT_1.th1 hf.2).mp hp
    rw [FUNCOP_1.mapsTo_dom] at ha
    rw [hb, FUNCOP_1.th7 ha]
    exact ZFMISC_1.th87.mpr ⟨ha, hy⟩
  exact ⟨⟨hf, hrel⟩, fun _ => FUNCOP_1.mapsTo_dom X y, fun hY =>
    False.elim ((XBOOLE_0.empty_iff y).mp (hY ▸ hy))⟩

theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hff := FUNCT_2.functionOf_isFunction hf
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hcf := FUNCT_1.comp_isFunction hff hgf
  have hrel : RELSET_1.isRelationOf (RELAT_1.comp f g) A C := fun p hp => by
    rcases hcf.1 p hp with ⟨x, z, rfl⟩
    rcases (RELAT_1.def8 f g x z).mp hp with ⟨y, hxy, hyz⟩
    exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1, (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2⟩
  refine ⟨⟨hcf, hrel⟩, fun hC => ?_, fun hC => ?_⟩
  · refine TARSKI.extensionality fun x => by
      rw [FUNCT_1.th11 hff.2, hf.2.1 hB, hg.2.1 hC]
      exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hf hB hx⟩⟩
  · refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
    rcases (ZFMISC_1.def2 A C p).mp (hrel p hp) with ⟨_, _, _, hz, _⟩
    rw [hC] at hz; exact False.elim ((XBOOLE_0.empty_iff _).mp hz)

theorem productFunc_isFunctionOf {A1 A2 B1 B2 f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A1 B1) (hg : FUNCT_2.isFunctionOf g A2 B2) :
    FUNCT_2.isFunctionOf (FUNCT_3.productFunc f g) (ZFMISC_1.product A1 A2) (ZFMISC_1.product B1 B2) := by
  have hpf := FUNCT_3.productFunc_isFunction f g
  have hff := FUNCT_2.functionOf_isFunction hf
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hrel : RELSET_1.isRelationOf (FUNCT_3.productFunc f g) (ZFMISC_1.product A1 A2) (ZFMISC_1.product B1 B2) := fun p hp => by
    rcases hpf.1 p hp with ⟨x, y, rfl⟩
    have ⟨hx, hy⟩ := (FUNCT_1.th1 hpf.2).mp hp
    rw [FUNCT_3.productFunc_dom] at hx
    rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨a1, a2, ha1, ha2, rfl⟩
    have hval : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair a1 a2) =
        TARSKI.pair (FUNCT_1.apply f a1) (FUNCT_1.apply g a2) := FUNCT_3.def8 ha1 ha2
    rw [hy, hval]
    have ha1A : a1 ∈ A1 := by
      rcases (RELAT_1.dom_iff f a1).mp ha1 with ⟨b1, hb1⟩; exact (ZFMISC_1.th87.mp (hf.1.2 _ hb1)).1
    have ha2A : a2 ∈ A2 := by
      rcases (RELAT_1.dom_iff g a2).mp ha2 with ⟨b2, hb2⟩; exact (ZFMISC_1.th87.mp (hg.1.2 _ hb2)).1
    have hb1B : FUNCT_1.apply f a1 ∈ B1 := FUNCT_2.functionOf_rng_sub hf _ (FUNCT_1.th3 hff.2 ha1)
    have hb2B : FUNCT_1.apply g a2 ∈ B2 := FUNCT_2.functionOf_rng_sub hg _ (FUNCT_1.th3 hgf.2 ha2)
    exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha1A, ha2A⟩, ZFMISC_1.th87.mpr ⟨hb1B, hb2B⟩⟩
  refine ⟨⟨hpf, hrel⟩, fun hB => ?_, fun hB => ?_⟩
  · have hB1 : B1 ≠ (∅ : TarskiSet.{u}) := fun h => hB (ZFMISC_1.th90.mpr (Or.inl h))
    have hB2 : B2 ≠ (∅ : TarskiSet.{u}) := fun h => hB (ZFMISC_1.th90.mpr (Or.inr h))
    rw [FUNCT_3.productFunc_dom, hf.2.1 hB1, hg.2.1 hB2]
  · refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
    rcases (ZFMISC_1.def2 _ _ p).mp (hrel p hp) with ⟨_, _, _, hy, _⟩
    rw [hB] at hy; exact False.elim ((XBOOLE_0.empty_iff _).mp hy)

theorem msComp_isManySortedSet {I1 I2 f B : TarskiSet.{u}}
    (hI2 : I2 ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f I1 I2)
    (hB : PBOOLE.isManySortedSet I2 B) :
    PBOOLE.isManySortedSet I1 (RELAT_1.comp f B) := by
  have hff := FUNCT_2.functionOf_isFunction hf
  refine ⟨FUNCT_1.comp_isFunction hff hB.1, ?_⟩
  refine TARSKI.extensionality fun x => by
    rw [FUNCT_1.th11 hff.2, hf.2.1 hI2, hB.2]
    exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hf hI2 hx⟩⟩

theorem th1 (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (∅ : TarskiSet.{u}) A (∅ : TarskiSet.{u}) :=
  ⟨⟨empty_isFunction, fun p hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩,
   fun hne => False.elim (hne rfl),
   fun _ => rfl⟩

/-- `FUNCTOR0:2` (`Th2`) — for a `ManySortedSet` `M` of `I`, `M * id I = M`. -/
theorem th2 {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    RELAT_1.comp (RELAT_1.id I) M = M := by
  rw [← hM.2]
  exact RELAT_1.th51 hM.1.1 (fun _ h => h)

/-- Cluster registration: `~∅` is empty. -/
theorem swapDom_empty : FUNCT_4.swapDom (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
  rcases (FUNCT_4.swapDom_isFunction (∅ : TarskiSet.{u})).1 p hp with ⟨x, y, rfl⟩
  have hx : x ∈ RELAT_1.dom (FUNCT_4.swapDom (∅ : TarskiSet.{u})) := RELAT_1.pair_mem_dom hp
  rcases ((FUNCT_4.def2 (∅ : TarskiSet.{u})).1 x).mp hx with ⟨a, b, _, hab⟩
  rw [RELAT_1.th38.1] at hab
  exact False.elim ((XBOOLE_0.empty_iff _).mp hab)

/-- Cluster registration: `[:∅, g:]` is empty. -/
theorem productFunc_empty_left (g : TarskiSet.{u}) :
    FUNCT_3.productFunc (∅ : TarskiSet.{u}) g = (∅ : TarskiSet.{u}) := by
  refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
  rcases (FUNCT_3.productFunc_isFunction (∅ : TarskiSet.{u}) g).1 p hp with ⟨x, y, rfl⟩
  have hx : x ∈ RELAT_1.dom (FUNCT_3.productFunc (∅ : TarskiSet.{u}) g) := RELAT_1.pair_mem_dom hp
  rw [FUNCT_3.productFunc_dom, RELAT_1.th38.1, ZFMISC_1.th90.mpr (Or.inl rfl)] at hx
  exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

/-- Cluster registration: `[:g, ∅:]` is empty. -/
theorem productFunc_empty_right (g : TarskiSet.{u}) :
    FUNCT_3.productFunc g (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
  rcases (FUNCT_3.productFunc_isFunction g (∅ : TarskiSet.{u})).1 p hp with ⟨x, y, rfl⟩
  have hx : x ∈ RELAT_1.dom (FUNCT_3.productFunc g (∅ : TarskiSet.{u})) := RELAT_1.pair_mem_dom hp
  rw [FUNCT_3.productFunc_dom, RELAT_1.th38.1, ZFMISC_1.th90.mpr (Or.inr rfl)] at hx
  exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

/-- `FUNCTOR0:3` (`Th3`) — `f.:id A = (~f).:id A`. -/
theorem th3 (A : TarskiSet.{u}) {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.image f (RELAT_1.id A) = RELAT_1.image (FUNCT_4.swapDom f) (RELAT_1.id A) := by
  have hsf := FUNCT_4.swapDom_isFunction f
  refine TARSKI.extensionality fun y => by
    rw [FUNCT_1.def6 hf.2, FUNCT_1.def6 hsf.2]
    constructor
    · rintro ⟨x, hxd, hxid, rfl⟩
      rcases (FUNCT_1.id_isFunction A).1 x hxid with ⟨a, b, rfl⟩
      have ⟨ha, hab⟩ := (RELAT_1.def10 A a b).mp hxid
      subst hab
      have hxd' : TARSKI.pair a a ∈ RELAT_1.dom (FUNCT_4.swapDom f) :=
        (FUNCT_4.th42 f a a).mp hxd
      refine ⟨TARSKI.pair a a, hxd', hxid, (FUNCT_4.th43 hxd').symm⟩
    · rintro ⟨x, hxd, hxid, rfl⟩
      rcases (FUNCT_1.id_isFunction A).1 x hxid with ⟨a, b, rfl⟩
      have ⟨ha, hab⟩ := (RELAT_1.def10 A a b).mp hxid
      subst hab
      have hxd' : TARSKI.pair a a ∈ RELAT_1.dom f := (FUNCT_4.th42 f a a).mpr hxd
      refine ⟨TARSKI.pair a a, hxd', hxid, FUNCT_4.th43 hxd⟩

/-- `FUNCTOR0:4` (`Th4`) — for `f : X → Y`, `f` is onto iff `[:f, f:]` is onto. -/
theorem th4 {X Y f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y) :
    RELAT_1.rng f = Y ↔ RELAT_1.rng (FUNCT_3.productFunc f f) = ZFMISC_1.product Y Y := by
  have hff := FUNCT_2.functionOf_isFunction hf
  rw [FUNCT_3.th67 hff hff]
  constructor
  · intro h; rw [h]
  · intro h
    by_cases hY : Y = (∅ : TarskiSet.{u})
    · rw [hY]
      exact XBOOLE_0.def10.mpr ⟨hY ▸ FUNCT_2.functionOf_rng_sub hf, XBOOLE_1.th2⟩
    · exact TARSKI.extensionality fun y => ⟨fun hy => FUNCT_2.functionOf_rng_sub hf y hy, fun hy => by
        have hyy : TARSKI.pair y y ∈ ZFMISC_1.product Y Y := ZFMISC_1.th87.mpr ⟨hy, hy⟩
        rw [← h] at hyy
        exact (ZFMISC_1.th87.mp hyy).1⟩

/-- Cluster registration: if `f` is `Function-yielding`, then `~f` is `Function-yielding`. -/
theorem swapDom_isFunctionYielding {f : TarskiSet.{u}} (hf : FUNCOP_1.isFunctionYielding f) :
    FUNCOP_1.isFunctionYielding (FUNCT_4.swapDom f) :=
  ALTCAT_2.swapDom_isFunctionYielding hf

/-- `FUNCTOR0:5` (`Th5`) — `~([:A, B:] --> a) = [:B, A:] --> a`. -/
theorem th5 (A B a : TarskiSet.{u}) :
    FUNCT_4.swapDom (FUNCOP_1.mapsTo (ZFMISC_1.product A B) a) =
      FUNCOP_1.mapsTo (ZFMISC_1.product B A) a := by
  have hf := FUNCOP_1.mapsTo_isFunction (ZFMISC_1.product A B) a
  have hg := FUNCOP_1.mapsTo_isFunction (ZFMISC_1.product B A) a
  have hsf := FUNCT_4.swapDom_isFunction (FUNCOP_1.mapsTo (ZFMISC_1.product A B) a)
  have hdom : RELAT_1.dom (FUNCT_4.swapDom (FUNCOP_1.mapsTo (ZFMISC_1.product A B) a)) =
      ZFMISC_1.product B A := by
    refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨x, y, rfl, hxy⟩
      rw [FUNCOP_1.mapsTo_dom] at hxy
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hxy
      exact ZFMISC_1.th87.mpr ⟨hy, hx⟩
    · rcases (ZFMISC_1.def2 B A p).mp hp with ⟨y, x, hy, hx, rfl⟩
      exact (FUNCT_4.th42 _ x y).mp (FUNCOP_1.mapsTo_dom _ _ ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  refine FUNCT_1.th2 hsf hg (hdom.trans (FUNCOP_1.mapsTo_dom _ _).symm) (fun p hp => ?_)
  have hpBA : p ∈ ZFMISC_1.product B A := hdom ▸ hp
  rcases (ZFMISC_1.def2 B A p).mp hpBA with ⟨y, x, hy, hx, rfl⟩
  rw [FUNCT_4.th43 hp, FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨hx, hy⟩), FUNCOP_1.th7 hpBA]

/-- `FUNCTOR0:6` (`Th6`) — for one-to-one `f, g`, `[:f, g:]" = [:f", g":]`. -/
theorem th6 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf1 : FUNCT_1.isOneToOne f) (hg1 : FUNCT_1.isOneToOne g) :
    FUNCT_1.inv (FUNCT_3.productFunc f g) = FUNCT_3.productFunc (FUNCT_1.inv f) (FUNCT_1.inv g) := by
  have hfg := FUNCT_3.productFunc_isFunction f g
  have hfg1 : FUNCT_1.isOneToOne (FUNCT_3.productFunc f g) := by
    intro p1 p2 hp1 hp2 heq
    rw [FUNCT_3.productFunc_dom] at hp1 hp2
    rcases (ZFMISC_1.def2 _ _ p1).mp hp1 with ⟨x1, y1, hx1, hy1, rfl⟩
    rcases (ZFMISC_1.def2 _ _ p2).mp hp2 with ⟨x2, y2, hx2, hy2, rfl⟩
    have h1 : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x1 y1) =
        TARSKI.pair (FUNCT_1.apply f x1) (FUNCT_1.apply g y1) := FUNCT_3.def8 hx1 hy1
    have h2 : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x2 y2) =
        TARSKI.pair (FUNCT_1.apply f x2) (FUNCT_1.apply g y2) := FUNCT_3.def8 hx2 hy2
    rw [h1, h2] at heq
    rcases XTUPLE_0.th1 heq with ⟨hfx, hgy⟩
    rw [hf1 x1 x2 hx1 hx2 hfx, hg1 y1 y2 hy1 hy2 hgy]
  have hinv_fg := FUNCT_1.inv_isFunction hfg hfg1
  have hinv_f := FUNCT_1.inv_isFunction hf hf1
  have hinv_g := FUNCT_1.inv_isFunction hg hg1
  have hprod_inv := FUNCT_3.productFunc_isFunction (FUNCT_1.inv f) (FUNCT_1.inv g)
  have hdom : RELAT_1.dom (FUNCT_1.inv (FUNCT_3.productFunc f g)) =
      RELAT_1.dom (FUNCT_3.productFunc (FUNCT_1.inv f) (FUNCT_1.inv g)) := by
    rw [← (FUNCT_1.th33 hfg1).1, FUNCT_3.th67 hf hg, FUNCT_3.productFunc_dom,
        ← (FUNCT_1.th33 hf1).1, ← (FUNCT_1.th33 hg1).1]
  refine FUNCT_1.th2 hinv_fg hprod_inv hdom (fun p hp => ?_)
  have hp' : p ∈ ZFMISC_1.product (RELAT_1.rng f) (RELAT_1.rng g) := by
    rw [← (FUNCT_1.th33 hfg1).1, FUNCT_3.th67 hf hg] at hp; exact hp
  rcases (ZFMISC_1.def2 _ _ p).mp hp' with ⟨u, v, hu, hv, rfl⟩
  rcases (FUNCT_1.def3 hf.2).mp hu with ⟨x, hx, rfl⟩
  rcases (FUNCT_1.def3 hg.2).mp hv with ⟨y, hy, rfl⟩
  have hxy : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.productFunc f g) :=
    FUNCT_3.productFunc_dom f g ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hfx_dom : FUNCT_1.apply f x ∈ RELAT_1.dom (FUNCT_1.inv f) :=
    (FUNCT_1.th33 hf1).1 ▸ FUNCT_1.th3 hf.2 hx
  have hgy_dom : FUNCT_1.apply g y ∈ RELAT_1.dom (FUNCT_1.inv g) :=
    (FUNCT_1.th33 hg1).1 ▸ FUNCT_1.th3 hg.2 hy
  have h1 : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) := FUNCT_3.def8 hx hy
  have hL : FUNCT_1.apply (FUNCT_1.inv (FUNCT_3.productFunc f g))
      (TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y)) = TARSKI.pair x y := by
    rw [← h1]; exact (FUNCT_1.th34 hfg hfg1 hxy).1
  rw [hL]
  change TARSKI.pair x y = BINOP_1.apply2 (FUNCT_3.productFunc (FUNCT_1.inv f) (FUNCT_1.inv g))
    (FUNCT_1.apply f x) (FUNCT_1.apply g y)
  rw [FUNCT_3.def8 hfx_dom hgy_dom, (FUNCT_1.th34 hf hf1 hx).1, (FUNCT_1.th34 hg hg1 hy).1]

/-- `FUNCTOR0:7` (`Th7`) — if `[:f, f:]` is one-to-one, then `f` is one-to-one. -/
theorem th7 {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f)
    (h1 : FUNCT_1.isOneToOne (FUNCT_3.productFunc f f)) :
    FUNCT_1.isOneToOne f := by
  intro x1 x2 hx1 hx2 heq
  have hp1 : TARSKI.pair x1 x1 ∈ RELAT_1.dom (FUNCT_3.productFunc f f) :=
    FUNCT_3.productFunc_dom f f ▸ ZFMISC_1.th87.mpr ⟨hx1, hx1⟩
  have hp2 : TARSKI.pair x2 x2 ∈ RELAT_1.dom (FUNCT_3.productFunc f f) :=
    FUNCT_3.productFunc_dom f f ▸ ZFMISC_1.th87.mpr ⟨hx2, hx2⟩
  have hval : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x1 x1) =
      FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x2 x2) := by
    change BINOP_1.apply2 (FUNCT_3.productFunc f f) x1 x1 = BINOP_1.apply2 (FUNCT_3.productFunc f f) x2 x2
    rw [FUNCT_3.def8 hx1 hx1, FUNCT_3.def8 hx2 hx2, heq]
  exact (XTUPLE_0.th1 (h1 _ _ hp1 hp2 hval)).1

/-- `FUNCTOR0:8` (`Th8`) — if `f` is one-to-one, then `~f` is one-to-one. -/
theorem th8 {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (FUNCT_4.swapDom f) := by
  intro p1 p2 hp1 hp2 heq
  rcases ((FUNCT_4.def2 f).1 p1).mp hp1 with ⟨x1, y1, rfl, h1⟩
  rcases ((FUNCT_4.def2 f).1 p2).mp hp2 with ⟨x2, y2, rfl, h2⟩
  rw [FUNCT_4.th43 hp1, FUNCT_4.th43 hp2] at heq
  rcases XTUPLE_0.th1 (hf1 _ _ h1 h2 heq) with ⟨rfl, rfl⟩
  rfl

/-- `FUNCTOR0:9` (`Th9`) — if `~[:f, g:]` is one-to-one, then `[:g, f:]` is one-to-one. -/
theorem th9 {f g : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g)
    (h1 : FUNCT_1.isOneToOne (FUNCT_4.swapDom (FUNCT_3.productFunc f g))) :
    FUNCT_1.isOneToOne (FUNCT_3.productFunc g f) := by
  intro p1 p2 hp1 hp2 heq
  rw [FUNCT_3.productFunc_dom] at hp1 hp2
  rcases (ZFMISC_1.def2 _ _ p1).mp hp1 with ⟨y1, x1, hy1, hx1, rfl⟩
  rcases (ZFMISC_1.def2 _ _ p2).mp hp2 with ⟨y2, x2, hy2, hx2, rfl⟩
  have hv1 : FUNCT_1.apply (FUNCT_3.productFunc g f) (TARSKI.pair y1 x1) =
      TARSKI.pair (FUNCT_1.apply g y1) (FUNCT_1.apply f x1) := FUNCT_3.def8 hy1 hx1
  have hv2 : FUNCT_1.apply (FUNCT_3.productFunc g f) (TARSKI.pair y2 x2) =
      TARSKI.pair (FUNCT_1.apply g y2) (FUNCT_1.apply f x2) := FUNCT_3.def8 hy2 hx2
  rw [hv1, hv2] at heq
  rcases XTUPLE_0.th1 heq with ⟨hgy, hfx⟩
  have hq1 : TARSKI.pair y1 x1 ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) :=
    (FUNCT_4.th42 _ x1 y1).mp (FUNCT_3.productFunc_dom f g ▸ ZFMISC_1.th87.mpr ⟨hx1, hy1⟩)
  have hq2 : TARSKI.pair y2 x2 ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) :=
    (FUNCT_4.th42 _ x2 y2).mp (FUNCT_3.productFunc_dom f g ▸ ZFMISC_1.th87.mpr ⟨hx2, hy2⟩)
  have hsw : FUNCT_1.apply (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) (TARSKI.pair y1 x1) =
      FUNCT_1.apply (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) (TARSKI.pair y2 x2) := by
    rw [FUNCT_4.th43 hq1, FUNCT_4.th43 hq2]
    change BINOP_1.apply2 (FUNCT_3.productFunc f g) x1 y1 = BINOP_1.apply2 (FUNCT_3.productFunc f g) x2 y2
    rw [FUNCT_3.def8 hx1 hy1, FUNCT_3.def8 hx2 hy2, hfx, hgy]
  exact h1 _ _ hq1 hq2 hsw

/-- `FUNCTOR0:10` (`Th10`) — for one-to-one `f, g`, `(~[:f, g:])" = ~([:g, f:]")`. -/
theorem th10 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf1 : FUNCT_1.isOneToOne f) (hg1 : FUNCT_1.isOneToOne g) :
    FUNCT_1.inv (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) =
      FUNCT_4.swapDom (FUNCT_1.inv (FUNCT_3.productFunc g f)) := by
  have hfg := FUNCT_3.productFunc_isFunction f g
  have hgf := FUNCT_3.productFunc_isFunction g f
  have hfg1 : FUNCT_1.isOneToOne (FUNCT_3.productFunc f g) := by
    intro p1 p2 hp1 hp2 heq
    rw [FUNCT_3.productFunc_dom] at hp1 hp2
    rcases (ZFMISC_1.def2 _ _ p1).mp hp1 with ⟨x1, y1, hx1, hy1, rfl⟩
    rcases (ZFMISC_1.def2 _ _ p2).mp hp2 with ⟨x2, y2, hx2, hy2, rfl⟩
    have hv1 : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x1 y1) =
        TARSKI.pair (FUNCT_1.apply f x1) (FUNCT_1.apply g y1) := FUNCT_3.def8 hx1 hy1
    have hv2 : FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x2 y2) =
        TARSKI.pair (FUNCT_1.apply f x2) (FUNCT_1.apply g y2) := FUNCT_3.def8 hx2 hy2
    rw [hv1, hv2] at heq
    rcases XTUPLE_0.th1 heq with ⟨hfx, hgy⟩
    rw [hf1 x1 x2 hx1 hx2 hfx, hg1 y1 y2 hy1 hy2 hgy]
  have hsfg := FUNCT_4.swapDom_isFunction (FUNCT_3.productFunc f g)
  have hsfg1 : FUNCT_1.isOneToOne (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) := th8 hfg hfg1
  have hgf1 : FUNCT_1.isOneToOne (FUNCT_3.productFunc g f) := th9 hf hg hsfg1
  have hLHS := FUNCT_1.inv_isFunction hsfg hsfg1
  have hRHS := FUNCT_4.swapDom_isFunction (FUNCT_1.inv (FUNCT_3.productFunc g f))
  have hdom_LHS : RELAT_1.dom (FUNCT_1.inv (FUNCT_4.swapDom (FUNCT_3.productFunc f g))) =
      ZFMISC_1.product (RELAT_1.rng f) (RELAT_1.rng g) := by
    rw [← (FUNCT_1.th33 hsfg1).1]
    refine TARSKI.extensionality fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · exact FUNCT_3.th67 hf hg ▸ FUNCT_4.th41 hfg q hq
    · rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨u, v, hu, hv, rfl⟩
      rcases (FUNCT_1.def3 hf.2).mp hu with ⟨x, hx, rfl⟩
      rcases (FUNCT_1.def3 hg.2).mp hv with ⟨y, hy, rfl⟩
      have hdom_yx : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) :=
        (FUNCT_4.th42 _ x y).mp (FUNCT_3.productFunc_dom f g ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)
      refine (FUNCT_1.def3 hsfg.2).mpr ⟨TARSKI.pair y x, hdom_yx, ?_⟩
      rw [FUNCT_4.th43 hdom_yx]
      exact (FUNCT_3.def8 hx hy).symm
  have hdom_RHS : RELAT_1.dom (FUNCT_4.swapDom (FUNCT_1.inv (FUNCT_3.productFunc g f))) =
      ZFMISC_1.product (RELAT_1.rng f) (RELAT_1.rng g) := by
    refine TARSKI.extensionality fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · rcases ((FUNCT_4.def2 _).1 q).mp hq with ⟨v, u, rfl, hvu⟩
      rw [← (FUNCT_1.th33 hgf1).1, FUNCT_3.th67 hg hf] at hvu
      have ⟨hv, hu⟩ := ZFMISC_1.th87.mp hvu
      exact ZFMISC_1.th87.mpr ⟨hu, hv⟩
    · rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨u, v, hu, hv, rfl⟩
      exact (FUNCT_4.th42 _ v u).mp ((FUNCT_1.th33 hgf1).1 ▸ (FUNCT_3.th67 hg hf).symm ▸ ZFMISC_1.th87.mpr ⟨hv, hu⟩)
  refine FUNCT_1.th2 hLHS hRHS (hdom_LHS.trans hdom_RHS.symm) (fun q hq => ?_)
  have hq' : q ∈ ZFMISC_1.product (RELAT_1.rng f) (RELAT_1.rng g) := hdom_LHS ▸ hq
  rcases (ZFMISC_1.def2 _ _ q).mp hq' with ⟨u, v, hu, hv, rfl⟩
  rcases (FUNCT_1.def3 hf.2).mp hu with ⟨x, hx, rfl⟩
  rcases (FUNCT_1.def3 hg.2).mp hv with ⟨y, hy, rfl⟩
  have hdom_yx : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) :=
    (FUNCT_4.th42 _ x y).mp (FUNCT_3.productFunc_dom f g ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  have hval_yx : FUNCT_1.apply (FUNCT_4.swapDom (FUNCT_3.productFunc f g)) (TARSKI.pair y x) =
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) := by
    rw [FUNCT_4.th43 hdom_yx]; exact FUNCT_3.def8 hx hy
  have hLHS_val : FUNCT_1.apply (FUNCT_1.inv (FUNCT_4.swapDom (FUNCT_3.productFunc f g)))
      (TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y)) = TARSKI.pair y x := by
    rw [← hval_yx]; exact (FUNCT_1.th34 hsfg hsfg1 hdom_yx).1
  have hq_RHS : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) ∈
      RELAT_1.dom (FUNCT_4.swapDom (FUNCT_1.inv (FUNCT_3.productFunc g f))) :=
    hdom_RHS.symm ▸ hq'
  have hdom_yx_gf : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_3.productFunc g f) :=
    FUNCT_3.productFunc_dom g f ▸ ZFMISC_1.th87.mpr ⟨hy, hx⟩
  have hval_gf : FUNCT_1.apply (FUNCT_3.productFunc g f) (TARSKI.pair y x) =
      TARSKI.pair (FUNCT_1.apply g y) (FUNCT_1.apply f x) := FUNCT_3.def8 hy hx
  rw [hLHS_val, FUNCT_4.th43 hq_RHS, ← hval_gf, (FUNCT_1.th34 hgf hgf1 hdom_yx_gf).1]

/-- `FUNCTOR0:11` (`Th11`) — for onto `f : A → B`, `id B ⊆ [:f, f:].:id A`. -/
theorem th11 {A B f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B) (honto : RELAT_1.rng f = B) :
    RELAT_1.id B ⊆ RELAT_1.image (FUNCT_3.productFunc f f) (RELAT_1.id A) := by
  have hff := FUNCT_2.functionOf_isFunction hf
  have hpf := FUNCT_3.productFunc_isFunction f f
  intro p hp
  rcases (FUNCT_1.id_isFunction B).1 p hp with ⟨b1, b2, rfl⟩
  have ⟨hb1, heq⟩ := (RELAT_1.def10 B b1 b2).mp hp
  subst heq
  rw [← honto] at hb1
  rcases (FUNCT_1.def3 hff.2).mp hb1 with ⟨a, ha, rfl⟩
  have haA : a ∈ A := by
    by_cases hB0 : B = (∅ : TarskiSet.{u})
    · rw [hB0] at honto
      have : a ∈ RELAT_1.dom f := ha
      have hfa : FUNCT_1.apply f a ∈ RELAT_1.rng f := FUNCT_1.th3 hff.2 this
      rw [honto] at hfa
      exact False.elim ((XBOOLE_0.empty_iff _).mp hfa)
    · exact hf.2.1 hB0 ▸ ha
  refine (FUNCT_1.def6 hpf.2).mpr ⟨TARSKI.pair a a,
    FUNCT_3.productFunc_dom f f ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩,
    (RELAT_1.def10 A a a).mpr ⟨haA, rfl⟩, (FUNCT_3.def8 ha ha).symm⟩

/-- `FUNCTOR0:12` (`Th12`) — for function-yielding `F, G` and function `f`, `(G ** F) * f = (G * f) ** (F * f)`. -/
theorem th12 {F G f : TarskiSet.{u}}
    (hF_fun : FUNCT_1.isFunction F) (hG_fun : FUNCT_1.isFunction G)
    (_hF : FUNCOP_1.isFunctionYielding F) (_hG : FUNCOP_1.isFunctionYielding G)
    (hf : FUNCT_1.isFunction f) :
    RELAT_1.comp f (PBOOLE.msComp G F) =
      PBOOLE.msComp (RELAT_1.comp f G) (RELAT_1.comp f F) := by
  have hGF_fun := PBOOLE.msComp_isFunction G F
  have hLHS := FUNCT_1.comp_isFunction hf hGF_fun
  have hfG := FUNCT_1.comp_isFunction hf hG_fun
  have hfF := FUNCT_1.comp_isFunction hf hF_fun
  have hRHS := PBOOLE.msComp_isFunction (RELAT_1.comp f G) (RELAT_1.comp f F)
  have hdom : RELAT_1.dom (RELAT_1.comp f (PBOOLE.msComp G F)) =
      RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp f G) (RELAT_1.comp f F)) := by
    refine TARSKI.extensionality fun x => by
      rw [FUNCT_1.th11 hf.2, (PBOOLE.def19 G F).1, (PBOOLE.def19 _ _).1,
          XBOOLE_0.def4, XBOOLE_0.def4, FUNCT_1.th11 hf.2, FUNCT_1.th11 hf.2]
      exact ⟨fun ⟨hx, hF1, hG1⟩ => ⟨⟨hx, hF1⟩, ⟨hx, hG1⟩⟩,
             fun ⟨⟨hx, hF1⟩, ⟨_, hG1⟩⟩ => ⟨hx, hF1, hG1⟩⟩
  refine FUNCT_1.th2 hLHS hRHS hdom (fun x hx => ?_)
  have hx1 : x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ RELAT_1.dom (PBOOLE.msComp G F) :=
    (FUNCT_1.th11 hf.2).mp hx
  have ⟨hF1, hG1⟩ := (XBOOLE_0.def4 _ _ _).mp ((PBOOLE.def19 G F).1 ▸ hx1.2)
  have hx_fG : x ∈ RELAT_1.dom (RELAT_1.comp f G) := (FUNCT_1.th11 hf.2).mpr ⟨hx1.1, hG1⟩
  have hx_fF : x ∈ RELAT_1.dom (RELAT_1.comp f F) := (FUNCT_1.th11 hf.2).mpr ⟨hx1.1, hF1⟩
  have hx_RHS : x ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp f G) (RELAT_1.comp f F)) :=
    (PBOOLE.def19 _ _).1.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx_fF, hx_fG⟩
  rw [FUNCT_1.th12 hf.2 hGF_fun.2 hx,
      (PBOOLE.def19 G F).2 _ hx1.2,
      (PBOOLE.def19 _ _).2 _ hx_RHS,
      FUNCT_1.th12 hf.2 hG_fun.2 hx_fG,
      FUNCT_1.th12 hf.2 hF_fun.2 hx_fF]

/-- Redefinition: for `f : [:A, B:] → C`, `~f : [:B, A:] → C`. -/
theorem swapDom_isFunctionOf {A B C f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product A B) C) :
    FUNCT_2.isFunctionOf (FUNCT_4.swapDom f) (ZFMISC_1.product B A) C := by
  have hpart := FUNCT_4.th48 hf.1
  have hff := FUNCT_2.functionOf_isFunction hf
  have hdom_sw : ∀ hC : C ≠ (∅ : TarskiSet.{u}), RELAT_1.dom (FUNCT_4.swapDom f) = ZFMISC_1.product B A := fun hC => by
    refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases ((FUNCT_4.def2 f).1 p).mp hp with ⟨x, y, rfl, hxy⟩
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (hf.2.1 hC ▸ hxy)
      exact ZFMISC_1.th87.mpr ⟨hy, hx⟩
    · rcases (ZFMISC_1.def2 B A p).mp hp with ⟨y, x, hy, hx, rfl⟩
      exact (FUNCT_4.th42 f x y).mp ((hf.2.1 hC).symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  refine ⟨hpart, hdom_sw, fun hC => ?_⟩
  rw [hf.2.2 hC, swapDom_empty]

/-- `FUNCTOR0:13` (`Th13`) — for `f : [:A, B:] → C`, if `~f` is onto then `f` is onto. -/
theorem th13 {A B C f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product A B) C)
    (honto : RELAT_1.rng (FUNCT_4.swapDom f) = C) :
    RELAT_1.rng f = C := by
  have hff := FUNCT_2.functionOf_isFunction hf
  exact XBOOLE_0.def10.mpr ⟨FUNCT_2.functionOf_rng_sub hf, honto ▸ FUNCT_4.th41 hff⟩

/-- `FUNCTOR0:14` (`Th14`) — for non-empty `B` and `f : A → B`, `[:f, f:].:id A ⊆ id B`. -/
theorem th14 {A B f : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) :
    RELAT_1.image (FUNCT_3.productFunc f f) (RELAT_1.id A) ⊆ RELAT_1.id B := by
  have hpf := FUNCT_3.productFunc_isFunction f f
  intro p hp
  rcases (FUNCT_1.def6 hpf.2).mp hp with ⟨x, hxd, hxid, rfl⟩
  rcases (FUNCT_1.id_isFunction A).1 x hxid with ⟨a1, a2, rfl⟩
  have ⟨ha1, heq⟩ := (RELAT_1.def10 A a1 a2).mp hxid
  subst heq
  have ha_dom : a1 ∈ RELAT_1.dom f := hf.2.1 hB ▸ ha1
  have hval : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair a1 a1) =
      TARSKI.pair (FUNCT_1.apply f a1) (FUNCT_1.apply f a1) := FUNCT_3.def8 ha_dom ha_dom
  rw [hval]
  exact (RELAT_1.def10 B _ _).mpr ⟨FUNCT_2.th5 hf hB ha1, rfl⟩

/-! ## Section 2: Bifunctions (`Def1`–`Def2`, `Th15`–`Th16`) -/

/-- Mode `bifunction of A, B`: a function from `[:A, A:]` to `[:B, B:]`. -/
def isBifunction (A B f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f (ZFMISC_1.product A A) (ZFMISC_1.product B B)

/-- `FUNCTOR0:def 1` (`Covariant` for bifunctions) — `∃ g : A → B, f = [:g, g:]`. -/
def isCovariantBif (A B f : TarskiSet.{u}) : Prop :=
  ∃ g, FUNCT_2.isFunctionOf g A B ∧ f = FUNCT_3.productFunc g g

/-- `FUNCTOR0:def 2` (`Contravariant` for bifunctions) — `∃ g : A → B, f = ~[:g, g:]`. -/
def isContravariantBif (A B f : TarskiSet.{u}) : Prop :=
  ∃ g, FUNCT_2.isFunctionOf g A B ∧ f = FUNCT_4.swapDom (FUNCT_3.productFunc g g)

/-- `FUNCTOR0:15` (`Th15`) — the constant bifunction `[:A, A:] --> [b, b]` is both Covariant and Contravariant. -/
theorem th15 {A B b f : TarskiSet.{u}} (_hB : B ≠ (∅ : TarskiSet.{u})) (hb : b ∈ B)
    (hf : f = FUNCOP_1.mapsTo (ZFMISC_1.product A A) (TARSKI.pair b b)) :
    isCovariantBif A B f ∧ isContravariantBif A B f := by
  let g := FUNCOP_1.mapsTo A b
  have hg : FUNCT_2.isFunctionOf g A B := mapsTo_isFunctionOf hb
  have hgg : FUNCT_3.productFunc g g = FUNCOP_1.mapsTo (ZFMISC_1.product A A) (TARSKI.pair b b) := by
    have hp := FUNCT_3.productFunc_isFunction g g
    have hm := FUNCOP_1.mapsTo_isFunction (ZFMISC_1.product A A) (TARSKI.pair b b)
    have hdom : RELAT_1.dom (FUNCT_3.productFunc g g) = RELAT_1.dom (FUNCOP_1.mapsTo (ZFMISC_1.product A A) (TARSKI.pair b b)) := by
      rw [FUNCT_3.productFunc_dom, FUNCOP_1.mapsTo_dom, FUNCOP_1.mapsTo_dom]
    refine FUNCT_1.th2 hp hm hdom (fun p hp' => ?_)
    rw [FUNCT_3.productFunc_dom, FUNCOP_1.mapsTo_dom] at hp'
    rcases (ZFMISC_1.def2 A A p).mp hp' with ⟨a1, a2, ha1, ha2, rfl⟩
    have h1 : a1 ∈ RELAT_1.dom g := FUNCOP_1.mapsTo_dom A b ▸ ha1
    have h2 : a2 ∈ RELAT_1.dom g := FUNCOP_1.mapsTo_dom A b ▸ ha2
    change BINOP_1.apply2 (FUNCT_3.productFunc g g) a1 a2 = _
    rw [FUNCT_3.def8 h1 h2, FUNCOP_1.th7 ha1, FUNCOP_1.th7 ha2, FUNCOP_1.th7 hp']
  refine ⟨⟨g, hg, hf.trans hgg.symm⟩, ⟨g, hg, ?_⟩⟩
  rw [hf, hgg, th5]

/-- Cluster registration: existence of a Covariant Contravariant bifunction of `A, B`. -/
theorem exists_covariant_contravariant_bifunction (A B : TarskiSet.{u}) :
    ∃ f, isBifunction A B f ∧ isCovariantBif A B f ∧ isContravariantBif A B f := by
  by_cases hB : B = (∅ : TarskiSet.{u})
  · subst hB
    refine ⟨∅, by unfold isBifunction; rw [ZFMISC_1.th90.mpr (Or.inl rfl)]; exact th1 _, ?_, ?_⟩
    · exact ⟨∅, th1 A, (productFunc_empty_left ∅).symm⟩
    · exact ⟨∅, th1 A, by rw [productFunc_empty_left, swapDom_empty]⟩
  · obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
    let f := FUNCOP_1.mapsTo (ZFMISC_1.product A A) (TARSKI.pair b b)
    have hf : isBifunction A B f := mapsTo_isFunctionOf (ZFMISC_1.th87.mpr ⟨hb, hb⟩)
    exact ⟨f, hf, th15 hB hb rfl⟩

/-- `FUNCTOR0:16` (`Th16`) — a Covariant Contravariant bifunction between non-empty `A, B`
    is constant `[:A, A:] --> [b, b]`. -/
theorem th16 {A B f : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (_hf : isBifunction A B f) (hcov : isCovariantBif A B f) (hcon : isContravariantBif A B f) :
    ∃ b, b ∈ B ∧ f = FUNCOP_1.mapsTo (ZFMISC_1.product A A) (TARSKI.pair b b) := by
  rcases hcov with ⟨g1, hg1, hf1⟩
  rcases hcon with ⟨g2, hg2, hf2⟩
  obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hA
  let b := FUNCT_1.apply g1 a0
  have hb : b ∈ B := FUNCT_2.th5 hg1 hB ha0
  have hg1_dom : RELAT_1.dom g1 = A := hg1.2.1 hB
  have hg2_dom : RELAT_1.dom g2 = A := hg2.2.1 hB
  have hconst : ∀ a, a ∈ A → FUNCT_1.apply g1 a = b := by
    intro a ha
    have h1 : FUNCT_1.apply f (TARSKI.pair a0 a) = TARSKI.pair (FUNCT_1.apply g1 a0) (FUNCT_1.apply g1 a) := by
      rw [hf1]; exact FUNCT_3.def8 (hg1_dom.symm ▸ ha0) (hg1_dom.symm ▸ ha)
    have h2 : FUNCT_1.apply f (TARSKI.pair a0 a) = TARSKI.pair (FUNCT_1.apply g2 a) (FUNCT_1.apply g2 a0) := by
      rw [hf2]
      have hd : TARSKI.pair a0 a ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc g2 g2)) :=
        (FUNCT_4.th42 _ a a0).mp (FUNCT_3.productFunc_dom g2 g2 ▸ ZFMISC_1.th87.mpr ⟨hg2_dom.symm ▸ ha, hg2_dom.symm ▸ ha0⟩)
      rw [FUNCT_4.th43 hd]
      exact FUNCT_3.def8 (hg2_dom.symm ▸ ha) (hg2_dom.symm ▸ ha0)
    have h3 : FUNCT_1.apply f (TARSKI.pair a0 a0) = TARSKI.pair (FUNCT_1.apply g1 a0) (FUNCT_1.apply g1 a0) := by
      rw [hf1]; exact FUNCT_3.def8 (hg1_dom.symm ▸ ha0) (hg1_dom.symm ▸ ha0)
    have h4 : FUNCT_1.apply f (TARSKI.pair a0 a0) = TARSKI.pair (FUNCT_1.apply g2 a0) (FUNCT_1.apply g2 a0) := by
      rw [hf2]
      have hd : TARSKI.pair a0 a0 ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc g2 g2)) :=
        (FUNCT_4.th42 _ a0 a0).mp (FUNCT_3.productFunc_dom g2 g2 ▸ ZFMISC_1.th87.mpr ⟨hg2_dom.symm ▸ ha0, hg2_dom.symm ▸ ha0⟩)
      rw [FUNCT_4.th43 hd]
      exact FUNCT_3.def8 (hg2_dom.symm ▸ ha0) (hg2_dom.symm ▸ ha0)
    have hg12 : FUNCT_1.apply g1 a0 = FUNCT_1.apply g2 a0 := (XTUPLE_0.th1 (h3.symm.trans h4)).1
    exact (XTUPLE_0.th1 (h1.symm.trans h2)).2.trans hg12.symm
  refine ⟨b, hb, ?_⟩
  have hf_fun := FUNCT_2.functionOf_isFunction _hf
  have hm_fun := FUNCOP_1.mapsTo_isFunction (ZFMISC_1.product A A) (TARSKI.pair b b)
  have hdom : RELAT_1.dom f = RELAT_1.dom (FUNCOP_1.mapsTo (ZFMISC_1.product A A) (TARSKI.pair b b)) := by
    rw [hf1, FUNCT_3.productFunc_dom, hg1_dom, FUNCOP_1.mapsTo_dom]
  refine FUNCT_1.th2 hf_fun hm_fun hdom (fun p hp => ?_)
  have hp' : p ∈ ZFMISC_1.product A A := by rw [hdom, FUNCOP_1.mapsTo_dom] at hp; exact hp
  rcases (ZFMISC_1.def2 A A p).mp hp' with ⟨a1, a2, ha1, ha2, rfl⟩
  rw [hf1, FUNCOP_1.th7 hp']
  change BINOP_1.apply2 (FUNCT_3.productFunc g1 g1) a1 a2 = TARSKI.pair b b
  rw [FUNCT_3.def8 (hg1_dom.symm ▸ ha1) (hg1_dom.symm ▸ ha2), hconst a1 ha1, hconst a2 ha2]

/-! ## Section 3: Unary Transformations `MSUnTrans` (`Def3`–`Def4`, `Th17`–`Th19`) -/

/-- `FUNCTOR0:def 3` (`MSUnTrans of f, A, B`) — unary transformation along `f : I1 → I2`. -/
def isMSUnTrans (I1 I2 f A B F : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet I1 F ∧
  @ite _ (I2 ≠ (∅ : TarskiSet.{u})) (Classical.propDecidable _)
    (PBOOLE.isManySortedFunctionOf I1 A (RELAT_1.comp f B) F)
    (F = PBOOLE.msEmpty I1)

/-- `FUNCTOR0:def 4` — for non-empty `I2`, `MSUnTrans of f, A, B` is `ManySortedFunction of A, B * f`. -/
theorem def4 {I1 I2 f A B F : TarskiSet.{u}} (hI2 : I2 ≠ (∅ : TarskiSet.{u})) :
    isMSUnTrans I1 I2 f A B F ↔ PBOOLE.isManySortedFunctionOf I1 A (RELAT_1.comp f B) F := by
  unfold isMSUnTrans
  rw [ite_eq_left hI2]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Cluster registration: every `MSUnTrans` is `Function-yielding`. -/
theorem isMSUnTrans_isFunctionYielding {I1 I2 f A B F : TarskiSet.{u}}
    (hF : isMSUnTrans I1 I2 f A B F) :
    FUNCOP_1.isFunctionYielding F := by
  by_cases hI2 : I2 ≠ (∅ : TarskiSet.{u})
  · have hm := (def4 hI2).mp hF
    intro x hx
    exact FUNCT_2.functionOf_isFunction (hm.2 x (hm.1.2 ▸ hx))
  · have heq : F = PBOOLE.msEmpty I1 := by
      unfold isMSUnTrans at hF; rw [ite_eq_right hI2] at hF; exact hF.2
    rw [heq]
    exact ALTCAT_2.msEmpty_isFunctionYielding I1

/-- `FUNCTOR0:17` (`Th17`) — composition with `f : I1 → I2` preserves `MSUnTrans`. -/
theorem th17 {I1 I2 I3 f g B C G : TarskiSet.{u}}
    (hI2 : I2 ≠ (∅ : TarskiSet.{u})) (hI3 : I3 ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f I1 I2) (hg : FUNCT_2.isFunctionOf g I2 I3)
    (hB : PBOOLE.isManySortedSet I2 B) (hC : PBOOLE.isManySortedSet I3 C)
    (hG : isMSUnTrans I2 I3 g B C G) :
    isMSUnTrans I1 I3 (RELAT_1.comp f g) (RELAT_1.comp f B) C (RELAT_1.comp f G) := by
  rw [def4 hI3] at hG ⊢
  have h1 := ALTCAT_2.th5 hI2 hf hB (msComp_isManySortedSet hI3 hg hC) hG
  rwa [← RELAT_1.th36] at h1

/-- Redefinition: for `F : MSUnTrans of [:f, f:], A, B`, `~F : MSUnTrans of [:f, f:], ~A, ~B`. -/
theorem swapDom_isMSUnTrans {I1 I2 f A B F : TarskiSet.{u}}
    (hI2 : I2 ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f I1 I2)
    (hA : PBOOLE.isManySortedSet (ZFMISC_1.product I1 I1) A)
    (hB : PBOOLE.isManySortedSet (ZFMISC_1.product I2 I2) B)
    (hF : isMSUnTrans (ZFMISC_1.product I1 I1) (ZFMISC_1.product I2 I2)
      (FUNCT_3.productFunc f f) A B F) :
    isMSUnTrans (ZFMISC_1.product I1 I1) (ZFMISC_1.product I2 I2)
      (FUNCT_3.productFunc f f) (FUNCT_4.swapDom A) (FUNCT_4.swapDom B) (FUNCT_4.swapDom F) := by
  have hI2p : ZFMISC_1.product I2 I2 ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hI2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hy, hy⟩)
  rw [def4 hI2p] at hF ⊢
  have hFsw := ALTCAT_2.swapDom_isManySortedFunctionOf hA
    (msComp_isManySortedSet hI2p (productFunc_isFunctionOf hf hf) hB) hF
  -- Show ~(B * [:f, f:]) = (~B) * [:f, f:]
  have hBcomp_eq : FUNCT_4.swapDom (RELAT_1.comp (FUNCT_3.productFunc f f) B) =
      RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_4.swapDom B) := by
    have hff := FUNCT_2.functionOf_isFunction hf
    have hpf := FUNCT_3.productFunc_isFunction f f
    have hLHS := FUNCT_4.swapDom_isFunction (RELAT_1.comp (FUNCT_3.productFunc f f) B)
    have hRHS := FUNCT_1.comp_isFunction hpf (FUNCT_4.swapDom_isFunction B)
    have hf_dom : RELAT_1.dom f = I1 := hf.2.1 hI2
    have hdomL : RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp (FUNCT_3.productFunc f f) B)) = ZFMISC_1.product I1 I1 :=
      (ALTCAT_2.swapDom_isManySortedSet (msComp_isManySortedSet hI2p (productFunc_isFunctionOf hf hf) hB)).2
    have hdomR : RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_4.swapDom B)) = ZFMISC_1.product I1 I1 :=
      (msComp_isManySortedSet hI2p (productFunc_isFunctionOf hf hf) (ALTCAT_2.swapDom_isManySortedSet hB)).2
    refine FUNCT_1.th2 hLHS hRHS (hdomL.trans hdomR.symm) (fun p hp => ?_)
    have hp1 : p ∈ ZFMISC_1.product I1 I1 := hdomL ▸ hp
    rcases (ZFMISC_1.def2 I1 I1 p).mp hp1 with ⟨x, y, hx, hy, rfl⟩
    have hyx : TARSKI.pair y x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc f f) B) :=
      (msComp_isManySortedSet hI2p (productFunc_isFunctionOf hf hf) hB).2.symm ▸ ZFMISC_1.th87.mpr ⟨hy, hx⟩
    have hxy_R : TARSKI.pair x y ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_4.swapDom B)) :=
      hdomR.symm ▸ hp1
    rw [FUNCT_4.th43 hp,
        FUNCT_1.th12 hpf.2 hB.1.2 hyx,
        FUNCT_1.th12 hpf.2 (FUNCT_4.swapDom_isFunction B).2 hxy_R]
    have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair y x) =
        TARSKI.pair (FUNCT_1.apply f y) (FUNCT_1.apply f x) := FUNCT_3.def8 (hf_dom.symm ▸ hy) (hf_dom.symm ▸ hx)
    have h2 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
        TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 (hf_dom.symm ▸ hx) (hf_dom.symm ▸ hy)
    rw [h1, h2]
    have hdom_swB : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ RELAT_1.dom (FUNCT_4.swapDom B) :=
      (ALTCAT_2.swapDom_isManySortedSet hB).2.symm ▸
        ZFMISC_1.th87.mpr ⟨FUNCT_2.th5 hf hI2 hx, FUNCT_2.th5 hf hI2 hy⟩
    exact (FUNCT_4.th43 hdom_swB).symm
  rwa [hBcomp_eq] at hFsw

/-- `FUNCTOR0:18` (`Th18`) — constant unary transformation `{ [o', A.o' --> m] : o' ∈ I1 }`. -/
theorem th18 {I1 I2 A B o m f : TarskiSet.{u}}
    (_hI1 : I1 ≠ (∅ : TarskiSet.{u})) (hI2 : I2 ≠ (∅ : TarskiSet.{u}))
    (_hA : PBOOLE.isManySortedSet I1 A) (hB : PBOOLE.isManySortedSet I2 B)
    (ho : o ∈ I2) (_hBo : FUNCT_1.apply B o ≠ (∅ : TarskiSet.{u}))
    (hm : m ∈ FUNCT_1.apply B o) (hf : f = FUNCOP_1.mapsTo I1 o) :
    isMSUnTrans I1 I2 f A B (PBOOLE.msLambda I1 (fun o' => FUNCOP_1.mapsTo (FUNCT_1.apply A o') m)) := by
  rw [def4 hI2]
  have hL := PBOOLE.msLambda_isManySortedSet I1 (fun o' => FUNCOP_1.mapsTo (FUNCT_1.apply A o') m)
  refine ⟨hL, fun i hi => ?_⟩
  rw [PBOOLE.msLambda_apply _ hi, hf]
  have hf_fun := FUNCOP_1.mapsTo_isFunction I1 o
  have hi_comp : i ∈ RELAT_1.dom (RELAT_1.comp (FUNCOP_1.mapsTo I1 o) B) := by
    rw [FUNCT_1.th11 hf_fun.2, FUNCOP_1.mapsTo_dom, hB.2, FUNCOP_1.th7 hi]
    exact ⟨hi, ho⟩
  rw [FUNCT_1.th12 hf_fun.2 hB.1.2 hi_comp, FUNCOP_1.th7 hi]
  exact mapsTo_isFunctionOf hm

/-- `FUNCTOR0:19` (`Th19`) — vertical composition `G ** F` of unary transformations. -/
theorem th19 {I1 I2 I3 f g A B C F G : TarskiSet.{u}}
    (hI2 : I2 ≠ (∅ : TarskiSet.{u})) (hI3 : I3 ≠ (∅ : TarskiSet.{u}))
    (_hf : FUNCT_2.isFunctionOf f I1 I2) (_hg : FUNCT_2.isFunctionOf g I2 I3)
    (_hA : PBOOLE.isManySortedSet I1 A) (_hB : PBOOLE.isManySortedSet I2 B)
    (_hC : PBOOLE.isManySortedSet I3 C)
    (hF : isMSUnTrans I1 I2 f A B F)
    (hG : isMSUnTrans I1 I3 (RELAT_1.comp f g) (RELAT_1.comp f B) C G)
    (hfeas : ∀ i, i ∈ I1 → FUNCT_1.apply (RELAT_1.comp f B) i = (∅ : TarskiSet.{u}) →
      FUNCT_1.apply A i = (∅ : TarskiSet.{u}) ∨ FUNCT_1.apply (RELAT_1.comp (RELAT_1.comp f g) C) i = (∅ : TarskiSet.{u})) :
    isMSUnTrans I1 I3 (RELAT_1.comp f g) A C (PBOOLE.msComp G F) := by
  rw [def4 hI2] at hF
  rw [def4 hI3] at hG ⊢
  have hGF_dom : RELAT_1.dom (PBOOLE.msComp G F) = I1 := by
    rw [(PBOOLE.def19 G F).1, hF.1.2, hG.1.2]
    exact XBOOLE_0.def10.mpr ⟨XBOOLE_1.th17, fun x hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hx⟩⟩
  have hGF_ms : PBOOLE.isManySortedSet I1 (PBOOLE.msComp G F) :=
    ⟨PBOOLE.msComp_isFunction G F, hGF_dom⟩
  refine ⟨hGF_ms, fun i hi => ?_⟩
  rw [(PBOOLE.def19 G F).2 i (hGF_dom.symm ▸ hi)]
  have hFi := hF.2 i hi
  have hGi := hG.2 i hi
  by_cases hBi : FUNCT_1.apply (RELAT_1.comp f B) i = (∅ : TarskiSet.{u})
  · have hFi0 : FUNCT_1.apply F i = (∅ : TarskiSet.{u}) := hFi.2.2 hBi
    have hcomp0 : RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i) = (∅ : TarskiSet.{u}) := by
      rw [hFi0]
      refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
      rcases (RELAT_1.comp_isRelation _ _ p hp) with ⟨x, y, rfl⟩
      rcases (RELAT_1.def8 _ _ _ _).mp hp with ⟨z, h1, _⟩
      exact False.elim ((XBOOLE_0.empty_iff _).mp h1)
    rw [hcomp0]
    rcases hfeas i hi hBi with hAi | hCi
    · rw [hAi]; exact empty_isFunctionOf_empty _
    · rw [hCi]; exact th1 _
  · exact comp_isFunctionOf hBi hFi hGi

/-! ## Section 4: Functors (`BimapStr`, `FunctorStr`, `Def5`–`Def35`, `Th20`–`Th31`) -/

/-- Structure `BimapStr over C1, C2` (over `AltGraph` carriers). -/
structure BimapStr (C1 C2 : ALTCAT_1.AltGraph.{u}) where
  ObjectMap : TarskiSet.{u}
  objectMap_bif : isBifunction C1.carrier C2.carrier ObjectMap

/-- `FUNCTOR0:def 5` — object image `F.o = ((the ObjectMap of F).(o, o))`1`. -/
noncomputable def objMap {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2)
    (o : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst (FUNCT_1.apply F.ObjectMap (TARSKI.pair o o))

theorem objMap_mem {C1 C2 : ALTCAT_1.AltGraph.{u}} (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : BimapStr C1 C2) {o : TarskiSet.{u}} (ho : o ∈ C1.carrier) :
    objMap F o ∈ C2.carrier := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hmem : FUNCT_1.apply F.ObjectMap (TARSKI.pair o o) ∈ ZFMISC_1.product C2.carrier C2.carrier :=
    FUNCT_2.th5 F.objectMap_bif hC2p (ZFMISC_1.th87.mpr ⟨ho, ho⟩)
  exact MCART_1.th10 hmem |>.1

/-- `FUNCTOR0:def 6` — `F is one-to-one`. -/
def isOneToOne {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  FUNCT_1.isOneToOne F.ObjectMap

/-- `FUNCTOR0:def 7` — `F is onto`. -/
def isOnto {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  RELAT_1.rng F.ObjectMap = ZFMISC_1.product C2.carrier C2.carrier

/-- `FUNCTOR0:def 8` — `F is reflexive`. -/
def isReflexive {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  RELAT_1.image F.ObjectMap (RELAT_1.id C1.carrier) ⊆ RELAT_1.id C2.carrier

/-- `FUNCTOR0:def 9` — `F is coreflexive`. -/
def isCoreflexive {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  RELAT_1.id C2.carrier ⊆ RELAT_1.image F.ObjectMap (RELAT_1.id C1.carrier)

/-- `FUNCTOR0:def 10` — for non-empty `C1, C2`, `F is reflexive ↔ ∀ o ∈ C1, F.ObjectMap.(o, o) = [F.o, F.o]`. -/
theorem def10 {C1 C2 : ALTCAT_1.AltGraph.{u}} (_hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u})) (F : BimapStr C1 C2) :
    isReflexive F ↔ ∀ o, o ∈ C1.carrier →
      FUNCT_1.apply F.ObjectMap (TARSKI.pair o o) = TARSKI.pair (objMap F o) (objMap F o) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_dom : RELAT_1.dom F.ObjectMap = ZFMISC_1.product C1.carrier C1.carrier :=
    F.objectMap_bif.2.1 hC2p
  constructor
  · intro href o ho
    have hoo : TARSKI.pair o o ∈ RELAT_1.dom F.ObjectMap := hF_dom.symm ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩
    have him : FUNCT_1.apply F.ObjectMap (TARSKI.pair o o) ∈ RELAT_1.image F.ObjectMap (RELAT_1.id C1.carrier) :=
      (FUNCT_1.def6 hF_fun.2).mpr ⟨TARSKI.pair o o, hoo, (RELAT_1.def10 C1.carrier o o).mpr ⟨ho, rfl⟩, rfl⟩
    have hid := href _ him
    rcases (FUNCT_1.id_isFunction C2.carrier).1 _ hid with ⟨b1, b2, heq⟩
    have ⟨_, hb12⟩ := (RELAT_1.def10 C2.carrier b1 b2).mp (heq ▸ hid)
    subst hb12
    have hfst : objMap F o = b1 := by unfold objMap; rw [heq]; exact XTUPLE_0.def1 rfl
    rw [heq, hfst]
  · intro hall y hy
    rcases (FUNCT_1.def6 hF_fun.2).mp hy with ⟨x, _, hxid, rfl⟩
    rcases (FUNCT_1.id_isFunction C1.carrier).1 x hxid with ⟨o1, o2, rfl⟩
    have ⟨ho1, ho12⟩ := (RELAT_1.def10 C1.carrier o1 o2).mp hxid
    subst ho12
    rw [hall o1 ho1]
    exact (RELAT_1.def10 C2.carrier _ _).mpr ⟨objMap_mem hC2 F ho1, rfl⟩

/-- `FUNCTOR0:20` (`Th20`) — if `F : BimapStr A B` is coreflexive, then every `o ∈ B` has `o' ∈ A` with `F.o' = o`. -/
theorem th20 {A B : ALTCAT_1.AltGraph.{u}} (F : BimapStr A B)
    (hcor : isCoreflexive F) {o : TarskiSet.{u}} (ho : o ∈ B.carrier) :
    ∃ o', o' ∈ A.carrier ∧ objMap F o' = o := by
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hoo : TARSKI.pair o o ∈ RELAT_1.id B.carrier := (RELAT_1.def10 B.carrier o o).mpr ⟨ho, rfl⟩
  rcases (FUNCT_1.def6 hF_fun.2).mp (hcor _ hoo) with ⟨x, _, hxid, hval⟩
  rcases (FUNCT_1.id_isFunction A.carrier).1 x hxid with ⟨o1, o2, rfl⟩
  have ⟨ho1, ho12⟩ := (RELAT_1.def10 A.carrier o1 o2).mp hxid
  subst ho12
  refine ⟨o1, ho1, ?_⟩
  unfold objMap
  rw [← hval]
  exact XTUPLE_0.def1 rfl

/-- `FUNCTOR0:def 11` — `F is feasible`. -/
def isFeasible {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
    ALTCAT_1.homSet C1 o1 o2 ≠ (∅ : TarskiSet.{u}) →
    FUNCT_1.apply C2.Arrows (FUNCT_1.apply F.ObjectMap (TARSKI.pair o1 o2)) ≠ (∅ : TarskiSet.{u})

/-- Structure `FunctorStr over C1, C2` extending `BimapStr C1 C2`. -/
structure FunctorStr (C1 C2 : ALTCAT_1.AltGraph.{u}) extends BimapStr C1 C2 where
  MorphMap : TarskiSet.{u}
  morphMap_untrans : isMSUnTrans (ZFMISC_1.product C1.carrier C1.carrier)
    (ZFMISC_1.product C2.carrier C2.carrier) ObjectMap C1.Arrows C2.Arrows MorphMap

/-- `FUNCTOR0:def 12` — `IT is Covariant`. -/
def isCovariant {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  isCovariantBif C1.carrier C2.carrier F.ObjectMap

/-- `FUNCTOR0:def 13` — `IT is Contravariant`. -/
def isContravariant {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : BimapStr C1 C2) : Prop :=
  isContravariantBif C1.carrier C2.carrier F.ObjectMap

/-- Helper: existence of an `MSUnTrans` between any `A, B` along `f`. -/
private theorem exists_MSUnTrans (I1 I2 f A B : TarskiSet.{u})
    (hI2_or : I2 ≠ (∅ : TarskiSet.{u}) → FUNCT_2.isFunctionOf f I1 I2)
    (hB : PBOOLE.isManySortedSet I2 B) :
    ∃ M, isMSUnTrans I1 I2 f A B M := by
  by_cases hI2 : I2 ≠ (∅ : TarskiSet.{u})
  · have hBf := msComp_isManySortedSet hI2 (hI2_or hI2) hB
    have hex : ∀ i, ∃ g, FUNCT_2.isFunctionOf g (FUNCT_1.apply A i) (FUNCT_1.apply (RELAT_1.comp f B) i) := fun i =>
      Classical.byCases
        (fun h0 : FUNCT_1.apply (RELAT_1.comp f B) i = (∅ : TarskiSet.{u}) => ⟨∅, h0.symm ▸ th1 _⟩)
        (fun hne => let ⟨y, hy⟩ := XBOOLE_0.th7 hne; ⟨FUNCOP_1.mapsTo (FUNCT_1.apply A i) y, mapsTo_isFunctionOf hy⟩)
    let M := PBOOLE.msLambda I1 (fun i => Classical.choose (hex i))
    have hM_ms := PBOOLE.msLambda_isManySortedSet I1 (fun i => Classical.choose (hex i))
    refine ⟨M, (def4 hI2).mpr ⟨hM_ms, fun i hi => ?_⟩⟩
    rw [PBOOLE.msLambda_apply _ hi]
    exact Classical.choose_spec (hex i)
  · refine ⟨PBOOLE.msEmpty I1, ?_⟩
    unfold isMSUnTrans
    rw [ite_eq_right hI2]
    exact ⟨PBOOLE.msEmpty_isManySortedSet I1, rfl⟩

/-- Cluster registration: existence of Covariant and Contravariant `FunctorStr over C1, C2`. -/
theorem exists_Covariant_Contravariant_FunctorStr (C1 C2 : ALTCAT_1.AltGraph.{u}) :
    ∃ F : FunctorStr C1 C2, isCovariant F.toBimapStr ∧ isContravariant F.toBimapStr := by
  obtain ⟨om, hom_bif, hcov, hcon⟩ := exists_covariant_contravariant_bifunction C1.carrier C2.carrier
  obtain ⟨mm, hmm⟩ := exists_MSUnTrans (ZFMISC_1.product C1.carrier C1.carrier)
    (ZFMISC_1.product C2.carrier C2.carrier) om C1.Arrows C2.Arrows (fun _ => hom_bif) C2.arrows_mss
  exact ⟨⟨⟨om, hom_bif⟩, mm, hmm⟩, hcov, hcon⟩

/-- `FUNCTOR0:def 14` — `Morph-Map(F, o1, o2) = (the MorphMap of F).(o1, o2)`. -/
noncomputable def MorphMap {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : FunctorStr C1 C2)
    (o1 o2 : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply F.MorphMap (TARSKI.pair o1 o2)

/-- Cluster registration: `Morph-Map(F, o1, o2)` is a function (when `o1, o2 ∈ C1.carrier`). -/
theorem MorphMap_isFunction {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : FunctorStr C1 C2)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier) :
    FUNCT_1.isFunction (MorphMap F o1 o2) :=
  isMSUnTrans_isFunctionYielding F.morphMap_untrans _
    (F.morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)

/-- `FUNCTOR0:22` (`Th22`) — for Covariant `F`, `F.ObjectMap.(o1, o2) = [F.o1, F.o2]`. -/
theorem th22 {C1 C2 : ALTCAT_1.AltGraph.{u}} (_hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : BimapStr C1 C2) (hcov : isCovariant F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier) :
    FUNCT_1.apply F.ObjectMap (TARSKI.pair o1 o2) = TARSKI.pair (objMap F o1) (objMap F o2) := by
  rcases hcov with ⟨g, hg, hFom⟩
  have hg_dom : RELAT_1.dom g = C1.carrier := hg.2.1 hC2
  have h1 : objMap F o1 = FUNCT_1.apply g o1 := by
    unfold objMap; rw [hFom]
    change XTUPLE_0.fst (BINOP_1.apply2 (FUNCT_3.productFunc g g) o1 o1) = _
    rw [FUNCT_3.def8 (hg_dom.symm ▸ ho1) (hg_dom.symm ▸ ho1)]
    exact XTUPLE_0.def1 rfl
  have h2 : objMap F o2 = FUNCT_1.apply g o2 := by
    unfold objMap; rw [hFom]
    change XTUPLE_0.fst (BINOP_1.apply2 (FUNCT_3.productFunc g g) o2 o2) = _
    rw [FUNCT_3.def8 (hg_dom.symm ▸ ho2) (hg_dom.symm ▸ ho2)]
    exact XTUPLE_0.def1 rfl
  rw [hFom, h1, h2]
  exact FUNCT_3.def8 (hg_dom.symm ▸ ho1) (hg_dom.symm ▸ ho2)

/-- `FUNCTOR0:23` (`Th23`) — for Contravariant `F`, `F.ObjectMap.(o1, o2) = [F.o2, F.o1]`. -/
theorem th23 {C1 C2 : ALTCAT_1.AltGraph.{u}} (_hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : BimapStr C1 C2) (hcon : isContravariant F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier) :
    FUNCT_1.apply F.ObjectMap (TARSKI.pair o1 o2) = TARSKI.pair (objMap F o2) (objMap F o1) := by
  rcases hcon with ⟨g, hg, hFom⟩
  have hg_dom : RELAT_1.dom g = C1.carrier := hg.2.1 hC2
  have hsw : ∀ a b, a ∈ C1.carrier → b ∈ C1.carrier →
      FUNCT_1.apply F.ObjectMap (TARSKI.pair a b) = TARSKI.pair (FUNCT_1.apply g b) (FUNCT_1.apply g a) := by
    intro a b ha hb
    rw [hFom]
    have hd : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc g g)) :=
      (FUNCT_4.th42 _ b a).mp (FUNCT_3.productFunc_dom g g ▸ ZFMISC_1.th87.mpr ⟨hg_dom.symm ▸ hb, hg_dom.symm ▸ ha⟩)
    rw [FUNCT_4.th43 hd]
    exact FUNCT_3.def8 (hg_dom.symm ▸ hb) (hg_dom.symm ▸ ha)
  have h1 : objMap F o1 = FUNCT_1.apply g o1 := by
    unfold objMap; rw [hsw o1 o1 ho1 ho1]; exact XTUPLE_0.def1 rfl
  have h2 : objMap F o2 = FUNCT_1.apply g o2 := by
    unfold objMap; rw [hsw o2 o2 ho2 ho2]; exact XTUPLE_0.def1 rfl
  rw [hsw o1 o2 ho1 ho2, h1, h2]

/-- Redefinition: for Covariant `F`, `Morph-Map(F, o1, o2) : <^o1, o2^> → <^F.o1, F.o2^>`. -/
theorem MorphMap_cov_isFunctionOf {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1 C2) (hcov : isCovariant F.toBimapStr)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier) :
    FUNCT_2.isFunctionOf (MorphMap F o1 o2) (ALTCAT_1.homSet C1 o1 o2)
      (ALTCAT_1.homSet C2 (objMap F.toBimapStr o1) (objMap F.toBimapStr o2)) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hms := (def4 hC2p).mp F.morphMap_untrans
  have h1 := hms.2 (TARSKI.pair o1 o2) (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
    (msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  rw [FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hp_comp, th22 hC1 hC2 F.toBimapStr hcov ho1 ho2] at h1
  exact h1

/-- `FUNCTOR0:def 15` — morphism application `F.m = Morph-Map(F, o1, o2).m` (covariant). -/
noncomputable def morphMap {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : FunctorStr C1 C2)
    (o1 o2 m : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (MorphMap F o1 o2) m

theorem morphMap_cov_mem {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1 C2) (hcov : isCovariant F.toBimapStr)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (h2ne : ALTCAT_1.homSet C2 (objMap F.toBimapStr o1) (objMap F.toBimapStr o2) ≠ (∅ : TarskiSet.{u}))
    (hm : m ∈ ALTCAT_1.homSet C1 o1 o2) :
    morphMap F o1 o2 m ∈ ALTCAT_1.homSet C2 (objMap F.toBimapStr o1) (objMap F.toBimapStr o2) :=
  FUNCT_2.th5 (MorphMap_cov_isFunctionOf hC1 hC2 F hcov ho1 ho2) h2ne hm

/-- Redefinition: for Contravariant `F`, `Morph-Map(F, o1, o2) : <^o1, o2^> → <^F.o2, F.o1^>`. -/
theorem MorphMap_contra_isFunctionOf {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1 C2) (hcon : isContravariant F.toBimapStr)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier) :
    FUNCT_2.isFunctionOf (MorphMap F o1 o2) (ALTCAT_1.homSet C1 o1 o2)
      (ALTCAT_1.homSet C2 (objMap F.toBimapStr o2) (objMap F.toBimapStr o1)) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hms := (def4 hC2p).mp F.morphMap_untrans
  have h1 := hms.2 (TARSKI.pair o1 o2) (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
    (msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  rw [FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hp_comp, th23 hC1 hC2 F.toBimapStr hcon ho1 ho2] at h1
  exact h1

/-- `FUNCTOR0:def 16` — morphism application (contravariant). -/
theorem morphMap_contra_mem {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1 C2) (hcon : isContravariant F.toBimapStr)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (h2ne : ALTCAT_1.homSet C2 (objMap F.toBimapStr o2) (objMap F.toBimapStr o1) ≠ (∅ : TarskiSet.{u}))
    (hm : m ∈ ALTCAT_1.homSet C1 o1 o2) :
    morphMap F o1 o2 m ∈ ALTCAT_1.homSet C2 (objMap F.toBimapStr o2) (objMap F.toBimapStr o1) :=
  FUNCT_2.th5 (MorphMap_contra_isFunctionOf hC1 hC2 F hcon ho1 ho2) h2ne hm

/-- `FUNCTOR0:def 18` — for Covariant `F`, `F is feasible ↔ ∀ o1 o2, <^o1, o2^> ≠ ∅ → <^F.o1, F.o2^> ≠ ∅`. -/
theorem def18 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : BimapStr C1 C2) (hcov : isCovariant F) :
    isFeasible F ↔ ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
      ALTCAT_1.homSet C1 o1 o2 ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet C2 (objMap F o1) (objMap F o2) ≠ (∅ : TarskiSet.{u}) := by
  unfold isFeasible
  constructor <;> intro h o1 o2 ho1 ho2 hne
  · have h1 := h o1 o2 ho1 ho2 hne
    rwa [th22 hC1 hC2 F hcov ho1 ho2] at h1
  · rw [th22 hC1 hC2 F hcov ho1 ho2]
    exact h o1 o2 ho1 ho2 hne

/-- `FUNCTOR0:def 19` — for Contravariant `F`, `F is feasible ↔ ∀ o1 o2, <^o1, o2^> ≠ ∅ → <^F.o2, F.o1^> ≠ ∅`. -/
theorem def19 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : BimapStr C1 C2) (hcon : isContravariant F) :
    isFeasible F ↔ ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
      ALTCAT_1.homSet C1 o1 o2 ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet C2 (objMap F o2) (objMap F o1) ≠ (∅ : TarskiSet.{u}) := by
  unfold isFeasible
  constructor <;> intro h o1 o2 ho1 ho2 hne
  · have h1 := h o1 o2 ho1 ho2 hne
    rwa [th23 hC1 hC2 F hcon ho1 ho2] at h1
  · rw [th23 hC1 hC2 F hcon ho1 ho2]
    exact h o1 o2 ho1 ho2 hne

/-- `FUNCTOR0:def 17` — constant functor `C1 --> m`. -/
noncomputable def constFunctor (C1 C2 : ALTCAT_1.AltGraph.{u})
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {o m : TarskiSet.{u}} (ho : o ∈ C2.carrier)
    (hm : m ∈ ALTCAT_1.homSet C2 o o) : FunctorStr C1 C2 where
  ObjectMap := FUNCOP_1.mapsTo (ZFMISC_1.product C1.carrier C1.carrier) (TARSKI.pair o o)
  objectMap_bif := mapsTo_isFunctionOf (ZFMISC_1.th87.mpr ⟨ho, ho⟩)
  MorphMap := PBOOLE.msLambda (ZFMISC_1.product C1.carrier C1.carrier)
    (fun p => FUNCOP_1.mapsTo (FUNCT_1.apply C1.Arrows p) m)
  morphMap_untrans := by
    have hC1p : ZFMISC_1.product C1.carrier C1.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hC1
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩)
    have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
    have hoo_ne : FUNCT_1.apply C2.Arrows (TARSKI.pair o o) ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      (XBOOLE_0.empty_iff m).mp (h0 ▸ hm)
    exact th18 hC1p hC2p C1.arrows_mss C2.arrows_mss (ZFMISC_1.th87.mpr ⟨ho, ho⟩) hoo_ne hm rfl

/-- `FUNCTOR0:21` (`Th21`) — `(C1 --> m).o1 = o2`. -/
theorem th21 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {o2 m o1 : TarskiSet.{u}} (ho2 : o2 ∈ C2.carrier)
    (hm : m ∈ ALTCAT_1.homSet C2 o2 o2) (ho1 : o1 ∈ C1.carrier) :
    objMap (constFunctor C1 C2 hC1 hC2 ho2 hm).toBimapStr o1 = o2 := by
  unfold objMap constFunctor
  dsimp only
  rw [FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨ho1, ho1⟩)]
  exact XTUPLE_0.def1 rfl

/-- Cluster registration: `C1 --> m` is Covariant, Contravariant, feasible, and reflexive. -/
theorem constFunctor_attrs {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {o2 m : TarskiSet.{u}} (ho2 : o2 ∈ C2.carrier)
    (hm : m ∈ ALTCAT_1.homSet C2 o2 o2) :
    isCovariant (constFunctor C1 C2 hC1 hC2 ho2 hm).toBimapStr ∧
    isContravariant (constFunctor C1 C2 hC1 hC2 ho2 hm).toBimapStr ∧
    isFeasible (constFunctor C1 C2 hC1 hC2 ho2 hm).toBimapStr ∧
    isReflexive (constFunctor C1 C2 hC1 hC2 ho2 hm).toBimapStr := by
  have ⟨hcov, hcon⟩ := th15 (A := C1.carrier) hC2 ho2 rfl
  refine ⟨hcov, hcon, ?_, ?_⟩
  · intro o1 o1' ho1 ho1' _
    dsimp only [constFunctor]
    rw [FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨ho1, ho1'⟩)]
    intro h0; exact (XBOOLE_0.empty_iff m).mp (h0 ▸ hm)
  · rw [def10 hC1 hC2]
    intro o1 ho1
    rw [th21 hC1 hC2 ho2 hm ho1]
    exact FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨ho1, ho1⟩)

/-- `FUNCTOR0:24` (`Th24`) — `Morph-Map(C1 --> m, o, o').f = m`. -/
theorem th24 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {o2 m o o' f : TarskiSet.{u}} (ho2 : o2 ∈ C2.carrier)
    (hm : m ∈ ALTCAT_1.homSet C2 o2 o2)
    (ho : o ∈ C1.carrier) (ho' : o' ∈ C1.carrier)
    (hf : f ∈ ALTCAT_1.homSet C1 o o') :
    morphMap (constFunctor C1 C2 hC1 hC2 ho2 hm) o o' f = m := by
  unfold morphMap MorphMap constFunctor
  dsimp only
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ho, ho'⟩)]
  exact FUNCOP_1.th7 hf

/-- `FUNCTOR0:25` (`Th25`) — for Covariant feasible `F = C1 --> m`, `F.f = m`. -/
theorem th25 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {o2 m o o' f : TarskiSet.{u}} (ho2 : o2 ∈ C2.carrier)
    (hm : m ∈ ALTCAT_1.homSet C2 o2 o2)
    (F : FunctorStr C1 C2) (hF : F = constFunctor C1 C2 hC1 hC2 ho2 hm)
    (ho : o ∈ C1.carrier) (ho' : o' ∈ C1.carrier)
    (hf : f ∈ ALTCAT_1.homSet C1 o o') :
    morphMap F o o' f = m := by
  subst hF; exact th24 hC1 hC2 ho2 hm ho ho' hf

/-- `FUNCTOR0:26` (`Th26`) — `(C1 --> m).f = m`. -/
theorem th26 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    {o2 m o o' f : TarskiSet.{u}} (ho2 : o2 ∈ C2.carrier)
    (hm : m ∈ ALTCAT_1.homSet C2 o2 o2)
    (ho : o ∈ C1.carrier) (ho' : o' ∈ C1.carrier)
    (hf : f ∈ ALTCAT_1.homSet C1 o o') :
    morphMap (constFunctor C1 C2 hC1 hC2 ho2 hm) o o' f = m :=
  th24 hC1 hC2 ho2 hm ho ho' hf

/-- `FUNCTOR0:def 20` — `F is id-preserving`. -/
def isIdPreserving {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) : Prop :=
  ∀ o, o ∈ C1.carrier →
    morphMap F o o (ALTCAT_1.idm C1 o) = ALTCAT_1.idm C2 (objMap F.toBimapStr o)

/-- Cluster registration: `C1 --> idm o2` is `id-preserving`. -/
theorem constFunctor_idPreserving {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hU1 : ALTCAT_1.isWithUnits C1) (hU2 : ALTCAT_1.isWithUnits C2)
    {o2 : TarskiSet.{u}} (ho2 : o2 ∈ C2.carrier) :
    isIdPreserving (constFunctor C1.toAltGraph C2.toAltGraph hC1 hC2 ho2
      (ALTCAT_1.idm_spec hU2 ho2).1) := by
  intro o ho
  rw [th24 hC1 hC2 ho2 (ALTCAT_1.idm_spec hU2 ho2).1 ho ho (ALTCAT_1.idm_spec hU1 ho).1,
      th21 hC1 hC2 ho2 (ALTCAT_1.idm_spec hU2 ho2).1 ho]

/-- `FUNCTOR0:def 21` — `F is comp-preserving`. -/
def isCompPreserving {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) : Prop :=
  ∀ o1 o2 o3 f g, o1 ∈ C1.carrier → o2 ∈ C1.carrier → o3 ∈ C1.carrier →
    f ∈ ALTCAT_1.homSet C1.toAltGraph o1 o2 → g ∈ ALTCAT_1.homSet C1.toAltGraph o2 o3 →
    ∃ f' g', f' ∈ ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o1) (objMap F.toBimapStr o2) ∧
      g' ∈ ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o2) (objMap F.toBimapStr o3) ∧
      f' = morphMap F o1 o2 f ∧ g' = morphMap F o2 o3 g ∧
      morphMap F o1 o3 (ALTCAT_1.comp C1 o1 o2 o3 g f) =
        ALTCAT_1.comp C2 (objMap F.toBimapStr o1) (objMap F.toBimapStr o2) (objMap F.toBimapStr o3) g' f'

/-- `FUNCTOR0:def 22` — `F is comp-reversing`. -/
def isCompReversing {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) : Prop :=
  ∀ o1 o2 o3 f g, o1 ∈ C1.carrier → o2 ∈ C1.carrier → o3 ∈ C1.carrier →
    f ∈ ALTCAT_1.homSet C1.toAltGraph o1 o2 → g ∈ ALTCAT_1.homSet C1.toAltGraph o2 o3 →
    ∃ f' g', f' ∈ ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o2) (objMap F.toBimapStr o1) ∧
      g' ∈ ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o3) (objMap F.toBimapStr o2) ∧
      f' = morphMap F o1 o2 f ∧ g' = morphMap F o2 o3 g ∧
      morphMap F o1 o3 (ALTCAT_1.comp C1 o1 o2 o3 g f) =
        ALTCAT_1.comp C2 (objMap F.toBimapStr o3) (objMap F.toBimapStr o2) (objMap F.toBimapStr o1) f' g'

/-- `FUNCTOR0:def 23` — simplified `comp-preserving` for Covariant feasible `F`. -/
theorem def23 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1.toAltGraph C2.toAltGraph)
    (hcov : isCovariant F.toBimapStr) (hfeas : isFeasible F.toBimapStr) :
    isCompPreserving F ↔
      ∀ o1 o2 o3 f g, o1 ∈ C1.carrier → o2 ∈ C1.carrier → o3 ∈ C1.carrier →
        f ∈ ALTCAT_1.homSet C1.toAltGraph o1 o2 → g ∈ ALTCAT_1.homSet C1.toAltGraph o2 o3 →
        morphMap F o1 o3 (ALTCAT_1.comp C1 o1 o2 o3 g f) =
          ALTCAT_1.comp C2 (objMap F.toBimapStr o1) (objMap F.toBimapStr o2) (objMap F.toBimapStr o3)
            (morphMap F o2 o3 g) (morphMap F o1 o2 f) := by
  constructor
  · intro h o1 o2 o3 f g ho1 ho2 ho3 hf hg
    rcases h o1 o2 o3 f g ho1 ho2 ho3 hf hg with ⟨f', g', _, _, rfl, rfl, heq⟩
    exact heq
  · intro h o1 o2 o3 f g ho1 ho2 ho3 hf hg
    have h12 : ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o1) (objMap F.toBimapStr o2) ≠ (∅ : TarskiSet.{u}) :=
      (def18 hC1 hC2 F.toBimapStr hcov).mp hfeas o1 o2 ho1 ho2 (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf))
    have h23 : ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o2) (objMap F.toBimapStr o3) ≠ (∅ : TarskiSet.{u}) :=
      (def18 hC1 hC2 F.toBimapStr hcov).mp hfeas o2 o3 ho2 ho3 (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg))
    exact ⟨morphMap F o1 o2 f, morphMap F o2 o3 g,
      morphMap_cov_mem hC1 hC2 F hcov ho1 ho2 h12 hf,
      morphMap_cov_mem hC1 hC2 F hcov ho2 ho3 h23 hg,
      rfl, rfl, h o1 o2 o3 f g ho1 ho2 ho3 hf hg⟩

/-- `FUNCTOR0:def 24` — simplified `comp-reversing` for Contravariant feasible `F`. -/
theorem def24 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1.toAltGraph C2.toAltGraph)
    (hcon : isContravariant F.toBimapStr) (hfeas : isFeasible F.toBimapStr) :
    isCompReversing F ↔
      ∀ o1 o2 o3 f g, o1 ∈ C1.carrier → o2 ∈ C1.carrier → o3 ∈ C1.carrier →
        f ∈ ALTCAT_1.homSet C1.toAltGraph o1 o2 → g ∈ ALTCAT_1.homSet C1.toAltGraph o2 o3 →
        morphMap F o1 o3 (ALTCAT_1.comp C1 o1 o2 o3 g f) =
          ALTCAT_1.comp C2 (objMap F.toBimapStr o3) (objMap F.toBimapStr o2) (objMap F.toBimapStr o1)
            (morphMap F o1 o2 f) (morphMap F o2 o3 g) := by
  constructor
  · intro h o1 o2 o3 f g ho1 ho2 ho3 hf hg
    rcases h o1 o2 o3 f g ho1 ho2 ho3 hf hg with ⟨f', g', _, _, rfl, rfl, heq⟩
    exact heq
  · intro h o1 o2 o3 f g ho1 ho2 ho3 hf hg
    have h21 : ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o2) (objMap F.toBimapStr o1) ≠ (∅ : TarskiSet.{u}) :=
      (def19 hC1 hC2 F.toBimapStr hcon).mp hfeas o1 o2 ho1 ho2 (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf))
    have h32 : ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o3) (objMap F.toBimapStr o2) ≠ (∅ : TarskiSet.{u}) :=
      (def19 hC1 hC2 F.toBimapStr hcon).mp hfeas o2 o3 ho2 ho3 (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg))
    exact ⟨morphMap F o1 o2 f, morphMap F o2 o3 g,
      morphMap_contra_mem hC1 hC2 F hcon ho1 ho2 h21 hf,
      morphMap_contra_mem hC1 hC2 F hcon ho2 ho3 h32 hg,
      rfl, rfl, h o1 o2 o3 f g ho1 ho2 ho3 hf hg⟩

/-- Cluster registration: `C1 --> idm o` is `comp-preserving` and `comp-reversing`. -/
theorem constFunctor_compPreserving_compReversing {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1 : ALTCAT_1.isTransitive C1.toAltGraph) (hU2 : ALTCAT_1.isWithUnits C2)
    {o : TarskiSet.{u}} (ho : o ∈ C2.carrier) :
    isCompPreserving (constFunctor C1.toAltGraph C2.toAltGraph hC1 hC2 ho (ALTCAT_1.idm_spec hU2 ho).1) ∧
    isCompReversing (constFunctor C1.toAltGraph C2.toAltGraph hC1 hC2 ho (ALTCAT_1.idm_spec hU2 ho).1) := by
  have hspec := ALTCAT_1.idm_spec hU2 ho
  let F := constFunctor C1.toAltGraph C2.toAltGraph hC1 hC2 ho hspec.1
  have hIdId : ALTCAT_1.comp C2 o o o (ALTCAT_1.idm C2 o) (ALTCAT_1.idm C2 o) = ALTCAT_1.idm C2 o :=
    ALTCAT_1.idm_left hU2 ho ho (fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hspec.1)) hspec.1
  have hattrs := constFunctor_attrs hC1 hC2 ho hspec.1
  refine ⟨(def23 hC1 hC2 F hattrs.1 hattrs.2.2.1).mpr ?_,
          (def24 hC1 hC2 F hattrs.2.1 hattrs.2.2.1).mpr ?_⟩
  · intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
    have hgf : ALTCAT_1.comp C1 o1 o2 o3 g f ∈ ALTCAT_1.homSet C1.toAltGraph o1 o3 :=
      ALTCAT_1.comp_mem C1 ho1 ho2 ho3 hg hf (hT1 o1 o2 o3 ho1 ho2 ho3
        (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)) (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg)))
    rw [th24 hC1 hC2 ho hspec.1 ho1 ho3 hgf,
        th24 hC1 hC2 ho hspec.1 ho2 ho3 hg,
        th24 hC1 hC2 ho hspec.1 ho1 ho2 hf,
        th21 hC1 hC2 ho hspec.1 ho1, th21 hC1 hC2 ho hspec.1 ho2, th21 hC1 hC2 ho hspec.1 ho3,
        hIdId]
  · intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
    have hgf : ALTCAT_1.comp C1 o1 o2 o3 g f ∈ ALTCAT_1.homSet C1.toAltGraph o1 o3 :=
      ALTCAT_1.comp_mem C1 ho1 ho2 ho3 hg hf (hT1 o1 o2 o3 ho1 ho2 ho3
        (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)) (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg)))
    rw [th24 hC1 hC2 ho hspec.1 ho1 ho3 hgf,
        th24 hC1 hC2 ho hspec.1 ho2 ho3 hg,
        th24 hC1 hC2 ho hspec.1 ho1 ho2 hf,
        th21 hC1 hC2 ho hspec.1 ho1, th21 hC1 hC2 ho hspec.1 ho2, th21 hC1 hC2 ho hspec.1 ho3,
        hIdId]

/-- `FUNCTOR0:def 25` — mode `Functor of C1, C2`. -/
def isFunctor {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) : Prop :=
  isFeasible F.toBimapStr ∧ isIdPreserving F ∧
  ((isCovariant F.toBimapStr ∧ isCompPreserving F) ∨
   (isContravariant F.toBimapStr ∧ isCompReversing F))

/-- `FUNCTOR0:def 26` — `F is covariant`. -/
def isCovariantFunctor {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) : Prop :=
  isCovariant F.toBimapStr ∧ isCompPreserving F

/-- `FUNCTOR0:def 27` — `F is contravariant`. -/
def isContravariantFunctor {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) : Prop :=
  isContravariant F.toBimapStr ∧ isCompReversing F

/-- Cluster registration: existence of a strict covariant contravariant feasible `Functor of A, B`. -/
theorem exists_covariant_contravariant_Functor {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B) :
    ∃ F : FunctorStr A.toAltGraph B.toAltGraph,
      isFunctor F ∧ isCovariantFunctor F ∧ isContravariantFunctor F := by
  obtain ⟨o, ho⟩ := XBOOLE_0.th7 hB
  let F := constFunctor A.toAltGraph B.toAltGraph hA hB ho (ALTCAT_1.idm_spec hUB ho).1
  have h1 := constFunctor_attrs hA hB ho (ALTCAT_1.idm_spec hUB ho).1
  have h2 := constFunctor_idPreserving hA hB hUA hUB ho
  have h3 := constFunctor_compPreserving_compReversing hA hB hTA hUB ho
  exact ⟨F, ⟨h1.2.2.1, h2, Or.inl ⟨h1.1, h3.1⟩⟩, ⟨h1.1, h3.1⟩, ⟨h1.2.1, h3.2⟩⟩

/-- `FUNCTOR0:def 28` — inclusion functor `incl B` for a `SubCatStr B` of `A`. -/
noncomputable def inclFunctor {A B : ALTCAT_1.AltCatStr.{u}}
    (hSub : ALTCAT_2.isSubCatStr A B) : FunctorStr B.toAltGraph A.toAltGraph where
  ObjectMap := RELAT_1.id (ZFMISC_1.product B.carrier B.carrier)
  objectMap_bif := by
    have hsubB : B.carrier ⊆ A.carrier := hSub.1
    have hsubP : ZFMISC_1.product B.carrier B.carrier ⊆ ZFMISC_1.product A.carrier A.carrier :=
      ZFMISC_1.th96 hsubB hsubB
    have hid := FUNCT_1.id_isFunction (ZFMISC_1.product B.carrier B.carrier)
    have hrel : RELSET_1.isRelationOf (RELAT_1.id (ZFMISC_1.product B.carrier B.carrier))
        (ZFMISC_1.product B.carrier B.carrier) (ZFMISC_1.product A.carrier A.carrier) := fun p hp => by
      rcases hid.1 p hp with ⟨x, y, rfl⟩
      have ⟨hx, hxy⟩ := (RELAT_1.def10 _ x y).mp hp
      subst hxy
      exact ZFMISC_1.th87.mpr ⟨hx, hsubP x hx⟩
    refine ⟨⟨hid, hrel⟩, fun _ => RELAT_1.th45.1, fun hA0 => ?_⟩
    have hB0 : ZFMISC_1.product B.carrier B.carrier = (∅ : TarskiSet.{u}) :=
      XBOOLE_0.def10.mpr ⟨hA0 ▸ hsubP, XBOOLE_1.th2⟩
    rw [hB0]; exact by
      refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
      rcases (FUNCT_1.id_isFunction (∅ : TarskiSet.{u})).1 p hp with ⟨x, y, rfl⟩
      exact False.elim ((XBOOLE_0.empty_iff x).mp ((RELAT_1.def10 (∅ : TarskiSet.{u}) x y).mp hp).1)
  MorphMap := MSUALG_3.msId (ZFMISC_1.product B.carrier B.carrier) B.Arrows
  morphMap_untrans := by
    by_cases hAp : ZFMISC_1.product A.carrier A.carrier ≠ (∅ : TarskiSet.{u})
    · rw [def4 hAp]
      have hms := MSUALG_3.msId_isMSFunOf (ZFMISC_1.product B.carrier B.carrier) B.arrows_mss
      refine ⟨hms.1, fun p hp => ?_⟩
      have h1 := hms.2 p hp
      have hid_fun := FUNCT_1.id_isFunction (ZFMISC_1.product B.carrier B.carrier)
      have hsubP : ZFMISC_1.product B.carrier B.carrier ⊆ ZFMISC_1.product A.carrier A.carrier :=
        ZFMISC_1.th96 hSub.1 hSub.1
      have hp_comp : p ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.id (ZFMISC_1.product B.carrier B.carrier)) A.Arrows) := by
        rw [FUNCT_1.th11 hid_fun.2, RELAT_1.th45.1, A.arrows_mss.2, FUNCT_1.th18 hp]
        exact ⟨hp, hsubP p hp⟩
      rw [FUNCT_1.th12 hid_fun.2 A.arrows_mss.1.2 hp_comp, FUNCT_1.th18 hp]
      have hBA : FUNCT_1.apply B.Arrows p ⊆ FUNCT_1.apply A.Arrows p :=
        ((ALTCAT_2.def2 B.arrows_mss A.arrows_mss).mp hSub.2.1).2 p hp
      have h1_fun := FUNCT_2.functionOf_isFunction h1
      have hrel : RELSET_1.isRelationOf (FUNCT_1.apply (MSUALG_3.msId (ZFMISC_1.product B.carrier B.carrier) B.Arrows) p)
          (FUNCT_1.apply B.Arrows p) (FUNCT_1.apply A.Arrows p) := fun q hq => by
        rcases (ZFMISC_1.def2 _ _ q).mp (h1.1.2 q hq) with ⟨a, b, ha, hb, rfl⟩
        exact ZFMISC_1.th87.mpr ⟨ha, hBA b hb⟩
      refine ⟨⟨h1_fun, hrel⟩, fun _ => ?_, fun hA0 => ?_⟩
      · rw [MSUALG_3.def1 hp]; exact RELAT_1.th45.1
      · have hB0 : FUNCT_1.apply B.Arrows p = (∅ : TarskiSet.{u}) :=
          XBOOLE_0.def10.mpr ⟨hA0 ▸ hBA, XBOOLE_1.th2⟩
        exact h1.2.2 hB0
    · unfold isMSUnTrans
      rw [ite_eq_right hAp]
      have hBp : ZFMISC_1.product B.carrier B.carrier = (∅ : TarskiSet.{u}) := by
        have hAp0 : ZFMISC_1.product A.carrier A.carrier = (∅ : TarskiSet.{u}) := Classical.not_not.mp hAp
        exact XBOOLE_0.def10.mpr ⟨hAp0 ▸ ZFMISC_1.th96 hSub.1 hSub.1, XBOOLE_1.th2⟩
      have hms := (MSUALG_3.msId_isMSFunOf (ZFMISC_1.product B.carrier B.carrier) B.arrows_mss).1
      refine ⟨hms, FUNCT_1.th2 hms.1 (PBOOLE.msEmpty_isManySortedSet _).1
        (hms.2.trans (PBOOLE.msEmpty_isManySortedSet _).2.symm) (fun x hx => ?_)⟩
      rw [hms.2, hBp] at hx
      exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

/-- `FUNCTOR0:def 29` — identity functor `id A`. -/
noncomputable def idFunctor (A : ALTCAT_1.AltGraph.{u}) : FunctorStr A A where
  ObjectMap := RELAT_1.id (ZFMISC_1.product A.carrier A.carrier)
  objectMap_bif := by
    have hid := FUNCT_1.id_isFunction (ZFMISC_1.product A.carrier A.carrier)
    have hrel : RELSET_1.isRelationOf (RELAT_1.id (ZFMISC_1.product A.carrier A.carrier))
        (ZFMISC_1.product A.carrier A.carrier) (ZFMISC_1.product A.carrier A.carrier) := fun p hp => by
      rcases hid.1 p hp with ⟨x, y, rfl⟩
      have ⟨hx, hxy⟩ := (RELAT_1.def10 _ x y).mp hp
      subst hxy; exact ZFMISC_1.th87.mpr ⟨hx, hx⟩
    refine ⟨⟨hid, hrel⟩, fun _ => RELAT_1.th45.1, fun hA0 => ?_⟩
    rw [hA0]
    refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩
    rcases (FUNCT_1.id_isFunction (∅ : TarskiSet.{u})).1 p hp with ⟨x, y, rfl⟩
    exact False.elim ((XBOOLE_0.empty_iff x).mp ((RELAT_1.def10 (∅ : TarskiSet.{u}) x y).mp hp).1)
  MorphMap := MSUALG_3.msId (ZFMISC_1.product A.carrier A.carrier) A.Arrows
  morphMap_untrans := by
    by_cases hAp : ZFMISC_1.product A.carrier A.carrier ≠ (∅ : TarskiSet.{u})
    · rw [def4 hAp, th2 A.arrows_mss]
      exact MSUALG_3.msId_isMSFunOf (ZFMISC_1.product A.carrier A.carrier) A.arrows_mss
    · unfold isMSUnTrans
      rw [ite_eq_right hAp]
      have hAp0 : ZFMISC_1.product A.carrier A.carrier = (∅ : TarskiSet.{u}) := Classical.not_not.mp hAp
      have hms := (MSUALG_3.msId_isMSFunOf (ZFMISC_1.product A.carrier A.carrier) A.arrows_mss).1
      refine ⟨hms, FUNCT_1.th2 hms.1 (PBOOLE.msEmpty_isManySortedSet _).1
        (hms.2.trans (PBOOLE.msEmpty_isManySortedSet _).2.symm) (fun x hx => ?_)⟩
      rw [hms.2, hAp0] at hx
      exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

/-- Cluster registration: `incl B` is `Covariant`. -/
theorem inclFunctor_isCovariant {A B : ALTCAT_1.AltCatStr.{u}} (hSub : ALTCAT_2.isSubCatStr A B) :
    isCovariant (inclFunctor hSub).toBimapStr := by
  have hid := FUNCT_1.id_isFunction B.carrier
  have hrel : RELSET_1.isRelationOf (RELAT_1.id B.carrier) B.carrier A.carrier := fun p hp => by
    rcases hid.1 p hp with ⟨x, y, rfl⟩
    have ⟨hx, hxy⟩ := (RELAT_1.def10 _ x y).mp hp
    subst hxy; exact ZFMISC_1.th87.mpr ⟨hx, hSub.1 x hx⟩
  have hg : FUNCT_2.isFunctionOf (RELAT_1.id B.carrier) B.carrier A.carrier :=
    ⟨⟨hid, hrel⟩, fun _ => RELAT_1.th45.1, fun hA0 => by
      have hB0 : B.carrier = (∅ : TarskiSet.{u}) := XBOOLE_0.def10.mpr ⟨hA0 ▸ hSub.1, XBOOLE_1.th2⟩
      rw [hB0]; exact TARSKI.extensionality fun p => ⟨fun hp => by
        rcases (FUNCT_1.id_isFunction (∅ : TarskiSet.{u})).1 p hp with ⟨x, y, rfl⟩
        exact False.elim ((XBOOLE_0.empty_iff x).mp ((RELAT_1.def10 (∅ : TarskiSet.{u}) x y).mp hp).1),
        fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩⟩
  refine ⟨RELAT_1.id B.carrier, hg, ?_⟩
  dsimp only [inclFunctor]
  exact (FUNCT_3.th69 B.carrier B.carrier).symm

/-- `FUNCTOR0:27` (`Th27`) — `(incl B).o = o`. -/
theorem th27 {A B : ALTCAT_1.AltCatStr.{u}} (hSub : ALTCAT_2.isSubCatStr A B)
    {o : TarskiSet.{u}} (ho : o ∈ B.carrier) :
    objMap (inclFunctor hSub).toBimapStr o = o := by
  unfold objMap inclFunctor; dsimp only
  rw [FUNCT_1.th18 (ZFMISC_1.th87.mpr ⟨ho, ho⟩)]
  exact XTUPLE_0.def1 rfl

/-- `FUNCTOR0:28` (`Th28`) — `<^o1, o2^>_B ⊆ <^(incl B).o1, (incl B).o2^>_A`. -/
theorem th28 {A B : ALTCAT_1.AltCatStr.{u}} (hSub : ALTCAT_2.isSubCatStr A B)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ B.carrier) (ho2 : o2 ∈ B.carrier) :
    ALTCAT_1.homSet B.toAltGraph o1 o2 ⊆
      ALTCAT_1.homSet A.toAltGraph (objMap (inclFunctor hSub).toBimapStr o1)
        (objMap (inclFunctor hSub).toBimapStr o2) := by
  rw [th27 hSub ho1, th27 hSub ho2]
  exact ((ALTCAT_2.def2 B.arrows_mss A.arrows_mss).mp hSub.2.1).2 (TARSKI.pair o1 o2) (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)

/-- Cluster registration: `incl B` is `feasible`. -/
theorem inclFunctor_isFeasible {A B : ALTCAT_1.AltCatStr.{u}} (hSub : ALTCAT_2.isSubCatStr A B) :
    isFeasible (inclFunctor hSub).toBimapStr := by
  intro o1 o2 ho1 ho2 hne
  dsimp only [inclFunctor]
  rw [FUNCT_1.th18 (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)]
  intro h0
  exact hne (XBOOLE_0.def10.mpr ⟨h0 ▸ ((ALTCAT_2.def2 B.arrows_mss A.arrows_mss).mp hSub.2.1).2 (TARSKI.pair o1 o2) (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩), XBOOLE_1.th2⟩)

/-- `FUNCTOR0:def 30` — `F is faithful`. -/
def isFaithful {A B : ALTCAT_1.AltGraph.{u}} (F : FunctorStr A B) : Prop :=
  MSUALG_3.isMSOneToOne F.MorphMap

/-- `FUNCTOR0:def 31` / `def 32` — `F is full`. -/
def isFull {A B : ALTCAT_1.AltGraph.{u}} (F : FunctorStr A B) : Prop :=
  MSUALG_3.isMSOnto (ZFMISC_1.product A.carrier A.carrier)
    (RELAT_1.comp F.ObjectMap B.Arrows) F.MorphMap

/-- `FUNCTOR0:def 33` — `F is injective`. -/
def isInjective {A B : ALTCAT_1.AltGraph.{u}} (F : FunctorStr A B) : Prop :=
  isOneToOne F.toBimapStr ∧ isFaithful F

/-- `FUNCTOR0:def 34` — `F is surjective`. -/
def isSurjective {A B : ALTCAT_1.AltGraph.{u}} (F : FunctorStr A B) : Prop :=
  isFull F ∧ isOnto F.toBimapStr

/-- `FUNCTOR0:def 35` — `F is bijective`. -/
def isBijective {A B : ALTCAT_1.AltGraph.{u}} (F : FunctorStr A B) : Prop :=
  isInjective F ∧ isSurjective F

/-- `FUNCTOR0:29` (`Th29`) — `(id A).o = o`. -/
theorem th29 {A : ALTCAT_1.AltGraph.{u}} {o : TarskiSet.{u}} (ho : o ∈ A.carrier) :
    objMap (idFunctor A).toBimapStr o = o := by
  unfold objMap idFunctor; dsimp only
  rw [FUNCT_1.th18 (ZFMISC_1.th87.mpr ⟨ho, ho⟩)]
  exact XTUPLE_0.def1 rfl

/-- `FUNCTOR0:30` (`Th30`) — `Morph-Map(id A, o1, o2).m = m`. -/
theorem th30 {A : ALTCAT_1.AltGraph.{u}} {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm : m ∈ ALTCAT_1.homSet A o1 o2) :
    morphMap (idFunctor A) o1 o2 m = m := by
  unfold morphMap MorphMap idFunctor; dsimp only
  rw [MSUALG_3.def1 (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)]
  exact FUNCT_1.th18 hm

/-- Cluster registration: `id A` is `feasible` and `Covariant`. -/
theorem idFunctor_feasible_Covariant (A : ALTCAT_1.AltGraph.{u}) :
    isFeasible (idFunctor A).toBimapStr ∧ isCovariant (idFunctor A).toBimapStr := by
  refine ⟨?_, ?_⟩
  · intro o1 o2 ho1 ho2 hne
    dsimp only [idFunctor]
    rwa [FUNCT_1.th18 (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)]
  · have hid := FUNCT_1.id_isFunction A.carrier
    have hrel : RELSET_1.isRelationOf (RELAT_1.id A.carrier) A.carrier A.carrier := fun p hp => by
      rcases hid.1 p hp with ⟨x, y, rfl⟩
      have ⟨hx, hxy⟩ := (RELAT_1.def10 _ x y).mp hp
      subst hxy; exact ZFMISC_1.th87.mpr ⟨hx, hx⟩
    have hg : FUNCT_2.isFunctionOf (RELAT_1.id A.carrier) A.carrier A.carrier :=
      ⟨⟨hid, hrel⟩, fun _ => RELAT_1.th45.1, fun hA0 => by
        rw [hA0]; exact TARSKI.extensionality fun p => ⟨fun hp => by
          rcases (FUNCT_1.id_isFunction (∅ : TarskiSet.{u})).1 p hp with ⟨x, y, rfl⟩
          exact False.elim ((XBOOLE_0.empty_iff x).mp ((RELAT_1.def10 (∅ : TarskiSet.{u}) x y).mp hp).1),
          fun hp => False.elim ((XBOOLE_0.empty_iff p).mp hp)⟩⟩
    exact ⟨RELAT_1.id A.carrier, hg, (FUNCT_3.th69 A.carrier A.carrier).symm⟩

/-- `FUNCTOR0:31` (`Th31`) — for `F = id A`, `F.m = m`. -/
theorem th31 {A : ALTCAT_1.AltGraph.{u}} (F : FunctorStr A A) (hF : F = idFunctor A)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm : m ∈ ALTCAT_1.homSet A o1 o2) :
    morphMap F o1 o2 m = m := by
  subst hF; exact th30 ho1 ho2 hm

/-- Cluster registration: `id A` is `id-preserving`, `comp-preserving`, and a covariant `Functor of A, A`. -/
theorem idFunctor_idPreserving_compPreserving {A : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hTA : ALTCAT_1.isTransitive A.toAltGraph)
    (hUA : ALTCAT_1.isWithUnits A) :
    isIdPreserving (idFunctor A.toAltGraph) ∧ isCompPreserving (idFunctor A.toAltGraph) ∧
    isFunctor (idFunctor A.toAltGraph) ∧ isCovariantFunctor (idFunctor A.toAltGraph) := by
  have hfc := idFunctor_feasible_Covariant A.toAltGraph
  have hidp : isIdPreserving (idFunctor A.toAltGraph) := by
    intro o ho
    rw [th30 ho ho (ALTCAT_1.idm_spec hUA ho).1, th29 ho]
  have hcp : isCompPreserving (idFunctor A.toAltGraph) :=
    (def23 hA hA (idFunctor A.toAltGraph) hfc.2 hfc.1).mpr fun o1 o2 o3 f g ho1 ho2 ho3 hf hg => by
      have hgf : ALTCAT_1.comp A o1 o2 o3 g f ∈ ALTCAT_1.homSet A.toAltGraph o1 o3 :=
        ALTCAT_1.comp_mem A ho1 ho2 ho3 hg hf (hTA o1 o2 o3 ho1 ho2 ho3
          (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)) (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg)))
      rw [th30 ho1 ho3 hgf, th30 ho2 ho3 hg, th30 ho1 ho2 hf, th29 ho1, th29 ho2, th29 ho3]
  exact ⟨hidp, hcp, ⟨hfc.1, hidp, Or.inl ⟨hfc.2, hcp⟩⟩, ⟨hfc.2, hcp⟩⟩

/-- Cluster registration: `id A` is `bijective`. -/
theorem idFunctor_isBijective (A : ALTCAT_1.AltGraph.{u}) :
    isBijective (idFunctor A) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- one-to-one
    dsimp only [isOneToOne, idFunctor]
    exact FUNCT_1.id_isOneToOne _
  · -- faithful
    intro p hp
    dsimp only [idFunctor] at hp ⊢
    have hp' : p ∈ ZFMISC_1.product A.carrier A.carrier :=
      (MSUALG_3.msId_isMSFunOf (ZFMISC_1.product A.carrier A.carrier) A.arrows_mss).1.2 ▸ hp
    rw [MSUALG_3.def1 hp']
    exact FUNCT_1.id_isOneToOne _
  · -- full
    intro p hp
    dsimp only [idFunctor]
    rw [MSUALG_3.def1 hp, RELAT_1.th45.2, th2 A.arrows_mss]
  · -- onto
    dsimp only [isOnto, idFunctor]
    exact RELAT_1.th45.2

/-! ## Section 5: Composition and Restriction of Functors (`Def36`–`Def37`, `Th32`–`Th34`) -/

/-- `FUNCTOR0:def 36` — composition `G * F` of functors. -/
noncomputable def compFunctor {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (_hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u})) (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2)
    (hfeas : isFeasible F.toBimapStr) : FunctorStr C1 C3 where
  ObjectMap := RELAT_1.comp F.ObjectMap G.ObjectMap
  objectMap_bif := by
    have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
    exact comp_isFunctionOf hC2p F.objectMap_bif G.objectMap_bif
  MorphMap := PBOOLE.msComp (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap
  morphMap_untrans := by
    have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
    have hC3p : ZFMISC_1.product C3.carrier C3.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨c, hc⟩ := XBOOLE_0.th7 hC3
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hc, hc⟩)
    have hGcomp := th17 hC2p hC3p F.objectMap_bif G.objectMap_bif C2.arrows_mss C3.arrows_mss G.morphMap_untrans
    refine th19 hC2p hC3p F.objectMap_bif G.objectMap_bif C1.arrows_mss C2.arrows_mss C3.arrows_mss
      F.morphMap_untrans hGcomp (fun p hp hB0 => ?_)
    rcases (ZFMISC_1.def2 C1.carrier C1.carrier p).mp hp with ⟨o1, o2, ho1, ho2, rfl⟩
    have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
    have hp_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
      (msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ hp
    rw [FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hp_comp] at hB0
    exact Or.inl (Classical.byContradiction fun hne => hfeas o1 o2 ho1 ho2 hne hB0)

/-- Helper: `[:g, g:] * [:f, f:] = [:g * f, g * f:]`. -/
private theorem productFunc_comp {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_3.productFunc g g) =
      FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g) := by
  have hpf := FUNCT_3.productFunc_isFunction f f
  have hpg := FUNCT_3.productFunc_isFunction g g
  have hLHS := FUNCT_1.comp_isFunction hpf hpg
  have hRHS := FUNCT_3.productFunc_isFunction (RELAT_1.comp f g) (RELAT_1.comp f g)
  have hdom : RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_3.productFunc g g)) =
      RELAT_1.dom (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g)) := by
    refine TARSKI.extensionality fun p => by
      rw [FUNCT_1.th11 hpf.2, FUNCT_3.productFunc_dom, FUNCT_3.productFunc_dom, FUNCT_3.productFunc_dom]
      constructor
      · rintro ⟨hp, hval⟩
        rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
        have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
            TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 hx hy
        rw [h1] at hval
        have ⟨hfx, hfy⟩ := ZFMISC_1.th87.mp hval
        exact ZFMISC_1.th87.mpr ⟨(FUNCT_1.th11 hf.2).mpr ⟨hx, hfx⟩, (FUNCT_1.th11 hf.2).mpr ⟨hy, hfy⟩⟩
      · intro hp
        rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
        have ⟨hx1, hfx⟩ := (FUNCT_1.th11 hf.2).mp hx
        have ⟨hy1, hfy⟩ := (FUNCT_1.th11 hf.2).mp hy
        have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
            TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 hx1 hy1
        exact ⟨ZFMISC_1.th87.mpr ⟨hx1, hy1⟩, h1.symm ▸ ZFMISC_1.th87.mpr ⟨hfx, hfy⟩⟩
  refine FUNCT_1.th2 hLHS hRHS hdom (fun p hp => ?_)
  have hpR : p ∈ ZFMISC_1.product (RELAT_1.dom (RELAT_1.comp f g)) (RELAT_1.dom (RELAT_1.comp f g)) := by
    rw [hdom, FUNCT_3.productFunc_dom] at hp; exact hp
  rcases (ZFMISC_1.def2 _ _ p).mp hpR with ⟨x, y, hx, hy, rfl⟩
  have ⟨hx1, hfx⟩ := (FUNCT_1.th11 hf.2).mp hx
  have ⟨hy1, hfy⟩ := (FUNCT_1.th11 hf.2).mp hy
  rw [FUNCT_1.th12 hpf.2 hpg.2 hp]
  have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 hx1 hy1
  have h2 : FUNCT_1.apply (FUNCT_3.productFunc g g) (TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) =
      TARSKI.pair (FUNCT_1.apply g (FUNCT_1.apply f x)) (FUNCT_1.apply g (FUNCT_1.apply f y)) :=
    FUNCT_3.def8 hfx hfy
  have h3 : FUNCT_1.apply (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g)) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply (RELAT_1.comp f g) x) (FUNCT_1.apply (RELAT_1.comp f g) y) :=
    FUNCT_3.def8 hx hy
  rw [h1, h2, h3, FUNCT_1.th12 hf.2 hg.2 hx, FUNCT_1.th12 hf.2 hg.2 hy]

/-- Helper: `(~g) * f = ~(g * f)` when `f = [:h, h:]`, and `g * (~f) = ~(g * f)`. -/
private theorem swapDom_comp_left {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    RELAT_1.comp (FUNCT_4.swapDom f) g = FUNCT_4.swapDom (RELAT_1.comp f g) := by
  have hsf := FUNCT_4.swapDom_isFunction f
  have hLHS := FUNCT_1.comp_isFunction hsf hg
  have hfg := FUNCT_1.comp_isFunction hf hg
  have hRHS := FUNCT_4.swapDom_isFunction (RELAT_1.comp f g)
  have hdom : RELAT_1.dom (RELAT_1.comp (FUNCT_4.swapDom f) g) =
      RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp f g)) := by
    refine TARSKI.extensionality fun p => by
      rw [FUNCT_1.th11 hsf.2]
      constructor
      · rintro ⟨hp, hg1⟩
        rcases ((FUNCT_4.def2 f).1 p).mp hp with ⟨x, y, rfl, hxy⟩
        rw [FUNCT_4.th43 hp] at hg1
        exact (FUNCT_4.th42 _ x y).mp ((FUNCT_1.th11 hf.2).mpr ⟨hxy, hg1⟩)
      · intro hp
        rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨x, y, rfl, hxy⟩
        have ⟨h1, h2⟩ := (FUNCT_1.th11 hf.2).mp hxy
        have hdom_yx : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom f) := (FUNCT_4.th42 f x y).mp h1
        exact ⟨hdom_yx, by rw [FUNCT_4.th43 hdom_yx]; exact h2⟩
  refine FUNCT_1.th2 hLHS hRHS hdom (fun p hp => ?_)
  have hpR : p ∈ RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp f g)) := hdom ▸ hp
  rcases ((FUNCT_4.def2 _).1 p).mp hpR with ⟨x, y, rfl, hxy⟩
  have hdom_yx : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom f) := ((FUNCT_1.th11 hsf.2).mp hp).1
  rw [FUNCT_1.th12 hsf.2 hg.2 hp, FUNCT_4.th43 hdom_yx, FUNCT_4.th43 hpR, FUNCT_1.th12 hf.2 hg.2 hxy]

private theorem swapDom_comp_prod {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_4.swapDom (FUNCT_3.productFunc g g)) =
      FUNCT_4.swapDom (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g)) := by
  have hpf := FUNCT_3.productFunc_isFunction f f
  have hsg := FUNCT_4.swapDom_isFunction (FUNCT_3.productFunc g g)
  have hLHS := FUNCT_1.comp_isFunction hpf hsg
  have hRHS := FUNCT_4.swapDom_isFunction (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g))
  have hdom : RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc f f) (FUNCT_4.swapDom (FUNCT_3.productFunc g g))) =
      RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g))) := by
    refine TARSKI.extensionality fun p => by
      rw [FUNCT_1.th11 hpf.2, FUNCT_3.productFunc_dom]
      constructor
      · rintro ⟨hp, hval⟩
        rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
        have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
            TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 hx hy
        rw [h1] at hval
        have h2 := (FUNCT_4.th42 (FUNCT_3.productFunc g g) (FUNCT_1.apply f y) (FUNCT_1.apply f x)).mpr hval
        rw [FUNCT_3.productFunc_dom] at h2
        have ⟨hfy, hfx⟩ := ZFMISC_1.th87.mp h2
        exact (FUNCT_4.th42 _ y x).mp (FUNCT_3.productFunc_dom _ _ ▸
          ZFMISC_1.th87.mpr ⟨(FUNCT_1.th11 hf.2).mpr ⟨hy, hfy⟩, (FUNCT_1.th11 hf.2).mpr ⟨hx, hfx⟩⟩)
      · intro hp
        rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨y, x, rfl, hyx⟩
        rw [FUNCT_3.productFunc_dom] at hyx
        have ⟨hy, hx⟩ := ZFMISC_1.th87.mp hyx
        have ⟨hy1, hfy⟩ := (FUNCT_1.th11 hf.2).mp hy
        have ⟨hx1, hfx⟩ := (FUNCT_1.th11 hf.2).mp hx
        have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
            TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 hx1 hy1
        refine ⟨ZFMISC_1.th87.mpr ⟨hx1, hy1⟩, h1.symm ▸ (FUNCT_4.th42 _ _ _).mp
          (FUNCT_3.productFunc_dom g g ▸ ZFMISC_1.th87.mpr ⟨hfy, hfx⟩)⟩
  refine FUNCT_1.th2 hLHS hRHS hdom (fun p hp => ?_)
  have hpR : p ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g))) := hdom ▸ hp
  rcases ((FUNCT_4.def2 _).1 p).mp hpR with ⟨y, x, rfl, hyx⟩
  rw [FUNCT_3.productFunc_dom] at hyx
  have ⟨hy, hx⟩ := ZFMISC_1.th87.mp hyx
  have ⟨hy1, hfy⟩ := (FUNCT_1.th11 hf.2).mp hy
  have ⟨hx1, hfx⟩ := (FUNCT_1.th11 hf.2).mp hx
  rw [FUNCT_1.th12 hpf.2 hsg.2 hp, FUNCT_4.th43 hpR]
  have h1 : FUNCT_1.apply (FUNCT_3.productFunc f f) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := FUNCT_3.def8 hx1 hy1
  rw [h1]
  have hdom_sw : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈
      RELAT_1.dom (FUNCT_4.swapDom (FUNCT_3.productFunc g g)) :=
    (FUNCT_4.th42 _ _ _).mp (FUNCT_3.productFunc_dom g g ▸ ZFMISC_1.th87.mpr ⟨hfy, hfx⟩)
  rw [FUNCT_4.th43 hdom_sw]
  have h2 : FUNCT_1.apply (FUNCT_3.productFunc g g) (TARSKI.pair (FUNCT_1.apply f y) (FUNCT_1.apply f x)) =
      TARSKI.pair (FUNCT_1.apply g (FUNCT_1.apply f y)) (FUNCT_1.apply g (FUNCT_1.apply f x)) :=
    FUNCT_3.def8 hfy hfx
  have h3 : FUNCT_1.apply (FUNCT_3.productFunc (RELAT_1.comp f g) (RELAT_1.comp f g)) (TARSKI.pair y x) =
      TARSKI.pair (FUNCT_1.apply (RELAT_1.comp f g) y) (FUNCT_1.apply (RELAT_1.comp f g) x) :=
    FUNCT_3.def8 hy hx
  rw [h2, h3, FUNCT_1.th12 hf.2 hg.2 hy, FUNCT_1.th12 hf.2 hg.2 hx]

private theorem swapDom_invol_prod {f : TarskiSet.{u}} :
    FUNCT_4.swapDom (FUNCT_4.swapDom (FUNCT_3.productFunc f f)) = FUNCT_3.productFunc f f := by
  have hpf := FUNCT_3.productFunc_isFunction f f
  have hLHS := FUNCT_4.swapDom_isFunction (FUNCT_4.swapDom (FUNCT_3.productFunc f f))
  have hdom : RELAT_1.dom (FUNCT_4.swapDom (FUNCT_4.swapDom (FUNCT_3.productFunc f f))) =
      RELAT_1.dom (FUNCT_3.productFunc f f) := by
    refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨y, x, rfl, hyx⟩
      exact (FUNCT_4.th42 _ x y).mpr hyx
    · rw [FUNCT_3.productFunc_dom] at hp
      rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
      exact (FUNCT_4.th42 _ y x).mp ((FUNCT_4.th42 _ x y).mp (FUNCT_3.productFunc_dom f f ▸ hp))
  refine FUNCT_1.th2 hLHS hpf hdom (fun p hp => ?_)
  rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨y, x, rfl, hyx⟩
  rw [FUNCT_4.th43 hp, FUNCT_4.th43 hyx]

/-- Cluster registrations: variance of `G * F`. -/
theorem compFunctor_Cov_Cov {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2) (hfeas : isFeasible F.toBimapStr)
    (hF : isCovariant F.toBimapStr) (hG : isCovariant G.toBimapStr) :
    isCovariant (compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr := by
  rcases hF with ⟨f, hf, hFom⟩
  rcases hG with ⟨g, hg, hGom⟩
  refine ⟨RELAT_1.comp f g, comp_isFunctionOf hC2 hf hg, ?_⟩
  dsimp only [compFunctor]; rw [hFom, hGom]
  exact productFunc_comp (FUNCT_2.functionOf_isFunction hf) (FUNCT_2.functionOf_isFunction hg)

theorem compFunctor_Contra_Cov {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2) (hfeas : isFeasible F.toBimapStr)
    (hF : isContravariant F.toBimapStr) (hG : isCovariant G.toBimapStr) :
    isContravariant (compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr := by
  rcases hF with ⟨f, hf, hFom⟩
  rcases hG with ⟨g, hg, hGom⟩
  refine ⟨RELAT_1.comp f g, comp_isFunctionOf hC2 hf hg, ?_⟩
  dsimp only [compFunctor]; rw [hFom, hGom]
  rw [swapDom_comp_left (FUNCT_3.productFunc_isFunction f f) (FUNCT_3.productFunc_isFunction g g),
      productFunc_comp (FUNCT_2.functionOf_isFunction hf) (FUNCT_2.functionOf_isFunction hg)]

theorem compFunctor_Cov_Contra {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2) (hfeas : isFeasible F.toBimapStr)
    (hF : isCovariant F.toBimapStr) (hG : isContravariant G.toBimapStr) :
    isContravariant (compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr := by
  rcases hF with ⟨f, hf, hFom⟩
  rcases hG with ⟨g, hg, hGom⟩
  refine ⟨RELAT_1.comp f g, comp_isFunctionOf hC2 hf hg, ?_⟩
  dsimp only [compFunctor]; rw [hFom, hGom]
  exact swapDom_comp_prod (FUNCT_2.functionOf_isFunction hf) (FUNCT_2.functionOf_isFunction hg)

theorem compFunctor_Contra_Contra {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2) (hfeas : isFeasible F.toBimapStr)
    (hF : isContravariant F.toBimapStr) (hG : isContravariant G.toBimapStr) :
    isCovariant (compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr := by
  rcases hF with ⟨f, hf, hFom⟩
  rcases hG with ⟨g, hg, hGom⟩
  refine ⟨RELAT_1.comp f g, comp_isFunctionOf hC2 hf hg, ?_⟩
  dsimp only [compFunctor]; rw [hFom, hGom]
  rw [swapDom_comp_left (FUNCT_3.productFunc_isFunction f f) (FUNCT_4.swapDom_isFunction _),
      swapDom_comp_prod (FUNCT_2.functionOf_isFunction hf) (FUNCT_2.functionOf_isFunction hg),
      swapDom_invol_prod]

/-- Cluster registration: `G * F` is `feasible` when `F` and `G` are `feasible`. -/
theorem compFunctor_feasible {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2)
    (hfeasF : isFeasible F.toBimapStr) (hfeasG : isFeasible G.toBimapStr) :
    isFeasible (compFunctor hC1 hC2 hC3 G F hfeasF).toBimapStr := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hC3p : ZFMISC_1.product C3.carrier C3.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hC3
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hc, hc⟩)
  intro o1 o2 ho1 ho2 hne
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hG_fun := FUNCT_2.functionOf_isFunction G.objectMap_bif
  have hp_dom : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.ObjectMap) :=
    (comp_isFunctionOf hC2p F.objectMap_bif G.objectMap_bif).2.1 hC3p ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  dsimp only [compFunctor]
  rw [FUNCT_1.th12 hF_fun.2 hG_fun.2 hp_dom]
  have hFp : FUNCT_1.apply F.ObjectMap (TARSKI.pair o1 o2) ∈ ZFMISC_1.product C2.carrier C2.carrier :=
    FUNCT_2.th5 F.objectMap_bif hC2p (ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)
  rcases (ZFMISC_1.def2 C2.carrier C2.carrier _).mp hFp with ⟨b1, b2, hb1, hb2, heq⟩
  rw [heq]
  have hne2 : ALTCAT_1.homSet C2 b1 b2 ≠ (∅ : TarskiSet.{u}) := by
    unfold ALTCAT_1.homSet; rw [← heq]; exact hfeasF o1 o2 ho1 ho2 hne
  exact hfeasG b1 b2 hb1 hb2 hne2

private theorem FunctorStr_ext {C1 C2 : ALTCAT_1.AltGraph.{u}} {F G : FunctorStr C1 C2}
    (hOm : F.ObjectMap = G.ObjectMap) (hMm : F.MorphMap = G.MorphMap) : F = G := by
  cases F with | mk b1 m1 hm1 =>
  cases G with | mk b2 m2 hm2 =>
  cases b1 with | mk o1 ho1 =>
  cases b2 with | mk o2 ho2 =>
  dsimp only at hOm hMm
  subst hOm; subst hMm; rfl

private theorem inv_isOneToOne {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (FUNCT_1.inv f) := by
  intro y1 y2 hy1 hy2 heq
  have hy1' : y1 ∈ RELAT_1.rng f := (FUNCT_1.th33 hf1).1 ▸ hy1
  have hy2' : y2 ∈ RELAT_1.rng f := (FUNCT_1.th33 hf1).1 ▸ hy2
  have h1 := (FUNCT_1.th35 hf hf1 hy1').1
  have h2 := (FUNCT_1.th35 hf hf1 hy2').1
  rw [← h1, ← h2, heq]

/-- `FUNCTOR0:32` (`Th32`) — associativity of functor composition: `(H * G) * F = H * (G * F)`. -/
theorem th32 {C1 C2 C3 C4 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u})) (hC4 : C4.carrier ≠ (∅ : TarskiSet.{u}))
    (H : FunctorStr C3 C4) (G : FunctorStr C2 C3) (F : FunctorStr C1 C2)
    (hfeasF : isFeasible F.toBimapStr) (hfeasG : isFeasible G.toBimapStr) :
    compFunctor hC1 hC2 hC4 (compFunctor hC2 hC3 hC4 H G hfeasG) F hfeasF =
      compFunctor hC1 hC3 hC4 H (compFunctor hC1 hC2 hC3 G F hfeasF)
        (compFunctor_feasible hC1 hC2 hC3 G F hfeasF hfeasG) := by
  refine FunctorStr_ext (RELAT_1.th36.symm) ?_
  dsimp only [compFunctor]
  have hH_fy := isMSUnTrans_isFunctionYielding H.morphMap_untrans
  have hG_fy := isMSUnTrans_isFunctionYielding G.morphMap_untrans
  have hGH_fun := FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction G.objectMap_bif) H.morphMap_untrans.1.1
  have hGH_fy : FUNCOP_1.isFunctionYielding (RELAT_1.comp G.ObjectMap H.MorphMap) := fun x hx => by
    have ⟨_, hGx⟩ := (FUNCT_1.th11 (FUNCT_2.functionOf_isFunction G.objectMap_bif).2).mp hx
    rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction G.objectMap_bif).2 H.morphMap_untrans.1.1.2 hx]
    exact hH_fy _ hGx
  have h1 := th12 G.morphMap_untrans.1.1 hGH_fun hG_fy hGH_fy (FUNCT_2.functionOf_isFunction F.objectMap_bif)
  rw [h1, ← RELAT_1.th36]
  exact PBOOLE.th140 _ _ _

/-- `FUNCTOR0:33` (`Th33`) — for feasible reflexive `F`, `(G * F).o = G.(F.o)`. -/
theorem th33 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2)
    (hfeas : isFeasible F.toBimapStr) (href : isReflexive F.toBimapStr)
    {o : TarskiSet.{u}} (ho : o ∈ C1.carrier) :
    objMap (compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr o =
      objMap G.toBimapStr (objMap F.toBimapStr o) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hC3p : ZFMISC_1.product C3.carrier C3.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hC3
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hc, hc⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hG_fun := FUNCT_2.functionOf_isFunction G.objectMap_bif
  have hoo_dom : TARSKI.pair o o ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.ObjectMap) :=
    (comp_isFunctionOf hC2p F.objectMap_bif G.objectMap_bif).2.1 hC3p ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩
  change XTUPLE_0.fst (FUNCT_1.apply (RELAT_1.comp F.ObjectMap G.ObjectMap) (TARSKI.pair o o)) =
    objMap G.toBimapStr (objMap F.toBimapStr o)
  rw [FUNCT_1.th12 hF_fun.2 hG_fun.2 hoo_dom, (def10 hC1 hC2 F.toBimapStr).mp href o ho]
  rfl

/-- `FUNCTOR0:34` (`Th34`) — for feasible reflexive `F`,
    `Morph-Map(G * F, o, o) = Morph-Map(G, F.o, F.o) * Morph-Map(F, o, o)`. -/
theorem th34 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FunctorStr C2 C3) (F : FunctorStr C1 C2)
    (hfeas : isFeasible F.toBimapStr) (href : isReflexive F.toBimapStr)
    {o : TarskiSet.{u}} (ho : o ∈ C1.carrier) :
    MorphMap (compFunctor hC1 hC2 hC3 G F hfeas) o o =
      RELAT_1.comp (MorphMap F o o) (MorphMap G (objMap F.toBimapStr o) (objMap F.toBimapStr o)) := by
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hoo_dom : TARSKI.pair o o ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap) :=
    (compFunctor hC1 hC2 hC3 G F hfeas).morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩
  have hoo_FG : TARSKI.pair o o ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) :=
    (msComp_isManySortedSet hC2p F.objectMap_bif G.morphMap_untrans.1).2.symm ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩
  unfold MorphMap compFunctor; dsimp only
  rw [(PBOOLE.def19 _ _).2 _ hoo_dom,
      FUNCT_1.th12 hF_fun.2 G.morphMap_untrans.1.1.2 hoo_FG,
      (def10 hC1 hC2 F.toBimapStr).mp href o ho]

/-- Cluster registration: `G * F` is `id-preserving` when `F` and `G` are `id-preserving`. -/
theorem compFunctor_idPreserving {C1 C2 C3 : ALTCAT_1.AltCatStr.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (hU1 : ALTCAT_1.isWithUnits C1) (hU2 : ALTCAT_1.isWithUnits C2) (_hU3 : ALTCAT_1.isWithUnits C3)
    (G : FunctorStr C2.toAltGraph C3.toAltGraph) (F : FunctorStr C1.toAltGraph C2.toAltGraph)
    (hfeas : isFeasible F.toBimapStr) (href : isReflexive F.toBimapStr)
    (hFid : isIdPreserving F) (hGid : isIdPreserving G) :
    isIdPreserving (compFunctor hC1 hC2 hC3 G F hfeas) := by
  intro o ho
  have hFo : objMap F.toBimapStr o ∈ C2.carrier := objMap_mem hC2 F.toBimapStr ho
  have hC2p : ZFMISC_1.product C2.carrier C2.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hC2
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hC3p : ZFMISC_1.product C3.carrier C3.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hC3
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hc, hc⟩)
  have hFmm := (def4 hC2p).mp F.morphMap_untrans |>.2 (TARSKI.pair o o) (ZFMISC_1.th87.mpr ⟨ho, ho⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hoo_comp : TARSKI.pair o o ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
    (msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩
  rw [FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hoo_comp, (def10 hC1 hC2 F.toBimapStr).mp href o ho] at hFmm
  have hne2 : ALTCAT_1.homSet C2.toAltGraph (objMap F.toBimapStr o) (objMap F.toBimapStr o) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (ALTCAT_1.idm_spec hU2 hFo).1)
  have hidm_dom : ALTCAT_1.idm C1 o ∈ RELAT_1.dom (MorphMap F o o) :=
    hFmm.2.1 hne2 ▸ (ALTCAT_1.idm_spec hU1 ho).1
  unfold morphMap
  have hFid' := hFid o ho; unfold morphMap at hFid'
  have hGid' := hGid (objMap F.toBimapStr o) hFo; unfold morphMap at hGid'
  rw [th34 hC1 hC2 hC3 G F hfeas href ho,
      FUNCT_1.th13 (MorphMap_isFunction F ho ho).2 (MorphMap_isFunction G hFo hFo).2 hidm_dom,
      hFid', hGid', th33 hC1 hC2 hC3 G F hfeas href ho]

/-- `FUNCTOR0:def 37` — restriction `F | B = F * incl B`. -/
noncomputable def restrictFunctor {A B C : ALTCAT_1.AltCatStr.{u}}
    (hSub : ALTCAT_2.isSubCatStr A B)
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hC : C.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A.toAltGraph C.toAltGraph) : FunctorStr B.toAltGraph C.toAltGraph :=
  compFunctor hB hA hC F (inclFunctor hSub) (inclFunctor_isFeasible hSub)

/-! ## Section 6: The Inverse Functor and (Anti-)Isomorphisms (`Def38`–`Def40`, `Th35`–`Th49`) -/

/-- `FUNCTOR0:def 38` — inverse functor `F"` of a bijective `FunctorStr F`. -/
noncomputable def invFunctor {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (hbij : isBijective F) : FunctorStr B A where
  ObjectMap := FUNCT_1.inv F.ObjectMap
  objectMap_bif := by
    have hAp : ZFMISC_1.product A.carrier A.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hA
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩)
    have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
    have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
    have hF_11 := hbij.1.1
    have hF_onto := hbij.2.2
    have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
    have hdom : RELAT_1.dom (FUNCT_1.inv F.ObjectMap) = ZFMISC_1.product B.carrier B.carrier := by
      rw [← (FUNCT_1.th33 hF_11).1, hF_onto]
    have hrng : RELAT_1.rng (FUNCT_1.inv F.ObjectMap) = ZFMISC_1.product A.carrier A.carrier := by
      rw [← (FUNCT_1.th33 hF_11).2, F.objectMap_bif.2.1 hBp]
    have hrel : RELSET_1.isRelationOf (FUNCT_1.inv F.ObjectMap)
        (ZFMISC_1.product B.carrier B.carrier) (ZFMISC_1.product A.carrier A.carrier) := fun p hp => by
      rcases hinv_fun.1 p hp with ⟨x, y, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ RELAT_1.pair_mem_dom hp, hrng ▸ RELAT_1.pair_mem_rng hp⟩
    exact ⟨⟨hinv_fun, hrel⟩, fun _ => hdom, fun h0 => False.elim (hAp h0)⟩
  MorphMap := RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv (ZFMISC_1.product A.carrier A.carrier) F.MorphMap)
  morphMap_untrans := by
    have hAp : ZFMISC_1.product A.carrier A.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hA
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩)
    have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
    rw [def4 hAp]
    have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
    have hF_11 := hbij.1.1
    have hF_onto := hbij.2.2
    have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
    have hdom_inv : RELAT_1.dom (FUNCT_1.inv F.ObjectMap) = ZFMISC_1.product B.carrier B.carrier := by
      rw [← (FUNCT_1.th33 hF_11).1, hF_onto]
    have hrng_inv : RELAT_1.rng (FUNCT_1.inv F.ObjectMap) = ZFMISC_1.product A.carrier A.carrier := by
      rw [← (FUNCT_1.th33 hF_11).2, F.objectMap_bif.2.1 hBp]
    have hinv_bif : FUNCT_2.isFunctionOf (FUNCT_1.inv F.ObjectMap)
        (ZFMISC_1.product B.carrier B.carrier) (ZFMISC_1.product A.carrier A.carrier) :=
      ⟨⟨hinv_fun, fun p hp => by
        rcases hinv_fun.1 p hp with ⟨x, y, rfl⟩
        exact ZFMISC_1.th87.mpr ⟨hdom_inv ▸ RELAT_1.pair_mem_dom hp, hrng_inv ▸ RELAT_1.pair_mem_rng hp⟩⟩,
       fun _ => hdom_inv, fun h0 => False.elim (hAp h0)⟩
    have hFms := (def4 hBp).mp F.morphMap_untrans
    have hinv_ms := MSUALG_3.msInv_isMSFunOf hFms hbij.1.2 hbij.2.1
    have hms := ALTCAT_2.th5 hAp hinv_bif (msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss) A.arrows_mss hinv_ms
    -- Show (B.Arrows * F.ObjectMap) * F.ObjectMap" = B.Arrows
    have hB_eq : RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp F.ObjectMap B.Arrows) = B.Arrows := by
      rw [← RELAT_1.th36, (FUNCT_1.th39 hF_fun hF_11).2, hF_onto]
      exact th2 B.arrows_mss
    rwa [hB_eq] at hms

/-- `FUNCTOR0:35` (`Th35`) — for bijective feasible `F`, `F"` is bijective and feasible. -/
theorem th35 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (hfeas : isFeasible F.toBimapStr) (hbij : isBijective F) :
    isBijective (invFunctor hA hB F hbij) ∧ isFeasible (invFunctor hA hB F hbij).toBimapStr := by
  have hAp : ZFMISC_1.product A.carrier A.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hA
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩)
  have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_11 := hbij.1.1
  have hF_onto := hbij.2.2
  have hF_dom : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier := F.objectMap_bif.2.1 hBp
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hdom_inv : RELAT_1.dom (FUNCT_1.inv F.ObjectMap) = ZFMISC_1.product B.carrier B.carrier := by
    rw [← (FUNCT_1.th33 hF_11).1, hF_onto]
  have hFms := (def4 hBp).mp F.morphMap_untrans
  have hinv_ms := MSUALG_3.msInv_isMSFunOf hFms hbij.1.2 hbij.2.1
  have hfeas_inv : isFeasible (invFunctor hA hB F hbij).toBimapStr := by
    intro b1 b2 hb1 hb2 hne
    have hbp : TARSKI.pair b1 b2 ∈ ZFMISC_1.product B.carrier B.carrier := ZFMISC_1.th87.mpr ⟨hb1, hb2⟩
    have hbp_dom : TARSKI.pair b1 b2 ∈ RELAT_1.dom (FUNCT_1.inv F.ObjectMap) := hdom_inv.symm ▸ hbp
    let a := FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair b1 b2)
    have ha_mem : a ∈ ZFMISC_1.product A.carrier A.carrier := by
      have h1 : a ∈ RELAT_1.rng (FUNCT_1.inv F.ObjectMap) := FUNCT_1.th3 hinv_fun.2 hbp_dom
      rwa [← (FUNCT_1.th33 hF_11).2, hF_dom] at h1
    have hFa : FUNCT_1.apply F.ObjectMap a = TARSKI.pair b1 b2 :=
      (FUNCT_1.th35 hF_fun hF_11 (hF_onto.symm ▸ hbp)).1
    have hFa_onto : RELAT_1.rng (FUNCT_1.apply F.MorphMap a) = ALTCAT_1.homSet B b1 b2 := by
      have h1 := hbij.2.1 a ha_mem
      have ha_comp : a ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
        (msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ ha_mem
      rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 ha_comp, hFa] at h1
      exact h1
    dsimp only [invFunctor]
    intro hA0
    have hFa_empty : FUNCT_1.apply F.MorphMap a = (∅ : TarskiSet.{u}) := by
      have hfm := hFms.2 a ha_mem
      rw [hA0] at hfm
      refine TARSKI.extensionality fun q => ⟨fun hq => ?_, fun hq => False.elim ((XBOOLE_0.empty_iff q).mp hq)⟩
      rcases (ZFMISC_1.def2 _ _ q).mp (hfm.1.2 q hq) with ⟨x, _, hx, _, _⟩
      exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
    rw [hFa_empty, RELAT_1.th38.2] at hFa_onto
    exact hne hFa_onto.symm
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hfeas_inv⟩
  · -- one-to-one
    dsimp only [isOneToOne, invFunctor]
    exact inv_isOneToOne hF_fun hF_11
  · -- faithful
    intro p hp
    dsimp only [invFunctor] at hp ⊢
    have hp_dom : p ∈ RELAT_1.dom (FUNCT_1.inv F.ObjectMap) := ((FUNCT_1.th11 hinv_fun.2).mp hp).1
    have hpB : p ∈ ZFMISC_1.product B.carrier B.carrier := hdom_inv ▸ hp_dom
    let a := FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) p
    have haA : a ∈ ZFMISC_1.product A.carrier A.carrier := by
      have h1 : a ∈ RELAT_1.rng (FUNCT_1.inv F.ObjectMap) := FUNCT_1.th3 hinv_fun.2 hp_dom
      rwa [← (FUNCT_1.th33 hF_11).2, hF_dom] at h1
    rw [FUNCT_1.th12 hinv_fun.2 hinv_ms.1.1.2 hp, MSUALG_3.def4 haA]
    exact inv_isOneToOne (FUNCT_2.functionOf_isFunction (hFms.2 a haA)) (hbij.1.2 a (hFms.1.2.symm ▸ haA))
  · -- full
    intro p hp
    dsimp only [invFunctor]
    have hp_dom : p ∈ RELAT_1.dom (FUNCT_1.inv F.ObjectMap) := hdom_inv.symm ▸ hp
    let a := FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) p
    have haA : a ∈ ZFMISC_1.product A.carrier A.carrier := by
      have h1 : a ∈ RELAT_1.rng (FUNCT_1.inv F.ObjectMap) := FUNCT_1.th3 hinv_fun.2 hp_dom
      rwa [← (FUNCT_1.th33 hF_11).2, hF_dom] at h1
    have hp_mm : p ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv (ZFMISC_1.product A.carrier A.carrier) F.MorphMap)) :=
      (FUNCT_1.th11 hinv_fun.2).mpr ⟨hp_dom, hinv_ms.1.2.symm ▸ haA⟩
    have hp_A : p ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) A.Arrows) :=
      (FUNCT_1.th11 hinv_fun.2).mpr ⟨hp_dom, A.arrows_mss.2.symm ▸ haA⟩
    rw [FUNCT_1.th12 hinv_fun.2 hinv_ms.1.1.2 hp_mm,
        FUNCT_1.th12 hinv_fun.2 A.arrows_mss.1.2 hp_A,
        MSUALG_3.def4 haA,
        ← (FUNCT_1.th33 (hbij.1.2 a (hFms.1.2.symm ▸ haA))).2]
    have hfm := hFms.2 a haA
    by_cases hAa : FUNCT_1.apply A.Arrows a = (∅ : TarskiSet.{u})
    · rw [hAa]
      refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
      rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
      have hx' := (ZFMISC_1.th87.mp (hfm.1.2 _ hxy)).1
      rwa [hAa] at hx'
    · rcases (ZFMISC_1.def2 A.carrier A.carrier a).mp haA with ⟨a1, a2, ha1, ha2, ha_eq⟩
      have hne_cod : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) a ≠ (∅ : TarskiSet.{u}) := by
        have ha_comp : a ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
          (msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ haA
        rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 ha_comp, ha_eq]
        exact hfeas a1 a2 ha1 ha2 (by unfold ALTCAT_1.homSet; rw [← ha_eq]; exact hAa)
      exact hfm.2.1 hne_cod
  · -- onto
    dsimp only [isOnto, invFunctor]
    rw [← (FUNCT_1.th33 hF_11).2, hF_dom]

/-- `FUNCTOR0:36` (`Th36`) — if `F` is bijective reflexive coreflexive, then `F"` is reflexive. -/
theorem th36 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (href : isReflexive F.toBimapStr) (hcor : isCoreflexive F.toBimapStr)
    (hbij : isBijective F) :
    isReflexive (invFunctor hA hB F hbij).toBimapStr := by
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_11 := hbij.1.1
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  rw [def10 hB hA]
  intro b hb
  obtain ⟨a, ha, hFa⟩ := th20 F.toBimapStr hcor hb
  have hFaa : FUNCT_1.apply F.ObjectMap (TARSKI.pair a a) = TARSKI.pair b b := by
    rw [(def10 hA hB F.toBimapStr).mp href a ha, hFa]
  have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hB
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb0, hb0⟩)
  have haa_dom : TARSKI.pair a a ∈ RELAT_1.dom F.ObjectMap :=
    F.objectMap_bif.2.1 hBp ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩
  have hinv_bb : FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair b b) = TARSKI.pair a a := by
    rw [← hFaa]; exact (FUNCT_1.th34 hF_fun hF_11 haa_dom).1
  have hobj_b : objMap (invFunctor hA hB F hbij).toBimapStr b = a := by
    unfold objMap invFunctor; dsimp only; rw [hinv_bb]; exact XTUPLE_0.def1 rfl
  rw [hobj_b]; exact hinv_bb

/-- `FUNCTOR0:37` (`Th37`) — if `F` is bijective reflexive coreflexive id-preserving, then `F"` is id-preserving. -/
theorem th37 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    (F : FunctorStr A.toAltGraph B.toAltGraph)
    (href : isReflexive F.toBimapStr) (hcor : isCoreflexive F.toBimapStr)
    (hidp : isIdPreserving F) (hbij : isBijective F) :
    isIdPreserving (invFunctor hA hB F hbij) := by
  have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hB
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb0, hb0⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_11 := hbij.1.1
  have hF_onto := hbij.2.2
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hFms := (def4 hBp).mp F.morphMap_untrans
  have hinv_ms := MSUALG_3.msInv_isMSFunOf hFms hbij.1.2 hbij.2.1
  intro b hb
  obtain ⟨a, ha, hFa⟩ := th20 F.toBimapStr hcor hb
  have hFaa : FUNCT_1.apply F.ObjectMap (TARSKI.pair a a) = TARSKI.pair b b := by
    rw [(def10 hA hB F.toBimapStr).mp href a ha, hFa]
  have haa_dom : TARSKI.pair a a ∈ RELAT_1.dom F.ObjectMap :=
    F.objectMap_bif.2.1 hBp ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩
  have hinv_bb : FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair b b) = TARSKI.pair a a := by
    rw [← hFaa]; exact (FUNCT_1.th34 hF_fun hF_11 haa_dom).1
  have hobj_b : objMap (invFunctor hA hB F hbij).toBimapStr b = a := by
    unfold objMap invFunctor; dsimp only; rw [hinv_bb]; exact XTUPLE_0.def1 rfl
  have hbb_mm : TARSKI.pair b b ∈ RELAT_1.dom (invFunctor hA hB F hbij).MorphMap :=
    (invFunctor hA hB F hbij).morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩
  have hFaa_mm := hFms.2 (TARSKI.pair a a) (ZFMISC_1.th87.mpr ⟨ha, ha⟩)
  have haa_comp : TARSKI.pair a a ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
    (msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 haa_comp, hFaa] at hFaa_mm
  have hbb_ne : ALTCAT_1.homSet B.toAltGraph b b ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (ALTCAT_1.idm_spec hUB hb).1)
  have hidm_a_dom : ALTCAT_1.idm A a ∈ RELAT_1.dom (MorphMap F a a) :=
    hFaa_mm.2.1 hbb_ne ▸ (ALTCAT_1.idm_spec hUA ha).1
  have hF_idm : FUNCT_1.apply (MorphMap F a a) (ALTCAT_1.idm A a) = ALTCAT_1.idm B b := by
    rw [← hFa]; exact hidp a ha
  unfold morphMap MorphMap invFunctor; dsimp only
  rw [FUNCT_1.th12 hinv_fun.2 hinv_ms.1.1.2 hbb_mm, hinv_bb,
      MSUALG_3.def4 (ZFMISC_1.th87.mpr ⟨ha, ha⟩)]
  change FUNCT_1.apply (FUNCT_1.inv (FUNCT_1.apply F.MorphMap (TARSKI.pair a a))) (ALTCAT_1.idm B b) =
    ALTCAT_1.idm A (objMap (invFunctor hA hB F hbij).toBimapStr b)
  rw [hobj_b, ← hF_idm]
  exact (FUNCT_1.th34 (MorphMap_isFunction F ha ha)
    (hbij.1.2 (TARSKI.pair a a) (hFms.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩)) hidm_a_dom).1

/-- `FUNCTOR0:38` (`Th38`) — if `F` is bijective Covariant, then `F"` is Covariant. -/
theorem th38 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (hbij : isBijective F) (hcov : isCovariant F.toBimapStr) :
    isCovariant (invFunctor hA hB F hbij).toBimapStr := by
  rcases hcov with ⟨g, hg, hFom⟩
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hg1 : FUNCT_1.isOneToOne g := th7 hgf (hFom ▸ hbij.1.1)
  have hg_onto : RELAT_1.rng g = B.carrier := (th4 hg).mpr (hFom ▸ hbij.2.2)
  have hinv_g := FUNCT_1.inv_isFunction hgf hg1
  have hdom : RELAT_1.dom (FUNCT_1.inv g) = B.carrier := by rw [← (FUNCT_1.th33 hg1).1, hg_onto]
  have hrng : RELAT_1.rng (FUNCT_1.inv g) = A.carrier := by rw [← (FUNCT_1.th33 hg1).2, hg.2.1 hB]
  have hinv_fo : FUNCT_2.isFunctionOf (FUNCT_1.inv g) B.carrier A.carrier :=
    ⟨⟨hinv_g, fun p hp => by
      rcases hinv_g.1 p hp with ⟨x, y, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ RELAT_1.pair_mem_dom hp, hrng ▸ RELAT_1.pair_mem_rng hp⟩⟩,
     fun _ => hdom, fun h0 => False.elim (hA h0)⟩
  refine ⟨FUNCT_1.inv g, hinv_fo, ?_⟩
  dsimp only [invFunctor]; rw [hFom]
  exact th6 hgf hgf hg1 hg1

/-- `FUNCTOR0:39` (`Th39`) — if `F` is bijective Contravariant, then `F"` is Contravariant. -/
theorem th39 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (hbij : isBijective F) (hcon : isContravariant F.toBimapStr) :
    isContravariant (invFunctor hA hB F hbij).toBimapStr := by
  rcases hcon with ⟨g, hg, hFom⟩
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hgg1 : FUNCT_1.isOneToOne (FUNCT_3.productFunc g g) := th9 hgf hgf (hFom ▸ hbij.1.1)
  have hg1 : FUNCT_1.isOneToOne g := th7 hgf hgg1
  have hgg_onto : RELAT_1.rng (FUNCT_3.productFunc g g) = ZFMISC_1.product B.carrier B.carrier :=
    th13 (productFunc_isFunctionOf hg hg) (hFom ▸ hbij.2.2)
  have hg_onto : RELAT_1.rng g = B.carrier := (th4 hg).mpr hgg_onto
  have hinv_g := FUNCT_1.inv_isFunction hgf hg1
  have hdom : RELAT_1.dom (FUNCT_1.inv g) = B.carrier := by rw [← (FUNCT_1.th33 hg1).1, hg_onto]
  have hrng : RELAT_1.rng (FUNCT_1.inv g) = A.carrier := by rw [← (FUNCT_1.th33 hg1).2, hg.2.1 hB]
  have hinv_fo : FUNCT_2.isFunctionOf (FUNCT_1.inv g) B.carrier A.carrier :=
    ⟨⟨hinv_g, fun p hp => by
      rcases hinv_g.1 p hp with ⟨x, y, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ RELAT_1.pair_mem_dom hp, hrng ▸ RELAT_1.pair_mem_rng hp⟩⟩,
     fun _ => hdom, fun h0 => False.elim (hA h0)⟩
  refine ⟨FUNCT_1.inv g, hinv_fo, ?_⟩
  dsimp only [invFunctor]; rw [hFom, th10 hgf hgf hg1 hg1, th6 hgf hgf hg1 hg1]

/-- `FUNCTOR0:40` (`Th40`) — for bijective coreflexive Covariant `F`,
    `Morph-Map(F, F".o1, F".o2).(Morph-Map(F", o1, o2).m) = m`. -/
theorem th40 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (_href : isReflexive F.toBimapStr) (_hcor : isCoreflexive F.toBimapStr)
    (hbij : isBijective F) (hcov : isCovariant F.toBimapStr)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ B.carrier) (ho2 : o2 ∈ B.carrier)
    (hm : m ∈ ALTCAT_1.homSet B o1 o2) :
    morphMap F (objMap (invFunctor hA hB F hbij).toBimapStr o1)
      (objMap (invFunctor hA hB F hbij).toBimapStr o2)
      (morphMap (invFunctor hA hB F hbij) o1 o2 m) = m := by
  have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hB
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb0, hb0⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_11 := hbij.1.1
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hFms := (def4 hBp).mp F.morphMap_untrans
  have hinv_ms := MSUALG_3.msInv_isMSFunOf hFms hbij.1.2 hbij.2.1
  have hcov_inv := th38 hA hB F hbij hcov
  have hinv_o12 : FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair o1 o2) =
      TARSKI.pair (objMap (invFunctor hA hB F hbij).toBimapStr o1)
        (objMap (invFunctor hA hB F hbij).toBimapStr o2) :=
    th22 hB hA (invFunctor hA hB F hbij).toBimapStr hcov_inv ho1 ho2
  let a1 := objMap (invFunctor hA hB F hbij).toBimapStr o1
  let a2 := objMap (invFunctor hA hB F hbij).toBimapStr o2
  have ha1 : a1 ∈ A.carrier := objMap_mem hA (invFunctor hA hB F hbij).toBimapStr ho1
  have ha2 : a2 ∈ A.carrier := objMap_mem hA (invFunctor hA hB F hbij).toBimapStr ho2
  have ho12_mm : TARSKI.pair o1 o2 ∈ RELAT_1.dom (invFunctor hA hB F hbij).MorphMap :=
    (invFunctor hA hB F hbij).morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  have hF_a12 : FUNCT_1.apply F.ObjectMap (TARSKI.pair a1 a2) = TARSKI.pair o1 o2 := by
    rw [← hinv_o12]
    exact (FUNCT_1.th35 hF_fun hF_11 (hbij.2.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)).1
  have hm_rng : m ∈ RELAT_1.rng (MorphMap F a1 a2) := by
    have h1 := hbij.2.1 (TARSKI.pair a1 a2) (ZFMISC_1.th87.mpr ⟨ha1, ha2⟩)
    have ha_comp : TARSKI.pair a1 a2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
      (msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ ZFMISC_1.th87.mpr ⟨ha1, ha2⟩
    rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 ha_comp, hF_a12] at h1
    exact h1.symm ▸ hm
  unfold morphMap MorphMap invFunctor; dsimp only
  rw [FUNCT_1.th12 hinv_fun.2 hinv_ms.1.1.2 ho12_mm, hinv_o12,
      MSUALG_3.def4 (ZFMISC_1.th87.mpr ⟨ha1, ha2⟩)]
  exact (FUNCT_1.th35 (MorphMap_isFunction F ha1 ha2)
    (hbij.1.2 (TARSKI.pair a1 a2) (hFms.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha1, ha2⟩)) hm_rng).1

/-- `FUNCTOR0:41` (`Th41`) — for bijective coreflexive Contravariant `F`,
    `Morph-Map(F, F".o2, F".o1).(Morph-Map(F", o1, o2).m) = m`. -/
theorem th41 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr A B) (_href : isReflexive F.toBimapStr) (_hcor : isCoreflexive F.toBimapStr)
    (hbij : isBijective F) (hcon : isContravariant F.toBimapStr)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ B.carrier) (ho2 : o2 ∈ B.carrier)
    (hm : m ∈ ALTCAT_1.homSet B o1 o2) :
    morphMap F (objMap (invFunctor hA hB F hbij).toBimapStr o2)
      (objMap (invFunctor hA hB F hbij).toBimapStr o1)
      (morphMap (invFunctor hA hB F hbij) o1 o2 m) = m := by
  have hBp : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hB
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb0, hb0⟩)
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_11 := hbij.1.1
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hFms := (def4 hBp).mp F.morphMap_untrans
  have hinv_ms := MSUALG_3.msInv_isMSFunOf hFms hbij.1.2 hbij.2.1
  have hcon_inv := th39 hA hB F hbij hcon
  have hinv_o12 : FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair o1 o2) =
      TARSKI.pair (objMap (invFunctor hA hB F hbij).toBimapStr o2)
        (objMap (invFunctor hA hB F hbij).toBimapStr o1) :=
    th23 hB hA (invFunctor hA hB F hbij).toBimapStr hcon_inv ho1 ho2
  let a1 := objMap (invFunctor hA hB F hbij).toBimapStr o1
  let a2 := objMap (invFunctor hA hB F hbij).toBimapStr o2
  have ha1 : a1 ∈ A.carrier := objMap_mem hA (invFunctor hA hB F hbij).toBimapStr ho1
  have ha2 : a2 ∈ A.carrier := objMap_mem hA (invFunctor hA hB F hbij).toBimapStr ho2
  have ho12_mm : TARSKI.pair o1 o2 ∈ RELAT_1.dom (invFunctor hA hB F hbij).MorphMap :=
    (invFunctor hA hB F hbij).morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  have hF_a21 : FUNCT_1.apply F.ObjectMap (TARSKI.pair a2 a1) = TARSKI.pair o1 o2 := by
    rw [← hinv_o12]
    exact (FUNCT_1.th35 hF_fun hF_11 (hbij.2.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩)).1
  have hm_rng : m ∈ RELAT_1.rng (MorphMap F a2 a1) := by
    have h1 := hbij.2.1 (TARSKI.pair a2 a1) (ZFMISC_1.th87.mpr ⟨ha2, ha1⟩)
    have ha_comp : TARSKI.pair a2 a1 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
      (msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ ZFMISC_1.th87.mpr ⟨ha2, ha1⟩
    rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 ha_comp, hF_a21] at h1
    exact h1.symm ▸ hm
  unfold morphMap MorphMap invFunctor; dsimp only
  rw [FUNCT_1.th12 hinv_fun.2 hinv_ms.1.1.2 ho12_mm, hinv_o12,
      MSUALG_3.def4 (ZFMISC_1.th87.mpr ⟨ha2, ha1⟩)]
  exact (FUNCT_1.th35 (MorphMap_isFunction F ha2 ha1)
    (hbij.1.2 (TARSKI.pair a2 a1) (hFms.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha2, ha1⟩)) hm_rng).1

/-- `FUNCTOR0:42` (`Th42`) — if `F` is bijective feasible reflexive coreflexive Covariant comp-preserving,
    then `F"` is comp-preserving. -/
theorem th42 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (F : FunctorStr A.toAltGraph B.toAltGraph)
    (hfeas : isFeasible F.toBimapStr) (href : isReflexive F.toBimapStr) (hcor : isCoreflexive F.toBimapStr)
    (hbij : isBijective F) (hcov : isCovariant F.toBimapStr) (hcp : isCompPreserving F) :
    isCompPreserving (invFunctor hA hB F hbij) := by
  have hcov_inv := th38 hA hB F hbij hcov
  have hfeas_inv := (th35 hA hB F hfeas hbij).2
  rw [def23 hB hA (invFunctor hA hB F hbij) hcov_inv hfeas_inv]
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  let G := invFunctor hA hB F hbij
  let a1 := objMap G.toBimapStr o1
  let a2 := objMap G.toBimapStr o2
  let a3 := objMap G.toBimapStr o3
  have ha1 : a1 ∈ A.carrier := objMap_mem hA G.toBimapStr ho1
  have ha2 : a2 ∈ A.carrier := objMap_mem hA G.toBimapStr ho2
  have ha3 : a3 ∈ A.carrier := objMap_mem hA G.toBimapStr ho3
  have h12_ne : ALTCAT_1.homSet A.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}) :=
    (def18 hB hA G.toBimapStr hcov_inv).mp hfeas_inv o1 o2 ho1 ho2 (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf))
  have h23_ne : ALTCAT_1.homSet A.toAltGraph a2 a3 ≠ (∅ : TarskiSet.{u}) :=
    (def18 hB hA G.toBimapStr hcov_inv).mp hfeas_inv o2 o3 ho2 ho3 (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg))
  have h13_ne : ALTCAT_1.homSet A.toAltGraph a1 a3 ≠ (∅ : TarskiSet.{u}) :=
    hTA a1 a2 a3 ha1 ha2 ha3 h12_ne h23_ne
  have hgf_B : ALTCAT_1.comp B o1 o2 o3 g f ∈ ALTCAT_1.homSet B.toAltGraph o1 o3 :=
    ALTCAT_1.comp_mem B ho1 ho2 ho3 hg hf (hTB o1 o2 o3 ho1 ho2 ho3
      (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)) (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg)))
  have hGf : morphMap G o1 o2 f ∈ ALTCAT_1.homSet A.toAltGraph a1 a2 :=
    morphMap_cov_mem hB hA G hcov_inv ho1 ho2 h12_ne hf
  have hGg : morphMap G o2 o3 g ∈ ALTCAT_1.homSet A.toAltGraph a2 a3 :=
    morphMap_cov_mem hB hA G hcov_inv ho2 ho3 h23_ne hg
  have hLHS_mem : morphMap G o1 o3 (ALTCAT_1.comp B o1 o2 o3 g f) ∈ ALTCAT_1.homSet A.toAltGraph a1 a3 :=
    morphMap_cov_mem hB hA G hcov_inv ho1 ho3 h13_ne hgf_B
  have hRHS_mem : ALTCAT_1.comp A a1 a2 a3 (morphMap G o2 o3 g) (morphMap G o1 o2 f) ∈ ALTCAT_1.homSet A.toAltGraph a1 a3 :=
    ALTCAT_1.comp_mem A ha1 ha2 ha3 hGg hGf h13_ne
  -- Apply injective MorphMap F a1 a3 to both sides!
  have hF_obj : ∀ o, o ∈ B.carrier → objMap F.toBimapStr (objMap G.toBimapStr o) = o := by
    intro o ho
    have hinv_oo : FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair o o) =
        TARSKI.pair (objMap G.toBimapStr o) (objMap G.toBimapStr o) :=
      th22 hB hA G.toBimapStr hcov_inv ho ho
    have hF_oo : FUNCT_1.apply F.ObjectMap (TARSKI.pair (objMap G.toBimapStr o) (objMap G.toBimapStr o)) =
        TARSKI.pair o o := by
      rw [← hinv_oo]
      exact (FUNCT_1.th35 (FUNCT_2.functionOf_isFunction F.objectMap_bif) hbij.1.1
        (hbij.2.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩)).1
    change XTUPLE_0.fst (FUNCT_1.apply F.ObjectMap (TARSKI.pair (objMap G.toBimapStr o) (objMap G.toBimapStr o))) = o
    rw [hF_oo]; exact XTUPLE_0.def1 rfl
  have hF_LHS : morphMap F a1 a3 (morphMap G o1 o3 (ALTCAT_1.comp B o1 o2 o3 g f)) =
      ALTCAT_1.comp B o1 o2 o3 g f :=
    th40 hA hB F href hcor hbij hcov ho1 ho3 hgf_B
  have hF_RHS : morphMap F a1 a3 (ALTCAT_1.comp A a1 a2 a3 (morphMap G o2 o3 g) (morphMap G o1 o2 f)) =
      ALTCAT_1.comp B o1 o2 o3 g f := by
    rw [(def23 hA hB F hcov hfeas).mp hcp a1 a2 a3 _ _ ha1 ha2 ha3 hGf hGg,
        hF_obj o1 ho1, hF_obj o2 ho2, hF_obj o3 ho3,
        th40 hA hB F href hcor hbij hcov ho1 ho2 hf,
        th40 hA hB F href hcor hbij hcov ho2 ho3 hg]
  have hF13_11 : FUNCT_1.isOneToOne (MorphMap F a1 a3) :=
    hbij.1.2 (TARSKI.pair a1 a3) (F.morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha1, ha3⟩)
  have hB13_ne : ALTCAT_1.homSet B.toAltGraph (objMap F.toBimapStr a1) (objMap F.toBimapStr a3) ≠ (∅ : TarskiSet.{u}) := by
    rw [hF_obj o1 ho1, hF_obj o3 ho3]; exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hgf_B)
  have hdom_F13 : RELAT_1.dom (MorphMap F a1 a3) = ALTCAT_1.homSet A.toAltGraph a1 a3 :=
    (MorphMap_cov_isFunctionOf hA hB F hcov ha1 ha3).2.1 hB13_ne
  exact hF13_11 _ _ (hdom_F13.symm ▸ hLHS_mem) (hdom_F13.symm ▸ hRHS_mem) (hF_LHS.trans hF_RHS.symm)

/-- `FUNCTOR0:43` (`Th43`) — if `F` is bijective feasible reflexive coreflexive Contravariant comp-reversing,
    then `F"` is comp-reversing. -/
theorem th43 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (F : FunctorStr A.toAltGraph B.toAltGraph)
    (hfeas : isFeasible F.toBimapStr) (href : isReflexive F.toBimapStr) (hcor : isCoreflexive F.toBimapStr)
    (hbij : isBijective F) (hcon : isContravariant F.toBimapStr) (hcr : isCompReversing F) :
    isCompReversing (invFunctor hA hB F hbij) := by
  have hcon_inv := th39 hA hB F hbij hcon
  have hfeas_inv := (th35 hA hB F hfeas hbij).2
  rw [def24 hB hA (invFunctor hA hB F hbij) hcon_inv hfeas_inv]
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  let G := invFunctor hA hB F hbij
  let a1 := objMap G.toBimapStr o1
  let a2 := objMap G.toBimapStr o2
  let a3 := objMap G.toBimapStr o3
  have ha1 : a1 ∈ A.carrier := objMap_mem hA G.toBimapStr ho1
  have ha2 : a2 ∈ A.carrier := objMap_mem hA G.toBimapStr ho2
  have ha3 : a3 ∈ A.carrier := objMap_mem hA G.toBimapStr ho3
  have h21_ne : ALTCAT_1.homSet A.toAltGraph a2 a1 ≠ (∅ : TarskiSet.{u}) :=
    (def19 hB hA G.toBimapStr hcon_inv).mp hfeas_inv o1 o2 ho1 ho2 (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf))
  have h32_ne : ALTCAT_1.homSet A.toAltGraph a3 a2 ≠ (∅ : TarskiSet.{u}) :=
    (def19 hB hA G.toBimapStr hcon_inv).mp hfeas_inv o2 o3 ho2 ho3 (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg))
  have h31_ne : ALTCAT_1.homSet A.toAltGraph a3 a1 ≠ (∅ : TarskiSet.{u}) :=
    hTA a3 a2 a1 ha3 ha2 ha1 h32_ne h21_ne
  have hgf_B : ALTCAT_1.comp B o1 o2 o3 g f ∈ ALTCAT_1.homSet B.toAltGraph o1 o3 :=
    ALTCAT_1.comp_mem B ho1 ho2 ho3 hg hf (hTB o1 o2 o3 ho1 ho2 ho3
      (fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)) (fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hg)))
  have hGf : morphMap G o1 o2 f ∈ ALTCAT_1.homSet A.toAltGraph a2 a1 :=
    morphMap_contra_mem hB hA G hcon_inv ho1 ho2 h21_ne hf
  have hGg : morphMap G o2 o3 g ∈ ALTCAT_1.homSet A.toAltGraph a3 a2 :=
    morphMap_contra_mem hB hA G hcon_inv ho2 ho3 h32_ne hg
  have hLHS_mem : morphMap G o1 o3 (ALTCAT_1.comp B o1 o2 o3 g f) ∈ ALTCAT_1.homSet A.toAltGraph a3 a1 :=
    morphMap_contra_mem hB hA G hcon_inv ho1 ho3 h31_ne hgf_B
  have hRHS_mem : ALTCAT_1.comp A a3 a2 a1 (morphMap G o1 o2 f) (morphMap G o2 o3 g) ∈ ALTCAT_1.homSet A.toAltGraph a3 a1 :=
    ALTCAT_1.comp_mem A ha3 ha2 ha1 hGf hGg h31_ne
  have hF_obj : ∀ o, o ∈ B.carrier → objMap F.toBimapStr (objMap G.toBimapStr o) = o := by
    intro o ho
    have hinv_oo : FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) (TARSKI.pair o o) =
        TARSKI.pair (objMap G.toBimapStr o) (objMap G.toBimapStr o) :=
      th23 hB hA G.toBimapStr hcon_inv ho ho
    have hF_oo : FUNCT_1.apply F.ObjectMap (TARSKI.pair (objMap G.toBimapStr o) (objMap G.toBimapStr o)) =
        TARSKI.pair o o := by
      rw [← hinv_oo]
      exact (FUNCT_1.th35 (FUNCT_2.functionOf_isFunction F.objectMap_bif) hbij.1.1
        (hbij.2.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho, ho⟩)).1
    change XTUPLE_0.fst (FUNCT_1.apply F.ObjectMap (TARSKI.pair (objMap G.toBimapStr o) (objMap G.toBimapStr o))) = o
    rw [hF_oo]; exact XTUPLE_0.def1 rfl
  have hF_LHS : morphMap F a3 a1 (morphMap G o1 o3 (ALTCAT_1.comp B o1 o2 o3 g f)) =
      ALTCAT_1.comp B o1 o2 o3 g f :=
    th41 hA hB F href hcor hbij hcon ho1 ho3 hgf_B
  have hF_RHS : morphMap F a3 a1 (ALTCAT_1.comp A a3 a2 a1 (morphMap G o1 o2 f) (morphMap G o2 o3 g)) =
      ALTCAT_1.comp B o1 o2 o3 g f := by
    rw [(def24 hA hB F hcon hfeas).mp hcr a3 a2 a1 _ _ ha3 ha2 ha1 hGg hGf,
        hF_obj o1 ho1, hF_obj o2 ho2, hF_obj o3 ho3,
        th41 hA hB F href hcor hbij hcon ho1 ho2 hf,
        th41 hA hB F href hcor hbij hcon ho2 ho3 hg]
  have hF31_11 : FUNCT_1.isOneToOne (MorphMap F a3 a1) :=
    hbij.1.2 (TARSKI.pair a3 a1) (F.morphMap_untrans.1.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha3, ha1⟩)
  have hB13_ne : ALTCAT_1.homSet B.toAltGraph (objMap F.toBimapStr a1) (objMap F.toBimapStr a3) ≠ (∅ : TarskiSet.{u}) := by
    rw [hF_obj o1 ho1, hF_obj o3 ho3]; exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hgf_B)
  have hdom_F31 : RELAT_1.dom (MorphMap F a3 a1) = ALTCAT_1.homSet A.toAltGraph a3 a1 :=
    (MorphMap_contra_isFunctionOf hA hB F hcon ha3 ha1).2.1 hB13_ne
  exact hF31_11 _ _ (hdom_F31.symm ▸ hLHS_mem) (hdom_F31.symm ▸ hRHS_mem) (hF_LHS.trans hF_RHS.symm)

/-- Cluster registration: Covariant `BimapStr` is reflexive (for non-empty `C2`). -/
theorem Covariant_isReflexive {C1 C2 : ALTCAT_1.AltGraph.{u}} (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (M : BimapStr C1 C2) (hcov : isCovariant M) : isReflexive M := by
  rcases hcov with ⟨g, hg, hMom⟩
  unfold isReflexive; rw [hMom]; exact th14 hC2 hg

/-- Cluster registration: Contravariant `BimapStr` is reflexive (for non-empty `C2`). -/
theorem Contravariant_isReflexive {C1 C2 : ALTCAT_1.AltGraph.{u}} (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (M : BimapStr C1 C2) (hcon : isContravariant M) : isReflexive M := by
  rcases hcon with ⟨g, hg, hMom⟩
  unfold isReflexive; rw [hMom, ← th3 C1.carrier (FUNCT_3.productFunc_isFunction g g)]
  exact th14 hC2 hg

/-- `FUNCTOR0:44` (`Th44`) — Covariant onto `BimapStr` is coreflexive. -/
theorem th44 {C1 C2 : ALTCAT_1.AltGraph.{u}} (M : BimapStr C1 C2)
    (hcov : isCovariant M) (honto : isOnto M) : isCoreflexive M := by
  rcases hcov with ⟨g, hg, hMom⟩
  have hg_onto : RELAT_1.rng g = C2.carrier := (th4 hg).mpr (hMom ▸ honto)
  unfold isCoreflexive; rw [hMom]; exact th11 hg hg_onto

/-- `FUNCTOR0:45` (`Th45`) — Contravariant onto `BimapStr` is coreflexive. -/
theorem th45 {C1 C2 : ALTCAT_1.AltGraph.{u}} (M : BimapStr C1 C2)
    (hcon : isContravariant M) (honto : isOnto M) : isCoreflexive M := by
  rcases hcon with ⟨g, hg, hMom⟩
  have hgg_onto : RELAT_1.rng (FUNCT_3.productFunc g g) = ZFMISC_1.product C2.carrier C2.carrier :=
    th13 (productFunc_isFunctionOf hg hg) (hMom ▸ honto)
  have hg_onto : RELAT_1.rng g = C2.carrier := (th4 hg).mpr hgg_onto
  unfold isCoreflexive; rw [hMom, ← th3 C1.carrier (FUNCT_3.productFunc_isFunction g g)]
  exact th11 hg hg_onto

/-- Cluster registrations: covariant / contravariant `Functor` is reflexive. -/
theorem covariant_isReflexive {C1 C2 : ALTCAT_1.AltCatStr.{u}} (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) (hcov : isCovariantFunctor F) :
    isReflexive F.toBimapStr :=
  Covariant_isReflexive hC2 F.toBimapStr hcov.1

theorem contravariant_isReflexive {C1 C2 : ALTCAT_1.AltCatStr.{u}} (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FunctorStr C1.toAltGraph C2.toAltGraph) (hcon : isContravariantFunctor F) :
    isReflexive F.toBimapStr :=
  Contravariant_isReflexive hC2 F.toBimapStr hcon.1

/-- `FUNCTOR0:46` (`Th46`) — covariant onto `Functor` is coreflexive. -/
theorem th46 {C1 C2 : ALTCAT_1.AltCatStr.{u}} (F : FunctorStr C1.toAltGraph C2.toAltGraph)
    (hcov : isCovariantFunctor F) (honto : isOnto F.toBimapStr) : isCoreflexive F.toBimapStr :=
  th44 F.toBimapStr hcov.1 honto

/-- `FUNCTOR0:47` (`Th47`) — contravariant onto `Functor` is coreflexive. -/
theorem th47 {C1 C2 : ALTCAT_1.AltCatStr.{u}} (F : FunctorStr C1.toAltGraph C2.toAltGraph)
    (hcon : isContravariantFunctor F) (honto : isOnto F.toBimapStr) : isCoreflexive F.toBimapStr :=
  th45 F.toBimapStr hcon.1 honto

/-- `FUNCTOR0:48` (`Th48`) — the inverse of a bijective covariant functor is a bijective covariant functor. -/
theorem th48 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    (F : FunctorStr A.toAltGraph B.toAltGraph)
    (hF : isFunctor F) (hcov : isCovariantFunctor F) (hbij : isBijective F) :
    let G := invFunctor hA hB F hbij
    isFunctor G ∧ isBijective G ∧ isCovariantFunctor G := by
  have href := covariant_isReflexive hB F hcov
  have hcor := th46 F hcov hbij.2.2
  have h35 := th35 hA hB F hF.1 hbij
  have h37 := th37 hA hB hUA hUB F href hcor hF.2.1 hbij
  have h38 := th38 hA hB F hbij hcov.1
  have h42 := th42 hA hB hTA hTB F hF.1 href hcor hbij hcov.1 hcov.2
  exact ⟨⟨h35.2, h37, Or.inl ⟨h38, h42⟩⟩, h35.1, ⟨h38, h42⟩⟩

/-- `FUNCTOR0:49` (`Th49`) — the inverse of a bijective contravariant functor is a bijective contravariant functor. -/
theorem th49 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    (F : FunctorStr A.toAltGraph B.toAltGraph)
    (hF : isFunctor F) (hcon : isContravariantFunctor F) (hbij : isBijective F) :
    let G := invFunctor hA hB F hbij
    isFunctor G ∧ isBijective G ∧ isContravariantFunctor G := by
  have href := contravariant_isReflexive hB F hcon
  have hcor := th47 F hcon hbij.2.2
  have h35 := th35 hA hB F hF.1 hbij
  have h37 := th37 hA hB hUA hUB F href hcor hF.2.1 hbij
  have h39 := th39 hA hB F hbij hcon.1
  have h43 := th43 hA hB hTA hTB F hF.1 href hcor hbij hcon.1 hcon.2
  exact ⟨⟨h35.2, h37, Or.inr ⟨h39, h43⟩⟩, h35.1, ⟨h39, h43⟩⟩

/-- `FUNCTOR0:def 39` — `A, B are_isomorphic`: there exists a bijective covariant functor `A → B`. -/
def areIsomorphic (A B : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ∃ F : FunctorStr A.toAltGraph B.toAltGraph,
    isFunctor F ∧ isBijective F ∧ isCovariantFunctor F

/-- Reflexivity of `areIsomorphic`. -/
theorem areIsomorphic_refl {A : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph)
    (hUA : ALTCAT_1.isWithUnits A) :
    areIsomorphic A A := by
  have h2 := idFunctor_idPreserving_compPreserving hA hTA hUA
  have h3 := idFunctor_isBijective A.toAltGraph
  exact ⟨idFunctor A.toAltGraph, h2.2.2.1, h3, h2.2.2.2⟩

/-- Symmetry of `areIsomorphic`. -/
theorem areIsomorphic_symm {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    (h : areIsomorphic A B) : areIsomorphic B A := by
  rcases h with ⟨F, hF, hbij, hcov⟩
  exact ⟨invFunctor hA hB F hbij, th48 hA hB hTA hTB hUA hUB F hF hcov hbij⟩

/-- `FUNCTOR0:def 40` — `A, B are_anti-isomorphic`: there exists a bijective contravariant functor `A → B`. -/
def areAntiIsomorphic (A B : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ∃ F : FunctorStr A.toAltGraph B.toAltGraph,
    isFunctor F ∧ isBijective F ∧ isContravariantFunctor F

/-- Symmetry of `areAntiIsomorphic`. -/
theorem areAntiIsomorphic_symm {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    (h : areAntiIsomorphic A B) : areAntiIsomorphic B A := by
  rcases h with ⟨F, hF, hbij, hcon⟩
  exact ⟨invFunctor hA hB F hbij, th49 hA hB hTA hTB hUA hUB F hF hcon hbij⟩

end FUNCTOR0
