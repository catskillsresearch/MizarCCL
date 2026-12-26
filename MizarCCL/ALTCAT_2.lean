/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/altcat_2.miz`.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.BINOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.PZFMISC1
public import MizarCCL.CAT_1
public import MizarCCL.ALTCAT_1
public import MizarCCL.AXIOMS

/-!
# Subcategories and Products of Categories

1–1 Lean 4 translation of Mizar article `ALTCAT_2`
(`vendor/mml/altcat_2.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 318 in `mizarccl_translation_order.yaml`).
-/

@[expose] public section

universe u

namespace ALTCAT_2

attribute [local instance] Classical.propDecidable

open TarskiSet

private theorem mem_empty_false {x : TarskiSet.{u}} (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem mem_singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem mem_inter_iff {x A B : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem inter_self_eq (A : TarskiSet.{u}) : A ∩ A = A :=
  subset_antisymm (fun _ h => (mem_inter_iff.mp h).1) (fun _ h => mem_inter_iff.mpr ⟨h, h⟩)

private theorem productFunc_apply {f g x y : TarskiSet.{u}}
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ RELAT_1.dom g) :
    FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x y) =
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g y) :=
  FUNCT_3.def8 hx hy

-- ============================================================================
-- Preliminaries
-- ============================================================================

/-- `ALTCAT_2:1` — `[:X1 --> a1, X2 --> a2:] = [:X1, X2:] --> [a1, a2]`. -/
theorem th1 (X1 X2 a1 a2 : TarskiSet.{u}) :
    FUNCT_3.productFunc (FUNCOP_1.mapsTo X1 a1) (FUNCOP_1.mapsTo X2 a2) =
      FUNCOP_1.mapsTo (ZFMISC_1.product X1 X2) (TARSKI.pair a1 a2) := by
  have hd1 : RELAT_1.dom (FUNCOP_1.mapsTo X1 a1) = X1 := (FUNCOP_1.th13 X1 a1).1
  have hd2 : RELAT_1.dom (FUNCOP_1.mapsTo X2 a2) = X2 := (FUNCOP_1.th13 X2 a2).1
  have hdomL : RELAT_1.dom (FUNCT_3.productFunc (FUNCOP_1.mapsTo X1 a1) (FUNCOP_1.mapsTo X2 a2)) =
      ZFMISC_1.product X1 X2 := by
    rw [FUNCT_3.productFunc_dom, hd1, hd2]
  have hdomR : RELAT_1.dom (FUNCOP_1.mapsTo (ZFMISC_1.product X1 X2) (TARSKI.pair a1 a2)) =
      ZFMISC_1.product X1 X2 := (FUNCOP_1.th13 (ZFMISC_1.product X1 X2) (TARSKI.pair a1 a2)).1
  refine FUNCT_1.th2
    (FUNCT_3.productFunc_isFunction (FUNCOP_1.mapsTo X1 a1) (FUNCOP_1.mapsTo X2 a2))
    (FUNCOP_1.mapsTo_isFunction (ZFMISC_1.product X1 X2) (TARSKI.pair a1 a2))
    (hdomL.trans hdomR.symm) fun z hz => ?_
  have hzP : z ∈ ZFMISC_1.product X1 X2 := hdomL ▸ hz
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X1 X2 z).mp hzP
  rw [productFunc_apply (hd1.symm ▸ hx) (hd2.symm ▸ hy),
      FUNCOP_1.th7 hx, FUNCOP_1.th7 hy, FUNCOP_1.th7 hzP]

/-- Cluster registration: `[[0]]I` (`msEmpty I`) is `Function-yielding`. -/
theorem msEmpty_isFunctionYielding (I : TarskiSet.{u}) :
    FUNCOP_1.isFunctionYielding (PBOOLE.msEmpty I) := by
  intro x hx
  have hxI : x ∈ I := (PBOOLE.msEmpty_isManySortedSet I).2 ▸ hx
  rw [PBOOLE.msEmpty, FUNCOP_1.th7 hxI]
  exact FUNCT_1.empty_isFunction

/-- `ALTCAT_2:2` — `~(g * f) = g * ~f`. -/
theorem th2 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    FUNCT_4.swapDom (RELAT_1.comp f g) = RELAT_1.comp (FUNCT_4.swapDom f) g := by
  have hsw_fun : FUNCT_1.isFunction (FUNCT_4.swapDom f) := FUNCT_4.swapDom_isFunction f
  have hdomL_iff : ∀ x, x ∈ RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp f g)) ↔
      x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_4.swapDom f) g) := by
    intro x
    rw [(FUNCT_4.def2 (RELAT_1.comp f g)).1 x, FUNCT_1.th11 hsw_fun.2]
    constructor
    · rintro ⟨y, z, rfl, hyz⟩
      have ⟨hyzf, hfyz⟩ := (FUNCT_1.th11 hf.2).mp hyz
      have hzy : TARSKI.pair z y ∈ RELAT_1.dom (FUNCT_4.swapDom f) :=
        (FUNCT_4.th42 f y z).mp hyzf
      refine ⟨hzy, ?_⟩
      rwa [FUNCT_4.th43 hzy]
    · rintro ⟨hxd, hxg⟩
      obtain ⟨y, z, rfl, hyzf⟩ := ((FUNCT_4.def2 f).1 x).mp hxd
      refine ⟨y, z, rfl, (FUNCT_1.th11 hf.2).mpr ⟨hyzf, ?_⟩⟩
      rwa [← FUNCT_4.th43 hxd]
  have hdom_eq : RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp f g)) =
      RELAT_1.dom (RELAT_1.comp (FUNCT_4.swapDom f) g) :=
    subset_antisymm (fun x hx => (hdomL_iff x).mp hx) (fun x hx => (hdomL_iff x).mpr hx)
  refine FUNCT_1.th2 (FUNCT_4.swapDom_isFunction _) (FUNCT_1.comp_isFunction hsw_fun hg) hdom_eq fun x hx => ?_
  obtain ⟨y, z, rfl, hyz⟩ := ((FUNCT_4.def2 (RELAT_1.comp f g)).1 x).mp hx
  have ⟨hyzf, _⟩ := (FUNCT_1.th11 hf.2).mp hyz
  have hzy : TARSKI.pair z y ∈ RELAT_1.dom (FUNCT_4.swapDom f) := (FUNCT_4.th42 f y z).mp hyzf
  rw [FUNCT_4.th43 hx, FUNCT_1.th13 hsw_fun.2 hg.2 hzy, FUNCT_4.th43 hzy, FUNCT_1.th13 hf.2 hg.2 hyzf]

/-- `ALTCAT_2:3` — `~(f * [:g, h:]) = ~f * [:h, g:]`. -/
theorem th3 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (_hg : FUNCT_1.isFunction g) (_hh : FUNCT_1.isFunction h) :
    FUNCT_4.swapDom (RELAT_1.comp (FUNCT_3.productFunc g h) f) =
      RELAT_1.comp (FUNCT_3.productFunc h g) (FUNCT_4.swapDom f) := by
  have hgh : FUNCT_1.isFunction (FUNCT_3.productFunc g h) := FUNCT_3.productFunc_isFunction g h
  have hhg : FUNCT_1.isFunction (FUNCT_3.productFunc h g) := FUNCT_3.productFunc_isFunction h g
  have hswf : FUNCT_1.isFunction (FUNCT_4.swapDom f) := FUNCT_4.swapDom_isFunction f
  have hdom_iff : ∀ x, x ∈ RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp (FUNCT_3.productFunc g h) f)) ↔
      x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc h g) (FUNCT_4.swapDom f)) := by
    intro x
    rw [(FUNCT_4.def2 _).1 x, FUNCT_1.th11 hhg.2]
    constructor
    · rintro ⟨y, z, rfl, hyz⟩
      have ⟨hyzgh, hghf⟩ := (FUNCT_1.th11 hgh.2).mp hyz
      rw [FUNCT_3.productFunc_dom] at hyzgh
      have ⟨hyg, hzh⟩ := ZFMISC_1.th87.mp hyzgh
      have hzyhg : TARSKI.pair z y ∈ RELAT_1.dom (FUNCT_3.productFunc h g) := by
        rw [FUNCT_3.productFunc_dom]; exact ZFMISC_1.th87.mpr ⟨hzh, hyg⟩
      rw [productFunc_apply hyg hzh] at hghf
      refine ⟨hzyhg, ?_⟩
      rw [productFunc_apply hzh hyg]
      exact (FUNCT_4.th42 f (FUNCT_1.apply g y) (FUNCT_1.apply h z)).mp hghf
    · rintro ⟨hxhg, hxf⟩
      rw [FUNCT_3.productFunc_dom] at hxhg
      obtain ⟨z, y, hzh, hyg, rfl⟩ := (ZFMISC_1.def2 _ _ x).mp hxhg
      rw [productFunc_apply hzh hyg] at hxf
      have hghf : TARSKI.pair (FUNCT_1.apply g y) (FUNCT_1.apply h z) ∈ RELAT_1.dom f :=
        (FUNCT_4.th42 f (FUNCT_1.apply g y) (FUNCT_1.apply h z)).mpr hxf
      have hyzgh : TARSKI.pair y z ∈ RELAT_1.dom (FUNCT_3.productFunc g h) := by
        rw [FUNCT_3.productFunc_dom]; exact ZFMISC_1.th87.mpr ⟨hyg, hzh⟩
      refine ⟨y, z, rfl, (FUNCT_1.th11 hgh.2).mpr ⟨hyzgh, ?_⟩⟩
      rwa [productFunc_apply hyg hzh]
  have hdom_eq : RELAT_1.dom (FUNCT_4.swapDom (RELAT_1.comp (FUNCT_3.productFunc g h) f)) =
      RELAT_1.dom (RELAT_1.comp (FUNCT_3.productFunc h g) (FUNCT_4.swapDom f)) :=
    subset_antisymm (fun x hx => (hdom_iff x).mp hx) (fun x hx => (hdom_iff x).mpr hx)
  refine FUNCT_1.th2 (FUNCT_4.swapDom_isFunction _) (FUNCT_1.comp_isFunction hhg hswf) hdom_eq fun x hx => ?_
  obtain ⟨y, z, rfl, hyz⟩ := ((FUNCT_4.def2 _).1 x).mp hx
  have ⟨hyzgh, hghf⟩ := (FUNCT_1.th11 hgh.2).mp hyz
  have ⟨hyg, hzh⟩ := ZFMISC_1.th87.mp (FUNCT_3.productFunc_dom g h ▸ hyzgh)
  have hzyhg : TARSKI.pair z y ∈ RELAT_1.dom (FUNCT_3.productFunc h g) := by
    rw [FUNCT_3.productFunc_dom]; exact ZFMISC_1.th87.mpr ⟨hzh, hyg⟩
  rw [productFunc_apply hyg hzh] at hghf
  have hsw_in : TARSKI.pair (FUNCT_1.apply h z) (FUNCT_1.apply g y) ∈ RELAT_1.dom (FUNCT_4.swapDom f) :=
    (FUNCT_4.th42 f _ _).mp hghf
  rw [FUNCT_4.th43 hx, FUNCT_1.th13 hgh.2 hf.2 hyzgh, productFunc_apply hyg hzh,
      FUNCT_1.th13 hhg.2 hswf.2 hzyhg, productFunc_apply hzh hyg, FUNCT_4.th43 hsw_in]

/-- Cluster registration: `~f` is `Function-yielding` when `f` is `Function-yielding`. -/
theorem swapDom_isFunctionYielding {f : TarskiSet.{u}} (hf : FUNCOP_1.isFunctionYielding f) :
    FUNCOP_1.isFunctionYielding (FUNCT_4.swapDom f) := by
  intro x hx
  obtain ⟨z, y, rfl, hzy⟩ := ((FUNCT_4.def2 f).1 x).mp hx
  rw [FUNCT_4.th43 hx]
  exact hf (TARSKI.pair z y) hzy

/-- `ALTCAT_2:4` — if `A is_transformable_to B`, `F : A → B`, `G : B → C`, then `G ** F : A → C`. -/
theorem th4 {I A B C F G : TarskiSet.{u}}
    (htr : PZFMISC1.is_transformable_to I A B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hG : PBOOLE.isManySortedFunctionOf I B C G) :
    PBOOLE.isManySortedFunctionOf I A C (PBOOLE.msComp G F) := by
  have hdom : RELAT_1.dom (PBOOLE.msComp G F) = I := by
    rw [(PBOOLE.def19 G F).1, hF.1.2, hG.1.2, inter_self_eq]
  refine ⟨⟨PBOOLE.msComp_isFunction G F, hdom⟩, fun i hi => ?_⟩
  rw [(PBOOLE.def19 G F).2 i (hdom.symm ▸ hi)]
  have hFi := hF.2 i hi
  have hGi := hG.2 i hi
  refine ⟨⟨FUNCT_1.comp_isFunction hFi.1.1 hGi.1.1, fun z hz => ?_⟩,
    FUNCT_2.th13 hFi.1.2 hFi.2 hGi.1.2 hGi.2 (fun hB0 => Or.inr (htr i hi hB0))⟩
  obtain ⟨x, y, rfl⟩ := (FUNCT_1.comp_isFunction hFi.1.1 hGi.1.1).1 z hz
  obtain ⟨w, hxw, hwy⟩ := (RELAT_1.def8 _ _ x y).mp hz
  exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hFi.1.2 _ hxw)).1, (ZFMISC_1.th87.mp (hGi.1.2 _ hwy)).2⟩

/-- Cluster registration: `~A` is a `ManySortedSet of [:I, I:]` when `A` is a `ManySortedSet of [:I, I:]`. -/
theorem swapDom_isManySortedSet {I A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet (ZFMISC_1.product I I) A) :
    PBOOLE.isManySortedSet (ZFMISC_1.product I I) (FUNCT_4.swapDom A) := by
  refine ⟨FUNCT_4.swapDom_isFunction A, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, z, rfl, hyz⟩ := ((FUNCT_4.def2 A).1 x).mp hx
    have ⟨hy, hz⟩ := ZFMISC_1.th87.mp (hA.2 ▸ hyz)
    exact ZFMISC_1.th87.mpr ⟨hz, hy⟩
  · intro x hx
    obtain ⟨z, y, hz, hy, rfl⟩ := (ZFMISC_1.def2 I I x).mp hx
    exact (FUNCT_4.th42 A y z).mp (hA.2.symm ▸ ZFMISC_1.th87.mpr ⟨hy, hz⟩)

/-- `ALTCAT_2:5` — `G * f` is a `ManySortedFunction of B * f, C * f`. -/
theorem th5 {I1 I2 f B C G : TarskiSet.{u}} (hI2 : I2 ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f I1 I2)
    (hB : PBOOLE.isManySortedSet I2 B) (hC : PBOOLE.isManySortedSet I2 C)
    (hG : PBOOLE.isManySortedFunctionOf I2 B C G) :
    PBOOLE.isManySortedFunctionOf I1 (RELAT_1.comp f B) (RELAT_1.comp f C) (RELAT_1.comp f G) := by
  have hffun : FUNCT_1.isFunction f := FUNCT_2.functionOf_isFunction hf
  have hfdom : RELAT_1.dom f = I1 := ((FUNCT_2.def1 _ _ _).mp hf.2).1 hI2
  have hfrng : RELAT_1.rng f ⊆ I2 := fun y hy => by
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff f y).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2
  have hGdom : RELAT_1.dom (RELAT_1.comp f G) = I1 := by
    rw [RELAT_1.th27 (hG.1.2.symm ▸ hfrng), hfdom]
  refine ⟨⟨FUNCT_1.comp_isFunction hffun hG.1.1, hGdom⟩, fun i hi => ?_⟩
  have hfi : FUNCT_1.apply f i ∈ I2 := FUNCT_2.th5 hf hI2 hi
  rw [FUNCT_1.th13 hffun.2 hG.1.1.2 (hfdom.symm ▸ hi),
      FUNCT_1.th13 hffun.2 hB.1.2 (hfdom.symm ▸ hi),
      FUNCT_1.th13 hffun.2 hC.1.2 (hfdom.symm ▸ hi)]
  exact hG.2 (FUNCT_1.apply f i) hfi

/-- Redefinition coherence: `~F` is a `ManySortedFunction of ~A, ~B`. -/
theorem swapDom_isManySortedFunctionOf {I A B F : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet (ZFMISC_1.product I I) A)
    (hB : PBOOLE.isManySortedSet (ZFMISC_1.product I I) B)
    (hF : PBOOLE.isManySortedFunctionOf (ZFMISC_1.product I I) A B F) :
    PBOOLE.isManySortedFunctionOf (ZFMISC_1.product I I) (FUNCT_4.swapDom A) (FUNCT_4.swapDom B) (FUNCT_4.swapDom F) := by
  refine ⟨swapDom_isManySortedSet hF.1, fun ii hii => ?_⟩
  obtain ⟨i1, i2, hi1, hi2, rfl⟩ := (ZFMISC_1.def2 I I ii).mp hii
  have h21 : TARSKI.pair i2 i1 ∈ ZFMISC_1.product I I := ZFMISC_1.th87.mpr ⟨hi2, hi1⟩
  have hF12 : TARSKI.pair i1 i2 ∈ RELAT_1.dom (FUNCT_4.swapDom F) :=
    (FUNCT_4.th42 F i2 i1).mp (hF.1.2.symm ▸ h21)
  have hA12 : TARSKI.pair i1 i2 ∈ RELAT_1.dom (FUNCT_4.swapDom A) :=
    (FUNCT_4.th42 A i2 i1).mp (hA.2.symm ▸ h21)
  have hB12 : TARSKI.pair i1 i2 ∈ RELAT_1.dom (FUNCT_4.swapDom B) :=
    (FUNCT_4.th42 B i2 i1).mp (hB.2.symm ▸ h21)
  rw [FUNCT_4.th43 hF12, FUNCT_4.th43 hA12, FUNCT_4.th43 hB12]
  exact hF.2 (TARSKI.pair i2 i1) h21

/-- `ALTCAT_2:6` — `(~M).(o2, o1) = M.(o1, o2)`. -/
theorem th6 {I1 I2 M o1 o2 : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet (ZFMISC_1.product I1 I2) M)
    (ho1 : o1 ∈ I1) (ho2 : o2 ∈ I2) :
    FUNCT_1.apply (FUNCT_4.swapDom M) (TARSKI.pair o2 o1) = FUNCT_1.apply M (TARSKI.pair o1 o2) := by
  have h12 : TARSKI.pair o1 o2 ∈ RELAT_1.dom M := hM.2.symm ▸ ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  exact FUNCT_4.th43 ((FUNCT_4.th42 M o1 o2).mp h12)

/-- Cluster registration: `g ** f` is a `ManySortedSet of I1` when `f, g` are `ManySortedSet of I1`. -/
theorem msComp_isManySortedSet {I1 f g : TarskiSet.{u}}
    (hf : PBOOLE.isManySortedSet I1 f) (hg : PBOOLE.isManySortedSet I1 g) :
    PBOOLE.isManySortedSet I1 (PBOOLE.msComp g f) := by
  refine ⟨PBOOLE.msComp_isFunction g f, ?_⟩
  rw [(PBOOLE.def19 g f).1, hf.2, hg.2, inter_self_eq]

-- ============================================================================
-- An auxiliary notion: `f cc= g`
-- ============================================================================

/-- `ALTCAT_2:def 1` — `f cc= g`: `dom f ⊆ dom g ∧ ∀ i ∈ dom f, f.i ⊆ g.i`. -/
def ccSub (f g : TarskiSet.{u}) : Prop :=
  RELAT_1.dom f ⊆ RELAT_1.dom g ∧ ∀ i, i ∈ RELAT_1.dom f → FUNCT_1.apply f i ⊆ FUNCT_1.apply g i

theorem ccSub_refl (f : TarskiSet.{u}) : ccSub f f :=
  ⟨fun _ h => h, fun _ _ _ h => h⟩

/-- `ALTCAT_2:def 2` — compatibility for many-sorted sets `A : I`, `B : J`. -/
theorem def2 {I J A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet J B) :
    ccSub A B ↔ I ⊆ J ∧ ∀ i, i ∈ I → FUNCT_1.apply A i ⊆ FUNCT_1.apply B i := by
  unfold ccSub
  rw [hA.2, hB.2]

/-- `ALTCAT_2:7` — antisymmetry of `cc=` on many-sorted sets. -/
theorem th7 {I J A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet J B)
    (h1 : ccSub A B) (h2 : ccSub B A) : A = B := by
  have hIJ : I = J := subset_antisymm ((def2 hA hB).mp h1).1 ((def2 hB hA).mp h2).1
  refine FUNCT_1.th2 hA.1 hB.1 (hA.2.trans (hIJ.trans hB.2.symm)) fun i hi => ?_
  have hiI : i ∈ I := hA.2 ▸ hi
  exact subset_antisymm (((def2 hA hB).mp h1).2 i hiI) (((def2 hB hA).mp h2).2 i (hIJ ▸ hiI))

/-- `ALTCAT_2:8` — transitivity of `cc=` on many-sorted sets. -/
theorem th8 {I J K A B C : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet J B) (hC : PBOOLE.isManySortedSet K C)
    (h1 : ccSub A B) (h2 : ccSub B C) : ccSub A C := by
  rw [def2 hA hC]
  have ⟨hIJ, hAB⟩ := (def2 hA hB).mp h1
  have ⟨hJK, hBC⟩ := (def2 hB hC).mp h2
  exact ⟨fun x hx => hJK x (hIJ x hx), fun i hi x hx => hBC i (hIJ i hi) x (hAB i hi x hx)⟩

/-- `ALTCAT_2:9` — on the same index set `I`, `A cc= B ↔ A c= B` (`PBOOLE.msSub I A B`). -/
theorem th9 {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B) :
    ccSub A B ↔ PBOOLE.msSub I A B := by
  rw [def2 hA hB, PBOOLE.def2]
  exact ⟨fun h => h.2, fun h => ⟨fun _ hx => hx, h⟩⟩

-- ============================================================================
-- A bit of lambda calculus
-- ============================================================================

/-- `ALTCAT_2:sch OnSingletons` — `{[o, F o] : o ∈ X, P o}` is a function. -/
theorem sch_OnSingletons {X f : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (hf : ∀ z, z ∈ f ↔ ∃ o, o ∈ X ∧ z = TARSKI.pair o (F o) ∧ P o) :
    FUNCT_1.isFunction f := by
  refine ⟨fun z hz => ?_, fun x y1 y2 h1 h2 => ?_⟩
  · obtain ⟨o, _, rfl, _⟩ := (hf z).mp hz
    exact ⟨o, F o, rfl⟩
  · obtain ⟨o1, _, heq1, _⟩ := (hf _).mp h1
    obtain ⟨o2, _, heq2, _⟩ := (hf _).mp h2
    have ⟨hx1, hy1⟩ := XTUPLE_0.th1 heq1
    have ⟨hx2, hy2⟩ := XTUPLE_0.th1 heq2
    have ho : o1 = o2 := hx1.symm.trans hx2
    rw [hy1, hy2, ho]

/-- `ALTCAT_2:sch DomOnSingletons` — domain of `{[o, F o] : o ∈ X, P o}` is `{o ∈ X : P o}`. -/
theorem sch_DomOnSingletons {X f : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (hf : ∀ z, z ∈ f ↔ ∃ o, o ∈ X ∧ z = TARSKI.pair o (F o) ∧ P o) :
    RELAT_1.dom f = AXIOMS.sep X P := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp hx
    obtain ⟨o, ho, hpair, hP⟩ := (hf _).mp hy
    have hxo : x = o := (XTUPLE_0.th1 hpair).1
    exact (AXIOMS.sep_iff X P x).mpr ⟨hxo ▸ ho, hxo ▸ hP⟩
  · intro x hx
    have ⟨hxX, hPx⟩ := (AXIOMS.sep_iff X P x).mp hx
    exact (RELAT_1.dom_iff f x).mpr ⟨F x, (hf _).mpr ⟨x, hxX, rfl, hPx⟩⟩

/-- `ALTCAT_2:sch ValOnSingletons` — value of `{[o, F o] : o ∈ X, P o}` at `x ∈ X` with `P x` is `F x`. -/
theorem sch_ValOnSingletons {X f x : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (hf : ∀ z, z ∈ f ↔ ∃ o, o ∈ X ∧ z = TARSKI.pair o (F o) ∧ P o)
    (hx : x ∈ X) (hPx : P x) :
    FUNCT_1.apply f x = F x := by
  have hfun : FUNCT_1.isFunction f := sch_OnSingletons F P hf
  have hmem : TARSKI.pair x (F x) ∈ f := (hf _).mpr ⟨x, hx, rfl, hPx⟩
  exact ((FUNCT_1.th1 hfun.2).mp hmem).2.symm

-- ============================================================================
-- More on old categories
-- ============================================================================

/-- `ALTCAT_2:10` — `[:Hom(j, k), Hom(i, j):] ⊆ dom C.Comp`. -/
theorem th10 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {i j k : TarskiSet.{u}} :
    ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j) ⊆ RELAT_1.dom C.Comp := by
  intro e he
  obtain ⟨y, x, hy, hx, rfl⟩ := (ZFMISC_1.def2 _ _ e).mp he
  have hyC : y ∈ C.carrier' := ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hxC : x ∈ C.carrier' := ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hdomy : CAT_1.dom C y = j := ((CAT_1.th1 hyC).mp hy).1
  have hcodx : CAT_1.cod C x = j := ((CAT_1.th1 hxC).mp hx).2
  exact (CAT_1.th15 hC hxC hyC).mp (hdomy.trans hcodx.symm)

/-- `ALTCAT_2:11` — `C.Comp .: [:Hom(j, k), Hom(i, j):] ⊆ Hom(i, k)`. -/
theorem th11 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {i j k : TarskiSet.{u}} :
    RELAT_1.image C.Comp (ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j)) ⊆ CAT_1.Hom C i k := by
  intro e he
  obtain ⟨x, _, hxP, rfl⟩ := (FUNCT_1.def6 C.hComp.1.2).mp he
  obtain ⟨y, z, hy, hz, rfl⟩ := (ZFMISC_1.def2 _ _ x).mp hxP
  have hyC : y ∈ C.carrier' := ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hzC : z ∈ C.carrier' := ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hdomy : CAT_1.dom C y = j := ((CAT_1.th1 hyC).mp hy).1
  have hcodz : CAT_1.cod C z = j := ((CAT_1.th1 hzC).mp hz).2
  have hcomp : FUNCT_1.apply C.Comp (TARSKI.pair y z) = CAT_1.comp C y z :=
    (CAT_1.th16 (hdomy.trans hcodz.symm)).symm
  rw [hcomp]
  exact CAT_1.th23 hC hz hy

/-- `ALTCAT_2:def 3` — `the_hom_sets_of C`: many-sorted set on `C.carrier × C.carrier` mapping `[i, j]` to `Hom(i, j)`. -/
noncomputable def theHomSetsOf (C : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product C.carrier C.carrier)
    (fun z => CAT_1.Hom C (XTUPLE_0.fst z) (XTUPLE_0.snd z))

theorem theHomSetsOf_isManySortedSet (C : CAT_1.CatStr.{u}) :
    PBOOLE.isManySortedSet (ZFMISC_1.product C.carrier C.carrier) (theHomSetsOf C) :=
  PBOOLE.msLambda_isManySortedSet _ _

/-- `ALTCAT_2:def 3` characterization. -/
theorem def3 (C : CAT_1.CatStr.{u}) {i j : TarskiSet.{u}} (hi : i ∈ C.carrier) (hj : j ∈ C.carrier) :
    FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair i j) = CAT_1.Hom C i j := by
  unfold theHomSetsOf
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hi, hj⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `ALTCAT_2:12` — `id i ∈ (the_hom_sets_of C).(i, i)`. -/
theorem th12 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) {i : TarskiSet.{u}} (hi : i ∈ C.carrier) :
    CAT_1.idM C i ∈ FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair i i) := by
  rw [def3 C hi hi]
  exact CAT_1.th27 hC hi

/-- `ALTCAT_2:def 4` — `the_comps_of C`: binary composition `BinComp of the_hom_sets_of C`. -/
noncomputable def theCompsOf (C : CAT_1.CatStr.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product3 C.carrier C.carrier C.carrier) (fun z =>
    RELAT_1.restrict C.Comp
      (ZFMISC_1.product
        (FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair (XTUPLE_0.snd (XTUPLE_0.fst z)) (XTUPLE_0.snd z)))
        (FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst z)) (XTUPLE_0.snd (XTUPLE_0.fst z))))))

/-- `ALTCAT_2:def 4` characterization. -/
theorem def4 (C : CAT_1.CatStr.{u}) {i j k : TarskiSet.{u}}
    (hi : i ∈ C.carrier) (hj : j ∈ C.carrier) (hk : k ∈ C.carrier) :
    FUNCT_1.apply (theCompsOf C) (XTUPLE_0.triple i j k) =
      RELAT_1.restrict C.Comp
        (ZFMISC_1.product
          (FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair j k))
          (FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair i j))) := by
  unfold theCompsOf XTUPLE_0.triple
  have hmem : TARSKI.pair (TARSKI.pair i j) k ∈ ZFMISC_1.product3 C.carrier C.carrier C.carrier :=
    ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩
  rw [PBOOLE.msLambda_apply _ hmem, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem theCompsOf_isBinComp {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ALTCAT_1.isBinComp C.carrier (theHomSetsOf C) (theCompsOf C) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun z hz => ?_⟩
  obtain ⟨p, k, hp, hk, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
  obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
  change FUNCT_2.isFunctionOf (FUNCT_1.apply (theCompsOf C) (XTUPLE_0.triple i j k))
    (FUNCT_1.apply (ALTCAT_1.brace2 C.carrier (theHomSetsOf C) (theHomSetsOf C)) (XTUPLE_0.triple i j k))
    (FUNCT_1.apply (ALTCAT_1.brace1 C.carrier (theHomSetsOf C)) (XTUPLE_0.triple i j k))
  rw [def4 C hi hj hk, def3 C hj hk, def3 C hi hj,
      ALTCAT_1.brace2_spec.2 i j k hi hj hk, ALTCAT_1.brace1_spec.2 i j k hi hj hk,
      def3 C hj hk, def3 C hi hj, def3 C hi hk]
  have hdom : RELAT_1.dom (RELAT_1.restrict C.Comp (ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j))) =
      ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j) :=
    RELAT_1.th62 (th10 hC)
  have hrng : RELAT_1.rng (RELAT_1.restrict C.Comp (ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j))) ⊆
      CAT_1.Hom C i k := by
    rw [RELAT_1.th115]; exact th11 hC
  exact FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction C.hComp.1) hdom hrng

/-- `ALTCAT_2:13` — `(the_comps_of C).(i, j, k).(g, f) = g * f`. -/
theorem th13 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C)
    {i j k f g : TarskiSet.{u}} (hi : i ∈ C.carrier) (hj : j ∈ C.carrier) (hk : k ∈ C.carrier)
    (hf : f ∈ CAT_1.Hom C i j) (hg : g ∈ CAT_1.Hom C j k) :
    FUNCT_1.apply (FUNCT_1.apply (theCompsOf C) (XTUPLE_0.triple i j k)) (TARSKI.pair g f) =
      CAT_1.comp C g f := by
  rw [def4 C hi hj hk, def3 C hj hk, def3 C hi hj]
  have hgf : TARSKI.pair g f ∈ ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j) :=
    ZFMISC_1.th87.mpr ⟨hg, hf⟩
  have hdom : TARSKI.pair g f ∈ RELAT_1.dom (RELAT_1.restrict C.Comp
      (ZFMISC_1.product (CAT_1.Hom C j k) (CAT_1.Hom C i j))) := by
    rw [RELAT_1.th62 (th10 hC)]; exact hgf
  rw [FUNCT_1.th47 C.hComp.1.2 hdom]
  have hgC : g ∈ C.carrier' := ((AXIOMS.sep_iff _ _ _).mp hg).1
  have hfC : f ∈ C.carrier' := ((AXIOMS.sep_iff _ _ _).mp hf).1
  have hdomg : CAT_1.dom C g = j := ((CAT_1.th1 hgC).mp hg).1
  have hcodf : CAT_1.cod C f = j := ((CAT_1.th1 hfC).mp hf).2
  exact (CAT_1.th16 (hdomg.trans hcodf.symm)).symm

/-- `ALTCAT_2:14` — `the_comps_of C` is associative. -/
theorem th14 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ALTCAT_1.isAssociativeComp C.carrier (theHomSetsOf C) (theCompsOf C) := by
  intro i j k l hi hj hk hl f g h hf hg hh
  rw [def3 C hi hj] at hf
  rw [def3 C hj hk] at hg
  rw [def3 C hk hl] at hh
  have hgf : CAT_1.comp C g f ∈ CAT_1.Hom C i k := CAT_1.th23 hC hf hg
  have hhg : CAT_1.comp C h g ∈ CAT_1.Hom C j l := CAT_1.th23 hC hg hh
  rw [th13 hC hi hj hk hf hg, th13 hC hi hk hl hgf hh,
      th13 hC hj hk hl hg hh, th13 hC hi hj hl hf hhg]
  exact (CAT_1.th25 hC hf hg hh).symm

/-- `ALTCAT_2:15` — `the_comps_of C` has left and right units. -/
theorem th15 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ALTCAT_1.isWithLeftUnits C.carrier (theHomSetsOf C) (theCompsOf C) ∧
    ALTCAT_1.isWithRightUnits C.carrier (theHomSetsOf C) (theCompsOf C) := by
  constructor
  · intro i hi
    refine ⟨CAT_1.idM C i, th12 hC hi, fun j hj f hf => ?_⟩
    rw [def3 C hj hi] at hf
    rw [th13 hC hj hi hi hf (CAT_1.th27 hC hi)]
    exact CAT_1.th28 hC hi hf
  · intro j hj
    refine ⟨CAT_1.idM C j, th12 hC hj, fun i hi f hf => ?_⟩
    rw [def3 C hj hi] at hf
    rw [th13 hC hj hj hi (CAT_1.th27 hC hj) hf]
    exact CAT_1.th29 hC hj hf

-- ============================================================================
-- Transforming an old category into new one
-- ============================================================================

/-- `ALTCAT_2:def 5` — `Alter C`: alternative category structure built from a `CAT_1.CatStr` category `C`. -/
noncomputable def Alter (C : CAT_1.CatStr.{u}) (hC : CAT_1.isCategory C) : ALTCAT_1.AltCatStr.{u} where
  carrier := C.carrier
  Arrows := theHomSetsOf C
  arrows_mss := theHomSetsOf_isManySortedSet C
  Comp := theCompsOf C
  comp_bin := theCompsOf_isBinComp hC

/-- `ALTCAT_2:16` — `Alter C` is associative. -/
theorem th16 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ALTCAT_1.isAssociative (Alter C hC) :=
  th14 hC

/-- `ALTCAT_2:17` — `Alter C` is with_units. -/
theorem th17 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ALTCAT_1.isWithUnits (Alter C hC) :=
  th15 hC

/-- `ALTCAT_2:18` — `Alter C` is transitive. -/
theorem th18 {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) :
    ALTCAT_1.isTransitive (Alter C hC).toAltGraph := by
  intro o1 o2 o3 h1 h2 h3 h12 h23
  change FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair o1 o2) ≠ ∅ at h12
  change FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair o2 o3) ≠ ∅ at h23
  change FUNCT_1.apply (theHomSetsOf C) (TARSKI.pair o1 o3) ≠ ∅
  rw [def3 C h1 h2] at h12
  rw [def3 C h2 h3] at h23
  rw [def3 C h1 h3]
  exact CAT_1.th24 hC h12 h23

/-- Cluster registration: `Alter C` is a transitive, associative, with_units `AltCatStr` (an `AltCategory`). -/
theorem Alter_isAltCategory {C : CAT_1.CatStr.{u}} (hC : CAT_1.isCategory C) (hCne : C.carrier ≠ ∅) :
    ALTCAT_1.isAltCategory (Alter C hC) :=
  ⟨hCne, th18 hC, th16 hC, th17 hC⟩

-- ============================================================================
-- More on new categories
-- ============================================================================

/-- Cluster registration: existence of a non-empty strict `AltGraph`. -/
theorem exists_nonEmpty_AltGraph : ∃ G : ALTCAT_1.AltGraph.{u}, G.carrier ≠ ∅ := by
  obtain ⟨C, hCne⟩ := ALTCAT_1.altCatStr_exists
  exact ⟨C.toAltGraph, hCne⟩

/-- `ALTCAT_2:def 6` & `def 7` — `C is reflexive`: every hom-set `<^x, x^>` is non-empty. -/
def isReflexive (C : ALTCAT_1.AltGraph.{u}) : Prop :=
  ∀ x, x ∈ C.carrier → ALTCAT_1.homSet C x x ≠ ∅

/-- `ALTCAT_2:def 8` — redefinition of `associative` for transitive `AltCatStr`. -/
theorem isAssociative_iff {C : ALTCAT_1.AltCatStr.{u}} :
    ALTCAT_1.isAssociative C ↔
      ∀ o1 o2 o3 o4, o1 ∈ C.carrier → o2 ∈ C.carrier → o3 ∈ C.carrier → o4 ∈ C.carrier →
        ∀ f g h, f ∈ ALTCAT_1.homSet C.toAltGraph o1 o2 →
          g ∈ ALTCAT_1.homSet C.toAltGraph o2 o3 →
          h ∈ ALTCAT_1.homSet C.toAltGraph o3 o4 →
          ALTCAT_1.comp C o1 o2 o4 (ALTCAT_1.comp C o2 o3 o4 h g) f =
            ALTCAT_1.comp C o1 o3 o4 h (ALTCAT_1.comp C o1 o2 o3 g f) := by
  constructor
  · intro hassoc o1 o2 o3 o4 h1 h2 h3 h4 f g h hf hg hh
    exact (hassoc o1 o2 o3 o4 h1 h2 h3 h4 f g h hf hg hh).symm
  · intro h o1 o2 o3 o4 h1 h2 h3 h4 f g h' hf hg hh'
    exact (h o1 o2 o3 o4 h1 h2 h3 h4 f g h' hf hg hh').symm

/-- `ALTCAT_2:def 9` — redefinition of `with_units` for `AltCatStr`. -/
theorem isWithUnits_iff {C : ALTCAT_1.AltCatStr.{u}} :
    ALTCAT_1.isWithUnits C ↔
      ∀ o, o ∈ C.carrier →
        ∃ i, i ∈ ALTCAT_1.homSet C.toAltGraph o o ∧
          ∀ o', o' ∈ C.carrier →
            (∀ m', m' ∈ ALTCAT_1.homSet C.toAltGraph o' o → ALTCAT_1.comp C o' o o i m' = m') ∧
            (∀ m'', m'' ∈ ALTCAT_1.homSet C.toAltGraph o o' → ALTCAT_1.comp C o o o' m'' i = m'') := by
  constructor
  · intro hu o ho
    refine ⟨ALTCAT_1.idm C o, ALTCAT_1.th19 hu ho, fun o' ho' => ⟨fun m' hm' => ?_, fun m'' hm'' => ?_⟩⟩
    · exact ALTCAT_1.idm_left hu ho' ho (ALTCAT_1.mem_nonempty hm') hm'
    · exact (ALTCAT_1.idm_spec hu ho).2 o' ho' (ALTCAT_1.mem_nonempty hm'') m'' hm''
  · intro h
    constructor
    · intro i hi
      obtain ⟨e, he, hprop⟩ := h i hi
      exact ⟨e, he, fun j hj f hf => (hprop j hj).1 f hf⟩
    · intro i hi
      obtain ⟨e, he, hprop⟩ := h i hi
      exact ⟨e, he, fun j hj f hf => (hprop j hj).2 f hf⟩

/-- Cluster registration: `with_units` implies `reflexive`. -/
theorem withUnits_isReflexive {C : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C) :
    isReflexive C.toAltGraph :=
  fun _ ho => ALTCAT_1.th18 hu ho

/-- Cluster registration: existence of a non-empty reflexive `AltGraph` and `AltCatStr`. -/
theorem exists_nonEmpty_reflexive_AltCatStr :
    ∃ C : ALTCAT_1.AltCatStr.{u}, C.carrier ≠ ∅ ∧ isReflexive C.toAltGraph := by
  obtain ⟨C, hC⟩ := ALTCAT_1.category_exists
  exact ⟨C, hC.1, withUnits_isReflexive hC.2.2.2⟩

-- ============================================================================
-- The empty category
-- ============================================================================

/-- `ALTCAT_2:lm 1` — any two `AltCatStr` with empty carrier are equal. -/
theorem lm1 {E1 E2 : ALTCAT_1.AltCatStr.{u}} (h1 : E1.carrier = ∅) (h2 : E2.carrier = ∅) :
    E1 = E2 := by
  have hprod0 : ZFMISC_1.product (∅ : TarskiSet.{u}) ∅ = ∅ :=
    subset_antisymm (fun z hz => by obtain ⟨x, _, hx, _, _⟩ := (ZFMISC_1.def2 _ _ z).mp hz; exact False.elim (mem_empty_false hx))
      (fun _ h => False.elim (mem_empty_false h))
  have hprod30 : ZFMISC_1.product3 (∅ : TarskiSet.{u}) ∅ ∅ = ∅ :=
    subset_antisymm (fun z hz => by obtain ⟨_, y, _, hy, _⟩ := (ZFMISC_1.def2 _ _ z).mp hz; exact False.elim (mem_empty_false hy))
      (fun _ h => False.elim (mem_empty_false h))
  have hA1 : E1.Arrows = ∅ := RELAT_1.th41 E1.arrows_mss.1.1 (Or.inl (E1.arrows_mss.2.trans (h1 ▸ hprod0)))
  have hA2 : E2.Arrows = ∅ := RELAT_1.th41 E2.arrows_mss.1.1 (Or.inl (E2.arrows_mss.2.trans (h2 ▸ hprod0)))
  have hC1 : E1.Comp = ∅ := RELAT_1.th41 E1.comp_bin.1.1.1 (Or.inl (E1.comp_bin.1.2.trans (h1 ▸ hprod30)))
  have hC2 : E2.Comp = ∅ := RELAT_1.th41 E2.comp_bin.1.1.1 (Or.inl (E2.comp_bin.1.2.trans (h2 ▸ hprod30)))
  rcases E1 with ⟨⟨c1, a1, _⟩, k1, _⟩
  rcases E2 with ⟨⟨c2, a2, _⟩, k2, _⟩
  dsimp only at h1 h2 hA1 hA2 hC1 hC2
  subst h1; subst h2; subst hA1; subst hA2; subst hC1; subst hC2
  rfl

/-- `ALTCAT_2:def 10` — `the_empty_category`: the unique empty `AltCatStr`. -/
noncomputable def theEmptyCategory : ALTCAT_1.AltCatStr.{u} where
  carrier := ∅
  Arrows := ∅
  arrows_mss := ⟨FUNCT_1.empty_isFunction, by
    rw [RELAT_1.th38.1]
    exact subset_antisymm (fun _ h => False.elim (mem_empty_false h))
      (fun z hz => by obtain ⟨x, _, hx, _, _⟩ := (ZFMISC_1.def2 _ _ z).mp hz; exact False.elim (mem_empty_false hx))⟩
  Comp := ∅
  comp_bin := ⟨⟨FUNCT_1.empty_isFunction, by
    rw [RELAT_1.th38.1]
    exact subset_antisymm (fun _ h => False.elim (mem_empty_false h))
      (fun z hz => by obtain ⟨_, y, _, hy, _⟩ := (ZFMISC_1.def2 _ _ z).mp hz; exact False.elim (mem_empty_false hy))⟩,
    fun z hz => by obtain ⟨_, y, _, hy, _⟩ := (ZFMISC_1.def2 _ _ z).mp hz; exact False.elim (mem_empty_false hy)⟩

theorem theEmptyCategory_empty : theEmptyCategory.{u}.carrier = ∅ := rfl

/-- `ALTCAT_2:19` — every empty `AltCatStr` equals `the_empty_category`. -/
theorem th19 {E : ALTCAT_1.AltCatStr.{u}} (hE : E.carrier = ∅) : E = theEmptyCategory :=
  lm1 hE rfl

-- ============================================================================
-- Subcategories
-- ============================================================================

/-- `ALTCAT_2:def 11` — `D is SubCatStr of C`. -/
def isSubCatStr (C D : ALTCAT_1.AltCatStr.{u}) : Prop :=
  D.carrier ⊆ C.carrier ∧ ccSub D.Arrows C.Arrows ∧ ccSub D.Comp C.Comp

/-- `ALTCAT_2:20` — `C is SubCatStr of C`. -/
theorem th20 (C : ALTCAT_1.AltCatStr.{u}) : isSubCatStr C C :=
  ⟨fun _ h => h, ccSub_refl C.Arrows, ccSub_refl C.Comp⟩

/-- `ALTCAT_2:21` — transitivity of `isSubCatStr`. -/
theorem th21 {C1 C2 C3 : ALTCAT_1.AltCatStr.{u}}
    (h12 : isSubCatStr C2 C1) (h23 : isSubCatStr C3 C2) : isSubCatStr C3 C1 :=
  ⟨fun x hx => h23.1 x (h12.1 x hx),
   th8 C1.arrows_mss C2.arrows_mss C3.arrows_mss h12.2.1 h23.2.1,
   th8 C1.comp_bin.1 C2.comp_bin.1 C3.comp_bin.1 h12.2.2 h23.2.2⟩

/-- `ALTCAT_2:22` — antisymmetry of `isSubCatStr`. -/
theorem th22 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (h12 : isSubCatStr C2 C1) (h21 : isSubCatStr C1 C2) : C1 = C2 := by
  have hc : C1.carrier = C2.carrier := subset_antisymm h12.1 h21.1
  have ha : C1.Arrows = C2.Arrows := th7 C1.arrows_mss C2.arrows_mss h12.2.1 h21.2.1
  have hk : C1.Comp = C2.Comp := th7 C1.comp_bin.1 C2.comp_bin.1 h12.2.2 h21.2.2
  rcases C1 with ⟨⟨c1, a1, _⟩, k1, _⟩
  rcases C2 with ⟨⟨c2, a2, _⟩, k2, _⟩
  dsimp only at hc ha hk
  subst hc; subst ha; subst hk
  rfl

/-- `ALTCAT_2:def 12` — `ObCat o`: one-object subcategory of `C` generated by object `o ∈ C.carrier`. -/
noncomputable def ObCat (C : ALTCAT_1.AltCatStr.{u}) (o : TarskiSet.{u}) (ho : o ∈ C.carrier) :
    ALTCAT_1.AltCatStr.{u} :=
  let s := TARSKI.singleton o
  let a := FUNCOP_1.mapsTo (ZFMISC_1.product s s) (ALTCAT_1.homSet C.toAltGraph o o)
  let m := FUNCOP_1.mapsTo (ZFMISC_1.product3 s s s) (ALTCAT_1.compAt C o o o)
  have ha_mss : PBOOLE.isManySortedSet (ZFMISC_1.product s s) a :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, (FUNCOP_1.th13 _ _).1⟩
  have hm_mss : PBOOLE.isManySortedSet (ZFMISC_1.product3 s s s) m :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, (FUNCOP_1.th13 _ _).1⟩
  have hm_bin : ALTCAT_1.isBinComp s a m := by
    refine ⟨hm_mss, fun z hz => ?_⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have hi' : i = o := mem_singleton_iff.mp hi
    have hj' : j = o := mem_singleton_iff.mp hj
    have hk' : k = o := mem_singleton_iff.mp hk
    rw [hi', hj'] at hp
    rw [hi', hj', hk'] at hz ⊢
    have ho_s : o ∈ s := mem_singleton_iff.mpr rfl
    have hz' : XTUPLE_0.triple o o o ∈ ZFMISC_1.product3 s s s := hz
    change FUNCT_2.isFunctionOf (FUNCT_1.apply m (XTUPLE_0.triple o o o))
      (FUNCT_1.apply (ALTCAT_1.brace2 s a a) (XTUPLE_0.triple o o o))
      (FUNCT_1.apply (ALTCAT_1.brace1 s a) (XTUPLE_0.triple o o o))
    rw [ALTCAT_1.brace2_spec.2 o o o ho_s ho_s ho_s, ALTCAT_1.brace1_spec.2 o o o ho_s ho_s ho_s]
    dsimp only [m, a]
    rw [FUNCOP_1.th7 hz', FUNCOP_1.th7 hp]
    exact ALTCAT_1.compAt_functionOf C ho ho ho
  ⟨⟨s, a, ha_mss⟩, m, hm_bin⟩

theorem ObCat_isSubCatStr {C : ALTCAT_1.AltCatStr.{u}} {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    isSubCatStr C (ObCat C o ho) := by
  have hc : (ObCat C o ho).carrier ⊆ C.carrier := fun x hx => (mem_singleton_iff.mp hx) ▸ ho
  refine ⟨hc, (def2 (ObCat C o ho).arrows_mss C.arrows_mss).mpr ⟨?_, fun z hz => ?_⟩,
    (def2 (ObCat C o ho).comp_bin.1 C.comp_bin.1).mpr ⟨?_, fun z hz => ?_⟩⟩
  · intro z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    exact ZFMISC_1.th87.mpr ⟨hc x hx, hc y hy⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    have hx' : x = o := mem_singleton_iff.mp hx
    have hy' : y = o := mem_singleton_iff.mp hy
    rw [hx', hy'] at hz ⊢
    have hz' : TARSKI.pair o o ∈ ZFMISC_1.product (TARSKI.singleton o) (TARSKI.singleton o) := hz
    change FUNCT_1.apply (FUNCOP_1.mapsTo _ (ALTCAT_1.homSet C.toAltGraph o o)) (TARSKI.pair o o) ⊆ _
    rw [FUNCOP_1.th7 hz']
    exact fun _ h => h
  · intro z hz
    obtain ⟨p, k, hp, hk, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hc x hx, hc y hy⟩, hc k hk⟩
  · obtain ⟨p, k, hp, hk, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have hx' : x = o := mem_singleton_iff.mp hx
    have hy' : y = o := mem_singleton_iff.mp hy
    have hk' : k = o := mem_singleton_iff.mp hk
    rw [hx', hy', hk'] at hz ⊢
    have hz' : XTUPLE_0.triple o o o ∈ ZFMISC_1.product3 (TARSKI.singleton o) (TARSKI.singleton o) (TARSKI.singleton o) := hz
    change FUNCT_1.apply (FUNCOP_1.mapsTo _ (ALTCAT_1.compAt C o o o)) (XTUPLE_0.triple o o o) ⊆ _
    rw [FUNCOP_1.th7 hz']
    exact fun _ h => h

/-- `ALTCAT_2:23` — every object of `ObCat o` equals `o`. -/
theorem th23 {C : ALTCAT_1.AltCatStr.{u}} {o o' : TarskiSet.{u}} (ho : o ∈ C.carrier)
    (ho' : o' ∈ (ObCat C o ho).carrier) : o' = o :=
  mem_singleton_iff.mp ho'

/-- Cluster registration: `ObCat o` is transitive and non-empty. -/
theorem ObCat_transitive_nonEmpty {C : ALTCAT_1.AltCatStr.{u}} {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ALTCAT_1.isTransitive (ObCat C o ho).toAltGraph ∧ (ObCat C o ho).carrier ≠ ∅ := by
  refine ⟨fun o1 o2 o3 h1 h2 h3 _ h23 => ?_, fun h0 => by have hm : o ∈ (ObCat C o ho).carrier := mem_singleton_iff.mpr rfl; exact mem_empty_false (h0 ▸ hm)⟩
  rw [th23 ho h1, th23 ho h3]
  rwa [th23 ho h2, th23 ho h3] at h23

/-- `ALTCAT_2:24` — for transitive `SubCatStr`s `D1, D2` of `C`,
`D1.carrier ⊆ D2.carrier ∧ D1.Arrows cc= D2.Arrows → isSubCatStr D2 D1`. -/
theorem th24 {C D1 D2 : ALTCAT_1.AltCatStr.{u}}
    (hD1 : isSubCatStr C D1) (hD2 : isSubCatStr C D2)
    (htr1 : ALTCAT_1.isTransitive D1.toAltGraph) (htr2 : ALTCAT_1.isTransitive D2.toAltGraph)
    (hc : D1.carrier ⊆ D2.carrier) (ha : ccSub D1.Arrows D2.Arrows) :
    isSubCatStr D2 D1 := by
  refine ⟨hc, ha, (def2 D1.comp_bin.1 D2.comp_bin.1).mpr ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨p, k, hp, hk, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hc i hi, hc j hj⟩, hc k hk⟩
  · obtain ⟨p, i3, hp, hi3, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    obtain ⟨i1, i2, hi1, hi2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have hj1 : i1 ∈ D2.carrier := hc i1 hi1
    have hj2 : i2 ∈ D2.carrier := hc i2 hi2
    have hj3 : i3 ∈ D2.carrier := hc i3 hi3
    have hc1_fn := ALTCAT_1.compAt_functionOf D1 hi1 hi2 hi3
    have hc2_fn := ALTCAT_1.compAt_functionOf D2 hj1 hj2 hj3
    have hdom1 : RELAT_1.dom (ALTCAT_1.compAt D1 i1 i2 i3) =
        ZFMISC_1.product (ALTCAT_1.homSet D1.toAltGraph i2 i3) (ALTCAT_1.homSet D1.toAltGraph i1 i2) :=
      (ALTCAT_1.compAt_dom_rng htr1 hi1 hi2 hi3).1
    have hdom2 : RELAT_1.dom (ALTCAT_1.compAt D2 i1 i2 i3) =
        ZFMISC_1.product (ALTCAT_1.homSet D2.toAltGraph i2 i3) (ALTCAT_1.homSet D2.toAltGraph i1 i2) :=
      (ALTCAT_1.compAt_dom_rng htr2 hj1 hj2 hj3).1
    have hsub12 : ALTCAT_1.homSet D1.toAltGraph i1 i2 ⊆ ALTCAT_1.homSet D2.toAltGraph i1 i2 :=
      ((def2 D1.arrows_mss D2.arrows_mss).mp ha).2 _ (ZFMISC_1.th87.mpr ⟨hi1, hi2⟩)
    have hsub23 : ALTCAT_1.homSet D1.toAltGraph i2 i3 ⊆ ALTCAT_1.homSet D2.toAltGraph i2 i3 :=
      ((def2 D1.arrows_mss D2.arrows_mss).mp ha).2 _ (ZFMISC_1.th87.mpr ⟨hi2, hi3⟩)
    have hdom_sub : RELAT_1.dom (ALTCAT_1.compAt D1 i1 i2 i3) ⊆ RELAT_1.dom (ALTCAT_1.compAt D2 i1 i2 i3) := by
      rw [hdom1, hdom2]
      intro w hw
      obtain ⟨g, f, hg, hf, rfl⟩ := (ZFMISC_1.def2 _ _ w).mp hw
      exact ZFMISC_1.th87.mpr ⟨hsub23 g hg, hsub12 f hf⟩
    have hc1_sub_c : ALTCAT_1.compAt D1 i1 i2 i3 ⊆ ALTCAT_1.compAt C i1 i2 i3 :=
      ((def2 D1.comp_bin.1 C.comp_bin.1).mp hD1.2.2).2 _ hz
    have hz2 : XTUPLE_0.triple i1 i2 i3 ∈ ZFMISC_1.product3 D2.carrier D2.carrier D2.carrier :=
      ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hj1, hj2⟩, hj3⟩
    have hc2_sub_c : ALTCAT_1.compAt D2 i1 i2 i3 ⊆ ALTCAT_1.compAt C i1 i2 i3 :=
      ((def2 D2.comp_bin.1 C.comp_bin.1).mp hD2.2.2).2 _ hz2
    have hc_fn := ALTCAT_1.compAt_functionOf C (hD1.1 i1 hi1) (hD1.1 i2 hi2) (hD1.1 i3 hi3)
    intro w hw
    obtain ⟨a, b, rfl⟩ := hc1_fn.1.1.1 w hw
    have ⟨had1, hbv1⟩ := (FUNCT_1.th1 hc1_fn.1.1.2).mp hw
    have had2 : a ∈ RELAT_1.dom (ALTCAT_1.compAt D2 i1 i2 i3) := hdom_sub a had1
    have hpairC1 : TARSKI.pair a b ∈ ALTCAT_1.compAt C i1 i2 i3 := hc1_sub_c _ hw
    have hpair2 : TARSKI.pair a (FUNCT_1.apply (ALTCAT_1.compAt D2 i1 i2 i3) a) ∈ ALTCAT_1.compAt D2 i1 i2 i3 :=
      (FUNCT_1.th1 hc2_fn.1.1.2).mpr ⟨had2, rfl⟩
    have hpairC2 : TARSKI.pair a (FUNCT_1.apply (ALTCAT_1.compAt D2 i1 i2 i3) a) ∈ ALTCAT_1.compAt C i1 i2 i3 :=
      hc2_sub_c _ hpair2
    have hbeq : b = FUNCT_1.apply (ALTCAT_1.compAt D2 i1 i2 i3) a :=
      hc_fn.1.1.2 a b _ hpairC1 hpairC2
    exact hbeq.symm ▸ hpair2

/-- `ALTCAT_2:def 13` — `D is full`: `D.Arrows = C.Arrows | [:D.carrier, D.carrier:]`. -/
def isFull (C D : ALTCAT_1.AltCatStr.{u}) : Prop :=
  D.Arrows = RELAT_1.restrict C.Arrows (ZFMISC_1.product D.carrier D.carrier)

/-- `ALTCAT_2:def 14` — `D is id-inheriting`: every `idm o` of `C` for `o ∈ D.carrier` lies in `<^o, o^>_D`. -/
def isIdInheriting (C D : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ∀ o, o ∈ D.carrier → ALTCAT_1.idm C o ∈ ALTCAT_1.homSet D.toAltGraph o o

/-- Cluster registration: `C` itself is a full `SubCatStr` of `C`. -/
theorem self_isFull (C : ALTCAT_1.AltCatStr.{u}) : isFull C C := by
  unfold isFull
  rw [← C.arrows_mss.2, RELAT_1.th69 C.arrows_mss.1.1]

/-- Cluster registration: `ObCat o` is full and id-inheriting when `C` is a category (`with_units`). -/
theorem ObCat_full_idInheriting {C : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    isFull C (ObCat C o ho) ∧ isIdInheriting C (ObCat C o ho) := by
  constructor
  · unfold isFull
    have hsub : ZFMISC_1.product (TARSKI.singleton o) (TARSKI.singleton o) ⊆ RELAT_1.dom C.Arrows := by
      rw [C.arrows_mss.2]
      intro z hz
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
      rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
      exact ZFMISC_1.th87.mpr ⟨ho, ho⟩
    refine FUNCT_1.th2 (ObCat C o ho).arrows_mss.1 (FUNCT_1.restrict_isFunction C.arrows_mss.1)
      ((ObCat C o ho).arrows_mss.2.trans (RELAT_1.th62 hsub).symm) fun z hz => ?_
    have hzP : z ∈ ZFMISC_1.product (TARSKI.singleton o) (TARSKI.singleton o) := (ObCat C o ho).arrows_mss.2 ▸ hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hzP
    have hx' : x = o := mem_singleton_iff.mp hx
    have hy' : y = o := mem_singleton_iff.mp hy
    rw [hx', hy'] at hzP ⊢
    change FUNCT_1.apply (FUNCOP_1.mapsTo _ (ALTCAT_1.homSet C.toAltGraph o o)) (TARSKI.pair o o) = _
    rw [FUNCOP_1.th7 hzP, FUNCT_1.th47 C.arrows_mss.1.2 ((RELAT_1.th62 hsub).symm ▸ hzP)]
    rfl
  · intro o1 ho1
    have ho1' : o1 = o := th23 ho ho1
    subst ho1'
    have hmem : TARSKI.pair o1 o1 ∈ ZFMISC_1.product (TARSKI.singleton o1) (TARSKI.singleton o1) :=
      ZFMISC_1.th87.mpr ⟨mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl⟩
    change ALTCAT_1.idm C o1 ∈ FUNCT_1.apply (FUNCOP_1.mapsTo _ (ALTCAT_1.homSet C.toAltGraph o1 o1)) (TARSKI.pair o1 o1)
    rw [FUNCOP_1.th7 hmem]
    exact ALTCAT_1.th19 hu ho

/-- `ALTCAT_2:25` — a `SubCatStr D` of transitive `C` with the same carrier and arrows equals `C`. -/
theorem th25 {C D : ALTCAT_1.AltCatStr.{u}} (htr : ALTCAT_1.isTransitive C.toAltGraph)
    (hD : isSubCatStr C D) (hc : D.carrier = C.carrier) (ha : D.Arrows = C.Arrows) :
    D = C := by
  have htrD : ALTCAT_1.isTransitive D.toAltGraph := by
    intro o1 o2 o3 h1 h2 h3 h12 h23
    unfold ALTCAT_1.homSet at h12 h23 ⊢
    rw [ha] at h12 h23 ⊢
    exact htr o1 o2 o3 (hc ▸ h1) (hc ▸ h2) (hc ▸ h3) h12 h23
  have hCD : isSubCatStr D C :=
    th24 (th20 C) hD htr htrD (hc.symm ▸ fun _ h => h) (ha.symm ▸ ccSub_refl D.Arrows)
  exact th22 hD hCD

/-- `ALTCAT_2:26` — two transitive `SubCatStr`s of `C` with the same carrier and arrows are equal. -/
theorem th26 {C D1 D2 : ALTCAT_1.AltCatStr.{u}}
    (hD1 : isSubCatStr C D1) (hD2 : isSubCatStr C D2)
    (htr1 : ALTCAT_1.isTransitive D1.toAltGraph) (htr2 : ALTCAT_1.isTransitive D2.toAltGraph)
    (hc : D1.carrier = D2.carrier) (ha : D1.Arrows = D2.Arrows) :
    D1 = D2 :=
  th22 (th24 hD1 hD2 htr1 htr2 (hc ▸ fun _ h => h) (ha ▸ ccSub_refl D2.Arrows))
       (th24 hD2 hD1 htr2 htr1 (hc.symm ▸ fun _ h => h) (ha.symm ▸ ccSub_refl D1.Arrows))

/-- `ALTCAT_2:27` — a full `SubCatStr D` of transitive `C` with `D.carrier = C.carrier` equals `C`. -/
theorem th27 {C D : ALTCAT_1.AltCatStr.{u}} (htr : ALTCAT_1.isTransitive C.toAltGraph)
    (hD : isSubCatStr C D) (hfull : isFull C D) (hc : D.carrier = C.carrier) :
    D = C := by
  have ha : D.Arrows = C.Arrows := by
    rw [hfull, hc, ← C.arrows_mss.2, RELAT_1.th69 C.arrows_mss.1.1]
  exact th25 htr hD hc ha

/-- `ALTCAT_2:28` — in a full `SubCatStr D` of `C`, hom-sets agree: `<^o1, o2^>_C = <^o1, o2^>_D`. -/
theorem th28 {C D : ALTCAT_1.AltCatStr.{u}}
    (hD : isSubCatStr C D) (hfull : isFull C D)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ D.carrier) (ho2 : o2 ∈ D.carrier) :
    ALTCAT_1.homSet C.toAltGraph o1 o2 = ALTCAT_1.homSet D.toAltGraph o1 o2 := by
  unfold ALTCAT_1.homSet
  rw [hfull]
  have hmem : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.restrict C.Arrows (ZFMISC_1.product D.carrier D.carrier)) := by
    rw [RELAT_1.th61]
    exact mem_inter_iff.mpr ⟨C.arrows_mss.2.symm ▸ ZFMISC_1.th87.mpr ⟨hD.1 o1 ho1, hD.1 o2 ho2⟩,
      ZFMISC_1.th87.mpr ⟨ho1, ho2⟩⟩
  exact (FUNCT_1.th47 C.arrows_mss.1.2 hmem).symm

/-- `ALTCAT_2:29` — every object of a `SubCatStr D` of `C` is an object of `C`. -/
theorem th29 {C D : ALTCAT_1.AltCatStr.{u}} (hD : isSubCatStr C D) {o : TarskiSet.{u}}
    (ho : o ∈ D.carrier) : o ∈ C.carrier :=
  hD.1 o ho

/-- Cluster registration: a full `SubCatStr` of a transitive `AltCatStr` is transitive. -/
theorem full_isTransitive {C D : ALTCAT_1.AltCatStr.{u}}
    (htr : ALTCAT_1.isTransitive C.toAltGraph) (hD : isSubCatStr C D) (hfull : isFull C D) :
    ALTCAT_1.isTransitive D.toAltGraph := by
  intro o1 o2 o3 h1 h2 h3 h12 h23
  rw [← th28 hD hfull h1 h2] at h12
  rw [← th28 hD hfull h2 h3] at h23
  rw [← th28 hD hfull h1 h3]
  exact htr o1 o2 o3 (hD.1 o1 h1) (hD.1 o2 h2) (hD.1 o3 h3) h12 h23

/-- `ALTCAT_2:30` — two full `SubCatStr`s of transitive `C` with the same carrier are equal. -/
theorem th30 {C D1 D2 : ALTCAT_1.AltCatStr.{u}} (htr : ALTCAT_1.isTransitive C.toAltGraph)
    (hD1 : isSubCatStr C D1) (hD2 : isSubCatStr C D2)
    (hf1 : isFull C D1) (hf2 : isFull C D2) (hc : D1.carrier = D2.carrier) :
    D1 = D2 := by
  have ha : D1.Arrows = D2.Arrows := by rw [hf1, hc, hf2]
  exact th26 hD1 hD2 (full_isTransitive htr hD1 hf1) (full_isTransitive htr hD2 hf2) hc ha

/-- `ALTCAT_2:31` — in a `SubCatStr D` of `C`, `<^p1, p2^>_D ⊆ <^p1, p2^>_C`. -/
theorem th31 {C D : ALTCAT_1.AltCatStr.{u}} (hD : isSubCatStr C D)
    {p1 p2 : TarskiSet.{u}} (hp1 : p1 ∈ D.carrier) (hp2 : p2 ∈ D.carrier) :
    ALTCAT_1.homSet D.toAltGraph p1 p2 ⊆ ALTCAT_1.homSet C.toAltGraph p1 p2 :=
  ((def2 D.arrows_mss C.arrows_mss).mp hD.2.1).2 _ (ZFMISC_1.th87.mpr ⟨hp1, hp2⟩)

/-- `ALTCAT_2:32` — composition in a transitive `SubCatStr D` agrees with composition in `C`. -/
theorem th32 {C D : ALTCAT_1.AltCatStr.{u}} (hD : isSubCatStr C D)
    (htrD : ALTCAT_1.isTransitive D.toAltGraph)
    {p1 p2 p3 f g : TarskiSet.{u}}
    (hp1 : p1 ∈ D.carrier) (hp2 : p2 ∈ D.carrier) (hp3 : p3 ∈ D.carrier)
    (hf : f ∈ ALTCAT_1.homSet D.toAltGraph p1 p2)
    (hg : g ∈ ALTCAT_1.homSet D.toAltGraph p2 p3) :
    ALTCAT_1.comp C p1 p2 p3 g f = ALTCAT_1.comp D p1 p2 p3 g f := by
  have hcD := ALTCAT_1.compAt_functionOf D hp1 hp2 hp3
  have hcC := ALTCAT_1.compAt_functionOf C (hD.1 p1 hp1) (hD.1 p2 hp2) (hD.1 p3 hp3)
  have hdomD : RELAT_1.dom (ALTCAT_1.compAt D p1 p2 p3) =
      ZFMISC_1.product (ALTCAT_1.homSet D.toAltGraph p2 p3) (ALTCAT_1.homSet D.toAltGraph p1 p2) :=
    (ALTCAT_1.compAt_dom_rng htrD hp1 hp2 hp3).1
  have hgf_dom : TARSKI.pair g f ∈ RELAT_1.dom (ALTCAT_1.compAt D p1 p2 p3) :=
    hdomD.symm ▸ ZFMISC_1.th87.mpr ⟨hg, hf⟩
  have hpairD : TARSKI.pair (TARSKI.pair g f) (ALTCAT_1.comp D p1 p2 p3 g f) ∈ ALTCAT_1.compAt D p1 p2 p3 :=
    (FUNCT_1.th1 hcD.1.1.2).mpr ⟨hgf_dom, rfl⟩
  have hsub : ALTCAT_1.compAt D p1 p2 p3 ⊆ ALTCAT_1.compAt C p1 p2 p3 :=
    ((def2 D.comp_bin.1 C.comp_bin.1).mp hD.2.2).2 _
      (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hp1, hp2⟩, hp3⟩)
  have hpairC : TARSKI.pair (TARSKI.pair g f) (ALTCAT_1.comp D p1 p2 p3 g f) ∈ ALTCAT_1.compAt C p1 p2 p3 :=
    hsub _ hpairD
  exact ((FUNCT_1.th1 hcC.1.1.2).mp hpairC).2.symm

/-- Cluster registration: a transitive `SubCatStr` of an associative `AltCatStr` is associative. -/
theorem transitive_subCatStr_associative {C D : ALTCAT_1.AltCatStr.{u}}
    (hassoc : ALTCAT_1.isAssociative C) (hD : isSubCatStr C D)
    (htrD : ALTCAT_1.isTransitive D.toAltGraph) :
    ALTCAT_1.isAssociative D := by
  intro o1 o2 o3 o4 h1 h2 h3 h4 f g h hf hg hh
  have hgfD : ALTCAT_1.comp D o1 o2 o3 g f ∈ ALTCAT_1.homSet D.toAltGraph o1 o3 :=
    ALTCAT_1.comp_mem D h1 h2 h3 hg hf (htrD o1 o2 o3 h1 h2 h3 (ALTCAT_1.mem_nonempty hf) (ALTCAT_1.mem_nonempty hg))
  have hhgD : ALTCAT_1.comp D o2 o3 o4 h g ∈ ALTCAT_1.homSet D.toAltGraph o2 o4 :=
    ALTCAT_1.comp_mem D h2 h3 h4 hh hg (htrD o2 o3 o4 h2 h3 h4 (ALTCAT_1.mem_nonempty hg) (ALTCAT_1.mem_nonempty hh))
  have hfC := th31 hD h1 h2 f hf
  have hgC := th31 hD h2 h3 g hg
  have hhC := th31 hD h3 h4 h hh
  have h123 : ALTCAT_1.comp C o1 o2 o3 g f = ALTCAT_1.comp D o1 o2 o3 g f := th32 hD htrD h1 h2 h3 hf hg
  have h234 : ALTCAT_1.comp C o2 o3 o4 h g = ALTCAT_1.comp D o2 o3 o4 h g := th32 hD htrD h2 h3 h4 hg hh
  have hL : ALTCAT_1.comp C o1 o3 o4 h (ALTCAT_1.comp D o1 o2 o3 g f) =
      ALTCAT_1.comp D o1 o3 o4 h (ALTCAT_1.comp D o1 o2 o3 g f) :=
    th32 hD htrD h1 h3 h4 hgfD hh
  have hR : ALTCAT_1.comp C o1 o2 o4 (ALTCAT_1.comp D o2 o3 o4 h g) f =
      ALTCAT_1.comp D o1 o2 o4 (ALTCAT_1.comp D o2 o3 o4 h g) f :=
    th32 hD htrD h1 h2 h4 hf hhgD
  change ALTCAT_1.comp D o1 o3 o4 h (ALTCAT_1.comp D o1 o2 o3 g f) =
    ALTCAT_1.comp D o1 o2 o4 (ALTCAT_1.comp D o2 o3 o4 h g) f
  rw [← hL, ← hR, ← h123, ← h234]
  exact hassoc o1 o2 o3 o4 (hD.1 o1 h1) (hD.1 o2 h2) (hD.1 o3 h3) (hD.1 o4 h4) f g h hfC hgC hhC

/-- `ALTCAT_2:33` — every morphism of `D` between `p1, p2` is a morphism of `C` between `p1, p2`. -/
theorem th33 {C D : ALTCAT_1.AltCatStr.{u}} (hD : isSubCatStr C D)
    {p1 p2 n : TarskiSet.{u}} (hp1 : p1 ∈ D.carrier) (hp2 : p2 ∈ D.carrier)
    (hn : n ∈ ALTCAT_1.homSet D.toAltGraph p1 p2) :
    n ∈ ALTCAT_1.homSet C.toAltGraph p1 p2 :=
  th31 hD hp1 hp2 n hn

/-- Cluster registration: an id-inheriting transitive `SubCatStr` of a `with_units` `AltCatStr` is `with_units`. -/
theorem idInheriting_transitive_withUnits {C D : ALTCAT_1.AltCatStr.{u}}
    (hu : ALTCAT_1.isWithUnits C) (hD : isSubCatStr C D)
    (hid : isIdInheriting C D) (htrD : ALTCAT_1.isTransitive D.toAltGraph) :
    ALTCAT_1.isWithUnits D := by
  rw [isWithUnits_iff]
  intro o ho
  have hid_mem : ALTCAT_1.idm C o ∈ ALTCAT_1.homSet D.toAltGraph o o := hid o ho
  refine ⟨ALTCAT_1.idm C o, hid_mem, fun o' ho' => ⟨fun m' hm' => ?_, fun m'' hm'' => ?_⟩⟩
  · rw [← th32 hD htrD ho' ho ho hm' hid_mem]
    have hm'C := th33 hD ho' ho hm'
    exact ALTCAT_1.idm_left hu (hD.1 o' ho') (hD.1 o ho) (ALTCAT_1.mem_nonempty hm'C) hm'C
  · rw [← th32 hD htrD ho ho ho' hid_mem hm'']
    have hm''C := th33 hD ho ho' hm''
    exact (ALTCAT_1.idm_spec hu (hD.1 o ho)).2 o' (hD.1 o' ho') (ALTCAT_1.mem_nonempty hm''C) m'' hm''C

/-- `ALTCAT_2:def 15` — mode `subcategory of C`: id-inheriting transitive `SubCatStr` of `C`. -/
def isSubcategory (C D : ALTCAT_1.AltCatStr.{u}) : Prop :=
  isSubCatStr C D ∧ isIdInheriting C D ∧ ALTCAT_1.isTransitive D.toAltGraph

/-- `ALTCAT_2:34` — in a subcategory `D` of category `C`, `idm_D o = idm_C o`. -/
theorem th34 {C D : ALTCAT_1.AltCatStr.{u}} (hu : ALTCAT_1.isWithUnits C)
    (hsub : isSubcategory C D) {o : TarskiSet.{u}} (ho : o ∈ D.carrier) :
    ALTCAT_1.idm D o = ALTCAT_1.idm C o := by
  have huD : ALTCAT_1.isWithUnits D :=
    idInheriting_transitive_withUnits hu hsub.1 hsub.2.1 hsub.2.2
  have hidD : ALTCAT_1.idm D o ∈ ALTCAT_1.homSet D.toAltGraph o o := ALTCAT_1.th19 huD ho
  have hidC : ALTCAT_1.idm C o ∈ ALTCAT_1.homSet D.toAltGraph o o := hsub.2.1 o ho
  have h1 : ALTCAT_1.comp D o o o (ALTCAT_1.idm D o) (ALTCAT_1.idm C o) = ALTCAT_1.idm C o :=
    ALTCAT_1.idm_left huD ho ho (ALTCAT_1.mem_nonempty hidC) hidC
  have h2 : ALTCAT_1.comp D o o o (ALTCAT_1.idm D o) (ALTCAT_1.idm C o) = ALTCAT_1.idm D o := by
    rw [← th32 hsub.1 hsub.2.2 ho ho ho hidC hidD]
    have hidDC := th33 hsub.1 ho ho hidD
    exact (ALTCAT_1.idm_spec hu (hsub.1.1 o ho)).2 o (hsub.1.1 o ho) (ALTCAT_1.mem_nonempty hidDC) (ALTCAT_1.idm D o) hidDC
  exact h2.symm.trans h1

end ALTCAT_2
