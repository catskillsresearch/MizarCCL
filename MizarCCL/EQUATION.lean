module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_6
public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.PBOOLE
public import MizarCCL.PZFMISC1
public import MizarCCL.STRUCT_0
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_4
public import MizarCCL.MSAFREE
public import MizarCCL.MSAFREE2
public import MizarCCL.PRALG_2
public import MizarCCL.PRALG_3
public import MizarCCL.MSUALG_6
public import MizarCCL.MSUALG_9
public import MizarCCL.INSTALG1

/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/

/-!
# EQUATION — Equations in Many Sorted Algebras

Lean 4 translation of Mizar `EQUATION` (Beata Perkowska, 1995) into standalone Lean 4 over `TarskiSet`.
-/

@[expose] public section

namespace EQUATION

universe u

private theorem rng_sub_cod {f A B : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B) :
    RELAT_1.rng f ⊆ B := fun y hy => by
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
  have hxy : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.def2 (f := f) (x := x)).1 hxdom
  obtain ⟨_, b, _, hb, heq⟩ := (ZFMISC_1.def2 A B _).mp (hf.1.2 _ hxy)
  exact (TARSKI.pair_inj.mp heq).2 ▸ hb

private theorem ms_ext {I F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedSet I F) (hG : PBOOLE.isManySortedSet I G)
    (h : ∀ i, i ∈ I → FUNCT_1.apply F i = FUNCT_1.apply G i) : F = G :=
  FUNCT_1.th2 hF.1 hG.1 (hF.2.trans hG.2.symm) (fun i hi => h i (hF.2 ▸ hi))

private theorem msRestrict_isMS (I F C : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (MSAFREE.msRestrict I F C) := by
  unfold MSAFREE.msRestrict
  exact ⟨(FUNCT_1.sch_Lambda I _).choose_spec.1, (FUNCT_1.sch_Lambda I _).choose_spec.2.1⟩

private theorem mem_inv_SubFuncs {I f i : TarskiSet.{u}}
    (hf : PBOOLE.isManySortedFunction I f) (hi : i ∈ I) :
    i ∈ RELAT_1.invimage f (FUNCT_6.SubFuncs (RELAT_1.rng f)) := by
  have hid : i ∈ RELAT_1.dom f := hf.1.2.symm ▸ hi
  refine (FUNCT_1.def7 hf.1.1.2).mpr ⟨hid, ?_⟩
  exact (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hf.1.1.2).mpr ⟨i, hid, rfl⟩, hf.2 i hid⟩

private theorem doms_isMS {I f : TarskiSet.{u}} (hf : PBOOLE.isManySortedFunction I f) :
    PBOOLE.isManySortedSet I (FUNCT_6.doms f) := by
  have hd := FUNCT_6.def2 f
  refine ⟨FUNCT_6.doms_isFunction f, ?_⟩
  rw [hd.1]
  apply TARSKI.th1; intro i
  constructor
  · intro hi; exact hf.1.2 ▸ ((FUNCT_1.def7 hf.1.1.2).mp hi).1
  · intro hi; exact mem_inv_SubFuncs hf hi

private theorem rngs_isMS {I f : TarskiSet.{u}} (hf : PBOOLE.isManySortedFunction I f) :
    PBOOLE.isManySortedSet I (FUNCT_6.rngs f) := by
  have hr := FUNCT_6.def3 f
  refine ⟨FUNCT_6.rngs_isFunction f, ?_⟩
  rw [hr.1]
  apply TARSKI.th1; intro i
  constructor
  · intro hi; exact hf.1.2 ▸ ((FUNCT_1.def7 hf.1.1.2).mp hi).1
  · intro hi; exact mem_inv_SubFuncs hf hi

private theorem doms_apply {I f i : TarskiSet.{u}}
    (hf : PBOOLE.isManySortedFunction I f) (hi : i ∈ I) :
    FUNCT_1.apply (FUNCT_6.doms f) i = RELAT_1.dom (FUNCT_1.apply f i) :=
  (FUNCT_6.def2 f).2 i (mem_inv_SubFuncs hf hi)

private theorem rngs_apply {I f i : TarskiSet.{u}}
    (hf : PBOOLE.isManySortedFunction I f) (hi : i ∈ I) :
    FUNCT_1.apply (FUNCT_6.rngs f) i = RELAT_1.rng (FUNCT_1.apply f i) :=
  (FUNCT_6.def3 f).2 i (mem_inv_SubFuncs hf hi)

/-! ## On Functions and Many Sorted Functions (`Th1`–`Th16`, `Def1`) -/

/-- `EQUATION:1` (`Th1`) — if `rng (g * f) = C` then `rng g = C`. -/
theorem th1 {A B C f g : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C)
    (honto : RELAT_1.rng (RELAT_1.comp f g) = C) :
    RELAT_1.rng g = C := by
  have _ := hBne
  have _ := hCne
  have _ := hf
  refine XBOOLE_0.def10.mpr ⟨rng_sub_cod hg, fun y hyC => ?_⟩
  rw [← honto] at hyC
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.comp_isFunction hf.1.1 hg.1.1).2).mp hyC
  have hxy : TARSKI.pair x (FUNCT_1.apply (RELAT_1.comp f g) x) ∈ RELAT_1.comp f g :=
    (FUNCT_1.def2 (f := _) (x := x)).1 hxdom
  obtain ⟨z, _, hzy⟩ := (RELAT_1.def8 f g x _).mp hxy
  exact RELAT_1.pair_mem_rng hzy

/-- `EQUATION:2` (`Th2`) — if `g ** f` is onto `C`, then `g` is onto `C`. -/
theorem th2 {I A B C f g : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hCms : PBOOLE.isManySortedSet I C)
    (hB : RELAT_1.isEmptyYielding B) (hC : RELAT_1.isEmptyYielding C)
    (hf : PBOOLE.isManySortedFunctionOf I A B f)
    (hg : PBOOLE.isManySortedFunctionOf I B C g)
    (honto : MSUALG_3.isMSOnto I C (PBOOLE.msComp g f)) :
    MSUALG_3.isMSOnto I C g := by
  intro i hi
  have h19 := PBOOLE.def19 g f
  have hid : i ∈ RELAT_1.dom (PBOOLE.msComp g f) := by
    rw [h19.1, hf.1.2, hg.1.2]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hi, hi⟩
  have hcomp_i : FUNCT_1.apply (PBOOLE.msComp g f) i =
      RELAT_1.comp (FUNCT_1.apply f i) (FUNCT_1.apply g i) := h19.2 i hid
  have honto_i : RELAT_1.rng (RELAT_1.comp (FUNCT_1.apply f i) (FUNCT_1.apply g i)) = FUNCT_1.apply C i :=
    hcomp_i ▸ honto i hi
  exact th1 ((PBOOLE.def13_redef hBms).mp hB i hi) ((PBOOLE.def13_redef hCms).mp hC i hi)
    (hf.2 i hi) (hg.2 i hi) honto_i

/-- `EQUATION:3` (`Th3`) — for `f ∈ Funcs(A, Funcs(B, C))` and `y ∈ B`,
`dom ((commute f).y) = A` and `rng ((commute f).y) ⊆ C`. -/
theorem th3 {A B C y f : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ FUNCT_2.Funcs A (FUNCT_2.Funcs B C)) (hy : y ∈ B) :
    RELAT_1.dom (FUNCT_1.apply (FUNCT_6.commute f) y) = A ∧
      RELAT_1.rng (FUNCT_1.apply (FUNCT_6.commute f) y) ⊆ C := by
  have hcf : FUNCT_6.commute f ∈ FUNCT_2.Funcs B (FUNCT_2.Funcs A C) :=
    FUNCT_6.th55 hAne hBne hf
  obtain ⟨g, hfn, hgeq, hdom, hrng⟩ := (FUNCT_2.def2 B (FUNCT_2.Funcs A C) (FUNCT_6.commute f)).mp hcf
  have hcy : FUNCT_1.apply (FUNCT_6.commute f) y ∈ FUNCT_2.Funcs A C := by
    rw [hgeq]; exact hrng _ ((FUNCT_1.def3 hfn.2).mpr ⟨y, hdom.symm ▸ hy, rfl⟩)
  obtain ⟨k, _, hkeq, hdom', hrng'⟩ := (FUNCT_2.def2 A C _).mp hcy
  rw [hkeq]; exact ⟨hdom', hrng'⟩

/-- `EQUATION:4` (`Th4`) — if `A` is transformable to `B` and `f` is a ManySortedFunction of `I`
with `doms f = A` and `rngs f ⊆ B`, then `f` is a ManySortedFunction of `A, B`. -/
theorem th4 {I A B f : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (htr : PZFMISC1.is_transformable_to I A B)
    (hf : PBOOLE.isManySortedFunction I f)
    (hdoms : FUNCT_6.doms f = A) (hrngs : PBOOLE.isManySortedSubset I B (FUNCT_6.rngs f)) :
    PBOOLE.isManySortedFunctionOf I A B f := by
  have _ := hA
  have _ := hB
  refine ⟨hf.1, fun i hi => ?_⟩
  have hidom : i ∈ RELAT_1.dom f := hf.1.2.symm ▸ hi
  have hfi : FUNCT_1.isFunction (FUNCT_1.apply f i) := hf.2 i hidom
  have hdom_i : RELAT_1.dom (FUNCT_1.apply f i) = FUNCT_1.apply A i := by
    rw [← hdoms]; exact (doms_apply hf hi).symm
  have hrng_i : RELAT_1.rng (FUNCT_1.apply f i) ⊆ FUNCT_1.apply B i := by
    have h1 := hrngs.2 i hi
    rwa [rngs_apply hf hi] at h1
  refine ⟨⟨hfi, fun p hp => ?_⟩, fun _ => hdom_i, fun hBi0 => ?_⟩
  · obtain ⟨x, y, heq⟩ := hfi.1 p hp
    subst heq
    have hxdom : x ∈ RELAT_1.dom (FUNCT_1.apply f i) := RELAT_1.pair_mem_dom hp
    have hyrng : y ∈ RELAT_1.rng (FUNCT_1.apply f i) := RELAT_1.pair_mem_rng hp
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hdom_i ▸ hxdom, hrng_i y hyrng, rfl⟩
  · have hAi0 : FUNCT_1.apply A i = (∅ : TarskiSet.{u}) := htr i hi hBi0
    have hdom0 : RELAT_1.dom (FUNCT_1.apply f i) = (∅ : TarskiSet.{u}) := hdom_i.trans hAi0
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨x, y, heq⟩ := hfi.1 p hp
      subst heq
      exact False.elim ((XBOOLE_0.empty_iff x).mp (hdom0 ▸ RELAT_1.pair_mem_dom hp))
    · intro hp; exact False.elim ((XBOOLE_0.empty_iff p).mp hp)

/-- `EQUATION:5` (`Th5`) — `(F || C) || D = F || E` when `D = E ⊆ C ⊆ A`. -/
theorem th5 {I A B F C E D : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hC : PBOOLE.isManySortedSubset I A C) (hD : PBOOLE.isManySortedSubset I C D) (hED : E = D) :
    MSAFREE.msRestrict I (MSAFREE.msRestrict I F C) D = MSAFREE.msRestrict I F E := by
  have _ := hF
  have _ := hC
  subst hED
  refine ms_ext (msRestrict_isMS I _ E) (msRestrict_isMS I F E) fun i hi => ?_
  rw [MSAFREE.msRestrict_apply hi, MSAFREE.msRestrict_apply hi, MSAFREE.msRestrict_apply hi]
  exact RELAT_1.th74 (hD.2 i hi)

/-- `EQUATION:6` (`Th6`) — any ManySortedFunction `F : A → B` (with `B` non-empty and `A ⊆ C`)
extends to a ManySortedFunction `G : C → B` with `G || A = F`. -/
theorem th6 {I B C A F : TarskiSet.{u}}
    (hBms : PBOOLE.isManySortedSet I B) (hB : RELAT_1.isEmptyYielding B)
    (hC : PBOOLE.isManySortedSet I C)
    (hA : PBOOLE.isManySortedSubset I C A) (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    ∃ G, PBOOLE.isManySortedFunctionOf I C B G ∧ MSAFREE.msRestrict I G A = F := by
  classical
  have _ := hC
  have hBne : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}) := (PBOOLE.def13_redef hBms).mp hB
  let gAt : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then
      let b0 := (XBOOLE_0.th7 (hBne i hi)).choose
      FUNCT_4.override (PBOOLE.msLambda (FUNCT_1.apply C i) (fun _ => b0)) (FUNCT_1.apply F i)
    else (∅ : TarskiSet.{u})
  obtain ⟨G, hGfn, hGdom, hGval⟩ := FUNCT_1.sch_Lambda I gAt
  have hGms : PBOOLE.isManySortedSet I G := ⟨hGfn, hGdom⟩
  have hG_of : PBOOLE.isManySortedFunctionOf I C B G := by
    refine ⟨hGms, fun i hi => ?_⟩
    rw [hGval i hi]
    change FUNCT_2.isFunctionOf (if hi' : i ∈ I then _ else _) _ _
    rw [dite_eq_left hi]
    let b0 := (XBOOLE_0.th7 (hBne i hi)).choose
    have hb0 : b0 ∈ FUNCT_1.apply B i := (XBOOLE_0.th7 (hBne i hi)).choose_spec
    let c0 := PBOOLE.msLambda (FUNCT_1.apply C i) (fun _ => b0)
    have hc0_fn : FUNCT_1.isFunction c0 := (PBOOLE.msLambda_isManySortedSet _ _).1
    have hc0_dom : RELAT_1.dom c0 = FUNCT_1.apply C i := (PBOOLE.msLambda_isManySortedSet _ _).2
    have hFi := hF.2 i hi
    have hFi_dom : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i := hFi.2.1 (hBne i hi)
    have hu_fn : FUNCT_1.isFunction (FUNCT_4.override c0 (FUNCT_1.apply F i)) :=
      FUNCT_4.override_isFunction c0 (FUNCT_1.apply F i)
    have hu_dom : RELAT_1.dom (FUNCT_4.override c0 (FUNCT_1.apply F i)) = FUNCT_1.apply C i := by
      rw [FUNCT_4.override_dom c0 (FUNCT_1.apply F i), hc0_dom, hFi_dom]
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (hA.2 i hi x), Or.inl⟩
    refine ⟨⟨hu_fn, fun p hp => ?_⟩, fun _ => hu_dom, fun h0 => False.elim (hBne i hi h0)⟩
    obtain ⟨x, y, heq⟩ := hu_fn.1 p hp
    subst heq
    have hxdom : x ∈ RELAT_1.dom (FUNCT_4.override c0 (FUNCT_1.apply F i)) := RELAT_1.pair_mem_dom hp
    have hxC : x ∈ FUNCT_1.apply C i := hu_dom ▸ hxdom
    have hy_eq : y = FUNCT_1.apply (FUNCT_4.override c0 (FUNCT_1.apply F i)) x :=
      hu_fn.2 x y _ hp ((FUNCT_1.def2 (f := _) (x := x)).1 hxdom)
    have hyB : y ∈ FUNCT_1.apply B i := by
      rw [hy_eq]
      by_cases hxA : x ∈ FUNCT_1.apply A i
      · rw [FUNCT_4.th13 (hFi_dom.symm ▸ hxA)]
        exact FUNCT_2.th5 hFi (hBne i hi) hxA
      · rw [FUNCT_4.th11 (hFi_dom ▸ hxA), PBOOLE.msLambda_apply _ hxC]
        exact hb0
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hxC, hyB, rfl⟩
  refine ⟨G, hG_of, ms_ext (msRestrict_isMS I G A) hF.1 fun i hi => ?_⟩
  rw [MSAFREE.msRestrict_apply hi, hGval i hi]
  change RELAT_1.restrict (if hi' : i ∈ I then _ else _) (FUNCT_1.apply A i) = FUNCT_1.apply F i
  rw [dite_eq_left hi]
  have hFi := hF.2 i hi
  have hFi_dom : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i := hFi.2.1 (hBne i hi)
  let c0 := PBOOLE.msLambda (FUNCT_1.apply C i) (fun _ => (XBOOLE_0.th7 (hBne i hi)).choose)
  have hc0_fn : FUNCT_1.isFunction c0 := (PBOOLE.msLambda_isManySortedSet _ _).1
  have hu_fn : FUNCT_1.isFunction (FUNCT_4.override c0 (FUNCT_1.apply F i)) :=
    FUNCT_4.override_isFunction c0 (FUNCT_1.apply F i)
  have hr_fn : FUNCT_1.isFunction (RELAT_1.restrict (FUNCT_4.override c0 (FUNCT_1.apply F i)) (FUNCT_1.apply A i)) :=
    FUNCT_1.restrict_isFunction hu_fn
  have hr_dom : RELAT_1.dom (RELAT_1.restrict (FUNCT_4.override c0 (FUNCT_1.apply F i)) (FUNCT_1.apply A i)) =
      FUNCT_1.apply A i := by
    rw [RELAT_1.th61, FUNCT_4.override_dom c0 (FUNCT_1.apply F i), (PBOOLE.msLambda_isManySortedSet _ _).2, hFi_dom]
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def4, XBOOLE_0.def3]; exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
  refine FUNCT_1.th2 hr_fn hFi.1.1 (hr_dom.trans hFi_dom.symm) fun x hx => ?_
  have hxA : x ∈ FUNCT_1.apply A i := hr_dom ▸ hx
  rw [FUNCT_1.th49 hu_fn.2 hxA, FUNCT_4.th13 (hFi_dom.symm ▸ hxA)]

/-- `EQUATION:def 1` (`Def1`) — many-sorted inverse image `F""A` (`(F""A).i = (F.i)"(A.i)`). -/
noncomputable def msInvImage (I F A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => RELAT_1.invimage (FUNCT_1.apply F i) (FUNCT_1.apply A i))

theorem msInvImage_isManySortedSet (I F A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (msInvImage I F A) :=
  PBOOLE.msLambda_isManySortedSet I _

theorem msInvImage_apply {I F A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msInvImage I F A) i = RELAT_1.invimage (FUNCT_1.apply F i) (FUNCT_1.apply A i) :=
  PBOOLE.msLambda_apply _ hi

/-- `EQUATION:7` (`Th7`) — `F.:.:C` is a ManySortedSubset of `B`. -/
theorem th7 {I A B C F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.isManySortedSubset I B (PBOOLE.msImage I F C) := by
  refine ⟨PBOOLE.msImage_isManySortedSet I F C, fun i hi y hy => ?_⟩
  rw [PBOOLE.def20 hi] at hy
  obtain ⟨x, hxd, _, rfl⟩ := (FUNCT_1.def6 (hF.2 i hi).1.1.2).mp hy
  exact rng_sub_cod (hF.2 i hi) _ ((FUNCT_1.def3 (hF.2 i hi).1.1.2).mpr ⟨x, hxd, rfl⟩)

/-- `EQUATION:8` (`Th8`) — `F""C` is a ManySortedSubset of `A`. -/
theorem th8 {I A B C F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.isManySortedSubset I A (msInvImage I F C) := by
  refine ⟨msInvImage_isManySortedSet I F C, fun i hi x hx => ?_⟩
  rw [msInvImage_apply hi] at hx
  obtain ⟨hxdom, _⟩ := (FUNCT_1.def7 (hF.2 i hi).1.1.2).mp hx
  have hxy : TARSKI.pair x (FUNCT_1.apply (FUNCT_1.apply F i) x) ∈ FUNCT_1.apply F i :=
    (FUNCT_1.def2 (f := _) (x := x)).1 hxdom
  obtain ⟨a, _, ha, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp ((hF.2 i hi).1.2 _ hxy)
  exact (TARSKI.pair_inj.mp heq).1 ▸ ha

/-- `EQUATION:9` (`Th9`) — if `F : A → B` is onto, then `F.:.:A = B`. -/
theorem th9 {I A B F : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (honto : MSUALG_3.isMSOnto I B F) :
    PBOOLE.msImage I F A = B := by
  refine ms_ext (PBOOLE.msImage_isManySortedSet I F A) hB fun i hi => ?_
  rw [PBOOLE.def20 hi]
  by_cases hBi0 : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
  · have hsub : RELAT_1.image (FUNCT_1.apply F i) (FUNCT_1.apply A i) ⊆ FUNCT_1.apply B i := by
      have h := (th7 (C := A) hF).2 i hi; rwa [PBOOLE.def20 hi] at h
    rw [hBi0] at hsub ⊢
    exact XBOOLE_1.th3 hsub
  · have hdom : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i := (hF.2 i hi).2.1 hBi0
    rw [← hdom, RELAT_1.th113, honto i hi]

/-- `EQUATION:10` (`Th10`) — if `A` is transformable to `B` and `F : A → B`, then `F""B = A`. -/
theorem th10 {I A B F : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A)
    (htr : PZFMISC1.is_transformable_to I A B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    msInvImage I F B = A := by
  refine ms_ext (msInvImage_isManySortedSet I F B) hA fun i hi => ?_
  rw [msInvImage_apply hi]
  by_cases hBi0 : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
  · have hAi0 : FUNCT_1.apply A i = (∅ : TarskiSet.{u}) := htr i hi hBi0
    rw [hAi0, hBi0]
    apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 (hF.2 i hi).1.1.2]
    exact ⟨fun ⟨_, h⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h), fun h => False.elim ((XBOOLE_0.empty_iff x).mp h)⟩
  · have hdom : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i := (hF.2 i hi).2.1 hBi0
    apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 (hF.2 i hi).1.1.2, hdom]
    exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 (hF.2 i hi) hBi0 hx⟩⟩

/-- `EQUATION:11` (`Th11`) — if `A ⊆ rngs F`, then `F.:.:(F""A) = A`. -/
theorem th11 {I A F : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hF : PBOOLE.isManySortedFunction I F)
    (hsub : PBOOLE.isManySortedSubset I (FUNCT_6.rngs F) A) :
    PBOOLE.msImage I F (msInvImage I F A) = A := by
  refine ms_ext (PBOOLE.msImage_isManySortedSet I F _) hA fun i hi => ?_
  rw [PBOOLE.def20 hi, msInvImage_apply hi]
  have h1 := hsub.2 i hi
  rw [rngs_apply hF hi] at h1
  exact FUNCT_1.th77 (hF.2 i (hF.1.2.symm ▸ hi)).2 h1

/-- `EQUATION:12` (`Th12`) — `f.:.:X ⊆ rngs f`. -/
theorem th12 {I f X : TarskiSet.{u}} (hf : PBOOLE.isManySortedFunction I f) :
    PBOOLE.isManySortedSubset I (FUNCT_6.rngs f) (PBOOLE.msImage I f X) := by
  refine ⟨PBOOLE.msImage_isManySortedSet I f X, fun i hi y hy => ?_⟩
  rw [PBOOLE.def20 hi] at hy
  rw [rngs_apply hf hi]
  have hfi := hf.2 i (hf.1.2.symm ▸ hi)
  obtain ⟨x, hxd, _, rfl⟩ := (FUNCT_1.def6 hfi.2).mp hy
  exact (FUNCT_1.def3 hfi.2).mpr ⟨x, hxd, rfl⟩

/-- `EQUATION:13` (`Th13`) — `f.:.:(doms f) = rngs f`. -/
theorem th13 {I f : TarskiSet.{u}} (hf : PBOOLE.isManySortedFunction I f) :
    PBOOLE.msImage I f (FUNCT_6.doms f) = FUNCT_6.rngs f := by
  refine ms_ext (PBOOLE.msImage_isManySortedSet I f _) (rngs_isMS hf) fun i hi => ?_
  rw [PBOOLE.def20 hi, doms_apply hf hi, rngs_apply hf hi]
  exact RELAT_1.th113

/-- `EQUATION:14` (`Th14`) — `f""(rngs f) = doms f`. -/
theorem th14 {I f : TarskiSet.{u}} (hf : PBOOLE.isManySortedFunction I f) :
    msInvImage I f (FUNCT_6.rngs f) = FUNCT_6.doms f := by
  refine ms_ext (msInvImage_isManySortedSet I f _) (doms_isMS hf) fun i hi => ?_
  rw [msInvImage_apply hi, doms_apply hf hi, rngs_apply hf hi]
  exact RELAT_1.th134

/-- `EQUATION:15` (`Th15`) — `(id A).:.:A = A`. -/
theorem th15 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    PBOOLE.msImage I (MSUALG_3.msId I A) A = A := by
  refine ms_ext (PBOOLE.msImage_isManySortedSet I _ A) hA fun i hi => ?_
  rw [PBOOLE.def20 hi, MSUALG_3.def1 hi]
  exact FUNCT_1.th92 (fun _ h => h)

/-- `EQUATION:16` (`Th16`) — `(id A)""A = A`. -/
theorem th16 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    msInvImage I (MSUALG_3.msId I A) A = A := by
  refine ms_ext (msInvImage_isManySortedSet I _ A) hA fun i hi => ?_
  rw [msInvImage_apply hi, MSUALG_3.def1 hi]
  apply TARSKI.th1; intro x
  rw [FUNCT_1.def7 (FUNCT_1.id_isFunction (FUNCT_1.apply A i)).2, (RELAT_1.th45).1]
  exact ⟨fun h => h.1, fun hx => ⟨hx, by rw [FUNCT_1.th18 hx]; exact hx⟩⟩


/-! ## On Many Sorted Algebras (`Th17`–`Th26`, `Th28`, `Def2`, Registrations) -/

private theorem Args_nonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {U : MSUALG_1.MSAlgebra S}
    (hUne : MSUALG_1.isNonEmpty U.toManySorted) {o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    MSUALG_1.Args o U ≠ (∅ : TarskiSet.{u}) := by
  have h1 := PRALG_2.th3 (U0 := U) hSne ho
  rw [h1.1]
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hcfn := FUNCT_1.comp_isFunction ha_fs.1.1 U.sorts_ms.1
  classical
  let fAt : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then
      let sn := FUNCT_1.apply (MSUALG_1.theArityOf S o) n
      let hsn : sn ∈ S.carrier := ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)
      (XBOOLE_0.th7 ((PBOOLE.def13_redef U.sorts_ms).mp hUne sn hsn)).choose
    else (∅ : TarskiSet.{u})
  let f := PBOOLE.msLambda (RELAT_1.dom (MSUALG_1.theArityOf S o)) fAt
  have hfms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom (MSUALG_1.theArityOf S o)) fAt
  have hfmem : f ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) U.Sorts) := by
    refine (CARD_3.def5 hcfn f).mpr ⟨f, hfms.1, rfl, hfms.2.trans h1.2.1.symm, fun n hn => ?_⟩
    have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h1.2.1 ▸ hn
    rw [FUNCT_1.th13 ha_fs.1.1.2 U.sorts_ms.1.2 hnar, PBOOLE.msLambda_apply _ hnar]
    change (if hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then _ else _) ∈ _
    rw [dite_eq_left hnar]
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
    exact (XBOOLE_0.th7 ((PBOOLE.def13_redef U.sorts_ms).mp hUne _ hsn)).choose_spec
  exact fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hfmem)

private theorem finiteYielding_of_apply {I F : TarskiSet.{u}} (hF : PBOOLE.isManySortedSet I F)
    (h : ∀ i, i ∈ I → FINSET_1.isFinite (FUNCT_1.apply F i)) : FINSET_1.isFiniteYielding F := by
  intro y hy
  obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hF.1.2).mp hy
  exact h i (hF.2 ▸ hid)

private theorem apply_of_finiteYielding {I F i : TarskiSet.{u}} (hF : PBOOLE.isManySortedSet I F)
    (hfin : FINSET_1.isFiniteYielding F) (hi : i ∈ I) : FINSET_1.isFinite (FUNCT_1.apply F i) :=
  hfin _ ((FUNCT_1.def3 hF.1.2).mpr ⟨i, hF.2.symm ▸ hi, rfl⟩)

/-- `EQUATION:17` (`Th17`) — every `MSAlgebra` `A` is an `MSSubAlgebra` of itself. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) :
    MSUALG_2.isMSSubAlgebra A A :=
  MSUALG_2.th5 rfl

/-- `EQUATION:18` (`Th18`) — if `A` is an `MSSubAlgebra` of `U0`, then `Args(o, A) ⊆ Args(o, U0)`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}} {U0 A : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : MSUALG_2.isMSSubAlgebra U0 A) {o x : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o A) :
    x ∈ MSUALG_1.Args o U0 := by
  have h1 := PRALG_2.th3 (U0 := A) hSne ho
  have h2 := PRALG_2.th3 (U0 := U0) hSne ho
  rw [h1.1] at hx
  rw [h2.1]
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hcA := FUNCT_1.comp_isFunction ha_fs.1.1 A.sorts_ms.1
  have hcU := FUNCT_1.comp_isFunction ha_fs.1.1 U0.sorts_ms.1
  obtain ⟨g, hgfn, hgeq, hgdom, hgv⟩ := (CARD_3.def5 hcA x).mp hx
  refine (CARD_3.def5 hcU x).mpr ⟨g, hgfn, hgeq, hgdom.trans (h1.2.1.trans h2.2.1.symm), fun n hn => ?_⟩
  have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h2.2.1 ▸ hn
  have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
  have hgn := hgv n (h1.2.1.symm ▸ hnar)
  rw [FUNCT_1.th13 ha_fs.1.1.2 A.sorts_ms.1.2 hnar] at hgn
  rw [FUNCT_1.th13 ha_fs.1.1.2 U0.sorts_ms.1.2 hnar]
  exact hsub.1.2 _ hsn _ hgn

/-- `EQUATION:19` (`Th19`) — if `A` is an `MSSubAlgebra` of `U0`, then
`Den(o, A).x = Den(o, U0).x` for all `x ∈ Args(o, A)`. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}} {U0 A : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : MSUALG_2.isMSSubAlgebra U0 A) {o x : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o A) :
    FUNCT_1.apply (MSUALG_1.Den o A) x = FUNCT_1.apply (MSUALG_1.Den o U0) x := by
  have _ := hSne
  have hdenA : MSUALG_1.Den o A = FUNCT_1.apply (MSUALG_2.Opers U0 A.Sorts) o := by
    unfold MSUALG_1.Den; rw [hsub.2.2]
  rw [hdenA, MSUALG_2.def8 ho]
  change FUNCT_1.apply (RELAT_1.restrict (MSUALG_1.Den o U0) (MSUALG_1.Args o A)) x = _
  exact FUNCT_1.th49 (U0.charact_msf.2 o ho).1.1.2 hx

/-- `EQUATION:20` (`Th20`) — for a subalgebra `B` of `product F`,
`Den(o, B).x` and `Den(o, product F).x` are functions for `x ∈ Args(o, B)`. -/
theorem th20 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {F o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hF : PRALG_2.isMSAlgebraFamily I S F)
    {B : MSUALG_1.MSAlgebra S}
    (hsub : MSUALG_2.isMSSubAlgebra (PRALG_2.product I S F hSne hSnv hF) B)
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o B) :
    FUNCT_1.isFunction (FUNCT_1.apply (MSUALG_1.Den o B) x) ∧
      FUNCT_1.isFunction (FUNCT_1.apply (MSUALG_1.Den o (PRALG_2.product I S F hSne hSnv hF)) x) := by
  have hxP : x ∈ MSUALG_1.Args o (PRALG_2.product I S F hSne hSnv hF) := th18 hSne hsub ho hx
  have hP := PRALG_3.th19 hSne hSnv hF ho hxP
  have hCfun : FUNCT_1.isFunction (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) F) :=
    (PBOOLE.msLambda_isManySortedSet _ _).1
  obtain ⟨g, hgfn, hgeq, _, _⟩ := (CARD_3.def5 hCfun _).mp hP
  have hPfn : FUNCT_1.isFunction (FUNCT_1.apply (MSUALG_1.Den o (PRALG_2.product I S F hSne hSnv hF)) x) :=
    hgeq ▸ hgfn
  exact ⟨(th19 hSne hsub ho hx).symm ▸ hPfn, hPfn⟩

/-- `EQUATION:def 2` (`Def2`) — `SuperAlgebraSet B`, the set of codes of subalgebras `C` of `A`
such that `B` is an `MSSubAlgebra` of `C`. -/
noncomputable def SuperAlgebraSet {S : MSUALG_1.ManySortedSign.{u}}
    (A B : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  AXIOMS.sep (MSUALG_2.MSSub A) (fun x =>
    ∃ C : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra A C ∧ x = MSUALG_2.code C ∧ MSUALG_2.isMSSubAlgebra C B)

theorem mem_SuperAlgebraSet_iff {S : MSUALG_1.ManySortedSign.{u}}
    {A B : MSUALG_1.MSAlgebra S} {x : TarskiSet.{u}} :
    x ∈ SuperAlgebraSet A B ↔
      ∃ C : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra A C ∧ x = MSUALG_2.code C ∧ MSUALG_2.isMSSubAlgebra C B := by
  unfold SuperAlgebraSet
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun ⟨C, hAC, hx, hCB⟩ => ⟨MSUALG_2.mem_MSSub_iff.mpr ⟨C, hAC, hx⟩, C, hAC, hx, hCB⟩⟩

/-- Cluster registration: `SuperAlgebraSet B` is non-empty when `B` is a subalgebra of `A`. -/
theorem SuperAlgebraSet_nonempty {S : MSUALG_1.ManySortedSign.{u}}
    {A B : MSUALG_1.MSAlgebra S} (hAB : MSUALG_2.isMSSubAlgebra A B) :
    SuperAlgebraSet A B ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  (XBOOLE_0.empty_iff (MSUALG_2.code B)).mp
    (h0 ▸ mem_SuperAlgebraSet_iff.mpr ⟨B, hAB, rfl, th17 B⟩)

/-- Cluster registration: existence of a non-empty free `MSAlgebra` over a non-empty non-void signature. -/
theorem exists_nonempty_free_MSAlgebra {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    ∃ A : MSUALG_1.MSAlgebra S, MSUALG_1.isNonEmpty A.toManySorted ∧ MSAFREE.isFreeMSAlgebra hSne A := by
  let X := PBOOLE.msLambda S.carrier (fun _ => TARSKI.singleton (∅ : TarskiSet.{u}))
  have hXms : PBOOLE.isManySortedSet S.carrier X := PBOOLE.msLambda_isManySortedSet _ _
  have hXne : RELAT_1.isEmptyYielding X := (PBOOLE.def13_redef hXms).mpr fun s hs => by
    rw [PBOOLE.msLambda_apply _ hs]
    intro h0
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 ∅ ∅).mpr rfl
    rw [h0] at hm; exact (XBOOLE_0.empty_iff ∅).mp hm
  exact ⟨MSAFREE.FreeMSA hSne hSnv hXms hXne,
    MSAFREE.FreeMSA_isNonEmpty hSne hSnv hXms hXne,
    MSAFREE.th17 hSne hSnv hXms hXne⟩

/-- Cluster registration: `GenMSAlg X` is finitely-generated for finite-yielding `X`. -/
private theorem GenMSAlg_of_sub {S : MSUALG_1.ManySortedSign.{u}} {A C : MSUALG_1.MSAlgebra S} {X : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAC : MSUALG_2.isMSSubAlgebra A C)
    (hXC : MSUALG_2.isMSSubset C X)
    (hXA : MSUALG_2.isMSSubset A X) :
    MSUALG_2.GenMSAlg C X hSne hXC = MSUALG_2.GenMSAlg A X hSne hXA := by
  have h1 := MSUALG_2.GenMSAlg_isMSSubAlgebra C X hSne hXC
  have h1A : MSUALG_2.isMSSubAlgebra A (MSUALG_2.GenMSAlg C X hSne hXC) := MSUALG_2.th6 h1 hAC
  have h2C : MSUALG_2.isMSSubAlgebra C (MSUALG_2.GenMSAlg A X hSne hXA) :=
    MSUALG_2.GenMSAlg_least hSne hXA hAC hXC.2
  have h2_le_1 : MSUALG_2.isMSSubAlgebra (MSUALG_2.GenMSAlg C X hSne hXC) (MSUALG_2.GenMSAlg A X hSne hXA) :=
    MSUALG_2.GenMSAlg_least hSne hXA h1A (MSUALG_2.subset_GenMSAlg C X hSne hXC)
  have h1_le_2 : MSUALG_2.isMSSubAlgebra (MSUALG_2.GenMSAlg A X hSne hXA) (MSUALG_2.GenMSAlg C X hSne hXC) :=
    MSUALG_2.GenMSAlg_least hSne hXC h2C (MSUALG_2.subset_GenMSAlg A X hSne hXA)
  exact MSUALG_2.th7 h1_le_2 h2_le_1

theorem GenMSAlg_finitelyGenerated {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {A : MSUALG_1.MSAlgebra S} {X : TarskiSet.{u}}
    (hX : MSUALG_2.isMSSubset A X) (hXfin : FINSET_1.isFiniteYielding X) :
    MSAFREE2.isFinitelyGenerated hSne (MSUALG_2.GenMSAlg A X hSne hX) := by
  unfold MSAFREE2.isFinitelyGenerated
  have hSnv' : S.carrier' ≠ (∅ : TarskiSet.{u}) := hSnv
  open Classical in
  rw [ite_eq_left hSnv']
  have hG := MSUALG_2.GenMSAlg_isMSSubAlgebra A X hSne hX
  have hXsub : MSUALG_2.isMSSubset (MSUALG_2.GenMSAlg A X hSne hX) X :=
    ⟨hX.1, MSUALG_2.subset_GenMSAlg A X hSne hX⟩
  have hgen : MSAFREE.isGeneratorSet hSne (MSUALG_2.GenMSAlg A X hSne hX) X :=
    ⟨hXsub, GenMSAlg_of_sub hSne hG hXsub hX⟩
  exact ⟨X, hgen, hXfin⟩

/-- Cluster registration: every non-empty `MSAlgebra` has a non-empty finitely-generated `MSSubAlgebra`. -/
theorem exists_finitelyGenerated_subalgebra {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    ∃ B : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra A B ∧
      MSUALG_1.isNonEmpty B.toManySorted ∧ MSAFREE2.isFinitelyGenerated hSne B := by
  classical
  have hAne_s : ∀ s, s ∈ S.carrier → FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) :=
    (PBOOLE.def13_redef A.sorts_ms).mp hAne
  let X := PBOOLE.msLambda S.carrier (fun s =>
    if hs : s ∈ S.carrier then TARSKI.singleton (XBOOLE_0.th7 (hAne_s s hs)).choose else (∅ : TarskiSet.{u}))
  have hXms : PBOOLE.isManySortedSet S.carrier X := PBOOLE.msLambda_isManySortedSet _ _
  have hXsub : MSUALG_2.isMSSubset A X := by
    refine ⟨hXms, fun s hs z hz => ?_⟩
    rw [PBOOLE.msLambda_apply _ hs, dite_eq_left hs] at hz
    rw [(TARSKI.def1 _ z).mp hz]
    exact (XBOOLE_0.th7 (hAne_s s hs)).choose_spec
  have hXne : RELAT_1.isEmptyYielding X := (PBOOLE.def13_redef hXms).mpr fun s hs => by
    rw [PBOOLE.msLambda_apply _ hs, dite_eq_left hs]
    intro h0
    have hm := (TARSKI.def1 (XBOOLE_0.th7 (hAne_s s hs)).choose _).mpr rfl
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  have hXfin : FINSET_1.isFiniteYielding X :=
    finiteYielding_of_apply hXms fun s hs => by
      rw [PBOOLE.msLambda_apply _ hs, dite_eq_left hs]; exact FINSET_1.singleton_isFinite _
  let B := MSUALG_2.GenMSAlg A X hSne hXsub
  have hBne : MSUALG_1.isNonEmpty B.toManySorted := (PBOOLE.def13_redef B.sorts_ms).mpr fun s hs => by
    have hXs_ne := (PBOOLE.def13_redef hXms).mp hXne s hs
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hXs_ne
    have haB : a ∈ FUNCT_1.apply B.Sorts s := MSUALG_2.subset_GenMSAlg A X hSne hXsub s hs a ha
    exact fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ haB)
  exact ⟨B, MSUALG_2.GenMSAlg_isMSSubAlgebra A X hSne hXsub, hBne,
    GenMSAlg_finitelyGenerated hSne hSnv hXsub hXfin⟩

/-- Cluster registration: every feasible `MSAlgebra` has a feasible `MSSubAlgebra`. -/
theorem exists_feasible_subalgebra {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} (hfeas : MSUALG_6.isFeasible A) :
    ∃ B : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra A B ∧ MSUALG_6.isFeasible B :=
  ⟨A, th17 A, hfeas⟩

/-- `EQUATION:21` (`Th21`) — for `C` a subalgebra of `A` and `g = h || C.Sorts`,
`h # x = g # y` whenever `x = y ∈ Args(o, C)`. -/
theorem th21 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A C U0 : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted)
    (hsub : MSUALG_2.isMSSubAlgebra A C)
    {D h g o x y : TarskiSet.{u}}
    (hD : D = C.Sorts)
    (hh : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts U0.Sorts h)
    (hg : PBOOLE.isManySortedFunctionOf S.carrier C.Sorts U0.Sorts g)
    (hgh : g = MSAFREE.msRestrict S.carrier h D)
    (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o A) (hy : y ∈ MSUALG_1.Args o C) (hxy : x = y) :
    MSUALG_3.hashApp (S := S) o h x = MSUALG_3.hashApp (S := S) o g y := by
  have _ := hsub
  subst hD; subst hgh; subst hxy
  have hAC_ne : MSUALG_1.Args o C ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hy)
  have hAA_ne : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have hAU_ne : MSUALG_1.Args o U0 ≠ (∅ : TarskiSet.{u}) := Args_nonEmpty hSne hU0ne ho
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hh hx hAA_ne hAU_ne,
      MSUALG_3.hashApp_eq_msApp hSne ho hg hy hAC_ne hAU_ne]
  have hf1 := MSUALG_3.msApp_isFunction (S := S) o h x
  have hf2 := MSUALG_3.msApp_isFunction (S := S) o (MSAFREE.msRestrict S.carrier h C.Sorts) x
  have hd1 : RELAT_1.dom (MSUALG_3.msApp (S := S) o h x) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
    (PBOOLE.msLambda_isManySortedSet _ _).2
  have hd2 : RELAT_1.dom (MSUALG_3.msApp (S := S) o (MSAFREE.msRestrict S.carrier h C.Sorts) x) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := (PBOOLE.msLambda_isManySortedSet _ _).2
  refine FUNCT_1.th2 hf1 hf2 (hd1.trans hd2.symm) fun n hn => ?_
  have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hd1 ▸ hn
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
  rw [MSUALG_3.def6 hnar, MSUALG_3.def6 hnar, MSAFREE.msRestrict_apply hsn]
  have h1 := PRALG_2.th3 (U0 := C) hSne ho
  rw [h1.1] at hy
  obtain ⟨k, _, hkeq, _, hkv⟩ := (CARD_3.def5 (FUNCT_1.comp_isFunction ha_fs.1.1 C.sorts_ms.1) x).mp hy
  have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply C.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
    have hkn := hkv n (h1.2.1.symm ▸ hnar)
    rw [FUNCT_1.th13 ha_fs.1.1.2 C.sorts_ms.1.2 hnar] at hkn; rwa [← hkeq] at hkn
  exact (FUNCT_1.th49 (hh.2 _ hsn).1.1.2 hxn).symm

/-- `EQUATION:22` (`Th22`) — restricting a homomorphism `h : A → U0` to a feasible subalgebra `C` of `A`
yields a homomorphism `g : C → U0`. -/
theorem th22 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A C U0 : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted)
    (hfeasC : MSUALG_6.isFeasible C)
    (hsub : MSUALG_2.isMSSubAlgebra A C)
    {D h g : TarskiSet.{u}}
    (hD : D = C.Sorts)
    (hh : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts U0.Sorts h)
    (hhom : MSUALG_3.isHomomorphism A U0 h)
    (hg : PBOOLE.isManySortedFunctionOf S.carrier C.Sorts U0.Sorts g)
    (hgh : g = MSAFREE.msRestrict S.carrier h D) :
    MSUALG_3.isHomomorphism C U0 g := by
  intro o ho hAC_ne x hx
  have hxA : x ∈ MSUALG_1.Args o A := th18 hSne hsub ho hx
  have hAA_ne : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hxA)
  have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hdenC_mem : FUNCT_1.apply (MSUALG_1.Den o C) x ∈ FUNCT_1.apply C.Sorts (MSUALG_1.theResultSortOf S o) := by
    have hDen_fn := C.charact_msf.2 o ho
    have hRes := MSUALG_1.Result_eq (A := C) hSne ho
    unfold MSUALG_1.Result at hRes
    have h5 := FUNCT_2.th5 hDen_fn (hfeasC o ho hAC_ne) hx
    rwa [hRes] at h5
  have h21 := th21 hSne hU0ne hsub hD hh hg hgh ho hxA hx rfl
  rw [← h21, hgh, hD, MSAFREE.msRestrict_apply hres,
      FUNCT_1.th49 (hh.2 _ hres).1.1.2 hdenC_mem,
      th19 hSne hsub ho hx, hhom o ho hAA_ne x hxA]

/-- Helper: two homomorphisms `h1, h2 : W → U1` that agree on a generator set `G` of `W` are equal. -/
private theorem hom_eq_on_gen {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {W U1 : MSUALG_1.MSAlgebra S}
    (hWne : MSUALG_1.isNonEmpty W.toManySorted) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    {G h1 h2 : TarskiSet.{u}}
    (hG : MSAFREE.isGeneratorSet hSne W G)
    (hh1 : PBOOLE.isManySortedFunctionOf S.carrier W.Sorts U1.Sorts h1)
    (hh2 : PBOOLE.isManySortedFunctionOf S.carrier W.Sorts U1.Sorts h2)
    (hhom1 : MSUALG_3.isHomomorphism W U1 h1) (hhom2 : MSUALG_3.isHomomorphism W U1 h2)
    (heqG : ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply G s →
      FUNCT_1.apply (FUNCT_1.apply h1 s) x = FUNCT_1.apply (FUNCT_1.apply h2 s) x) :
    h1 = h2 := by
  let E := PBOOLE.msLambda S.carrier (fun s =>
    AXIOMS.sep (FUNCT_1.apply W.Sorts s) (fun x =>
      FUNCT_1.apply (FUNCT_1.apply h1 s) x = FUNCT_1.apply (FUNCT_1.apply h2 s) x))
  have hEms : PBOOLE.isManySortedSet S.carrier E := PBOOLE.msLambda_isManySortedSet _ _
  have hEsub : MSUALG_2.isMSSubset W E := ⟨hEms, fun s hs x hx => by
    rw [PBOOLE.msLambda_apply _ hs] at hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).1⟩
  have hGE : PBOOLE.isManySortedSubset S.carrier E G := ⟨hG.1.1, fun s hs x hx => by
    rw [PBOOLE.msLambda_apply _ hs]
    exact (AXIOMS.sep_iff _ _ x).mpr ⟨hG.1.2 s hs x hx, heqG s hs x hx⟩⟩
  have hEcl : MSUALG_2.isOpersClosed W E := by
    intro o ho z hz
    have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    have hRes_E : FUNCT_1.apply (RELAT_1.comp S.ResultSort E) o = FUNCT_1.apply E (MSUALG_1.theResultSortOf S o) := by
      rw [FUNCT_1.th13 S.resultSort_fn.1.1.2 hEms.1.2 ((S.resultSort_fn.2.1 hSne).symm ▸ ho)]; rfl
    rw [hRes_E]
    have hrestr_fn : FUNCT_1.isFunction (RELAT_1.restrict (MSUALG_1.Den o W)
        (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier E)) o)) :=
      FUNCT_1.restrict_isFunction (W.charact_msf.2 o ho).1.1
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hrestr_fn.2).mp hz
    have hx_pair := RELAT_1.th57.mp hxdom
    have hx : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier E)) o := hx_pair.1
    unfold MSUALG_1.Den; rw [FUNCT_1.th49 (W.charact_msf.2 o ho).1.1.2 hx]; change FUNCT_1.apply (MSUALG_1.Den o W) x ∈ _
    have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have h1W := PRALG_2.th3 (U0 := W) hSne ho
    have hxW : x ∈ MSUALG_1.Args o W := MSUALG_2.th2 hEsub.1 W.sorts_ms hEsub.2 ho x hx
    have hAW_ne : MSUALG_1.Args o W ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hxW)
    have hAU_ne : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := Args_nonEmpty hSne hU1ne ho
    have hden_mem : FUNCT_1.apply (MSUALG_1.Den o W) x ∈ FUNCT_1.apply W.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hResW := MSUALG_1.Result_eq (A := W) hSne ho
      unfold MSUALG_1.Result at hResW
      have h5 := FUNCT_2.th5 (W.charact_msf.2 o ho)
        (by rw [hResW]; exact (PBOOLE.def13_redef W.sorts_ms).mp hWne _ hres) hxW
      rwa [hResW] at h5
    rw [PBOOLE.msLambda_apply _ hres]
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hden_mem, ?_⟩
    rw [hhom1 o ho hAW_ne x hxW, hhom2 o ho hAW_ne x hxW]
    have hhash_eq : MSUALG_3.hashApp (S := S) o h1 x = MSUALG_3.hashApp (S := S) o h2 x := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hh1 hxW hAW_ne hAU_ne,
          MSUALG_3.hashApp_eq_msApp hSne ho hh2 hxW hAW_ne hAU_ne]
      refine FUNCT_1.th2 (MSUALG_3.msApp_isFunction o h1 x) (MSUALG_3.msApp_isFunction o h2 x)
        ((MSUALG_3.msApp_dom o h1 x).trans (MSUALG_3.msApp_dom o h2 x).symm)
        fun n hn => ?_
      have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := MSUALG_3.msApp_dom _ _ _ ▸ hn
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
      rw [MSUALG_3.def6 hnar, MSUALG_3.def6 hnar]
      have hce := FUNCT_1.comp_isFunction ha_fs.1.1 hEms.1
      have hdom_ce : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) E) = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        apply TARSKI.th1; intro k
        rw [FUNCT_1.th11 ha_fs.1.1.2]
        exact ⟨fun h => h.1, fun hk => ⟨hk, hEms.2.symm ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      obtain ⟨kg, _, hkeq, _, hkv⟩ := (CARD_3.def5 hce x).mp (MSUALG_2.msArgs_eq (A := E) ho ▸ hx)
      have hxn_E : FUNCT_1.apply x n ∈ FUNCT_1.apply E (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
        have hkn := hkv n (hdom_ce.symm ▸ hnar)
        rw [FUNCT_1.th13 ha_fs.1.1.2 hEms.1.2 hnar] at hkn; rwa [← hkeq] at hkn
      rw [PBOOLE.msLambda_apply _ hsn] at hxn_E
      exact ((AXIOMS.sep_iff _ _ _).mp hxn_E).2
    rw [hhash_eq]
  have hE_eq_W : E = W.Sorts := by
    have hsubAlg := MSUALG_2.restrictAlg_isMSSubAlgebra W E hEsub hEcl
    have hle := MSUALG_2.GenMSAlg_least hSne hG.1 hsubAlg hGE.2
    rw [hG.2] at hle
    exact ms_ext hEms W.sorts_ms fun s hs => XBOOLE_0.def10.mpr ⟨hEsub.2 s hs, hle.1.2 s hs⟩
  refine ms_ext hh1.1 hh2.1 fun s hs => ?_
  have hU1s_ne := (PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs
  refine FUNCT_1.th2 (hh1.2 s hs).1.1 (hh2.2 s hs).1.1
    (((hh1.2 s hs).2.1 hU1s_ne).trans ((hh2.2 s hs).2.1 hU1s_ne).symm) fun x hx => ?_
  have hxW : x ∈ FUNCT_1.apply W.Sorts s := ((hh1.2 s hs).2.1 hU1s_ne) ▸ hx
  have hxE : x ∈ FUNCT_1.apply E s := hE_eq_W.symm ▸ hxW
  rw [PBOOLE.msLambda_apply _ hs] at hxE
  exact ((AXIOMS.sep_iff _ _ x).mp hxE).2

/-- `EQUATION:23` (`Th23`) — if `f : U0 → B` is a homomorphism with `H ⊆ f.:.:G`
for a generator set `H` of `B`, then `f` is an epimorphism. -/
theorem th23 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U0 B : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted) (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    {G H f : TarskiSet.{u}}
    (hG : MSAFREE.isGeneratorSet hSne U0 G)
    (hH : MSAFREE.isGeneratorSet hSne B H)
    (hf : PBOOLE.isManySortedFunctionOf S.carrier U0.Sorts B.Sorts f)
    (hsub : PBOOLE.isManySortedSubset S.carrier (PBOOLE.msImage S.carrier f G) H)
    (hhom : MSUALG_3.isHomomorphism U0 B f) :
    MSUALG_3.isEpimorphism U0 B f := by
  refine ⟨hhom, ?_⟩
  let Im := PBOOLE.msImage S.carrier f U0.Sorts
  have hIm_ms := PBOOLE.msImage_isManySortedSet S.carrier f U0.Sorts
  have hIm_sub : MSUALG_2.isMSSubset B Im := th7 hf
  have hH_Im : PBOOLE.isManySortedSubset S.carrier Im H := ⟨hH.1.1, fun s hs y hy => by
    have hyG := hsub.2 s hs y hy
    rw [PBOOLE.def20 hs] at hyG ⊢
    obtain ⟨x, hxd, hxG, rfl⟩ := (FUNCT_1.def6 (hf.2 s hs).1.1.2).mp hyG
    exact (FUNCT_1.def6 (hf.2 s hs).1.1.2).mpr ⟨x, hxd, hG.1.2 s hs x hxG, rfl⟩⟩
  have hIm_cl : MSUALG_2.isOpersClosed B Im := by
    intro o ho z hz
    have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    have hRes_Im : FUNCT_1.apply (RELAT_1.comp S.ResultSort Im) o = FUNCT_1.apply Im (MSUALG_1.theResultSortOf S o) := by
      rw [FUNCT_1.th13 S.resultSort_fn.1.1.2 hIm_ms.1.2 ((S.resultSort_fn.2.1 hSne).symm ▸ ho)]; rfl
    rw [hRes_Im]
    have hrestr_fn : FUNCT_1.isFunction (RELAT_1.restrict (MSUALG_1.Den o B)
        (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier Im)) o)) :=
      FUNCT_1.restrict_isFunction (B.charact_msf.2 o ho).1.1
    obtain ⟨y, hydom, rfl⟩ := (FUNCT_1.def3 hrestr_fn.2).mp hz
    have hy_pair := RELAT_1.th57.mp hydom
    have hy : y ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier Im)) o := hy_pair.1
    unfold MSUALG_1.Den; rw [FUNCT_1.th49 (B.charact_msf.2 o ho).1.1.2 hy]; change FUNCT_1.apply (MSUALG_1.Den o B) y ∈ _
    have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have hcIm := FUNCT_1.comp_isFunction ha_fs.1.1 hIm_ms.1
    have hdom_Im : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) Im) = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      apply TARSKI.th1; intro k
      rw [FUNCT_1.th11 ha_fs.1.1.2]
      exact ⟨fun h => h.1, fun hk => ⟨hk, hIm_ms.2.symm ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
    have hyn_mem : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
        FUNCT_1.apply y n ∈ FUNCT_1.apply Im (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
      intro n hnar
      obtain ⟨yg, _, hyeq, _, hyv⟩ := (CARD_3.def5 hcIm y).mp (MSUALG_2.msArgs_eq (A := Im) ho ▸ hy)
      have hkn := hyv n (hdom_Im.symm ▸ hnar)
      rw [FUNCT_1.th13 ha_fs.1.1.2 hIm_ms.1.2 hnar] at hkn; rwa [← hyeq] at hkn
    classical
    let xAt : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      if hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then
        let sn := FUNCT_1.apply (MSUALG_1.theArityOf S o) n
        let hsn : sn ∈ S.carrier := ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)
        ((FUNCT_1.def6 (hf.2 sn hsn).1.1.2).mp (PBOOLE.def20 hsn ▸ hyn_mem n hn)).choose
      else (∅ : TarskiSet.{u})
    obtain ⟨x, hxfn, hxdom, hxval⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom (MSUALG_1.theArityOf S o)) xAt
    have h1 := PRALG_2.th3 (U0 := U0) hSne ho
    have hxU : x ∈ MSUALG_1.Args o U0 := by
      rw [h1.1]
      refine (CARD_3.def5 (FUNCT_1.comp_isFunction ha_fs.1.1 U0.sorts_ms.1) x).mpr
        ⟨x, hxfn, rfl, hxdom.trans h1.2.1.symm, fun n hn => ?_⟩
      have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h1.2.1 ▸ hn
      rw [FUNCT_1.th13 ha_fs.1.1.2 U0.sorts_ms.1.2 hnar, hxval n hnar]
      change (if hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then _ else _) ∈ _
      rw [dite_eq_left hnar]
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
      exact ((FUNCT_1.def6 (hf.2 _ hsn).1.1.2).mp (PBOOLE.def20 hsn ▸ hyn_mem n hnar)).choose_spec.2.1
    have hAU_ne : MSUALG_1.Args o U0 ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hxU)
    have hAB_ne : MSUALG_1.Args o B ≠ (∅ : TarskiSet.{u}) := Args_nonEmpty hSne hBne ho
    have hfx_eq_y : MSUALG_3.hashApp (S := S) o f x = y := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hf hxU hAU_ne hAB_ne]
      have hyB : y ∈ MSUALG_1.Args o B := MSUALG_2.th2 hIm_ms B.sorts_ms hIm_sub.2 ho y hy
      have h2 := PRALG_2.th3 (U0 := B) hSne ho
      rw [h2.1] at hyB
      obtain ⟨yg, hyfn, hyeq, hydom, _⟩ := (CARD_3.def5 (FUNCT_1.comp_isFunction ha_fs.1.1 B.sorts_ms.1) y).mp hyB
      rw [hyeq]
      refine FUNCT_1.th2 (MSUALG_3.msApp_isFunction o f x) hyfn
        ((PBOOLE.msLambda_isManySortedSet _ _).2.trans (hydom.trans h2.2.1).symm) fun n hn => ?_
      have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := MSUALG_3.msApp_dom _ _ _ ▸ hn
      rw [MSUALG_3.def6 hnar, hxval n hnar, ← hyeq]
      change FUNCT_1.apply _ (if hn' : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then _ else _) = _
      rw [dite_eq_left hnar]
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
      exact ((FUNCT_1.def6 (hf.2 _ hsn).1.1.2).mp (PBOOLE.def20 hsn ▸ hyn_mem n hnar)).choose_spec.2.2.symm
    have hden_eq : FUNCT_1.apply (MSUALG_1.Den o B) y =
        FUNCT_1.apply (FUNCT_1.apply f (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o U0) x) := by
      rw [← hfx_eq_y, hhom o ho hAU_ne x hxU]
    have hdenU_mem : FUNCT_1.apply (MSUALG_1.Den o U0) x ∈ FUNCT_1.apply U0.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hResU := MSUALG_1.Result_eq (A := U0) hSne ho
      unfold MSUALG_1.Result at hResU
      have h5 := FUNCT_2.th5 (U0.charact_msf.2 o ho)
        (by rw [hResU]; exact (PBOOLE.def13_redef U0.sorts_ms).mp hU0ne _ hres) hxU
      rwa [hResU] at h5
    rw [PBOOLE.def20 hres, hden_eq]
    have hdom_f := (hf.2 _ hres).2.1 ((PBOOLE.def13_redef B.sorts_ms).mp hBne _ hres)
    exact (FUNCT_1.def6 (hf.2 _ hres).1.1.2).mpr ⟨_, hdom_f.symm ▸ hdenU_mem, hdenU_mem, rfl⟩
  have hIm_eq_B : Im = B.Sorts := by
    have hsubAlg := MSUALG_2.restrictAlg_isMSSubAlgebra B Im hIm_sub hIm_cl
    have hle := MSUALG_2.GenMSAlg_least hSne hH.1 hsubAlg hH_Im.2
    rw [hH.2] at hle
    exact ms_ext hIm_ms B.sorts_ms fun s hs =>
      XBOOLE_0.def10.mpr ⟨hIm_sub.2 s hs, hle.1.2 s hs⟩
  intro s hs
  have hdom_f := (hf.2 s hs).2.1 ((PBOOLE.def13_redef B.sorts_ms).mp hBne s hs)
  rw [← RELAT_1.th113, hdom_f, ← PBOOLE.def20 hs]; exact congrArg (fun M => FUNCT_1.apply M s) hIm_eq_B

/-- `EQUATION:24` (`Th24`) — projectivity of free algebras: if `W` is free, `F : U0 → U1` is an
epimorphism, and `G : W → U1` is a homomorphism, then there is a homomorphism `H : W → U0`
with `G = F ** H`. -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {W U0 U1 : MSUALG_1.MSAlgebra S}
    (hWne : MSUALG_1.isNonEmpty W.toManySorted)
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted)
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (hWfree : MSAFREE.isFreeMSAlgebra hSne W)
    {F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf S.carrier U0.Sorts U1.Sorts F)
    (hFepi : MSUALG_3.isEpimorphism U0 U1 F)
    (hG : PBOOLE.isManySortedFunctionOf S.carrier W.Sorts U1.Sorts G)
    (hGhom : MSUALG_3.isHomomorphism W U1 G) :
    ∃ H, PBOOLE.isManySortedFunctionOf S.carrier W.Sorts U0.Sorts H ∧
      MSUALG_3.isHomomorphism W U0 H ∧ G = PBOOLE.msComp F H := by
  classical
  obtain ⟨A, hAgen, hAfree⟩ := hWfree
  let fAt : TarskiSet.{u} → TarskiSet.{u} := fun s =>
    if hs : s ∈ S.carrier then
      PBOOLE.msLambda (FUNCT_1.apply A s) (fun x =>
        if hx : x ∈ FUNCT_1.apply A s then
          let y := FUNCT_1.apply (FUNCT_1.apply G s) x
          have hy : y ∈ RELAT_1.rng (FUNCT_1.apply F s) := by
            rw [hFepi.2 s hs]
            exact FUNCT_2.th5 (hG.2 s hs) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs) (hAgen.1.2 s hs x hx)
          ((FUNCT_1.def3 (hF.2 s hs).1.1.2).mp hy).choose
        else (∅ : TarskiSet.{u}))
    else (∅ : TarskiSet.{u})
  let f := PBOOLE.msLambda S.carrier fAt
  have hf_of : PBOOLE.isManySortedFunctionOf S.carrier A U0.Sorts f := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun s hs => ?_⟩
    rw [PBOOLE.msLambda_apply _ hs]
    change FUNCT_2.isFunctionOf (if hs' : s ∈ S.carrier then _ else _) _ _
    rw [dite_eq_left hs]
    let g_s : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      if hx : x ∈ FUNCT_1.apply A s then
        let hy : FUNCT_1.apply (FUNCT_1.apply G s) x ∈ RELAT_1.rng (FUNCT_1.apply F s) := by
          rw [hFepi.2 s hs]
          exact FUNCT_2.th5 (hG.2 s hs) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs) (hAgen.1.2 s hs x hx)
        ((FUNCT_1.def3 (hF.2 s hs).1.1.2).mp hy).choose
      else (∅ : TarskiSet.{u})
    have hms := PBOOLE.msLambda_isManySortedSet (FUNCT_1.apply A s) g_s
    have hU0s_ne := (PBOOLE.def13_redef U0.sorts_ms).mp hU0ne s hs
    have hFdom := (hF.2 s hs).2.1 ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs)
    refine ⟨⟨hms.1, fun p hp => ?_⟩, fun _ => hms.2, fun h0 => False.elim (hU0s_ne h0)⟩
    obtain ⟨x, a, heq⟩ := hms.1.1 p hp
    subst heq
    have hxA : x ∈ FUNCT_1.apply A s := hms.2 ▸ RELAT_1.pair_mem_dom hp
    have ha_eq : a = FUNCT_1.apply (PBOOLE.msLambda (FUNCT_1.apply A s) g_s) x :=
      hms.1.2 x a _ hp ((FUNCT_1.def2 (f := PBOOLE.msLambda (FUNCT_1.apply A s) g_s) (x := x)).1 (hms.2.symm ▸ hxA))
    rw [PBOOLE.msLambda_apply g_s hxA] at ha_eq
    change a = (if hx : x ∈ FUNCT_1.apply A s then _ else _) at ha_eq
    rw [dite_eq_left hxA] at ha_eq
    have hy : FUNCT_1.apply (FUNCT_1.apply G s) x ∈ RELAT_1.rng (FUNCT_1.apply F s) := by
      rw [hFepi.2 s hs]
      exact FUNCT_2.th5 (hG.2 s hs) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs) (hAgen.1.2 s hs x hxA)
    have haU0 : a ∈ FUNCT_1.apply U0.Sorts s := by
      have hdom : a ∈ RELAT_1.dom (FUNCT_1.apply F s) := by
        rw [ha_eq]; exact ((FUNCT_1.def3 (hF.2 s hs).1.1.2).mp hy).choose_spec.1
      rwa [hFdom] at hdom
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨x, a, hxA, haU0, rfl⟩
  obtain ⟨H, hH_of, hHhom, hHres⟩ := hAfree U0 hU0ne f hf_of
  have hFH_of : PBOOLE.isManySortedFunctionOf S.carrier W.Sorts U1.Sorts (PBOOLE.msComp F H) :=
    MSUALG_3.msComp_isMSFunOf hH_of hF
      ((PBOOLE.def13_redef U0.sorts_ms).mp hU0ne) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne)
  have hFH_hom : MSUALG_3.isHomomorphism W U1 (PBOOLE.msComp F H) :=
    MSUALG_3.th10 hSne hH_of hF hHhom hFepi.1 hWne hU0ne hU1ne
  have heq : G = PBOOLE.msComp F H := by
    refine hom_eq_on_gen hSne hWne hU1ne hAgen hG hFH_of hGhom hFH_hom fun s hs x hxA => ?_
    have h19 := PBOOLE.def19 F H
    have hsd : s ∈ RELAT_1.dom (PBOOLE.msComp F H) := by
      rw [h19.1, hH_of.1.2, hF.1.2]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hs, hs⟩
    rw [h19.2 s hsd]
    have hxW : x ∈ FUNCT_1.apply W.Sorts s := hAgen.1.2 s hs x hxA
    have hHdom := (hH_of.2 s hs).2.1 ((PBOOLE.def13_redef U0.sorts_ms).mp hU0ne s hs)
    rw [FUNCT_1.th13 (hH_of.2 s hs).1.1.2 (hF.2 s hs).1.1.2 (hHdom.symm ▸ hxW)]
    have hHx : FUNCT_1.apply (FUNCT_1.apply H s) x = FUNCT_1.apply (FUNCT_1.apply f s) x := by
      have hr : FUNCT_1.apply (MSAFREE.msRestrict S.carrier H A) s = FUNCT_1.apply f s :=
        congrArg (fun k => FUNCT_1.apply k s) hHres
      rw [MSAFREE.msRestrict_apply hs] at hr
      rw [← hr, FUNCT_1.th49 (hH_of.2 s hs).1.1.2 hxA]
    rw [hHx, PBOOLE.msLambda_apply _ hs]
    change FUNCT_1.apply (FUNCT_1.apply G s) x = FUNCT_1.apply (FUNCT_1.apply F s) (FUNCT_1.apply (if hs' : s ∈ S.carrier then _ else _) x)
    rw [dite_eq_left hs, PBOOLE.msLambda_apply _ hxA, dite_eq_left hxA]
    have hy : FUNCT_1.apply (FUNCT_1.apply G s) x ∈ RELAT_1.rng (FUNCT_1.apply F s) := by
      rw [hFepi.2 s hs]
      exact FUNCT_2.th5 (hG.2 s hs) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs) hxW
    exact ((FUNCT_1.def3 (hF.2 s hs).1.1.2).mp hy).choose_spec.2
  exact ⟨H, hH_of, hHhom, heq⟩

/-- `EQUATION:25` (`Th25`) — for a finite non-empty family `F` of non-empty finitely-generated
subalgebras of `A`, there exists a non-empty finitely-generated subalgebra `B` of `A`
containing every `F.i`. -/
theorem th25 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hIfin : FINSET_1.isFinite I)
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {F : TarskiSet.{u}} (hF : PRALG_2.isMSAlgebraFamily I S F)
    (hFG : ∀ i, i ∈ I → ∃ C : MSUALG_1.MSAlgebra S,
      MSUALG_2.isMSSubAlgebra A C ∧ MSUALG_1.isNonEmpty C.toManySorted ∧
      MSAFREE2.isFinitelyGenerated hSne C ∧ PRALG_2.encodeMSAlgebra C = FUNCT_1.apply F i) :
    ∃ B : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra A B ∧
      MSUALG_1.isNonEmpty B.toManySorted ∧ MSAFREE2.isFinitelyGenerated hSne B ∧
      ∀ i, i ∈ I → ∀ C : MSUALG_1.MSAlgebra S,
        PRALG_2.encodeMSAlgebra C = FUNCT_1.apply F i → MSUALG_2.isMSSubAlgebra B C := by
  classical
  have _ := hF
  have _ := hAne
  have hSnv' : S.carrier' ≠ (∅ : TarskiSet.{u}) := hSnv
  let genAt : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then
      let C := (hFG i hi).choose
      have hfgC : MSAFREE2.isFinitelyGenerated hSne C := (hFG i hi).choose_spec.2.2.1
      have hfgC' : ∃ G, MSAFREE.isGeneratorSet hSne C G ∧ FINSET_1.isFiniteYielding G := by
        unfold MSAFREE2.isFinitelyGenerated at hfgC
        rwa [ite_eq_left hSnv'] at hfgC
      hfgC'.choose
    else (∅ : TarskiSet.{u})
  let U := PBOOLE.msLambda S.carrier (fun s =>
    TARSKI.union (RELAT_1.rng (PBOOLE.msLambda I (fun i => FUNCT_1.apply (genAt i) s))))
  have hUms : PBOOLE.isManySortedSet S.carrier U := PBOOLE.msLambda_isManySortedSet _ _
  have hUsub : MSUALG_2.isMSSubset A U := by
    refine ⟨hUms, fun s hs x hx => ?_⟩
    rw [PBOOLE.msLambda_apply _ hs] at hx
    obtain ⟨Y, hxY, hY⟩ := (TARSKI.def4 _ x).mp hx
    have hL := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.apply (genAt i) s)
    obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hL.1.2).mp hY
    have hi : i ∈ I := hL.2 ▸ hid
    rw [PBOOLE.msLambda_apply _ hi] at hxY
    change x ∈ FUNCT_1.apply (if hi' : i ∈ I then _ else _) s at hxY
    rw [dite_eq_left hi] at hxY
    let C := (hFG i hi).choose
    have hAC : MSUALG_2.isMSSubAlgebra A C := (hFG i hi).choose_spec.1
    have hfgC : MSAFREE2.isFinitelyGenerated hSne C := (hFG i hi).choose_spec.2.2.1
    have hfgC' : ∃ G, MSAFREE.isGeneratorSet hSne C G ∧ FINSET_1.isFiniteYielding G := by
      unfold MSAFREE2.isFinitelyGenerated at hfgC; rwa [ite_eq_left hSnv'] at hfgC
    exact hAC.1.2 s hs x (hfgC'.choose_spec.1.1.2 s hs x hxY)
  have hUfin : FINSET_1.isFiniteYielding U :=
    finiteYielding_of_apply hUms fun s hs => by
      rw [PBOOLE.msLambda_apply _ hs]
      have hL := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.apply (genAt i) s)
      have hdom_fin : FINSET_1.isFinite (RELAT_1.dom (PBOOLE.msLambda I (fun i => FUNCT_1.apply (genAt i) s))) :=
        hL.2.symm ▸ hIfin
      have hrng_fin : FINSET_1.isFinite (RELAT_1.rng (PBOOLE.msLambda I (fun i => FUNCT_1.apply (genAt i) s))) :=
        FINSET_1.th8 hL.1 hdom_fin
      refine FINSET_1.lm3 hrng_fin fun Y hY => ?_
      obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hL.1.2).mp hY
      have hi : i ∈ I := hL.2 ▸ hid
      rw [PBOOLE.msLambda_apply _ hi]
      change FINSET_1.isFinite (FUNCT_1.apply (if hi' : i ∈ I then _ else _) s)
      rw [dite_eq_left hi]
      let C := (hFG i hi).choose
      have hfgC : MSAFREE2.isFinitelyGenerated hSne C := (hFG i hi).choose_spec.2.2.1
      have hfgC' : ∃ G, MSAFREE.isGeneratorSet hSne C G ∧ FINSET_1.isFiniteYielding G := by
        unfold MSAFREE2.isFinitelyGenerated at hfgC; rwa [ite_eq_left hSnv'] at hfgC
      exact apply_of_finiteYielding hfgC'.choose_spec.1.1.1 hfgC'.choose_spec.2 hs
  let B := MSUALG_2.GenMSAlg A U hSne hUsub
  have hAB : MSUALG_2.isMSSubAlgebra A B := MSUALG_2.GenMSAlg_isMSSubAlgebra A U hSne hUsub
  have hBfg : MSAFREE2.isFinitelyGenerated hSne B := GenMSAlg_finitelyGenerated hSne hSnv hUsub hUfin
  have hBi : ∀ i, i ∈ I → ∀ C : MSUALG_1.MSAlgebra S,
      PRALG_2.encodeMSAlgebra C = FUNCT_1.apply F i → MSUALG_2.isMSSubAlgebra B C := by
    intro i hi C hCi
    have hCeq : C = (hFG i hi).choose :=
      PRALG_2.encodeMSAlgebra_inj (hCi.trans (hFG i hi).choose_spec.2.2.2.symm)
    subst hCeq
    let C0 := (hFG i hi).choose
    have hAC0 : MSUALG_2.isMSSubAlgebra A C0 := (hFG i hi).choose_spec.1
    have hfgC : MSAFREE2.isFinitelyGenerated hSne C0 := (hFG i hi).choose_spec.2.2.1
    have hfgC' : ∃ G, MSAFREE.isGeneratorSet hSne C0 G ∧ FINSET_1.isFiniteYielding G := by
      unfold MSAFREE2.isFinitelyGenerated at hfgC; rwa [ite_eq_left hSnv'] at hfgC
    let Gi := hfgC'.choose
    have hGi_sub_U : PBOOLE.isManySortedSubset S.carrier U Gi := by
      refine ⟨hfgC'.choose_spec.1.1.1, fun s hs x hx => ?_⟩
      rw [PBOOLE.msLambda_apply _ hs]
      have hL := PBOOLE.msLambda_isManySortedSet I (fun j => FUNCT_1.apply (genAt j) s)
      have hY_mem : FUNCT_1.apply (genAt i) s ∈ RELAT_1.rng (PBOOLE.msLambda I (fun j => FUNCT_1.apply (genAt j) s)) :=
        (FUNCT_1.def3 hL.1.2).mpr ⟨i, hL.2.symm ▸ hi, (PBOOLE.msLambda_apply (fun j => FUNCT_1.apply (genAt j) s) hi).symm⟩
      have hx' : x ∈ FUNCT_1.apply (genAt i) s := by
        change x ∈ FUNCT_1.apply (if hi' : i ∈ I then _ else _) s; rw [dite_eq_left hi]; exact hx
      exact (TARSKI.def4 _ x).mpr ⟨FUNCT_1.apply (genAt i) s, hx', hY_mem⟩
    have hGi_sub_A : MSUALG_2.isMSSubset A Gi := ⟨hfgC'.choose_spec.1.1.1, fun s hs x hx => hUsub.2 s hs x (hGi_sub_U.2 s hs x hx)⟩
    have hGi_sub_B : MSUALG_2.isMSSubset B Gi := ⟨hfgC'.choose_spec.1.1.1, fun s hs x hx =>
      MSUALG_2.subset_GenMSAlg A U hSne hUsub s hs x (hGi_sub_U.2 s hs x hx)⟩
    have hGen_eq : MSUALG_2.GenMSAlg A Gi hSne hGi_sub_A = C0 :=
      (GenMSAlg_of_sub hSne hAC0 hfgC'.choose_spec.1.1 hGi_sub_A).symm.trans hfgC'.choose_spec.1.2
    have hle := MSUALG_2.GenMSAlg_least hSne hGi_sub_A hAB hGi_sub_B.2
    rwa [hGen_eq] at hle
  have hBne : MSUALG_1.isNonEmpty B.toManySorted := by
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hIne
    let C0 := (hFG i0 hi0).choose
    have hBC0 := hBi i0 hi0 C0 (hFG i0 hi0).choose_spec.2.2.2
    have hC0ne := (hFG i0 hi0).choose_spec.2.1
    refine (PBOOLE.def13_redef B.sorts_ms).mpr fun s hs => ?_
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef C0.sorts_ms).mp hC0ne s hs)
    exact fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ hBC0.1.2 s hs a ha)
  exact ⟨B, hAB, hBne, hBfg, hBi⟩

/-- `EQUATION:26` (`Th26`) — any two non-empty finitely-generated subalgebras `A, B` of `U0`
are contained in a common non-empty finitely-generated subalgebra `M` of `U0`. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 A B : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted)
    (hAU0 : MSUALG_2.isMSSubAlgebra U0 A) (hBU0 : MSUALG_2.isMSSubAlgebra U0 B)
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hAfg : MSAFREE2.isFinitelyGenerated hSne A) (hBfg : MSAFREE2.isFinitelyGenerated hSne B) :
    ∃ M : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra U0 M ∧
      MSUALG_1.isNonEmpty M.toManySorted ∧ MSAFREE2.isFinitelyGenerated hSne M ∧
      MSUALG_2.isMSSubAlgebra M A ∧ MSUALG_2.isMSSubAlgebra M B := by
  have _ := hU0ne
  have _ := hBne
  have hSnv' : S.carrier' ≠ (∅ : TarskiSet.{u}) := hSnv
  unfold MSAFREE2.isFinitelyGenerated at hAfg hBfg
  open Classical in
  rw [ite_eq_left hSnv'] at hAfg hBfg
  obtain ⟨GA, hGAgen, hGAfin⟩ := hAfg
  obtain ⟨GB, hGBgen, hGBfin⟩ := hBfg
  let U := PBOOLE.msLambda S.carrier (fun s => FUNCT_1.apply GA s ∪ FUNCT_1.apply GB s)
  have hUms : PBOOLE.isManySortedSet S.carrier U := PBOOLE.msLambda_isManySortedSet _ _
  have hUsub : MSUALG_2.isMSSubset U0 U := ⟨hUms, fun s hs x hx => by
    rw [PBOOLE.msLambda_apply _ hs] at hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact hAU0.1.2 s hs x (hGAgen.1.2 s hs x h1)
    · exact hBU0.1.2 s hs x (hGBgen.1.2 s hs x h2)⟩
  have hUfin : FINSET_1.isFiniteYielding U :=
    finiteYielding_of_apply hUms fun s hs => by
      rw [PBOOLE.msLambda_apply _ hs]
      exact FINSET_1.union_isFinite
        (apply_of_finiteYielding hGAgen.1.1 hGAfin hs)
        (apply_of_finiteYielding hGBgen.1.1 hGBfin hs)
  let M := MSUALG_2.GenMSAlg U0 U hSne hUsub
  have hMU0 := MSUALG_2.GenMSAlg_isMSSubAlgebra U0 U hSne hUsub
  have hMfg := GenMSAlg_finitelyGenerated hSne hSnv hUsub hUfin
  have hGA_U0 : MSUALG_2.isMSSubset U0 GA := ⟨hGAgen.1.1, fun s hs x hx => hAU0.1.2 s hs x (hGAgen.1.2 s hs x hx)⟩
  have hGB_U0 : MSUALG_2.isMSSubset U0 GB := ⟨hGBgen.1.1, fun s hs x hx => hBU0.1.2 s hs x (hGBgen.1.2 s hs x hx)⟩
  have hGA_M : MSUALG_2.isMSSubset M GA := ⟨hGAgen.1.1, fun s hs x hx =>
    MSUALG_2.subset_GenMSAlg U0 U hSne hUsub s hs x
      (by rw [PBOOLE.msLambda_apply _ hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))⟩
  have hGB_M : MSUALG_2.isMSSubset M GB := ⟨hGBgen.1.1, fun s hs x hx =>
    MSUALG_2.subset_GenMSAlg U0 U hSne hUsub s hs x
      (by rw [PBOOLE.msLambda_apply _ hs]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx))⟩
  have hMA : MSUALG_2.isMSSubAlgebra M A := by
    have hle := MSUALG_2.GenMSAlg_least hSne hGA_U0 hMU0 hGA_M.2
    rwa [(GenMSAlg_of_sub hSne hAU0 hGAgen.1 hGA_U0).symm.trans hGAgen.2] at hle
  have hMB : MSUALG_2.isMSSubAlgebra M B := by
    have hle := MSUALG_2.GenMSAlg_least hSne hGB_U0 hMU0 hGB_M.2
    rwa [(GenMSAlg_of_sub hSne hBU0 hGBgen.1 hGB_U0).symm.trans hGBgen.2] at hle
  have hMne : MSUALG_1.isNonEmpty M.toManySorted := (PBOOLE.def13_redef M.sorts_ms).mpr fun s hs => by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef A.sorts_ms).mp hAne s hs)
    exact fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ hMA.1.2 s hs a ha)
  exact ⟨M, hMU0, hMne, hMfg, hMA, hMB⟩


/-- Helper: `Den o B` agrees with `Den o A` on `Args o B` when `B` is a subalgebra of `A`. -/
private theorem Den_subalgebra_apply {S : MSUALG_1.ManySortedSign.{u}}
    {A B : MSUALG_1.MSAlgebra S} (hBA : MSUALG_2.isMSSubAlgebra A B)
    {o x : TarskiSet.{u}} (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o B) :
    FUNCT_1.apply (MSUALG_1.Den o B) x = FUNCT_1.apply (MSUALG_1.Den o A) x := by
  have hD : MSUALG_1.Den o B = MSUALG_2.operRestrict A B.Sorts o := by
    unfold MSUALG_1.Den
    rw [hBA.2.2, MSUALG_2.def8 ho]
  rw [hD]
  unfold MSUALG_2.operRestrict
  exact FUNCT_1.th49 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := A) ho)).2 hx

/-- Helper: for any `a ∈ AG.Sorts.s`, there exists a non-empty finitely-generated subalgebra of `AG`
containing `a` in sort `s`. -/
private theorem exists_fg_subalg_containing {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {AG : MSUALG_1.MSAlgebra S} (hAGne : MSUALG_1.isNonEmpty AG.toManySorted)
    {s a : TarskiSet.{u}} (hs : s ∈ S.carrier) (ha : a ∈ FUNCT_1.apply AG.Sorts s) :
    ∃ A : MSUALG_1.MSAlgebra S, MSUALG_2.isMSSubAlgebra AG A ∧
      MSUALG_1.isNonEmpty A.toManySorted ∧ MSAFREE2.isFinitelyGenerated hSne A ∧
      a ∈ FUNCT_1.apply A.Sorts s := by
  obtain ⟨A0, hA0sub, hA0ne, hA0fg⟩ := exists_finitelyGenerated_subalgebra hSne hSnv hAGne
  have hSnv' : S.carrier' ≠ (∅ : TarskiSet.{u}) := hSnv
  unfold MSAFREE2.isFinitelyGenerated at hA0fg
  open Classical in
  rw [ite_eq_left hSnv'] at hA0fg
  obtain ⟨G0, hG0gen, hG0fin⟩ := hA0fg
  let G := PBOOLE.msLambda S.carrier (fun t =>
    if t = s then FUNCT_1.apply G0 t ∪ TARSKI.singleton a else FUNCT_1.apply G0 t)
  have hGms : PBOOLE.isManySortedSet S.carrier G := PBOOLE.msLambda_isManySortedSet _ _
  have hGsub : MSUALG_2.isMSSubset AG G := ⟨hGms, fun t ht x hx => by
    rw [PBOOLE.msLambda_apply _ ht] at hx
    by_cases hts : t = s
    · rw [ite_eq_left hts] at hx
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
      · exact hA0sub.1.2 t ht x (hG0gen.1.2 t ht x h1)
      · rw [(TARSKI.singleton_iff a x).mp h2, hts]; exact ha
    · rw [ite_eq_right hts] at hx
      exact hA0sub.1.2 t ht x (hG0gen.1.2 t ht x hx)⟩
  have hGfin : FINSET_1.isFiniteYielding G :=
    finiteYielding_of_apply hGms fun t ht => by
      rw [PBOOLE.msLambda_apply _ ht]
      by_cases hts : t = s
      · rw [ite_eq_left hts]
        exact FINSET_1.union_isFinite (apply_of_finiteYielding hG0gen.1.1 hG0fin ht)
          (FINSET_1.singleton_isFinite a)
      · rw [ite_eq_right hts]
        exact apply_of_finiteYielding hG0gen.1.1 hG0fin ht
  let A := MSUALG_2.GenMSAlg AG G hSne hGsub
  have hAsub := MSUALG_2.GenMSAlg_isMSSubAlgebra AG G hSne hGsub
  have hAfg := GenMSAlg_finitelyGenerated hSne hSnv hGsub hGfin
  have hG0_AG : MSUALG_2.isMSSubset AG G0 := ⟨hG0gen.1.1, fun t ht x hx =>
    hA0sub.1.2 t ht x (hG0gen.1.2 t ht x hx)⟩
  have hG0_A : MSUALG_2.isMSSubset A G0 := ⟨hG0gen.1.1, fun t ht x hx =>
    MSUALG_2.subset_GenMSAlg AG G hSne hGsub t ht x (by
      rw [PBOOLE.msLambda_apply _ ht]
      by_cases hts : t = s
      · rw [ite_eq_left hts]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
      · rw [ite_eq_right hts]; exact hx)⟩
  have hAA0 : MSUALG_2.isMSSubAlgebra A A0 := by
    have hle := MSUALG_2.GenMSAlg_least hSne hG0_AG hAsub hG0_A.2
    rwa [(GenMSAlg_of_sub hSne hA0sub hG0gen.1 hG0_AG).symm.trans hG0gen.2] at hle
  have hAne : MSUALG_1.isNonEmpty A.toManySorted := (PBOOLE.def13_redef A.sorts_ms).mpr fun t ht => by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef A0.sorts_ms).mp hA0ne t ht)
    exact fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hAA0.1.2 t ht x hx)
  have haA : a ∈ FUNCT_1.apply A.Sorts s :=
    MSUALG_2.subset_GenMSAlg AG G hSne hGsub s hs a (by
      rw [PBOOLE.msLambda_apply _ hs, ite_eq_left rfl]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff a a).mpr rfl)))
  exact ⟨A, hAsub, hAne, hAfg, haA⟩

/-- `EQUATION:27` (`Th27`) — every non-empty `MSAlgebra` `AG` is a homomorphic image of a
non-empty subalgebra of the direct product of its non-empty finitely-generated subalgebras. -/
theorem th27 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {AG : MSUALG_1.MSAlgebra S} (hAGne : MSUALG_1.isNonEmpty AG.toManySorted)
    {C F : TarskiSet.{u}}
    (hC : ∀ x, x ∈ C ↔ ∃ R : MSUALG_1.MSAlgebra S,
      MSUALG_2.isMSSubAlgebra AG R ∧ MSUALG_1.isNonEmpty R.toManySorted ∧
      MSAFREE2.isFinitelyGenerated hSne R ∧ x = MSUALG_2.code R)
    (hF : PRALG_2.isMSAlgebraFamily C S F)
    (hFid : ∀ c, c ∈ C → FUNCT_1.apply F c = c) :
    ∃ PS : MSUALG_1.MSAlgebra S,
      MSUALG_2.isMSSubAlgebra (PRALG_2.product C S F hSne hSnv hF) PS ∧
      MSUALG_1.isNonEmpty PS.toManySorted ∧
      ∃ BA : TarskiSet.{u},
        PBOOLE.isManySortedFunctionOf S.carrier PS.Sorts AG.Sorts BA ∧
        MSUALG_3.isEpimorphism PS AG BA := by
  have hCne : C ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨R0, hR0sub, hR0ne, hR0fg⟩ := exists_finitelyGenerated_subalgebra hSne hSnv hAGne
    intro h0
    exact (XBOOLE_0.empty_iff (MSUALG_2.code R0)).mp (h0 ▸ (hC _).mpr ⟨R0, hR0sub, hR0ne, hR0fg, rfl⟩)
  let pr := PRALG_2.product C S F hSne hSnv hF
  have hprne : MSUALG_1.isNonEmpty pr.toManySorted :=
    PRALG_3.product_isNonEmpty hSne hSnv hF
  let isFG (A : MSUALG_1.MSAlgebra S) : Prop :=
    MSUALG_2.isMSSubAlgebra AG A ∧ MSUALG_1.isNonEmpty A.toManySorted ∧
    MSAFREE2.isFinitelyGenerated hSne A
  have hcode_mem : ∀ A, isFG A → MSUALG_2.code A ∈ C := fun A hA =>
    (hC _).mpr ⟨A, hA.1, hA.2.1, hA.2.2, rfl⟩
  have hFcode : ∀ A, isFG A → PRALG_2.encodeMSAlgebra A = FUNCT_1.apply F (MSUALG_2.code A) :=
    fun A hA => (hFid _ (hcode_mem A hA)).symm
  let isEvConst (f : TarskiSet.{u}) : Prop :=
    ∃ A : MSUALG_1.MSAlgebra S, isFG A ∧
      ∀ B : MSUALG_1.MSAlgebra S, isFG B → MSUALG_2.isMSSubAlgebra B A →
        FUNCT_1.apply f (MSUALG_2.code A) = FUNCT_1.apply f (MSUALG_2.code B)
  have hlim_uniq : ∀ {f : TarskiSet.{u}} {A1 A2 : MSUALG_1.MSAlgebra S},
      isFG A1 →
      (∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A1 → FUNCT_1.apply f (MSUALG_2.code A1) = FUNCT_1.apply f (MSUALG_2.code B)) →
      isFG A2 →
      (∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A2 → FUNCT_1.apply f (MSUALG_2.code A2) = FUNCT_1.apply f (MSUALG_2.code B)) →
      FUNCT_1.apply f (MSUALG_2.code A1) = FUNCT_1.apply f (MSUALG_2.code A2) := by
    intro f A1 A2 hA1 h1 hA2 h2
    obtain ⟨M, hMsub, hMne, hMfg, hMA1, hMA2⟩ :=
      th26 hSne hSnv hAGne hA1.1 hA2.1 hA1.2.1 hA2.2.1 hA1.2.2 hA2.2.2
    have hM : isFG M := ⟨hMsub, hMne, hMfg⟩
    exact (h1 M hM hMA1).trans (h2 M hM hMA2).symm
  have hval_in_sort : ∀ {s f : TarskiSet.{u}} {A : MSUALG_1.MSAlgebra S},
      s ∈ S.carrier → f ∈ FUNCT_1.apply pr.Sorts s → isFG A →
      FUNCT_1.apply f (MSUALG_2.code A) ∈ FUNCT_1.apply A.Sorts s := by
    intro s f A hs hf hA
    have hf' : f ∈ CARD_3.product (PRALG_2.Carrier C s F) := by
      dsimp only [pr, PRALG_2.product] at hf; rwa [PRALG_2.def10 hs] at hf
    have hCms := PRALG_2.Carrier_isManySortedSet C s F
    rcases (CARD_3.def5 hCms.1 f).mp hf' with ⟨g, _, rfl, _, hgval⟩
    have hc : MSUALG_2.code A ∈ C := hcode_mem A hA
    have hv := hgval (MSUALG_2.code A) (hCms.2.symm ▸ hc)
    rwa [PRALG_2.Carrier_apply hc (hFcode A hA)] at hv
  let SOR := PBOOLE.msLambda S.carrier (fun s =>
    AXIOMS.sep (FUNCT_1.apply pr.Sorts s) isEvConst)
  have hSOR_ms : PBOOLE.isManySortedSet S.carrier SOR := PBOOLE.msLambda_isManySortedSet _ _
  have hSOR_mem : ∀ {s f : TarskiSet.{u}}, s ∈ S.carrier →
      (f ∈ FUNCT_1.apply SOR s ↔ f ∈ FUNCT_1.apply pr.Sorts s ∧ isEvConst f) := fun hs => by
    rw [PBOOLE.msLambda_apply _ hs, AXIOMS.sep_iff]
  have hSOR_sub : MSUALG_2.isMSSubset pr SOR :=
    ⟨hSOR_ms, fun s hs f hf => ((hSOR_mem hs).mp hf).1⟩
  have hex_lift : ∀ {s a : TarskiSet.{u}}, s ∈ S.carrier → a ∈ FUNCT_1.apply AG.Sorts s →
      ∃ f ∈ FUNCT_1.apply SOR s, ∃ A, isFG A ∧
        (∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A →
          FUNCT_1.apply f (MSUALG_2.code A) = FUNCT_1.apply f (MSUALG_2.code B)) ∧
        FUNCT_1.apply f (MSUALG_2.code A) = a := by
    intro s a hs ha
    obtain ⟨A, hAsub, hAne, hAfg, haA⟩ := exists_fg_subalg_containing hSne hSnv hAGne hs ha
    have hA : isFG A := ⟨hAsub, hAne, hAfg⟩
    letI := Classical.propDecidable
    let f := PBOOLE.msLambda C (fun c =>
      if _ : a ∈ FUNCT_1.apply (PRALG_2.Carrier C s F) c then a
      else if hc : c ∈ C then
        (XBOOLE_0.th7 ((PBOOLE.def13_redef (PRALG_2.Carrier_isManySortedSet C s F)).mp
          (PRALG_2.Carrier_isNonEmpty hF hs) c hc)).choose
      else (∅ : TarskiSet.{u}))
    have hf_pr : f ∈ FUNCT_1.apply pr.Sorts s := by
      dsimp only [pr, PRALG_2.product]
      rw [PRALG_2.def10 hs, CARD_3.def5 (PRALG_2.Carrier_isManySortedSet C s F).1]
      refine ⟨f, (PBOOLE.msLambda_isManySortedSet C _).1, rfl,
        (PBOOLE.msLambda_isManySortedSet C _).2.trans (PRALG_2.Carrier_isManySortedSet C s F).2.symm,
        fun c hc => ?_⟩
      have hcC : c ∈ C := (PRALG_2.Carrier_isManySortedSet C s F).2 ▸ hc
      rw [PBOOLE.msLambda_apply _ hcC]
      by_cases h1 : a ∈ FUNCT_1.apply (PRALG_2.Carrier C s F) c
      · rw [dite_eq_left h1]; exact h1
      · rw [dite_eq_right h1, dite_eq_left hcC]
        exact (XBOOLE_0.th7 ((PBOOLE.def13_redef (PRALG_2.Carrier_isManySortedSet C s F)).mp
          (PRALG_2.Carrier_isNonEmpty hF hs) c hcC)).choose_spec
    have hf_at : ∀ B, isFG B → a ∈ FUNCT_1.apply B.Sorts s → FUNCT_1.apply f (MSUALG_2.code B) = a := by
      intro B hB haB
      have hcB : MSUALG_2.code B ∈ C := hcode_mem B hB
      rw [PBOOLE.msLambda_apply _ hcB]
      have haC : a ∈ FUNCT_1.apply (PRALG_2.Carrier C s F) (MSUALG_2.code B) := by
        rw [PRALG_2.Carrier_apply hcB (hFcode B hB)]; exact haB
      exact dite_eq_left haC
    have hfA : FUNCT_1.apply f (MSUALG_2.code A) = a := hf_at A hA haA
    have hstab : ∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A →
        FUNCT_1.apply f (MSUALG_2.code A) = FUNCT_1.apply f (MSUALG_2.code B) := by
      intro B hB hBA
      rw [hfA, hf_at B hB (hBA.1.2 s hs a haA)]
    exact ⟨f, (hSOR_mem hs).mpr ⟨hf_pr, A, hA, hstab⟩, A, hA, hstab, hfA⟩
  have hstep : ∀ {o : TarskiSet.{u}} (ho : o ∈ S.carrier') {x : TarskiSet.{u}},
      x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier SOR)) o →
      ∃ M : MSUALG_1.MSAlgebra S, isFG M ∧
        (∀ B, isFG B → MSUALG_2.isMSSubAlgebra B M →
          FUNCT_1.apply (FUNCT_1.apply (MSUALG_1.Den o pr) x) (MSUALG_2.code M) =
          FUNCT_1.apply (FUNCT_1.apply (MSUALG_1.Den o pr) x) (MSUALG_2.code B)) ∧
        (∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
          ∃ A, isFG A ∧ MSUALG_2.isMSSubAlgebra M A ∧
            ∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A →
              FUNCT_1.apply (FUNCT_1.apply x n) (MSUALG_2.code A) =
              FUNCT_1.apply (FUNCT_1.apply x n) (MSUALG_2.code B)) := by
    intro o ho x hx_arg
    have hx_pr : x ∈ MSUALG_1.Args o pr :=
      MSUALG_2.th2 hSOR_ms pr.sorts_ms hSOR_sub.2 ho x hx_arg
    have hArOf := (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have hcomp_eq : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier SOR)) o =
        CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) SOR) :=
      MSUALG_2.msArgs_eq ho
    have hx_prod : x ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) SOR) := hcomp_eq ▸ hx_arg
    have hcompSOR_fun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) SOR) :=
      FUNCT_1.comp_isFunction hArOf.1.1 hSOR_ms.1
    have hcompSOR_dom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) SOR) =
        RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      apply TARSKI.extensionality; intro k
      rw [FUNCT_1.th11 hArOf.1.1.2]
      exact ⟨fun h => h.1, fun hk => ⟨hk, hSOR_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
    have hxn_SOR : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
        FUNCT_1.apply x n ∈ FUNCT_1.apply SOR (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
      intro n hn
      rcases (CARD_3.def5 hcompSOR_fun x).mp hx_prod with ⟨_, _, rfl, _, hval⟩
      have hv := hval n (hcompSOR_dom.symm ▸ hn)
      rwa [FUNCT_1.th12 hArOf.1.1.2 hSOR_ms.1.2 (hcompSOR_dom.symm ▸ hn)] at hv
    have hM_exists : ∃ M : MSUALG_1.MSAlgebra S, isFG M ∧
        ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
          ∃ A, isFG A ∧ MSUALG_2.isMSSubAlgebra M A ∧
            ∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A →
              FUNCT_1.apply (FUNCT_1.apply x n) (MSUALG_2.code A) =
              FUNCT_1.apply (FUNCT_1.apply x n) (MSUALG_2.code B) := by
      by_cases har0 : RELAT_1.dom (MSUALG_1.theArityOf S o) = (∅ : TarskiSet.{u})
      · obtain ⟨M, hMsub, hMne, hMfg⟩ := exists_finitelyGenerated_subalgebra hSne hSnv hAGne
        exact ⟨M, ⟨hMsub, hMne, hMfg⟩, fun n hn => False.elim ((XBOOLE_0.empty_iff n).mp (har0 ▸ hn))⟩
      · let J := RELAT_1.dom (MSUALG_1.theArityOf S o)
        have hJfin : FINSET_1.isFinite J := by
          obtain ⟨m, hm⟩ := hArOf.1.2
          rw [show J = FINSEQ_1.Seg m from hm.2]
          exact FINSEQ_1.seg_isFinite hm.1
        have hex_n : ∀ n, n ∈ J → ∃ A : MSUALG_1.MSAlgebra S, isFG A ∧
            ∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A →
              FUNCT_1.apply (FUNCT_1.apply x n) (MSUALG_2.code A) =
              FUNCT_1.apply (FUNCT_1.apply x n) (MSUALG_2.code B) := fun n hn => by
          have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
            hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
          exact ((hSOR_mem hsn).mp (hxn_SOR n hn)).2
        letI := Classical.propDecidable
        let FJ := PBOOLE.msLambda J (fun n =>
          if hn : n ∈ J then PRALG_2.encodeMSAlgebra (hex_n n hn).choose else (∅ : TarskiSet.{u}))
        have hFJ : PRALG_2.isMSAlgebraFamily J S FJ :=
          ⟨PBOOLE.msLambda_isManySortedSet J _, fun n hn =>
            ⟨(hex_n n hn).choose, (hex_n n hn).choose_spec.1.2.1,
              by rw [PBOOLE.msLambda_apply _ hn, dite_eq_left hn]⟩⟩
        have hFG : ∀ n, n ∈ J → ∃ A : MSUALG_1.MSAlgebra S,
            MSUALG_2.isMSSubAlgebra AG A ∧ MSUALG_1.isNonEmpty A.toManySorted ∧
            MSAFREE2.isFinitelyGenerated hSne A ∧ PRALG_2.encodeMSAlgebra A = FUNCT_1.apply FJ n :=
          fun n hn => ⟨(hex_n n hn).choose, (hex_n n hn).choose_spec.1.1,
            (hex_n n hn).choose_spec.1.2.1, (hex_n n hn).choose_spec.1.2.2,
            by rw [PBOOLE.msLambda_apply _ hn, dite_eq_left hn]⟩
        obtain ⟨M, hMsub, hMne, hMfg, hMdom⟩ := th25 hSne hSnv har0 hJfin hAGne hFJ hFG
        refine ⟨M, ⟨hMsub, hMne, hMfg⟩, fun n hn => ?_⟩
        refine ⟨(hex_n n hn).choose, (hex_n n hn).choose_spec.1,
          hMdom n hn _ (by rw [PBOOLE.msLambda_apply _ hn, dite_eq_left hn]),
          (hex_n n hn).choose_spec.2⟩
    obtain ⟨M, hM, hMstab⟩ := hM_exists
    refine ⟨M, hM, fun B hB hBM => ?_, hMstab⟩
    have hcM : MSUALG_2.code M ∈ C := hcode_mem M hM
    have hcB : MSUALG_2.code B ∈ C := hcode_mem B hB
    by_cases har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})
    · have hx0 : x = (∅ : TarskiSet.{u}) :=
        (TARSKI.singleton_iff (∅ : TarskiSet.{u}) x).mp ((PRALG_2.th4 ho har) ▸ hx_pr)
      rw [hx0]; change FUNCT_1.apply (PRALG_3.const o (PRALG_2.product C S F hSne hSnv hF)) (MSUALG_2.code M) = FUNCT_1.apply (PRALG_3.const o (PRALG_2.product C S F hSne hSnv hF)) (MSUALG_2.code B)
      rw [PRALG_3.th9 hSne hCne hSnv hF ho har hcM (hFcode M hM), PRALG_3.th9 hSne hCne hSnv hF ho har hcB (hFcode B hB)]
      change FUNCT_1.apply (MSUALG_1.Den o M) ∅ = FUNCT_1.apply (MSUALG_1.Den o B) ∅
      have h0M : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o M := by
        rw [PRALG_2.th4 ho har]; exact (TARSKI.singleton_iff _ _).mpr rfl
      exact Den_subalgebra_apply hBM ho h0M
    · rw [PRALG_3.th22 hSne hCne hSnv hF ho har hx_pr hcM (hFcode M hM) rfl,
          PRALG_3.th22 hSne hCne hSnv hF ho har hx_pr hcB (hFcode B hB) rfl]
      have hcxM : FUNCT_1.apply (FUNCT_6.commute x) (MSUALG_2.code M) ∈ MSUALG_1.Args o M :=
        PRALG_3.th20 hSne hCne hSnv hF ho har hcM (hFcode M hM) hx_pr
      have hcxB : FUNCT_1.apply (FUNCT_6.commute x) (MSUALG_2.code B) ∈ MSUALG_1.Args o B :=
        PRALG_3.th20 hSne hCne hSnv hF ho har hcB (hFcode B hB) hx_pr
      have hcx_eq : FUNCT_1.apply (FUNCT_6.commute x) (MSUALG_2.code M) =
          FUNCT_1.apply (FUNCT_6.commute x) (MSUALG_2.code B) := by
        have hcompM_fun := FUNCT_1.comp_isFunction hArOf.1.1 M.sorts_ms.1
        have hcompB_fun := FUNCT_1.comp_isFunction hArOf.1.1 B.sorts_ms.1
        have hdomM : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) M.Sorts) =
            RELAT_1.dom (MSUALG_1.theArityOf S o) := by
          apply TARSKI.extensionality; intro k
          rw [FUNCT_1.th11 hArOf.1.1.2]
          exact ⟨fun h => h.1, fun hk => ⟨hk, M.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
        have hdomB : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) B.Sorts) =
            RELAT_1.dom (MSUALG_1.theArityOf S o) := by
          apply TARSKI.extensionality; intro k
          rw [FUNCT_1.th11 hArOf.1.1.2]
          exact ⟨fun h => h.1, fun hk => ⟨hk, B.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
        rcases (CARD_3.def5 hcompM_fun _).mp (MSUALG_1.Args_eq ho ▸ hcxM) with ⟨fM, hfMf, hfMeq, hfMd, _⟩
        rcases (CARD_3.def5 hcompB_fun _).mp (MSUALG_1.Args_eq ho ▸ hcxB) with ⟨fB, hfBf, hfBeq, hfBd, _⟩
        rw [hfMeq, hfBeq]
        refine FUNCT_1.th2 hfMf hfBf (hfMd.trans (hdomM.trans (hdomB.symm.trans hfBd.symm))) fun n hn => ?_
        have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdomM ▸ (hfMd ▸ hn)
        rw [← hfMeq, ← hfBeq,
            PRALG_3.th21 hSne hCne hSnv hF ho hcM hx_pr hnar rfl,
            PRALG_3.th21 hSne hCne hSnv hF ho hcB hx_pr hnar rfl]
        obtain ⟨A, _, hMA, hAstab⟩ := hMstab n hnar
        exact (hAstab M hM hMA).symm.trans (hAstab B hB (MSUALG_2.th6 hMA hBM))
      rw [← hcx_eq]
      exact Den_subalgebra_apply hBM ho hcxM
  have hSOR_cl : MSUALG_2.isOpersClosed pr SOR := by
    intro o ho y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
    have hDfn := MSUALG_1.Den_isFunctionOf (A := pr) ho
    have hDfun := FUNCT_2.functionOf_isFunction hDfn
    have hdomR : x ∈ RELAT_1.dom (MSUALG_2.operRestrict pr SOR o) :=
      (RELAT_1.dom_iff _ x).mpr ⟨y, hxy⟩
    have hx_arg : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier SOR)) o :=
      (RELAT_1.th57.mp hdomR).1
    have hres_s : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    have hy_eq : y = FUNCT_1.apply (MSUALG_1.Den o pr) x := by
      have hxy' : TARSKI.pair x y ∈ MSUALG_1.Den o pr := ((RELAT_1.def11 _ _ x y).mp hxy).2
      exact ((FUNCT_1.th1 hDfun.2).mp hxy').2
    have hx_pr : x ∈ MSUALG_1.Args o pr :=
      MSUALG_2.th2 hSOR_ms pr.sorts_ms hSOR_sub.2 ho x hx_arg
    have hy_pr : FUNCT_1.apply (MSUALG_1.Den o pr) x ∈ FUNCT_1.apply pr.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hres_ne : MSUALG_1.Result o pr ≠ (∅ : TarskiSet.{u}) :=
        MSUALG_1.Result_nonEmpty hSne hprne ho
      have hm := FUNCT_2.th5 hDfn hres_ne hx_pr
      rwa [MSUALG_1.Result_eq hSne ho] at hm
    obtain ⟨M, hM, hMstab, _⟩ := hstep ho hx_arg
    rw [MSUALG_2.msResult_eq hSne hSOR_ms ho, hy_eq]
    exact (hSOR_mem hres_s).mpr ⟨hy_pr, M, hM, hMstab⟩
  let PS := MSUALG_2.restrictAlg pr SOR hSOR_sub hSOR_cl
  have hPS_sub : MSUALG_2.isMSSubAlgebra pr PS :=
    MSUALG_2.restrictAlg_isMSSubAlgebra pr SOR hSOR_sub hSOR_cl
  have hPS_ne : MSUALG_1.isNonEmpty PS.toManySorted := (PBOOLE.def13_redef PS.sorts_ms).mpr fun s hs => by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef AG.sorts_ms).mp hAGne s hs)
    obtain ⟨f, hf, _⟩ := hex_lift hs ha
    exact fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)
  letI := Classical.propDecidable
  let limVal (f : TarskiSet.{u}) : TarskiSet.{u} :=
    if h : isEvConst f then FUNCT_1.apply f (MSUALG_2.code h.choose) else (∅ : TarskiSet.{u})
  have hlim_eq : ∀ {f : TarskiSet.{u}} {A : MSUALG_1.MSAlgebra S},
      isFG A →
      (∀ B, isFG B → MSUALG_2.isMSSubAlgebra B A →
        FUNCT_1.apply f (MSUALG_2.code A) = FUNCT_1.apply f (MSUALG_2.code B)) →
      limVal f = FUNCT_1.apply f (MSUALG_2.code A) := by
    intro f A hA hstab
    have hev : isEvConst f := ⟨A, hA, hstab⟩
    dsimp only [limVal]
    rw [dite_eq_left hev]
    exact hlim_uniq hev.choose_spec.1 hev.choose_spec.2 hA hstab
  let BA := PBOOLE.msLambda S.carrier (fun s =>
    PBOOLE.msLambda (FUNCT_1.apply PS.Sorts s) limVal)
  have hBA_msf : PBOOLE.isManySortedFunctionOf S.carrier PS.Sorts AG.Sorts BA := by
    refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs => ?_⟩
    rw [PBOOLE.msLambda_apply _ hs]
    refine FUNCT_2.functionOf_of (PBOOLE.msLambda_isManySortedSet _ _).1
      (PBOOLE.msLambda_isManySortedSet _ _).2 fun y hy => ?_
    rcases (FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2).mp hy with ⟨f, hf, rfl⟩
    have hf' : f ∈ FUNCT_1.apply PS.Sorts s := (PBOOLE.msLambda_isManySortedSet (FUNCT_1.apply PS.Sorts s) limVal).2 ▸ hf
    rw [PBOOLE.msLambda_apply _ hf']
    obtain ⟨hf_pr, A, hA, hstab⟩ := (hSOR_mem hs).mp hf'
    rw [hlim_eq hA hstab]
    exact hA.1.1.2 s hs _ (hval_in_sort hs hf_pr hA)
  have hBA_onto : MSUALG_3.isMSOnto S.carrier AG.Sorts BA := by
    intro s hs
    apply TARSKI.extensionality; intro a
    constructor
    · intro ha
      exact FUNCT_2.functionOf_rng_sub (hBA_msf.2 s hs) a ha
    · intro ha
      obtain ⟨f, hf, A, hA, hstab, hfA⟩ := hex_lift hs ha
      rw [PBOOLE.msLambda_apply _ hs]
      refine (FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2).mpr
        ⟨f, (PBOOLE.msLambda_isManySortedSet _ _).2.symm ▸ hf, ?_⟩
      exact ((PBOOLE.msLambda_apply limVal (hf : f ∈ FUNCT_1.apply PS.Sorts s)).trans ((hlim_eq hA hstab).trans hfA)).symm
  have hBA_hom : MSUALG_3.isHomomorphism PS AG BA := by
    intro o ho hArgsPS x hx
    have hres_s : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    have hArgsAG : MSUALG_1.Args o AG ≠ (∅ : TarskiSet.{u}) :=
      MSUALG_1.Args_nonEmpty hAGne ho
    have hx_arg : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier SOR)) o := hx
    have hx_pr : x ∈ MSUALG_1.Args o pr :=
      MSUALG_2.th2 hSOR_ms pr.sorts_ms hSOR_sub.2 ho x hx_arg
    have hy_PS : FUNCT_1.apply (MSUALG_1.Den o PS) x ∈ FUNCT_1.apply PS.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hm := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := PS) ho) (MSUALG_1.Result_nonEmpty hSne hPS_ne ho) hx
      rwa [MSUALG_1.Result_eq hSne ho] at hm
    have hD_eq : FUNCT_1.apply (MSUALG_1.Den o PS) x = FUNCT_1.apply (MSUALG_1.Den o pr) x :=
      Den_subalgebra_apply hPS_sub ho hx
    obtain ⟨M, hM, hMstab, hMargs⟩ := hstep ho hx_arg
    have hcM : MSUALG_2.code M ∈ C := hcode_mem M hM
    rw [PBOOLE.msLambda_apply _ hres_s, PBOOLE.msLambda_apply _ hy_PS, hD_eq, hlim_eq hM hMstab]
    rw [MSUALG_3.hashApp_eq_msApp hSne ho hBA_msf hx hArgsPS hArgsAG]
    by_cases har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})
    · have hx0 : x = (∅ : TarskiSet.{u}) :=
        (TARSKI.singleton_iff (∅ : TarskiSet.{u}) x).mp ((PRALG_2.th4 ho har) ▸ hx)
      have hms0 : MSUALG_3.msApp (S := S) o BA x = (∅ : TarskiSet.{u}) :=
        PRALG_3.th11 ho hx0 har hBA_msf
      rw [hms0, hx0]; change FUNCT_1.apply (PRALG_3.const o (PRALG_2.product C S F hSne hSnv hF)) (MSUALG_2.code M) = FUNCT_1.apply (MSUALG_1.Den o AG) ∅
      rw [PRALG_3.th9 hSne hCne hSnv hF ho har hcM (hFcode M hM)]
      change FUNCT_1.apply (MSUALG_1.Den o M) ∅ = FUNCT_1.apply (MSUALG_1.Den o AG) ∅
      have h0M : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o M := by
        rw [PRALG_2.th4 ho har]; exact (TARSKI.singleton_iff _ _).mpr rfl
      exact Den_subalgebra_apply hM.1 ho h0M
    · rw [PRALG_3.th22 hSne hCne hSnv hF ho har hx_pr hcM (hFcode M hM) rfl]
      have hcxM : FUNCT_1.apply (FUNCT_6.commute x) (MSUALG_2.code M) ∈ MSUALG_1.Args o M :=
        PRALG_3.th20 hSne hCne hSnv hF ho har hcM (hFcode M hM) hx_pr
      have hms_eq : MSUALG_3.msApp (S := S) o BA x =
          FUNCT_1.apply (FUNCT_6.commute x) (MSUALG_2.code M) := by
        have hArOf := (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
        have hcompM_fun := FUNCT_1.comp_isFunction hArOf.1.1 M.sorts_ms.1
        have hdomM : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) M.Sorts) =
            RELAT_1.dom (MSUALG_1.theArityOf S o) := by
          apply TARSKI.extensionality; intro k
          rw [FUNCT_1.th11 hArOf.1.1.2]
          exact ⟨fun h => h.1, fun hk => ⟨hk, M.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
        rcases (CARD_3.def5 hcompM_fun _).mp (MSUALG_1.Args_eq ho ▸ hcxM) with ⟨fM, hfMf, hfMeq, hfMd, _⟩
        rw [hfMeq]
        have hL_ms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom (MSUALG_1.theArityOf S o))
          (fun n => FUNCT_1.apply (FUNCT_1.apply BA (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) (FUNCT_1.apply x n))
        refine FUNCT_1.th2 hL_ms.1 hfMf (hL_ms.2.trans (hdomM.symm.trans hfMd.symm)) fun n hn => ?_
        have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hL_ms.2 ▸ hn
        have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
          hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hnar, rfl⟩)
        have hxn_PS : FUNCT_1.apply x n ∈ FUNCT_1.apply PS.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
          have hcompPS_fun := FUNCT_1.comp_isFunction hArOf.1.1 PS.sorts_ms.1
          have hdomPS : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) PS.Sorts) =
              RELAT_1.dom (MSUALG_1.theArityOf S o) := by
            apply TARSKI.extensionality; intro k
            rw [FUNCT_1.th11 hArOf.1.1.2]
            exact ⟨fun h => h.1, fun hk => ⟨hk, PS.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
          rcases (CARD_3.def5 hcompPS_fun x).mp (MSUALG_1.Args_eq ho ▸ hx) with ⟨_, _, rfl, _, hval⟩
          have hv := hval n (hdomPS.symm ▸ hnar)
          rwa [FUNCT_1.th12 hArOf.1.1.2 PS.sorts_ms.1.2 (hdomPS.symm ▸ hnar)] at hv
        rw [MSUALG_3.def6 hnar, PBOOLE.msLambda_apply _ hsn, PBOOLE.msLambda_apply _ hxn_PS,
            ← hfMeq, PRALG_3.th21 hSne hCne hSnv hF ho hcM hx_pr hnar rfl]
        obtain ⟨A, hA, hMA, hAstab⟩ := hMargs n hnar
        rw [hlim_eq hA hAstab, hAstab M hM hMA]
      rw [hms_eq]
      exact Den_subalgebra_apply hM.1 ho hcxM
  exact ⟨PS, hPS_sub, hPS_ne, BA, hBA_msf, hBA_hom, hBA_onto⟩

/-- `EQUATION:28` (`Th28`) — if `A` is a free generator set of a feasible free `MSAlgebra` `U0`
and `Z ⊆ A` generates a feasible subalgebra `GenMSAlg Z`, then `GenMSAlg Z` is free. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U0 : MSUALG_1.MSAlgebra S}
    {A Z : TarskiSet.{u}}
    (hAgen : MSAFREE.isGeneratorSet hSne U0 A) (hAfree : MSAFREE.isFreeGeneratorSet U0 A)
    (hZ : MSUALG_2.isMSSubset U0 Z) (hZA : PBOOLE.isManySortedSubset S.carrier A Z)
    (hCfeas : MSUALG_6.isFeasible (MSUALG_2.GenMSAlg U0 Z hSne hZ)) :
    MSAFREE.isFreeMSAlgebra hSne (MSUALG_2.GenMSAlg U0 Z hSne hZ) := by
  let C := MSUALG_2.GenMSAlg U0 Z hSne hZ
  have hUC : MSUALG_2.isMSSubAlgebra U0 C := MSUALG_2.GenMSAlg_isMSSubAlgebra U0 Z hSne hZ
  have hZC : MSUALG_2.isMSSubset C Z := ⟨hZ.1, MSUALG_2.subset_GenMSAlg U0 Z hSne hZ⟩
  have hZgen : MSAFREE.isGeneratorSet hSne C Z :=
    ⟨hZC, GenMSAlg_of_sub hSne hUC hZC hZ⟩
  refine ⟨Z, hZgen, fun U1 hU1ne f hf => ?_⟩
  obtain ⟨f', hf'_of, hf'_res⟩ := th6 U1.sorts_ms hU1ne hAgen.1.1 hZA hf
  obtain ⟨h, hh_of, hhhom, hh_res⟩ := hAfree U1 hU1ne f' hf'_of
  let g := MSAFREE.msRestrict S.carrier h C.Sorts
  have hg_of : PBOOLE.isManySortedFunctionOf S.carrier C.Sorts U1.Sorts g := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun s hs => ?_⟩
    rw [MSAFREE.msRestrict_apply hs]
    exact FUNCT_2.th32 (hh_of.2 s hs) (fun h0 => False.elim ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs h0)) (hUC.1.2 s hs)
  have hghom : MSUALG_3.isHomomorphism C U1 g :=
    th22 hSne hU1ne hCfeas hUC rfl hh_of hhhom hg_of rfl
  have hgres : MSAFREE.msRestrict S.carrier g Z = f := by
    rw [th5 hh_of hUC.1 hZC rfl, ← th5 hh_of hAgen.1 hZA rfl, hh_res, hf'_res]
  exact ⟨g, hg_of, hghom, hgres⟩

/-! ## Equations in Many Sorted Algebras -/

theorem constOmega_ms (S : MSUALG_1.ManySortedSign.{u}) :
    PBOOLE.isManySortedSet S.carrier (FUNCOP_1.mapsTo S.carrier ORDINAL1.omega) :=
  ⟨FUNCOP_1.mapsTo_isFunction S.carrier ORDINAL1.omega, (FUNCOP_1.th13 S.carrier ORDINAL1.omega).1⟩

theorem constOmega_ne (S : MSUALG_1.ManySortedSign.{u}) :
    MSAFREE.isNonEmptyMS (FUNCOP_1.mapsTo S.carrier ORDINAL1.omega) :=
  (PBOOLE.def13_redef (constOmega_ms S)).mpr fun s hs => by
    rw [FUNCOP_1.th7 hs]
    exact fun h0 => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0 ▸ ORDINAL1.def11.2.1)

/-- `EQUATION:def 1` (equations section) — `TermAlg S = FreeMSA ((the carrier of S) --> NAT)`. -/
noncomputable def TermAlg {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    MSUALG_1.MSAlgebra S :=
  MSAFREE.FreeMSA hSne hSnv (constOmega_ms S) (constOmega_ne S)

/-- Cluster registration: `TermAlg S` is non-empty. -/
theorem TermAlg_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    MSUALG_1.isNonEmpty (TermAlg hSne hSnv).toManySorted :=
  MSAFREE.FreeMSA_isNonEmpty hSne hSnv (constOmega_ms S) (constOmega_ne S)

/-- Cluster registration: `TermAlg S` is free. -/
theorem TermAlg_isFree {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    MSAFREE.isFreeMSAlgebra hSne (TermAlg hSne hSnv) :=
  MSAFREE.th17 hSne hSnv (constOmega_ms S) (constOmega_ne S)

/-- `EQUATION:def 2` (equations section) — `Equations S = [|the Sorts of TermAlg S, the Sorts of TermAlg S|]`. -/
noncomputable def Equations {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    TarskiSet.{u} :=
  PBOOLE.msProd S.carrier (TermAlg hSne hSnv).Sorts (TermAlg hSne hSnv).Sorts

theorem Equations_isManySortedSet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    PBOOLE.isManySortedSet S.carrier (Equations hSne hSnv) :=
  PBOOLE.msProd_isManySortedSet _ _ _

/-- Cluster registration: `Equations S` is non-empty. -/
theorem Equations_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    MSAFREE.isNonEmptyMS (Equations hSne hSnv) := by
  refine (PBOOLE.def13_redef (Equations_isManySortedSet hSne hSnv)).mpr fun s hs => ?_
  dsimp only [Equations]
  rw [PBOOLE.def16 hs]
  obtain ⟨t, ht⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef (TermAlg hSne hSnv).sorts_ms).mp
    (TermAlg_isNonEmpty hSne hSnv) s hs)
  exact fun h0 => (XBOOLE_0.empty_iff (TARSKI.pair t t)).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨ht, ht⟩)

/-- `EQUATION:def 3` (equations section) — `EqualSet of S` is a `ManySortedSubset of Equations S`. -/
def isEqualSet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (E : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet S.carrier E ∧ PBOOLE.isManySortedSubset S.carrier (Equations hSne hSnv) E

/-- `EQUATION:def 4` (equations section) — `x '=' y` as an element of `(Equations S).s`. -/
def eqPair (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair x y

theorem eqPair_mem_Equations {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {s x y : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (hx : x ∈ FUNCT_1.apply (TermAlg hSne hSnv).Sorts s)
    (hy : y ∈ FUNCT_1.apply (TermAlg hSne hSnv).Sorts s) :
    eqPair x y ∈ FUNCT_1.apply (Equations hSne hSnv) s := by
  dsimp only [Equations, eqPair]
  rw [PBOOLE.def16 hs]
  exact ZFMISC_1.th87.mpr ⟨hx, hy⟩

/-- `EQUATION:29` (`Th29`) — `e`1 ∈ (the Sorts of TermAlg S).s`. -/
theorem th29 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {s e : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (Equations hSne hSnv) s) :
    XTUPLE_0.fst e ∈ FUNCT_1.apply (TermAlg hSne hSnv).Sorts s := by
  dsimp only [Equations] at he
  rw [PBOOLE.def16 hs] at he
  rcases (ZFMISC_1.def2 _ _ _).mp he with ⟨a, b, ha, _, rfl⟩
  rwa [XTUPLE_0.fst_pair]

/-- `EQUATION:30` (`Th30`) — `e`2 ∈ (the Sorts of TermAlg S).s`. -/
theorem th30 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {s e : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (Equations hSne hSnv) s) :
    XTUPLE_0.snd e ∈ FUNCT_1.apply (TermAlg hSne hSnv).Sorts s := by
  dsimp only [Equations] at he
  rw [PBOOLE.def16 hs] at he
  rcases (ZFMISC_1.def2 _ _ _).mp he with ⟨a, b, _, hb, rfl⟩
  rwa [XTUPLE_0.snd_pair]

/-- `EQUATION:def 5` (`Def5`) — `A |= e`: every homomorphism `TermAlg S → A` identifies `e`1` and `e`2`. -/
def satisfiesEq {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (A : MSUALG_1.MSAlgebra S) (s e : TarskiSet.{u}) : Prop :=
  ∀ h : TarskiSet.{u},
    PBOOLE.isManySortedFunctionOf S.carrier (TermAlg hSne hSnv).Sorts A.Sorts h →
    MSUALG_3.isHomomorphism (TermAlg hSne hSnv) A h →
    FUNCT_1.apply (FUNCT_1.apply h s) (XTUPLE_0.fst e) =
    FUNCT_1.apply (FUNCT_1.apply h s) (XTUPLE_0.snd e)

/-- `EQUATION:def 6` (`Def6`) — `A |= E`: `A` satisfies every equation in `E`. -/
def satisfiesEqSet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (A : MSUALG_1.MSAlgebra S) (E : TarskiSet.{u}) : Prop :=
  ∀ s, s ∈ S.carrier → ∀ e, e ∈ FUNCT_1.apply (Equations hSne hSnv) s →
    e ∈ FUNCT_1.apply E s → satisfiesEq hSne hSnv A s e

/-- `EQUATION:31` (`Th31`) — satisfaction of an equation is inherited by non-empty subalgebras. -/
theorem th31 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 U2 : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU2sub : MSUALG_2.isMSSubAlgebra U0 U2)
    {s e : TarskiSet.{u}}
    (hsat : satisfiesEq hSne hSnv U0 s e) :
    satisfiesEq hSne hSnv U2 s e := by
  intro h hh_msf hh_hom
  have hh_U0 : PBOOLE.isManySortedFunctionOf S.carrier (TermAlg hSne hSnv).Sorts U0.Sorts h := by
    refine ⟨hh_msf.1, fun t ht => ?_⟩
    have hfn := hh_msf.2 t ht
    have hdom := FUNCT_2.functionOf_dom_eq hfn
      ((PBOOLE.def13_redef U2.sorts_ms).mp hU2ne t ht)
    exact FUNCT_2.functionOf_of (FUNCT_2.functionOf_isFunction hfn) hdom
      (fun y hy => hU2sub.1.2 t ht y (FUNCT_2.functionOf_rng_sub hfn y hy))
  have hh_hom_U0 : MSUALG_3.isHomomorphism (TermAlg hSne hSnv) U0 h :=
    MSUALG_9.th15 hSne hU0ne (TermAlg_isNonEmpty hSne hSnv) hU2ne hU2sub hh_msf hh_hom hh_U0 rfl
  exact hsat h hh_U0 hh_hom_U0

/-- `EQUATION:32` (`Th32`) — satisfaction of an equation set is inherited by non-empty subalgebras. -/
theorem th32 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 U2 : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    (hU2sub : MSUALG_2.isMSSubAlgebra U0 U2)
    {E : TarskiSet.{u}}
    (hsat : satisfiesEqSet hSne hSnv U0 E) :
    satisfiesEqSet hSne hSnv U2 E :=
  fun s hs e he heE => th31 hSne hSnv hU0ne hU2ne hU2sub (hsat s hs e he heE)

/-- `EQUATION:33` (`Th33`) — satisfaction of an equation is preserved under isomorphism. -/
theorem th33 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 U1 : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (hiso : MSUALG_3.areIsomorphic U0 U1)
    {s e : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (Equations hSne hSnv) s)
    (hsat : satisfiesEq hSne hSnv U0 s e) :
    satisfiesEq hSne hSnv U1 s e := by
  obtain ⟨F, hF_msf, hF_iso⟩ := hiso
  let G := MSUALG_3.msInv S.carrier F
  have h13 := MSUALG_3.th13.mp hF_iso
  have hG_msf : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U0.Sorts G :=
    MSUALG_3.msInv_isMSFunOf hF_msf h13.2.2 h13.2.1
  have hG_iso : MSUALG_3.isIsomorphism U1 U0 G :=
    MSUALG_3.th14 hSne hF_msf hG_msf hF_iso rfl hU0ne hU1ne
  have hG_hom : MSUALG_3.isHomomorphism U1 U0 G := (MSUALG_3.th13.mp hG_iso).1
  intro h1 hh1_msf hh1_hom
  let F1 := PBOOLE.msComp G h1
  have hF1_msf : PBOOLE.isManySortedFunctionOf S.carrier (TermAlg hSne hSnv).Sorts U0.Sorts F1 :=
    MSUALG_3.msComp_isMSFunOf hh1_msf hG_msf ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne) ((PBOOLE.def13_redef U0.sorts_ms).mp hU0ne)
  have hF1_hom : MSUALG_3.isHomomorphism (TermAlg hSne hSnv) U0 F1 :=
    MSUALG_3.th10 hSne hh1_msf hG_msf hh1_hom hG_hom (TermAlg_isNonEmpty hSne hSnv) hU1ne hU0ne
  have hF1_eq : FUNCT_1.apply (FUNCT_1.apply F1 s) (XTUPLE_0.fst e) =
      FUNCT_1.apply (FUNCT_1.apply F1 s) (XTUPLE_0.snd e) :=
    hsat F1 hF1_msf hF1_hom
  have hFs_fn := FUNCT_2.functionOf_isFunction (hF_msf.2 s hs)
  have hFs_11 : FUNCT_1.isOneToOne (FUNCT_1.apply F s) := h13.2.2 s (hF_msf.1.2.symm ▸ hs)
  have hFs_rng : RELAT_1.rng (FUNCT_1.apply F s) = FUNCT_1.apply U1.Sorts s := h13.2.1 s hs
  have hGs_eq : FUNCT_1.apply G s = FUNCT_1.inv (FUNCT_1.apply F s) := MSUALG_3.def4 hs
  have hF1s_eq : FUNCT_1.apply F1 s = RELAT_1.comp (FUNCT_1.apply h1 s) (FUNCT_1.apply G s) :=
    (MSUALG_3.th2 hh1_msf.1 hG_msf.1).2 s hs
  have hh1s_fn := FUNCT_2.functionOf_isFunction (hh1_msf.2 s hs)
  have hh1s_dom : RELAT_1.dom (FUNCT_1.apply h1 s) = FUNCT_1.apply (TermAlg hSne hSnv).Sorts s :=
    FUNCT_2.functionOf_dom_eq (hh1_msf.2 s hs) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs)
  have hcomp_id : ∀ x, x ∈ FUNCT_1.apply (TermAlg hSne hSnv).Sorts s →
      FUNCT_1.apply (FUNCT_1.apply F s) (FUNCT_1.apply (FUNCT_1.apply F1 s) x) =
      FUNCT_1.apply (FUNCT_1.apply h1 s) x := by
    intro x hx
    rw [hF1s_eq, hGs_eq, FUNCT_1.th13 hh1s_fn.2 (FUNCT_1.inv_isFunction hFs_fn hFs_11).2 (hh1s_dom.symm ▸ hx)]
    have hy : FUNCT_1.apply (FUNCT_1.apply h1 s) x ∈ RELAT_1.rng (FUNCT_1.apply F s) := by
      rw [hFs_rng]
      exact FUNCT_2.th5 (hh1_msf.2 s hs) ((PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs) hx
    exact (FUNCT_1.th35 hFs_fn hFs_11 hy).1
  rw [← hcomp_id _ (th29 hSne hSnv hs he), ← hcomp_id _ (th30 hSne hSnv hs he), hF1_eq]

/-- `EQUATION:34` (`Th34`) — satisfaction of an equation set is preserved under isomorphism. -/
theorem th34 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 U1 : MSUALG_1.MSAlgebra S}
    (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (hiso : MSUALG_3.areIsomorphic U0 U1)
    {E : TarskiSet.{u}}
    (hsat : satisfiesEqSet hSne hSnv U0 E) :
    satisfiesEqSet hSne hSnv U1 E :=
  fun s hs e he heE => th33 hSne hSnv hU0ne hU1ne hiso hs he (hsat s hs e he heE)

/-- `EQUATION:35` (`Th35`) — satisfaction of an equation is preserved under quotients. -/
theorem th35 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 : MSUALG_1.MSAlgebra S} (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isMSCongruence U0 R)
    {s e : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (Equations hSne hSnv) s)
    (hsat : satisfiesEq hSne hSnv U0 s e) :
    satisfiesEq hSne hSnv (MSUALG_4.QuotMSAlg hSne U0 hU0ne R hR) s e := by
  let Q := MSUALG_4.QuotMSAlg hSne U0 hU0ne R hR
  have hQne := MSUALG_4.QuotMSAlg_isNonEmpty hSne U0 hU0ne R hR
  have hNat_msf := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hU0ne hR
  have hNat_epi := MSUALG_4.th3 hSne hU0ne hR
  intro h hh_msf hh_hom
  obtain ⟨h0, hh0_msf, hh0_hom, hh_eq⟩ :=
    th24 hSne (TermAlg_isNonEmpty hSne hSnv) hU0ne hQne (TermAlg_isFree hSne hSnv)
      hNat_msf hNat_epi hh_msf hh_hom
  have hh0s_fn := FUNCT_2.functionOf_isFunction (hh0_msf.2 s hs)
  have hNats_fn := FUNCT_2.functionOf_isFunction (hNat_msf.2 s hs)
  have hh0s_dom : RELAT_1.dom (FUNCT_1.apply h0 s) = FUNCT_1.apply (TermAlg hSne hSnv).Sorts s :=
    FUNCT_2.functionOf_dom_eq (hh0_msf.2 s hs) ((PBOOLE.def13_redef U0.sorts_ms).mp hU0ne s hs)
  have hcomp_s : FUNCT_1.apply h s =
      RELAT_1.comp (FUNCT_1.apply h0 s) (FUNCT_1.apply (MSUALG_4.MSNatHom U0 R) s) := by
    rw [hh_eq]; exact (MSUALG_3.th2 hh0_msf.1 hNat_msf.1).2 s hs
  rw [hcomp_s,
      FUNCT_1.th13 hh0s_fn.2 hNats_fn.2 (hh0s_dom.symm ▸ th29 hSne hSnv hs he),
      FUNCT_1.th13 hh0s_fn.2 hNats_fn.2 (hh0s_dom.symm ▸ th30 hSne hSnv hs he),
      hsat h0 hh0_msf hh0_hom]

/-- `EQUATION:36` (`Th36`) — satisfaction of an equation set is preserved under quotients. -/
theorem th36 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {U0 : MSUALG_1.MSAlgebra S} (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isMSCongruence U0 R)
    {E : TarskiSet.{u}}
    (hsat : satisfiesEqSet hSne hSnv U0 E) :
    satisfiesEqSet hSne hSnv (MSUALG_4.QuotMSAlg hSne U0 hU0ne R hR) E :=
  fun s hs e he heE => th35 hSne hSnv hU0ne hR hs he (hsat s hs e he heE)

/-- `EQUATION:Lm1` — if `I` is non-empty and every `A.i` satisfies `e`, then `product A |= e`. -/
theorem lm1 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} (hA : PRALG_2.isMSAlgebraFamily I S A)
    {s e : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (Equations hSne hSnv) s)
    (hsat : ∀ i, i ∈ I → ∀ Ui : MSUALG_1.MSAlgebra S,
      PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i → satisfiesEq hSne hSnv Ui s e) :
    satisfiesEq hSne hSnv (PRALG_2.product I S A hSne hSnv hA) s e := by
  let P := PRALG_2.product I S A hSne hSnv hA
  have hPne : MSUALG_1.isNonEmpty P.toManySorted := PRALG_3.product_isNonEmpty hSne hSnv hA
  intro h hh_msf hh_hom
  have hPs_eq : FUNCT_1.apply P.Sorts s = CARD_3.product (PRALG_2.Carrier I s A) :=
    PRALG_2.def10 hs
  have hhs_dom : RELAT_1.dom (FUNCT_1.apply h s) = FUNCT_1.apply (TermAlg hSne hSnv).Sorts s :=
    FUNCT_2.functionOf_dom_eq (hh_msf.2 s hs) ((PBOOLE.def13_redef P.sorts_ms).mp hPne s hs)
  have he1 := th29 hSne hSnv hs he
  have he2 := th30 hSne hSnv hs he
  have hf1 : FUNCT_1.apply (FUNCT_1.apply h s) (XTUPLE_0.fst e) ∈ CARD_3.product (PRALG_2.Carrier I s A) := by
    rw [← hPs_eq]
    exact FUNCT_2.th5 (hh_msf.2 s hs) ((PBOOLE.def13_redef P.sorts_ms).mp hPne s hs) he1
  have hf2 : FUNCT_1.apply (FUNCT_1.apply h s) (XTUPLE_0.snd e) ∈ CARD_3.product (PRALG_2.Carrier I s A) := by
    rw [← hPs_eq]
    exact FUNCT_2.th5 (hh_msf.2 s hs) ((PBOOLE.def13_redef P.sorts_ms).mp hPne s hs) he2
  refine MSUALG_9.th14 hf1 hf2 fun i hi => ?_
  obtain ⟨Ui, hUine, hUi⟩ := hA.2 i hi
  let p := PRALG_3.proj I S A i
  have hp_msf : PBOOLE.isManySortedFunctionOf S.carrier P.Sorts Ui.Sorts p :=
    PRALG_3.proj_isManySortedFunctionOf hSne hSnv hA hi hUi
  have hp_hom : MSUALG_3.isHomomorphism P Ui p :=
    PRALG_3.th24 hSne hIne hSnv hA hi hUi
  let Z := PBOOLE.msComp p h
  have hZ_msf : PBOOLE.isManySortedFunctionOf S.carrier (TermAlg hSne hSnv).Sorts Ui.Sorts Z :=
    MSUALG_3.msComp_isMSFunOf hh_msf hp_msf ((PBOOLE.def13_redef P.sorts_ms).mp hPne) ((PBOOLE.def13_redef Ui.sorts_ms).mp hUine)
  have hZ_hom : MSUALG_3.isHomomorphism (TermAlg hSne hSnv) Ui Z :=
    MSUALG_3.th10 hSne hh_msf hp_msf hh_hom hp_hom (TermAlg_isNonEmpty hSne hSnv) hPne hUine
  have hZ_eq : FUNCT_1.apply (FUNCT_1.apply Z s) (XTUPLE_0.fst e) =
      FUNCT_1.apply (FUNCT_1.apply Z s) (XTUPLE_0.snd e) :=
    hsat i hi Ui hUi Z hZ_msf hZ_hom
  have hZs : FUNCT_1.apply Z s = RELAT_1.comp (FUNCT_1.apply h s) (FUNCT_1.apply p s) :=
    (MSUALG_3.th2 hh_msf.1 hp_msf.1).2 s hs
  have hhs_fn := FUNCT_2.functionOf_isFunction (hh_msf.2 s hs)
  have hps_fn := FUNCT_2.functionOf_isFunction (hp_msf.2 s hs)
  rw [← PRALG_3.def2 (I := I) (S := S) (A := A) (i := i) hs,
      ← FUNCT_1.th13 hhs_fn.2 hps_fn.2 (hhs_dom.symm ▸ he1),
      ← FUNCT_1.th13 hhs_fn.2 hps_fn.2 (hhs_dom.symm ▸ he2),
      ← hZs]
  exact hZ_eq

/-- `EQUATION:37` (`Th37`) — satisfaction of an equation is preserved under arbitrary direct products. -/
theorem th37 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {F : TarskiSet.{u}} (hF : PRALG_2.isMSAlgebraFamily I S F)
    {s e : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (Equations hSne hSnv) s)
    (hsat : ∀ i, i ∈ I → ∃ A : MSUALG_1.MSAlgebra S,
      PRALG_2.encodeMSAlgebra A = FUNCT_1.apply F i ∧ satisfiesEq hSne hSnv A s e) :
    satisfiesEq hSne hSnv (PRALG_2.product I S F hSne hSnv hF) s e := by
  by_cases hI : I = (∅ : TarskiSet.{u})
  · let P := PRALG_2.product I S F hSne hSnv hF
    have hPne : MSUALG_1.isNonEmpty P.toManySorted := PRALG_3.product_isNonEmpty hSne hSnv hF
    intro h hh_msf _
    have hPs : FUNCT_1.apply P.Sorts s = TARSKI.singleton (∅ : TarskiSet.{u}) := by
      have h1 : FUNCT_1.apply P.Sorts s = CARD_3.product (PRALG_2.Carrier I s F) := PRALG_2.def10 hs
      have hC0 : PRALG_2.Carrier I s F = (∅ : TarskiSet.{u}) := by
        have hCms := PRALG_2.Carrier_isManySortedSet I s F
        exact RELAT_1.th41 hCms.1.1 (Or.inl (hCms.2.trans hI))
      rw [h1, hC0, CARD_3.th10]
    have hm1 : FUNCT_1.apply (FUNCT_1.apply h s) (XTUPLE_0.fst e) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := by
      rw [← hPs]
      exact FUNCT_2.th5 (hh_msf.2 s hs) ((PBOOLE.def13_redef P.sorts_ms).mp hPne s hs)
        (th29 hSne hSnv hs he)
    have hm2 : FUNCT_1.apply (FUNCT_1.apply h s) (XTUPLE_0.snd e) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := by
      rw [← hPs]
      exact FUNCT_2.th5 (hh_msf.2 s hs) ((PBOOLE.def13_redef P.sorts_ms).mp hPne s hs)
        (th30 hSne hSnv hs he)
    exact ((TARSKI.singleton_iff _ _).mp hm1).trans ((TARSKI.singleton_iff _ _).mp hm2).symm
  · refine lm1 hSne hSnv hI hF hs he fun i hi Ui hUi => ?_
    obtain ⟨A, hAeq, hAsat⟩ := hsat i hi
    have hEq : Ui = A := PRALG_2.encodeMSAlgebra_inj (hUi.trans hAeq.symm)
    exact hEq ▸ hAsat

/-- `EQUATION:38` (`Th38`) — satisfaction of an equation set is preserved under arbitrary direct products. -/
theorem th38 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    {F : TarskiSet.{u}} (hF : PRALG_2.isMSAlgebraFamily I S F)
    {E : TarskiSet.{u}}
    (hsat : ∀ i, i ∈ I → ∃ A : MSUALG_1.MSAlgebra S,
      PRALG_2.encodeMSAlgebra A = FUNCT_1.apply F i ∧ satisfiesEqSet hSne hSnv A E) :
    satisfiesEqSet hSne hSnv (PRALG_2.product I S F hSne hSnv hF) E := by
  intro s hs e he heE
  refine th37 hSne hSnv hF hs he fun i hi => ?_
  obtain ⟨A, hAeq, hAsat⟩ := hsat i hi
  exact ⟨A, hAeq, hAsat s hs e he heE⟩

end EQUATION
