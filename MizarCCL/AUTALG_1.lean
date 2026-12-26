module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_3
public import MizarCCL.BINOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.PZFMISC1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_6
public import MizarCCL.UNIALG_1
public import MizarCCL.UNIALG_2
public import MizarCCL.ALG_1
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUHOM_1

@[expose] public section

/-!
# AUTALG_1 — On the Group of Automorphisms of Universal Algebra & Many Sorted Algebra

Translation of `vendor/mml/autalg_1.miz` (Artur Korniłowicz, 1994).

- Automorphism group of a universal algebra (`UAAut` `Def1`, `UAAutComp` `Def2`,
  `UAAutGroup` `Def3`, `th1`–`th9`).
- Many-sorted function spaces and bijections (`th10`–`th18`, `MSFuncs` `Def4`, `th19`–`th20`,
  cluster registrations).
- Automorphism group of a many-sorted algebra (`isMSFunctionSet`, `th21`, `MSAAut` `Def5`,
  `th22`–`th27`, `MSAAutComp` `Def6`, `MSAAutGroup` `Def7`, `th28`–`th30`).
- Isomorphism `UAAutGroup UA ≅ MSAAutGroup (MSAlg UA)` (`th31`–`th35`).
-/

namespace AUTALG_1

universe u

attribute [local instance] Classical.propDecidable

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem zero_mem_singleton : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  (TARSKI.def1 _ _).mpr rfl

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

private theorem mem_sep {X x : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem el_of_mem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    STRUCT_0.isElement x S :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem mem_of_el {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hne : S.carrier ≠ (∅ : TarskiSet.{u})) (hx : STRUCT_0.isElement x S) :
    x ∈ S.carrier :=
  hx.elim (fun h => (hne (XBOOLE_0.empty_eq h.1)).elim) (fun h => h.2)

private theorem id_isFunctionOf (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id A) A A :=
  FUNCT_2.functionOf_of (FUNCT_1.id_isFunction A) (RELAT_1.th45 (X := A)).1
    (fun _ hy => (RELAT_1.th45 (X := A)).2 ▸ hy)

/-! ## Section 1: Automorphism Group of a Universal Algebra (`Def1`–`Def3`, `Th1`–`Th9`) -/

/-- `AUTALG_1:1` (`Th1`) — `id (the carrier of UA) is_isomorphism UA, UA`. -/
theorem th1 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    ALG_1.isIsomorphism UA UA (RELAT_1.id UA.carrier) :=
  ⟨⟨ALG_1.th5 hUA, FUNCT_1.id_isOneToOne UA.carrier⟩, ⟨ALG_1.th5 hUA, (RELAT_1.th45 (X := UA.carrier)).2⟩⟩

/-- `AUTALG_1:def 1` — `UAAut UA`: the set of all automorphisms of `UA`. -/
noncomputable def UAAut (UA : UNIALG_1.UAStr.{u}) : TarskiSet.{u} :=
  sep (FUNCT_2.Funcs UA.carrier UA.carrier) (fun h => ALG_1.isIsomorphism UA UA h)

/-- Specification for `AUTALG_1:def 1`. -/
theorem def1 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    FUNCT_2.isFunctionDomain (UAAut UA) UA.carrier UA.carrier ∧
    ∀ h, FUNCT_2.isFunctionOf h UA.carrier UA.carrier →
      (h ∈ UAAut UA ↔ ALG_1.isIsomorphism UA UA h) := by
  have hsub : UAAut UA ⊆ FUNCT_2.Funcs UA.carrier UA.carrier := fun x hx => (mem_sep.mp hx).1
  have hid : RELAT_1.id UA.carrier ∈ UAAut UA :=
    mem_sep.mpr ⟨(FUNCT_2.def2 UA.carrier UA.carrier (RELAT_1.id UA.carrier)).mpr
      ⟨RELAT_1.id UA.carrier, FUNCT_1.id_isFunction UA.carrier, rfl, (RELAT_1.th45 (X := UA.carrier)).1,
        fun _ hy => (RELAT_1.th45 (X := UA.carrier)).2 ▸ hy⟩, th1 hUA⟩
  have hne : UAAut UA ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hid)
  refine ⟨⟨hne, fun x hx => ?_⟩, fun h hh => ?_⟩
  · rcases (FUNCT_2.def2 UA.carrier UA.carrier x).mp (hsub x hx) with ⟨f, hff, rfl, hdom, hrng⟩
    exact FUNCT_2.functionOf_of hff hdom hrng
  · unfold UAAut; rw [mem_sep]
    have hmem : h ∈ FUNCT_2.Funcs UA.carrier UA.carrier :=
      (FUNCT_2.def2 UA.carrier UA.carrier h).mpr ⟨h, hh.1.1, rfl, hh.2.1 hUA.1, FUNCT_2.functionOf_rng_sub hh⟩
    exact ⟨fun h1 => h1.2, fun h2 => ⟨hmem, h2⟩⟩

/-- Every element of `UAAut UA` is a `Function of UA.carrier, UA.carrier` and an isomorphism. -/
theorem mem_UAAut_props {UA : UNIALG_1.UAStr.{u}} {f : TarskiSet.{u}} (hf : f ∈ UAAut UA) :
    FUNCT_2.isFunctionOf f UA.carrier UA.carrier ∧ ALG_1.isIsomorphism UA UA f := by
  rcases mem_sep.mp hf with ⟨hfn, hiso⟩
  rcases (FUNCT_2.def2 UA.carrier UA.carrier f).mp hfn with ⟨g, hgf, rfl, hdom, hrng⟩
  exact ⟨FUNCT_2.functionOf_of hgf hdom hrng, hiso⟩

/-- `AUTALG_1:2` (`Th2`) — `UAAut UA ⊆ Funcs(UA.carrier, UA.carrier)`. -/
theorem th2 (UA : UNIALG_1.UAStr.{u}) :
    UAAut UA ⊆ FUNCT_2.Funcs UA.carrier UA.carrier :=
  fun _ hx => (mem_sep.mp hx).1

/-- `AUTALG_1:3` (`Th3`) — `id UA.carrier ∈ UAAut UA`. -/
theorem th3 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    RELAT_1.id UA.carrier ∈ UAAut UA :=
  ((def1 hUA).2 _ (id_isFunctionOf UA.carrier)).mpr (th1 hUA)

/-- `AUTALG_1:4` (`Th4`) — if `f ∈ UAAut UA`, then `f" is_isomorphism UA, UA`. -/
theorem th4 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f : TarskiSet.{u}} (hf : f ∈ UAAut UA) :
    ALG_1.isIsomorphism UA UA (FUNCT_1.inv f) := by
  obtain ⟨hfn, hiso⟩ := mem_UAAut_props hf
  exact ALG_1.th10 hUA hUA hfn hiso

/-- `AUTALG_1:5` (`Th5`) — if `f ∈ UAAut UA`, then `f" ∈ UAAut UA`. -/
theorem th5 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f : TarskiSet.{u}} (hf : f ∈ UAAut UA) :
    FUNCT_1.inv f ∈ UAAut UA := by
  obtain ⟨hfn, hiso⟩ := mem_UAAut_props hf
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) UA.carrier UA.carrier :=
    FUNCT_2.th25 hfn hiso.1.2 hiso.2.2
  exact ((def1 hUA).2 _ hinv_fn).mpr (th4 hUA hf)

/-- `AUTALG_1:6` (`Th6`) — if `f1, f2 ∈ UAAut UA`, then `f1 * f2 ∈ UAAut UA`
    (Mizar composition `f1 * f2 = RELAT_1.comp f2 f1`). -/
theorem th6 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f1 f2 : TarskiSet.{u}} (hf1 : f1 ∈ UAAut UA) (hf2 : f2 ∈ UAAut UA) :
    RELAT_1.comp f2 f1 ∈ UAAut UA := by
  obtain ⟨hfn1, hiso1⟩ := mem_UAAut_props hf1
  obtain ⟨hfn2, hiso2⟩ := mem_UAAut_props hf2
  have hcomp_fn : FUNCT_2.isFunctionOf (RELAT_1.comp f2 f1) UA.carrier UA.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hfn2.1.1 hfn1.1.1)
      ((RELAT_1.th27 ((hfn1.2.1 hUA.1).symm ▸ FUNCT_2.functionOf_rng_sub hfn2)).trans (hfn2.2.1 hUA.1))
      (XBOOLE_1.th1 RELAT_1.th26 (FUNCT_2.functionOf_rng_sub hfn1))
  have hcomp_iso : ALG_1.isIsomorphism UA UA (RELAT_1.comp f2 f1) :=
    ALG_1.th11 hUA hUA hUA hfn2 hfn1 hiso2 hiso1
  exact ((def1 hUA).2 _ hcomp_fn).mpr hcomp_iso

/-- `AUTALG_1:def 2` — `UAAutComp UA`: binary operation `(x, y) ↦ y * x` (i.e. `RELAT_1.comp x y`) on `UAAut UA`. -/
noncomputable def UAAutComp (UA : UNIALG_1.UAStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product (UAAut UA) (UAAut UA))
    (fun p => RELAT_1.comp (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

/-- Specification for `AUTALG_1:def 2`. -/
theorem def2 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    BINOP_1.isBinOp (UAAutComp UA) (UAAut UA) ∧
    ∀ x y, x ∈ UAAut UA → y ∈ UAAut UA →
      FUNCT_1.apply (UAAutComp UA) (TARSKI.pair x y) = RELAT_1.comp x y := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product (UAAut UA) (UAAut UA))
    (fun p => RELAT_1.comp (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have happ : ∀ x y, x ∈ UAAut UA → y ∈ UAAut UA →
      FUNCT_1.apply (UAAutComp UA) (TARSKI.pair x y) = RELAT_1.comp x y := fun x y hx hy => by
    unfold UAAutComp
    rw [hspec.2.2 _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  refine ⟨FUNCT_2.functionOf_of hspec.1 hspec.2.1 (fun z hz => ?_), happ⟩
  rcases (FUNCT_1.def3 hspec.1.2).mp hz with ⟨p, hp, rfl⟩
  rw [hspec.2.1] at hp
  rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨x, y, hx, hy, rfl⟩
  rw [hspec.2.2 _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact th6 hUA hy hx

/-- `AUTALG_1:def 3` — `UAAutGroup UA = multMagma (# UAAut UA, UAAutComp UA #)`. -/
noncomputable def UAAutGroup (UA : UNIALG_1.UAStr.{u})
    (hUA : UNIALG_1.isUniversalAlgebra UA) : ALGSTR_0.MultMagma.{u} where
  carrier := UAAut UA
  multF := UAAutComp UA
  multF_binOp := (def2 hUA).1

/-- Coherence for `AUTALG_1:def 3`: `UAAutGroup UA` is a `Group`. -/
theorem UAAutGroup_isGroup {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    GROUP_1.isGroup (UAAutGroup UA hUA) := by
  have hd2 := def2 hUA
  have hne : (UAAutGroup UA hUA).carrier ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty (RELAT_1.id UA.carrier) (h ▸ (th3 hUA : RELAT_1.id UA.carrier ∈ (UAAutGroup UA hUA).carrier))
  have hgl : GROUP_1.isGroupLike (UAAutGroup UA hUA) := by
    refine ⟨RELAT_1.id UA.carrier, el_of_mem (th3 hUA), fun x hx_el => ?_⟩
    have hx : x ∈ UAAut UA := mem_of_el hne hx_el
    obtain ⟨hfnx, hisox⟩ := mem_UAAut_props hx
    have hdomx : RELAT_1.dom x = UA.carrier := hfnx.2.1 hUA.1
    have hrngx : RELAT_1.rng x = UA.carrier := hisox.2.2
    refine ⟨?_, ?_, FUNCT_1.inv x, el_of_mem (th5 hUA hx), ?_, ?_⟩
    · change FUNCT_1.apply (UAAutComp UA) (TARSKI.pair x (RELAT_1.id UA.carrier)) = x
      rw [hd2.2 x (RELAT_1.id UA.carrier) hx (th3 hUA), ← hrngx, RELAT_1.th54 hfnx.1.1.1]
    · change FUNCT_1.apply (UAAutComp UA) (TARSKI.pair (RELAT_1.id UA.carrier) x) = x
      rw [hd2.2 (RELAT_1.id UA.carrier) x (th3 hUA) hx, ← hdomx, RELAT_1.th51 hfnx.1.1.1 (fun _ h => h)]
    · change FUNCT_1.apply (UAAutComp UA) (TARSKI.pair x (FUNCT_1.inv x)) = RELAT_1.id UA.carrier
      rw [hd2.2 x (FUNCT_1.inv x) hx (th5 hUA hx), (FUNCT_1.th39 hfnx.1.1 hisox.1.2).1, hdomx]
    · change FUNCT_1.apply (UAAutComp UA) (TARSKI.pair (FUNCT_1.inv x) x) = RELAT_1.id UA.carrier
      rw [hd2.2 (FUNCT_1.inv x) x (th5 hUA hx) hx, (FUNCT_1.th39 hfnx.1.1 hisox.1.2).2, hrngx]
  have hassoc : GROUP_1.isAssociative (UAAutGroup UA hUA) := by
    intro x y z hx_el hy_el hz_el
    have hx : x ∈ UAAut UA := mem_of_el hne hx_el
    have hy : y ∈ UAAut UA := mem_of_el hne hy_el
    have hz : z ∈ UAAut UA := mem_of_el hne hz_el
    change FUNCT_1.apply (UAAutComp UA) (TARSKI.pair (FUNCT_1.apply (UAAutComp UA) (TARSKI.pair x y)) z) =
      FUNCT_1.apply (UAAutComp UA) (TARSKI.pair x (FUNCT_1.apply (UAAutComp UA) (TARSKI.pair y z)))
    rw [hd2.2 x y hx hy, hd2.2 y z hy hz,
        hd2.2 (RELAT_1.comp x y) z (th6 hUA hy hx) hz,
        hd2.2 x (RELAT_1.comp y z) hx (th6 hUA hz hy)]
    exact RELAT_1.th36
  exact ⟨hne, hgl, hassoc⟩

/-- `AUTALG_1:7` (`Th7`) — multiplication in `UAAutGroup UA` is composition `g * f` (`RELAT_1.comp f g`). -/
theorem th7 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f g : TarskiSet.{u}} (hf : f ∈ UAAut UA) (hg : g ∈ UAAut UA) :
    ALGSTR_0.mul (UAAutGroup UA hUA) f g = RELAT_1.comp f g :=
  (def2 hUA).2 f g hf hg

/-- `AUTALG_1:8` (`Th8`) — `id UA.carrier = 1_(UAAutGroup UA)`. -/
theorem th8 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    RELAT_1.id UA.carrier = GROUP_1.oneG (UAAutGroup UA hUA) := by
  have hG := UAAutGroup_isGroup hUA
  have hone := GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (el_of_mem (th3 hUA))
  have hmul : ALGSTR_0.mul (UAAutGroup UA hUA) (RELAT_1.id UA.carrier) (GROUP_1.oneG (UAAutGroup UA hUA)) =
      GROUP_1.oneG (UAAutGroup UA hUA) := by
    have h1m : GROUP_1.oneG (UAAutGroup UA hUA) ∈ UAAut UA :=
      mem_of_el hG.1 (GROUP_1.oneG_isElement (UAAutGroup UA hUA))
    obtain ⟨hfn1, _⟩ := mem_UAAut_props h1m
    rw [th7 hUA (th3 hUA) h1m, ← hfn1.2.1 hUA.1, RELAT_1.th51 hfn1.1.1.1 (fun _ h => h)]
  exact hone.1.symm.trans hmul

/-- `AUTALG_1:9` (`Th9`) — inverse in `UAAutGroup UA` coincides with function inverse `f"`. -/
theorem th9 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f : TarskiSet.{u}} (hf : f ∈ UAAut UA) :
    FUNCT_1.inv f = GROUP_1.invG (UAAutGroup UA hUA) f := by
  have hG := UAAutGroup_isGroup hUA
  obtain ⟨hfn, hiso⟩ := mem_UAAut_props hf
  have hinv_spec := GROUP_1.invG_spec hG (el_of_mem hf)
  have hinv_m : GROUP_1.invG (UAAutGroup UA hUA) f ∈ UAAut UA :=
    mem_of_el hG.1 (GROUP_1.invG_isElement (UAAutGroup UA hUA) f)
  have h1 : ALGSTR_0.mul (UAAutGroup UA hUA) (FUNCT_1.inv f) (ALGSTR_0.mul (UAAutGroup UA hUA) f (GROUP_1.invG (UAAutGroup UA hUA) f)) =
      FUNCT_1.inv f := by
    rw [hinv_spec.1, (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (el_of_mem (th5 hUA hf))).1]
  have h2 : ALGSTR_0.mul (UAAutGroup UA hUA) (ALGSTR_0.mul (UAAutGroup UA hUA) (FUNCT_1.inv f) f) (GROUP_1.invG (UAAutGroup UA hUA) f) =
      GROUP_1.invG (UAAutGroup UA hUA) f := by
    rw [th7 hUA (th5 hUA hf) hf, (FUNCT_1.th39 hfn.1.1 hiso.1.2).2, hiso.2.2, th8 hUA,
        (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (el_of_mem hinv_m)).2]
  exact h1.symm.trans ((hG.2.2 _ _ _ (el_of_mem (th5 hUA hf)) (el_of_mem hf) (el_of_mem hinv_m)).symm.trans h2)

/-! ## Section 2: Many-Sorted Function Spaces and Bijections (`Def4`, `Th10`–`Th20`) -/

/-- `AUTALG_1:10` (`Th10`) — transitivity of `is_transformable_to`. -/
theorem th10 {I A B C : TarskiSet.{u}}
    (h1 : PZFMISC1.is_transformable_to I A B)
    (h2 : PZFMISC1.is_transformable_to I B C) :
    PZFMISC1.is_transformable_to I A C :=
  fun i hi hCi => h1 i hi (h2 i hi hCi)

/-- `AUTALG_1:11` (`Th11`) — for `A : ManySortedSet of {x}`, `A = x .--> A.x`. -/
theorem th11 {x A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet (TARSKI.singleton x) A) :
    A = FUNCOP_1.dotArrow x (FUNCT_1.apply A x) := by
  have hR_fun := FUNCOP_1.dotArrow_isFunction x (FUNCT_1.apply A x)
  have hR_dom : RELAT_1.dom (FUNCOP_1.dotArrow x (FUNCT_1.apply A x)) = TARSKI.singleton x :=
    (FUNCOP_1.th13 (TARSKI.singleton x) (FUNCT_1.apply A x)).1
  refine FUNCT_1.th2 hA.1 hR_fun (hA.2.trans hR_dom.symm) fun y hy => ?_
  rw [hA.2, TARSKI.def1] at hy
  subst hy
  rw [FUNCOP_1.th72]

/-- `AUTALG_1:12` (`Th12`) — if `F : ManySortedFunction of A, B` is `1-1` and `onto`,
    then `F""` is `1-1` and `onto`. -/
theorem th12 {I A B F : TarskiSet.{u}}
    (_hAne : ∀ i, i ∈ I → FUNCT_1.apply A i ≠ (∅ : TarskiSet.{u}))
    (hBne : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}))
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (h1 : MSUALG_3.isMSOneToOne F) (h2 : MSUALG_3.isMSOnto I B F) :
    MSUALG_3.isMSOneToOne (MSUALG_3.msInv I F) ∧
    MSUALG_3.isMSOnto I A (MSUALG_3.msInv I F) := by
  have hinv_ms := MSUALG_3.msInv_isMSFunOf hF h1 h2
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hiI : i ∈ I := hinv_ms.1.2 ▸ hi
    rw [MSUALG_3.def4 hiI]
    exact FUNCT_1.th40 (hF.2 i hiI).1.1 (h1 i (hF.1.2.symm ▸ hiI))
  · rw [MSUALG_3.def4 hi, (FUNCT_1.th33 (h1 i (hF.1.2.symm ▸ hi))).2.symm]
    exact (hF.2 i hi).2.1 (hBne i hi)

/-- `AUTALG_1:13` (`Th13`) — if `F : ManySortedFunction of A, B` is `1-1` and `onto`,
    then `(F"")"" = F`. -/
theorem th13 {I A B F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (h1 : MSUALG_3.isMSOneToOne F) :
    MSUALG_3.msInv I (MSUALG_3.msInv I F) = F := by
  have hL_ms := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.inv (FUNCT_1.apply (MSUALG_3.msInv I F) i))
  refine FUNCT_1.th2 hL_ms.1 hF.1.1 (hL_ms.2.trans hF.1.2.symm) fun i hi => ?_
  have hiI : i ∈ I := hL_ms.2 ▸ hi
  rw [MSUALG_3.def4 hiI, MSUALG_3.def4 hiI]
  exact FUNCT_1.th43 (hF.2 i hiI).1.1 (h1 i (hF.1.2.symm ▸ hiI))

/-- `AUTALG_1:14` (`Th14`) — if `F, G` are `Function-yielding` and `1-1`, then `G ** F` is `1-1`. -/
theorem th14 {F G : TarskiSet.{u}}
    (hFfy : FUNCOP_1.isFunctionYielding F) (hGfy : FUNCOP_1.isFunctionYielding G)
    (hF1 : MSUALG_3.isMSOneToOne F) (hG1 : MSUALG_3.isMSOneToOne G) :
    MSUALG_3.isMSOneToOne (PBOOLE.msComp G F) := fun i hi => by
  have hd := PBOOLE.def19 G F
  rw [hd.2 i hi]
  rw [hd.1, XBOOLE_0.def4] at hi
  exact FUNCT_1.th24 (hFfy i hi.1).2 (hGfy i hi.2).2 (hF1 i hi.1) (hG1 i hi.2)

/-- `AUTALG_1:15` (`Th15`) — if `F : A → B` and `G : B → C` are `onto`, then `G ** F` is `onto`. -/
theorem th15 {I A B C F G : TarskiSet.{u}}
    (hCne : ∀ i, i ∈ I → FUNCT_1.apply C i ≠ (∅ : TarskiSet.{u}))
    (hF : PBOOLE.isManySortedFunctionOf I A B F) (hG : PBOOLE.isManySortedFunctionOf I B C G)
    (hFo : MSUALG_3.isMSOnto I B F) (hGo : MSUALG_3.isMSOnto I C G) :
    MSUALG_3.isMSOnto I C (PBOOLE.msComp G F) := fun i hi => by
  have hd := PBOOLE.def19 G F
  have hi_dom : i ∈ RELAT_1.dom (PBOOLE.msComp G F) := by
    rw [hd.1, hG.1.2, hF.1.2, XBOOLE_1.th28 (fun _ h => h)]; exact hi
  rw [hd.2 i hi_dom]
  have hdomG : RELAT_1.dom (FUNCT_1.apply G i) = RELAT_1.rng (FUNCT_1.apply F i) := by
    rw [(hG.2 i hi).2.1 (hCne i hi), hFo i hi]
  rw [RELAT_1.th28 (fun _ h => hdomG ▸ h), hGo i hi]

/-- `AUTALG_1:16` (`Th16`) — `(G ** F)"" = (F"") ** (G"")`. -/
theorem th16 {I A B C F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F) (hG : PBOOLE.isManySortedFunctionOf I B C G)
    (hF1 : MSUALG_3.isMSOneToOne F) (hG1 : MSUALG_3.isMSOneToOne G) :
    MSUALG_3.msInv I (PBOOLE.msComp G F) =
      PBOOLE.msComp (MSUALG_3.msInv I F) (MSUALG_3.msInv I G) := by
  have hL_ms := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.inv (FUNCT_1.apply (PBOOLE.msComp G F) i))
  have hR_fun := PBOOLE.msComp_isFunction (MSUALG_3.msInv I F) (MSUALG_3.msInv I G)
  have hdR := PBOOLE.def19 (MSUALG_3.msInv I F) (MSUALG_3.msInv I G)
  have hR_dom : RELAT_1.dom (PBOOLE.msComp (MSUALG_3.msInv I F) (MSUALG_3.msInv I G)) = I := by
    rw [hdR.1]
    unfold MSUALG_3.msInv
    rw [(PBOOLE.msLambda_isManySortedSet I _).2, (PBOOLE.msLambda_isManySortedSet I _).2,
        XBOOLE_1.th28 (fun _ h => h)]
  refine FUNCT_1.th2 hL_ms.1 hR_fun (hL_ms.2.trans hR_dom.symm) fun i hi => ?_
  have hiI : i ∈ I := hL_ms.2 ▸ hi
  have hdGF := PBOOLE.def19 G F
  have hiGF : i ∈ RELAT_1.dom (PBOOLE.msComp G F) := by
    rw [hdGF.1, hG.1.2, hF.1.2, XBOOLE_1.th28 (fun _ h => h)]; exact hiI
  rw [MSUALG_3.def4 hiI, hdGF.2 i hiGF, hdR.2 i (hR_dom.symm ▸ hiI),
      MSUALG_3.def4 hiI, MSUALG_3.def4 hiI]
  exact FUNCT_1.th44 (hF.2 i hiI).1.1 (hG.2 i hiI).1.1
    (hF1 i (hF.1.2.symm ▸ hiI)) (hG1 i (hG.1.2.symm ▸ hiI))

/-- `AUTALG_1:17` (`Th17`) — if `F : A → B` is `1-1` and `onto` and `G ** F = id A`, then `G = F""`. -/
theorem th17 {I A B F G : TarskiSet.{u}}
    (hAne : ∀ i, i ∈ I → FUNCT_1.apply A i ≠ (∅ : TarskiSet.{u}))
    (hBne : ∀ i, i ∈ I → FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}))
    (hF : PBOOLE.isManySortedFunctionOf I A B F) (hG : PBOOLE.isManySortedFunctionOf I B A G)
    (hF1 : MSUALG_3.isMSOneToOne F) (hFo : MSUALG_3.isMSOnto I B F)
    (hGF : PBOOLE.msComp G F = MSUALG_3.msId I A) :
    G = MSUALG_3.msInv I F := by
  have hinv := MSUALG_3.msInv_isMSFunOf hF hF1 hFo
  refine FUNCT_1.th2 hG.1.1 hinv.1.1 (hG.1.2.trans hinv.1.2.symm) fun i hi => ?_
  have hiI : i ∈ I := hG.1.2 ▸ hi
  rw [MSUALG_3.def4 hiI]
  have hdGF := PBOOLE.def19 G F
  have hiGF : i ∈ RELAT_1.dom (PBOOLE.msComp G F) := by
    rw [hdGF.1, hG.1.2, hF.1.2, XBOOLE_1.th28 (fun _ h => h)]; exact hiI
  have hcomp_i : RELAT_1.comp (FUNCT_1.apply F i) (FUNCT_1.apply G i) = RELAT_1.id (FUNCT_1.apply A i) := by
    have := congrArg (fun f => FUNCT_1.apply f i) hGF
    rw [hdGF.2 i hiGF, MSUALG_3.def1 hiI] at this
    exact this
  have hdomG : RELAT_1.dom (FUNCT_1.apply G i) = RELAT_1.rng (FUNCT_1.apply F i) := by
    rw [(hG.2 i hiI).2.1 (hAne i hiI), hFo i hiI]
  have hdomF : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i := (hF.2 i hiI).2.1 (hBne i hiI)
  exact FUNCT_1.th41 (hF.2 i hiI).1.1 (hG.2 i hiI).1.1 (hF1 i (hF.1.2.symm ▸ hiI))
    hdomG.symm (hdomF.symm ▸ hcomp_i)

/-- `AUTALG_1:18` (`Th18`) — `A is_transformable_to B → (Funcs)(A, B)` is `non-empty`. -/
theorem th18 {I A B : TarskiSet.{u}}
    (htr : PZFMISC1.is_transformable_to I A B) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (PBOOLE.msFuncs I A B) := by
  intro hmem
  have hms := PBOOLE.msFuncs_isManySortedSet I A B
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨i, hi, h0⟩
  rw [hms.2] at hi
  rw [PBOOLE.def17 hi] at h0
  by_cases hBi : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
  · have hAi : FUNCT_1.apply A i = (∅ : TarskiSet.{u}) := htr i hi hBi
    rw [hAi, hBi] at h0
    have hne := FUNCT_2.Funcs_diag_nonempty (∅ : TarskiSet.{u})
    exact hne h0.symm
  · exact FUNCT_2.Funcs_nonempty_of_ne_cod (FUNCT_1.apply A i) (FUNCT_1.apply B i) hBi h0.symm

/-- Cluster registration: `(Funcs)(A, A)` is `non-empty`. -/
theorem msFuncs_diag_isNonEmpty (I A : TarskiSet.{u}) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (PBOOLE.msFuncs I A A) :=
  th18 (PZFMISC1.is_transformable_to_refl I A)

/-- `AUTALG_1:def 4` — `MSFuncs(A, B) = product (Funcs)(A, B)`. -/
noncomputable def MSFuncs (I A B : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.product (PBOOLE.msFuncs I A B)

/-- Non-emptiness of `MSFuncs(A, B)` when `A is_transformable_to B`. -/
theorem MSFuncs_nonEmpty {I A B : TarskiSet.{u}}
    (htr : PZFMISC1.is_transformable_to I A B) :
    MSFuncs I A B ≠ (∅ : TarskiSet.{u}) := by
  intro h
  exact th18 htr ((CARD_3.th26 (PBOOLE.msFuncs_isManySortedSet I A B).1).mp h)

/-- `AUTALG_1:19` (`Th19`) — if `A is_transformable_to B` and `x ∈ MSFuncs(A, B)`,
    then `x : ManySortedFunction of A, B`. -/
theorem th19 {I A B x : TarskiSet.{u}}
    (_htr : PZFMISC1.is_transformable_to I A B)
    (hx : x ∈ MSFuncs I A B) :
    PBOOLE.isManySortedFunctionOf I A B x := by
  have hms := PBOOLE.msFuncs_isManySortedSet I A B
  rcases (CARD_3.def5 hms.1 x).mp hx with ⟨g, hgfun, rfl, hdom, hmem⟩
  refine ⟨⟨hgfun, hdom.trans hms.2⟩, fun i hi => ?_⟩
  have hgi := hmem i (hms.2.symm ▸ hi)
  rw [PBOOLE.def17 hi] at hgi
  rcases (FUNCT_2.def2 (FUNCT_1.apply A i) (FUNCT_1.apply B i) (FUNCT_1.apply x i)).mp hgi with
    ⟨f, hff, hfeq, hdomf, hrngf⟩
  rw [hfeq]; exact FUNCT_2.functionOf_of hff hdomf hrngf

/-- `AUTALG_1:20` (`Th20`) — if `A is_transformable_to B` and `g : ManySortedFunction of A, B`,
    then `g ∈ MSFuncs(A, B)`. -/
theorem th20 {I A B g : TarskiSet.{u}}
    (htr : PZFMISC1.is_transformable_to I A B)
    (hg : PBOOLE.isManySortedFunctionOf I A B g) :
    g ∈ MSFuncs I A B := by
  have hms := PBOOLE.msFuncs_isManySortedSet I A B
  refine (CARD_3.def5 hms.1 g).mpr ⟨g, hg.1.1, rfl, hg.1.2.trans hms.2.symm, fun i hi => ?_⟩
  rw [hms.2] at hi
  rw [PBOOLE.def17 hi]
  have hgi := hg.2 i hi
  by_cases hBi : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
  · have hAi : FUNCT_1.apply A i = (∅ : TarskiSet.{u}) := htr i hi hBi
    have h0 : FUNCT_1.apply g i = (∅ : TarskiSet.{u}) := by
      have hsub := FUNCT_2.functionOf_rng_sub hgi
      rw [hBi] at hsub
      exact RELAT_1.th41 hgi.1.1.1 (Or.inr (XBOOLE_1.th3 hsub))
    rw [h0, hAi, hBi]
    exact (FUNCT_2.def2 ∅ ∅ ∅).mpr ⟨∅, FUNCT_1.empty_isFunction, rfl, RELAT_1.th38.1,
      fun _ hy => (not_mem_empty _ (RELAT_1.th38.2 ▸ hy)).elim⟩
  · exact (FUNCT_2.def2 _ _ _).mpr ⟨FUNCT_1.apply g i, hgi.1.1, rfl, hgi.2.1 hBi, FUNCT_2.functionOf_rng_sub hgi⟩

/-- Cluster registrations (`AUTALG_1`): `id A` is `onto` and `1-1`. -/
theorem msId_isMSOnto (I A : TarskiSet.{u}) :
    MSUALG_3.isMSOnto I A (MSUALG_3.msId I A) :=
  MSUALG_3.msId_onto I A

theorem msId_isMSOneToOne (I A : TarskiSet.{u}) :
    MSUALG_3.isMSOneToOne (MSUALG_3.msId I A) :=
  MSUALG_3.msId_oneToOne I A

/-! ## Section 3: Automorphism Group of a Many-Sorted Algebra (`Def5`–`Def7`, `Th21`–`Th30`) -/

/-- `AUTALG_1:mode` — `MSFunctionSet of U1, U2`: a non-empty subset of `MSFuncs(U1.Sorts, U2.Sorts)`. -/
def isMSFunctionSet {S : MSUALG_1.ManySortedSign.{u}} (U1 U2 : MSUALG_1.MSAlgebra S)
    (X : TarskiSet.{u}) : Prop :=
  X ≠ (∅ : TarskiSet.{u}) ∧ X ⊆ MSFuncs S.carrier U1.Sorts U2.Sorts

/-- `AUTALG_1:21` (`Th21`) — `id U1.Sorts ∈ MSFuncs(U1.Sorts, U1.Sorts)`. -/
theorem th21 {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) :
    MSUALG_3.msId S.carrier U1.Sorts ∈ MSFuncs S.carrier U1.Sorts U1.Sorts :=
  th20 (PZFMISC1.is_transformable_to_refl S.carrier U1.Sorts)
    (MSUALG_3.msId_isMSFunOf S.carrier U1.sorts_ms)

/-- `AUTALG_1:def 5` — `MSAAut U1`: the set of all automorphisms of `U1`. -/
noncomputable def MSAAut {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  sep (MSFuncs S.carrier U1.Sorts U1.Sorts) (fun h => MSUALG_3.isIsomorphism U1 U1 h)

private theorem alg_apply_ne {S : MSUALG_1.ManySortedSign.{u}} {U : MSUALG_1.MSAlgebra S}
    (hUne : MSUALG_1.isNonEmpty U.toManySorted) {i : TarskiSet.{u}} (hi : i ∈ S.carrier) :
    FUNCT_1.apply U.Sorts i ≠ (∅ : TarskiSet.{u}) := by
  intro he
  exact hUne ((FUNCT_1.def3 U.sorts_ms.1.2).mpr ⟨i, U.sorts_ms.2.symm ▸ hi, he.symm⟩)

/-- Specification for `AUTALG_1:def 5`. -/
theorem def5 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) :
    isMSFunctionSet U1 U1 (MSAAut U1) ∧
    ∀ h, MSUALG_3.isMSFunOf U1 U1 h → (h ∈ MSAAut U1 ↔ MSUALG_3.isIsomorphism U1 U1 h) := by
  have hid : MSUALG_3.msId S.carrier U1.Sorts ∈ MSAAut U1 :=
    mem_sep.mpr ⟨th21 U1, ⟨⟨MSUALG_3.th9 U1 hSne, msId_isMSOnto S.carrier U1.Sorts⟩,
      ⟨MSUALG_3.th9 U1 hSne, msId_isMSOneToOne S.carrier U1.Sorts⟩⟩⟩
  refine ⟨⟨fun h => not_mem_empty _ (h ▸ hid), fun _ hx => (mem_sep.mp hx).1⟩, fun h hh => ?_⟩
  unfold MSAAut; rw [mem_sep]
  have hmem : h ∈ MSFuncs S.carrier U1.Sorts U1.Sorts :=
    th20 (PZFMISC1.is_transformable_to_refl S.carrier U1.Sorts) hh
  exact ⟨fun h1 => h1.2, fun h2 => ⟨hmem, h2⟩⟩

/-- Every element of `MSAAut U1` is an `MSFunOf U1 U1` and an isomorphism. -/
theorem mem_MSAAut_props {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S}
    {f : TarskiSet.{u}} (hf : f ∈ MSAAut U1) :
    MSUALG_3.isMSFunOf U1 U1 f ∧ MSUALG_3.isIsomorphism U1 U1 f := by
  rcases mem_sep.mp hf with ⟨hfn, hiso⟩
  exact ⟨th19 (PZFMISC1.is_transformable_to_refl S.carrier U1.Sorts) hfn, hiso⟩

/-- `AUTALG_1:22` (`Th22`) — every element of `MSAAut U1` lies in `MSFuncs(U1.Sorts, U1.Sorts)`. -/
theorem th22 {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S}
    {f : TarskiSet.{u}} (hf : f ∈ MSAAut U1) :
    f ∈ MSFuncs S.carrier U1.Sorts U1.Sorts :=
  (mem_sep.mp hf).1

/-- `AUTALG_1:23` (`Th23`) — `MSAAut U1 ⊆ MSFuncs(U1.Sorts, U1.Sorts)`. -/
theorem th23 {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) :
    MSAAut U1 ⊆ MSFuncs S.carrier U1.Sorts U1.Sorts :=
  fun _ hx => th22 hx

/-- `AUTALG_1:Lm3` — every `f ∈ MSAAut U1` is `1-1` and `onto`. -/
theorem lm3 {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S}
    {f : TarskiSet.{u}} (hf : f ∈ MSAAut U1) :
    MSUALG_3.isMSOneToOne f ∧ MSUALG_3.isMSOnto S.carrier U1.Sorts f := by
  obtain ⟨_, hiso⟩ := mem_MSAAut_props hf
  exact ⟨hiso.2.2, hiso.1.2⟩

/-- `AUTALG_1:24` (`Th24`) — `id U1.Sorts ∈ MSAAut U1`. -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) :
    MSUALG_3.msId S.carrier U1.Sorts ∈ MSAAut U1 :=
  ((def5 hSne U1).2 _ (MSUALG_3.msId_isMSFunOf S.carrier U1.sorts_ms)).mpr
    ⟨⟨MSUALG_3.th9 U1 hSne, msId_isMSOnto S.carrier U1.Sorts⟩,
     ⟨MSUALG_3.th9 U1 hSne, msId_isMSOneToOne S.carrier U1.Sorts⟩⟩

/-- `AUTALG_1:25` (`Th25`) — if `f ∈ MSAAut U1`, then `f"" ∈ MSAAut U1`. -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted)
    {f : TarskiSet.{u}} (hf : f ∈ MSAAut U1) :
    MSUALG_3.msInv S.carrier f ∈ MSAAut U1 := by
  obtain ⟨hfn, hiso⟩ := mem_MSAAut_props hf
  have hinv_fn := MSUALG_3.msInv_isMSFunOf hfn hiso.2.2 hiso.1.2
  have hinv_iso := MSUALG_3.th14 hSne hfn hinv_fn hiso rfl hUne hUne
  exact ((def5 hSne U1).2 _ hinv_fn).mpr hinv_iso

/-- `AUTALG_1:26` (`Th26`) — if `f1, f2 ∈ MSAAut U1`, then `f1 ** f2 ∈ MSAAut U1`. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted)
    {f1 f2 : TarskiSet.{u}} (hf1 : f1 ∈ MSAAut U1) (hf2 : f2 ∈ MSAAut U1) :
    PBOOLE.msComp f1 f2 ∈ MSAAut U1 := by
  obtain ⟨hfn1, hiso1⟩ := mem_MSAAut_props hf1
  obtain ⟨hfn2, hiso2⟩ := mem_MSAAut_props hf2
  have hne : ∀ i, i ∈ S.carrier → FUNCT_1.apply U1.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun _ hi => alg_apply_ne hUne hi
  have hcomp_fn := MSUALG_3.msComp_isMSFunOf hfn2 hfn1 hne hne
  have hcomp_iso := MSUALG_3.th15 hSne hfn2 hfn1 hiso2 hiso1 hUne hUne hUne
  exact ((def5 hSne U1).2 _ hcomp_fn).mpr hcomp_iso

/-- `AUTALG_1:27` (`Th27`) — if `f ∈ UAAut UA`, then `0 .--> f ∈ MSAAut (MSAlg UA)`. -/
theorem th27 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f : TarskiSet.{u}} (hf : f ∈ UAAut UA) :
    FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) f ∈ MSAAut (MSUALG_1.MSAlg UA hUA) := by
  obtain ⟨hfn, hiso⟩ := mem_UAAut_props hf
  have h1 := MSUHOM_1.MSAlgHom_isMSFunOf hUA hUA rfl hfn
  have h2 := MSUHOM_1.th20 hUA hUA hfn hiso
  have h9 := (MSUHOM_1.th9 (MSUALG_1.MSAlg UA hUA) MSUALG_1.singleton_zero_nonEmpty).symm
  rw [h9] at h1 h2
  exact ((def5 MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA hUA)).2 _ h1).mpr h2

/-- `AUTALG_1:def 6` — `MSAAutComp U1`: binary operation `(x, y) ↦ y ** x` on `MSAAut U1`. -/
noncomputable def MSAAutComp {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product (MSAAut U1) (MSAAut U1))
    (fun p => PBOOLE.msComp (XTUPLE_0.snd p) (XTUPLE_0.fst p)))

/-- Specification for `AUTALG_1:def 6`. -/
theorem def6 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted) :
    BINOP_1.isBinOp (MSAAutComp U1) (MSAAut U1) ∧
    ∀ x y, x ∈ MSAAut U1 → y ∈ MSAAut U1 →
      FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair x y) = PBOOLE.msComp y x := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product (MSAAut U1) (MSAAut U1))
    (fun p => PBOOLE.msComp (XTUPLE_0.snd p) (XTUPLE_0.fst p)))
  have happ : ∀ x y, x ∈ MSAAut U1 → y ∈ MSAAut U1 →
      FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair x y) = PBOOLE.msComp y x := fun x y hx hy => by
    unfold MSAAutComp
    rw [hspec.2.2 _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  refine ⟨FUNCT_2.functionOf_of hspec.1 hspec.2.1 (fun z hz => ?_), happ⟩
  rcases (FUNCT_1.def3 hspec.1.2).mp hz with ⟨p, hp, rfl⟩
  rw [hspec.2.1] at hp
  rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨x, y, hx, hy, rfl⟩
  rw [hspec.2.2 _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact th26 hSne hUne hy hx

/-- `AUTALG_1:def 7` — `MSAAutGroup U1 = multMagma (# MSAAut U1, MSAAutComp U1 #)`. -/
noncomputable def MSAAutGroup {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) (hUne : MSUALG_1.isNonEmpty U1.toManySorted) :
    ALGSTR_0.MultMagma.{u} where
  carrier := MSAAut U1
  multF := MSAAutComp U1
  multF_binOp := (def6 hSne hUne).1

/-- Coherence for `AUTALG_1:def 7`: `MSAAutGroup U1` is a `Group`. -/
theorem MSAAutGroup_isGroup {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted) :
    GROUP_1.isGroup (MSAAutGroup hSne U1 hUne) := by
  have hd6 := def6 hSne hUne
  have hne : (MSAAutGroup hSne U1 hUne).carrier ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty (MSUALG_3.msId S.carrier U1.Sorts) (by
      have hm : MSUALG_3.msId S.carrier U1.Sorts ∈ (MSAAutGroup hSne U1 hUne).carrier := th24 hSne U1
      rw [h] at hm; exact hm)
  have hUapply : ∀ i, i ∈ S.carrier → FUNCT_1.apply U1.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun _ hi => alg_apply_ne hUne hi
  have hgl : GROUP_1.isGroupLike (MSAAutGroup hSne U1 hUne) := by
    refine ⟨MSUALG_3.msId S.carrier U1.Sorts, el_of_mem (th24 hSne U1), fun x hx_el => ?_⟩
    have hx : x ∈ MSAAut U1 := mem_of_el hne hx_el
    obtain ⟨hfnx, hisox⟩ := mem_MSAAut_props hx
    have hinv_fn := MSUALG_3.msInv_isMSFunOf hfnx hisox.2.2 hisox.1.2
    have h5 := MSUALG_3.th5 U1.sorts_ms U1.sorts_ms hUapply hfnx hinv_fn hisox.2.2 hisox.1.2 rfl
    refine ⟨?_, ?_, MSUALG_3.msInv S.carrier x, el_of_mem (th25 hSne hUne hx), ?_, ?_⟩
    · change FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair x (MSUALG_3.msId S.carrier U1.Sorts)) = x
      rw [hd6.2 x _ hx (th24 hSne U1), MSUALG_3.th4 hfnx]
    · change FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair (MSUALG_3.msId S.carrier U1.Sorts) x) = x
      rw [hd6.2 _ x (th24 hSne U1) hx, MSUALG_3.comp_msId_left hfnx]
    · change FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair x (MSUALG_3.msInv S.carrier x)) = MSUALG_3.msId S.carrier U1.Sorts
      rw [hd6.2 x _ hx (th25 hSne hUne hx), h5.2]
    · change FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair (MSUALG_3.msInv S.carrier x) x) = MSUALG_3.msId S.carrier U1.Sorts
      rw [hd6.2 _ x (th25 hSne hUne hx) hx, h5.1]
  have hassoc : GROUP_1.isAssociative (MSAAutGroup hSne U1 hUne) := by
    intro x y z hx_el hy_el hz_el
    have hx : x ∈ MSAAut U1 := mem_of_el hne hx_el
    have hy : y ∈ MSAAut U1 := mem_of_el hne hy_el
    have hz : z ∈ MSAAut U1 := mem_of_el hne hz_el
    change FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair (FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair x y)) z) =
      FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair x (FUNCT_1.apply (MSAAutComp U1) (TARSKI.pair y z)))
    rw [hd6.2 x y hx hy, hd6.2 y z hy hz,
        hd6.2 (PBOOLE.msComp y x) z (th26 hSne hUne hy hx) hz,
        hd6.2 x (PBOOLE.msComp z y) hx (th26 hSne hUne hz hy)]
    exact (PBOOLE.th140 x y z).symm
  exact ⟨hne, hgl, hassoc⟩

/-- `AUTALG_1:28` (`Th28`) — multiplication in `MSAAutGroup U1` is `g ** f`. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted)
    {f g : TarskiSet.{u}} (hf : f ∈ MSAAut U1) (hg : g ∈ MSAAut U1) :
    ALGSTR_0.mul (MSAAutGroup hSne U1 hUne) f g = PBOOLE.msComp g f :=
  (def6 hSne hUne).2 f g hf hg

/-- `AUTALG_1:29` (`Th29`) — `id U1.Sorts = 1_(MSAAutGroup U1)`. -/
theorem th29 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted) :
    MSUALG_3.msId S.carrier U1.Sorts = GROUP_1.oneG (MSAAutGroup hSne U1 hUne) := by
  have hG := MSAAutGroup_isGroup hSne hUne
  have hone := GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (el_of_mem (th24 hSne U1))
  have h1m : GROUP_1.oneG (MSAAutGroup hSne U1 hUne) ∈ MSAAut U1 :=
    mem_of_el hG.1 (GROUP_1.oneG_isElement (MSAAutGroup hSne U1 hUne))
  obtain ⟨hfn1, _⟩ := mem_MSAAut_props h1m
  have hmul : ALGSTR_0.mul (MSAAutGroup hSne U1 hUne) (MSUALG_3.msId S.carrier U1.Sorts)
      (GROUP_1.oneG (MSAAutGroup hSne U1 hUne)) = GROUP_1.oneG (MSAAutGroup hSne U1 hUne) := by
    rw [th28 hSne hUne (th24 hSne U1) h1m, MSUALG_3.comp_msId_left hfn1]
  exact hone.1.symm.trans hmul

/-- `AUTALG_1:30` (`Th30`) — inverse in `MSAAutGroup U1` coincides with `f""`. -/
theorem th30 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hUne : MSUALG_1.isNonEmpty U1.toManySorted)
    {f : TarskiSet.{u}} (hf : f ∈ MSAAut U1) :
    MSUALG_3.msInv S.carrier f = GROUP_1.invG (MSAAutGroup hSne U1 hUne) f := by
  have hG := MSAAutGroup_isGroup hSne hUne
  obtain ⟨hfn, hiso⟩ := mem_MSAAut_props hf
  have hUapply : ∀ i, i ∈ S.carrier → FUNCT_1.apply U1.Sorts i ≠ (∅ : TarskiSet.{u}) :=
    fun _ hi => alg_apply_ne hUne hi
  have hinv_fn := MSUALG_3.msInv_isMSFunOf hfn hiso.2.2 hiso.1.2
  have h5 := MSUALG_3.th5 U1.sorts_ms U1.sorts_ms hUapply hfn hinv_fn hiso.2.2 hiso.1.2 rfl
  have hinv_spec := GROUP_1.invG_spec hG (el_of_mem hf)
  have hinv_m : GROUP_1.invG (MSAAutGroup hSne U1 hUne) f ∈ MSAAut U1 :=
    mem_of_el hG.1 (GROUP_1.invG_isElement (MSAAutGroup hSne U1 hUne) f)
  have h1 : ALGSTR_0.mul (MSAAutGroup hSne U1 hUne) (MSUALG_3.msInv S.carrier f)
      (ALGSTR_0.mul (MSAAutGroup hSne U1 hUne) f (GROUP_1.invG (MSAAutGroup hSne U1 hUne) f)) =
      MSUALG_3.msInv S.carrier f := by
    rw [hinv_spec.1,
        (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (el_of_mem (th25 hSne hUne hf))).1]
  have h2 : ALGSTR_0.mul (MSAAutGroup hSne U1 hUne)
      (ALGSTR_0.mul (MSAAutGroup hSne U1 hUne) (MSUALG_3.msInv S.carrier f) f)
      (GROUP_1.invG (MSAAutGroup hSne U1 hUne) f) =
      GROUP_1.invG (MSAAutGroup hSne U1 hUne) f := by
    rw [th28 hSne hUne (th25 hSne hUne hf) hf, h5.1, th29 hSne hUne,
        (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (el_of_mem hinv_m)).2]
  exact h1.symm.trans ((hG.2.2 _ _ _ (el_of_mem (th25 hSne hUne hf)) (el_of_mem hf) (el_of_mem hinv_m)).symm.trans h2)

/-! ## Section 4: Isomorphism `UAAutGroup UA ≅ MSAAutGroup (MSAlg UA)` (`Th31`–`Th35`) -/

/-- `AUTALG_1:31` (`Th31`) — for `F : ManySortedFunction of MSAlg UA1, (MSAlg UA2 Over MSSign UA1)`,
    `F.0` is a `Function of UA1.carrier, UA2.carrier`. -/
theorem th31 {UA1 UA2 : UNIALG_1.UAStr.{u}}
    (hUA1 : UNIALG_1.isUniversalAlgebra UA1) (hUA2 : UNIALG_1.isUniversalAlgebra UA2)
    (hsim : UNIALG_2.areSimilar UA1 UA2)
    {F : TarskiSet.{u}}
    (hF : MSUALG_3.isMSFunOf (MSUALG_1.MSAlg UA1 hUA1)
      (MSUHOM_1.algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA2 hUA2)
        (MSUHOM_1.th10 hsim ▸ MSUHOM_1.sigLe_refl (MSUALG_1.MSSign UA1) MSUALG_1.singleton_zero_nonEmpty))
      F) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply F ∅) UA1.carrier UA2.carrier := by
  have h0S : (∅ : TarskiSet.{u}) ∈ (MSUALG_1.MSSign UA1).carrier := zero_mem_singleton
  have h0 := hF.2 ∅ h0S
  unfold MSUHOM_1.algOver MSUALG_1.MSAlg MSUALG_1.MSSorts at h0; simp only at h0
  rw [FUNCOP_1.th72,
      FUNCT_1.th49 (FUNCOP_1.dotArrow_isFunction ∅ UA2.carrier).2 h0S,
      FUNCOP_1.th72] at h0
  exact h0

/-- `AUTALG_1:32` (`Th32`) — for `f ∈ UAAut UA`, `0 .--> f : ManySortedFunction of MSAlg UA, MSAlg UA`. -/
theorem th32 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {f : TarskiSet.{u}} (hf : f ∈ UAAut UA) :
    MSUALG_3.isMSFunOf (MSUALG_1.MSAlg UA hUA) (MSUALG_1.MSAlg UA hUA)
      (FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) f) :=
  (mem_MSAAut_props (th27 hUA hf)).1

/-- `AUTALG_1:33` (`Th33`) — the map `x ↦ 0 .--> x` from `UAAut UA` to `MSAAut (MSAlg UA)`
    is a group homomorphism `UAAutGroup UA → MSAAutGroup (MSAlg UA)`. -/
theorem th33 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {h : TarskiSet.{u}} (hfun : FUNCT_1.isFunction h)
    (hdom : RELAT_1.dom h = UAAut UA)
    (hval : ∀ x, x ∈ UAAut UA → FUNCT_1.apply h x = FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) x) :
    GROUP_6.isHomomorphism (UAAutGroup UA hUA)
      (MSAAutGroup MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA hUA) (MSUALG_1.MSAlg_isNonEmpty hUA))
      h := by
  have hfn : FUNCT_2.isFunctionOf h (UAAut UA) (MSAAut (MSUALG_1.MSAlg UA hUA)) :=
    FUNCT_2.functionOf_of hfun hdom fun y hy => by
      rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, rfl⟩
      rw [hdom] at hx
      rw [hval x hx]
      exact th27 hUA hx
  refine ⟨hfn, fun a b ha hb => ?_⟩
  have hab : ALGSTR_0.mul (UAAutGroup UA hUA) a b = RELAT_1.comp a b := th7 hUA ha hb
  rw [hab, hval _ (th6 hUA hb ha), hval a ha, hval b hb,
      th28 MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg_isNonEmpty hUA) (th27 hUA ha) (th27 hUA hb)]
  exact (MSUHOM_1.th26 a b).symm

/-- `AUTALG_1:34` (`Th34`) — any homomorphism `h : UAAutGroup UA → MSAAutGroup (MSAlg UA)`
    with `h.x = 0 .--> x` is bijective. -/
theorem th34 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA)
    {h : TarskiSet.{u}}
    (hhom : GROUP_6.isHomomorphism (UAAutGroup UA hUA)
      (MSAAutGroup MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA hUA) (MSUALG_1.MSAlg_isNonEmpty hUA))
      h)
    (hval : ∀ x, x ∈ UAAut UA → FUNCT_1.apply h x = FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) x) :
    FUNCT_2.isBijective h (MSAAut (MSUALG_1.MSAlg UA hUA)) := by
  have hneM : MSAAut (MSUALG_1.MSAlg UA hUA) ≠ (∅ : TarskiSet.{u}) :=
    (MSAAutGroup_isGroup MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg_isNonEmpty hUA)).1
  have hdom : RELAT_1.dom h = UAAut UA := hhom.1.2.1 hneM
  refine ⟨?_, ?_⟩
  · -- injective
    refine (FUNCT_1.def4 h).mpr fun x1 x2 hx1 hx2 heq => ?_
    rw [hdom] at hx1 hx2
    rw [hval x1 hx1, hval x2 hx2] at heq
    have := congrArg (fun f => FUNCT_1.apply f ∅) heq
    rw [FUNCOP_1.th72, FUNCOP_1.th72] at this
    exact this
  · -- onto
    apply eq_of_mem; intro y
    constructor
    · exact fun hy => FUNCT_2.functionOf_rng_sub hhom.1 y hy
    · intro hy
      obtain ⟨hFfn, hFiso⟩ := mem_MSAAut_props hy
      have hFeq : y = FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (FUNCT_1.apply y ∅) := th11 hFfn.1
      have h9 := MSUHOM_1.th9 (MSUALG_1.MSAlg UA hUA) MSUALG_1.singleton_zero_nonEmpty
      have hy0_fn : FUNCT_2.isFunctionOf (FUNCT_1.apply y ∅) UA.carrier UA.carrier := by
        have hFfn' : MSUALG_3.isMSFunOf (MSUALG_1.MSAlg UA hUA)
            (MSUHOM_1.algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA hUA)
              (MSUHOM_1.sigLe_refl (MSUALG_1.MSSign UA) MSUALG_1.singleton_zero_nonEmpty)) y := by
          rw [← h9]; exact hFfn
        exact th31 hUA hUA rfl hFfn'
      have hy0_iso : ALG_1.isIsomorphism UA UA (FUNCT_1.apply y ∅) := by
        have hFiso' : MSUALG_3.isIsomorphism (MSUALG_1.MSAlg UA hUA)
            (MSUHOM_1.algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA hUA)
              (MSUHOM_1.sigLe_refl (MSUALG_1.MSSign UA) MSUALG_1.singleton_zero_nonEmpty))
            (MSUHOM_1.MSAlgHom (FUNCT_1.apply y ∅)) := by
          rw [← h9]; unfold MSUHOM_1.MSAlgHom; rw [← hFeq]; exact hFiso
        exact MSUHOM_1.th24 hUA hUA rfl hy0_fn hFiso'
      have hy0_mem : FUNCT_1.apply y ∅ ∈ UAAut UA :=
        ((def1 hUA).2 _ hy0_fn).mpr hy0_iso
      exact (FUNCT_1.def3 hhom.1.1.1.2).mpr
        ⟨FUNCT_1.apply y ∅, hdom.symm ▸ hy0_mem, hFeq.trans (hval _ hy0_mem).symm⟩

/-- `AUTALG_1:35` (`Th35`) — `UAAutGroup UA` and `MSAAutGroup (MSAlg UA)` are isomorphic groups. -/
theorem th35 {UA : UNIALG_1.UAStr.{u}} (hUA : UNIALG_1.isUniversalAlgebra UA) :
    GROUP_6.areIsomorphic (UAAutGroup UA hUA)
      (MSAAutGroup MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg UA hUA) (MSUALG_1.MSAlg_isNonEmpty hUA)) := by
  obtain ⟨h, hfun, hdom, hval⟩ := FUNCT_1.sch_Lambda (UAAut UA) (fun x => FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) x)
  have hhom := th33 hUA hfun hdom hval
  exact ⟨h, hhom, th34 hUA hhom hval⟩

end AUTALG_1
