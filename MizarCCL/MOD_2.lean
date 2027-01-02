/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.CLASSES2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.RLVECT_1
public import MizarCCL.FUNCSDOM
public import MizarCCL.VECTSP_1
public import MizarCCL.VECTSP_2
public import MizarCCL.GRCAT_1

/-!
# MOD_2 — Morphisms of Left Modules and the Field `Z_3`

Lean 4 translation of Mizar `MOD_2` (`vendor/mml/mod_2.miz`).
Covers `TrivialLMod(R)`, homogeneous maps, `LModMorphismStr`, `dom`/`cod`/`fun`,
`ZERO(G, H)`, `LModMorphism`, `Morphism of G, H`, `ID G`, morphism composition
`G * F` and `G *' F` (`Th1`–`Th18`), universe closure (`Th19`–`Th21`, `Th28`–`Th29`),
and the 3-element Fanoian field `Z_3` on `{0, 1, 2}` (`Th22`–`Th27`).
-/

@[expose] public section

namespace MOD_2

open AXIOMS TARSKI XBOOLE_0

universe u

/-! ## Private helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem ne_empty_of_mem {x X : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty x (h ▸ hx)

private theorem elem_mem {S : STRUCT_0.OneSorted.{u}} (hne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x S) : x ∈ S.carrier :=
  SUBSET_1.isElement_mem (fun he => hne (XBOOLE_0.empty_eq he)) hx

theorem mem_elem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    STRUCT_0.isElement x S :=
  SUBSET_1.isElement_of hx

private theorem num1_eq_singleton_empty :
    (CARD_1.num1 : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def1, CARD_1.num1, CARD_1.num0, ORDINAL1.succ_def, XBOOLE_0.def3]
  exact ⟨fun h => h.elim (fun h0 => False.elim (not_mem_empty x h0)) (fun h1 => (TARSKI.def1 _ _).mp h1),
         fun h => Or.inr ((TARSKI.def1 _ _).mpr h)⟩

theorem empty_mem_num1 : (∅ : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := by
  rw [num1_eq_singleton_empty]; exact (TARSKI.def1 _ _).mpr rfl

private theorem eq_empty_of_mem_num1 {x : TarskiSet.{u}} (hx : x ∈ (CARD_1.num1 : TarskiSet.{u})) :
    x = (∅ : TarskiSet.{u}) := by
  rw [num1_eq_singleton_empty] at hx; exact (TARSKI.def1 _ _).mp hx

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ CARD_1.num1 :=
  fun h => not_mem_empty (∅ : TarskiSet.{u}) (h ▸ empty_mem_num1)

private theorem zero_ne_two : (∅ : TarskiSet.{u}) ≠ CARD_1.num2 := by
  intro h
  have h1 : CARD_1.num1 ∈ (CARD_1.num2 : TarskiSet.{u}) := by
    rw [CARD_1.num2, ORDINAL1.succ_def]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  exact not_mem_empty CARD_1.num1 (h ▸ h1)

private theorem one_ne_two : (CARD_1.num1 : TarskiSet.{u}) ≠ CARD_1.num2 := by
  intro h
  have h1 : CARD_1.num1 ∈ (CARD_1.num2 : TarskiSet.{u}) := by
    rw [CARD_1.num2, ORDINAL1.succ_def]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← h] at h1
  exact zero_ne_one (eq_empty_of_mem_num1 h1).symm

/-- `{0, 1, 2}` as a `TarskiSet`. -/
noncomputable abbrev set012 : TarskiSet.{u} :=
  ENUMSET1.enumset3 (∅ : TarskiSet.{u}) CARD_1.num1 CARD_1.num2

theorem mem_set012 {x : TarskiSet.{u}} :
    x ∈ (set012 : TarskiSet.{u}) ↔ x = (∅ : TarskiSet.{u}) ∨ x = CARD_1.num1 ∨ x = CARD_1.num2 :=
  ENUMSET1.def1 _ _ _ _

private theorem set012_ne_empty : (set012 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  ne_empty_of_mem (mem_set012.mpr (Or.inl rfl))

theorem pr2_isFunctionOf (X Y : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (FUNCT_3.pr2 X Y) (ZFMISC_1.product X Y) Y := by
  refine FUNCT_2.functionOf_of (FUNCT_3.pr2_isFunction X Y) (FUNCT_3.pr2_dom X Y) (fun y hy => ?_)
  rcases (FUNCT_1.def3 (FUNCT_3.pr2_isFunction X Y).2).mp hy with ⟨p, hpd, rfl⟩
  rw [FUNCT_3.pr2_dom] at hpd
  rcases (ZFMISC_1.def2 _ _ _).mp hpd with ⟨a, b, ha, hb, rfl⟩
  have hval : FUNCT_1.apply (FUNCT_3.pr2 X Y) (TARSKI.pair a b) = b :=
    (Classical.choose_spec (FUNCT_3.sch_Lambda3 X Y (fun _ y => y))).2.2 a b ha hb
  rw [hval]; exact hb

/-! ## Section 1: `TrivialLMod(R)` and Homogeneous Maps (`Lm1`, `Def1`–`Def2`, `Th1`–`Th2`) -/

/-- `MOD_2:def 1` (`TrivialLMod(R)`): trivial left module over `R` on carrier `1 = {∅}`. -/
noncomputable def TrivialLMod (R : ALGSTR_0.DoubleLoopStr.{u}) :
    VECTSP_1.VectSpStr R.toOneSorted :=
  { carrier := CARD_1.num1
    ZeroF := FUNCT_5.op0
    zeroF_elem := mem_elem empty_mem_num1
    addF := FUNCT_5.op2
    addF_binOp := FUNCT_5.op2_isBinOp
    lmult := FUNCT_3.pr2 R.carrier CARD_1.num1
    lmult_func := pr2_isFunctionOf R.carrier CARD_1.num1 }

/-- `MOD_2:lm 1` (`Lm1`): `TrivialLMod(R)` is a `LeftMod of R`. -/
theorem lm1 (R : ALGSTR_0.DoubleLoopStr.{u}) (hR : FUNCSDOM.isRing R) :
    VECTSP_2.isLeftMod (TrivialLMod R) := by
  have hne : (TrivialLMod R).carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem empty_mem_num1
  have hRne : R.carrier ≠ (∅ : TarskiSet.{u}) := hR.1
  have hall0 : ∀ v, STRUCT_0.isElement v (TrivialLMod R).toOneSorted → v = (∅ : TarskiSet.{u}) :=
    fun v hv => eq_empty_of_mem_num1 (elem_mem hne hv)
  have htriv : ∀ u v, STRUCT_0.isElement u (TrivialLMod R).toOneSorted →
      STRUCT_0.isElement v (TrivialLMod R).toOneSorted → u = v :=
    fun u v hu hv => (hall0 u hu).trans (hall0 v hv).symm
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact htriv _ _ (ALGSTR_0.add_isElement _ hx hy) (ALGSTR_0.add_isElement _ hy hx)
  · intro x y z hx hy hz
    exact htriv _ _
      (ALGSTR_0.add_isElement _ (ALGSTR_0.add_isElement _ hx hy) hz)
      (ALGSTR_0.add_isElement _ hx (ALGSTR_0.add_isElement _ hy hz))
  · intro x hx
    exact htriv _ _ (ALGSTR_0.add_isElement _ hx (mem_elem empty_mem_num1)) hx
  · intro x hx
    refine ⟨∅, mem_elem empty_mem_num1, ?_⟩
    exact hall0 _ (ALGSTR_0.add_isElement _ hx (mem_elem empty_mem_num1))
  · intro x v w hx hv hw
    exact htriv _ _
      (VECTSP_1.smul_isElement _ hRne hne hx (ALGSTR_0.add_isElement _ hv hw))
      (ALGSTR_0.add_isElement _ (VECTSP_1.smul_isElement _ hRne hne hx hv)
        (VECTSP_1.smul_isElement _ hRne hne hx hw))
  · intro x y v hx hy hv
    exact htriv _ _
      (VECTSP_1.smul_isElement _ hRne hne (ALGSTR_0.add_isElement _ hx hy) hv)
      (ALGSTR_0.add_isElement _ (VECTSP_1.smul_isElement _ hRne hne hx hv)
        (VECTSP_1.smul_isElement _ hRne hne hy hv))
  · intro x y v hx hy hv
    exact htriv _ _
      (VECTSP_1.smul_isElement _ hRne hne (ALGSTR_0.mul_isElement _ hx hy) hv)
      (VECTSP_1.smul_isElement _ hRne hne hx (VECTSP_1.smul_isElement _ hRne hne hy hv))
  · intro v hv
    exact htriv _ _ (VECTSP_1.smul_isElement _ hRne hne R.oneF_elem hv) hv

/-- `MOD_2:1` (`Th1`): every vector of `TrivialLMod R` equals `0.TrivialLMod R`. -/
theorem th1 (R : ALGSTR_0.DoubleLoopStr.{u}) {x : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (TrivialLMod R).toOneSorted) :
    x = (TrivialLMod R).ZeroF :=
  eq_empty_of_mem_num1 (elem_mem (ne_empty_of_mem empty_mem_num1) hx)

/-- `MOD_2:def 2` (`isHomogeneous`): `f.(a * x) = a * f.x` for all scalars `a` and vectors `x`. -/
def isHomogeneous {R : STRUCT_0.OneSorted.{u}}
    (G H : VECTSP_1.VectSpStr R) (f : TarskiSet.{u}) : Prop :=
  ∀ a x, STRUCT_0.isElement a R → STRUCT_0.isElement x G.toOneSorted →
    FUNCT_1.apply f (VECTSP_1.smul G a x) = VECTSP_1.smul H a (FUNCT_1.apply f x)

/-- `MOD_2:2` (`Th2`): composition of homogeneous maps is homogeneous. -/
theorem th2 {R : STRUCT_0.OneSorted.{u}} {G H S : VECTSP_1.VectSpStr R}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hHne : H.carrier ≠ (∅ : TarskiSet.{u}))
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f G.carrier H.carrier)
    (hg : FUNCT_2.isFunctionOf g H.carrier S.carrier)
    (hfh : isHomogeneous G H f) (hgh : isHomogeneous H S g) :
    isHomogeneous G S (RELAT_1.comp f g) := by
  intro a x ha hx
  have hax : STRUCT_0.isElement (VECTSP_1.smul G a x) G.toOneSorted :=
    VECTSP_1.smul_isElement G hRne hGne ha hx
  have hxm : x ∈ G.carrier := elem_mem hGne hx
  have haxm : VECTSP_1.smul G a x ∈ G.carrier := elem_mem hGne hax
  have hfxm : FUNCT_1.apply f x ∈ H.carrier := FUNCT_2.th5 hf hHne hxm
  have hdomf : RELAT_1.dom f = G.carrier := ((FUNCT_2.def1 _ _ _).mp hf.2).1 hHne
  have hcf_ax : FUNCT_1.apply (RELAT_1.comp f g) (VECTSP_1.smul G a x) =
      FUNCT_1.apply g (FUNCT_1.apply f (VECTSP_1.smul G a x)) :=
    FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ haxm)
  have hcf_x : FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) :=
    FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hxm)
  rw [hcf_ax, hcf_x, hfh a x ha hx, hgh a (FUNCT_1.apply f x) ha (mem_elem hfxm)]

/-- Cluster registration: `ZeroMap(G, H)` is homogeneous for left modules `G, H` over a ring `R`. -/
theorem ZeroMap_isHomogeneous {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G H : VECTSP_1.VectSpStr R.toOneSorted} (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H) :
    isHomogeneous G H (GRCAT_1.ZeroMap G.toAddLoopStr H.toAddLoopStr) := by
  intro a x ha hx
  have hGne := hG.1
  have hHne := hH.1
  have hRne := hR.1
  have hax : VECTSP_1.smul G a x ∈ G.carrier := elem_mem hGne (VECTSP_1.smul_isElement G hRne hGne ha hx)
  have hxm : x ∈ G.carrier := elem_mem hGne hx
  change FUNCT_1.apply (FUNCOP_1.mapsTo G.carrier H.ZeroF) (VECTSP_1.smul G a x) =
    VECTSP_1.smul H a (FUNCT_1.apply (FUNCOP_1.mapsTo G.carrier H.ZeroF) x)
  rw [FUNCOP_1.th7 hax, FUNCOP_1.th7 hxm]
  have h0H : STRUCT_0.isElement H.ZeroF H.toOneSorted := H.zeroF_elem
  have ha0 : STRUCT_0.isElement (VECTSP_1.smul H a H.ZeroF) H.toOneSorted :=
    VECTSP_1.smul_isElement H hRne hHne ha h0H
  have hdist := hH.2.2.2.2.2.1 a H.ZeroF H.ZeroF ha h0H h0H
  have h00 : ALGSTR_0.add H.toAddMagma H.ZeroF H.ZeroF = H.ZeroF := hH.2.2.2.1 H.ZeroF h0H
  rw [h00] at hdist
  -- a * 0 = a * 0 + a * 0, add right complement of a * 0
  rcases hH.2.2.2.2.1 (VECTSP_1.smul H a H.ZeroF) ha0 with ⟨y, hy, hya⟩
  have h1 : ALGSTR_0.add H.toAddMagma (VECTSP_1.smul H a H.ZeroF) y =
      ALGSTR_0.add H.toAddMagma (ALGSTR_0.add H.toAddMagma (VECTSP_1.smul H a H.ZeroF) (VECTSP_1.smul H a H.ZeroF)) y := by
    rw [← hdist]
  rw [hH.2.2.1 _ _ _ ha0 ha0 hy, hya, hH.2.2.2.1 _ ha0] at h1
  exact h1

/-! ## Section 2: `LModMorphismStr`, `ZERO`, `ID`, and Composition (`Def3`–`Def11`, `Th3`–`Th18`) -/

/-- `MOD_2` struct `LModMorphismStr over R`. -/
structure LModMorphismStr (R : ALGSTR_0.DoubleLoopStr.{u}) where
  Dom : VECTSP_1.VectSpStr R.toOneSorted
  Dom_isLeftMod : VECTSP_2.isLeftMod Dom
  Cod : VECTSP_1.VectSpStr R.toOneSorted
  Cod_isLeftMod : VECTSP_2.isLeftMod Cod
  Fun : TarskiSet.{u}
  Fun_func : FUNCT_2.isFunctionOf Fun Dom.carrier Cod.carrier

/-- `MOD_2:def 3`: `dom(f) = the Dom of f`. -/
def dom {R : ALGSTR_0.DoubleLoopStr.{u}} (f : LModMorphismStr R) :
    VECTSP_1.VectSpStr R.toOneSorted := f.Dom

/-- `MOD_2:def 4`: `cod(f) = the Cod of f`. -/
def cod {R : ALGSTR_0.DoubleLoopStr.{u}} (f : LModMorphismStr R) :
    VECTSP_1.VectSpStr R.toOneSorted := f.Cod

/-- `MOD_2:def 5`: `fun(f) = the Fun of f`. -/
def fn {R : ALGSTR_0.DoubleLoopStr.{u}} (f : LModMorphismStr R) : TarskiSet.{u} := f.Fun

/-- `MOD_2:3` (`Th3`): field accessors of `LModMorphismStr.mk`. -/
theorem th3 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G1 G2 : VECTSP_1.VectSpStr R.toOneSorted}
    (hG1 : VECTSP_2.isLeftMod G1) (hG2 : VECTSP_2.isLeftMod G2)
    {f0 : TarskiSet.{u}} (hf0 : FUNCT_2.isFunctionOf f0 G1.carrier G2.carrier)
    {f : LModMorphismStr R} (hf : f = ⟨G1, hG1, G2, hG2, f0, hf0⟩) :
    dom f = G1 ∧ cod f = G2 ∧ fn f = f0 := by
  subst hf; exact ⟨rfl, rfl, rfl⟩

/-- `MOD_2:def 6`: `ZERO(G, H) = LModMorphismStr(# G, H, ZeroMap(G, H) #)`. -/
noncomputable def ZERO {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H) : LModMorphismStr R :=
  ⟨G, hG, H, hH, GRCAT_1.ZeroMap G.toAddLoopStr H.toAddLoopStr,
    GRCAT_1.ZeroMap_isFunctionOf G.toAddLoopStr H.toAddLoopStr hH.1⟩

/-- `MOD_2:def 7` (`LModMorphism-like`, mode `LModMorphism of R`): `fun(IT)` is additive and homogeneous. -/
def isLModMorphism {R : ALGSTR_0.DoubleLoopStr.{u}} (f : LModMorphismStr R) : Prop :=
  VECTSP_1.isAdditive (dom f).toAddMagma (cod f).toAddMagma (fn f) ∧
  isHomogeneous (dom f) (cod f) (fn f)

/-- Cluster registration: `ZERO(G, H)` is `LModMorphism-like`. -/
theorem ZERO_isLModMorphism {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H) :
    isLModMorphism (ZERO hG hH) :=
  ⟨GRCAT_1.ZeroMap_isAdditive hG.1 hH.2.2.2.1, ZeroMap_isHomogeneous hR hG hH⟩

/-- Cluster registration: existence of a strict `LModMorphism of R`. -/
theorem exists_LModMorphism {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R) :
    ∃ f : LModMorphismStr R, isLModMorphism f :=
  ⟨ZERO (lm1 R hR) (lm1 R hR), ZERO_isLModMorphism hR (lm1 R hR) (lm1 R hR)⟩

/-- `MOD_2:4` (`Th4`): for `F : LModMorphism of R`, `F.Fun` is additive and homogeneous. -/
theorem th4 {R : ALGSTR_0.DoubleLoopStr.{u}} {F : LModMorphismStr R} (hF : isLModMorphism F) :
    VECTSP_1.isAdditive F.Dom.toAddMagma F.Cod.toAddMagma F.Fun ∧ isHomogeneous F.Dom F.Cod F.Fun :=
  hF

/-- `MOD_2:def 8` (mode `Morphism of G, H`): an `LModMorphism` with `dom = G` and `cod = H`. -/
def isMorphismOf {R : ALGSTR_0.DoubleLoopStr.{u}}
    (G H : VECTSP_1.VectSpStr R.toOneSorted) (f : LModMorphismStr R) : Prop :=
  isLModMorphism f ∧ dom f = G ∧ cod f = H

/-- Cluster registration (redefinition): `ZERO(G, H)` is a `Morphism of G, H`. -/
theorem ZERO_isMorphismOf {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H) :
    isMorphismOf G H (ZERO hG hH) :=
  ⟨ZERO_isLModMorphism hR hG hH, rfl, rfl⟩

/-- Cluster registration: existence of a strict `Morphism of G, H`. -/
theorem exists_MorphismOf {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H) :
    ∃ f : LModMorphismStr R, isMorphismOf G H f :=
  ⟨ZERO hG hH, ZERO_isMorphismOf hR hG hH⟩

/-- `MOD_2:5` (`Th5`): if `dom f = G`, `cod f = H`, and `fun f` is additive and homogeneous,
    then `f` is a `Morphism of G, H`. -/
theorem th5 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G H : VECTSP_1.VectSpStr R.toOneSorted} {f : LModMorphismStr R}
    (hdom : dom f = G) (hcod : cod f = H)
    (hadd : VECTSP_1.isAdditive (dom f).toAddMagma (cod f).toAddMagma (fn f))
    (hhom : isHomogeneous (dom f) (cod f) (fn f)) :
    isMorphismOf G H f :=
  ⟨⟨hadd, hhom⟩, hdom, hcod⟩

/-- `MOD_2:6` (`Th6`): if `f : G → H` is additive and homogeneous, then `⟨G, H, f⟩` is a `Morphism of G, H`. -/
theorem th6 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f G.carrier H.carrier)
    (hadd : VECTSP_1.isAdditive G.toAddMagma H.toAddMagma f)
    (hhom : isHomogeneous G H f) :
    isMorphismOf G H ⟨G, hG, H, hH, f, hf⟩ :=
  ⟨⟨hadd, hhom⟩, rfl, rfl⟩

/-- Cluster registration: `id G` is homogeneous. -/
theorem id_isHomogeneous {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G : VECTSP_1.VectSpStr R.toOneSorted} (hG : VECTSP_2.isLeftMod G) :
    isHomogeneous G G (RELAT_1.id G.carrier) := by
  intro a x ha hx
  have hax : VECTSP_1.smul G a x ∈ G.carrier := elem_mem hG.1 (VECTSP_1.smul_isElement G hR.1 hG.1 ha hx)
  have hxm : x ∈ G.carrier := elem_mem hG.1 hx
  rw [FUNCT_1.th18 hax, FUNCT_1.th18 hxm]

theorem id_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X := by
  refine FUNCT_2.functionOf_of (FUNCT_1.id_isFunction X) (RELAT_1.th45 (X := X)).1 ?_
  rw [(RELAT_1.th45 (X := X)).2]

private theorem id_isAdditive {G : ALGSTR_0.AddMagma.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    VECTSP_1.isAdditive G G (RELAT_1.id G.carrier) := by
  intro x y hx hy
  have hxm := elem_mem hGne hx
  have hym := elem_mem hGne hy
  have hxym := elem_mem hGne (ALGSTR_0.add_isElement G hx hy)
  rw [FUNCT_1.th18 hxym, FUNCT_1.th18 hxm, FUNCT_1.th18 hym]

/-- `MOD_2:def 9`: `ID G = LModMorphismStr(# G, G, id G #)`. -/
noncomputable def ID {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G : VECTSP_1.VectSpStr R.toOneSorted} (hG : VECTSP_2.isLeftMod G) : LModMorphismStr R :=
  ⟨G, hG, G, hG, RELAT_1.id G.carrier, id_isFunctionOf G.carrier⟩

theorem ID_isMorphismOf {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G : VECTSP_1.VectSpStr R.toOneSorted} (hG : VECTSP_2.isLeftMod G) :
    isMorphismOf G G (ID hG) :=
  ⟨⟨id_isAdditive hG.1, id_isHomogeneous hR hG⟩, rfl, rfl⟩

/-- `MOD_2:7` (`Th7`): every `Morphism of G, H` has the form `⟨G, H, f⟩` with `f` additive and homogeneous. -/
theorem th7 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H)
    {F : LModMorphismStr R} (hF : isMorphismOf G H F) :
    ∃ (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f G.carrier H.carrier),
      F = ⟨G, hG, H, hH, f, hf⟩ ∧
      VECTSP_1.isAdditive G.toAddMagma H.toAddMagma f ∧ isHomogeneous G H f := by
  rcases F with ⟨D, hD, C, hC, f0, hf0⟩
  rcases hF with ⟨⟨hadd, hhom⟩, hDG, hCH⟩
  change D = G at hDG; change C = H at hCH
  subst hDG; subst hCH
  exact ⟨f0, hf0, rfl, hadd, hhom⟩

/-- `MOD_2:8` (`Th8`): every strict `Morphism of G, H` has the form `⟨G, H, f⟩`. -/
theorem th8 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G H : VECTSP_1.VectSpStr R.toOneSorted}
    (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H)
    {F : LModMorphismStr R} (hF : isMorphismOf G H F) :
    ∃ (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f G.carrier H.carrier),
      F = ⟨G, hG, H, hH, f, hf⟩ := by
  obtain ⟨f, hf, hEq, _, _⟩ := th7 hG hH hF
  exact ⟨f, hf, hEq⟩

/-- `MOD_2:9` (`Th9`): every `LModMorphism of R` is a `Morphism of G, H` for some `G, H`. -/
theorem th9 {R : ALGSTR_0.DoubleLoopStr.{u}} {F : LModMorphismStr R} (hF : isLModMorphism F) :
    ∃ G H : VECTSP_1.VectSpStr R.toOneSorted,
      VECTSP_2.isLeftMod G ∧ VECTSP_2.isLeftMod H ∧ isMorphismOf G H F :=
  ⟨dom F, cod F, F.Dom_isLeftMod, F.Cod_isLeftMod, hF, rfl, rfl⟩

/-- `MOD_2:10` (`Th10`): every strict `LModMorphism of R` equals `⟨G, H, f⟩` for some additive homogeneous `f`. -/
theorem th10 {R : ALGSTR_0.DoubleLoopStr.{u}} {F : LModMorphismStr R} (hF : isLModMorphism F) :
    ∃ (G H : VECTSP_1.VectSpStr R.toOneSorted) (hG : VECTSP_2.isLeftMod G) (hH : VECTSP_2.isLeftMod H)
      (f : TarskiSet.{u}) (hf : FUNCT_2.isFunctionOf f G.carrier H.carrier),
      isMorphismOf G H F ∧ F = ⟨G, hG, H, hH, f, hf⟩ ∧
      VECTSP_1.isAdditive G.toAddMagma H.toAddMagma f ∧ isHomogeneous G H f := by
  rcases F with ⟨D, hD, C, hC, f0, hf0⟩
  exact ⟨D, C, hD, hC, f0, hf0, ⟨hF, rfl, rfl⟩, rfl, hF.1, hF.2⟩

/-- `MOD_2:11` (`Th11`): composable `LModMorphism`s are morphisms `G2 → G3` and `G1 → G2`. -/
theorem th11 {R : ALGSTR_0.DoubleLoopStr.{u}} {g f : LModMorphismStr R}
    (hg : isLModMorphism g) (hf : isLModMorphism f) (hdom : dom g = cod f) :
    ∃ G1 G2 G3 : VECTSP_1.VectSpStr R.toOneSorted,
      VECTSP_2.isLeftMod G1 ∧ VECTSP_2.isLeftMod G2 ∧ VECTSP_2.isLeftMod G3 ∧
      isMorphismOf G2 G3 g ∧ isMorphismOf G1 G2 f :=
  ⟨dom f, cod f, cod g, f.Dom_isLeftMod, f.Cod_isLeftMod, g.Cod_isLeftMod,
    ⟨hg, hdom, rfl⟩, ⟨hf, rfl, rfl⟩⟩

theorem comp_isFunctionOf {X Y Z f g : TarskiSet.{u}}
    (hYne : Y ≠ (∅ : TarskiSet.{u})) (hZne : Z ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) :=
    FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdomf : RELAT_1.dom f = X := ((FUNCT_2.def1 _ _ _).mp hf.2).1 hYne
  have hdomg : RELAT_1.dom g = Y := ((FUNCT_2.def1 _ _ _).mp hg.2).1 hZne
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = X := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (RELAT_1.dom_iff _ _).mp hx with ⟨z, hxz⟩
      rcases (RELAT_1.def8 _ _ _ _).mp hxz with ⟨y, hxy, _⟩
      rw [← hdomf]; exact (RELAT_1.dom_iff _ _).mpr ⟨y, hxy⟩
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ Y := FUNCT_2.th5 hf hYne hx
      have hxy : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf ▸ hx, rfl⟩
      have hyz : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
        (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg ▸ hfx, rfl⟩
      exact (RELAT_1.dom_iff _ _).mpr ⟨FUNCT_1.apply g (FUNCT_1.apply f x),
        (RELAT_1.def8 _ _ _ _).mpr ⟨FUNCT_1.apply f x, hxy, hyz⟩⟩
  refine FUNCT_2.functionOf_of hfn hdom (fun z hz => ?_)
  rcases (RELAT_1.rng_iff _ _).mp hz with ⟨x, hxz⟩
  rcases (RELAT_1.def8 _ _ _ _).mp hxz with ⟨y, _, hyz⟩
  exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2

private theorem comp_isAdditive {G1 G2 G3 : ALGSTR_0.AddMagma.{u}}
    (h1ne : G1.carrier ≠ (∅ : TarskiSet.{u}))
    (h2ne : G2.carrier ≠ (∅ : TarskiSet.{u}))
    (_h3ne : G3.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f G1.carrier G2.carrier)
    (hg : FUNCT_2.isFunctionOf g G2.carrier G3.carrier)
    (hfa : VECTSP_1.isAdditive G1 G2 f) (hga : VECTSP_1.isAdditive G2 G3 g) :
    VECTSP_1.isAdditive G1 G3 (RELAT_1.comp f g) := by
  intro x y hx hy
  have hxm := elem_mem h1ne hx
  have hym := elem_mem h1ne hy
  have hxym := elem_mem h1ne (ALGSTR_0.add_isElement G1 hx hy)
  have hdomf : RELAT_1.dom f = G1.carrier := ((FUNCT_2.def1 _ _ _).mp hf.2).1 h2ne
  have hfx := mem_elem (S := G2.toOneSorted) (FUNCT_2.th5 hf h2ne hxm)
  have hfy := mem_elem (S := G2.toOneSorted) (FUNCT_2.th5 hf h2ne hym)
  rw [FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hxym), FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hxm),
      FUNCT_1.th13 hf.1.1.2 hg.1.1.2 (hdomf ▸ hym), hfa x y hx hy, hga _ _ hfx hfy]

/-- `MOD_2:def 10`: composition `G * F` of composable `LModMorphism`s (`dom G = cod F`). -/
theorem comp_fun_func {R : ALGSTR_0.DoubleLoopStr.{u}}
    (G F : LModMorphismStr R) (hdom : dom G = cod F) :
    FUNCT_2.isFunctionOf (RELAT_1.comp F.Fun G.Fun) F.Dom.carrier G.Cod.carrier := by
  have hGfun : FUNCT_2.isFunctionOf G.Fun F.Cod.carrier G.Cod.carrier := by
    have h : G.Dom = F.Cod := hdom; rw [← h]; exact G.Fun_func
  exact comp_isFunctionOf F.Cod_isLeftMod.1 G.Cod_isLeftMod.1 F.Fun_func hGfun

/-- `MOD_2:def 10`: composition `G * F` of composable `LModMorphism`s (`dom G = cod F`). -/
noncomputable def comp {R : ALGSTR_0.DoubleLoopStr.{u}}
    (G F : LModMorphismStr R) (hdom : dom G = cod F) : LModMorphismStr R :=
  ⟨F.Dom, F.Dom_isLeftMod, G.Cod, G.Cod_isLeftMod, RELAT_1.comp F.Fun G.Fun,
    comp_fun_func G F hdom⟩

theorem comp_isLModMorphism {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G F : LModMorphismStr R} (hG : isLModMorphism G) (hF : isLModMorphism F) (hdom : dom G = cod F) :
    isLModMorphism (comp G F hdom) := by
  have hdom' : G.Dom = F.Cod := hdom
  have hGfun : FUNCT_2.isFunctionOf G.Fun F.Cod.carrier G.Cod.carrier := by
    rw [← hdom']; exact G.Fun_func
  have hGa : VECTSP_1.isAdditive F.Cod.toAddMagma G.Cod.toAddMagma G.Fun := by
    rw [← hdom']; exact hG.1
  have hGh : isHomogeneous F.Cod G.Cod G.Fun := by
    rw [← hdom']; exact hG.2
  refine ⟨?_, ?_⟩
  · exact @comp_isAdditive F.Dom.toAddMagma F.Cod.toAddMagma G.Cod.toAddMagma F.Dom_isLeftMod.1 F.Cod_isLeftMod.1 G.Cod_isLeftMod.1 F.Fun G.Fun F.Fun_func hGfun hF.1 hGa
  · exact @th2 R.toOneSorted F.Dom F.Cod G.Cod hR.1 F.Dom_isLeftMod.1 F.Cod_isLeftMod.1 G.Cod_isLeftMod.1 F.Fun G.Fun F.Fun_func hGfun hF.2 hGh

/-- `MOD_2:def 10` specification. -/
theorem comp_spec {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G F : LModMorphismStr R} (hdom : dom G = cod F)
    {G1 G2 G3 : VECTSP_1.VectSpStr R.toOneSorted}
    (h1 : VECTSP_2.isLeftMod G1) (h2 : VECTSP_2.isLeftMod G2) (h3 : VECTSP_2.isLeftMod G3)
    {g f : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g G2.carrier G3.carrier)
    (hf : FUNCT_2.isFunctionOf f G1.carrier G2.carrier)
    (hGeq : G = ⟨G2, h2, G3, h3, g, hg⟩) (hFeq : F = ⟨G1, h1, G2, h2, f, hf⟩) :
    comp G F hdom = ⟨G1, h1, G3, h3, RELAT_1.comp f g, comp_isFunctionOf h2.1 h3.1 hf hg⟩ := by
  subst hGeq; subst hFeq; rfl

/-- `MOD_2:12` (`Th12`): if `G : G2 → G3` and `F : G1 → G2`, then `G * F` is a `Morphism of G1, G3`. -/
theorem th12 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {G1 G2 G3 : VECTSP_1.VectSpStr R.toOneSorted}
    {G F : LModMorphismStr R}
    (hG : isMorphismOf G2 G3 G) (hF : isMorphismOf G1 G2 F) :
    isMorphismOf G1 G3 (comp G F (hG.2.1.trans hF.2.2.symm)) :=
  ⟨comp_isLModMorphism hR hG.1 hF.1 (hG.2.1.trans hF.2.2.symm), hF.2.1, hG.2.2⟩

/-- `MOD_2:def 11`: typed morphism composition `G *' F = G * F`. -/
noncomputable def compM {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G1 G2 G3 : VECTSP_1.VectSpStr R.toOneSorted}
    {G F : LModMorphismStr R}
    (hG : isMorphismOf G2 G3 G) (hF : isMorphismOf G1 G2 F) : LModMorphismStr R :=
  comp G F (hG.2.1.trans hF.2.2.symm)

/-- `MOD_2:13` (`Th13`): `G *' F` and `G * F` on explicit `LModMorphismStr` constructors. -/
theorem th13 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G1 G2 G3 : VECTSP_1.VectSpStr R.toOneSorted}
    (h1 : VECTSP_2.isLeftMod G1) (h2 : VECTSP_2.isLeftMod G2) (h3 : VECTSP_2.isLeftMod G3)
    {G F : LModMorphismStr R}
    (hG : isMorphismOf G2 G3 G) (hF : isMorphismOf G1 G2 F)
    {g f : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g G2.carrier G3.carrier)
    (hf : FUNCT_2.isFunctionOf f G1.carrier G2.carrier)
    (hGeq : G = ⟨G2, h2, G3, h3, g, hg⟩) (hFeq : F = ⟨G1, h1, G2, h2, f, hf⟩) :
    compM hG hF = ⟨G1, h1, G3, h3, RELAT_1.comp f g, comp_isFunctionOf h2.1 h3.1 hf hg⟩ ∧
    comp G F (hG.2.1.trans hF.2.2.symm) =
      ⟨G1, h1, G3, h3, RELAT_1.comp f g, comp_isFunctionOf h2.1 h3.1 hf hg⟩ :=
  ⟨comp_spec _ h1 h2 h3 hg hf hGeq hFeq, comp_spec _ h1 h2 h3 hg hf hGeq hFeq⟩

/-- `MOD_2:14` (`Th14`): representation of composable strict `LModMorphism`s and their composite. -/
theorem th14 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {f g : LModMorphismStr R} (_hf : isLModMorphism f) (_hg : isLModMorphism g)
    (hdom : dom g = cod f) :
    ∃ (G1 G2 G3 : VECTSP_1.VectSpStr R.toOneSorted)
      (h1 : VECTSP_2.isLeftMod G1) (h2 : VECTSP_2.isLeftMod G2) (h3 : VECTSP_2.isLeftMod G3)
      (f0 g0 : TarskiSet.{u})
      (hf0 : FUNCT_2.isFunctionOf f0 G1.carrier G2.carrier)
      (hg0 : FUNCT_2.isFunctionOf g0 G2.carrier G3.carrier),
      f = ⟨G1, h1, G2, h2, f0, hf0⟩ ∧ g = ⟨G2, h2, G3, h3, g0, hg0⟩ ∧
      comp g f hdom = ⟨G1, h1, G3, h3, RELAT_1.comp f0 g0, comp_isFunctionOf h2.1 h3.1 hf0 hg0⟩ := by
  rcases f with ⟨D1, hD1, C1, hC1, f0, hf0⟩
  rcases g with ⟨D2, hD2, C2, hC2, g0, hg0⟩
  change D2 = C1 at hdom; subst hdom
  exact ⟨D1, D2, C2, hD1, hD2, hC2, f0, g0, hf0, hg0, rfl, rfl, rfl⟩

/-- `MOD_2:15` (`Th15`): `dom(g * f) = dom f` and `cod(g * f) = cod g`. -/
theorem th15 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {f g : LModMorphismStr R} (_hf : isLModMorphism f) (_hg : isLModMorphism g)
    (hdom : dom g = cod f) :
    dom (comp g f hdom) = dom f ∧ cod (comp g f hdom) = cod g :=
  ⟨rfl, rfl⟩

/-- `MOD_2:16` (`Th16`): associativity of composition for `Morphism`s. -/
theorem th16 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G1 G2 G3 G4 : VECTSP_1.VectSpStr R.toOneSorted}
    {f g h : LModMorphismStr R}
    (hf : isMorphismOf G1 G2 f) (hg : isMorphismOf G2 G3 g) (hh : isMorphismOf G3 G4 h) :
    comp h (comp g f (hg.2.1.trans hf.2.2.symm)) (hh.2.1.trans hg.2.2.symm) =
    comp (comp h g (hh.2.1.trans hg.2.2.symm)) f (hg.2.1.trans hf.2.2.symm) := by
  rcases f with ⟨D1, hD1, C1, hC1, f0, hf0⟩
  rcases g with ⟨D2, hD2, C2, hC2, g0, hg0⟩
  rcases h with ⟨D3, hD3, C3, hC3, h0, hh0⟩
  have h1 : D2 = C1 := hg.2.1.trans hf.2.2.symm
  have h2 : D3 = C2 := hh.2.1.trans hg.2.2.symm
  subst h1; subst h2
  unfold comp
  congr 1
  exact RELAT_1.th36

/-- `MOD_2:17` (`Th17`): associativity of composition for `LModMorphism`s. -/
theorem th17 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {f g h : LModMorphismStr R}
    (_hf : isLModMorphism f) (_hg : isLModMorphism g) (_hh : isLModMorphism h)
    (h1 : dom h = cod g) (h2 : dom g = cod f) :
    comp h (comp g f h2) h1 = comp (comp h g h1) f h2 := by
  rcases f with ⟨D1, hD1, C1, hC1, f0, hf0⟩
  rcases g with ⟨D2, hD2, C2, hC2, g0, hg0⟩
  rcases h with ⟨D3, hD3, C3, hC3, h0, hh0⟩
  change D3 = C2 at h1; change D2 = C1 at h2
  subst h1; subst h2
  unfold comp
  congr 1
  exact RELAT_1.th36

/-- `MOD_2:18` (`Th18`): identity laws for `ID G`. -/
theorem th18 {R : ALGSTR_0.DoubleLoopStr.{u}}
    {G : VECTSP_1.VectSpStr R.toOneSorted} (hG : VECTSP_2.isLeftMod G) :
    dom (ID hG) = G ∧ cod (ID hG) = G ∧
    (∀ f : LModMorphismStr R, isLModMorphism f → (hcod : cod f = G) →
      comp (ID hG) f hcod.symm = f) ∧
    (∀ g : LModMorphismStr R, isLModMorphism g → (hdom : dom g = G) →
      comp g (ID hG) hdom = g) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro f _ hcod
    rcases f with ⟨D, hD, C, hC, f0, hf0⟩
    change C = G at hcod; subst hcod
    unfold comp ID
    congr 1
    exact RELAT_1.th53 hf0.1.1.1 (fun y hy => by rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hxy⟩; exact (ZFMISC_1.th87.mp (hf0.1.2 _ hxy)).2)
  · intro g _ hdom
    rcases g with ⟨D, hD, C, hC, g0, hg0⟩
    change D = G at hdom; subst hdom
    unfold comp ID
    congr 1
    have hdomg : RELAT_1.dom g0 = D.carrier := ((FUNCT_2.def1 _ _ _).mp hg0.2).1 hC.1
    exact RELAT_1.th51 hg0.1.1.1 (by rw [hdomg])

/-! ## Section 3: Universe Closure (`Th19`–`Th21`) -/

/-- `MOD_2:19` (`Th19`): `{u, v, w} ∈ UN` for elements `u, v, w` of a Universe `UN`. -/
theorem th19 {UN u v w : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN)
    (hu : u ∈ UN) (hv : v ∈ UN) (hw : w ∈ UN) :
    ENUMSET1.enumset3 u v w ∈ UN := by
  have huv : TARSKI.upair u v ∈ UN := (CLASSES2.th58 hUN hu hv).1
  have hww : TARSKI.singleton w ∈ UN := CLASSES2.th57 hUN hw
  have hun : TARSKI.upair u v ∪ TARSKI.singleton w ∈ UN := (CLASSES2.th60 hUN huv hww).1
  have heq : ENUMSET1.enumset3 u v w = TARSKI.upair u v ∪ TARSKI.singleton w := by
    apply TARSKI.extensionality; intro x
    rw [ENUMSET1.def1, XBOOLE_0.def3, TARSKI.def2, TARSKI.def1]
    constructor
    · rintro (h | h | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
    · rintro ((h | h) | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  rw [heq]; exact hun

/-- `MOD_2:20` (`Th20`): `succ u ∈ UN` for `u ∈ UN`. -/
theorem th20 {UN u : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) (hu : u ∈ UN) :
    ORDINAL1.succ u ∈ UN := by
  rw [ORDINAL1.succ_def]
  exact (CLASSES2.th60 hUN hu (CLASSES2.th57 hUN hu)).1

/-- `MOD_2:21` (`Th21`): `0, 1, 2 ∈ UN` for any Universe `UN`. -/
theorem th21 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    (∅ : TarskiSet.{u}) ∈ UN ∧ (CARD_1.num1 : TarskiSet.{u}) ∈ UN ∧ (CARD_1.num2 : TarskiSet.{u}) ∈ UN := by
  have h0 : (∅ : TarskiSet.{u}) ∈ UN := CLASSES2.th56 hUN
  have h1 : (CARD_1.num1 : TarskiSet.{u}) ∈ UN := by rw [CARD_1.num1, CARD_1.num0]; exact th20 hUN h0
  have h2 : (CARD_1.num2 : TarskiSet.{u}) ∈ UN := by rw [CARD_1.num2]; exact th20 hUN h1
  exact ⟨h0, h1, h2⟩

/-! ## Section 4: The 3-Element Fanoian Field `Z_3` (`Lm2`–`Lm9`, `Def12`–`Def20`, `Th22`–`Th29`) -/

/-- `MOD_2:lm 2` (`Lm2`): `0 ∈ {0, 1, 2}`. -/
theorem lm2 : ∃ c : TarskiSet.{u}, c ∈ (set012 : TarskiSet.{u}) ∧ c = (∅ : TarskiSet.{u}) :=
  ⟨∅, mem_set012.mpr (Or.inl rfl), rfl⟩

/-- `MOD_2:lm 3` (`Lm3`): `1 ∈ {0, 1, 2}`. -/
theorem lm3 : ∃ c : TarskiSet.{u}, c ∈ (set012 : TarskiSet.{u}) ∧ c = CARD_1.num1 :=
  ⟨CARD_1.num1, mem_set012.mpr (Or.inr (Or.inl rfl)), rfl⟩

/-- `MOD_2:lm 4` (`Lm4`): `2 ∈ {0, 1, 2}`. -/
theorem lm4 : ∃ c : TarskiSet.{u}, c ∈ (set012 : TarskiSet.{u}) ∧ c = CARD_1.num2 :=
  ⟨CARD_1.num2, mem_set012.mpr (Or.inr (Or.inr rfl)), rfl⟩

/-- `MOD_2:def 12`: unary negation `-a` on `{0, 1, 2}`. -/
noncomputable def neg3 (a : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if a = (∅ : TarskiSet.{u}) then (∅ : TarskiSet.{u})
    else if a = CARD_1.num1 then CARD_1.num2
    else if a = CARD_1.num2 then CARD_1.num1
    else (∅ : TarskiSet.{u})

/-- `MOD_2:def 13`: addition `a + b` on `{0, 1, 2}`. -/
noncomputable def add3Op (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if a = (∅ : TarskiSet.{u}) then b
    else if b = (∅ : TarskiSet.{u}) then a
    else if a = CARD_1.num1 ∧ b = CARD_1.num1 then CARD_1.num2
    else if a = CARD_1.num1 ∧ b = CARD_1.num2 then (∅ : TarskiSet.{u})
    else if a = CARD_1.num2 ∧ b = CARD_1.num1 then (∅ : TarskiSet.{u})
    else if a = CARD_1.num2 ∧ b = CARD_1.num2 then CARD_1.num1
    else (∅ : TarskiSet.{u})

/-- `MOD_2:def 14`: multiplication `a * b` on `{0, 1, 2}`. -/
noncomputable def mul3Op (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if b = (∅ : TarskiSet.{u}) then (∅ : TarskiSet.{u})
    else if a = (∅ : TarskiSet.{u}) then (∅ : TarskiSet.{u})
    else if b = CARD_1.num1 then a
    else if a = CARD_1.num1 then b
    else if a = CARD_1.num2 ∧ b = CARD_1.num2 then CARD_1.num1
    else (∅ : TarskiSet.{u})

private theorem neg3_mem {a : TarskiSet.{u}} : neg3 a ∈ (set012 : TarskiSet.{u}) := by
  classical
  unfold neg3
  by_cases h0 : a = (∅ : TarskiSet.{u})
  · rw [ite_eq_left h0]; exact mem_set012.mpr (Or.inl rfl)
  · rw [ite_eq_right h0]
    by_cases h1 : a = CARD_1.num1
    · rw [ite_eq_left h1]; exact mem_set012.mpr (Or.inr (Or.inr rfl))
    · rw [ite_eq_right h1]
      by_cases h2 : a = CARD_1.num2
      · rw [ite_eq_left h2]; exact mem_set012.mpr (Or.inr (Or.inl rfl))
      · rw [ite_eq_right h2]; exact mem_set012.mpr (Or.inl rfl)

private theorem add3Op_mem {a b : TarskiSet.{u}} (ha : a ∈ (set012 : TarskiSet.{u}))
    (hb : b ∈ (set012 : TarskiSet.{u})) : add3Op a b ∈ (set012 : TarskiSet.{u}) := by
  classical
  unfold add3Op
  by_cases h1 : a = (∅ : TarskiSet.{u}); · rw [ite_eq_left h1]; exact hb
  rw [ite_eq_right h1]
  by_cases h2 : b = (∅ : TarskiSet.{u}); · rw [ite_eq_left h2]; exact ha
  rw [ite_eq_right h2]
  by_cases h3 : a = CARD_1.num1 ∧ b = CARD_1.num1; · rw [ite_eq_left h3]; exact mem_set012.mpr (Or.inr (Or.inr rfl))
  rw [ite_eq_right h3]
  by_cases h4 : a = CARD_1.num1 ∧ b = CARD_1.num2; · rw [ite_eq_left h4]; exact mem_set012.mpr (Or.inl rfl)
  rw [ite_eq_right h4]
  by_cases h5 : a = CARD_1.num2 ∧ b = CARD_1.num1; · rw [ite_eq_left h5]; exact mem_set012.mpr (Or.inl rfl)
  rw [ite_eq_right h5]
  by_cases h6 : a = CARD_1.num2 ∧ b = CARD_1.num2; · rw [ite_eq_left h6]; exact mem_set012.mpr (Or.inr (Or.inl rfl))
  rw [ite_eq_right h6]; exact mem_set012.mpr (Or.inl rfl)

private theorem mul3Op_mem {a b : TarskiSet.{u}} (ha : a ∈ (set012 : TarskiSet.{u}))
    (hb : b ∈ (set012 : TarskiSet.{u})) : mul3Op a b ∈ (set012 : TarskiSet.{u}) := by
  classical
  unfold mul3Op
  by_cases h1 : b = (∅ : TarskiSet.{u}); · rw [ite_eq_left h1]; exact mem_set012.mpr (Or.inl rfl)
  rw [ite_eq_right h1]
  by_cases h2 : a = (∅ : TarskiSet.{u}); · rw [ite_eq_left h2]; exact mem_set012.mpr (Or.inl rfl)
  rw [ite_eq_right h2]
  by_cases h3 : b = CARD_1.num1; · rw [ite_eq_left h3]; exact ha
  rw [ite_eq_right h3]
  by_cases h4 : a = CARD_1.num1; · rw [ite_eq_left h4]; exact hb
  rw [ite_eq_right h4]
  by_cases h5 : a = CARD_1.num2 ∧ b = CARD_1.num2; · rw [ite_eq_left h5]; exact mem_set012.mpr (Or.inr (Or.inl rfl))
  rw [ite_eq_right h5]; exact mem_set012.mpr (Or.inl rfl)

private theorem neg3_0 : neg3 (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  classical unfold neg3; rw [ite_eq_left rfl]
private theorem neg3_1 : neg3 (CARD_1.num1 : TarskiSet.{u}) = CARD_1.num2 := by
  classical unfold neg3; rw [ite_eq_right zero_ne_one.symm, ite_eq_left rfl]
private theorem neg3_2 : neg3 (CARD_1.num2 : TarskiSet.{u}) = CARD_1.num1 := by
  classical unfold neg3; rw [ite_eq_right zero_ne_two.symm, ite_eq_right one_ne_two.symm, ite_eq_left rfl]

private theorem add3_0l (b : TarskiSet.{u}) : add3Op (∅ : TarskiSet.{u}) b = b := by
  classical unfold add3Op; rw [ite_eq_left rfl]
private theorem add3_0r (a : TarskiSet.{u}) : add3Op a (∅ : TarskiSet.{u}) = a := by
  classical
  unfold add3Op
  by_cases ha : a = (∅ : TarskiSet.{u})
  · rw [ite_eq_left ha, ha]
  · rw [ite_eq_right ha, ite_eq_left rfl]
private theorem add3_11 : add3Op (CARD_1.num1 : TarskiSet.{u}) CARD_1.num1 = CARD_1.num2 := by
  classical unfold add3Op; rw [ite_eq_right zero_ne_one.symm, ite_eq_right zero_ne_one.symm, ite_eq_left ⟨rfl, rfl⟩]
private theorem add3_12 : add3Op (CARD_1.num1 : TarskiSet.{u}) CARD_1.num2 = (∅ : TarskiSet.{u}) := by
  classical
  unfold add3Op
  rw [ite_eq_right zero_ne_one.symm, ite_eq_right zero_ne_two.symm,
      ite_eq_right (fun h => one_ne_two h.2.symm), ite_eq_left ⟨rfl, rfl⟩]
private theorem add3_21 : add3Op (CARD_1.num2 : TarskiSet.{u}) CARD_1.num1 = (∅ : TarskiSet.{u}) := by
  classical
  unfold add3Op
  rw [ite_eq_right zero_ne_two.symm, ite_eq_right zero_ne_one.symm,
      ite_eq_right (fun h => one_ne_two h.1.symm), ite_eq_right (fun h => one_ne_two h.1.symm), ite_eq_left ⟨rfl, rfl⟩]
private theorem add3_22 : add3Op (CARD_1.num2 : TarskiSet.{u}) CARD_1.num2 = CARD_1.num1 := by
  classical
  unfold add3Op
  rw [ite_eq_right zero_ne_two.symm, ite_eq_right zero_ne_two.symm,
      ite_eq_right (fun h => one_ne_two h.1.symm), ite_eq_right (fun h => one_ne_two h.1.symm),
      ite_eq_right (fun h => one_ne_two h.2.symm), ite_eq_left ⟨rfl, rfl⟩]

private theorem mul3_0r (a : TarskiSet.{u}) : mul3Op a (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  classical unfold mul3Op; rw [ite_eq_left rfl]
private theorem mul3_0l (b : TarskiSet.{u}) : mul3Op (∅ : TarskiSet.{u}) b = (∅ : TarskiSet.{u}) := by
  classical
  unfold mul3Op
  by_cases hb : b = (∅ : TarskiSet.{u})
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_left rfl]
private theorem mul3_1r (a : TarskiSet.{u}) : mul3Op a CARD_1.num1 = a := by
  classical
  unfold mul3Op
  rw [ite_eq_right zero_ne_one.symm]
  by_cases ha : a = (∅ : TarskiSet.{u})
  · rw [ite_eq_left ha, ha]
  · rw [ite_eq_right ha, ite_eq_left rfl]
private theorem mul3_1l (b : TarskiSet.{u}) : mul3Op CARD_1.num1 b = b := by
  classical
  unfold mul3Op
  by_cases hb0 : b = (∅ : TarskiSet.{u})
  · rw [ite_eq_left hb0, hb0]
  · rw [ite_eq_right hb0, ite_eq_right zero_ne_one.symm]
    by_cases hb1 : b = CARD_1.num1
    · rw [ite_eq_left hb1, hb1]
    · rw [ite_eq_right hb1, ite_eq_left rfl]
private theorem mul3_22 : mul3Op (CARD_1.num2 : TarskiSet.{u}) CARD_1.num2 = CARD_1.num1 := by
  classical
  unfold mul3Op
  rw [ite_eq_right zero_ne_two.symm, ite_eq_right zero_ne_two.symm,
      ite_eq_right one_ne_two.symm, ite_eq_right one_ne_two.symm, ite_eq_left ⟨rfl, rfl⟩]

theorem add3_ex : ∃ f : TarskiSet.{u},
    BINOP_1.isBinOp f (set012 : TarskiSet.{u}) ∧
    ∀ a b, a ∈ (set012 : TarskiSet.{u}) → b ∈ (set012 : TarskiSet.{u}) →
      BINOP_1.apply2 f a b = add3Op a b :=
  BINOP_1.sch_Lambda2 set012 set012 set012 add3Op (fun _a _b ha hb => add3Op_mem ha hb)

/-- `MOD_2:def 15`: `add3 : BinOp of {0, 1, 2}`. -/
noncomputable def add3 : TarskiSet.{u} := Classical.choose add3_ex

theorem add3_isBinOp : BINOP_1.isBinOp (add3 : TarskiSet.{u}) set012 :=
  (Classical.choose_spec add3_ex).1

theorem add3_apply {a b : TarskiSet.{u}} (ha : a ∈ (set012 : TarskiSet.{u}))
    (hb : b ∈ (set012 : TarskiSet.{u})) :
    BINOP_1.apply2 (add3 : TarskiSet.{u}) a b = add3Op a b :=
  (Classical.choose_spec add3_ex).2 a b ha hb

theorem mult3_ex : ∃ f : TarskiSet.{u},
    BINOP_1.isBinOp f (set012 : TarskiSet.{u}) ∧
    ∀ a b, a ∈ (set012 : TarskiSet.{u}) → b ∈ (set012 : TarskiSet.{u}) →
      BINOP_1.apply2 f a b = mul3Op a b :=
  BINOP_1.sch_Lambda2 set012 set012 set012 mul3Op (fun _a _b ha hb => mul3Op_mem ha hb)

/-- `MOD_2:def 16`: `mult3 : BinOp of {0, 1, 2}`. -/
noncomputable def mult3 : TarskiSet.{u} := Classical.choose mult3_ex

theorem mult3_isBinOp : BINOP_1.isBinOp (mult3 : TarskiSet.{u}) set012 :=
  (Classical.choose_spec mult3_ex).1

theorem mult3_apply {a b : TarskiSet.{u}} (ha : a ∈ (set012 : TarskiSet.{u}))
    (hb : b ∈ (set012 : TarskiSet.{u})) :
    BINOP_1.apply2 (mult3 : TarskiSet.{u}) a b = mul3Op a b :=
  (Classical.choose_spec mult3_ex).2 a b ha hb

theorem compl3_ex : ∃ f : TarskiSet.{u},
    BINOP_1.isUnOp f (set012 : TarskiSet.{u}) ∧
    ∀ a, a ∈ (set012 : TarskiSet.{u}) → FUNCT_1.apply f a = neg3 a :=
  FUNCT_2.sch_LambdaD set012 set012 set012_ne_empty set012_ne_empty neg3 (fun _ _ => neg3_mem)

/-- `MOD_2:def 17`: `compl3 : UnOp of {0, 1, 2}`. -/
noncomputable def compl3 : TarskiSet.{u} := Classical.choose compl3_ex

theorem compl3_isUnOp : BINOP_1.isUnOp (compl3 : TarskiSet.{u}) set012 :=
  (Classical.choose_spec compl3_ex).1

theorem compl3_apply {a : TarskiSet.{u}} (ha : a ∈ (set012 : TarskiSet.{u})) :
    FUNCT_1.apply (compl3 : TarskiSet.{u}) a = neg3 a :=
  (Classical.choose_spec compl3_ex).2 a ha

/-- `MOD_2:def 18`: `unit3 = 1`. -/
noncomputable def unit3 : TarskiSet.{u} := CARD_1.num1

/-- `MOD_2:def 19`: `zero3 = 0`. -/
noncomputable def zero3 : TarskiSet.{u} := (∅ : TarskiSet.{u})

/-- `MOD_2:def 20`: `Z_3 = doubleLoopStr (# {0, 1, 2}, add3, mult3, unit3, zero3 #)`. -/
noncomputable def Z_3 : ALGSTR_0.DoubleLoopStr.{u} :=
  { carrier := set012
    ZeroF := zero3
    zeroF_elem := mem_elem (mem_set012.mpr (Or.inl rfl))
    OneF := unit3
    oneF_elem := mem_elem (mem_set012.mpr (Or.inr (Or.inl rfl)))
    addF := add3
    addF_binOp := add3_isBinOp
    multF := mult3
    multF_binOp := mult3_isBinOp }

/-- Cluster registration: `Z_3` is non-empty. -/
theorem Z_3_nonempty : (Z_3.{u}).carrier ≠ (∅ : TarskiSet.{u}) := set012_ne_empty

/-- `MOD_2:lm 5` (`Lm5`): `1` is a two-sided multiplicative identity in `Z_3`. -/
theorem lm5 {h e : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h (Z_3.{u}).toOneSorted)
    (_he : STRUCT_0.isElement e (Z_3.{u}).toOneSorted) (he1 : e = CARD_1.num1) :
    ALGSTR_0.mul (Z_3.{u}).toMultMagma h e = h ∧ ALGSTR_0.mul (Z_3.{u}).toMultMagma e h = h := by
  have hhm : h ∈ (set012 : TarskiSet.{u}) := elem_mem Z_3_nonempty hh
  have h1m : (CARD_1.num1 : TarskiSet.{u}) ∈ (set012 : TarskiSet.{u}) := mem_set012.mpr (Or.inr (Or.inl rfl))
  subst he1
  change BINOP_1.apply2 mult3 h CARD_1.num1 = h ∧ BINOP_1.apply2 mult3 CARD_1.num1 h = h
  rw [mult3_apply hhm h1m, mult3_apply h1m hhm, mul3_1r, mul3_1l]
  exact ⟨rfl, rfl⟩

/-- Cluster registration: `Z_3` is `well-unital`. -/
theorem Z_3_isWellUnital : VECTSP_1.isWellUnital (Z_3.{u}).toMultLoopStr :=
  fun _x hx => lm5 hx (Z_3.{u}).oneF_elem rfl

/-- `MOD_2:22` (`Th22`): field values of `Z_3`. -/
theorem th22 :
    (Z_3.{u}).ZeroF = (∅ : TarskiSet.{u}) ∧
    (Z_3.{u}).OneF = CARD_1.num1 ∧
    (Z_3.{u}).ZeroF ∈ (set012 : TarskiSet.{u}) ∧
    (Z_3.{u}).OneF ∈ (set012 : TarskiSet.{u}) ∧
    (Z_3.{u}).addF = add3 ∧
    (Z_3.{u}).multF = mult3 :=
  ⟨rfl, rfl, mem_set012.mpr (Or.inl rfl), mem_set012.mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩

/-- `MOD_2:lm 6` (`Lm6`): `Z_3` operations agree with `add3Op` and `mul3Op`. -/
theorem lm6 {x y z X Y Z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (Z_3.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (Z_3.{u}).toOneSorted)
    (hz : STRUCT_0.isElement z (Z_3.{u}).toOneSorted)
    (hX : X = x) (hY : Y = y) (hZ : Z = z) :
    ALGSTR_0.add (Z_3.{u}).toAddMagma (ALGSTR_0.add (Z_3.{u}).toAddMagma x y) z = add3Op (add3Op X Y) Z ∧
    ALGSTR_0.add (Z_3.{u}).toAddMagma x (ALGSTR_0.add (Z_3.{u}).toAddMagma y z) = add3Op X (add3Op Y Z) ∧
    ALGSTR_0.mul (Z_3.{u}).toMultMagma (ALGSTR_0.mul (Z_3.{u}).toMultMagma x y) z = mul3Op (mul3Op X Y) Z ∧
    ALGSTR_0.mul (Z_3.{u}).toMultMagma x (ALGSTR_0.mul (Z_3.{u}).toMultMagma y z) = mul3Op X (mul3Op Y Z) := by
  rw [hX, hY, hZ]
  have hxm := elem_mem Z_3_nonempty hx
  have hym := elem_mem Z_3_nonempty hy
  have hzm := elem_mem Z_3_nonempty hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · change BINOP_1.apply2 add3 (BINOP_1.apply2 add3 x y) z = add3Op (add3Op x y) z
    rw [add3_apply hxm hym, add3_apply (add3Op_mem hxm hym) hzm]
  · change BINOP_1.apply2 add3 x (BINOP_1.apply2 add3 y z) = add3Op x (add3Op y z)
    rw [add3_apply hym hzm, add3_apply hxm (add3Op_mem hym hzm)]
  · change BINOP_1.apply2 mult3 (BINOP_1.apply2 mult3 x y) z = mul3Op (mul3Op x y) z
    rw [mult3_apply hxm hym, mult3_apply (mul3Op_mem hxm hym) hzm]
  · change BINOP_1.apply2 mult3 x (BINOP_1.apply2 mult3 y z) = mul3Op x (mul3Op y z)
    rw [mult3_apply hym hzm, mult3_apply hxm (mul3Op_mem hym hzm)]

/-- `MOD_2:lm 7` (`Lm7`): additive inverse, right zero, and associativity in `{0, 1, 2}`. -/
theorem lm7 {x y z a : TarskiSet.{u}}
    (hx : x ∈ (set012 : TarskiSet.{u})) (hy : y ∈ (set012 : TarskiSet.{u}))
    (hz : z ∈ (set012 : TarskiSet.{u})) (ha : a = (∅ : TarskiSet.{u})) :
    add3Op x (neg3 x) = a ∧ add3Op x a = x ∧ add3Op (add3Op x y) z = add3Op x (add3Op y z) := by
  subst ha
  refine ⟨?_, add3_0r x, ?_⟩
  · rcases mem_set012.mp hx with rfl | rfl | rfl
    · rw [neg3_0, add3_0r]
    · rw [neg3_1, add3_12]
    · rw [neg3_2, add3_21]
  · rcases mem_set012.mp hx with rfl | rfl | rfl <;>
    rcases mem_set012.mp hy with rfl | rfl | rfl <;>
    rcases mem_set012.mp hz with rfl | rfl | rfl <;>
    simp only [add3_0l, add3_0r, add3_11, add3_12, add3_21, add3_22]

/-- Cluster registration: `Z_3` is `add-associative`, `right_zeroed`, and `right_complementable`. -/
theorem Z_3_isAddGroup :
    RLVECT_1.isAddAssociative (Z_3.{u}).toAddMagma ∧
    RLVECT_1.isRightZeroed (Z_3.{u}).toAddLoopStr ∧
    ALGSTR_0.isRightComplementable (Z_3.{u}).toAddLoopStr := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz
    have h6 := lm6 hx hy hz rfl rfl rfl
    rw [h6.1, h6.2.1]
    exact (lm7 (elem_mem Z_3_nonempty hx) (elem_mem Z_3_nonempty hy) (elem_mem Z_3_nonempty hz) rfl).2.2
  · intro x hx
    have hxm := elem_mem Z_3_nonempty hx
    change BINOP_1.apply2 add3 x (∅ : TarskiSet.{u}) = x
    rw [add3_apply hxm (mem_set012.mpr (Or.inl rfl)), add3_0r]
  · intro x hx
    have hxm := elem_mem Z_3_nonempty hx
    refine ⟨neg3 x, mem_elem neg3_mem, ?_⟩
    change BINOP_1.apply2 add3 x (neg3 x) = (∅ : TarskiSet.{u})
    rw [add3_apply hxm neg3_mem]
    exact (lm7 hxm hxm hxm rfl).1

/-- `MOD_2:23` (`Th23`): `Z_3` operations agree with `add3Op`, `mul3Op`, and `neg3`. -/
theorem th23 {x y X Y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (Z_3.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (Z_3.{u}).toOneSorted)
    (hX : X = x) (hY : Y = y) :
    ALGSTR_0.add (Z_3.{u}).toAddMagma x y = add3Op X Y ∧
    ALGSTR_0.mul (Z_3.{u}).toMultMagma x y = mul3Op X Y ∧
    ALGSTR_0.neg (Z_3.{u}).toAddLoopStr x = neg3 X := by
  rw [hX, hY]
  have hxm := elem_mem Z_3_nonempty hx
  have hym := elem_mem Z_3_nonempty hy
  refine ⟨add3_apply hxm hym, mult3_apply hxm hym, ?_⟩
  have hcomp : ALGSTR_0.add (Z_3.{u}).toAddMagma x (neg3 x) = (Z_3.{u}).ZeroF := by
    change BINOP_1.apply2 add3 x (neg3 x) = (∅ : TarskiSet.{u})
    rw [add3_apply hxm neg3_mem]; exact (lm7 hxm hxm hxm rfl).1
  have hab : RLVECT_1.isAbelian (Z_3.{u}).toAddMagma := by
    intro u v hu hv
    have hum := elem_mem Z_3_nonempty hu; have hvm := elem_mem Z_3_nonempty hv
    change BINOP_1.apply2 add3 u v = BINOP_1.apply2 add3 v u
    rw [add3_apply hum hvm, add3_apply hvm hum]
    rcases mem_set012.mp hum with rfl | rfl | rfl <;>
    rcases mem_set012.mp hvm with rfl | rfl | rfl <;>
    simp only [add3_0l, add3_0r, add3_11, add3_12, add3_21, add3_22]
  have hlc : ALGSTR_0.isLeftComplementableElem (Z_3.{u}).toAddLoopStr x :=
    ⟨neg3 x, mem_elem neg3_mem, by rw [hab _ _ (mem_elem neg3_mem) hx]; exact hcomp⟩
  have hneg := ALGSTR_0.neg_spec hlc
  have h1 : ALGSTR_0.add (Z_3.{u}).toAddMagma (ALGSTR_0.neg (Z_3.{u}).toAddLoopStr x)
      (ALGSTR_0.add (Z_3.{u}).toAddMagma x (neg3 x)) = ALGSTR_0.neg (Z_3.{u}).toAddLoopStr x := by
    rw [hcomp]; exact Z_3_isAddGroup.2.1 _ (ALGSTR_0.neg_isElement _ x)
  have h2 : ALGSTR_0.add (Z_3.{u}).toAddMagma (ALGSTR_0.neg (Z_3.{u}).toAddLoopStr x)
      (ALGSTR_0.add (Z_3.{u}).toAddMagma x (neg3 x)) = neg3 x := by
    rw [← Z_3_isAddGroup.1 _ _ _ (ALGSTR_0.neg_isElement _ x) hx (mem_elem neg3_mem), hneg]
    have hcomm : ALGSTR_0.add (Z_3.{u}).toAddMagma (STRUCT_0.zero (Z_3.{u}).toZeroStr) (neg3 x) =
        ALGSTR_0.add (Z_3.{u}).toAddMagma (neg3 x) (STRUCT_0.zero (Z_3.{u}).toZeroStr) :=
      hab _ _ (Z_3.{u}).zeroF_elem (mem_elem neg3_mem)
    rw [hcomm]; exact Z_3_isAddGroup.2.1 _ (mem_elem neg3_mem)
  exact h1.symm.trans h2

/-- `MOD_2:24` (`Th24`): ternary `Z_3` operations agree with `add3Op` and `mul3Op`. -/
theorem th24 {x y z X Y Z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x (Z_3.{u}).toOneSorted)
    (hy : STRUCT_0.isElement y (Z_3.{u}).toOneSorted)
    (hz : STRUCT_0.isElement z (Z_3.{u}).toOneSorted)
    (hX : X = x) (hY : Y = y) (hZ : Z = z) :
    ALGSTR_0.add (Z_3.{u}).toAddMagma (ALGSTR_0.add (Z_3.{u}).toAddMagma x y) z = add3Op (add3Op X Y) Z ∧
    ALGSTR_0.add (Z_3.{u}).toAddMagma x (ALGSTR_0.add (Z_3.{u}).toAddMagma y z) = add3Op X (add3Op Y Z) ∧
    ALGSTR_0.mul (Z_3.{u}).toMultMagma (ALGSTR_0.mul (Z_3.{u}).toMultMagma x y) z = mul3Op (mul3Op X Y) Z ∧
    ALGSTR_0.mul (Z_3.{u}).toMultMagma x (ALGSTR_0.mul (Z_3.{u}).toMultMagma y z) = mul3Op X (mul3Op Y Z) :=
  lm6 hx hy hz hX hY hZ

/-- `MOD_2:25` (`Th25`): all field axioms for `{0, 1, 2}` under `add3Op`, `mul3Op`, `neg3`. -/
theorem th25 {x y z a b : TarskiSet.{u}}
    (hx : x ∈ (set012 : TarskiSet.{u})) (hy : y ∈ (set012 : TarskiSet.{u}))
    (hz : z ∈ (set012 : TarskiSet.{u}))
    (ha : a = (∅ : TarskiSet.{u})) (hb : b = CARD_1.num1) :
    add3Op x y = add3Op y x ∧
    add3Op (add3Op x y) z = add3Op x (add3Op y z) ∧
    add3Op x a = x ∧
    add3Op x (neg3 x) = a ∧
    mul3Op x y = mul3Op y x ∧
    mul3Op (mul3Op x y) z = mul3Op x (mul3Op y z) ∧
    mul3Op b x = x ∧
    (x ≠ a → ∃ u, u ∈ (set012 : TarskiSet.{u}) ∧ mul3Op x u = b) ∧
    a ≠ b ∧
    mul3Op x (add3Op y z) = add3Op (mul3Op x y) (mul3Op x z) := by
  subst ha; subst hb
  refine ⟨?_, (lm7 hx hy hz rfl).2.2, add3_0r x, (lm7 hx hy hz rfl).1, ?_, ?_, mul3_1l x, ?_, zero_ne_one, ?_⟩
  · rcases mem_set012.mp hx with rfl | rfl | rfl <;>
    rcases mem_set012.mp hy with rfl | rfl | rfl <;>
    simp only [add3_0l, add3_0r, add3_11, add3_12, add3_21, add3_22]
  · rcases mem_set012.mp hx with rfl | rfl | rfl <;>
    rcases mem_set012.mp hy with rfl | rfl | rfl <;>
    simp only [mul3_0l, mul3_0r, mul3_1l, mul3_1r, mul3_22]
  · rcases mem_set012.mp hx with rfl | rfl | rfl <;>
    rcases mem_set012.mp hy with rfl | rfl | rfl <;>
    rcases mem_set012.mp hz with rfl | rfl | rfl <;>
    simp only [mul3_0l, mul3_0r, mul3_1l, mul3_1r, mul3_22]
  · intro hne
    rcases mem_set012.mp hx with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨CARD_1.num1, mem_set012.mpr (Or.inr (Or.inl rfl)), mul3_1l _⟩
    · exact ⟨CARD_1.num2, mem_set012.mpr (Or.inr (Or.inr rfl)), mul3_22⟩
  · rcases mem_set012.mp hx with rfl | rfl | rfl <;>
    rcases mem_set012.mp hy with rfl | rfl | rfl <;>
    rcases mem_set012.mp hz with rfl | rfl | rfl <;>
    simp only [add3_0l, add3_0r, add3_11, add3_12, add3_21, add3_22, mul3_0l, mul3_0r, mul3_1l, mul3_1r, mul3_22]

/-- `MOD_2:26` (`Th26`): criterion for a non-empty `doubleLoopStr` to be a `Field`. -/
theorem th26 {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ (∅ : TarskiSet.{u}))
    (hax : ∀ x y z, STRUCT_0.isElement x F.toOneSorted →
      STRUCT_0.isElement y F.toOneSorted → STRUCT_0.isElement z F.toOneSorted →
      ALGSTR_0.add F.toAddMagma x y = ALGSTR_0.add F.toAddMagma y x ∧
      ALGSTR_0.add F.toAddMagma (ALGSTR_0.add F.toAddMagma x y) z =
        ALGSTR_0.add F.toAddMagma x (ALGSTR_0.add F.toAddMagma y z) ∧
      ALGSTR_0.add F.toAddMagma x F.ZeroF = x ∧
      ALGSTR_0.add F.toAddMagma x (ALGSTR_0.neg F.toAddLoopStr x) = F.ZeroF ∧
      ALGSTR_0.mul F.toMultMagma x y = ALGSTR_0.mul F.toMultMagma y x ∧
      ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma x y) z =
        ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.mul F.toMultMagma y z) ∧
      ALGSTR_0.mul F.toMultMagma F.OneF x = x ∧
      ALGSTR_0.mul F.toMultMagma x F.OneF = x ∧
      (x ≠ F.ZeroF → ∃ u, STRUCT_0.isElement u F.toOneSorted ∧ ALGSTR_0.mul F.toMultMagma x u = F.OneF) ∧
      F.ZeroF ≠ F.OneF ∧
      ALGSTR_0.mul F.toMultMagma x (ALGSTR_0.add F.toAddMagma y z) =
        ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma x y) (ALGSTR_0.mul F.toMultMagma x z)) :
    VECTSP_1.isField F := by
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z hx hy hz; exact (hax x y z hx hy hz).2.1
  · intro x hx; exact (hax x x x hx hx hx).2.2.1
  · intro x hx; exact ⟨ALGSTR_0.neg F.toAddLoopStr x, ALGSTR_0.neg_isElement _ x, (hax x x x hx hx hx).2.2.2.1⟩
  · intro x y hx hy; exact (hax x y y hx hy hy).1
  · intro x y hx hy; exact (hax x y y hx hy hy).2.2.2.2.1
  · intro x y z hx hy hz; exact (hax x y z hx hy hz).2.2.2.2.2.1
  · intro x hx; exact ⟨(hax x x x hx hx hx).2.2.2.2.2.2.2.1, (hax x x x hx hx hx).2.2.2.2.2.2.1⟩
  · intro x y z hx hy hz
    have h1 := (hax x y z hx hy hz).2.2.2.2.2.2.2.2.2.2
    have h2 : ALGSTR_0.mul F.toMultMagma (ALGSTR_0.add F.toAddMagma y z) x =
        ALGSTR_0.add F.toAddMagma (ALGSTR_0.mul F.toMultMagma y x) (ALGSTR_0.mul F.toMultMagma z x) := by
      rw [(hax (ALGSTR_0.add F.toAddMagma y z) x x (ALGSTR_0.add_isElement _ hy hz) hx hx).2.2.2.2.1,
          h1, (hax x y y hx hy hy).2.2.2.2.1, (hax x z z hx hz hz).2.2.2.2.1]
    exact ⟨h1, h2⟩
  · intro x hx hne0
    obtain ⟨u, hu, hxu⟩ := (hax x x x hx hx hx).2.2.2.2.2.2.2.2.1 hne0
    exact ⟨u, hu, by rw [(hax u x x hu hx hx).2.2.2.2.1, hxu]; rfl⟩
  · intro hdeg
    exact (hax F.ZeroF F.ZeroF F.ZeroF F.zeroF_elem F.zeroF_elem F.zeroF_elem).2.2.2.2.2.2.2.2.2.1 hdeg

/-- `MOD_2:27` (`Th27`): `Z_3` is a Fanoian Field. -/
theorem th27 : VECTSP_1.isFanoian (Z_3.{u}).toAddLoopStr ∧ VECTSP_1.isField (Z_3.{u}) := by
  have hF : VECTSP_1.isField (Z_3.{u}) := by
    refine th26 Z_3_nonempty (fun x y z hx hy hz => ?_)
    have hxm := elem_mem Z_3_nonempty hx
    have hym := elem_mem Z_3_nonempty hy
    have hzm := elem_mem Z_3_nonempty hz
    have h25 := th25 hxm hym hzm rfl rfl
    have h23xy := th23 hx hy rfl rfl
    have h23yx := th23 hy hx rfl rfl
    have h23xz := th23 hx hz rfl rfl
    have h23yz := th23 hy hz rfl rfl
    have h24 := th24 hx hy hz rfl rfl rfl
    refine ⟨by rw [h23xy.1, h23yx.1, h25.1], by rw [h24.1, h24.2.1, h25.2.1],
      by rw [(th23 hx (Z_3.{u}).zeroF_elem rfl rfl).1]; exact h25.2.2.1,
      by rw [(th23 hx (ALGSTR_0.neg_isElement _ x) rfl rfl).1, h23xy.2.2]; exact h25.2.2.2.1,
      by rw [h23xy.2.1, h23yx.2.1, h25.2.2.2.2.1],
      by rw [h24.2.2.1, h24.2.2.2, h25.2.2.2.2.2.1],
      (Z_3_isWellUnital x hx).2, (Z_3_isWellUnital x hx).1, ?_, zero_ne_one, ?_⟩
    · intro hne0
      obtain ⟨u, hum, hxu⟩ := h25.2.2.2.2.2.2.2.1 hne0
      exact ⟨u, mem_elem hum, by rw [(th23 hx (mem_elem hum) rfl rfl).2.1]; exact hxu⟩
    · rw [(th23 hx (ALGSTR_0.add_isElement _ hy hz) rfl rfl).2.1, h23yz.1,
          (th23 (ALGSTR_0.mul_isElement _ hx hy) (ALGSTR_0.mul_isElement _ hx hz) rfl rfl).1,
          h23xy.2.1, h23xz.2.1, h25.2.2.2.2.2.2.2.2.2]
  refine ⟨?_, hF⟩
  intro a ha h2a
  have ham := elem_mem Z_3_nonempty ha
  rw [(th23 ha ha rfl rfl).1] at h2a
  rcases mem_set012.mp ham with rfl | rfl | rfl
  · rfl
  · rw [add3_11] at h2a; exact (zero_ne_two.symm h2a).elim
  · rw [add3_22] at h2a; exact (zero_ne_one.symm h2a).elim

/-- Cluster registration: `Z_3` is a Fanoian Field (all 10 attributes). -/
theorem Z_3_isFanoianField :
    VECTSP_1.isFanoian (Z_3.{u}).toAddLoopStr ∧ VECTSP_1.isField (Z_3.{u}) := th27

/-- `MOD_2:lm 8` (`Lm8`): `Z_3.carrier ∈ UN` for any Universe `UN`. -/
theorem lm8 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    (Z_3.{u}).carrier ∈ UN := by
  have ⟨h0, h1, h2⟩ := th21 hUN
  exact th19 hUN h0 h1 h2

/-- `MOD_2:28` (`Th28`): if `D, D' ∈ UN`, then every function `f : D → D'` lies in `UN`. -/
theorem th28 {UN D D9 f : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN)
    (hD9ne : D9 ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f D D9) (hD : D ∈ UN) (hD9 : D9 ∈ UN) :
    f ∈ UN := by
  have hF : FUNCT_2.Funcs D D9 ∈ UN := (CLASSES2.th61 hUN hD hD9).2
  have hfF : f ∈ FUNCT_2.Funcs D D9 := FUNCT_2.th8 hf (fun h => False.elim (hD9ne h))
  exact hUN.1.1 _ hF _ hfF

/-- `MOD_2:lm 9` (`Lm9`): `BinOp D ∈ UN` and `UnOp D ∈ UN` when `D ∈ UN`. -/
theorem lm9 {UN D : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hD : D ∈ UN) :
    (∀ f, BINOP_1.isBinOp f D → f ∈ UN) ∧ (∀ f, BINOP_1.isUnOp f D → f ∈ UN) := by
  refine ⟨fun f hf => ?_, fun f hf => th28 hUN hDne hf hD hD⟩
  have hDD : ZFMISC_1.product D D ∈ UN := (CLASSES2.th61 hUN hD hD).1
  exact th28 hUN hDne hf hDD hD

/-- `MOD_2:29` (`Th29`): `Z_3`'s carrier, `addF`, `comp Z_3`, `0.Z_3`, `multF`, and `1.Z_3` all lie in `UN`. -/
theorem th29 {UN : TarskiSet.{u}} (hUN : CLASSES2.isUniverse UN) :
    (Z_3.{u}).carrier ∈ UN ∧
    (Z_3.{u}).addF ∈ UN ∧
    VECTSP_1.comp (Z_3.{u}).toAddLoopStr ∈ UN ∧
    (Z_3.{u}).ZeroF ∈ UN ∧
    (Z_3.{u}).multF ∈ UN ∧
    (Z_3.{u}).OneF ∈ UN := by
  have hC : (Z_3.{u}).carrier ∈ UN := lm8 hUN
  have ⟨hBin, hUn⟩ := lm9 hUN Z_3_nonempty hC
  exact ⟨hC,
    hBin _ (Z_3.{u}).addF_binOp,
    hUn _ (VECTSP_1.comp_isUnOp Z_3_nonempty),
    hUN.1.1 _ hC _ (elem_mem Z_3_nonempty (Z_3.{u}).zeroF_elem),
    hBin _ (Z_3.{u}).multF_binOp,
    hUN.1.1 _ hC _ (elem_mem Z_3_nonempty (Z_3.{u}).oneF_elem)⟩

end MOD_2

end
