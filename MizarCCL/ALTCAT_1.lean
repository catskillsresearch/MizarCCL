/-
Copyright (c) 1994-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/altcat_1.miz.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.RELSET_1
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.CARD_1

@[expose] public section

universe u

namespace ALTCAT_1

attribute [local instance] Classical.propDecidable

open TarskiSet
open scoped XBOOLE_0

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩)

/-- Mizar ALTCAT_1:1. -/
theorem th1 (A : TarskiSet.{u}) : RELAT_1.id A ∈ FUNCT_2.Funcs A A :=
  (FUNCT_2.def2 A A _).mpr ⟨RELAT_1.id A, FUNCT_1.id_isFunction A, rfl, RELAT_1.id_dom A,
    fun _ h => (RELAT_1.id_rng A) ▸ h⟩

/-- Mizar ALTCAT_1:2. -/
theorem th2 : FUNCT_2.Funcs (∅ : TarskiSet.{u}) ∅ =
    TARSKI.singleton (RELAT_1.id (∅ : TarskiSet.{u})) := by
  apply TARSKI.extensionality
  intro f
  rw [TARSKI.def1]
  constructor
  · intro hf
    obtain ⟨g, hg, hfg, hdom, _⟩ := (FUNCT_2.def2 _ _ _).mp hf
    have hf0 : f = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality
      intro z
      constructor
      · intro hz
        obtain ⟨x, y, hxy⟩ := hg.1 z (hfg ▸ hz)
        have hx : x ∈ RELAT_1.dom g := (RELAT_1.dom_iff g x).mpr ⟨y, hxy ▸ (hfg ▸ hz)⟩
        rw [hdom] at hx
        exact (not_mem_empty x hx).elim
      · intro hz
        exact (not_mem_empty z hz).elim
    have hid : RELAT_1.id (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality
      intro z
      constructor
      · intro hz
        obtain ⟨x, y, hxy⟩ := RELAT_1.id_isRelation _ z hz
        have hx : x ∈ (∅ : TarskiSet.{u}) := ((RELAT_1.def10 _ x y).mp (hxy ▸ hz)).1
        exact (not_mem_empty x hx).elim
      · intro hz
        exact (not_mem_empty z hz).elim
    rw [hf0, hid]
  · intro hf
    rw [hf]
    exact th1 ∅


/-- Mizar ALTCAT_1:3. -/
theorem th3 {A B C f g : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g)
    (hfAB : f ∈ FUNCT_2.Funcs A B) (hgBC : g ∈ FUNCT_2.Funcs B C) :
    RELAT_1.comp f g ∈ FUNCT_2.Funcs A C := by
  obtain ⟨f9, hf9, hff, hdomf, hrngf⟩ := (FUNCT_2.def2 _ _ _).mp hfAB
  obtain ⟨g9, hg9, hgg, hdomg, hrngg⟩ := (FUNCT_2.def2 _ _ _).mp hgBC
  subst hff; subst hgg
  refine (FUNCT_2.def2 _ _ _).mpr ⟨RELAT_1.comp f g, FUNCT_1.comp_isFunction hf9 hg9, rfl, ?_, ?_⟩
  · exact RELAT_1.th27 (by rw [hdomg]; exact hrngf) |>.trans hdomf
  · exact XBOOLE_1.th1 RELAT_1.th26 hrngg

/-- Mizar ALTCAT_1:4. -/
theorem th4 {A B C : TarskiSet.{u}} (hAB : FUNCT_2.Funcs A B ≠ (∅ : TarskiSet.{u}))
    (hBC : FUNCT_2.Funcs B C ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.Funcs A C ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hf⟩ := exists_mem_of_ne_empty hAB
  obtain ⟨g, hg⟩ := exists_mem_of_ne_empty hBC
  obtain ⟨f9, hff, hfeq, _⟩ := (FUNCT_2.def2 _ _ _).mp hf
  obtain ⟨g9, hgg, hgeq, _⟩ := (FUNCT_2.def2 _ _ _).mp hg
  intro h
  have := th3 hff hgg (hfeq ▸ hf) (hgeq ▸ hg)
  rw [h] at this
  exact not_mem_empty _ this

/-- Unlabeled ALTCAT_1 theorem: restriction of a many-sorted set to a product of subsets. -/
theorem th5 {A B F C D x y : TarskiSet.{u}} (_hF : PBOOLE.isManySortedSet (ZFMISC_1.product B A) F)
    (_hC : C ⊆ A) (_hD : D ⊆ B) (hx : x ∈ C) (hy : y ∈ D) :
    FUNCT_1.apply F (TARSKI.pair y x) =
      FUNCT_1.apply (RELAT_1.restrict F (ZFMISC_1.product D C)) (TARSKI.pair y x) := by
  have hp : TARSKI.pair y x ∈ ZFMISC_1.product D C := ZFMISC_1.th87.mpr ⟨hy, hx⟩
  have hdom : TARSKI.pair y x ∈ RELAT_1.dom F := by
    rw [_hF.2]
    exact ZFMISC_1.th87.mpr ⟨_hD y hy, _hC x hx⟩
  have hr : FUNCT_1.isFunctionLike (RELAT_1.restrict F (ZFMISC_1.product D C)) :=
    FUNCT_1.restrict_isFunctionLike _hF.1.2
  have hd : TARSKI.pair y x ∈ RELAT_1.dom (RELAT_1.restrict F (ZFMISC_1.product D C)) :=
    RELAT_1.th57.mpr ⟨hp, hdom⟩
  exact (FUNCT_1.th47 _hF.1.2 hd).symm


/-- Mizar ALTCAT_1 scheme MSSLambda2. -/
theorem sch_MSSLambda2 (A B : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ M, PBOOLE.isManySortedSet (ZFMISC_1.product A B) M ∧
      ∀ i j, i ∈ A → j ∈ B → FUNCT_1.apply M (TARSKI.pair i j) = F i j := by
  obtain ⟨M, hM, happ⟩ := PBOOLE.sch_MSSLambda (ZFMISC_1.product A B)
    (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  refine ⟨M, hM, ?_⟩
  intro i j hi hj
  rw [happ _ (ZFMISC_1.th87.mpr ⟨hi, hj⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar ALTCAT_1 scheme MSSLambda2D: same content for non empty sets. -/
theorem sch_MSSLambda2D (A B : TarskiSet.{u}) (_hA : A ≠ (∅ : TarskiSet.{u}))
    (_hB : B ≠ (∅ : TarskiSet.{u})) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ M, PBOOLE.isManySortedSet (ZFMISC_1.product A B) M ∧
      ∀ i j, i ∈ A → j ∈ B → FUNCT_1.apply M (TARSKI.pair i j) = F i j :=
  sch_MSSLambda2 A B F

/-- Mizar ALTCAT_1 scheme MSSLambda3. -/
theorem sch_MSSLambda3 (A B C : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ M, PBOOLE.isManySortedSet (ZFMISC_1.product3 A B C) M ∧
      ∀ i j k, i ∈ A → j ∈ B → k ∈ C →
        FUNCT_1.apply M (XTUPLE_0.triple i j k) = F i j k := by
  obtain ⟨M, hM, happ⟩ := PBOOLE.sch_MSSLambda (ZFMISC_1.product3 A B C)
    (fun p => F (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p))
  refine ⟨M, hM, ?_⟩
  intro i j k hi hj hk
  unfold XTUPLE_0.triple
  rw [happ _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩)]
  simp [XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar ALTCAT_1 scheme MSSLambda3D. -/
theorem sch_MSSLambda3D (A B C : TarskiSet.{u}) (_hA : A ≠ (∅ : TarskiSet.{u}))
    (_hB : B ≠ (∅ : TarskiSet.{u})) (_hC : C ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ M, PBOOLE.isManySortedSet (ZFMISC_1.product3 A B C) M ∧
      ∀ i j k, i ∈ A → j ∈ B → k ∈ C →
        FUNCT_1.apply M (XTUPLE_0.triple i j k) = F i j k :=
  sch_MSSLambda3 A B C F


private theorem mss_eq {I M N : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M)
    (hN : PBOOLE.isManySortedSet I N) (h : ∀ i, i ∈ I → FUNCT_1.apply M i = FUNCT_1.apply N i) :
    M = N :=
  FUNCT_1.th2 hM.1 hN.1 (hM.2.trans hN.2.symm) (fun i hi => h i (hM.2 ▸ hi))

/-- Mizar ALTCAT_1:6. -/
theorem th6 {A B M N : TarskiSet.{u}} (hN : PBOOLE.isManySortedSet (ZFMISC_1.product A B) N)
    (hM : PBOOLE.isManySortedSet (ZFMISC_1.product A B) M)
    (h : ∀ i j, i ∈ A → j ∈ B → FUNCT_1.apply N (TARSKI.pair i j) = FUNCT_1.apply M (TARSKI.pair i j)) :
    M = N := by
  apply mss_eq hM hN
  intro p hp
  obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  exact (h i j hi hj).symm

/-- Mizar ALTCAT_1:7. -/
theorem th7 {A B M N : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u})) (_hB : B ≠ (∅ : TarskiSet.{u}))
    (hN : PBOOLE.isManySortedSet (ZFMISC_1.product A B) N)
    (hM : PBOOLE.isManySortedSet (ZFMISC_1.product A B) M)
    (h : ∀ i j, i ∈ A → j ∈ B → FUNCT_1.apply N (TARSKI.pair i j) = FUNCT_1.apply M (TARSKI.pair i j)) :
    M = N :=
  th6 hN hM h

/-- Mizar ALTCAT_1:8. -/
theorem th8 {A M N : TarskiSet.{u}} (hN : PBOOLE.isManySortedSet (ZFMISC_1.product3 A A A) N)
    (hM : PBOOLE.isManySortedSet (ZFMISC_1.product3 A A A) M)
    (h : ∀ i j k, i ∈ A → j ∈ A → k ∈ A →
      FUNCT_1.apply N (XTUPLE_0.triple i j k) = FUNCT_1.apply M (XTUPLE_0.triple i j k)) :
    M = N := by
  apply mss_eq hM hN
  intro p hp
  obtain ⟨q, k, hq, hk, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have := h i j k hi hj hk
  unfold XTUPLE_0.triple at this
  exact this.symm

/-- Unlabeled ALTCAT_1 theorem: (i,j):->k = [i,j].-->k. -/
theorem th9 (i j k : TarskiSet.{u}) :
    FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair i j)) k =
      FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair i j)) k := rfl

/-- Mizar ALTCAT_1:10. -/
theorem th10 (i j k : TarskiSet.{u}) :
    FUNCT_1.apply (FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair i j)) k) (TARSKI.pair i j) = k :=
  FUNCOP_1.th7 ((TARSKI.def1 _ _).mpr rfl)


-- ============================================================================
-- Alternative graphs and categories
-- ============================================================================

/-- Mizar ALTCAT_1: struct AltGraph. -/
structure AltGraph where
  carrier : TarskiSet.{u}
  Arrows : TarskiSet.{u}
  arrows_mss : PBOOLE.isManySortedSet (ZFMISC_1.product carrier carrier) Arrows

/-- Mizar ALTCAT_1: the hom-set of o1 and o2. -/
noncomputable def homSet (G : AltGraph.{u}) (o1 o2 : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply G.Arrows (TARSKI.pair o1 o2)

/-- Mizar ALTCAT_1:def 2: G is transitive. -/
def isTransitive (G : AltGraph.{u}) : Prop :=
  ∀ o1 o2 o3, o1 ∈ G.carrier → o2 ∈ G.carrier → o3 ∈ G.carrier →
    homSet G o1 o2 ≠ (∅ : TarskiSet.{u}) → homSet G o2 o3 ≠ (∅ : TarskiSet.{u}) →
    homSet G o1 o3 ≠ (∅ : TarskiSet.{u})

/-- Mizar ALTCAT_1:def 3. -/
noncomputable def brace1 (I G : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product3 I I I)
    (fun p => FUNCT_1.apply G (TARSKI.pair (XTUPLE_0.fst3 p) (XTUPLE_0.thd3 p)))

theorem brace1_spec {I G : TarskiSet.{u}} :
    PBOOLE.isManySortedSet (ZFMISC_1.product3 I I I) (brace1 I G) ∧
      ∀ i j k, i ∈ I → j ∈ I → k ∈ I →
        FUNCT_1.apply (brace1 I G) (XTUPLE_0.triple i j k) =
          FUNCT_1.apply G (TARSKI.pair i k) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
  intro i j k hi hj hk
  unfold brace1 ZFMISC_1.product3
  unfold XTUPLE_0.triple
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩)]
  simp [XTUPLE_0.fst3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar ALTCAT_1:def 4. -/
noncomputable def brace2 (I G H : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product3 I I I)
    (fun p => ZFMISC_1.product
      (FUNCT_1.apply H (TARSKI.pair (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p)))
      (FUNCT_1.apply G (TARSKI.pair (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p))))

theorem brace2_spec {I G H : TarskiSet.{u}} :
    PBOOLE.isManySortedSet (ZFMISC_1.product3 I I I) (brace2 I G H) ∧
      ∀ i j k, i ∈ I → j ∈ I → k ∈ I →
        FUNCT_1.apply (brace2 I G H) (XTUPLE_0.triple i j k) =
          ZFMISC_1.product (FUNCT_1.apply H (TARSKI.pair j k))
            (FUNCT_1.apply G (TARSKI.pair i j)) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
  intro i j k hi hj hk
  unfold brace2 ZFMISC_1.product3
  unfold XTUPLE_0.triple
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩)]
  simp [XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar ALTCAT_1: mode BinComp of G. -/
def isBinComp (I G o : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedFunctionOf (ZFMISC_1.product3 I I I) (brace2 I G G) (brace1 I G) o


/-- Mizar ALTCAT_1: struct AltCatStr. -/
structure AltCatStr extends AltGraph.{u} where
  Comp : TarskiSet.{u}
  comp_bin : isBinComp carrier Arrows Comp

/-- Composition value. -/
noncomputable def compAt (C : AltCatStr.{u}) (o1 o2 o3 : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply C.Comp (XTUPLE_0.triple o1 o2 o3)

/-- Mizar ALTCAT_1:def 8: g * f. -/
noncomputable def comp (C : AltCatStr.{u}) (o1 o2 o3 g f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (compAt C o1 o2 o3) (TARSKI.pair g f)

/-- Component of a binary composition is a function. -/
theorem binComp_component {I G o : TarskiSet.{u}} (h : isBinComp I G o)
    {i j k : TarskiSet.{u}} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply o (XTUPLE_0.triple i j k))
      (ZFMISC_1.product (FUNCT_1.apply G (TARSKI.pair j k)) (FUNCT_1.apply G (TARSKI.pair i j)))
      (FUNCT_1.apply G (TARSKI.pair i k)) := by
  have ht : XTUPLE_0.triple i j k ∈ ZFMISC_1.product3 I I I :=
    ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩
  have := h.2 _ ht
  rw [(brace2_spec (I := I) (G := G) (H := G)).2 i j k hi hj hk,
    (brace1_spec (I := I) (G := G)).2 i j k hi hj hk] at this
  exact this

/-- Registration: strict non empty AltCatStr exists. -/
theorem altCatStr_exists : ∃ C : AltCatStr.{u}, C.carrier ≠ (∅ : TarskiSet.{u}) := by
  let I := TARSKI.singleton (∅ : TarskiSet.{u})
  let A := PBOOLE.msLambda (ZFMISC_1.product I I) (fun _ => TARSKI.singleton (∅ : TarskiSet.{u}))
  let K := PBOOLE.msLambda (ZFMISC_1.product3 I I I)
    (fun _ => FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) ∅)) ∅)
  have hA : PBOOLE.isManySortedSet (ZFMISC_1.product I I) A := PBOOLE.msLambda_isManySortedSet _ _
  have hI : ∀ x, x ∈ I → x = (∅ : TarskiSet.{u}) := fun x hx => (TARSKI.def1 _ _).mp hx
  have hAval : ∀ i j, i ∈ I → j ∈ I → FUNCT_1.apply A (TARSKI.pair i j) =
      TARSKI.singleton (∅ : TarskiSet.{u}) := by
    intro i j hi hj
    exact PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hi, hj⟩)
  have hK : isBinComp I A K := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
    intro p hp
    obtain ⟨q, k, hq, hk, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (show p ∈ ZFMISC_1.product (ZFMISC_1.product I I) I from hp)
    obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
    have hval : FUNCT_1.apply K (TARSKI.pair (TARSKI.pair i j) k) =
        FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) ∅)) ∅ :=
      PBOOLE.msLambda_apply _ hp
    have hb2 := (brace2_spec (I := I) (G := A) (H := A)).2 i j k hi hj hk
    have hb1 := (brace1_spec (I := I) (G := A)).2 i j k hi hj hk
    unfold XTUPLE_0.triple at hb1 hb2
    show FUNCT_2.isFunctionOf _ _ _
    rw [hval, hb2, hb1]
    rw [hAval i j hi hj, hAval j k hj hk, hAval i k hi hk]
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ _) ?_ ?_
    · rw [FUNCOP_1.mapsTo_dom]
      rw [ZFMISC_1.th29]
    · intro y hy
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy with ⟨x, hx, hxy⟩
      rw [FUNCOP_1.mapsTo_dom] at hx
      rw [FUNCOP_1.th7 hx] at hxy
      rw [hxy]
      exact (TARSKI.def1 _ _).mpr rfl
  refine ⟨{ carrier := I, Arrows := A, arrows_mss := hA, Comp := K, comp_bin := hK }, ?_⟩
  intro h
  have hI0 : I = (∅ : TarskiSet.{u}) := h
  have : (∅ : TarskiSet.{u}) ∈ I := (TARSKI.def1 _ _).mpr rfl
  rw [hI0] at this
  exact not_mem_empty _ this



/-- Mizar ALTCAT_1:def 5: associative binary composition. -/
def isAssociativeComp (I G o : TarskiSet.{u}) : Prop :=
  ∀ i j k l, i ∈ I → j ∈ I → k ∈ I → l ∈ I →
    ∀ f g h, f ∈ FUNCT_1.apply G (TARSKI.pair i j) →
      g ∈ FUNCT_1.apply G (TARSKI.pair j k) →
      h ∈ FUNCT_1.apply G (TARSKI.pair k l) →
      FUNCT_1.apply (FUNCT_1.apply o (XTUPLE_0.triple i k l))
          (TARSKI.pair h (FUNCT_1.apply (FUNCT_1.apply o (XTUPLE_0.triple i j k)) (TARSKI.pair g f))) =
        FUNCT_1.apply (FUNCT_1.apply o (XTUPLE_0.triple i j l))
          (TARSKI.pair (FUNCT_1.apply (FUNCT_1.apply o (XTUPLE_0.triple j k l)) (TARSKI.pair h g)) f)

/-- Mizar ALTCAT_1:def 6: with right units. -/
def isWithRightUnits (I G o : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → ∃ e, e ∈ FUNCT_1.apply G (TARSKI.pair i i) ∧
    ∀ j, j ∈ I → ∀ f, f ∈ FUNCT_1.apply G (TARSKI.pair i j) →
      FUNCT_1.apply (FUNCT_1.apply o (XTUPLE_0.triple i i j)) (TARSKI.pair f e) = f

/-- Mizar ALTCAT_1:def 7: with left units. -/
def isWithLeftUnits (I G o : TarskiSet.{u}) : Prop :=
  ∀ j, j ∈ I → ∃ e, e ∈ FUNCT_1.apply G (TARSKI.pair j j) ∧
    ∀ i, i ∈ I → ∀ f, f ∈ FUNCT_1.apply G (TARSKI.pair i j) →
      FUNCT_1.apply (FUNCT_1.apply o (XTUPLE_0.triple i j j)) (TARSKI.pair e f) = f

/-- Mizar ALTCAT_1:def 8 coherence: composition lands in the target hom-set. -/
theorem comp_mem (C : AltCatStr.{u}) {o1 o2 o3 g f : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hg : g ∈ homSet C.toAltGraph o2 o3) (hf : f ∈ homSet C.toAltGraph o1 o2)
    (hne : homSet C.toAltGraph o1 o3 ≠ (∅ : TarskiSet.{u})) :
    comp C o1 o2 o3 g f ∈ homSet C.toAltGraph o1 o3 :=
  FUNCT_2.th5 (binComp_component C.comp_bin h1 h2 h3) hne (ZFMISC_1.th87.mpr ⟨hg, hf⟩)

/-- Mizar ALTCAT_1:def 9: compositional function. -/
def isCompositional (IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.dom IT →
    ∃ f g, FUNCT_1.isFunction f ∧ FUNCT_1.isFunction g ∧
      x = TARSKI.pair g f ∧ FUNCT_1.apply IT x = RELAT_1.comp f g

/-- Registration: compositional many-sorted function of a product of functional sets. -/
theorem compositional_msf_exists {A B : TarskiSet.{u}}
    (hA : FUNCT_1.isFunctional A) (hB : FUNCT_1.isFunctional B) :
    ∃ M, PBOOLE.isManySortedSet (ZFMISC_1.product B A) M ∧ FUNCOP_1.isFunctionYielding M ∧ isCompositional M := by
  classical
  by_cases hE : A = (∅ : TarskiSet.{u}) ∨ B = (∅ : TarskiSet.{u})
  · let M := PBOOLE.msLambda (ZFMISC_1.product B A) (fun _ => (∅ : TarskiSet.{u}))
    have hP : ZFMISC_1.product B A = (∅ : TarskiSet.{u}) := by
      rcases hE with h | h
      · exact (ZFMISC_1.th90).mpr (Or.inr h)
      · exact (ZFMISC_1.th90).mpr (Or.inl h)
    have hM : PBOOLE.isManySortedSet (ZFMISC_1.product B A) M := PBOOLE.msLambda_isManySortedSet _ _
    have hnodom : ∀ x, x ∉ RELAT_1.dom M := by
      intro x hx
      have : x ∈ ZFMISC_1.product B A := hM.2 ▸ hx
      rw [hP] at this
      exact not_mem_empty _ this
    refine ⟨M, hM, ?_, ?_⟩
    · intro i hi
      exact (hnodom i hi).elim
    · intro x hx
      exact (hnodom x hx).elim
  · have hE' : A ≠ (∅ : TarskiSet.{u}) ∧ B ≠ (∅ : TarskiSet.{u}) := not_or.mp hE
    obtain ⟨hAne, hBne⟩ := hE'
    let M := PBOOLE.msLambda (ZFMISC_1.product B A)
      (fun p => RELAT_1.comp (XTUPLE_0.snd p) (XTUPLE_0.fst p))
    have hM : PBOOLE.isManySortedSet (ZFMISC_1.product B A) M := PBOOLE.msLambda_isManySortedSet _ _
    have happ : ∀ g f, g ∈ B → f ∈ A →
        FUNCT_1.apply M (TARSKI.pair g f) = RELAT_1.comp f g := by
      intro g f hg hf
      unfold M
      rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hg, hf⟩)]
      simp [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hpair : ∀ x, x ∈ RELAT_1.dom M →
        ∃ g f, g ∈ B ∧ f ∈ A ∧ x = TARSKI.pair g f := by
      intro x hx
      have hxP : x ∈ ZFMISC_1.product B A := hM.2 ▸ hx
      obtain ⟨g, f, hg, hf, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hxP
      exact ⟨g, f, hg, hf, rfl⟩
    refine ⟨M, hM, ?_, ?_⟩
    · intro p hp
      obtain ⟨g, f, hg, hf, rfl⟩ := hpair p hp
      rw [happ g f hg hf]
      exact FUNCT_1.comp_isFunction (hA f hf) (hB g hg)
    · intro x hx
      obtain ⟨g, f, hg, hf, rfl⟩ := hpair x hx
      exact ⟨f, g, hA f hf, hB g hg, rfl, happ g f hg hf⟩



/-- Mizar ALTCAT_1:th 11. -/
theorem th11 {A B F g f : TarskiSet.{u}}
    (_hA : FUNCT_1.isFunctional A) (_hB : FUNCT_1.isFunctional B)
    (hF : PBOOLE.isManySortedSet (ZFMISC_1.product A B) F) (hC : isCompositional F)
    (_hgF : FUNCT_1.isFunction g) (_hfF : FUNCT_1.isFunction f)
    (hg : g ∈ A) (hf : f ∈ B) :
    FUNCT_1.apply F (TARSKI.pair g f) = RELAT_1.comp f g := by
  have hp : TARSKI.pair g f ∈ RELAT_1.dom F := hF.2 ▸ ZFMISC_1.th87.mpr ⟨hg, hf⟩
  obtain ⟨f1, g1, _hf1, _hg1, heq, hval⟩ := hC _ hp
  obtain ⟨hgg, hff⟩ := XTUPLE_0.th1 heq
  rw [hval, hgg, hff]

/-- Mizar ALTCAT_1:def 10: FuncComp(A,B). -/
noncomputable def FuncComp (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : FUNCT_1.isFunctional A ∧ FUNCT_1.isFunctional B then
    (compositional_msf_exists (A := A) (B := B) h.1 h.2).choose
  else PBOOLE.msLambda (ZFMISC_1.product B A) (fun _ => (∅ : TarskiSet.{u}))

theorem FuncComp_spec {A B : TarskiSet.{u}}
    (hA : FUNCT_1.isFunctional A) (hB : FUNCT_1.isFunctional B) :
    PBOOLE.isManySortedSet (ZFMISC_1.product B A) (FuncComp A B) ∧
      FUNCOP_1.isFunctionYielding (FuncComp A B) ∧ isCompositional (FuncComp A B) := by
  unfold FuncComp
  rw [dite_eq_left ⟨hA, hB⟩]
  exact (compositional_msf_exists (A := A) (B := B) hA hB).choose_spec

theorem FuncComp_apply {A B g f : TarskiSet.{u}}
    (hA : FUNCT_1.isFunctional A) (hB : FUNCT_1.isFunctional B)
    (hg : g ∈ B) (hf : f ∈ A) (_hgF : FUNCT_1.isFunction g) (_hfF : FUNCT_1.isFunction f) :
    FUNCT_1.apply (FuncComp A B) (TARSKI.pair g f) = RELAT_1.comp f g :=
  th11 hB hA (FuncComp_spec hA hB).1 (FuncComp_spec hA hB).2.2 _hgF _hfF hg hf

/-- Funcs is functional. -/
theorem funcs_functional (A B : TarskiSet.{u}) : FUNCT_1.isFunctional (FUNCT_2.Funcs A B) := by
  intro z hz
  obtain ⟨f, hf, rfl, _, _⟩ := (FUNCT_2.def2 _ _ _).mp hz
  exact hf

/-- Mizar ALTCAT_1:th 12. -/
theorem th12 (A B C : TarskiSet.{u}) :
    RELAT_1.rng (FuncComp (FUNCT_2.Funcs A B) (FUNCT_2.Funcs B C)) ⊆ FUNCT_2.Funcs A C := by
  intro i hi
  have hFA := funcs_functional A B
  have hFB := funcs_functional B C
  have hspec := FuncComp_spec hFA hFB
  obtain ⟨j, hj, hij⟩ := (FUNCT_1.def3 hspec.1.1.2).mp hi
  obtain ⟨f, g, hf, hg, hjeq, hval⟩ := hspec.2.2 _ hj
  have hjP : j ∈ ZFMISC_1.product (FUNCT_2.Funcs B C) (FUNCT_2.Funcs A B) := hspec.1.2 ▸ hj
  rw [hjeq] at hjP
  obtain ⟨hgB, hfA⟩ := ZFMISC_1.th87.mp hjP
  rw [hij, hval]
  exact th3 hf hg hfA hgB



/-- Singleton of an identity is functional. -/
theorem singleton_id_functional (o : TarskiSet.{u}) :
    FUNCT_1.isFunctional (TARSKI.singleton (RELAT_1.id o)) := by
  intro z hz
  rw [(TARSKI.def1 _ _).mp hz]
  exact FUNCT_1.id_isFunction o

/-- Mizar ALTCAT_1:th 13. -/
theorem th13 (o : TarskiSet.{u}) :
    FuncComp (TARSKI.singleton (RELAT_1.id o)) (TARSKI.singleton (RELAT_1.id o)) =
      FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (RELAT_1.id o) (RELAT_1.id o)))
        (RELAT_1.id o) := by
  let S := TARSKI.singleton (RELAT_1.id o)
  have hS := singleton_id_functional o
  have hspec := FuncComp_spec hS hS
  have hdom : RELAT_1.dom (FuncComp S S) = ZFMISC_1.product S S := hspec.1.2
  have hrng : RELAT_1.rng (FuncComp S S) = TARSKI.singleton (RELAT_1.id o) := by
    apply TARSKI.extensionality
    intro i
    constructor
    · intro hi
      obtain ⟨j, hj, hij⟩ := (FUNCT_1.def3 hspec.1.1.2).mp hi
      obtain ⟨f, g, _hf, _hg, hjeq, hval⟩ := hspec.2.2 _ hj
      have hjP : j ∈ ZFMISC_1.product S S := hdom ▸ hj
      rw [hjeq] at hjP
      obtain ⟨hgS, hfS⟩ := ZFMISC_1.th87.mp hjP
      have hf' : f = RELAT_1.id o := (TARSKI.def1 _ _).mp hfS
      have hg' : g = RELAT_1.id o := (TARSKI.def1 _ _).mp hgS
      rw [hij, hval, hf', hg', FUNCT_1.th22, XBOOLE_0.inter_idem]
      exact (TARSKI.def1 _ _).mpr rfl
    · intro hi
      have hid : i = RELAT_1.id o := (TARSKI.def1 _ _).mp hi
      have hp : TARSKI.pair (RELAT_1.id o) (RELAT_1.id o) ∈ RELAT_1.dom (FuncComp S S) :=
        hdom ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
      have hv := FuncComp_apply hS hS ((TARSKI.def1 _ _).mpr rfl) ((TARSKI.def1 _ _).mpr rfl)
        (FUNCT_1.id_isFunction o) (FUNCT_1.id_isFunction o)
      rw [FUNCT_1.th22, XBOOLE_0.inter_idem] at hv
      rw [hid]
      exact (FUNCT_1.def3 hspec.1.1.2).mpr ⟨_, hp, hv.symm⟩
  have heq := FUNCOP_1.th9 hspec.1.1 hrng
  rw [heq, hdom, ZFMISC_1.th29]

/-- Mizar ALTCAT_1:th 14. -/
theorem th14 {A B A1 B1 : TarskiSet.{u}}
    (hA : FUNCT_1.isFunctional A) (hB : FUNCT_1.isFunctional B)
    (hA1 : A1 ⊆ A) (hB1 : B1 ⊆ B) :
    FuncComp A1 B1 = RELAT_1.restrict (FuncComp A B) (ZFMISC_1.product B1 A1) := by
  have hA1f : FUNCT_1.isFunctional A1 := fun z hz => hA z (hA1 _ hz)
  have hB1f : FUNCT_1.isFunctional B1 := fun z hz => hB z (hB1 _ hz)
  have hs1 := FuncComp_spec hA1f hB1f
  have hs := FuncComp_spec hA hB
  have hsub : ZFMISC_1.product B1 A1 ⊆ RELAT_1.dom (FuncComp A B) := by
    rw [hs.1.2]
    intro p hp
    obtain ⟨g, f, hg, hf, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact ZFMISC_1.th87.mpr ⟨hB1 _ hg, hA1 _ hf⟩
  have hdomr : RELAT_1.dom (RELAT_1.restrict (FuncComp A B) (ZFMISC_1.product B1 A1)) =
      ZFMISC_1.product B1 A1 := RELAT_1.th62 hsub
  have hrfun : FUNCT_1.isFunction (RELAT_1.restrict (FuncComp A B) (ZFMISC_1.product B1 A1)) :=
    FUNCT_1.restrict_isFunction hs.1.1
  symm
  apply th6 hs1.1 ⟨hrfun, hdomr⟩
  intro i j hi hj
  have hp : TARSKI.pair i j ∈ ZFMISC_1.product B1 A1 := ZFMISC_1.th87.mpr ⟨hi, hj⟩
  rw [FUNCT_1.th49 hs.1.1.2 hp]
  have hgi : FUNCT_1.isFunction i := hB1f i hi
  have hfj : FUNCT_1.isFunction j := hA1f j hj
  rw [FuncComp_apply hA1f hB1f hi hj hgi hfj,
    FuncComp_apply hA hB (hB1 _ hi) (hA1 _ hj) hgi hfj]



/-- Mizar ALTCAT_1:def 11. -/
def isQuasiFunctional (C : AltCatStr.{u}) : Prop :=
  ∀ a1 a2, a1 ∈ C.carrier → a2 ∈ C.carrier →
    homSet C.toAltGraph a1 a2 ⊆ FUNCT_2.Funcs a1 a2

/-- Mizar ALTCAT_1:def 12. -/
def isSemiFunctional (C : AltCatStr.{u}) : Prop :=
  ∀ a1 a2 a3, a1 ∈ C.carrier → a2 ∈ C.carrier → a3 ∈ C.carrier →
    homSet C.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}) →
    homSet C.toAltGraph a2 a3 ≠ (∅ : TarskiSet.{u}) →
    homSet C.toAltGraph a1 a3 ≠ (∅ : TarskiSet.{u}) →
    ∀ f g f9 g9, f ∈ homSet C.toAltGraph a1 a2 → g ∈ homSet C.toAltGraph a2 a3 →
      FUNCT_1.isFunction f9 → FUNCT_1.isFunction g9 → f = f9 → g = g9 →
      comp C a1 a2 a3 g f = RELAT_1.comp f9 g9

/-- Mizar ALTCAT_1:def 13. -/
def isPseudoFunctional (C : AltCatStr.{u}) : Prop :=
  ∀ o1 o2 o3, o1 ∈ C.carrier → o2 ∈ C.carrier → o3 ∈ C.carrier →
    compAt C o1 o2 o3 =
      RELAT_1.restrict (FuncComp (FUNCT_2.Funcs o1 o2) (FUNCT_2.Funcs o2 o3))
        (ZFMISC_1.product (homSet C.toAltGraph o2 o3) (homSet C.toAltGraph o1 o2))

/-- Unlabeled: composition components are functions of the hom products. -/
theorem compAt_functionOf (C : AltCatStr.{u}) {a1 a2 a3 : TarskiSet.{u}}
    (h1 : a1 ∈ C.carrier) (h2 : a2 ∈ C.carrier) (h3 : a3 ∈ C.carrier) :
    FUNCT_2.isFunctionOf (compAt C a1 a2 a3)
      (ZFMISC_1.product (homSet C.toAltGraph a2 a3) (homSet C.toAltGraph a1 a2))
      (homSet C.toAltGraph a1 a3) :=
  binComp_component C.comp_bin h1 h2 h3

/-- Mizar ALTCAT_1:th 16. -/
theorem th16 {C : AltCatStr.{u}} (hPF : isPseudoFunctional C)
    {a1 a2 a3 : TarskiSet.{u}}
    (h1 : a1 ∈ C.carrier) (h2 : a2 ∈ C.carrier) (h3 : a3 ∈ C.carrier)
    (_hn12 : homSet C.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}))
    (_hn23 : homSet C.toAltGraph a2 a3 ≠ (∅ : TarskiSet.{u}))
    (hn13 : homSet C.toAltGraph a1 a3 ≠ (∅ : TarskiSet.{u}))
    {f g f9 g9 : TarskiSet.{u}}
    (hf : f ∈ homSet C.toAltGraph a1 a2) (hg : g ∈ homSet C.toAltGraph a2 a3)
    (_hf9 : FUNCT_1.isFunction f9) (_hg9 : FUNCT_1.isFunction g9)
    (hff : f = f9) (hgg : g = g9) :
    comp C a1 a2 a3 g f = RELAT_1.comp f9 g9 := by
  have hcomp := hPF a1 a2 a3 h1 h2 h3
  have hp : TARSKI.pair g f ∈
      ZFMISC_1.product (homSet C.toAltGraph a2 a3) (homSet C.toAltGraph a1 a2) :=
    ZFMISC_1.th87.mpr ⟨hg, hf⟩
  have hfun := compAt_functionOf C h1 h2 h3
  have hdom : RELAT_1.dom (compAt C a1 a2 a3) =
      ZFMISC_1.product (homSet C.toAltGraph a2 a3) (homSet C.toAltGraph a1 a2) :=
    FUNCT_2.functionOf_dom_eq hfun hn13
  have hFA := funcs_functional a1 a2
  have hFB := funcs_functional a2 a3
  have hs := FuncComp_spec hFA hFB
  have hpd : TARSKI.pair g f ∈ RELAT_1.dom (FuncComp (FUNCT_2.Funcs a1 a2) (FUNCT_2.Funcs a2 a3)) := by
    have : TARSKI.pair g f ∈ RELAT_1.dom (compAt C a1 a2 a3) := hdom ▸ hp
    rw [hcomp] at this
    exact RELAT_1.th60 (R := FuncComp (FUNCT_2.Funcs a1 a2) (FUNCT_2.Funcs a2 a3))
      (X := ZFMISC_1.product (homSet C.toAltGraph a2 a3) (homSet C.toAltGraph a1 a2)) _ this
  obtain ⟨f99, g99, _hf99, _hg99, heq, hval⟩ := hs.2.2 _ hpd
  obtain ⟨hgeq, hfeq⟩ := XTUPLE_0.th1 heq
  unfold comp
  rw [hcomp, FUNCT_1.th49 hs.1.1.2 hp, hval, ← hgeq, ← hfeq, hff, hgg]



/-- Arrows of the category of sets. -/
noncomputable def ensArrows (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product A A) (fun p => FUNCT_2.Funcs (XTUPLE_0.fst p) (XTUPLE_0.snd p))

/-- Composition of the category of sets. -/
noncomputable def ensComp (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product3 A A A)
    (fun p => FuncComp (FUNCT_2.Funcs (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p))
      (FUNCT_2.Funcs (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p)))

theorem ensArrows_apply {A i j : TarskiSet.{u}} (hi : i ∈ A) (hj : j ∈ A) :
    FUNCT_1.apply (ensArrows A) (TARSKI.pair i j) = FUNCT_2.Funcs i j := by
  unfold ensArrows
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hi, hj⟩)]
  simp [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem ensComp_apply {A i j k : TarskiSet.{u}} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) :
    FUNCT_1.apply (ensComp A) (XTUPLE_0.triple i j k) =
      FuncComp (FUNCT_2.Funcs i j) (FUNCT_2.Funcs j k) := by
  unfold ensComp ZFMISC_1.product3
  unfold XTUPLE_0.triple
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩)]
  simp [XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem ensComp_bin (A : TarskiSet.{u}) : isBinComp A (ensArrows A) (ensComp A) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
  intro p hp
  have hp3 : p ∈ ZFMISC_1.product3 A A A := hp
  obtain ⟨q, k, hq, hk, rfl⟩ :=
    (ZFMISC_1.def2 _ _ _).mp (show p ∈ ZFMISC_1.product (ZFMISC_1.product A A) A from hp3)
  obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have hb2 := (brace2_spec (I := A) (G := ensArrows A) (H := ensArrows A)).2 i j k hi hj hk
  have hb1 := (brace1_spec (I := A) (G := ensArrows A)).2 i j k hi hj hk
  unfold XTUPLE_0.triple at hb1 hb2
  show FUNCT_2.isFunctionOf _ _ _
  have hc := ensComp_apply (A := A) hi hj hk
  unfold XTUPLE_0.triple at hc
  rw [hc, hb2, hb1, ensArrows_apply hi hj, ensArrows_apply hj hk,
    ensArrows_apply hi hk]
  have hs := FuncComp_spec (funcs_functional i j) (funcs_functional j k)
  refine FUNCT_2.functionOf_of hs.1.1 hs.1.2 ?_
  exact th12 i j k

/-- Mizar ALTCAT_1:def 14: EnsCat A. -/
noncomputable def EnsCat (A : TarskiSet.{u}) : AltCatStr.{u} where
  carrier := A
  Arrows := ensArrows A
  arrows_mss := PBOOLE.msLambda_isManySortedSet _ _
  Comp := ensComp A
  comp_bin := ensComp_bin A

theorem EnsCat_carrier (A : TarskiSet.{u}) : (EnsCat A).carrier = A := rfl

theorem EnsCat_hom {A a1 a2 : TarskiSet.{u}} (h1 : a1 ∈ A) (h2 : a2 ∈ A) :
    homSet (EnsCat A).toAltGraph a1 a2 = FUNCT_2.Funcs a1 a2 :=
  ensArrows_apply h1 h2

theorem EnsCat_pseudoFunctional (A : TarskiSet.{u}) : isPseudoFunctional (EnsCat A) := by
  intro o1 o2 o3 h1 h2 h3
  have h1' : o1 ∈ A := h1
  have h2' : o2 ∈ A := h2
  have h3' : o3 ∈ A := h3
  unfold compAt
  change FUNCT_1.apply (ensComp A) (XTUPLE_0.triple o1 o2 o3) = _
  rw [ensComp_apply h1' h2' h3']
  have hs := FuncComp_spec (funcs_functional o1 o2) (funcs_functional o2 o3)
  have hdom : RELAT_1.dom (FuncComp (FUNCT_2.Funcs o1 o2) (FUNCT_2.Funcs o2 o3)) =
      ZFMISC_1.product (homSet (EnsCat A).toAltGraph o2 o3) (homSet (EnsCat A).toAltGraph o1 o2) := by
    rw [hs.1.2, EnsCat_hom (A := A) h2' h3', EnsCat_hom (A := A) h1' h2']
  rw [← hdom]
  exact (RELAT_1.th68 hs.1.1.1 (fun _ h => h)).symm

/-- Registration: strict pseudo-functional non-empty AltCatStr exists. -/
theorem pseudoFunctional_exists :
    ∃ C : AltCatStr.{u}, C.carrier ≠ (∅ : TarskiSet.{u}) ∧ isPseudoFunctional C := by
  let A := TARSKI.singleton (∅ : TarskiSet.{u})
  refine ⟨EnsCat A, ?_, EnsCat_pseudoFunctional A⟩
  intro h
  have hA : (EnsCat A).carrier = A := rfl
  rw [hA] at h
  have : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
  rw [h] at this
  exact not_mem_empty _ this



/-- Mizar ALTCAT_1:def 15. -/
def isAssociative (C : AltCatStr.{u}) : Prop :=
  isAssociativeComp C.carrier C.Arrows C.Comp

/-- Mizar ALTCAT_1:def 16. -/
def isWithUnits (C : AltCatStr.{u}) : Prop :=
  isWithLeftUnits C.carrier C.Arrows C.Comp ∧ isWithRightUnits C.carrier C.Arrows C.Comp

theorem mem_nonempty {x X : TarskiSet.{u}} (h : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) := by
  intro he
  rw [he] at h
  exact not_mem_empty _ h

theorem funcs_mem_function {X Y f : TarskiSet.{u}} (h : f ∈ FUNCT_2.Funcs X Y) :
    FUNCT_1.isFunction f := by
  obtain ⟨g, hg, rfl, _, _⟩ := (FUNCT_2.def2 _ _ _).mp h
  exact hg

/-- Composition in EnsCat is function composition. -/
theorem EnsCat_comp {A o1 o2 o3 g f : TarskiSet.{u}}
    (h1 : o1 ∈ A) (h2 : o2 ∈ A) (h3 : o3 ∈ A)
    (hg : g ∈ homSet (EnsCat A).toAltGraph o2 o3)
    (hf : f ∈ homSet (EnsCat A).toAltGraph o1 o2)
    (hn : homSet (EnsCat A).toAltGraph o1 o3 ≠ (∅ : TarskiSet.{u})) :
    comp (EnsCat A) o1 o2 o3 g f = RELAT_1.comp f g := by
  have hg' : g ∈ FUNCT_2.Funcs o2 o3 := (EnsCat_hom (A := A) h2 h3) ▸ hg
  have hf' : f ∈ FUNCT_2.Funcs o1 o2 := (EnsCat_hom (A := A) h1 h2) ▸ hf
  exact th16 (EnsCat_pseudoFunctional A) h1 h2 h3 (mem_nonempty hf) (mem_nonempty hg) hn
    hf hg (funcs_mem_function hf') (funcs_mem_function hg') rfl rfl

theorem EnsCat_transitive (A : TarskiSet.{u}) : isTransitive (EnsCat A).toAltGraph := by
  intro o1 o2 o3 h1 h2 h3 hn12 hn23
  have h1' : o1 ∈ A := h1
  have h2' : o2 ∈ A := h2
  have h3' : o3 ∈ A := h3
  rw [EnsCat_hom (A := A) h1' h2'] at hn12
  rw [EnsCat_hom (A := A) h2' h3'] at hn23
  rw [EnsCat_hom (A := A) h1' h3']
  exact th4 hn12 hn23

/-- Mizar ALTCAT_1:Lm1. -/
theorem lm1 {A : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u})) :
    isTransitive (EnsCat A).toAltGraph ∧ isAssociative (EnsCat A) ∧ isWithUnits (EnsCat A) := by
  have htr := EnsCat_transitive A
  refine ⟨htr, ?_, ?_, ?_⟩
  · intro i j k l hi hj hk hl f g h hf hg hh
    have hf' : f ∈ homSet (EnsCat A).toAltGraph i j := hf
    have hg' : g ∈ homSet (EnsCat A).toAltGraph j k := hg
    have hh' : h ∈ homSet (EnsCat A).toAltGraph k l := hh
    have hnjk : homSet (EnsCat A).toAltGraph j k ≠ (∅ : TarskiSet.{u}) := mem_nonempty hg'
    have hnjl : homSet (EnsCat A).toAltGraph j l ≠ (∅ : TarskiSet.{u}) :=
      htr j k l hj hk hl hnjk (mem_nonempty hh')
    have hnik : homSet (EnsCat A).toAltGraph i k ≠ (∅ : TarskiSet.{u}) :=
      htr i j k hi hj hk (mem_nonempty hf') hnjk
    have hnil : homSet (EnsCat A).toAltGraph i l ≠ (∅ : TarskiSet.{u}) :=
      htr i k l hi hk hl hnik (mem_nonempty hh')
    have hgf : comp (EnsCat A) i j k g f = RELAT_1.comp f g :=
      EnsCat_comp (A := A) hi hj hk hg' hf' hnik
    have hhg : comp (EnsCat A) j k l h g = RELAT_1.comp g h :=
      EnsCat_comp hj hk hl hh' hg' hnjl
    have hgfmem : comp (EnsCat A) i j k g f ∈ homSet (EnsCat A).toAltGraph i k :=
      comp_mem (EnsCat A) hi hj hk hg' hf' hnik
    have hhgmem : comp (EnsCat A) j k l h g ∈ homSet (EnsCat A).toAltGraph j l :=
      comp_mem (EnsCat A) hj hk hl hh' hg' hnjl
    change FUNCT_1.apply (compAt (EnsCat A) i k l)
        (TARSKI.pair h (comp (EnsCat A) i j k g f)) =
      FUNCT_1.apply (compAt (EnsCat A) i j l)
        (TARSKI.pair (comp (EnsCat A) j k l h g) f)
    change comp (EnsCat A) i k l h (comp (EnsCat A) i j k g f) =
      comp (EnsCat A) i j l (comp (EnsCat A) j k l h g) f
    rw [EnsCat_comp (A := A) hi hk hl hh' hgfmem hnil, EnsCat_comp (A := A) hi hj hl hhgmem hf' hnil,
      hgf, hhg, RELAT_1.th36]
  · intro j hj
    refine ⟨RELAT_1.id j, ?_, ?_⟩
    · rw [show FUNCT_1.apply (EnsCat A).Arrows (TARSKI.pair j j) =
        homSet (EnsCat A).toAltGraph j j from rfl, EnsCat_hom (A := A) hj hj]
      exact th1 j
    · intro i hi f hf
      have hf' : f ∈ homSet (EnsCat A).toAltGraph i j := hf
      have hid : RELAT_1.id j ∈ homSet (EnsCat A).toAltGraph j j := by
        rw [EnsCat_hom (A := A) hj hj]; exact th1 j
      have hn : homSet (EnsCat A).toAltGraph i j ≠ (∅ : TarskiSet.{u}) := mem_nonempty hf'
      change comp (EnsCat A) i j j (RELAT_1.id j) f = f
      rw [EnsCat_comp (A := A) hi hj hj hid hf' hn]
      have hfF : f ∈ FUNCT_2.Funcs i j := (EnsCat_hom (A := A) hi hj) ▸ hf'
      exact (FUNCT_2.th17 (FUNCT_2.functionOf_isRelationOf (FUNCT_2.th66 hfF))).2
  · intro i hi
    refine ⟨RELAT_1.id i, ?_, ?_⟩
    · rw [show FUNCT_1.apply (EnsCat A).Arrows (TARSKI.pair i i) =
        homSet (EnsCat A).toAltGraph i i from rfl, EnsCat_hom (A := A) hi hi]
      exact th1 i
    · intro j hj f hf
      have hf' : f ∈ homSet (EnsCat A).toAltGraph i j := hf
      have hid : RELAT_1.id i ∈ homSet (EnsCat A).toAltGraph i i := by
        rw [EnsCat_hom (A := A) hi hi]; exact th1 i
      have hn : homSet (EnsCat A).toAltGraph i j ≠ (∅ : TarskiSet.{u}) := mem_nonempty hf'
      change comp (EnsCat A) i i j f (RELAT_1.id i) = f
      rw [EnsCat_comp (A := A) hi hi hj hf' hid hn]
      have hfF : f ∈ FUNCT_2.Funcs i j := (EnsCat_hom (A := A) hi hj) ▸ hf'
      exact (FUNCT_2.th17 (FUNCT_2.functionOf_isRelationOf (FUNCT_2.th66 hfF))).1



/-- Registration: transitive associative category with units exists. -/
theorem category_exists :
    ∃ C : AltCatStr.{u}, C.carrier ≠ (∅ : TarskiSet.{u}) ∧
      isTransitive C.toAltGraph ∧ isAssociative C ∧ isWithUnits C := by
  let A := TARSKI.singleton (∅ : TarskiSet.{u})
  have hA : A ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
    rw [h] at this
    exact not_mem_empty _ this
  exact ⟨EnsCat A, hA, lm1 hA⟩

/-- Unlabeled: domain and range of a transitive composition component. -/
theorem compAt_dom_rng {C : AltCatStr.{u}} (htr : isTransitive C.toAltGraph)
    {a1 a2 a3 : TarskiSet.{u}}
    (h1 : a1 ∈ C.carrier) (h2 : a2 ∈ C.carrier) (h3 : a3 ∈ C.carrier) :
    RELAT_1.dom (compAt C a1 a2 a3) =
        ZFMISC_1.product (homSet C.toAltGraph a2 a3) (homSet C.toAltGraph a1 a2) ∧
      RELAT_1.rng (compAt C a1 a2 a3) ⊆ homSet C.toAltGraph a1 a3 := by
  have hfun := compAt_functionOf C h1 h2 h3
  refine ⟨?_, FUNCT_2.functionOf_rng_sub hfun⟩
  by_cases hY : homSet C.toAltGraph a1 a3 = (∅ : TarskiSet.{u})
  · have hf0 : compAt C a1 a2 a3 = (∅ : TarskiSet.{u}) := hfun.2.2 hY
    have hd0 : RELAT_1.dom (compAt C a1 a2 a3) = (∅ : TarskiSet.{u}) := by
      rw [hf0]
      apply TARSKI.extensionality
      intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hx
        exact (not_mem_empty _ hy).elim
      · intro hx
        exact (not_mem_empty _ hx).elim
    have hprod : ZFMISC_1.product (homSet C.toAltGraph a2 a3) (homSet C.toAltGraph a1 a2) =
        (∅ : TarskiSet.{u}) := by
      by_cases h12 : homSet C.toAltGraph a1 a2 = (∅ : TarskiSet.{u})
      · exact (ZFMISC_1.th90).mpr (Or.inr h12)
      · by_cases h23 : homSet C.toAltGraph a2 a3 = (∅ : TarskiSet.{u})
        · exact (ZFMISC_1.th90).mpr (Or.inl h23)
        · exact (htr a1 a2 a3 h1 h2 h3 h12 h23 hY).elim
    rw [hd0, hprod]
  · exact FUNCT_2.functionOf_dom_eq hfun hY

/-- Mizar ALTCAT_1:th 18. -/
theorem th18 {C : AltCatStr.{u}} (hu : isWithUnits C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) : homSet C.toAltGraph o o ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨e, he, _⟩ := hu.1 o ho
  exact mem_nonempty he



/-- Quasi-functional, semi-functional and transitive imply pseudo-functional. -/
theorem quasi_semi_transitive_pseudo {C : AltCatStr.{u}}
    (hq : isQuasiFunctional C) (hsemi : isSemiFunctional C)
    (htr : isTransitive C.toAltGraph) : isPseudoFunctional C := by
  intro o1 o2 o3 h1 h2 h3
  classical
  by_cases hE : homSet C.toAltGraph o2 o3 = (∅ : TarskiSet.{u}) ∨
      homSet C.toAltGraph o1 o2 = (∅ : TarskiSet.{u})
  · have hdom := (compAt_dom_rng htr h1 h2 h3).1
    have hc0 : compAt C o1 o2 o3 = (∅ : TarskiSet.{u}) := by
      have hp0 : ZFMISC_1.product (homSet C.toAltGraph o2 o3) (homSet C.toAltGraph o1 o2) =
          (∅ : TarskiSet.{u}) := by
        rcases hE with h | h
        · exact (ZFMISC_1.th90).mpr (Or.inl h)
        · exact (ZFMISC_1.th90).mpr (Or.inr h)
      have : RELAT_1.dom (compAt C o1 o2 o3) = (∅ : TarskiSet.{u}) := hdom.trans hp0
      exact RELAT_1.th41 (compAt_functionOf C h1 h2 h3).1.1.1 (Or.inl this)
    have hf0 : RELAT_1.restrict (FuncComp (FUNCT_2.Funcs o1 o2) (FUNCT_2.Funcs o2 o3))
        (ZFMISC_1.product (homSet C.toAltGraph o2 o3) (homSet C.toAltGraph o1 o2)) =
        (∅ : TarskiSet.{u}) := by
      apply RELAT_1.th41 (RELAT_1.restrict_isRelation _ _)
      left
      have hp0 : ZFMISC_1.product (homSet C.toAltGraph o2 o3) (homSet C.toAltGraph o1 o2) =
          (∅ : TarskiSet.{u}) := by
        rcases hE with h | h
        · exact (ZFMISC_1.th90).mpr (Or.inl h)
        · exact (ZFMISC_1.th90).mpr (Or.inr h)
      have hsub := RELAT_1.th58 (R := FuncComp (FUNCT_2.Funcs o1 o2) (FUNCT_2.Funcs o2 o3))
        (X := ZFMISC_1.product (homSet C.toAltGraph o2 o3) (homSet C.toAltGraph o1 o2))
      exact TARSKI.extensionality (fun x => ⟨fun hx => hp0 ▸ hsub _ hx, fun hx => (not_mem_empty _ hx).elim⟩)
    rw [hc0, hf0]
  · have hne := not_or.mp hE
    obtain ⟨hn23, hn12⟩ := hne
    have hn13 : homSet C.toAltGraph o1 o3 ≠ (∅ : TarskiSet.{u}) := htr o1 o2 o3 h1 h2 h3 hn12 hn23
    have hdomc := (compAt_dom_rng htr h1 h2 h3).1
    have hsub23 : homSet C.toAltGraph o2 o3 ⊆ FUNCT_2.Funcs o2 o3 := hq o2 o3 h2 h3
    have hsub12 : homSet C.toAltGraph o1 o2 ⊆ FUNCT_2.Funcs o1 o2 := hq o1 o2 h1 h2
    have hs := FuncComp_spec (funcs_functional o1 o2) (funcs_functional o2 o3)
    let P := ZFMISC_1.product (homSet C.toAltGraph o2 o3) (homSet C.toAltGraph o1 o2)
    have hPsub : P ⊆ RELAT_1.dom (FuncComp (FUNCT_2.Funcs o1 o2) (FUNCT_2.Funcs o2 o3)) := by
      rw [hs.1.2]
      intro p hp
      obtain ⟨g, f, hg, hf, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ZFMISC_1.th87.mpr ⟨hsub23 _ hg, hsub12 _ hf⟩
    have hdomf : RELAT_1.dom (RELAT_1.restrict
        (FuncComp (FUNCT_2.Funcs o1 o2) (FUNCT_2.Funcs o2 o3)) P) = P := RELAT_1.th62 hPsub
    apply FUNCT_1.th2 (compAt_functionOf C h1 h2 h3).1.1
      (FUNCT_1.restrict_isFunction hs.1.1)
    · rw [hdomc, hdomf]
    · intro x hx
      have hxP : x ∈ P := by
        have := hdomc ▸ hx
        exact this
      obtain ⟨i1, i2, hi1, hi2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hxP
      have hgfun : FUNCT_1.isFunction i1 := funcs_mem_function (hsub23 _ hi1)
      have hffun : FUNCT_1.isFunction i2 := funcs_mem_function (hsub12 _ hi2)
      have hsemi' := hsemi o1 o2 o3 h1 h2 h3 hn12 hn23 hn13 i2 i1 i2 i1 hi2 hi1 hffun hgfun rfl rfl
      change FUNCT_1.apply (compAt C o1 o2 o3) (TARSKI.pair i1 i2) = _
      have hcx : FUNCT_1.apply (compAt C o1 o2 o3) (TARSKI.pair i1 i2) =
          comp C o1 o2 o3 i1 i2 := rfl
      rw [hcx, hsemi', FUNCT_1.th47 hs.1.1.2]
      · exact (FuncComp_apply (funcs_functional o1 o2) (funcs_functional o2 o3)
          (hsub23 _ hi1) (hsub12 _ hi2) hgfun hffun).symm
      · exact (RELAT_1.th57).mpr ⟨hxP, hPsub _ hxP⟩



/-- Units, pseudo-functionality and transitivity imply quasi-functionality and semi-functionality. -/
theorem units_pseudo_transitive_quasi_semi {C : AltCatStr.{u}}
    (hu : isWithUnits C) (hp : isPseudoFunctional C) (htr : isTransitive C.toAltGraph) :
    isQuasiFunctional C ∧ isSemiFunctional C := by
  constructor
  · intro a1 a2 h1 h2
    by_cases hE : homSet C.toAltGraph a1 a2 = (∅ : TarskiSet.{u})
    · rw [hE]
      exact XBOOLE_1.th2
    · have h11 : homSet C.toAltGraph a1 a1 ≠ (∅ : TarskiSet.{u}) := th18 hu h1
      have hdomc := (compAt_dom_rng htr h1 h1 h2).1
      have hs := FuncComp_spec (funcs_functional a1 a1) (funcs_functional a1 a2)
      have hc := hp a1 a1 a2 h1 h1 h2
      have hsub : ZFMISC_1.product (homSet C.toAltGraph a1 a2) (homSet C.toAltGraph a1 a1) ⊆
          ZFMISC_1.product (FUNCT_2.Funcs a1 a2) (FUNCT_2.Funcs a1 a1) := by
        have hdomr : RELAT_1.dom (compAt C a1 a1 a2) ⊆
            RELAT_1.dom (FuncComp (FUNCT_2.Funcs a1 a1) (FUNCT_2.Funcs a1 a2)) := by
          rw [hc]
          exact RELAT_1.th60
        rw [hdomc, hs.1.2] at hdomr
        exact hdomr
      have hprodne : ZFMISC_1.product (homSet C.toAltGraph a1 a2) (homSet C.toAltGraph a1 a1) ≠
          (∅ : TarskiSet.{u}) := by
        intro h
        rcases (ZFMISC_1.th90).mp h with h' | h'
        · exact hE h'
        · exact h11 h'
      exact (ZFMISC_1.th114 hsub hprodne).1
  · intro a1 a2 a3 h1 h2 h3 hn12 hn23 hn13 f g f9 g9 hf hg hf9 hg9 hff hgg
    exact th16 hp h1 h2 h3 hn12 hn23 hn13 hf hg hf9 hg9 hff hgg

/-- Mizar ALTCAT_1: mode category. -/
def isAltCategory (C : AltCatStr.{u}) : Prop :=
  C.carrier ≠ (∅ : TarskiSet.{u}) ∧ isTransitive C.toAltGraph ∧ isAssociative C ∧ isWithUnits C



/-- Right unit chosen for an object. -/
noncomputable def rightUnit (C : AltCatStr.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ e, e ∈ homSet C.toAltGraph o o ∧
      ∀ j, j ∈ C.carrier → ∀ f, f ∈ homSet C.toAltGraph o j →
        comp C o o j f e = f then h.choose else ∅

/-- Mizar ALTCAT_1:def 17: idm o. -/
noncomputable def idm (C : AltCatStr.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  rightUnit C o

theorem idm_spec {C : AltCatStr.{u}} (hu : isWithUnits C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) :
    idm C o ∈ homSet C.toAltGraph o o ∧
      ∀ o9, o9 ∈ C.carrier → homSet C.toAltGraph o o9 ≠ (∅ : TarskiSet.{u}) →
        ∀ a, a ∈ homSet C.toAltGraph o o9 → comp C o o o9 a (idm C o) = a := by
  obtain ⟨e, he, hunit⟩ := hu.2 o ho
  have hex : ∃ e, e ∈ homSet C.toAltGraph o o ∧
      ∀ j, j ∈ C.carrier → ∀ f, f ∈ homSet C.toAltGraph o j →
        comp C o o j f e = f := ⟨e, he, hunit⟩
  have hch := hex.choose_spec
  unfold idm rightUnit
  rw [dite_eq_left hex]
  refine ⟨hch.1, ?_⟩
  intro o9 ho9 _hn a ha
  exact hch.2 o9 ho9 a ha

/-- Mizar ALTCAT_1:th 19. -/
theorem th19 {C : AltCatStr.{u}} (hu : isWithUnits C) {o : TarskiSet.{u}}
    (ho : o ∈ C.carrier) : idm C o ∈ homSet C.toAltGraph o o :=
  (idm_spec hu ho).1

/-- Unlabeled: left identity. -/
theorem idm_left {C : AltCatStr.{u}} (hu : isWithUnits C)
    {o1 o2 : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (_hn : homSet C.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}))
    {a : TarskiSet.{u}} (ha : a ∈ homSet C.toAltGraph o1 o2) :
    comp C o1 o2 o2 (idm C o2) a = a := by
  obtain ⟨d, hd, hleft⟩ := hu.1 o2 h2
  have hid : idm C o2 ∈ homSet C.toAltGraph o2 o2 := th19 hu h2
  have hnn : homSet C.toAltGraph o2 o2 ≠ (∅ : TarskiSet.{u}) := th18 hu h2
  have h1' : d = comp C o2 o2 o2 d (idm C o2) :=
    ((idm_spec hu h2).2 o2 h2 hnn d hd).symm
  have h2' : comp C o2 o2 o2 d (idm C o2) = idm C o2 := hleft o2 h2 (idm C o2) hid
  have hd_eq : d = idm C o2 := h1'.trans h2'
  rw [← hd_eq]
  exact hleft o1 h1 a ha

/-- Unlabeled: associativity of morphism composition. -/
theorem comp_assoc {C : AltCatStr.{u}} (hassoc : isAssociative C)
    (_htr : isTransitive C.toAltGraph)
    {o1 o2 o3 o4 : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier) (h4 : o4 ∈ C.carrier)
    {a b c : TarskiSet.{u}}
    (ha : a ∈ homSet C.toAltGraph o1 o2) (hb : b ∈ homSet C.toAltGraph o2 o3)
    (hc : c ∈ homSet C.toAltGraph o3 o4) :
    comp C o1 o3 o4 c (comp C o1 o2 o3 b a) = comp C o1 o2 o4 (comp C o2 o3 o4 c b) a :=
  hassoc o1 o2 o3 o4 h1 h2 h3 h4 a b c ha hb hc



/-- Mizar ALTCAT_1:def 18. -/
def isQuasiDiscrete (C : AltCatStr.{u}) : Prop :=
  ∀ i j, i ∈ C.carrier → j ∈ C.carrier →
    homSet C.toAltGraph i j ≠ (∅ : TarskiSet.{u}) → i = j

/-- Mizar ALTCAT_1:def 19. -/
def isPseudoDiscrete (C : AltCatStr.{u}) : Prop :=
  ∀ i, i ∈ C.carrier → ZFMISC_1.isTrivial (homSet C.toAltGraph i i)

/-- Unlabeled: pseudo-discrete with units means endomorphism sets are identity singletons. -/
theorem pseudoDiscrete_iff {C : AltCatStr.{u}} (hu : isWithUnits C) :
    isPseudoDiscrete C ↔
      ∀ o, o ∈ C.carrier → homSet C.toAltGraph o o = TARSKI.singleton (idm C o) := by
  constructor
  · intro hpd o ho
    apply TARSKI.extensionality
    intro j
    constructor
    · intro hj
      have hid := th19 hu ho
      have := hpd o ho j (idm C o) hj hid
      exact (TARSKI.def1 _ _).mpr this
    · intro hj
      have : j = idm C o := (TARSKI.def1 _ _).mp hj
      rw [this]
      exact th19 hu ho
  · intro h o ho
    intro a b ha hb
    rw [h o ho] at ha hb
    exact ((TARSKI.def1 _ _).mp ha).trans ((TARSKI.def1 _ _).mp hb).symm

/-- 1-element carriers are quasi-discrete. -/
theorem oneElement_quasiDiscrete {C : AltCatStr.{u}}
    (h : ∀ x y, x ∈ C.carrier → y ∈ C.carrier → x = y) : isQuasiDiscrete C :=
  fun i j hi hj _ => h i j hi hj

/-- Quasi-discrete implies transitive. -/
theorem quasiDiscrete_transitive {C : AltCatStr.{u}} (hq : isQuasiDiscrete C) :
    isTransitive C.toAltGraph := by
  intro o1 o2 o3 h1 h2 h3 hn12 hn23
  have e1 := hq o1 o2 h1 h2 hn12
  have e2 := hq o2 o3 h2 h3 hn23
  subst e1
  subst e2
  exact hn23

noncomputable def discrArrows (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product A A)
    (fun p => if XTUPLE_0.fst p = XTUPLE_0.snd p then
      TARSKI.singleton (RELAT_1.id (XTUPLE_0.fst p)) else ∅)

noncomputable def discrComp (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product3 A A A)
    (fun p => if XTUPLE_0.fst3 p = XTUPLE_0.snd3 p ∧ XTUPLE_0.snd3 p = XTUPLE_0.thd3 p then
      FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (RELAT_1.id (XTUPLE_0.fst3 p))
        (RELAT_1.id (XTUPLE_0.fst3 p)))) (RELAT_1.id (XTUPLE_0.fst3 p)) else ∅)

theorem discrArrows_apply {A i j : TarskiSet.{u}} (hi : i ∈ A) (hj : j ∈ A) :
    FUNCT_1.apply (discrArrows A) (TARSKI.pair i j) =
      if i = j then TARSKI.singleton (RELAT_1.id i) else ∅ := by
  unfold discrArrows
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hi, hj⟩)]
  simp [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem discrComp_apply {A i j k : TarskiSet.{u}} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) :
    FUNCT_1.apply (discrComp A) (XTUPLE_0.triple i j k) =
      if i = j ∧ j = k then
        FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (RELAT_1.id i) (RELAT_1.id i)))
          (RELAT_1.id i) else ∅ := by
  unfold discrComp ZFMISC_1.product3
  unfold XTUPLE_0.triple
  rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, hk⟩)]
  simp [XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]



theorem empty_functionOf_empty_dom {X Y : TarskiSet.{u}}
    (hX : X = (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (∅ : TarskiSet.{u}) X Y := by
  refine FUNCT_2.functionOf_of FUNCT_1.empty_isFunction ?_ ?_
  · apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hx
      exact (not_mem_empty _ hy).elim
    · intro hx
      rw [hX] at hx
      exact (not_mem_empty _ hx).elim
  · intro y hy
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ _).mp hy
    exact (not_mem_empty _ hp).elim

theorem discrComp_bin (A : TarskiSet.{u}) : isBinComp A (discrArrows A) (discrComp A) := by
  classical
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
  intro p hp
  obtain ⟨q, k, hq, hk, rfl⟩ :=
    (ZFMISC_1.def2 _ _ _).mp (show p ∈ ZFMISC_1.product (ZFMISC_1.product A A) A from hp)
  obtain ⟨i, j, hi, hj, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have hb2 := (brace2_spec (I := A) (G := discrArrows A) (H := discrArrows A)).2 i j k hi hj hk
  have hb1 := (brace1_spec (I := A) (G := discrArrows A)).2 i j k hi hj hk
  have hc := discrComp_apply (A := A) hi hj hk
  unfold XTUPLE_0.triple at hb1 hb2 hc
  show FUNCT_2.isFunctionOf _ _ _
  rw [hc, hb2, hb1, discrArrows_apply hi hj, discrArrows_apply hj hk, discrArrows_apply hi hk]
  by_cases hij : i = j
  · by_cases hjk : j = k
    · subst hij; subst hjk
      simp
      refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ _) ?_ ?_
      · rw [FUNCOP_1.mapsTo_dom, ZFMISC_1.th29]
      · intro y hy
        rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy with ⟨x, hx, hxy⟩
        rw [FUNCOP_1.mapsTo_dom] at hx
        rw [FUNCOP_1.th7 hx] at hxy
        rw [hxy]
        exact (TARSKI.def1 _ _).mpr rfl
    · simp [hij, hjk]
      apply empty_functionOf_empty_dom
      exact (ZFMISC_1.th90).mpr (Or.inl rfl)
  · simp [hij]
    apply empty_functionOf_empty_dom
    by_cases hjk : j = k
    · subst hjk
      simp
      exact (ZFMISC_1.th90).mpr (Or.inr rfl)
    · simp [hjk]
      exact (ZFMISC_1.th90).mpr (Or.inl rfl)

noncomputable def DiscrCat (A : TarskiSet.{u}) : AltCatStr.{u} where
  carrier := A
  Arrows := discrArrows A
  arrows_mss := PBOOLE.msLambda_isManySortedSet _ _
  Comp := discrComp A
  comp_bin := discrComp_bin A



theorem DiscrCat_hom {A i j : TarskiSet.{u}} (hi : i ∈ A) (hj : j ∈ A) :
    homSet (DiscrCat A).toAltGraph i j =
      if i = j then TARSKI.singleton (RELAT_1.id i) else ∅ :=
  discrArrows_apply hi hj

theorem DiscrCat_compAt {A i j k : TarskiSet.{u}} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) :
    compAt (DiscrCat A) i j k =
      if i = j ∧ j = k then
        FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (RELAT_1.id i) (RELAT_1.id i)))
          (RELAT_1.id i) else ∅ :=
  discrComp_apply hi hj hk

theorem DiscrCat_quasiDiscrete (A : TarskiSet.{u}) : isQuasiDiscrete (DiscrCat A) := by
  classical
  intro i j hi hj hn
  by_cases hij : i = j
  · exact hij
  · have hi' : i ∈ A := hi
    have hj' : j ∈ A := hj
    rw [DiscrCat_hom hi' hj', ite_eq_right hij] at hn
    exact (hn rfl).elim

theorem DiscrCat_diag {A i : TarskiSet.{u}} (hi : i ∈ A) :
    homSet (DiscrCat A).toAltGraph i i = TARSKI.singleton (RELAT_1.id i) := by
  rw [DiscrCat_hom hi hi, ite_eq_left rfl]

/-- Mizar ALTCAT_1:th 24. -/
theorem th24 {A : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u}))
    {o1 o2 o3 : TarskiSet.{u}}
    (h1 : o1 ∈ (DiscrCat A).carrier) (h2 : o2 ∈ (DiscrCat A).carrier)
    (h3 : o3 ∈ (DiscrCat A).carrier)
    (hne : o1 ≠ o2 ∨ o2 ≠ o3) :
    compAt (DiscrCat A) o1 o2 o3 = (∅ : TarskiSet.{u}) := by
  classical
  have h1' : o1 ∈ A := h1
  have h2' : o2 ∈ A := h2
  have h3' : o3 ∈ A := h3
  rw [DiscrCat_compAt h1' h2' h3']
  have : ¬ (o1 = o2 ∧ o2 = o3) := by
    intro h
    rcases hne with h' | h'
    · exact h' h.1
    · exact h' h.2
  rw [ite_eq_right this]

/-- Mizar ALTCAT_1:th 25. -/
theorem th25 {A : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u}))
    {o : TarskiSet.{u}} (ho : o ∈ (DiscrCat A).carrier) :
    compAt (DiscrCat A) o o o =
      FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair (RELAT_1.id o) (RELAT_1.id o)))
        (RELAT_1.id o) := by
  classical
  have ho' : o ∈ A := ho
  rw [DiscrCat_compAt ho' ho' ho', ite_eq_left ⟨rfl, rfl⟩]



theorem singleton_trivial (x : TarskiSet.{u}) : ZFMISC_1.isTrivial (TARSKI.singleton x) := by
  intro a b ha hb
  exact ((TARSKI.def1 _ _).mp ha).trans ((TARSKI.def1 _ _).mp hb).symm

theorem DiscrCat_pseudoDiscrete (A : TarskiSet.{u}) : isPseudoDiscrete (DiscrCat A) := by
  intro i hi
  rw [DiscrCat_diag (show i ∈ A from hi)]
  exact singleton_trivial _

theorem mapsTo_apply_pair {x y : TarskiSet.{u}} :
    FUNCT_1.apply
      (FUNCOP_1.mapsTo (TARSKI.singleton (TARSKI.pair x y)) x) (TARSKI.pair x y) = x :=
  FUNCOP_1.th7 ((TARSKI.def1 _ _).mpr rfl)

theorem DiscrCat_withUnits (A : TarskiSet.{u}) : isWithUnits (DiscrCat A) := by
  classical
  constructor
  · intro j hj
    have hj' : j ∈ A := hj
    refine ⟨RELAT_1.id j, ?_, ?_⟩
    · change RELAT_1.id j ∈ homSet (DiscrCat A).toAltGraph j j
      rw [DiscrCat_diag hj']
      exact (TARSKI.def1 _ _).mpr rfl
    · intro i hi f hf
      have hi' : i ∈ A := hi
      have hf' : f ∈ homSet (DiscrCat A).toAltGraph i j := hf
      have hij : i = j := DiscrCat_quasiDiscrete A i j hi' hj' (mem_nonempty hf')
      rw [hij] at hf' ⊢
      rw [DiscrCat_diag hj'] at hf'
      have hf'' : f = RELAT_1.id j := (TARSKI.def1 _ _).mp hf'
      change FUNCT_1.apply (compAt (DiscrCat A) j j j) (TARSKI.pair (RELAT_1.id j) f) = f
      rw [th25 (A := A) (by
        intro h; rw [h] at hj'; exact not_mem_empty _ hj') hj, hf'']
      subst hf''
      exact mapsTo_apply_pair
  · intro i hi
    have hi' : i ∈ A := hi
    refine ⟨RELAT_1.id i, ?_, ?_⟩
    · change RELAT_1.id i ∈ homSet (DiscrCat A).toAltGraph i i
      rw [DiscrCat_diag hi']
      exact (TARSKI.def1 _ _).mpr rfl
    · intro j hj f hf
      have hj' : j ∈ A := hj
      have hf' : f ∈ homSet (DiscrCat A).toAltGraph i j := hf
      have hij : i = j := DiscrCat_quasiDiscrete A i j hi' hj' (mem_nonempty hf')
      rw [hij] at hf' ⊢
      rw [DiscrCat_diag hj'] at hf'
      have hf'' : f = RELAT_1.id j := (TARSKI.def1 _ _).mp hf'
      change FUNCT_1.apply (compAt (DiscrCat A) j j j) (TARSKI.pair f (RELAT_1.id j)) = f
      rw [th25 (A := A) (by
        intro h; rw [h] at hj'; exact not_mem_empty _ hj') hj, hf'']
      exact mapsTo_apply_pair

theorem DiscrCat_associative (A : TarskiSet.{u}) : isAssociative (DiscrCat A) := by
  classical
  intro i j k l hi hj hk hl f g h hf hg hh
  have hi' : i ∈ A := hi
  have hj' : j ∈ A := hj
  have hk' : k ∈ A := hk
  have hl' : l ∈ A := hl
  have hf' : f ∈ homSet (DiscrCat A).toAltGraph i j := hf
  have hg' : g ∈ homSet (DiscrCat A).toAltGraph j k := hg
  have hh' : h ∈ homSet (DiscrCat A).toAltGraph k l := hh
  have hij := DiscrCat_quasiDiscrete A i j hi' hj' (mem_nonempty hf')
  have hjk := DiscrCat_quasiDiscrete A j k hj' hk' (mem_nonempty hg')
  have hkl := DiscrCat_quasiDiscrete A k l hk' hl' (mem_nonempty hh')
  subst hij; subst hjk; subst hkl
  rw [DiscrCat_diag hi'] at hf' hg' hh'
  have hf'' : f = RELAT_1.id i := (TARSKI.def1 _ _).mp hf'
  have hg'' : g = RELAT_1.id i := (TARSKI.def1 _ _).mp hg'
  have hh'' : h = RELAT_1.id i := (TARSKI.def1 _ _).mp hh'
  subst hf''; subst hg''; subst hh''
  have hA : A ≠ (∅ : TarskiSet.{u}) := fun h => by rw [h] at hi'; exact not_mem_empty _ hi'
  change FUNCT_1.apply (compAt (DiscrCat A) i i i)
      (TARSKI.pair (RELAT_1.id i)
        (FUNCT_1.apply (compAt (DiscrCat A) i i i) (TARSKI.pair (RELAT_1.id i) (RELAT_1.id i)))) =
    FUNCT_1.apply (compAt (DiscrCat A) i i i)
      (TARSKI.pair
        (FUNCT_1.apply (compAt (DiscrCat A) i i i) (TARSKI.pair (RELAT_1.id i) (RELAT_1.id i)))
        (RELAT_1.id i))
  rw [th25 hA hi, mapsTo_apply_pair]

theorem th23 :
    isPseudoDiscrete (EnsCat CARD_1.num1.{u}) ∧
      ∀ x y, x ∈ (EnsCat CARD_1.num1.{u}).carrier → y ∈ (EnsCat CARD_1.num1.{u}).carrier → x = y := by
  have hcar : (EnsCat CARD_1.num1.{u}).carrier = TARSKI.singleton CARD_1.num0.{u} := CARD_1.th49.{u}
  constructor
  · intro i hi
    have hi' : i ∈ TARSKI.singleton CARD_1.num0.{u} := Eq.subst (motive := fun s => i ∈ s) hcar hi
    have hi0 : i = CARD_1.num0.{u} := (TARSKI.def1 _ _).mp hi'
    subst hi0
    have hh := EnsCat_hom (A := CARD_1.num1.{u}) hi hi
    rw [hh]
    change ZFMISC_1.isTrivial (FUNCT_2.Funcs CARD_1.num0.{u} CARD_1.num0.{u})
    have h0 : CARD_1.num0.{u} = (∅ : TarskiSet.{u}) := rfl
    rw [h0, th2]
    exact singleton_trivial _
  · intro x y hx hy
    have hx' : x ∈ TARSKI.singleton CARD_1.num0.{u} := Eq.subst (motive := fun s => x ∈ s) hcar hx
    have hy' : y ∈ TARSKI.singleton CARD_1.num0.{u} := Eq.subst (motive := fun s => y ∈ s) hcar hy
    exact ((TARSKI.def1 _ _).mp hx').trans ((TARSKI.def1 _ _).mp hy').symm



theorem DiscrCat_pseudoFunctional (A : TarskiSet.{u}) : isPseudoFunctional (DiscrCat A) := by
  classical
  intro o1 o2 o3 h1 h2 h3
  have h1' : o1 ∈ A := h1
  have h2' : o2 ∈ A := h2
  have h3' : o3 ∈ A := h3
  by_cases heq : o1 = o2 ∧ o2 = o3
  · obtain ⟨rfl, rfl⟩ := heq
    have hA : A ≠ (∅ : TarskiSet.{u}) := fun h => by rw [h] at h1'; exact not_mem_empty _ h1'
    rw [th25 hA h1]
    have hdiag := DiscrCat_diag h1'
    have hsub : TARSKI.singleton (RELAT_1.id o1) ⊆ FUNCT_2.Funcs o1 o1 := by
      intro z hz
      rw [(TARSKI.def1 _ _).mp hz]
      exact th1 o1
    have h14 := th14 (funcs_functional o1 o1) (funcs_functional o1 o1) hsub hsub
    rw [← th13 o1, h14]
    congr 1
    rw [hdiag]
  · have hne : o1 ≠ o2 ∨ o2 ≠ o3 := by
      by_cases h12 : o1 = o2
      · exact Or.inr (fun h23 => heq ⟨h12, h23⟩)
      · exact Or.inl h12
    have hA : A ≠ (∅ : TarskiSet.{u}) := fun h => by rw [h] at h1'; exact not_mem_empty _ h1'
    rw [th24 hA h1 h2 h3 hne]
    symm
    apply RELAT_1.th41 (RELAT_1.restrict_isRelation _ _)
    left
    have hp0 : ZFMISC_1.product (homSet (DiscrCat A).toAltGraph o2 o3)
        (homSet (DiscrCat A).toAltGraph o1 o2) = (∅ : TarskiSet.{u}) := by
      rcases hne with h | h
      · rw [DiscrCat_hom h1' h2', ite_eq_right h]
        exact (ZFMISC_1.th90).mpr (Or.inr rfl)
      · rw [DiscrCat_hom h2' h3', ite_eq_right h]
        exact (ZFMISC_1.th90).mpr (Or.inl rfl)
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      exact hp0 ▸ RELAT_1.th58 _ hx
    · intro hx
      exact (not_mem_empty _ hx).elim

end ALTCAT_1
