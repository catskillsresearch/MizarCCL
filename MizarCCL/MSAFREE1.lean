module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.CARD_3
public import MizarCCL.PROB_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.LANG1
public import MizarCCL.DTCONSTR
public import MizarCCL.MCART_1
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE

/-
Copyright (c) 1994-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# MSAFREE1: A Scheme for Extensions of Homomorphisms of Manysorted Algebras

Lean 4 translation of Mizar article `MSAFREE1` (by Andrzej Trybulec, 1994).
Covers:
- `th1`–`th5` (including the unlabeled MSAFREE:5 corollary as `th3`)
- `sch_DTConstrUniq` (`sch1`), `sch_FreeSortUniq` (`sch2`), `sch_ExtFreeGen` (`sch3`)
- `Flatten` (Def1), `isDisjointValuedAlg` (Def2), `SingleAlg` (Def3)
- `lm1` and cluster registrations (`FreeSort` and `FreeMSA` are `disjoint_valued`,
  `SingleAlg` is `non-empty disjoint_valued`, `Args`/`Result` non-empty)
-/

@[expose] public section

namespace MSAFREE1

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_binter_iff {x A B : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_singleton_iff {x a : TarskiSet.{u}} : x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem pair_inj {a b c d : TarskiSet.{u}}
    (h : TARSKI.pair a b = TARSKI.pair c d) : a = c ∧ b = d :=
  ⟨by rw [← (MCART_1.th7 a b).1, h, (MCART_1.th7 c d).1],
   by rw [← (MCART_1.th7 a b).2, h, (MCART_1.th7 c d).2]⟩

private theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ A :=
  Classical.byContradiction fun hno =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ hno, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem mkFunc_spec (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (MSAFREE.mkFunc I F) ∧ RELAT_1.dom (MSAFREE.mkFunc I F) = I ∧
    ∀ i, i ∈ I → FUNCT_1.apply (MSAFREE.mkFunc I F) i = F i :=
  Classical.choose_spec (MSAFREE.mkFunc_exists I F)

private theorem mem_Union_iff {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ CARD_3.Union f ↔ ∃ i, i ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f i := by
  unfold CARD_3.Union
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Y, hyY, hYrng⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hf.2).mp hYrng
    exact ⟨i, hi, hyY⟩
  · rintro ⟨i, hi, hy⟩
    exact ⟨FUNCT_1.apply f i, hy, (FUNCT_1.def3 hf.2).mpr ⟨i, hi, rfl⟩⟩

private theorem apply_outside_dom {f x : TarskiSet.{u}} (hx : x ∉ RELAT_1.dom f) :
    FUNCT_1.apply f x = (∅ : TarskiSet.{u}) :=
  (FUNCT_1.def2 (f := f) (x := x)).2 hx

private theorem misses_empty_left (A : TarskiSet.{u}) : XBOOLE_0.misses (∅ : TarskiSet.{u}) A := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx; exact absurd (mem_binter_iff.mp hx).1 (not_mem_empty x)
  · intro hx; exact absurd hx (not_mem_empty x)

private theorem misses_empty_right (A : TarskiSet.{u}) : XBOOLE_0.misses A (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx; exact absurd (mem_binter_iff.mp hx).2 (not_mem_empty x)
  · intro hx; exact absurd hx (not_mem_empty x)

private theorem Union_nonEmpty_of_nonEmptyMS {I D : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hDms : PBOOLE.isManySortedSet I D)
    (hDne : MSAFREE.isNonEmptyMS D) :
    CARD_3.Union D ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨i, hi⟩ := nonempty_exists hIne
  have hDiNe : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := fun he =>
    hDne (he ▸ (FUNCT_1.def3 hDms.1.2).mpr ⟨i, hDms.2.symm ▸ hi, rfl⟩)
  obtain ⟨y, hy⟩ := nonempty_exists hDiNe
  intro hU
  exact not_mem_empty y (hU ▸ (mem_Union_iff hDms.1).mpr ⟨i, hDms.2.symm ▸ hi, hy⟩)

/-! ## Section 1: Product Range, DTConstrUniq, and REL(X) Properties (Th1–Th3, Sch1) -/

/-- MSAFREE1:1 (Th1): If `g ∈ product f`, then `rng g ⊆ Union f`. -/
theorem th1 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hgp : g ∈ CARD_3.product f) :
    RELAT_1.rng g ⊆ CARD_3.Union f := by
  obtain ⟨g', _, hgg', hdom, hval⟩ := (CARD_3.def5 hf g).mp hgp
  subst hgg'
  intro y hy
  obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
  have hxf : x ∈ RELAT_1.dom f := hdom ▸ hxd
  exact (mem_Union_iff hf).mpr ⟨x, hxf, hval x hxf⟩

/-- MSAFREE1:sch 1 (DTConstrUniq): Uniqueness of functions defined structurally on `TS(DT)`. -/
theorem sch_DTConstrUniq {DT : LANG1.DTConstrStr.{u}}
    (hDTne : DT.carrier ≠ (∅ : TarskiSet.{u}))
    {D : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u}))
    (G : TarskiSet.{u} → TarskiSet.{u})
    (H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 (DTCONSTR.TS DT) D)
    (hf2 : FUNCT_2.isFunctionOf f2 (DTCONSTR.TS DT) D)
    (hA1 : ∀ t, t ∈ LANG1.Terminals DT →
      FUNCT_1.apply f1 (TREES_4.rootTree t) = G t)
    (hA2 : ∀ nt ts, nt ∈ DT.carrier → ts ∈ FINSEQ_1.finSeqs (DTCONSTR.TS DT) →
      LANG1.symDerives DT nt (TREES_3.roots ts) →
      ∀ x, x ∈ FINSEQ_1.finSeqs D → x = RELAT_1.comp ts f1 →
        FUNCT_1.apply f1 (TREES_4.joinDTree nt ts) = H nt ts x)
    (hA3 : ∀ t, t ∈ LANG1.Terminals DT →
      FUNCT_1.apply f2 (TREES_4.rootTree t) = G t)
    (hA4 : ∀ nt ts, nt ∈ DT.carrier → ts ∈ FINSEQ_1.finSeqs (DTCONSTR.TS DT) →
      LANG1.symDerives DT nt (TREES_3.roots ts) →
      ∀ x, x ∈ FINSEQ_1.finSeqs D → x = RELAT_1.comp ts f2 →
        FUNCT_1.apply f2 (TREES_4.joinDTree nt ts) = H nt ts x) :
    f1 = f2 := by
  have hf1fun := FUNCT_2.functionOf_isFunction hf1
  have hf2fun := FUNCT_2.functionOf_isFunction hf2
  have hdom1 := FUNCT_2.functionOf_dom_eq hf1 hDne
  have hdom2 := FUNCT_2.functionOf_dom_eq hf2 hDne
  have hind : ∀ t, t ∈ DTCONSTR.TS DT → FUNCT_1.apply f1 t = FUNCT_1.apply f2 t :=
    DTCONSTR.sch_DTConstrInd hDTne (fun t => FUNCT_1.apply f1 t = FUNCT_1.apply f2 t)
      (fun s hs => (hA1 s hs).trans (hA3 s hs).symm)
      (fun nt ts hnt hts hder hih => by
        have htsMem : ts ∈ FINSEQ_1.finSeqs (DTCONSTR.TS DT) := (FINSEQ_1.def11 _ _).mpr hts
        have htsFun := hts.1.1
        have hcomp1Fun : FUNCT_1.isFunction (RELAT_1.comp ts f1) := FUNCT_1.comp_isFunction htsFun hf1fun
        have hcomp2Fun : FUNCT_1.isFunction (RELAT_1.comp ts f2) := FUNCT_1.comp_isFunction htsFun hf2fun
        have hdomComp1 : RELAT_1.dom (RELAT_1.comp ts f1) = RELAT_1.dom ts := by
          apply TARSKI.extensionality; intro k
          rw [FUNCT_1.th11 htsFun.2, hdom1]
          exact ⟨fun h => h.1, fun hk => ⟨hk, hts.2 _ ((FUNCT_1.def3 htsFun.2).mpr ⟨k, hk, rfl⟩)⟩⟩
        have hdomComp2 : RELAT_1.dom (RELAT_1.comp ts f2) = RELAT_1.dom ts := by
          apply TARSKI.extensionality; intro k
          rw [FUNCT_1.th11 htsFun.2, hdom2]
          exact ⟨fun h => h.1, fun hk => ⟨hk, hts.2 _ ((FUNCT_1.def3 htsFun.2).mpr ⟨k, hk, rfl⟩)⟩⟩
        have hcompEq : RELAT_1.comp ts f1 = RELAT_1.comp ts f2 := by
          refine FUNCT_1.th2 hcomp1Fun hcomp2Fun (hdomComp1.trans hdomComp2.symm) fun k hk => ?_
          have hkts : k ∈ RELAT_1.dom ts := hdomComp1 ▸ hk
          rw [FUNCT_1.th12 htsFun.2 hf1fun.2 (hdomComp1.symm ▸ hkts),
              FUNCT_1.th12 htsFun.2 hf2fun.2 (hdomComp2.symm ▸ hkts)]
          exact hih _ ((FUNCT_1.def3 htsFun.2).mpr ⟨k, hkts, rfl⟩)
        have hcomp1FS : FINSEQ_1.isFinSequence (RELAT_1.comp ts f1) := by
          refine ⟨hcomp1Fun, FINSEQ_1.len ts, FINSEQ_1.len_isNatural hts.1, ?_⟩
          exact hdomComp1.trans (FINSEQ_1.def3 hts.1).symm
        have hcomp1Mem : RELAT_1.comp ts f1 ∈ FINSEQ_1.finSeqs D := by
          refine (FINSEQ_1.def11 _ _).mpr ⟨hcomp1FS, fun y hy => ?_⟩
          obtain ⟨k, hkc, rfl⟩ := (FUNCT_1.def3 hcomp1Fun.2).mp hy
          have hkts : k ∈ RELAT_1.dom ts := hdomComp1 ▸ hkc
          rw [FUNCT_1.th12 htsFun.2 hf1fun.2 hkc]
          exact FUNCT_2.th5 hf1 hDne (hts.2 _ ((FUNCT_1.def3 htsFun.2).mpr ⟨k, hkts, rfl⟩))
        rw [hA2 nt ts hnt htsMem hder _ hcomp1Mem rfl,
            hA4 nt ts hnt htsMem hder _ hcomp1Mem hcompEq])
  exact FUNCT_1.th2 hf1fun hf2fun (hdom1.trans hdom2.symm) fun x hx => hind x (hdom1 ▸ hx)

/-- MSAFREE1:2 (Th2): If `[o, b] ∈ REL(X)`, then `o ∈ [:S.carrier', {S.carrier}:]` and
`b ∈ ([:S.carrier', {S.carrier}:] ∪ Union coprod X)*`. -/
theorem th2 {S : MSUALG_1.ManySortedSign.{u}} {X o b : TarskiSet.{u}}
    (h : TARSKI.pair o b ∈ MSAFREE.REL S X) :
    o ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ∧
      b ∈ FINSEQ_1.finSeqs (MSAFREE.dtConCarrier S X) := by
  have h1 := ((AXIOMS.sep_iff _ _ _).mp h).1
  have h2 := ((AXIOMS.sep_iff _ _ _).mp h).2
  obtain ⟨_, b', _, hb', heq⟩ := (ZFMISC_1.def2 _ _ _).mp h1
  have ⟨_, hbb'⟩ := pair_inj heq
  subst hbb'
  obtain ⟨a, b'', heq2, ha', _⟩ := h2
  have ⟨hoa, _⟩ := pair_inj heq2
  subst hoa
  exact ⟨ha', hb'⟩

/-- MSAFREE1:3 (unlabeled theorem, MSAFREE:5): Characterization of `[[o, S.carrier], b] ∈ REL(X)`. -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}} {X o b : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (_hb : FINSEQ_1.isFinSequence b)
    (hrel : TARSKI.pair (TARSKI.pair o S.carrier) b ∈ MSAFREE.REL S X) :
    FINSEQ_1.len b = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∧
      ∀ x, x ∈ RELAT_1.dom b →
        (FUNCT_1.apply b x ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) →
          ∀ o1, o1 ∈ S.carrier' → TARSKI.pair o1 S.carrier = FUNCT_1.apply b x →
            MSUALG_1.theResultSortOf S o1 = FUNCT_1.apply (MSUALG_1.theArityOf S o) x) ∧
        (FUNCT_1.apply b x ∈ CARD_3.Union (MSAFREE.coprod S.carrier X) →
          FUNCT_1.apply b x ∈ MSAFREE.coprodAt (FUNCT_1.apply (MSUALG_1.theArityOf S o) x) X) :=
  (MSAFREE.th5 ho (th2 hrel).2).mp hrel

/-! ## Section 2: Registrations and Flatten (Def1, Th4) -/

/-- Registration: `rng M` is non-empty for a many-sorted set over a non-empty index set. -/
theorem rng_nonEmpty_of_manySortedSet {I M : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hM : PBOOLE.isManySortedSet I M) :
    RELAT_1.rng M ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨i, hi⟩ := nonempty_exists hIne
  intro h
  exact not_mem_empty (FUNCT_1.apply M i)
    (h ▸ (FUNCT_1.def3 hM.1.2).mpr ⟨i, hM.2.symm ▸ hi, rfl⟩)

/-- Registration: an empty-yielding many-sorted set is `disjoint_valued`. -/
theorem emptyYielding_isDisjointValued {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hEY : ∀ i, i ∈ I → FUNCT_1.apply M i = (∅ : TarskiSet.{u})) :
    PROB_2.isDisjointValued M := by
  intro x _ _
  by_cases hx : x ∈ I
  · rw [hEY x hx]; exact misses_empty_left _
  · rw [apply_outside_dom (hM.2.symm ▸ hx)]; exact misses_empty_left _

/-- Existence registration: there exists a `disjoint_valued` many-sorted set of `I`. -/
theorem exists_disjointValued_manySortedSet (I : TarskiSet.{u}) :
    ∃ M : TarskiSet.{u}, PBOOLE.isManySortedSet I M ∧ PROB_2.isDisjointValued M := by
  let M := FUNCOP_1.mapsTo I (∅ : TarskiSet.{u})
  have hM : PBOOLE.isManySortedSet I M :=
    ⟨FUNCOP_1.mapsTo_isFunction I ∅, (FUNCOP_1.th13 I ∅).1⟩
  exact ⟨M, hM, emptyYielding_isDisjointValued hM fun i hi => FUNCOP_1.th7 hi⟩

/-- Helper: unique index `i ∈ I` with `x ∈ X.i` for a `disjoint_valued` family `X`. -/
private theorem disjointValued_unique_index {X i j x : TarskiSet.{u}}
    (hXdisj : PROB_2.isDisjointValued X)
    (hxi : x ∈ FUNCT_1.apply X i) (hxj : x ∈ FUNCT_1.apply X j) :
    i = j :=
  Classical.byContradiction fun hne =>
    not_mem_empty x ((hXdisj i j hne) ▸ mem_binter_iff.mpr ⟨hxi, hxj⟩)

/-- MSAFREE1:def 1 (Def1): `Flatten F : Function of Union X, Union D` combining the
components of a many-sorted function `F : X → D` over a `disjoint_valued` family `X`. -/
noncomputable def Flatten (I X F : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  MSAFREE.mkFunc (CARD_3.Union X) (fun x =>
    if h : ∃ i, i ∈ I ∧ x ∈ FUNCT_1.apply X i then
      FUNCT_1.apply (FUNCT_1.apply F (Classical.choose h)) x
    else (∅ : TarskiSet.{u}))

theorem Flatten_apply {I X F i x : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet I X) (hXdisj : PROB_2.isDisjointValued X)
    (hi : i ∈ I) (hx : x ∈ FUNCT_1.apply X i) :
    FUNCT_1.apply (Flatten I X F) x = FUNCT_1.apply (FUNCT_1.apply F i) x := by
  have hxU : x ∈ CARD_3.Union X := (mem_Union_iff hXms.1).mpr ⟨i, hXms.2.symm ▸ hi, hx⟩
  unfold Flatten
  rw [(mkFunc_spec _ _).2.2 x hxU]
  have hex : ∃ j, j ∈ I ∧ x ∈ FUNCT_1.apply X j := ⟨i, hi, hx⟩
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = i := disjointValued_unique_index hXdisj hspec.2 hx
  rw [heq]

theorem Flatten_isFunctionOf {I X D F : TarskiSet.{u}}
    (_hIne : I ≠ (∅ : TarskiSet.{u}))
    (hXms : PBOOLE.isManySortedSet I X) (hXdisj : PROB_2.isDisjointValued X)
    (hDms : PBOOLE.isManySortedSet I D) (hDne : MSAFREE.isNonEmptyMS D)
    (hF : PBOOLE.isManySortedFunctionOf I X D F) :
    FUNCT_2.isFunctionOf (Flatten I X F) (CARD_3.Union X) (CARD_3.Union D) := by
  have hspec := mkFunc_spec (CARD_3.Union X) (fun x =>
    open Classical in
    if h : ∃ i, i ∈ I ∧ x ∈ FUNCT_1.apply X i then
      FUNCT_1.apply (FUNCT_1.apply F (Classical.choose h)) x
    else (∅ : TarskiSet.{u}))
  have hFun : FUNCT_1.isFunction (Flatten I X F) := hspec.1
  have hDom : RELAT_1.dom (Flatten I X F) = CARD_3.Union X := hspec.2.1
  refine FUNCT_2.functionOf_of hFun hDom fun y hy => ?_
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hFun.2).mp hy
  rw [hDom] at hxdom
  obtain ⟨i, hiDom, hxi⟩ := (mem_Union_iff hXms.1).mp hxdom
  have hi : i ∈ I := hXms.2 ▸ hiDom
  rw [Flatten_apply hXms hXdisj hi hxi]
  have hDiNe : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := fun he =>
    hDne (he ▸ (FUNCT_1.def3 hDms.1.2).mpr ⟨i, hDms.2.symm ▸ hi, rfl⟩)
  have hmem : FUNCT_1.apply (FUNCT_1.apply F i) x ∈ FUNCT_1.apply D i :=
    FUNCT_2.th5 (hF.2 i hi) hDiNe hxi
  exact (mem_Union_iff hDms.1).mpr ⟨i, hDms.2.symm ▸ hi, hmem⟩

/-- Uniqueness part of MSAFREE1:def 1. -/
theorem Flatten_uniq {I X D F f : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hXms : PBOOLE.isManySortedSet I X) (hXdisj : PROB_2.isDisjointValued X)
    (hDms : PBOOLE.isManySortedSet I D) (hDne : MSAFREE.isNonEmptyMS D)
    (hF : PBOOLE.isManySortedFunctionOf I X D F)
    (hf : FUNCT_2.isFunctionOf f (CARD_3.Union X) (CARD_3.Union D))
    (hprop : ∀ i, i ∈ I → ∀ x, x ∈ FUNCT_1.apply X i →
      FUNCT_1.apply f x = FUNCT_1.apply (FUNCT_1.apply F i) x) :
    f = Flatten I X F := by
  have hUDne := Union_nonEmpty_of_nonEmptyMS hIne hDms hDne
  have hFl := Flatten_isFunctionOf hIne hXms hXdisj hDms hDne hF
  refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hf) (FUNCT_2.functionOf_isFunction hFl)
    ((FUNCT_2.functionOf_dom_eq hf hUDne).trans (FUNCT_2.functionOf_dom_eq hFl hUDne).symm)
    fun x hx => ?_
  have hxU : x ∈ CARD_3.Union X := FUNCT_2.functionOf_dom_eq hf hUDne ▸ hx
  obtain ⟨i, hiDom, hxi⟩ := (mem_Union_iff hXms.1).mp hxU
  have hi : i ∈ I := hXms.2 ▸ hiDom
  rw [hprop i hi x hxi, Flatten_apply hXms hXdisj hi hxi]

/-- MSAFREE1:4 (Th4): `Flatten` is injective on many-sorted functions `X → D`. -/
theorem th4 {I X D F1 F2 : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet I X) (hXdisj : PROB_2.isDisjointValued X)
    (hDms : PBOOLE.isManySortedSet I D) (hDne : MSAFREE.isNonEmptyMS D)
    (hF1 : PBOOLE.isManySortedFunctionOf I X D F1)
    (hF2 : PBOOLE.isManySortedFunctionOf I X D F2)
    (heq : Flatten I X F1 = Flatten I X F2) :
    F1 = F2 := by
  refine FUNCT_1.th2 hF1.1.1 hF2.1.1 (hF1.1.2.trans hF2.1.2.symm) fun i hiDom => ?_
  have hi : i ∈ I := hF1.1.2 ▸ hiDom
  have hDiNe : FUNCT_1.apply D i ≠ (∅ : TarskiSet.{u}) := fun he =>
    hDne (he ▸ (FUNCT_1.def3 hDms.1.2).mpr ⟨i, hDms.2.symm ▸ hi, rfl⟩)
  have hf1i := hF1.2 i hi
  have hf2i := hF2.2 i hi
  refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hf1i) (FUNCT_2.functionOf_isFunction hf2i)
    ((FUNCT_2.functionOf_dom_eq hf1i hDiNe).trans (FUNCT_2.functionOf_dom_eq hf2i hDiNe).symm)
    fun x hx => ?_
  have hxi : x ∈ FUNCT_1.apply X i := FUNCT_2.functionOf_dom_eq hf1i hDiNe ▸ hx
  rw [← Flatten_apply hXms hXdisj hi hxi, heq, Flatten_apply hXms hXdisj hi hxi]

/-! ## Section 3: Disjoint-Valued MSAlgebras, SingleAlg, and Th5 (Def2–Def3, Lm1, Th5) -/

/-- MSAFREE1:def 2 (Def2): `A is disjoint_valued` means `the Sorts of A is disjoint_valued`. -/
def isDisjointValuedAlg {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) : Prop :=
  PROB_2.isDisjointValued A.Sorts

/-- MSAFREE1:def 3 (Def3): `SingleAlg S`, the strict MSAlgebra over `S` with `Sorts.i = {i}`. -/
noncomputable def SingleAlg (S : MSUALG_1.ManySortedSign.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : MSUALG_1.MSAlgebra S := by
  let Sorts := MSAFREE.mkFunc S.carrier (fun i => TARSKI.singleton i)
  have hSorts_ms : PBOOLE.isManySortedSet S.carrier Sorts :=
    ⟨(Classical.choose_spec (MSAFREE.mkFunc_exists _ _)).1,
     (Classical.choose_spec (MSAFREE.mkFunc_exists _ _)).2.1⟩
  let D := RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier Sorts)
  let R := RELAT_1.comp S.ResultSort Sorts
  let Charact := PBOOLE.msLambda S.carrier' (fun o =>
    FUNCOP_1.mapsTo (FUNCT_1.apply D o) (MSUALG_1.theResultSortOf S o))
  have hCharact_msf : PBOOLE.isManySortedFunctionOf S.carrier' D R Charact := by
    have hms := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o =>
      FUNCOP_1.mapsTo (FUNCT_1.apply D o) (MSUALG_1.theResultSortOf S o))
    refine ⟨hms, fun o ho => ?_⟩
    rw [PBOOLE.msLambda_apply _ ho]
    have hRo : FUNCT_1.apply R o = TARSKI.singleton (MSUALG_1.theResultSortOf S o) := by
      have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
      have hdomR := (MSUALG_1.comp_isManySortedSet hSne S.resultSort_fn hSorts_ms).2
      rw [FUNCT_1.th12 hrfun.2 hSorts_ms.1.2 (hdomR.symm ▸ ho)]
      exact (Classical.choose_spec (MSAFREE.mkFunc_exists _ _)).2.2 _ (MSUALG_1.theResultSortOf_mem hSne ho)
    rw [hRo]
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ _) (FUNCOP_1.th13 _ _).1 fun y hy => ?_
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy
    rw [(FUNCOP_1.th13 _ _).1] at hxdom
    rw [FUNCOP_1.th7 hxdom]
    exact (TARSKI.def1 _ _).mpr rfl
  exact ⟨⟨Sorts, hSorts_ms⟩, Charact, hCharact_msf⟩

theorem SingleAlg_sorts_apply {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {i : TarskiSet.{u}} (hi : i ∈ S.carrier) :
    FUNCT_1.apply (SingleAlg S hSne).Sorts i = TARSKI.singleton i :=
  (mkFunc_spec _ _).2.2 i hi

/-- MSAFREE1:Lm1: `SingleAlg S` is `non-empty` and `disjoint_valued`. -/
theorem lm1 (S : MSUALG_1.ManySortedSign.{u}) (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    MSUALG_1.isNonEmpty (SingleAlg S hSne).toManySorted ∧ isDisjointValuedAlg (SingleAlg S hSne) := by
  constructor
  · intro he
    obtain ⟨i, hiDom, hiEq⟩ := (FUNCT_1.def3 (SingleAlg S hSne).sorts_ms.1.2).mp he
    have hi : i ∈ S.carrier := (SingleAlg S hSne).sorts_ms.2 ▸ hiDom
    rw [SingleAlg_sorts_apply hSne hi] at hiEq
    exact not_mem_empty i (hiEq ▸ mem_singleton_iff.mpr rfl)
  · intro x y hne
    by_cases hx : x ∈ S.carrier
    · by_cases hy : y ∈ S.carrier
      · rw [SingleAlg_sorts_apply hSne hx, SingleAlg_sorts_apply hSne hy]
        apply TARSKI.extensionality; intro z
        constructor
        · intro hz
          have ⟨h1, h2⟩ := mem_binter_iff.mp hz
          exact absurd ((mem_singleton_iff.mp h1).symm.trans (mem_singleton_iff.mp h2)) hne
        · intro hz; exact absurd hz (not_mem_empty z)
      · rw [apply_outside_dom (x := y) ((SingleAlg S hSne).sorts_ms.2.symm ▸ hy)]
        exact misses_empty_right _
    · rw [apply_outside_dom (x := x) ((SingleAlg S hSne).sorts_ms.2.symm ▸ hx)]
      exact misses_empty_left _

/-- Existence registration: non-empty disjoint-valued MSAlgebra over non-empty S. -/
theorem exists_nonEmpty_disjointValued_MSAlgebra (S : MSUALG_1.ManySortedSign.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ A : MSUALG_1.MSAlgebra S, MSUALG_1.isNonEmpty A.toManySorted ∧ isDisjointValuedAlg A :=
  ⟨SingleAlg S hSne, lm1 S hSne⟩

/-- MSAFREE1:5 (Th5): For a many-sorted function `f : A1 → A2` with `A1` non-empty disjoint-valued
and `A2` non-empty, `(Flatten f) * a = f # a` for every `a ∈ Args(o, A1)`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {o : TarskiSet.{u}} (ho : o ∈ S.carrier')
    {A1 A2 : MSUALG_1.MSAlgebra S}
    (hA1ne : MSUALG_1.isNonEmpty A1.toManySorted) (hA1disj : isDisjointValuedAlg A1)
    (hA2ne : MSUALG_1.isNonEmpty A2.toManySorted)
    {f : TarskiSet.{u}} (hf : MSUALG_3.isMSFunOf A1 A2 f)
    {a : TarskiSet.{u}} (ha : a ∈ MSUALG_1.Args o A1) :
    RELAT_1.comp a (Flatten S.carrier A1.Sorts f) = MSUALG_3.hashApp (S := S) o f a := by
  have hArgs1Ne : MSUALG_1.Args o A1 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hA1ne ho
  have hArgs2Ne : MSUALG_1.Args o A2 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hA2ne ho
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hf ha hArgs1Ne hArgs2Ne]
  have h6 := MSUALG_3.th6 hSne ho ha
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hA2neMS : MSAFREE.isNonEmptyMS A2.Sorts := hA2ne
  have hFl := Flatten_isFunctionOf hSne A1.sorts_ms hA1disj A2.sorts_ms hA2neMS hf
  have hFlFun := FUNCT_2.functionOf_isFunction hFl
  have hUD2ne := Union_nonEmpty_of_nonEmptyMS hSne A2.sorts_ms hA2neMS
  have hFlDom : RELAT_1.dom (Flatten S.carrier A1.Sorts f) = CARD_3.Union A1.Sorts :=
    FUNCT_2.functionOf_dom_eq hFl hUD2ne
  have hcompFun : FUNCT_1.isFunction (RELAT_1.comp a (Flatten S.carrier A1.Sorts f)) :=
    FUNCT_1.comp_isFunction h6.1 hFlFun
  have hdomComp : RELAT_1.dom (RELAT_1.comp a (Flatten S.carrier A1.Sorts f)) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 h6.1.2, hFlDom]
    have hdomA : RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o) := h6.2.1
    constructor
    · intro h; exact hdomA ▸ h.1
    · intro hk
      refine ⟨hdomA.symm ▸ hk, ?_⟩
      have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)
      have hdomCA : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A1.Sorts) := by
        rw [FUNCT_1.th11 hArOf.1.1.2, A1.sorts_ms.2]; exact ⟨hk, hsk⟩
      have hak := h6.2.2 k hdomCA
      rw [FUNCT_1.th12 hArOf.1.1.2 A1.sorts_ms.1.2 hdomCA] at hak
      exact (mem_Union_iff A1.sorts_ms.1).mpr ⟨_, A1.sorts_ms.2.symm ▸ hsk, hak⟩
  refine FUNCT_1.th2 hcompFun (MSUALG_3.msApp_isFunction o f a)
    (hdomComp.trans (MSUALG_3.msApp_dom o f a).symm) fun k hk => ?_
  have hkAr : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdomComp ▸ hk
  rw [FUNCT_1.th12 h6.1.2 hFlFun.2 hk, MSUALG_3.def6 hkAr]
  have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
    hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hkAr, rfl⟩)
  have hdomCA : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A1.Sorts) := by
    rw [FUNCT_1.th11 hArOf.1.1.2, A1.sorts_ms.2]; exact ⟨hkAr, hsk⟩
  have hak := h6.2.2 k hdomCA
  rw [FUNCT_1.th12 hArOf.1.1.2 A1.sorts_ms.1.2 hdomCA] at hak
  exact Flatten_apply A1.sorts_ms hA1disj hsk hak

/-! ## Section 4: FreeSort / FreeMSA Registrations, FreeSortUniq (Sch2), ExtFreeGen (Sch3) -/

/-- Registration: `FreeSort S X` is `disjoint_valued`. -/
theorem FreeSort_isDisjointValued (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) :
    PROB_2.isDisjointValued (MSAFREE.FreeSort S X) := by
  intro x y hne
  by_cases hx : x ∈ S.carrier
  · by_cases hy : y ∈ S.carrier
    · exact MSAFREE.th12 hx hy hne
    · rw [apply_outside_dom (x := y) ((MSAFREE.FreeSort_isManySortedSet S X).2.symm ▸ hy)]
      exact misses_empty_right _
  · rw [apply_outside_dom (x := x) ((MSAFREE.FreeSort_isManySortedSet S X).2.symm ▸ hx)]
    exact misses_empty_left _

/-- Registration: `FreeMSA X` is `disjoint_valued`. -/
theorem FreeMSA_isDisjointValued {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X) :
    isDisjointValuedAlg (MSAFREE.FreeMSA hSne hvoid hXms hXne) :=
  FreeSort_isDisjointValued S X

/-- Registration: `FreeMSA X` is `non-empty`. -/
theorem FreeMSA_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X) :
    MSUALG_1.isNonEmpty (MSAFREE.FreeMSA hSne hvoid hXms hXne).toManySorted :=
  MSAFREE.FreeMSA_isNonEmpty hSne hvoid hXms hXne

/-- MSAFREE1:sch 2 (FreeSortUniq): Uniqueness of many-sorted functions `FreeSort X → D`
determined on generators and operations. -/
theorem sch_FreeSortUniq {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X D : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hDms : PBOOLE.isManySortedSet S.carrier D) (hDne : MSAFREE.isNonEmptyMS D)
    (G : TarskiSet.{u} → TarskiSet.{u})
    (H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {f1 f2 : TarskiSet.{u}}
    (hf1 : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeSort S X) D f1)
    (hf2 : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeSort S X) D f2)
    (hA1 : ∀ o, o ∈ S.carrier' → ∀ ts, ts ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) →
      ∀ x, x ∈ FINSEQ_1.finSeqs (CARD_3.Union D) →
        x = RELAT_1.comp ts (Flatten S.carrier (MSAFREE.FreeSort S X) f1) →
        FUNCT_1.apply (FUNCT_1.apply f1 (MSUALG_1.theResultSortOf S o))
          (FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hXms hXne)) ts) = H o ts x)
    (hA2 : ∀ s, s ∈ S.carrier → ∀ y, y ∈ MSAFREE.FreeGenAt S X s →
      FUNCT_1.apply (FUNCT_1.apply f1 s) y = G y)
    (hA3 : ∀ o, o ∈ S.carrier' → ∀ ts, ts ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) →
      ∀ x, x ∈ FINSEQ_1.finSeqs (CARD_3.Union D) →
        x = RELAT_1.comp ts (Flatten S.carrier (MSAFREE.FreeSort S X) f2) →
        FUNCT_1.apply (FUNCT_1.apply f2 (MSUALG_1.theResultSortOf S o))
          (FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hXms hXne)) ts) = H o ts x)
    (hA4 : ∀ s, s ∈ S.carrier → ∀ y, y ∈ MSAFREE.FreeGenAt S X s →
      FUNCT_1.apply (FUNCT_1.apply f2 s) y = G y) :
    f1 = f2 := by
  have hFSms := MSAFREE.FreeSort_isManySortedSet S X
  have hFSdisj := FreeSort_isDisjointValued S X
  have hUDne := Union_nonEmpty_of_nonEmptyMS hSne hDms hDne
  have hUFS : CARD_3.Union (MSAFREE.FreeSort S X) = DTCONSTR.TS (MSAFREE.DTConMSA S X) :=
    MSAFREE.th11 hSne
  have hFl1 := Flatten_isFunctionOf hSne hFSms hFSdisj hDms hDne hf1
  have hFl2 := Flatten_isFunctionOf hSne hFSms hFSdisj hDms hDne hf2
  rw [hUFS] at hFl1 hFl2
  let G' : TarskiSet.{u} → TarskiSet.{u} := fun t => G (TREES_4.rootTree t)
  let H' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} :=
    fun nt ts x => H (MSAFREE.operOfSym nt) ts x
  have hTerm : ∀ f, PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeSort S X) D f →
      (∀ s, s ∈ S.carrier → ∀ y, y ∈ MSAFREE.FreeGenAt S X s → FUNCT_1.apply (FUNCT_1.apply f s) y = G y) →
      ∀ t, t ∈ LANG1.Terminals (MSAFREE.DTConMSA S X) →
        FUNCT_1.apply (Flatten S.carrier (MSAFREE.FreeSort S X) f) (TREES_4.rootTree t) = G' t := by
    intro f _ hfg t ht
    obtain ⟨s, hs, x, hx, rfl⟩ := (MSAFREE.th7 hXms).1 ht hXne
    have hrtFG : TREES_4.rootTree (TARSKI.pair x s) ∈ MSAFREE.FreeGenAt S X s :=
      (MSAFREE.FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩
    have hrtFS : TREES_4.rootTree (TARSKI.pair x s) ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) s := by
      rw [MSAFREE.FreeSort_apply hs]
      exact MSAFREE.FreeGenAt_subset S X s _ hrtFG
    rw [Flatten_apply hFSms hFSdisj hs hrtFS]
    exact hfg s hs _ hrtFG
  have hStep : ∀ f, PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeSort S X) D f →
      (∀ o, o ∈ S.carrier' → ∀ ts, ts ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) →
        ∀ x, x ∈ FINSEQ_1.finSeqs (CARD_3.Union D) →
          x = RELAT_1.comp ts (Flatten S.carrier (MSAFREE.FreeSort S X) f) →
          FUNCT_1.apply (FUNCT_1.apply f (MSUALG_1.theResultSortOf S o))
            (FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hXms hXne)) ts) = H o ts x) →
      ∀ nt ts, nt ∈ (MSAFREE.DTConMSA S X).carrier →
        ts ∈ FINSEQ_1.finSeqs (DTCONSTR.TS (MSAFREE.DTConMSA S X)) →
        LANG1.symDerives (MSAFREE.DTConMSA S X) nt (TREES_3.roots ts) →
        ∀ x, x ∈ FINSEQ_1.finSeqs (CARD_3.Union D) →
          x = RELAT_1.comp ts (Flatten S.carrier (MSAFREE.FreeSort S X) f) →
          FUNCT_1.apply (Flatten S.carrier (MSAFREE.FreeSort S X) f) (TREES_4.joinDTree nt ts) = H' nt ts x := by
    intro f _ hfh nt ts _ htsMem hder x hxMem hxEq
    have hntProd := (th2 ((LANG1.def1 _ _ _).mp hder)).1
    obtain ⟨o, cs, ho, hcs, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hntProd
    rw [mem_singleton_iff.mp hcs] at hder ⊢
    have htsFS : FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (MSAFREE.DTConMSA S X)) ts :=
      (FINSEQ_1.def11 _ _).mp htsMem
    have htsArgs : ts ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) :=
      (MSAFREE.th10 hXms hXne ho htsFS).mp hder
    have hdenEq : FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hXms hXne)) ts =
        TREES_4.joinDTree (MSAFREE.Sym S o) ts := by
      unfold MSUALG_1.Den MSAFREE.FreeMSA
      rw [MSAFREE.FreeOper_apply ho]
      exact MSAFREE.DenOp_apply htsArgs
    have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    have htreeMem : TREES_4.joinDTree (MSAFREE.Sym S o) ts ∈
        FUNCT_1.apply (MSAFREE.FreeSort S X) (MSUALG_1.theResultSortOf S o) := by
      have hresNe := MSUALG_1.Result_nonEmpty hSne (FreeMSA_isNonEmpty hSne hvoid hXms hXne) ho
      have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := MSAFREE.FreeMSA hSne hvoid hXms hXne) ho) hresNe htsArgs
      rw [hdenEq, MSUALG_1.Result_eq hSne ho] at hv
      exact hv
    have hopEq : MSAFREE.operOfSym (TARSKI.pair o S.carrier) = o :=
      (MCART_1.th7 o S.carrier).1
    change FUNCT_1.apply (Flatten S.carrier (MSAFREE.FreeSort S X) f) (TREES_4.joinDTree (MSAFREE.Sym S o) ts) =
      H (MSAFREE.operOfSym (TARSKI.pair o S.carrier)) ts x
    rw [hopEq, Flatten_apply hFSms hFSdisj hres htreeMem, ← hdenEq]
    exact hfh o ho ts htsArgs x hxMem hxEq
  have hFlEq : Flatten S.carrier (MSAFREE.FreeSort S X) f1 = Flatten S.carrier (MSAFREE.FreeSort S X) f2 :=
    sch_DTConstrUniq (MSAFREE.DTConMSA_nonempty hvoid X) hUDne G' H' hFl1 hFl2
      (hTerm f1 hf1 hA2) (hStep f1 hf1 hA1) (hTerm f2 hf2 hA4) (hStep f2 hf2 hA3)
  exact th4 hFSms hFSdisj hDms hDne hf1 hf2 hFlEq

/-- MSAFREE1:sch 3 (ExtFreeGen): Uniqueness of homomorphisms `FreeMSA X → MSA`
whose action on `FreeGen(s, X)` satisfies a relation `P[s, x, y]`. -/
theorem sch_ExtFreeGen {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    {MSA : MSUALG_1.MSAlgebra S} (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    {IT1 IT2 : TarskiSet.{u}}
    (hIT1 : MSUALG_3.isMSFunOf (MSAFREE.FreeMSA hSne hvoid hXms hXne) MSA IT1)
    (hIT2 : MSUALG_3.isMSFunOf (MSAFREE.FreeMSA hSne hvoid hXms hXne) MSA IT2)
    (hA1 : MSUALG_3.isHomomorphism (MSAFREE.FreeMSA hSne hvoid hXms hXne) MSA IT1)
    (hA2 : ∀ s, s ∈ S.carrier → ∀ x y, y ∈ MSAFREE.FreeGenAt S X s →
      (FUNCT_1.apply (FUNCT_1.apply IT1 s) y = x ↔ P s x y))
    (hA3 : MSUALG_3.isHomomorphism (MSAFREE.FreeMSA hSne hvoid hXms hXne) MSA IT2)
    (hA4 : ∀ s, s ∈ S.carrier → ∀ x y, y ∈ MSAFREE.FreeGenAt S X s →
      (FUNCT_1.apply (FUNCT_1.apply IT2 s) y = x ↔ P s x y)) :
    IT1 = IT2 := by
  have hFreeNe := FreeMSA_isNonEmpty hSne hvoid hXms hXne
  have hFreeDisj := FreeMSA_isDisjointValued hSne hvoid hXms hXne
  let G : TarskiSet.{u} → TarskiSet.{u} := fun y =>
    open Classical in
    if h : ∃ s, s ∈ S.carrier ∧ y ∈ MSAFREE.FreeGenAt S X s then
      FUNCT_1.apply (FUNCT_1.apply IT1 (Classical.choose h)) y
    else (∅ : TarskiSet.{u})
  let H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} :=
    fun o _ x => FUNCT_1.apply (MSUALG_1.Den o MSA) x
  have hG1 : ∀ s, s ∈ S.carrier → ∀ y, y ∈ MSAFREE.FreeGenAt S X s →
      FUNCT_1.apply (FUNCT_1.apply IT1 s) y = G y := by
    intro s hs y hy
    have hex : ∃ s', s' ∈ S.carrier ∧ y ∈ MSAFREE.FreeGenAt S X s' := ⟨s, hs, hy⟩
    change _ = (open Classical in
      if h : ∃ s', s' ∈ S.carrier ∧ y ∈ MSAFREE.FreeGenAt S X s' then
        FUNCT_1.apply (FUNCT_1.apply IT1 (Classical.choose h)) y else ∅)
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have hy1 : y ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) s := by
      rw [MSAFREE.FreeSort_apply hs]
      exact MSAFREE.FreeGenAt_subset S X s _ hy
    have hy2 : y ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) (Classical.choose hex) := by
      rw [MSAFREE.FreeSort_apply hspec.1]
      exact MSAFREE.FreeGenAt_subset S X _ _ hspec.2
    have heq : Classical.choose hex = s :=
      disjointValued_unique_index (FreeSort_isDisjointValued S X) hy2 hy1
    rw [heq]
  have hG2 : ∀ s, s ∈ S.carrier → ∀ y, y ∈ MSAFREE.FreeGenAt S X s →
      FUNCT_1.apply (FUNCT_1.apply IT2 s) y = G y := by
    intro s hs y hy
    rw [← hG1 s hs y hy]
    exact (hA4 s hs _ y hy).mpr ((hA2 s hs _ y hy).mp rfl)
  have hH1 : ∀ o, o ∈ S.carrier' → ∀ ts, ts ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) →
      ∀ x, x ∈ FINSEQ_1.finSeqs (CARD_3.Union MSA.Sorts) →
        x = RELAT_1.comp ts (Flatten S.carrier (MSAFREE.FreeSort S X) IT1) →
        FUNCT_1.apply (FUNCT_1.apply IT1 (MSUALG_1.theResultSortOf S o))
          (FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hXms hXne)) ts) = H o ts x := by
    intro o ho ts hts x _ hxEq
    have hArgsNe := MSUALG_1.Args_nonEmpty hFreeNe ho
    rw [hA1 o ho hArgsNe ts hts]
    change FUNCT_1.apply (MSUALG_1.Den o MSA) (MSUALG_3.hashApp (S := S) o IT1 ts) =
      FUNCT_1.apply (MSUALG_1.Den o MSA) x
    rw [hxEq]; congr 1
    exact (th5 hSne ho hFreeNe hFreeDisj hMSAne hIT1 hts).symm
  have hH2 : ∀ o, o ∈ S.carrier' → ∀ ts, ts ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) →
      ∀ x, x ∈ FINSEQ_1.finSeqs (CARD_3.Union MSA.Sorts) →
        x = RELAT_1.comp ts (Flatten S.carrier (MSAFREE.FreeSort S X) IT2) →
        FUNCT_1.apply (FUNCT_1.apply IT2 (MSUALG_1.theResultSortOf S o))
          (FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hXms hXne)) ts) = H o ts x := by
    intro o ho ts hts x _ hxEq
    have hArgsNe := MSUALG_1.Args_nonEmpty hFreeNe ho
    rw [hA3 o ho hArgsNe ts hts]
    change FUNCT_1.apply (MSUALG_1.Den o MSA) (MSUALG_3.hashApp (S := S) o IT2 ts) =
      FUNCT_1.apply (MSUALG_1.Den o MSA) x
    rw [hxEq]; congr 1
    exact (th5 hSne ho hFreeNe hFreeDisj hMSAne hIT2 hts).symm
  exact sch_FreeSortUniq hSne hvoid hXms hXne MSA.sorts_ms hMSAne G H hIT1 hIT2 hH1 hG1 hH2 hG2

end MSAFREE1
