/-
Copyright (c) 1993-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/dtconstr.miz`.
Authors: Grzegorz Bancerek & Piotr Rudnicki (Mizar),
  Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.DOMAIN_1
public import MizarCCL.LANG1
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.PRE_POLY

/-!
# On the Construction of Decorated Trees

1–1 Lean 4 translation of Mizar article `DTCONSTR`
(`vendor/mml/dtconstr.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 230 in `mizarccl_translation_order.yaml`).

Covers:
- Preliminaries (`th1`–`th8`), `roots` redefinition, `DTConstrStr` existence/uniqueness schemes
  (`sch_DTConstrStrEx`, `sch_DTConstrStrUniq`);
- `TS(G)` (`def1`) and structural induction / recursive definition / uniqueness schemes
  (`sch_DTConstrInd`, `sch_DTConstrIndDef`, `sch_DTConstrUniqDef`);
- `PeanoNat` (`def2`), `isWithTerminals` (`def3`), `isWithNonTerminals` (`def4`),
  `isWithUsefulNonTerminals` (`def5`), `isSubtreeSeq` (`def6`), `th9`–`th10`;
- `plusOne` (`def7`), `PNtoNAT` (`def8`), `PNsucc` (`def9`), `NATtoPN` (`def10`),
  and Peano bijection `th11`–`th12`;
- `TerminalString` (`def11`), `PreTraversal` (`def12`), `PostTraversal` (`def13`),
  `TerminalLanguage` (`def14`), `PreTraversalLanguage` (`def15`),
  `PostTraversalLanguage` (`def16`), and `PeanoNat` traversal theorems `th13`–`th18`.
-/

@[expose] public section

universe u

namespace DTCONSTR

attribute [local instance] Classical.propDecidable

open TarskiSet LANG1
open scoped XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

/-! ## Basic helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ hno, fun hx => (not_mem_empty x hx).elim⟩)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn))

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XCMPLX_0.real_isComplex (nat_isReal hn)

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1; exact not_mem_empty _ h1

private theorem dom_empty_eq : RELAT_1.dom (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun x =>
    ⟨fun hx => by rcases (RELAT_1.dom_iff _ _).mp hx with ⟨_, hy⟩; exact (not_mem_empty _ hy).elim,
     fun hx => (not_mem_empty x hx).elim⟩

private theorem rng_empty_eq : RELAT_1.rng (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun y =>
    ⟨fun hy => by rcases (RELAT_1.rng_iff _ _).mp hy with ⟨_, hx⟩; exact (not_mem_empty _ hx).elim,
     fun hy => (not_mem_empty y hy).elim⟩

private theorem DTConstrStr_eq {G1 G2 : DTConstrStr.{u}}
    (hc : G1.carrier = G2.carrier) (hr : G1.Rules = G2.Rules) : G1 = G2 := by
  cases G1 with
  | mk os1 r1 hr1 =>
    cases G2 with
    | mk os2 r2 hr2 =>
      cases os1; cases os2
      simp only at hc hr
      subst hc; subst hr; rfl

private theorem finSeqOf_FinTrees_isDTreeYielding {D F p : TarskiSet.{u}}
    (hF : F ⊆ TREES_3.FinTreesOf D) (hp : FINSEQ_1.isFinSequenceOf F p) :
    TREES_3.isDTreeYielding p := fun x hx =>
  (TREES_3.def8_iff.mp (hF x (hp.2 x hx))).1.1

/-! ## Preliminaries (`Th1`–`Th8`, `DTConstrStrEx`, `DTConstrStrUniq`) -/

/-- Mizar `DTCONSTR:1` (`Th1`): a `FinSequence of FinTrees D` is a `FinSequence of Trees D`. -/
theorem th1 {D p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D) p) :
    FINSEQ_1.isFinSequenceOf (TREES_3.TreesOf D) p :=
  ⟨hp.1, XBOOLE_1.th1 hp.2 TREES_3.th21⟩

/-- Mizar `DTCONSTR:2` (`Th2`): for `p : FinSequence of X` and `y ∈ dom p`, `p.y ∈ X`. -/
theorem th2 {X y p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf X p)
    (hy : y ∈ RELAT_1.dom p) : FUNCT_1.apply p y ∈ X :=
  hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨y, hy, rfl⟩)

/-- Redefinition registration: for `p : FinSequence of T` with `T : DTree-set of D`,
`roots p` is a `FinSequence of D`. -/
theorem roots_isFinSequenceOf {D T p : TarskiSet.{u}}
    (hT : TREES_3.isDTreeSet D T) (hp : FINSEQ_1.isFinSequenceOf T p) :
    FINSEQ_1.isFinSequenceOf D (TREES_3.roots p) := by
  have hdt : TREES_3.isDTreeYielding p := fun x hx => (hT.2 x (hp.2 x hx)).1
  have hr := TREES_3.def18 hp.1 hdt
  refine ⟨hr.1, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hr.1.1.2).mp hy with ⟨k, hk, rfl⟩
  have hkp : k ∈ RELAT_1.dom p := hr.2.1 ▸ hk
  rcases hr.2.2 k hkp with ⟨t, _htdt, htp, hrt⟩
  have htD : TREES_2.isDecoratedTreeOf D t := hT.2 t (htp ▸ th2 hp hkp)
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom t := TREES_1.th22 htD.1.2
  rw [hrt]
  exact htD.2 _ ((FUNCT_1.def3 htD.1.1.2).mpr ⟨∅, h0dom, rfl⟩)

/-- Mizar `DTCONSTR:3` (`Th3`): `roots {} = {}`. -/
theorem th3 : TREES_3.roots (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hdt : TREES_3.isDTreeYielding (∅ : TarskiSet.{u}) := fun _ h =>
    (not_mem_empty _ (by rwa [RELAT_1.th38.2] at h)).elim
  have hr := TREES_3.def18 FINSEQ_1.empty_isFinSequence hdt
  exact RELAT_1.th41 hr.1.1.1 (Or.inl (hr.2.1.trans dom_empty_eq))

/-- Mizar `DTCONSTR:4` (`Th4`): `roots <*T*> = <*T.{}*>`. -/
theorem th4 {T : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) :
    TREES_3.roots (FINSEQ_1.singletonSeq T) = FINSEQ_1.singletonSeq (FUNCT_1.apply T (∅ : TarskiSet.{u})) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence T
  have hs' := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply T (∅ : TarskiSet.{u}))
  have hdom : RELAT_1.dom (FINSEQ_1.singletonSeq T) = TARSKI.singleton FUNCT_3.one := by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]
  have hdom' : RELAT_1.dom (FINSEQ_1.singletonSeq (FUNCT_1.apply T (∅ : TarskiSet.{u}))) =
      TARSKI.singleton FUNCT_3.one := by
    rw [((FINSEQ_1.th38 hs').mp rfl).1, FINSEQ_1.th2.1]
  have hdt : TREES_3.isDTreeYielding (FINSEQ_1.singletonSeq T) := fun x hx => by
    rw [((FINSEQ_1.th38 hs).mp rfl).2] at hx
    rw [(TARSKI.def1 _ x).mp hx]
    exact hT
  have hr := TREES_3.def18 hs hdt
  refine FUNCT_1.th2 hr.1.1 hs'.1 (hr.2.1.trans (hdom.trans hdom'.symm)) fun i hi => ?_
  have hidom : i ∈ RELAT_1.dom (FINSEQ_1.singletonSeq T) := hr.2.1 ▸ hi
  have hi1 : i = FUNCT_3.one := (TARSKI.def1 _ i).mp (hdom ▸ hidom)
  rcases hr.2.2 i hidom with ⟨t, _htdt, hti, hrt⟩
  rw [hi1] at hti hrt ⊢
  rw [((FINSEQ_1.th40 hs).mp rfl).2] at hti
  rw [hrt, hti, ((FINSEQ_1.th40 hs').mp rfl).2]

/-- Mizar `DTCONSTR:5` (`Th5`): if `len (roots p) = 1`, then `∃ x ∈ F, p = <*x*>`. -/
theorem th5 {D F p : TarskiSet.{u}} (hF : F ⊆ TREES_3.FinTreesOf D)
    (hp : FINSEQ_1.isFinSequenceOf F p) (hlen : FINSEQ_1.len (TREES_3.roots p) = FUNCT_3.one) :
    ∃ x, x ∈ TREES_3.FinTreesOf D ∧ p = FINSEQ_1.singletonSeq x ∧ x ∈ F := by
  have hdt := finSeqOf_FinTrees_isDTreeYielding hF hp
  have hr := TREES_3.def18 hp.1 hdt
  have hdom_p : RELAT_1.dom p = FINSEQ_1.Seg FUNCT_3.one := by
    rw [← hr.2.1, ← FINSEQ_1.def3 hr.1, hlen]
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [hdom_p, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  let x := FUNCT_1.apply p FUNCT_3.one
  have hxF : x ∈ F := th2 hp h1dom
  have hpx : p = FINSEQ_1.singletonSeq x := by
    have hs := FINSEQ_1.singletonSeq_isFinSequence x
    have hdom_s : RELAT_1.dom (FINSEQ_1.singletonSeq x) = FINSEQ_1.Seg FUNCT_3.one :=
      ((FINSEQ_1.th38 hs).mp rfl).1
    refine FUNCT_1.th2 hp.1.1 hs.1 (hdom_p.trans hdom_s.symm) fun i hi => ?_
    have hi1 : i = FUNCT_3.one := (TARSKI.def1 _ i).mp (FINSEQ_1.th2.1 ▸ hdom_p ▸ hi)
    rw [hi1, ((FINSEQ_1.th40 hs).mp rfl).2]
  exact ⟨x, hF x hxF, hpx, hxF⟩

/-- Mizar `DTCONSTR:6`: `roots <*T1, T2*> = <*T1.{}, T2.{}*>`. -/
theorem th6 {T1 T2 : TarskiSet.{u}}
    (h1 : TREES_2.isDecoratedTree T1) (h2 : TREES_2.isDecoratedTree T2) :
    TREES_3.roots (FINSEQ_1.pairSeq T1 T2) =
      FINSEQ_1.pairSeq (FUNCT_1.apply T1 (∅ : TarskiSet.{u})) (FUNCT_1.apply T2 (∅ : TarskiSet.{u})) := by
  have hp : FINSEQ_1.isFinSequence (FINSEQ_1.pairSeq T1 T2) :=
    FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence T1)
      (FINSEQ_1.singletonSeq_isFinSequence T2)
  have hq : FINSEQ_1.isFinSequence (FINSEQ_1.pairSeq (FUNCT_1.apply T1 (∅ : TarskiSet.{u}))
      (FUNCT_1.apply T2 (∅ : TarskiSet.{u}))) :=
    FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _)
      (FINSEQ_1.singletonSeq_isFinSequence _)
  have h44p := (FINSEQ_1.th44 hp).mp rfl
  have h44q := (FINSEQ_1.th44 hq).mp rfl
  have hdom_p : RELAT_1.dom (FINSEQ_1.pairSeq T1 T2) = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [← FINSEQ_1.def3 hp, h44p.1, FINSEQ_1.th2.2]
  have hdom_q : RELAT_1.dom (FINSEQ_1.pairSeq (FUNCT_1.apply T1 (∅ : TarskiSet.{u}))
      (FUNCT_1.apply T2 (∅ : TarskiSet.{u}))) = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [← FINSEQ_1.def3 hq, h44q.1, FINSEQ_1.th2.2]
  have hdt : TREES_3.isDTreeYielding (FINSEQ_1.pairSeq T1 T2) := fun x hx => by
    rcases (FUNCT_1.def3 hp.1.2).mp hx with ⟨i, hi, rfl⟩
    rw [hdom_p] at hi
    rcases (TARSKI.def2 _ _ _).mp hi with rfl | rfl
    · rw [h44p.2.1]; exact h1
    · rw [h44p.2.2]; exact h2
  have hr := TREES_3.def18 hp hdt
  refine FUNCT_1.th2 hr.1.1 hq.1 (hr.2.1.trans (hdom_p.trans hdom_q.symm)) fun i hi => ?_
  have hidom : i ∈ RELAT_1.dom (FINSEQ_1.pairSeq T1 T2) := hr.2.1 ▸ hi
  rcases hr.2.2 i hidom with ⟨t, _htdt, hti, hrt⟩
  have hi' : i ∈ TARSKI.upair FUNCT_3.one CARD_1.num2 := hdom_p ▸ hidom
  rcases (TARSKI.def2 _ _ _).mp hi' with rfl | rfl
  · rw [h44p.2.1] at hti; rw [hrt, hti, h44q.2.1]
  · rw [h44p.2.2] at hti; rw [hrt, hti, h44q.2.2]

/-- Mizar `DTCONSTR:7` (`Th7`): `pr1 {} = {} ∧ pr2 {} = {}`. -/
theorem th7 :
    MCART_1.pr1 (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
    MCART_1.pr2 (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  constructor
  · have h1 := MCART_1.pr1_spec (∅ : TarskiSet.{u})
    exact RELAT_1.th41 h1.1.1 (Or.inl (h1.2.1.trans dom_empty_eq))
  · have h2 := MCART_1.pr2_spec (∅ : TarskiSet.{u})
    exact RELAT_1.th41 h2.1.1 (Or.inl (h2.2.1.trans dom_empty_eq))

/-- Scheme `DTCONSTR:DTConstrStrEx`: existence of a `DTConstrStr` with carrier `S`
and rules defined by predicate `P`. -/
theorem sch_DTConstrStrEx {S : TarskiSet.{u}} (_hS : S ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ G : DTConstrStr.{u}, G.carrier = S ∧
      ∀ x p, x ∈ G.carrier → p ∈ FINSEQ_1.finSeqs G.carrier →
        (symDerives G x p ↔ P x p) := by
  let R := AXIOMS.sep (ZFMISC_1.product S (FINSEQ_1.finSeqs S))
    (fun z => ∃ x p, x ∈ S ∧ p ∈ FINSEQ_1.finSeqs S ∧ z = TARSKI.pair x p ∧ P x p)
  have hR : RELSET_1.isRelationOf R S (FINSEQ_1.finSeqs S) := fun z hz =>
    ((AXIOMS.sep_iff _ _ z).mp hz).1
  let G : DTConstrStr.{u} := DTConstrStr.mk (STRUCT_0.OneSorted.mk S) R hR
  refine ⟨G, rfl, fun x p hx hp => ?_⟩
  unfold symDerives; change TARSKI.pair x p ∈ R ↔ P x p
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, x', p', _, _, heq, hP⟩
    rcases TARSKI.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact hP
  · intro hP
    exact ⟨(ZFMISC_1.th87).mpr ⟨hx, hp⟩, x, p, hx, hp, rfl, hP⟩

/-- Scheme `DTCONSTR:DTConstrStrUniq`: uniqueness of `DTConstrStr` with given carrier and rules. -/
theorem sch_DTConstrStrUniq {S : TarskiSet.{u}} (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    {G1 G2 : DTConstrStr.{u}}
    (h1c : G1.carrier = S)
    (h1r : ∀ x p, x ∈ G1.carrier → p ∈ FINSEQ_1.finSeqs G1.carrier → (symDerives G1 x p ↔ P x p))
    (h2c : G2.carrier = S)
    (h2r : ∀ x p, x ∈ G2.carrier → p ∈ FINSEQ_1.finSeqs G2.carrier → (symDerives G2 x p ↔ P x p)) :
    G1 = G2 := by
  refine DTConstrStr_eq (h1c.trans h2c.symm) (TARSKI.extensionality fun z => ?_)
  constructor
  · intro hz
    rcases (ZFMISC_1.def2 _ _ _).mp (G1.Rules_isRel z hz) with ⟨x, p, hx, hp, rfl⟩
    have hP := (h1r x p hx hp).mp hz
    have hx2 : x ∈ G2.carrier := h2c.symm ▸ h1c ▸ hx
    have hp2 : p ∈ FINSEQ_1.finSeqs G2.carrier := h2c.symm ▸ h1c ▸ hp
    exact (h2r x p hx2 hp2).mpr hP
  · intro hz
    rcases (ZFMISC_1.def2 _ _ _).mp (G2.Rules_isRel z hz) with ⟨x, p, hx, hp, rfl⟩
    have hP := (h2r x p hx hp).mp hz
    have hx1 : x ∈ G1.carrier := h1c.symm ▸ h2c ▸ hx
    have hp1 : p ∈ FINSEQ_1.finSeqs G1.carrier := h1c.symm ▸ h2c ▸ hp
    exact (h1r x p hx1 hp1).mpr hP

/-- Mizar `DTCONSTR:8`: `Terminals G misses NonTerminals G`. -/
theorem th8 (G : DTConstrStr.{u}) :
    Terminals G ∩ NonTerminals G = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, LANG1.def2, LANG1.def3]
  exact ⟨fun ⟨⟨_, hno⟩, ⟨_, hex⟩⟩ => (hno hex).elim, fun h => (not_mem_empty x h).elim⟩

/-! ## `Def1` (`TS(G)`) and Structural Induction / Recursion Schemes -/

/-- Closure predicate for subsets of `FinTrees(the carrier of G)`. -/
def isTSClosed (G : DTConstrStr.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ TREES_3.FinTreesOf G.carrier ∧
  (∀ d, d ∈ Terminals G → TREES_4.rootTree d ∈ F) ∧
  (∀ o p, o ∈ G.carrier → FINSEQ_1.isFinSequenceOf F p →
    symDerives G o (TREES_3.roots p) → TREES_4.joinDTree o p ∈ F)

/-- Mizar `DTCONSTR:def 1`: `TS(G)`, the smallest subset of `FinTrees(the carrier of G)`
containing `root-tree d` for terminals `d` and closed under `o-tree p` for rules `o ==> roots p`. -/
noncomputable def TS (G : DTConstrStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (TREES_3.FinTreesOf G.carrier) (fun t => ∀ F, isTSClosed G F → t ∈ F)

theorem TS_subset (G : DTConstrStr.{u}) : TS G ⊆ TREES_3.FinTreesOf G.carrier :=
  fun _ ht => ((AXIOMS.sep_iff _ _ _).mp ht).1

theorem def1 {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    TS G ⊆ TREES_3.FinTreesOf G.carrier ∧
    (∀ d, d ∈ Terminals G → TREES_4.rootTree d ∈ TS G) ∧
    (∀ o p, o ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) p →
      symDerives G o (TREES_3.roots p) → TREES_4.joinDTree o p ∈ TS G) ∧
    (∀ F, F ⊆ TREES_3.FinTreesOf G.carrier →
      (∀ d, d ∈ Terminals G → TREES_4.rootTree d ∈ F) →
      (∀ o p, o ∈ G.carrier → FINSEQ_1.isFinSequenceOf F p →
        symDerives G o (TREES_3.roots p) → TREES_4.joinDTree o p ∈ F) →
      TS G ⊆ F) := by
  refine ⟨TS_subset G, ?_, ?_, ?_⟩
  · intro d hd
    have hdG : d ∈ G.carrier := ((LANG1.def2 G d).mp hd).1
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨TREES_4.rootTree_mem_FinTreesOf hdG, fun F hF => hF.2.1 d hd⟩
  · intro o p ho hp hder
    have hpFT : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf G.carrier) p :=
      ⟨hp.1, XBOOLE_1.th1 hp.2 (TS_subset G)⟩
    refine (AXIOMS.sep_iff _ _ _).mpr
      ⟨TREES_4.joinDTree_mem_FinTreesOf hGne ho hpFT, fun F hF => ?_⟩
    have hpF : FINSEQ_1.isFinSequenceOf F p :=
      ⟨hp.1, fun t ht => ((AXIOMS.sep_iff _ _ t).mp (hp.2 t ht)).2 F hF⟩
    exact hF.2.2 o p ho hpF hder
  · intro F hFsub hF1 hF2 t ht
    exact ((AXIOMS.sep_iff _ _ t).mp ht).2 F ⟨hFsub, hF1, hF2⟩

/-- Scheme `DTCONSTR:DTConstrInd`: structural induction on `TS(G)`. -/
theorem sch_DTConstrInd {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → Prop)
    (hbase : ∀ s, s ∈ Terminals G → P (TREES_4.rootTree s))
    (hstep : ∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      (∀ t, t ∈ RELAT_1.rng ts → P t) → P (TREES_4.joinDTree nt ts)) :
    ∀ t, t ∈ TS G → P t := by
  let F := AXIOMS.sep (TS G) P
  have hFsub : F ⊆ TS G := fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hTS_sub_F : TS G ⊆ F := (def1 hGne).2.2.2 F (XBOOLE_1.th1 hFsub (TS_subset G))
    (fun s hs => (AXIOMS.sep_iff _ _ _).mpr ⟨(def1 hGne).2.1 s hs, hbase s hs⟩)
    (fun nt ts hnt hts hder =>
      have htsTS : FINSEQ_1.isFinSequenceOf (TS G) ts := ⟨hts.1, XBOOLE_1.th1 hts.2 hFsub⟩
      (AXIOMS.sep_iff _ _ _).mpr
        ⟨(def1 hGne).2.2.1 nt ts hnt htsTS hder,
         hstep nt ts hnt htsTS hder fun t ht => ((AXIOMS.sep_iff _ _ t).mp (hts.2 t ht)).2⟩)
  exact fun t ht => ((AXIOMS.sep_iff _ _ t).mp (hTS_sub_F t ht)).2

/-- Helper: `root-tree s` is never equal to `nt-tree ts` when `s ∈ Terminals G` and `nt ==> roots ts`. -/
private theorem rootTree_ne_joinDTree_of_terminal {G : DTConstrStr.{u}} {s nt ts : TarskiSet.{u}}
    (hs : s ∈ Terminals G) (hts : FINSEQ_1.isFinSequenceOf (TS G) ts)
    (hder : symDerives G nt (TREES_3.roots ts)) :
    TREES_4.rootTree s ≠ TREES_4.joinDTree nt ts := by
  intro heq
  have hdt := finSeqOf_FinTrees_isDTreeYielding (TS_subset G) hts
  rcases TREES_4.th17 hts.1 hdt heq with ⟨rfl, rfl⟩
  rw [th3] at hder
  exact ((LANG1.def2 G s).mp hs).2 ⟨∅, FINSEQ_1.empty_isFinSequence, hder⟩

/-- Scheme `DTCONSTR:DTConstrIndDef`: structural recursive definition of a function
`f : Function of TS(G), D` from `TermVal` and `NTermVal`. -/
theorem sch_DTConstrIndDef {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {D : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u}))
    (TermVal : TarskiSet.{u} → TarskiSet.{u})
    (hTermVal : ∀ s, s ∈ Terminals G → TermVal s ∈ D)
    (NTermVal : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hNTermVal : ∀ nt rts vals, nt ∈ G.carrier → symDerives G nt rts →
      FINSEQ_1.isFinSequenceOf D vals → NTermVal nt rts vals ∈ D) :
    ∃ f, FUNCT_2.isFunctionOf f (TS G) D ∧
      (∀ t, t ∈ Terminals G → FUNCT_1.apply f (TREES_4.rootTree t) = TermVal t) ∧
      (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
        symDerives G nt (TREES_3.roots ts) →
        FUNCT_1.apply f (TREES_4.joinDTree nt ts) =
          NTermVal nt (TREES_3.roots ts) (RELAT_1.comp ts f)) := by
  -- Define R as the smallest subset of TS(G) × D closed under both recursion clauses.
  let isRClosed (R : TarskiSet.{u}) : Prop :=
    R ⊆ ZFMISC_1.product (TS G) D ∧
    (∀ s, s ∈ Terminals G → TARSKI.pair (TREES_4.rootTree s) (TermVal s) ∈ R) ∧
    (∀ nt ts vals, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      FINSEQ_1.isFinSequenceOf D vals → RELAT_1.dom vals = RELAT_1.dom ts →
      (∀ i, i ∈ RELAT_1.dom ts → TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply vals i) ∈ R) →
      TARSKI.pair (TREES_4.joinDTree nt ts) (NTermVal nt (TREES_3.roots ts) vals) ∈ R)
  let R := AXIOMS.sep (ZFMISC_1.product (TS G) D) (fun z => ∀ Q, isRClosed Q → z ∈ Q)
  have hRsub : R ⊆ ZFMISC_1.product (TS G) D := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hR_base : ∀ s, s ∈ Terminals G → TARSKI.pair (TREES_4.rootTree s) (TermVal s) ∈ R := fun s hs =>
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.th87).mpr ⟨(def1 hGne).2.1 s hs, hTermVal s hs⟩, fun Q hQ => hQ.2.1 s hs⟩
  have hR_step : ∀ nt ts vals, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      FINSEQ_1.isFinSequenceOf D vals → RELAT_1.dom vals = RELAT_1.dom ts →
      (∀ i, i ∈ RELAT_1.dom ts → TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply vals i) ∈ R) →
      TARSKI.pair (TREES_4.joinDTree nt ts) (NTermVal nt (TREES_3.roots ts) vals) ∈ R :=
    fun nt ts vals hnt hts hder hvals hdom hall =>
      (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.th87).mpr ⟨(def1 hGne).2.2.1 nt ts hnt hts hder, hNTermVal nt _ vals hnt hder hvals⟩,
         fun Q hQ => hQ.2.2 nt ts vals hnt hts hder hvals hdom
           (fun i hi => ((AXIOMS.sep_iff _ _ _).mp (hall i hi)).2 Q hQ)⟩
  have hR_inv : ∀ t d, TARSKI.pair t d ∈ R →
      (∃ s, s ∈ Terminals G ∧ t = TREES_4.rootTree s ∧ d = TermVal s) ∨
      (∃ nt ts vals, nt ∈ G.carrier ∧ FINSEQ_1.isFinSequenceOf (TS G) ts ∧
        symDerives G nt (TREES_3.roots ts) ∧ FINSEQ_1.isFinSequenceOf D vals ∧
        RELAT_1.dom vals = RELAT_1.dom ts ∧
        (∀ i, i ∈ RELAT_1.dom ts → TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply vals i) ∈ R) ∧
        t = TREES_4.joinDTree nt ts ∧ d = NTermVal nt (TREES_3.roots ts) vals) := by
    let Q := AXIOMS.sep R (fun z =>
      (∃ s, s ∈ Terminals G ∧ z = TARSKI.pair (TREES_4.rootTree s) (TermVal s)) ∨
      (∃ nt ts vals, nt ∈ G.carrier ∧ FINSEQ_1.isFinSequenceOf (TS G) ts ∧
        symDerives G nt (TREES_3.roots ts) ∧ FINSEQ_1.isFinSequenceOf D vals ∧
        RELAT_1.dom vals = RELAT_1.dom ts ∧
        (∀ i, i ∈ RELAT_1.dom ts → TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply vals i) ∈ R) ∧
        z = TARSKI.pair (TREES_4.joinDTree nt ts) (NTermVal nt (TREES_3.roots ts) vals)))
    have hQcl : isRClosed Q :=
      ⟨XBOOLE_1.th1 (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1) hRsub,
       fun s hs => (AXIOMS.sep_iff _ _ _).mpr ⟨hR_base s hs, Or.inl ⟨s, hs, rfl⟩⟩,
       fun nt ts vals hnt hts hder hvals hdom hall =>
         have hallR : ∀ i, i ∈ RELAT_1.dom ts → TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply vals i) ∈ R :=
           fun i hi => ((AXIOMS.sep_iff _ _ _).mp (hall i hi)).1
         (AXIOMS.sep_iff _ _ _).mpr
           ⟨hR_step nt ts vals hnt hts hder hvals hdom hallR,
            Or.inr ⟨nt, ts, vals, hnt, hts, hder, hvals, hdom, hallR, rfl⟩⟩⟩
    intro t d htd
    rcases ((AXIOMS.sep_iff _ _ _).mp (((AXIOMS.sep_iff _ _ _).mp htd).2 Q hQcl)).2 with
      ⟨s, hs, heq⟩ | ⟨nt, ts, vals, hnt, hts, hder, hvals, hdom, hall, heq⟩
    · rcases TARSKI.pair_inj.mp heq with ⟨rfl, rfl⟩
      exact Or.inl ⟨s, hs, rfl, rfl⟩
    · rcases TARSKI.pair_inj.mp heq with ⟨rfl, rfl⟩
      exact Or.inr ⟨nt, ts, vals, hnt, hts, hder, hvals, hdom, hall, rfl, rfl⟩
  -- Structural induction on TS(G): every t ∈ TS(G) has a UNIQUE d ∈ D with (t, d) ∈ R.
  have huniq : ∀ t, t ∈ TS G → ∃ d, TARSKI.pair t d ∈ R ∧ ∀ d', TARSKI.pair t d' ∈ R → d' = d :=
    sch_DTConstrInd hGne (fun t => ∃ d, TARSKI.pair t d ∈ R ∧ ∀ d', TARSKI.pair t d' ∈ R → d' = d)
      (fun s hs => ⟨TermVal s, hR_base s hs, fun d' hd' => by
        rcases hR_inv _ _ hd' with ⟨s', _, heq, rfl⟩ | ⟨nt, ts, _, _, hts, hder, _, _, _, heq, _⟩
        · rw [TREES_4.th4 heq]
        · exact absurd heq (rootTree_ne_joinDTree_of_terminal hs hts hder)⟩)
      (fun nt ts hnt hts hder ih => by
        -- Build vals : FinSequence of D with dom vals = dom ts and (ts.i, vals.i) ∈ R
        let vals := AXIOMS.sep (ZFMISC_1.product (RELAT_1.dom ts) D)
          (fun z => ∃ i d, i ∈ RELAT_1.dom ts ∧ TARSKI.pair (FUNCT_1.apply ts i) d ∈ R ∧ z = TARSKI.pair i d)
        have hrel_v : RELAT_1.isRelation vals := fun z hz => by
          rcases ((AXIOMS.sep_iff _ _ z).mp hz).2 with ⟨i, d, _, _, rfl⟩; exact ⟨i, d, rfl⟩
        have hfun_v : FUNCT_1.isFunctionLike vals := fun x y1 y2 h1 h2 => by
          rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨i1, d1, hi1, hr1, e1⟩
          rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨i2, d2, _, hr2, e2⟩
          rcases TARSKI.pair_inj.mp e1 with ⟨rfl, rfl⟩
          rcases TARSKI.pair_inj.mp e2 with ⟨rfl, rfl⟩
          have hmem : FUNCT_1.apply ts x ∈ RELAT_1.rng ts :=
            (FUNCT_1.def3 hts.1.1.2).mpr ⟨x, hi1, rfl⟩
          rcases ih _ hmem with ⟨d0, _, hu⟩
          exact (hu y1 hr1).trans (hu y2 hr2).symm
        have hdom_v : RELAT_1.dom vals = RELAT_1.dom ts := by
          apply TARSKI.extensionality; intro i
          rw [RELAT_1.dom_iff]
          constructor
          · rintro ⟨d, hd⟩; exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hd).1).1
          · intro hi
            have hmem : FUNCT_1.apply ts i ∈ RELAT_1.rng ts :=
              (FUNCT_1.def3 hts.1.1.2).mpr ⟨i, hi, rfl⟩
            rcases ih _ hmem with ⟨d, hrd, _⟩
            have hdD : d ∈ D := ((ZFMISC_1.th87).mp (hRsub _ hrd)).2
            exact ⟨d, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hi, hdD⟩, i, d, hi, hrd, rfl⟩⟩
        have hrng_v : RELAT_1.rng vals ⊆ D := fun d hd => by
          rcases (RELAT_1.rng_iff _ _).mp hd with ⟨i, hi⟩
          exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hi).1).2
        have hvals_fs : FINSEQ_1.isFinSequenceOf D vals :=
          ⟨⟨⟨hrel_v, hfun_v⟩, FINSEQ_1.len ts, FINSEQ_1.len_isNatural hts.1,
            hdom_v.trans (FINSEQ_1.def3 hts.1).symm⟩, hrng_v⟩
        have hall_v : ∀ i, i ∈ RELAT_1.dom ts →
            TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply vals i) ∈ R := fun i hi => by
          have hi' : i ∈ RELAT_1.dom vals := hdom_v.symm ▸ hi
          have hpv : TARSKI.pair i (FUNCT_1.apply vals i) ∈ vals :=
            (FUNCT_1.th1 hfun_v).mpr ⟨hi', rfl⟩
          rcases ((AXIOMS.sep_iff _ _ _).mp hpv).2 with ⟨j, d, _, hrd, heq⟩
          rcases TARSKI.pair_inj.mp heq with ⟨rfl, rfl⟩
          exact hrd
        refine ⟨NTermVal nt (TREES_3.roots ts) vals,
          hR_step nt ts vals hnt hts hder hvals_fs hdom_v hall_v, fun d' hd' => ?_⟩
        rcases hR_inv _ _ hd' with ⟨s', hs', heq, _⟩ |
          ⟨nt', ts', vals', _, hts', _, hvals', hdom', hall', heq, rfl⟩
        · exact absurd heq.symm (rootTree_ne_joinDTree_of_terminal hs' hts hder)
        · have hdt := finSeqOf_FinTrees_isDTreeYielding (TS_subset G) hts
          have hdt' := finSeqOf_FinTrees_isDTreeYielding (TS_subset G) hts'
          rcases TREES_4.th15 hts.1 hts'.1 hdt hdt' heq with ⟨rfl, rfl⟩
          have hveq : vals' = vals :=
            FUNCT_1.th2 hvals'.1.1 hvals_fs.1.1 (hdom'.trans hdom_v.symm) fun i hi => by
              have hits : i ∈ RELAT_1.dom ts := hdom' ▸ hi
              have hmem : FUNCT_1.apply ts i ∈ RELAT_1.rng ts :=
                (FUNCT_1.def3 hts.1.1.2).mpr ⟨i, hits, rfl⟩
              rcases ih _ hmem with ⟨d0, _, hu⟩
              exact (hu _ (hall' i hits)).trans (hu _ (hall_v i hits)).symm
          rw [hveq])
  -- Now R itself is the required function f : Function of TS(G), D!
  have hrel : RELAT_1.isRelation R := fun z hz => by
    rcases (ZFMISC_1.def2 _ _ _).mp (hRsub z hz) with ⟨t, d, _, _, rfl⟩; exact ⟨t, d, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike R := fun t d1 d2 h1 h2 => by
    have ht : t ∈ TS G := ((ZFMISC_1.th87).mp (hRsub _ h1)).1
    rcases huniq t ht with ⟨d0, _, hu⟩
    exact (hu d1 h1).trans (hu d2 h2).symm
  have hdom : RELAT_1.dom R = TS G := by
    apply TARSKI.extensionality; intro t
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨d, hd⟩; exact ((ZFMISC_1.th87).mp (hRsub _ hd)).1
    · intro ht; rcases huniq t ht with ⟨d, hd, _⟩; exact ⟨d, hd⟩
  have hf : FUNCT_2.isFunctionOf R (TS G) D :=
    ⟨⟨⟨hrel, hfunlike⟩, hRsub⟩, ⟨fun _ => hdom, fun h0 => absurd h0 hDne⟩⟩
  refine ⟨R, hf, fun s hs => ((FUNCT_1.th1 hfunlike).mp (hR_base s hs)).2.symm,
    fun nt ts hnt hts hder => ?_⟩
  have hcomp_fs : FINSEQ_1.isFinSequenceOf D (RELAT_1.comp ts R) :=
    (FINSEQ_1.def11 D _).mp (LANG1.comp_mem_finSeqs hDne hf ((FINSEQ_1.def11 _ _).mpr hts))
  have hcomp_dom : RELAT_1.dom (RELAT_1.comp ts R) = RELAT_1.dom ts := by
    apply TARSKI.extensionality; intro i
    rw [RELAT_1.dom_iff, RELAT_1.dom_iff]
    constructor
    · rintro ⟨d, hd⟩; rcases (RELAT_1.def8 ts R i d).mp hd with ⟨t, hit, _⟩; exact ⟨t, hit⟩
    · rintro ⟨t, hit⟩
      have ht : t ∈ TS G := hts.2 t ((RELAT_1.rng_iff ts t).mpr ⟨i, hit⟩)
      rcases huniq t ht with ⟨d, htd, _⟩
      exact ⟨d, (RELAT_1.def8 ts R i d).mpr ⟨t, hit, htd⟩⟩
  have hcomp_all : ∀ i, i ∈ RELAT_1.dom ts →
      TARSKI.pair (FUNCT_1.apply ts i) (FUNCT_1.apply (RELAT_1.comp ts R) i) ∈ R := fun i hi => by
    have hi' : i ∈ RELAT_1.dom (RELAT_1.comp ts R) := hcomp_dom.symm ▸ hi
    have hpc : TARSKI.pair i (FUNCT_1.apply (RELAT_1.comp ts R) i) ∈ RELAT_1.comp ts R :=
      (FUNCT_1.th1 hcomp_fs.1.1.2).mpr ⟨hi', rfl⟩
    rcases (RELAT_1.def8 ts R i _).mp hpc with ⟨t, hit, htd⟩
    have hti : t = FUNCT_1.apply ts i := ((FUNCT_1.th1 hts.1.1.2).mp hit).2
    rwa [← hti]
  exact ((FUNCT_1.th1 hfunlike).mp
    (hR_step nt ts (RELAT_1.comp ts R) hnt hts hder hcomp_fs hcomp_dom hcomp_all)).2.symm

/-- Scheme `DTCONSTR:DTConstrUniqDef`: uniqueness of recursively defined function on `TS(G)`. -/
theorem sch_DTConstrUniqDef {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {D : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u}))
    (TermVal : TarskiSet.{u} → TarskiSet.{u})
    (NTermVal : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 (TS G) D) (hf2 : FUNCT_2.isFunctionOf f2 (TS G) D)
    (h1b : ∀ t, t ∈ Terminals G → FUNCT_1.apply f1 (TREES_4.rootTree t) = TermVal t)
    (h1s : ∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      FUNCT_1.apply f1 (TREES_4.joinDTree nt ts) = NTermVal nt (TREES_3.roots ts) (RELAT_1.comp ts f1))
    (h2b : ∀ t, t ∈ Terminals G → FUNCT_1.apply f2 (TREES_4.rootTree t) = TermVal t)
    (h2s : ∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      FUNCT_1.apply f2 (TREES_4.joinDTree nt ts) = NTermVal nt (TREES_3.roots ts) (RELAT_1.comp ts f2)) :
    f1 = f2 := by
  have hdom1 : RELAT_1.dom f1 = TS G := hf1.2.1 hDne
  have hdom2 : RELAT_1.dom f2 = TS G := hf2.2.1 hDne
  refine FUNCT_1.th2 hf1.1.1 hf2.1.1 (hdom1.trans hdom2.symm) fun t ht => ?_
  rw [hdom1] at ht
  exact sch_DTConstrInd hGne (fun x => FUNCT_1.apply f1 x = FUNCT_1.apply f2 x)
    (fun s hs => (h1b s hs).trans (h2b s hs).symm)
    (fun nt ts hnt hts hder ih => by
      rw [h1s nt ts hnt hts hder, h2s nt ts hnt hts hder]
      have hc1 := (FINSEQ_1.def11 D _).mp (LANG1.comp_mem_finSeqs hDne hf1 ((FINSEQ_1.def11 _ _).mpr hts))
      have hc2 := (FINSEQ_1.def11 D _).mp (LANG1.comp_mem_finSeqs hDne hf2 ((FINSEQ_1.def11 _ _).mpr hts))
      have hd1 : RELAT_1.dom (RELAT_1.comp ts f1) = RELAT_1.dom ts := by
        apply TARSKI.extensionality; intro i
        rw [RELAT_1.dom_iff, RELAT_1.dom_iff]
        constructor
        · rintro ⟨y, hy⟩; rcases (RELAT_1.def8 ts f1 i y).mp hy with ⟨x, hix, _⟩; exact ⟨x, hix⟩
        · rintro ⟨x, hix⟩
          have hx : x ∈ RELAT_1.dom f1 := hdom1.symm ▸ hts.2 x ((RELAT_1.rng_iff ts x).mpr ⟨i, hix⟩)
          rcases (RELAT_1.dom_iff f1 x).mp hx with ⟨y, hxy⟩
          exact ⟨y, (RELAT_1.def8 ts f1 i y).mpr ⟨x, hix, hxy⟩⟩
      have hd2 : RELAT_1.dom (RELAT_1.comp ts f2) = RELAT_1.dom ts := by
        apply TARSKI.extensionality; intro i
        rw [RELAT_1.dom_iff, RELAT_1.dom_iff]
        constructor
        · rintro ⟨y, hy⟩; rcases (RELAT_1.def8 ts f2 i y).mp hy with ⟨x, hix, _⟩; exact ⟨x, hix⟩
        · rintro ⟨x, hix⟩
          have hx : x ∈ RELAT_1.dom f2 := hdom2.symm ▸ hts.2 x ((RELAT_1.rng_iff ts x).mpr ⟨i, hix⟩)
          rcases (RELAT_1.dom_iff f2 x).mp hx with ⟨y, hxy⟩
          exact ⟨y, (RELAT_1.def8 ts f2 i y).mpr ⟨x, hix, hxy⟩⟩
      have hceq : RELAT_1.comp ts f1 = RELAT_1.comp ts f2 :=
        FUNCT_1.th2 hc1.1.1 hc2.1.1 (hd1.trans hd2.symm) fun i hi => by
          have hits : i ∈ RELAT_1.dom ts := hd1 ▸ hi
          have hmem : FUNCT_1.apply ts i ∈ RELAT_1.rng ts := (FUNCT_1.def3 hts.1.1.2).mpr ⟨i, hits, rfl⟩
          rw [FUNCT_1.th12 hts.1.1.2 hf1.1.1.2 hi, FUNCT_1.th12 hts.1.1.2 hf2.1.1.2 (hd2.symm ▸ hits)]
          exact ih _ hmem
      rw [hceq])
    t ht


/-! ## `Def2`–`Def6`, `Th9`–`Th10`: `PeanoNat` and DTConstrStr attributes -/

/-- Mizar `DTCONSTR:def 2`: `PeanoNat` on carrier `{0, 1}` with rules `1 ==> <*0*>` and `1 ==> <*1*>`. -/
noncomputable def PeanoNat : DTConstrStr.{u} where
  carrier := TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one
  Rules := TARSKI.upair
    (TARSKI.pair FUNCT_3.one (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})))
    (TARSKI.pair FUNCT_3.one (FINSEQ_1.singletonSeq FUNCT_3.one))
  Rules_isRel := fun z hz => by
    rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
    · exact (ZFMISC_1.th87).mpr ⟨(TARSKI.def2 _ _ _).mpr (Or.inr rfl),
        LANG1.singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))⟩
    · exact (ZFMISC_1.th87).mpr ⟨(TARSKI.def2 _ _ _).mpr (Or.inr rfl),
        LANG1.singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))⟩

theorem def2 :
    PeanoNat.carrier = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one ∧
    ∀ x y, x ∈ PeanoNat.carrier → y ∈ FINSEQ_1.finSeqs PeanoNat.carrier →
      (symDerives PeanoNat x y ↔
        x = FUNCT_3.one ∧ (y = FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ∨ y = FINSEQ_1.singletonSeq FUNCT_3.one)) := by
  refine ⟨rfl, fun x y _ _ => ?_⟩
  unfold symDerives; change TARSKI.pair x y ∈ PeanoNat.Rules ↔ _
  unfold PeanoNat; dsimp only
  rw [TARSKI.def2, TARSKI.pair_inj, TARSKI.pair_inj]
  exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩),
    fun ⟨h1, h2⟩ => h2.elim (fun hy => Or.inl ⟨h1, hy⟩) (fun hy => Or.inr ⟨h1, hy⟩)⟩

theorem PeanoNat_nonempty : PeanoNat.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ PeanoNat.{u}.carrier := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  rw [h] at hm; exact not_mem_empty _ hm

/-- Mizar `DTCONSTR:def 3`: `G is with_terminals`. -/
def isWithTerminals (G : DTConstrStr.{u}) : Prop := Terminals G ≠ (∅ : TarskiSet.{u})

/-- Mizar `DTCONSTR:def 4`: `G is with_nonterminals`. -/
def isWithNonTerminals (G : DTConstrStr.{u}) : Prop := NonTerminals G ≠ (∅ : TarskiSet.{u})

/-- Mizar `DTCONSTR:def 5`: `G is with_useful_nonterminals`. -/
def isWithUsefulNonTerminals (G : DTConstrStr.{u}) : Prop :=
  ∀ nt, nt ∈ NonTerminals G → ∃ p, FINSEQ_1.isFinSequenceOf (TS G) p ∧ symDerives G nt (TREES_3.roots p)

/-- Mizar `DTCONSTR:def 6`: mode `SubtreeSeq of nt`. -/
def isSubtreeSeq (G : DTConstrStr.{u}) (nt p : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf (TS G) p ∧ symDerives G nt (TREES_3.roots p)

theorem PeanoNat_Terminals :
    Terminals PeanoNat = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [LANG1.def2, TARSKI.def1]
  constructor
  · rintro ⟨hx, hno⟩
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · rfl
    · exfalso; exact hno ⟨FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}),
        FINSEQ_1.singletonSeq_isFinSequence _, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
  · rintro rfl
    refine ⟨(TARSKI.def2 _ _ _).mpr (Or.inl rfl), fun ⟨_, _, hder⟩ => ?_⟩
    rcases (TARSKI.def2 _ _ _).mp hder with h1 | h2
    · exact zero_ne_one (TARSKI.pair_inj.mp h1).1
    · exact zero_ne_one (TARSKI.pair_inj.mp h2).1

theorem PeanoNat_NonTerminals :
    NonTerminals PeanoNat = TARSKI.singleton (FUNCT_3.one : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [LANG1.def3, TARSKI.def1]
  constructor
  · rintro ⟨hx, _, _, hder⟩
    rcases (TARSKI.def2 _ _ _).mp hder with h1 | h2
    · exact (TARSKI.pair_inj.mp h1).1
    · exact (TARSKI.pair_inj.mp h2).1
  · rintro rfl
    exact ⟨(TARSKI.def2 _ _ _).mpr (Or.inr rfl), FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}),
      FINSEQ_1.singletonSeq_isFinSequence _, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩

theorem PeanoNat_attrs :
    isWithTerminals PeanoNat.{u} ∧ isWithNonTerminals PeanoNat.{u} ∧ isWithUsefulNonTerminals PeanoNat.{u} := by
  have hwt : isWithTerminals PeanoNat.{u} := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ Terminals PeanoNat.{u} := PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl
    rw [h0] at hm; exact not_mem_empty _ hm
  have hwn : isWithNonTerminals PeanoNat := fun h0 =>
    not_mem_empty FUNCT_3.one (h0 ▸ PeanoNat_NonTerminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
  have hwu : isWithUsefulNonTerminals PeanoNat := fun nt hnt => by
    rw [PeanoNat_NonTerminals] at hnt
    have hnt1 : nt = FUNCT_3.one := (TARSKI.def1 _ _).mp hnt
    have h0TS : TREES_4.rootTree (∅ : TarskiSet.{u}) ∈ TS PeanoNat :=
      (def1 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
    refine ⟨FINSEQ_1.singletonSeq (TREES_4.rootTree (∅ : TarskiSet.{u})), ?_, ?_⟩
    · refine ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => ?_⟩
      rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
      rw [(TARSKI.def1 _ y).mp hy]; exact h0TS
    · rw [th4 (TREES_4.rootTree_isDecoratedTree _), (TREES_4.th3 (∅ : TarskiSet.{u})).2, hnt1]
      exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  exact ⟨hwt, hwn, hwu⟩

/-- Mizar `DTCONSTR:9` (`Th9`): if `tsg ∈ TS G` has terminal root `s`, then `tsg = root-tree s`. -/
theorem th9 {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {tsg s : TarskiSet.{u}} (ht : tsg ∈ TS G) (hs : s ∈ Terminals G)
    (hroot : FUNCT_1.apply tsg (∅ : TarskiSet.{u}) = s) :
    tsg = TREES_4.rootTree s := by
  have h := sch_DTConstrInd hGne
    (fun t => ∀ s', s' ∈ Terminals G → FUNCT_1.apply t (∅ : TarskiSet.{u}) = s' → t = TREES_4.rootTree s')
    (fun d _ s' _ hrt => by rw [(TREES_4.th3 d).2] at hrt; rw [hrt])
    (fun nt ts _ hts hder _ s' hs' hrt => by
      have hdt := finSeqOf_FinTrees_isDTreeYielding (TS_subset G) hts
      rw [(TREES_4.def4 hts.1 hdt).2.2.1] at hrt
      rw [hrt] at hder
      have hroots_fs := (TREES_3.def18 hts.1 hdt).1
      exact absurd ⟨TREES_3.roots ts, hroots_fs, hder⟩ ((LANG1.def2 G s').mp hs').2)
    tsg ht
  exact h s hs hroot

/-- Mizar `DTCONSTR:10` (`Th10`): if `tsg ∈ TS G` has nonterminal root `nt`,
then `∃ ts : FinSequence of TS G, tsg = nt-tree ts ∧ nt ==> roots ts`. -/
theorem th10 {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {tsg nt : TarskiSet.{u}} (ht : tsg ∈ TS G) (hnt : nt ∈ NonTerminals G)
    (hroot : FUNCT_1.apply tsg (∅ : TarskiSet.{u}) = nt) :
    ∃ ts, FINSEQ_1.isFinSequenceOf (TS G) ts ∧
      tsg = TREES_4.joinDTree nt ts ∧ symDerives G nt (TREES_3.roots ts) := by
  have h := sch_DTConstrInd hGne
    (fun t => ∀ nt', nt' ∈ NonTerminals G → FUNCT_1.apply t (∅ : TarskiSet.{u}) = nt' →
      ∃ ts, FINSEQ_1.isFinSequenceOf (TS G) ts ∧
        t = TREES_4.joinDTree nt' ts ∧ symDerives G nt' (TREES_3.roots ts))
    (fun d hd nt' hnt' hrt => by
      rw [(TREES_4.th3 d).2] at hrt
      rw [hrt] at hd
      exact absurd ((XBOOLE_0.def4 _ _ _).mpr ⟨hd, hnt'⟩) (by rw [th8 G]; exact not_mem_empty _))
    (fun nt0 ts _ hts hder _ nt' _ hrt => by
      have hdt := finSeqOf_FinTrees_isDTreeYielding (TS_subset G) hts
      rw [(TREES_4.def4 hts.1 hdt).2.2.1] at hrt
      exact ⟨ts, hts, hrt ▸ rfl, hrt ▸ hder⟩)
    tsg ht
  exact h nt hnt hroot

/-! ## `Def7`–`Def10` and `Th11`–`Th12`: `PeanoNat` ↔ `NAT` Bijection -/

/-- Mizar `DTCONSTR:def 7`: `plus-one x = x.1 + 1`. -/
noncomputable def plusOne (x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply x FUNCT_3.one +ᶜ FUNCT_3.one

/-- Mizar `DTCONSTR:def 9`: `PNsucc x = 1-tree <*x*>`. -/
noncomputable def PNsucc (x : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_4.joinDTree FUNCT_3.one (FINSEQ_1.singletonSeq x)

theorem PNsucc_mem_TS {x : TarskiSet.{u}} (hx : x ∈ TS PeanoNat) :
    PNsucc x ∈ TS PeanoNat := by
  have hxFT := TS_subset PeanoNat x hx
  have hxDT := (TREES_3.def8_iff.mp hxFT).1
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom x := TREES_1.th22 hxDT.1.2
  have hroot : FUNCT_1.apply x (∅ : TarskiSet.{u}) ∈ PeanoNat.carrier :=
    hxDT.2 _ ((FUNCT_1.def3 hxDT.1.1.2).mpr ⟨∅, h0dom, rfl⟩)
  have hs : FINSEQ_1.isFinSequenceOf (TS PeanoNat) (FINSEQ_1.singletonSeq x) := by
    refine ⟨FINSEQ_1.singletonSeq_isFinSequence x, fun y hy => ?_⟩
    rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2] at hy
    rw [(TARSKI.def1 x y).mp hy]; exact hx
  have hder : symDerives PeanoNat FUNCT_3.one (TREES_3.roots (FINSEQ_1.singletonSeq x)) := by
    rw [th4 hxDT.1]
    rcases (TARSKI.def2 _ _ _).mp hroot with h0 | h1
    · rw [h0]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    · rw [h1]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  exact (def1 PeanoNat_nonempty).2.2.1 FUNCT_3.one (FINSEQ_1.singletonSeq x)
    ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)) hs hder

theorem PNtoNAT_exists :
    ∃ f, FUNCT_2.isFunctionOf f (TS PeanoNat) NUMBERS.NAT ∧
      (∀ t, t ∈ Terminals PeanoNat → FUNCT_1.apply f (TREES_4.rootTree t) = (∅ : TarskiSet.{u})) ∧
      (∀ nt ts, nt ∈ PeanoNat.carrier → FINSEQ_1.isFinSequenceOf (TS PeanoNat) ts →
        symDerives PeanoNat nt (TREES_3.roots ts) →
        FUNCT_1.apply f (TREES_4.joinDTree nt ts) = plusOne (RELAT_1.comp ts f)) := by
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) := (ORDINAL1.def12 _).mp zero_isNatural
    rw [h0] at hm; exact not_mem_empty _ hm
  refine sch_DTConstrIndDef PeanoNat_nonempty hNATne (fun _ => ∅)
    (fun _ _ => (ORDINAL1.def12 _).mp zero_isNatural)
    (fun _ _ vals => plusOne vals)
    (fun nt rts vals hnt hder hvals => ?_)
  have hrts_fs : rts ∈ FINSEQ_1.finSeqs PeanoNat.carrier :=
    ((ZFMISC_1.th87).mp (PeanoNat.Rules_isRel _ hder)).2
  rcases (def2.2 nt rts hnt hrts_fs).mp hder with ⟨_, hr0 | hr1⟩
  · -- vals.1 ∈ NAT so plusOne vals ∈ NAT
    have hv1 : FUNCT_1.apply vals FUNCT_3.one ∈ NUMBERS.NAT := by
      by_cases h1 : FUNCT_3.one ∈ RELAT_1.dom vals
      · exact th2 hvals h1
      · rw [FUNCT_1.apply_of_not_mem h1]; exact (ORDINAL1.def12 _).mp zero_isNatural
    exact (ORDINAL1.def12 _).mp (NAT_1.add_isNatural ((ORDINAL1.def12 _).mpr hv1) one_isNatural)
  · have hv1 : FUNCT_1.apply vals FUNCT_3.one ∈ NUMBERS.NAT := by
      by_cases h1 : FUNCT_3.one ∈ RELAT_1.dom vals
      · exact th2 hvals h1
      · rw [FUNCT_1.apply_of_not_mem h1]; exact (ORDINAL1.def12 _).mp zero_isNatural
    exact (ORDINAL1.def12 _).mp (NAT_1.add_isNatural ((ORDINAL1.def12 _).mpr hv1) one_isNatural)

/-- Mizar `DTCONSTR:def 8`: `PN-to-NAT : Function of TS(PeanoNat), NAT`. -/
noncomputable def PNtoNAT : TarskiSet.{u} :=
  Classical.choose PNtoNAT_exists

theorem def8 :
    FUNCT_2.isFunctionOf PNtoNAT.{u} (TS PeanoNat.{u}) NUMBERS.NAT ∧
    (∀ t, t ∈ Terminals PeanoNat.{u} → FUNCT_1.apply PNtoNAT.{u} (TREES_4.rootTree t) = (∅ : TarskiSet.{u})) ∧
    (∀ nt ts, nt ∈ PeanoNat.{u}.carrier → FINSEQ_1.isFinSequenceOf (TS PeanoNat.{u}) ts →
      symDerives PeanoNat.{u} nt (TREES_3.roots ts) →
      FUNCT_1.apply PNtoNAT.{u} (TREES_4.joinDTree nt ts) = plusOne (RELAT_1.comp ts PNtoNAT.{u})) :=
  Classical.choose_spec PNtoNAT_exists.{u}

theorem NATtoPN_exists :
    ∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT (TS PeanoNat) ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = TREES_4.rootTree (∅ : TarskiSet.{u}) ∧
      ∀ n, ORDINAL1.isNatural n →
        FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = PNsucc (FUNCT_1.apply f n) := by
  have hTSne : TS PeanoNat ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ (def1 PeanoNat_nonempty).2.1 ∅
      (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl))
  have h0mem : TREES_4.rootTree (∅ : TarskiSet.{u}) ∈ TS PeanoNat :=
    (def1 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
  rcases NAT_1.sch_LambdaRecExD hTSne
      (A := TREES_4.rootTree (∅ : TarskiSet.{u}))
      (RecFun := fun _ y => if y ∈ TS PeanoNat then PNsucc y else TREES_4.rootTree (∅ : TarskiSet.{u}))
      h0mem
      (fun _ y _ hy => by rw [ite_eq_left hy]; exact PNsucc_mem_TS hy) with ⟨f, hf, hf0, hfstep⟩
  refine ⟨f, hf, hf0, fun n hn => ?_⟩
  have hfn : FUNCT_1.apply f n ∈ TS PeanoNat := by
    have hdom : n ∈ RELAT_1.dom f := (hf.2.1 hTSne).symm ▸ (ORDINAL1.def12 _).mp hn
    have hrng : FUNCT_1.apply f n ∈ RELAT_1.rng f := (FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hdom, rfl⟩
    rcases (RELAT_1.rng_iff f _).mp hrng with ⟨a, ha⟩
    exact ((ZFMISC_1.th87).mp (hf.1.2 _ ha)).2
  rw [hfstep n hn, ite_eq_left hfn]

/-- Mizar `DTCONSTR:def 10`: `NAT-to-PN : Function of NAT, TS(PeanoNat)`. -/
noncomputable def NATtoPN : TarskiSet.{u} :=
  Classical.choose NATtoPN_exists

theorem def10 :
    FUNCT_2.isFunctionOf NATtoPN.{u} NUMBERS.NAT (TS PeanoNat.{u}) ∧
    FUNCT_1.apply NATtoPN.{u} (∅ : TarskiSet.{u}) = TREES_4.rootTree (∅ : TarskiSet.{u}) ∧
    (∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply NATtoPN.{u} (n +ᶜ FUNCT_3.one) = PNsucc (FUNCT_1.apply NATtoPN.{u} n)) :=
  Classical.choose_spec NATtoPN_exists.{u}

private theorem peano_rule_inv {nt ts : TarskiSet.{u}}
    (hnt : nt ∈ PeanoNat.carrier) (hts : FINSEQ_1.isFinSequenceOf (TS PeanoNat) ts)
    (hder : symDerives PeanoNat nt (TREES_3.roots ts)) :
    nt = FUNCT_3.one ∧ ∃ x, x ∈ TS PeanoNat ∧ ts = FINSEQ_1.singletonSeq x := by
  have hrts_fs : TREES_3.roots ts ∈ FINSEQ_1.finSeqs PeanoNat.carrier :=
    ((ZFMISC_1.th87).mp (PeanoNat.Rules_isRel _ hder)).2
  rcases (def2.2 nt _ hnt hrts_fs).mp hder with ⟨rfl, hr0 | hr1⟩
  · have hlen1 : FINSEQ_1.len (TREES_3.roots ts) = FUNCT_3.one := by
      rw [hr0]; exact ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).1
    rcases th5 (TS_subset PeanoNat) hts hlen1 with ⟨x, _, hts_eq, hxTS⟩
    exact ⟨rfl, x, hxTS, hts_eq⟩
  · have hlen1 : FINSEQ_1.len (TREES_3.roots ts) = FUNCT_3.one := by
      rw [hr1]; exact ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).1
    rcases th5 (TS_subset PeanoNat) hts hlen1 with ⟨x, _, hts_eq, hxTS⟩
    exact ⟨rfl, x, hxTS, hts_eq⟩

private theorem apply_comp_singleton {f x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunctionLike f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (RELAT_1.comp (FINSEQ_1.singletonSeq x) f) FUNCT_3.one = FUNCT_1.apply f x := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have h1comp : FUNCT_3.one ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.singletonSeq x) f) :=
    (RELAT_1.dom_iff _ _).mpr ⟨FUNCT_1.apply f x, (RELAT_1.def8 _ f FUNCT_3.one _).mpr
      ⟨x, (FUNCT_1.th1 hs.1.2).mpr ⟨h1dom, ((FINSEQ_1.th40 hs).mp rfl).2.symm⟩,
          (FUNCT_1.th1 hf).mpr ⟨hx, rfl⟩⟩⟩
  rw [FUNCT_1.th12 hs.1.2 hf h1comp, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- Mizar `DTCONSTR:11`: `for pn ∈ TS(PeanoNat), pn = NAT-to-PN.(PN-to-NAT.pn)`. -/
theorem th11 {pn : TarskiSet.{u}} (hpn : pn ∈ TS PeanoNat) :
    pn = FUNCT_1.apply NATtoPN (FUNCT_1.apply PNtoNAT pn) := by
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) := (ORDINAL1.def12 _).mp zero_isNatural
    rw [h0] at hm; exact not_mem_empty _ hm
  exact sch_DTConstrInd PeanoNat_nonempty
    (fun t => t = FUNCT_1.apply NATtoPN (FUNCT_1.apply PNtoNAT t))
    (fun s hs => by
      have hs0 : s = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp (PeanoNat_Terminals ▸ hs)
      rw [def8.2.1 s hs, def10.2.1, hs0])
    (fun nt ts hnt hts hder ih => by
      rcases peano_rule_inv hnt hts hder with ⟨rfl, x, hxTS, rfl⟩
      have hx_rng : x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
        exact (TARSKI.def1 _ _).mpr rfl
      have hPNx_nat : ORDINAL1.isNatural (FUNCT_1.apply PNtoNAT x) := by
        have hdom : x ∈ RELAT_1.dom PNtoNAT := (def8.1.2.1 hNATne).symm ▸ hxTS
        have hrng : FUNCT_1.apply PNtoNAT x ∈ RELAT_1.rng PNtoNAT :=
          (FUNCT_1.def3 def8.1.1.1.2).mpr ⟨x, hdom, rfl⟩
        rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
        exact (ORDINAL1.def12 _).mpr ((ZFMISC_1.th87).mp (def8.1.1.2 _ ha)).2
      rw [def8.2.2 FUNCT_3.one (FINSEQ_1.singletonSeq x) hnt hts hder]
      unfold plusOne
      rw [apply_comp_singleton def8.1.1.1.2 ((def8.1.2.1 hNATne).symm ▸ hxTS), def10.2.2 _ hPNx_nat, ← ih x hx_rng]
      rfl)
    pn hpn

/-- Mizar `DTCONSTR:12`: `for n ∈ NAT, n = PN-to-NAT.(NAT-to-PN.n)`. -/
theorem th12 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n = FUNCT_1.apply PNtoNAT.{u} (FUNCT_1.apply NATtoPN.{u} n) := by
  have hTSne : TS PeanoNat.{u} ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ (def1 PeanoNat_nonempty).2.1 ∅
      (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl))
  have hP := NAT_1.sch_NatInd (fun k => k = FUNCT_1.apply PNtoNAT (FUNCT_1.apply NATtoPN k))
    (by
      rw [def10.2.1, def8.2.1 (∅ : TarskiSet.{u})
        (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)])
    (fun k hk ih => by
      have hfk : FUNCT_1.apply NATtoPN k ∈ TS PeanoNat := by
        have hdom : k ∈ RELAT_1.dom NATtoPN := (def10.1.2.1 hTSne).symm ▸ (ORDINAL1.def12 _).mp hk
        have hrng := (FUNCT_1.def3 def10.1.1.1.2).mpr ⟨k, hdom, rfl⟩
        rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
        exact ((ZFMISC_1.th87).mp (def10.1.1.2 _ ha)).2
      have hxDT := (TREES_3.def8_iff.mp (TS_subset PeanoNat _ hfk)).1
      have hroot : FUNCT_1.apply (FUNCT_1.apply NATtoPN k) (∅ : TarskiSet.{u}) ∈ PeanoNat.carrier :=
        hxDT.2 _ ((FUNCT_1.def3 hxDT.1.1.2).mpr ⟨∅, TREES_1.th22 hxDT.1.2, rfl⟩)
      have hs : FINSEQ_1.isFinSequenceOf (TS PeanoNat) (FINSEQ_1.singletonSeq (FUNCT_1.apply NATtoPN k)) := by
        refine ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => ?_⟩
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
        rw [(TARSKI.def1 _ y).mp hy]; exact hfk
      have hder : symDerives PeanoNat FUNCT_3.one
          (TREES_3.roots (FINSEQ_1.singletonSeq (FUNCT_1.apply NATtoPN k))) := by
        rw [th4 hxDT.1]
        rcases (TARSKI.def2 _ _ _).mp hroot with h0 | h1
        · rw [h0]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        · rw [h1]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
      rw [def10.2.2 k hk]; unfold PNsucc
      rw [def8.2.2 FUNCT_3.one _ ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)) hs hder]
      unfold plusOne
      have hNATne' : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        have hm : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) := (ORDINAL1.def12 _).mp zero_isNatural
        rw [h0] at hm; exact not_mem_empty _ hm
      rw [apply_comp_singleton def8.1.1.1.2 ((def8.1.2.1 hNATne').symm ▸ hfk), ← ih])
  exact hP n hn

/-! ## `Def11`–`Def16` and `Th13`–`Th18`: Traversals and Languages -/

theorem terminalStringFn_exists {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f (TS G) (FINSEQ_1.finSeqs (Terminals G)) ∧
      (∀ t, t ∈ Terminals G → FUNCT_1.apply f (TREES_4.rootTree t) = FINSEQ_1.singletonSeq t) ∧
      (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
        symDerives G nt (TREES_3.roots ts) →
        FUNCT_1.apply f (TREES_4.joinDTree nt ts) =
          PRE_POLY.FlattenSeq (Terminals G) (RELAT_1.comp ts f)) :=
  sch_DTConstrIndDef hGne
    (fun h0 => not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs (Terminals G)))
    (fun t => FINSEQ_1.singletonSeq t)
    (fun _ ht => LANG1.singleton_mem_finSeqs ht)
    (fun _ _ vals => PRE_POLY.FlattenSeq (Terminals G) vals)
    (fun _ _ _ _ _ hvals => PRE_POLY.FlattenSeq_mem hvals)

/-- Helper function `f : TS(G) → (Terminals G)*` underlying `TerminalString`. -/
noncomputable def terminalStringFn {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    TarskiSet.{u} :=
  Classical.choose (terminalStringFn_exists hGne)

/-- Mizar `DTCONSTR:def 11`: `TerminalString tsg`. -/
noncomputable def TerminalString {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (tsg : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (terminalStringFn hGne) tsg

theorem def11 {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (terminalStringFn hGne) (TS G) (FINSEQ_1.finSeqs (Terminals G)) ∧
    (∀ t, t ∈ Terminals G → TerminalString hGne (TREES_4.rootTree t) = FINSEQ_1.singletonSeq t) ∧
    (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      TerminalString hGne (TREES_4.joinDTree nt ts) =
        PRE_POLY.FlattenSeq (Terminals G) (RELAT_1.comp ts (terminalStringFn hGne))) :=
  Classical.choose_spec (terminalStringFn_exists hGne)

theorem preTraversalFn_exists {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f (TS G) (FINSEQ_1.finSeqs G.carrier) ∧
      (∀ t, t ∈ Terminals G → FUNCT_1.apply f (TREES_4.rootTree t) = FINSEQ_1.singletonSeq t) ∧
      (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
        symDerives G nt (TREES_3.roots ts) →
        FUNCT_1.apply f (TREES_4.joinDTree nt ts) =
          FINSEQ_1.singletonSeq nt ^ᶠ PRE_POLY.FlattenSeq G.carrier (RELAT_1.comp ts f)) :=
  sch_DTConstrIndDef hGne
    (fun h0 => not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs G.carrier))
    (fun t => FINSEQ_1.singletonSeq t)
    (fun t ht => LANG1.singleton_mem_finSeqs ((LANG1.def2 G t).mp ht).1)
    (fun nt _ vals => FINSEQ_1.singletonSeq nt ^ᶠ PRE_POLY.FlattenSeq G.carrier vals)
    (fun nt _ vals hnt _ hvals => by
      have h1 := (FINSEQ_1.def11 G.carrier _).mp (LANG1.singleton_mem_finSeqs hnt)
      have h2 := (FINSEQ_1.def11 G.carrier _).mp (PRE_POLY.FlattenSeq_mem hvals)
      exact (FINSEQ_1.def11 G.carrier _).mpr
        ⟨FINSEQ_1.concat_isFinSequence h1.1 h2.1,
         by rw [FINSEQ_1.th31 h1.1 h2.1]; exact XBOOLE_1.th8 h1.2 h2.2⟩)

noncomputable def preTraversalFn {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    TarskiSet.{u} :=
  Classical.choose (preTraversalFn_exists hGne)

/-- Mizar `DTCONSTR:def 12`: `PreTraversal tsg`. -/
noncomputable def PreTraversal {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (tsg : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (preTraversalFn hGne) tsg

theorem def12 {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (preTraversalFn hGne) (TS G) (FINSEQ_1.finSeqs G.carrier) ∧
    (∀ t, t ∈ Terminals G → PreTraversal hGne (TREES_4.rootTree t) = FINSEQ_1.singletonSeq t) ∧
    (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      PreTraversal hGne (TREES_4.joinDTree nt ts) =
        FINSEQ_1.singletonSeq nt ^ᶠ PRE_POLY.FlattenSeq G.carrier (RELAT_1.comp ts (preTraversalFn hGne))) :=
  Classical.choose_spec (preTraversalFn_exists hGne)

theorem postTraversalFn_exists {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f (TS G) (FINSEQ_1.finSeqs G.carrier) ∧
      (∀ t, t ∈ Terminals G → FUNCT_1.apply f (TREES_4.rootTree t) = FINSEQ_1.singletonSeq t) ∧
      (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
        symDerives G nt (TREES_3.roots ts) →
        FUNCT_1.apply f (TREES_4.joinDTree nt ts) =
          PRE_POLY.FlattenSeq G.carrier (RELAT_1.comp ts f) ^ᶠ FINSEQ_1.singletonSeq nt) :=
  sch_DTConstrIndDef hGne
    (fun h0 => not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs G.carrier))
    (fun t => FINSEQ_1.singletonSeq t)
    (fun t ht => LANG1.singleton_mem_finSeqs ((LANG1.def2 G t).mp ht).1)
    (fun nt _ vals => PRE_POLY.FlattenSeq G.carrier vals ^ᶠ FINSEQ_1.singletonSeq nt)
    (fun nt _ vals hnt _ hvals => by
      have h1 := (FINSEQ_1.def11 G.carrier _).mp (PRE_POLY.FlattenSeq_mem hvals)
      have h2 := (FINSEQ_1.def11 G.carrier _).mp (LANG1.singleton_mem_finSeqs hnt)
      exact (FINSEQ_1.def11 G.carrier _).mpr
        ⟨FINSEQ_1.concat_isFinSequence h1.1 h2.1,
         by rw [FINSEQ_1.th31 h1.1 h2.1]; exact XBOOLE_1.th8 h1.2 h2.2⟩)

noncomputable def postTraversalFn {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    TarskiSet.{u} :=
  Classical.choose (postTraversalFn_exists hGne)

/-- Mizar `DTCONSTR:def 13`: `PostTraversal tsg`. -/
noncomputable def PostTraversal {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (tsg : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (postTraversalFn hGne) tsg

theorem def13 {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (postTraversalFn hGne) (TS G) (FINSEQ_1.finSeqs G.carrier) ∧
    (∀ t, t ∈ Terminals G → PostTraversal hGne (TREES_4.rootTree t) = FINSEQ_1.singletonSeq t) ∧
    (∀ nt ts, nt ∈ G.carrier → FINSEQ_1.isFinSequenceOf (TS G) ts →
      symDerives G nt (TREES_3.roots ts) →
      PostTraversal hGne (TREES_4.joinDTree nt ts) =
        PRE_POLY.FlattenSeq G.carrier (RELAT_1.comp ts (postTraversalFn hGne)) ^ᶠ FINSEQ_1.singletonSeq nt) :=
  Classical.choose_spec (postTraversalFn_exists hGne)

/-- Mizar `DTCONSTR:def 14`: `TerminalLanguage nt`. -/
noncomputable def TerminalLanguage {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (nt : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FINSEQ_1.finSeqs (Terminals G))
    (fun s => ∃ tsg, tsg ∈ TS G ∧ FUNCT_1.apply tsg (∅ : TarskiSet.{u}) = nt ∧
      s = TerminalString hGne tsg)

/-- Mizar `DTCONSTR:def 15`: `PreTraversalLanguage nt`. -/
noncomputable def PreTraversalLanguage {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (nt : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FINSEQ_1.finSeqs G.carrier)
    (fun s => ∃ tsg, tsg ∈ TS G ∧ FUNCT_1.apply tsg (∅ : TarskiSet.{u}) = nt ∧
      s = PreTraversal hGne tsg)

/-- Mizar `DTCONSTR:def 16`: `PostTraversalLanguage nt`. -/
noncomputable def PostTraversalLanguage {G : DTConstrStr.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (nt : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FINSEQ_1.finSeqs G.carrier)
    (fun s => ∃ tsg, tsg ∈ TS G ∧ FUNCT_1.apply tsg (∅ : TarskiSet.{u}) = nt ∧
      s = PostTraversal hGne tsg)

private theorem comp_singleton_eq {f x D1 D2 : TarskiSet.{u}}
    (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f D1 D2) (hx : x ∈ D1) :
    RELAT_1.comp (FINSEQ_1.singletonSeq x) f = FINSEQ_1.singletonSeq (FUNCT_1.apply f x) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have hs' := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply f x)
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have hcomp_fs := (FINSEQ_1.def11 D2 _).mp
    (LANG1.comp_mem_finSeqs hD2 hf (LANG1.singleton_mem_finSeqs hx))
  have hdom : RELAT_1.dom (RELAT_1.comp (FINSEQ_1.singletonSeq x) f) =
      RELAT_1.dom (FINSEQ_1.singletonSeq (FUNCT_1.apply f x)) := by
    apply TARSKI.extensionality; intro i
    rw [RELAT_1.dom_iff, ((FINSEQ_1.th38 hs').mp rfl).1, FINSEQ_1.th2.1, TARSKI.def1]
    constructor
    · rintro ⟨y, hy⟩
      rcases (RELAT_1.def8 _ f i y).mp hy with ⟨z, hiz, _⟩
      have hi : i ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := (RELAT_1.dom_iff _ _).mpr ⟨z, hiz⟩
      rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1] at hi
      exact (TARSKI.def1 _ i).mp hi
    · rintro rfl
      have hxdom : x ∈ RELAT_1.dom f := (hf.2.1 hD2).symm ▸ hx
      exact ⟨FUNCT_1.apply f x, (RELAT_1.def8 _ f FUNCT_3.one _).mpr
        ⟨x, (FUNCT_1.th1 hs.1.2).mpr ⟨h1dom, ((FINSEQ_1.th40 hs).mp rfl).2.symm⟩,
            (FUNCT_1.th1 hf.1.1.2).mpr ⟨hxdom, rfl⟩⟩⟩
  refine FUNCT_1.th2 hcomp_fs.1.1 hs'.1 hdom fun i hi => ?_
  have hi1 : i = FUNCT_3.one := by
    rw [hdom, ((FINSEQ_1.th38 hs').mp rfl).1, FINSEQ_1.th2.1] at hi
    exact (TARSKI.def1 _ i).mp hi
  rw [hi1, apply_comp_singleton hf.1.1.2 ((hf.2.1 hD2).symm ▸ hx), ((FINSEQ_1.th40 hs').mp rfl).2]

/-- Mizar `DTCONSTR:13` (`Th13`): for `t ∈ TS PeanoNat`, `TerminalString t = <*0*>`. -/
theorem th13 {t : TarskiSet.{u}} (ht : t ∈ TS PeanoNat) :
    TerminalString PeanoNat_nonempty t = FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) := by
  have hTne : FINSEQ_1.finSeqs (Terminals PeanoNat) ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs _)
  exact sch_DTConstrInd PeanoNat_nonempty
    (fun z => TerminalString PeanoNat_nonempty z = FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}))
    (fun s hs => by
      have hs0 : s = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp (PeanoNat_Terminals ▸ hs)
      rw [(def11 PeanoNat_nonempty).2.1 s hs, hs0])
    (fun nt ts hnt hts hder ih => by
      rcases peano_rule_inv hnt hts hder with ⟨rfl, x, hxTS, rfl⟩
      have hx_rng : x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
        exact (TARSKI.def1 _ _).mpr rfl
      rw [(def11 PeanoNat_nonempty).2.2 FUNCT_3.one _ hnt hts hder,
          comp_singleton_eq hTne (def11 PeanoNat_nonempty).1 hxTS]
      change PRE_POLY.FlattenSeq (Terminals PeanoNat)
        (FINSEQ_1.singletonSeq (TerminalString PeanoNat_nonempty x)) = _
      rw [ih x hx_rng]
      exact PRE_POLY.th1 (LANG1.singleton_mem_finSeqs
        (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)))
    t ht

/-- Mizar `DTCONSTR:14`: for every `nt ∈ PeanoNat`, `TerminalLanguage nt = {<*0*>}`. -/
theorem th14 {nt : TarskiSet.{u}} (hnt : nt ∈ PeanoNat.carrier) :
    TerminalLanguage PeanoNat_nonempty nt = TARSKI.singleton (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) := by
  apply TARSKI.extensionality; intro s
  unfold TerminalLanguage; rw [AXIOMS.sep_iff, TARSKI.def1]
  constructor
  · rintro ⟨_, tsg, htsg, _, rfl⟩; exact th13 htsg
  · rintro rfl
    refine ⟨LANG1.singleton_mem_finSeqs (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl), ?_⟩
    rcases (TARSKI.def2 _ _ _).mp hnt with rfl | rfl
    · have h0 : TREES_4.rootTree (∅ : TarskiSet.{u}) ∈ TS PeanoNat :=
        (def1 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
      exact ⟨TREES_4.rootTree (∅ : TarskiSet.{u}), h0, (TREES_4.th3 _).2, (th13 h0).symm⟩
    · have h0 : TREES_4.rootTree (∅ : TarskiSet.{u}) ∈ TS PeanoNat :=
        (def1 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
      have h1 : PNsucc (TREES_4.rootTree (∅ : TarskiSet.{u})) ∈ TS PeanoNat := PNsucc_mem_TS h0
      have hdt : TREES_3.isDTreeYielding (FINSEQ_1.singletonSeq (TREES_4.rootTree (∅ : TarskiSet.{u}))) :=
        finSeqOf_FinTrees_isDTreeYielding (TS_subset PeanoNat)
          ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => by
            rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
            rw [(TARSKI.def1 _ y).mp hy]; exact h0⟩
      exact ⟨PNsucc (TREES_4.rootTree (∅ : TarskiSet.{u})), h1,
        (TREES_4.def4 (FINSEQ_1.singletonSeq_isFinSequence _) hdt).2.2.1, (th13 h1).symm⟩

/-- Helper: constant FinSequence `n |-> x = FUNCOP_1.mapsTo (FINSEQ_1.Seg n) x`. -/
noncomputable def constSeq (n x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo (FINSEQ_1.Seg n) x

private theorem constSeq_zero (x : TarskiSet.{u}) : constSeq (∅ : TarskiSet.{u}) x = (∅ : TarskiSet.{u}) := by
  have hfun := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg (∅ : TarskiSet.{u})) x
  have hseg0 : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    have h := FINSEQ_1.def3 FINSEQ_1.empty_isFinSequence
    rw [FINSEQ_1.len_empty, dom_empty_eq] at h; exact h
  exact RELAT_1.th41 hfun.1 (Or.inl ((FUNCOP_1.th13 _ x).1.trans hseg0))

private theorem constSeq_isFinSequence {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.isFinSequence (constSeq n x) ∧ FINSEQ_1.len (constSeq n x) = n ∧
    ∀ i, i ∈ FINSEQ_1.Seg n → FUNCT_1.apply (constSeq n x) i = x := by
  have hfun := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg n) x
  have hdom := (FUNCOP_1.th13 (FINSEQ_1.Seg n) x).1
  have hfs : FINSEQ_1.isFinSequence (constSeq n x) := ⟨hfun, n, hn, hdom⟩
  have hlen : FINSEQ_1.len (constSeq n x) = n :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hn ((FINSEQ_1.def3 hfs).trans hdom)
  exact ⟨hfs, hlen, fun _ hi => FUNCOP_1.th7 hi⟩

private theorem singleton_concat_constSeq {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.singletonSeq x ^ᶠ constSeq n x = constSeq (n +ᶜ FUNCT_3.one) x := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have hc := constSeq_isFinSequence (x := x) hn
  have hcp := constSeq_isFinSequence (x := x) (NAT_1.add_isNatural hn one_isNatural)
  have hlen : FINSEQ_1.len (FINSEQ_1.singletonSeq x ^ᶠ constSeq n x) = n +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hs hc.1, ((FINSEQ_1.th40 hs).mp rfl).1, hc.2.1,
        XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hn)]
  refine FINSEQ_1.th14 (FINSEQ_1.concat_isFinSequence hs hc.1) hcp.1 (hlen.trans hcp.2.1.symm)
    fun i hi h1i hile => ?_
  rw [hlen] at hile
  have hiseg : i ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) := (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  rw [hcp.2.2 i hiseg]
  by_cases hi1 : i = FUNCT_3.one
  · rw [hi1]
    have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
      rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
    rw [(FINSEQ_1.def7 hs hc.1).2.1 FUNCT_3.one h1dom, ((FINSEQ_1.th40 hs).mp rfl).2]
  · rcases NAT_1.th6 hi with rfl | ⟨k, hk, rfl⟩
    · exact absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal one_isNatural))
        (XREAL_0.real_isExtReal (nat_isReal zero_isNatural)) h1i (NAT_1.th2 one_isNatural)) zero_ne_one.symm
    · have hk_ne : k ≠ (∅ : TarskiSet.{u}) := fun h0 => hi1 (by
        rw [h0, XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex one_isNatural)]
        have h0r : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp (nat_isReal zero_isNatural)
        rcases ARYTM_0.th9 (nat_isComplex one_isNatural) with ⟨r, t, hr, ht, hrt⟩
        rw [hrt, XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr ht h0r h0r,
            ARYTM_0.th11 hr h0r rfl, ARYTM_0.th11 ht h0r rfl])
      have h1k : FUNCT_3.one ≤ᵉ k := by
        rcases NAT_1.th6 hk with rfl | ⟨m, hm, rfl⟩
        · exact absurd rfl hk_ne
        · exact XREAL_1.th31 (nat_isReal hm) (nat_isReal one_isNatural) (NAT_1.th2 hm)
      have hkn : k ≤ᵉ n := (XREAL_1.th6 (nat_isReal hk) (nat_isReal hn) (nat_isReal one_isNatural)).mpr hile
      have hkseg : k ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hk).mpr ⟨h1k, hkn⟩
      have hkdom : k ∈ RELAT_1.dom (constSeq n x) := (FUNCOP_1.th13 (FINSEQ_1.Seg n) x).1.symm ▸ hkseg
      rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural),
          ← ((FINSEQ_1.th40 hs).mp rfl).1, (FINSEQ_1.def7 hs hc.1).2.2 k hkdom, hc.2.2 k hkseg]

private theorem constSeq_concat_singleton {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    constSeq n x ^ᶠ FINSEQ_1.singletonSeq x = constSeq (n +ᶜ FUNCT_3.one) x := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have hc := constSeq_isFinSequence (x := x) hn
  have hcp := constSeq_isFinSequence (x := x) (NAT_1.add_isNatural hn one_isNatural)
  have hlen : FINSEQ_1.len (constSeq n x ^ᶠ FINSEQ_1.singletonSeq x) = n +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hc.1 hs, hc.2.1, ((FINSEQ_1.th40 hs).mp rfl).1]
  refine FINSEQ_1.th14 (FINSEQ_1.concat_isFinSequence hc.1 hs) hcp.1 (hlen.trans hcp.2.1.symm)
    fun i hi h1i hile => ?_
  rw [hlen] at hile
  have hiseg : i ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) := (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  rw [hcp.2.2 i hiseg]
  by_cases hin : i = n +ᶜ FUNCT_3.one
  · rw [hin]
    have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
      rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
    have heq := (FINSEQ_1.def7 hc.1 hs).2.2 FUNCT_3.one h1dom
    rw [hc.2.1] at heq
    rw [heq, ((FINSEQ_1.th40 hs).mp rfl).2]
  · have hinle : i ≤ᵉ n := (NAT_1.th13 hi hn).mp ⟨hile, hin⟩
    have hiseg' : i ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hi).mpr ⟨h1i, hinle⟩
    have hidom : i ∈ RELAT_1.dom (constSeq n x) := (FUNCOP_1.th13 (FINSEQ_1.Seg n) x).1.symm ▸ hiseg'
    rw [(FINSEQ_1.def7 hc.1 hs).2.1 i hidom, hc.2.2 i hiseg']

private theorem height_rootTree (x : TarskiSet.{u}) :
    TREES_1.height (RELAT_1.dom (TREES_4.rootTree x)) = (∅ : TarskiSet.{u}) := by
  rw [(TREES_4.th3 x).1]
  exact TREES_1.th42

private theorem height_PNsucc {x : TarskiSet.{u}} (hx : x ∈ TS PeanoNat) :
    TREES_1.height (RELAT_1.dom (PNsucc x)) = TREES_1.height (RELAT_1.dom x) +ᶜ FUNCT_3.one := by
  have hxFT := TREES_3.def8_iff.mp (TS_subset PeanoNat x hx)
  have h13 := TREES_4.th13 (x := FUNCT_3.one) hxFT.1.1
  change TREES_1.height (RELAT_1.dom (TREES_4.joinDTree1 FUNCT_3.one x)) = _
  rw [h13]
  exact TREES_3.th80 hxFT.2 hxFT.1.1.2

/-- Mizar `DTCONSTR:15` (`Th15`): `PreTraversal t = (height (dom t) |-> 1) ^ <*0*>` for `t ∈ TS PeanoNat`. -/
theorem th15 {t : TarskiSet.{u}} (ht : t ∈ TS PeanoNat) :
    PreTraversal PeanoNat_nonempty t =
      constSeq (TREES_1.height (RELAT_1.dom t)) FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) := by
  have hGstar : FINSEQ_1.finSeqs PeanoNat.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs _)
  exact sch_DTConstrInd PeanoNat_nonempty
    (fun z => PreTraversal PeanoNat_nonempty z =
      constSeq (TREES_1.height (RELAT_1.dom z)) FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}))
    (fun s hs => by
      have hs0 : s = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp (PeanoNat_Terminals ▸ hs)
      rw [(def12 PeanoNat_nonempty).2.1 s hs, height_rootTree, constSeq_zero,
          (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).2, hs0])
    (fun nt ts hnt hts hder ih => by
      rcases peano_rule_inv hnt hts hder with ⟨rfl, x, hxTS, rfl⟩
      have hx_rng : x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
        exact (TARSKI.def1 _ _).mpr rfl
      have hxFT := TREES_3.def8_iff.mp (TS_subset PeanoNat x hxTS)
      have hhN : ORDINAL1.isNatural (TREES_1.height (RELAT_1.dom x)) :=
        (TREES_1.def12_spec hxFT.1.1.2 hxFT.2).1
      rw [(def12 PeanoNat_nonempty).2.2 FUNCT_3.one _ hnt hts hder,
          comp_singleton_eq hGstar (def12 PeanoNat_nonempty).1 hxTS]
      have hpx_mem : PreTraversal PeanoNat_nonempty x ∈ FINSEQ_1.finSeqs PeanoNat.carrier := by
        have hdom : x ∈ RELAT_1.dom (preTraversalFn PeanoNat_nonempty) :=
          ((def12 PeanoNat_nonempty).1.2.1 hGstar).symm ▸ hxTS
        have hrng := (FUNCT_1.def3 (def12 PeanoNat_nonempty).1.1.1.2).mpr ⟨x, hdom, rfl⟩
        rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
        exact ((ZFMISC_1.th87).mp ((def12 PeanoNat_nonempty).1.1.2 _ ha)).2
      change FINSEQ_1.singletonSeq FUNCT_3.one ^ᶠ
        PRE_POLY.FlattenSeq PeanoNat.carrier (FINSEQ_1.singletonSeq (PreTraversal PeanoNat_nonempty x)) =
        constSeq (TREES_1.height (RELAT_1.dom (PNsucc x))) FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq ∅
      rw [PRE_POLY.th1 hpx_mem, ih x hx_rng, height_PNsucc hxTS,
          ← FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one)
            (constSeq_isFinSequence (x := FUNCT_3.one) hhN).1
            (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})),
          singleton_concat_constSeq hhN])
    t ht

/-- Mizar `DTCONSTR:16`: `PreTraversalLanguage` of `0` and `1` in `PeanoNat`. -/
theorem th16 :
    PreTraversalLanguage PeanoNat_nonempty.{u} (∅ : TarskiSet.{u}) =
      TARSKI.singleton (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) ∧
    ∀ s, s ∈ PreTraversalLanguage PeanoNat_nonempty.{u} FUNCT_3.one ↔
      ∃ n, ORDINAL1.isNatural n ∧ n ≠ (∅ : TarskiSet.{u}) ∧
        s = constSeq n FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) := by
  constructor
  · apply TARSKI.extensionality; intro s
    unfold PreTraversalLanguage; rw [AXIOMS.sep_iff, TARSKI.def1]
    constructor
    · rintro ⟨_, tsg, htsg, hrt, rfl⟩
      have htsg0 := th9 PeanoNat_nonempty htsg
        (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl) hrt
      rw [htsg0, (def12 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)]
    · rintro rfl
      have h0TS : TREES_4.rootTree (∅ : TarskiSet.{u}) ∈ TS PeanoNat :=
        (def1 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
      exact ⟨LANG1.singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)),
        TREES_4.rootTree (∅ : TarskiSet.{u}), h0TS, (TREES_4.th3 _).2,
        ((def12 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)).symm⟩
  · intro s
    unfold PreTraversalLanguage; rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨_, tsg, htsg, hrt, rfl⟩
      rcases th10 PeanoNat_nonempty htsg
        (PeanoNat_NonTerminals.symm ▸ (TARSKI.def1 _ _).mpr rfl) hrt with ⟨ts, hts, rfl, hder⟩
      rcases peano_rule_inv ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)) hts hder with ⟨_, x, hxTS, rfl⟩
      have hxFT := TREES_3.def8_iff.mp (TS_subset PeanoNat x hxTS)
      have hhN := (TREES_1.def12_spec hxFT.1.1.2 hxFT.2).1
      have hne0 : TREES_1.height (RELAT_1.dom x) +ᶜ FUNCT_3.one ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        have h1le : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
          h0 ▸ XREAL_1.th31 (nat_isReal hhN) (nat_isReal one_isNatural) (NAT_1.th2 hhN)
        exact zero_ne_one (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal zero_isNatural))
          (XREAL_0.real_isExtReal (nat_isReal one_isNatural)) (NAT_1.th2 one_isNatural) h1le)
      refine ⟨TREES_1.height (RELAT_1.dom x) +ᶜ FUNCT_3.one,
        NAT_1.add_isNatural hhN one_isNatural, hne0, ?_⟩
      rw [th15 htsg]; exact congrArg (fun k => constSeq k FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq ∅) (height_PNsucc hxTS)
    · rintro ⟨n, hn, hne0, rfl⟩
      rcases NAT_1.th6 hn with rfl | ⟨k, hk, rfl⟩
      · exact absurd rfl hne0
      · have hTSne : TS PeanoNat ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          not_mem_empty _ (h0 ▸ (def1 PeanoNat_nonempty).2.1 ∅
            (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl))
        have hheight_nat : ∀ m, ORDINAL1.isNatural m →
            TREES_1.height (RELAT_1.dom (FUNCT_1.apply NATtoPN m)) = m := by
          exact NAT_1.sch_NatInd (fun m => TREES_1.height (RELAT_1.dom (FUNCT_1.apply NATtoPN m)) = m)
            (by rw [def10.2.1]; exact height_rootTree _)
            (fun m hm ihm => by
              have hfm : FUNCT_1.apply NATtoPN m ∈ TS PeanoNat := by
                have hdom : m ∈ RELAT_1.dom NATtoPN := (def10.1.2.1 hTSne).symm ▸ (ORDINAL1.def12 _).mp hm
                have hrng := (FUNCT_1.def3 def10.1.1.1.2).mpr ⟨m, hdom, rfl⟩
                rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
                exact ((ZFMISC_1.th87).mp (def10.1.1.2 _ ha)).2
              rw [def10.2.2 m hm, height_PNsucc hfm, ihm])
        have hfk : FUNCT_1.apply NATtoPN k ∈ TS PeanoNat := by
          have hdom : k ∈ RELAT_1.dom NATtoPN := (def10.1.2.1 hTSne).symm ▸ (ORDINAL1.def12 _).mp hk
          have hrng := (FUNCT_1.def3 def10.1.1.1.2).mpr ⟨k, hdom, rfl⟩
          rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
          exact ((ZFMISC_1.th87).mp (def10.1.1.2 _ ha)).2
        let t := PNsucc (FUNCT_1.apply NATtoPN k)
        have htTS : t ∈ TS PeanoNat := PNsucc_mem_TS hfk
        have hdt : TREES_3.isDTreeYielding (FINSEQ_1.singletonSeq (FUNCT_1.apply NATtoPN k)) :=
          finSeqOf_FinTrees_isDTreeYielding (TS_subset PeanoNat)
            ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => by
              rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
              rw [(TARSKI.def1 _ y).mp hy]; exact hfk⟩
        have hrt : FUNCT_1.apply t (∅ : TarskiSet.{u}) = FUNCT_3.one :=
          (TREES_4.def4 (FINSEQ_1.singletonSeq_isFinSequence _) hdt).2.2.1
        have hpre : PreTraversal PeanoNat_nonempty t =
            constSeq (k +ᶜ FUNCT_3.one) FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) := by
          rw [th15 htTS, height_PNsucc hfk, hheight_nat k hk]
        have hmem : constSeq (k +ᶜ FUNCT_3.one) FUNCT_3.one ^ᶠ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ∈
            FINSEQ_1.finSeqs PeanoNat.carrier := by
          rw [← hpre]
          have hGstar : FINSEQ_1.finSeqs PeanoNat.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs _)
          have hdom : t ∈ RELAT_1.dom (preTraversalFn PeanoNat_nonempty) :=
            ((def12 PeanoNat_nonempty).1.2.1 hGstar).symm ▸ htTS
          have hrng := (FUNCT_1.def3 (def12 PeanoNat_nonempty).1.1.1.2).mpr ⟨t, hdom, rfl⟩
          rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
          exact ((ZFMISC_1.th87).mp ((def12 PeanoNat_nonempty).1.1.2 _ ha)).2
        exact ⟨hmem, t, htTS, hrt, hpre.symm⟩

/-- Mizar `DTCONSTR:17` (`Th17`): `PostTraversal t = <*0*> ^ (height (dom t) |-> 1)` for `t ∈ TS PeanoNat`. -/
theorem th17 {t : TarskiSet.{u}} (ht : t ∈ TS PeanoNat) :
    PostTraversal PeanoNat_nonempty t =
      FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ^ᶠ constSeq (TREES_1.height (RELAT_1.dom t)) FUNCT_3.one := by
  have hGstar : FINSEQ_1.finSeqs PeanoNat.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs _)
  exact sch_DTConstrInd PeanoNat_nonempty
    (fun z => PostTraversal PeanoNat_nonempty z =
      FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ^ᶠ constSeq (TREES_1.height (RELAT_1.dom z)) FUNCT_3.one)
    (fun s hs => by
      have hs0 : s = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp (PeanoNat_Terminals ▸ hs)
      rw [(def13 PeanoNat_nonempty).2.1 s hs, height_rootTree, constSeq_zero,
          (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).1, hs0])
    (fun nt ts hnt hts hder ih => by
      rcases peano_rule_inv hnt hts hder with ⟨rfl, x, hxTS, rfl⟩
      have hx_rng : x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
        exact (TARSKI.def1 _ _).mpr rfl
      have hxFT := TREES_3.def8_iff.mp (TS_subset PeanoNat x hxTS)
      have hhN := (TREES_1.def12_spec hxFT.1.1.2 hxFT.2).1
      rw [(def13 PeanoNat_nonempty).2.2 FUNCT_3.one _ hnt hts hder,
          comp_singleton_eq hGstar (def13 PeanoNat_nonempty).1 hxTS]
      have hpx_mem : PostTraversal PeanoNat_nonempty x ∈ FINSEQ_1.finSeqs PeanoNat.carrier := by
        have hdom : x ∈ RELAT_1.dom (postTraversalFn PeanoNat_nonempty) :=
          ((def13 PeanoNat_nonempty).1.2.1 hGstar).symm ▸ hxTS
        have hrng := (FUNCT_1.def3 (def13 PeanoNat_nonempty).1.1.1.2).mpr ⟨x, hdom, rfl⟩
        rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
        exact ((ZFMISC_1.th87).mp ((def13 PeanoNat_nonempty).1.1.2 _ ha)).2
      change PRE_POLY.FlattenSeq PeanoNat.carrier (FINSEQ_1.singletonSeq (PostTraversal PeanoNat_nonempty x)) ^ᶠ
        FINSEQ_1.singletonSeq FUNCT_3.one =
        FINSEQ_1.singletonSeq ∅ ^ᶠ constSeq (TREES_1.height (RELAT_1.dom (PNsucc x))) FUNCT_3.one
      rw [PRE_POLY.th1 hpx_mem, ih x hx_rng, height_PNsucc hxTS,
          FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))
            (constSeq_isFinSequence (x := FUNCT_3.one) hhN).1
            (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one),
          constSeq_concat_singleton hhN])
    t ht

/-- Mizar `DTCONSTR:18`: `PostTraversalLanguage` of `0` and `1` in `PeanoNat`. -/
theorem th18 :
    PostTraversalLanguage PeanoNat_nonempty.{u} (∅ : TarskiSet.{u}) =
      TARSKI.singleton (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) ∧
    ∀ s, s ∈ PostTraversalLanguage PeanoNat_nonempty.{u} FUNCT_3.one ↔
      ∃ n, ORDINAL1.isNatural n ∧ n ≠ (∅ : TarskiSet.{u}) ∧
        s = FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ^ᶠ constSeq n FUNCT_3.one := by
  constructor
  · apply TARSKI.extensionality; intro s
    unfold PostTraversalLanguage; rw [AXIOMS.sep_iff, TARSKI.def1]
    constructor
    · rintro ⟨_, tsg, htsg, hrt, rfl⟩
      have htsg0 := th9 PeanoNat_nonempty htsg
        (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl) hrt
      rw [htsg0, (def13 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)]
    · rintro rfl
      have h0TS : TREES_4.rootTree (∅ : TarskiSet.{u}) ∈ TS PeanoNat :=
        (def1 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)
      exact ⟨LANG1.singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)),
        TREES_4.rootTree (∅ : TarskiSet.{u}), h0TS, (TREES_4.th3 _).2,
        ((def13 PeanoNat_nonempty).2.1 ∅ (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl)).symm⟩
  · intro s
    unfold PostTraversalLanguage; rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨_, tsg, htsg, hrt, rfl⟩
      rcases th10 PeanoNat_nonempty htsg
        (PeanoNat_NonTerminals.symm ▸ (TARSKI.def1 _ _).mpr rfl) hrt with ⟨ts, hts, rfl, hder⟩
      rcases peano_rule_inv ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)) hts hder with ⟨_, x, hxTS, rfl⟩
      have hxFT := TREES_3.def8_iff.mp (TS_subset PeanoNat x hxTS)
      have hhN := (TREES_1.def12_spec hxFT.1.1.2 hxFT.2).1
      have hne0 : TREES_1.height (RELAT_1.dom x) +ᶜ FUNCT_3.one ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        have h1le : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
          h0 ▸ XREAL_1.th31 (nat_isReal hhN) (nat_isReal one_isNatural) (NAT_1.th2 hhN)
        exact zero_ne_one (XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal zero_isNatural))
          (XREAL_0.real_isExtReal (nat_isReal one_isNatural)) (NAT_1.th2 one_isNatural) h1le)
      refine ⟨TREES_1.height (RELAT_1.dom x) +ᶜ FUNCT_3.one,
        NAT_1.add_isNatural hhN one_isNatural, hne0, ?_⟩
      rw [th17 htsg]; exact congrArg (fun k => FINSEQ_1.singletonSeq ∅ ^ᶠ constSeq k FUNCT_3.one) (height_PNsucc hxTS)
    · rintro ⟨n, hn, hne0, rfl⟩
      rcases NAT_1.th6 hn with rfl | ⟨k, hk, rfl⟩
      · exact absurd rfl hne0
      · have hTSne : TS PeanoNat ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          not_mem_empty _ (h0 ▸ (def1 PeanoNat_nonempty).2.1 ∅
            (PeanoNat_Terminals.symm ▸ (TARSKI.def1 _ _).mpr rfl))
        have hheight_nat : ∀ m, ORDINAL1.isNatural m →
            TREES_1.height (RELAT_1.dom (FUNCT_1.apply NATtoPN m)) = m :=
          NAT_1.sch_NatInd (fun m => TREES_1.height (RELAT_1.dom (FUNCT_1.apply NATtoPN m)) = m)
            (by rw [def10.2.1]; exact height_rootTree _)
            (fun m hm ihm => by
              have hfm : FUNCT_1.apply NATtoPN m ∈ TS PeanoNat := by
                have hdom : m ∈ RELAT_1.dom NATtoPN := (def10.1.2.1 hTSne).symm ▸ (ORDINAL1.def12 _).mp hm
                have hrng := (FUNCT_1.def3 def10.1.1.1.2).mpr ⟨m, hdom, rfl⟩
                rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
                exact ((ZFMISC_1.th87).mp (def10.1.1.2 _ ha)).2
              rw [def10.2.2 m hm, height_PNsucc hfm, ihm])
        have hfk : FUNCT_1.apply NATtoPN k ∈ TS PeanoNat := by
          have hdom : k ∈ RELAT_1.dom NATtoPN := (def10.1.2.1 hTSne).symm ▸ (ORDINAL1.def12 _).mp hk
          have hrng := (FUNCT_1.def3 def10.1.1.1.2).mpr ⟨k, hdom, rfl⟩
          rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
          exact ((ZFMISC_1.th87).mp (def10.1.1.2 _ ha)).2
        let t := PNsucc (FUNCT_1.apply NATtoPN k)
        have htTS : t ∈ TS PeanoNat := PNsucc_mem_TS hfk
        have hdt : TREES_3.isDTreeYielding (FINSEQ_1.singletonSeq (FUNCT_1.apply NATtoPN k)) :=
          finSeqOf_FinTrees_isDTreeYielding (TS_subset PeanoNat)
            ⟨FINSEQ_1.singletonSeq_isFinSequence _, fun y hy => by
              rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hy
              rw [(TARSKI.def1 _ y).mp hy]; exact hfk⟩
        have hrt : FUNCT_1.apply t (∅ : TarskiSet.{u}) = FUNCT_3.one :=
          (TREES_4.def4 (FINSEQ_1.singletonSeq_isFinSequence _) hdt).2.2.1
        have hpost : PostTraversal PeanoNat_nonempty t =
            FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ^ᶠ constSeq (k +ᶜ FUNCT_3.one) FUNCT_3.one := by
          rw [th17 htTS, height_PNsucc hfk, hheight_nat k hk]
        have hmem : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ^ᶠ constSeq (k +ᶜ FUNCT_3.one) FUNCT_3.one ∈
            FINSEQ_1.finSeqs PeanoNat.carrier := by
          rw [← hpost]
          have hGstar : FINSEQ_1.finSeqs PeanoNat.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            not_mem_empty _ (h0 ▸ LANG1.empty_mem_finSeqs _)
          have hdom : t ∈ RELAT_1.dom (postTraversalFn PeanoNat_nonempty) :=
            ((def13 PeanoNat_nonempty).1.2.1 hGstar).symm ▸ htTS
          have hrng := (FUNCT_1.def3 (def13 PeanoNat_nonempty).1.1.1.2).mpr ⟨t, hdom, rfl⟩
          rcases (RELAT_1.rng_iff _ _).mp hrng with ⟨a, ha⟩
          exact ((ZFMISC_1.th87).mp ((def13 PeanoNat_nonempty).1.1.2 _ ha)).2
        exact ⟨hmem, t, htTS, hrt, hpost.symm⟩

end DTCONSTR

