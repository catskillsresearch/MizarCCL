/-
Copyright (c) 1993-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/unialg_2.miz`.
Authors: Jaroslaw Kotowicz, Beata Madras, Malgorzata Korolkiewicz (Mizar),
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
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.SETFAM_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.LATTICES
public import MizarCCL.BINOP_1
public import MizarCCL.MARGREL1
public import MizarCCL.UNIALG_1

/-!
# Subalgebras of Universal Algebra

1–1 Lean 4 translation of Mizar article `UNIALG_2`
(`vendor/mml/unialg_2.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 228 in `mizarccl_translation_order.yaml`).

Covers:
- All 17 definitions (`def1` `areSimilar`, `def2` `Operations`, `def3` `isClosedOn`,
  `def4` `isOpersClosed`, `def5` `opRestrict` `o/.A`, `def6` `Opers(U0, A)`,
  `def7` `isSubAlgebra`, `def8` `UniAlgSetClosed`, `def9` `meetSubAlg` `U1 /\ U2`,
  `def10` `Constants`, `def11` `isWithConstOp`, `def12` `GenUnivAlg`,
  `def13` `joinSubAlg` `U1 "\/" U2`, `def14` `Sub`, `def15` `UniAlg_join`,
  `def16` `UniAlg_meet`, `def17` `UnSubAlLattice`);
- Modes `isPFuncsDomHQN`, `isPartFuncOf`, `isOperation`;
- All 27 numbered theorems (`th1`–`th27`, 0 canceled) and all cluster registrations.
-/

@[expose] public section

universe u

namespace UNIALG_2

attribute [local instance] Classical.propDecidable

open TarskiSet UNIALG_1
open scoped XBOOLE_0

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ hno, fun hx => (not_mem_empty x hx).elim⟩)

private theorem UAStr_eq {U1 U2 : UAStr.{u}}
    (hc : U1.carrier = U2.carrier) (ho : U1.charact = U2.charact) : U1 = U2 := by
  cases U1 with
  | mk os1 ch1 h1 =>
    cases U2 with
    | mk os2 ch2 h2 =>
      cases os1; cases os2
      simp only at hc ho
      subst hc; subst ho; rfl


private theorem dom_empty_eq : RELAT_1.dom (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun x =>
    ⟨fun hx => by rcases (RELAT_1.dom_iff _ _).mp hx with ⟨_, hy⟩; exact (not_mem_empty _ hy).elim,
     fun hx => (not_mem_empty x hx).elim⟩

private theorem rng_empty_eq : RELAT_1.rng (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun y =>
    ⟨fun hy => by rcases (RELAT_1.rng_iff _ _).mp hy with ⟨_, hx⟩; exact (not_mem_empty _ hx).elim,
     fun hy => (not_mem_empty y hy).elim⟩

private theorem pf_dom_sub {f X Y : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.dom f ⊆ X := fun x hx => by
  rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hy⟩
  exact ((ZFMISC_1.th87).mp (hf.2 _ hy)).1

private theorem pf_rng_sub {f X Y : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hx⟩
  exact ((ZFMISC_1.th87).mp (hf.2 _ hx)).2

private theorem elem_mem_of_ne_empty {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  (hx.resolve_left fun h0 => hX (TARSKI.extensionality fun z =>
    ⟨fun hz => ((XBOOLE_0.def1 _).mp h0.1 ⟨z, hz⟩).elim, fun hz => (not_mem_empty z hz).elim⟩)).2

private theorem seg_zero_eq : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have h := FINSEQ_1.def3 FINSEQ_1.empty_isFinSequence
  rw [FINSEQ_1.len_empty, dom_empty_eq] at h
  exact h

/-- Helper: constant `k`-tuple of element `a ∈ A` lies in `k-tuples_on A`. -/
private theorem tuplesOn_nonempty {k A : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hA : A ≠ (∅ : TarskiSet.{u})) :
    FINSEQ_2.tuplesOn k A ≠ (∅ : TarskiSet.{u}) := by
  rcases exists_mem_of_ne_empty hA with ⟨a, ha⟩
  let f := FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a
  have hfun : FUNCT_1.isFunction f := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg k) a
  have hdom : RELAT_1.dom f = FINSEQ_1.Seg k := (FUNCOP_1.th13 (FINSEQ_1.Seg k) a).1
  have hrng : RELAT_1.rng f ⊆ A := fun y hy => by
    have hsub : RELAT_1.rng f ⊆ TARSKI.singleton a := (FUNCOP_1.th13 (FINSEQ_1.Seg k) a).2
    rw [(TARSKI.def1 a y).mp (hsub y hy)]; exact ha
  have hfs : FINSEQ_1.isFinSequence f := ⟨hfun, k, hk, hdom⟩
  have hlen : FINSEQ_1.len f = k :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hk ((FINSEQ_1.def3 hfs).trans hdom)
  have hmem : f ∈ FINSEQ_2.tuplesOn k A :=
    (FINSEQ_2.mem_tuplesOn_iff k A f).mpr ⟨⟨hfs, hrng⟩, hlen⟩
  exact fun h0 => not_mem_empty f (h0 ▸ hmem)

/-! ## Modes and Similarity (`Def1`, `Th1`–`Th3`) -/

/-- Mode `PFuncsDomHQN of U1`. -/
def isPFuncsDomHQN (U1 : UAStr.{u}) (P : TarskiSet.{u}) : Prop :=
  MARGREL1.isPFuncsDomHQN U1.carrier P

/-- Mode `PartFunc of U1`. -/
def isPartFuncOf (U1 : UAStr.{u}) (f : TarskiSet.{u}) : Prop :=
  PARTFUN1.isPartFunc f (FINSEQ_1.finSeqs U1.carrier) U1.carrier

/-- Mizar `UNIALG_2:def 1`: `U1, U2 are_similar` iff `signature U1 = signature U2`. -/
def areSimilar (U1 U2 : UAStr.{u}) : Prop :=
  UNIALG_1.signature U1 = UNIALG_1.signature U2

theorem def1 (U1 U2 : UAStr.{u}) :
    areSimilar U1 U2 ↔ UNIALG_1.signature U1 = UNIALG_1.signature U2 :=
  Iff.rfl

theorem areSimilar_refl (U1 : UAStr.{u}) : areSimilar U1 U1 := rfl
theorem areSimilar_symm {U1 U2 : UAStr.{u}} (h : areSimilar U1 U2) : areSimilar U2 U1 := h.symm

/-- Mizar `UNIALG_2:1`: similar algebras have equal `len (the charact of U)`. -/
theorem th1 {U1 U2 : UAStr.{u}} (h : areSimilar U1 U2) :
    FINSEQ_1.len U1.charact = FINSEQ_1.len U2.charact := by
  rw [← (UNIALG_1.def4 U1).1, ← (UNIALG_1.def4 U2).1, h]

/-- Mizar `UNIALG_2:2`: transitivity of `areSimilar`. -/
theorem th2 {U1 U2 U3 : UAStr.{u}} (h12 : areSimilar U1 U2) (h23 : areSimilar U2 U3) :
    areSimilar U1 U3 :=
  h12.trans h23

/-- Mizar `UNIALG_2:3`: `rng (the charact of U0)` is a non-empty subset of `PFuncs(U0*, U0)`. -/
theorem th3 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    RELAT_1.rng U0.charact ≠ (∅ : TarskiSet.{u}) ∧
    RELAT_1.rng U0.charact ⊆ PARTFUN1.PFuncs (FINSEQ_1.finSeqs U0.carrier) U0.carrier := by
  have hrel : RELAT_1.isRelation U0.charact := U0.charact_isPFuncFinSequence.1.1.1
  have hne : RELAT_1.rng U0.charact ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hU0.2.2.2.1 (RELAT_1.th41 hrel (Or.inr h0))
  exact ⟨hne, U0.charact_isPFuncFinSequence.2⟩

/-! ## `Def2`: `Operations(U0)` and `operation of U1` -/

/-- Mizar `UNIALG_2:def 2`: `Operations(U0) = rng (the charact of U0)`. -/
noncomputable def Operations (U0 : UAStr.{u}) : TarskiSet.{u} :=
  RELAT_1.rng U0.charact

theorem def2 (U0 : UAStr.{u}) : Operations U0 = RELAT_1.rng U0.charact := rfl

/-- Mode `operation of U1`: element of `Operations(U1)`. -/
def isOperation (U1 : UAStr.{u}) (o : TarskiSet.{u}) : Prop :=
  o ∈ Operations U1

/-- Every operation of a universal algebra is a homogeneous, quasi-total, non-empty `PartFunc of U0*, U0`. -/
theorem operation_props {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) {o : TarskiSet.{u}}
    (ho : isOperation U0 o) :
    PARTFUN1.isPartFunc o (FINSEQ_1.finSeqs U0.carrier) U0.carrier ∧
    MARGREL1.isHomogeneous o ∧ MARGREL1.isQuasiTotal U0.carrier o ∧ o ≠ (∅ : TarskiSet.{u}) := by
  have hfs := U0.charact_isPFuncFinSequence.1
  rcases (FUNCT_1.def3 hfs.1.2).mp ho with ⟨n, hn, rfl⟩
  exact ⟨UNIALG_1.th1 hn, hU0.2.1 n _ hn rfl, hU0.2.2.1 n _ hn rfl, hU0.2.2.2.2 n hn⟩

/-- Coherence for `Operations(U0)`: `Operations(U0)` is a `PFuncsDomHQN of U0`. -/
theorem Operations_isPFuncsDomHQN {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    isPFuncsDomHQN U0 (Operations U0) :=
  ⟨(th3 hU0).1, fun _ ho => operation_props hU0 ho⟩

/-! ## `Def3`–`Def6`: Closure, Restricted Operation `o/.A`, and `Opers(U0, A)` -/

/-- Mizar `UNIALG_2:def 3`: `A is_closed_on o`. -/
def isClosedOn (_U0 : UAStr.{u}) (A o : TarskiSet.{u}) : Prop :=
  ∀ s, FINSEQ_1.isFinSequenceOf A s → FINSEQ_1.len s = MARGREL1.arity o →
    FUNCT_1.apply o s ∈ A

theorem def3 (U0 : UAStr.{u}) (A o : TarskiSet.{u}) :
    isClosedOn U0 A o ↔
      ∀ s, FINSEQ_1.isFinSequenceOf A s → FINSEQ_1.len s = MARGREL1.arity o →
        FUNCT_1.apply o s ∈ A :=
  Iff.rfl

/-- Mizar `UNIALG_2:def 4`: `A is opers_closed`. -/
def isOpersClosed (U0 : UAStr.{u}) (A : TarskiSet.{u}) : Prop :=
  ∀ o, isOperation U0 o → isClosedOn U0 A o

theorem def4 (U0 : UAStr.{u}) (A : TarskiSet.{u}) :
    isOpersClosed U0 A ↔ ∀ o, isOperation U0 o → isClosedOn U0 A o :=
  Iff.rfl

/-- Mizar `UNIALG_2:def 5`: `o/.A = o | ((arity o)-tuples_on A)`. -/
noncomputable def opRestrict (o A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict o (FINSEQ_2.tuplesOn (MARGREL1.arity o) A)

theorem def5 (o A : TarskiSet.{u}) :
    opRestrict o A = RELAT_1.restrict o (FINSEQ_2.tuplesOn (MARGREL1.arity o) A) :=
  rfl

/-- Coherence of `o/.A`: when `A ⊆ U0.carrier`, `A ≠ ∅`, `A is_closed_on o`,
`o/.A` is a homogeneous, quasi-total, non-empty `PartFunc of A*, A` with
`dom (o/.A) = (arity o)-tuples_on A`. -/
theorem opRestrict_props {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A o : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (ho : isOperation U0 o) (hcl : isClosedOn U0 A o) :
    PARTFUN1.isPartFunc (opRestrict o A) (FINSEQ_1.finSeqs A) A ∧
    MARGREL1.isHomogeneous (opRestrict o A) ∧
    MARGREL1.isQuasiTotal A (opRestrict o A) ∧
    opRestrict o A ≠ (∅ : TarskiSet.{u}) ∧
    RELAT_1.dom (opRestrict o A) = FINSEQ_2.tuplesOn (MARGREL1.arity o) A := by
  rcases operation_props hU0 ho with ⟨hpf, hhom, hqt, hone⟩
  have hrel : RELAT_1.isRelation (opRestrict o A) := RELAT_1.restrict_isRelation o _
  have hfunlike : FUNCT_1.isFunctionLike (opRestrict o A) :=
    FUNCT_1.restrict_isFunctionLike hpf.1.2
  have hdom_o : RELAT_1.dom o = FINSEQ_2.tuplesOn (MARGREL1.arity o) U0.carrier :=
    MARGREL1.th22 hpf hhom hqt hone
  have hdom : RELAT_1.dom (opRestrict o A) = FINSEQ_2.tuplesOn (MARGREL1.arity o) A := by
    rw [opRestrict, RELAT_1.th61, hdom_o, MARGREL1.th21 hAsub]
  have hdom_sub : RELAT_1.dom (opRestrict o A) ⊆ FINSEQ_1.finSeqs A := by
    rw [hdom]; exact FINSEQ_2.th134 A (MARGREL1.arity o)
  have hrng_sub : RELAT_1.rng (opRestrict o A) ⊆ A := fun y hy => by
    rcases (FUNCT_1.def3 hfunlike).mp hy with ⟨s, hsdom, rfl⟩
    rw [hdom] at hsdom
    rcases (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hsdom with ⟨hsfs, hslen⟩
    have happ : FUNCT_1.apply (opRestrict o A) s = FUNCT_1.apply o s :=
      FUNCT_1.th49 hpf.1.2 hsdom
    rw [happ]
    exact hcl s hsfs hslen
  have hpf' : PARTFUN1.isPartFunc (opRestrict o A) (FINSEQ_1.finSeqs A) A :=
    ⟨⟨hrel, hfunlike⟩, fun p hp => by
      rcases hrel p hp with ⟨x, y, rfl⟩
      have hx : x ∈ RELAT_1.dom (opRestrict o A) := (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
      have hy : y ∈ RELAT_1.rng (opRestrict o A) := (RELAT_1.rng_iff _ _).mpr ⟨x, hp⟩
      exact (ZFMISC_1.th87).mpr ⟨hdom_sub x hx, hrng_sub y hy⟩⟩
  have hhom' : MARGREL1.isHomogeneous (opRestrict o A) := fun x y _ _ hx hy => by
    rw [hdom] at hx hy
    rcases (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hx with ⟨hxfs, hxlen⟩
    rcases (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hy with ⟨hyfs, hylen⟩
    rw [← FINSEQ_1.def3 hxfs.1, ← FINSEQ_1.def3 hyfs.1, hxlen, hylen]
  have hqt' : MARGREL1.isQuasiTotal A (opRestrict o A) := fun x y hxfs hyfs hdom_eq hx => by
    rw [hdom] at hx ⊢
    rcases (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hx with ⟨_, hxlen⟩
    have hylen : FINSEQ_1.len y = MARGREL1.arity o := hdom_eq.symm.trans hxlen
    exact (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨hyfs, hylen⟩
  have hne' : opRestrict o A ≠ (∅ : TarskiSet.{u}) := by
    have hdom_ne : RELAT_1.dom (opRestrict o A) ≠ (∅ : TarskiSet.{u}) := by
      rw [hdom]; exact tuplesOn_nonempty (MARGREL1.def25_isNatural o) hAne
    intro h0
    apply hdom_ne
    rw [h0]; exact dom_empty_eq
  exact ⟨hpf', hhom', hqt', hne', hdom⟩

/-- Mizar `UNIALG_2:def 6`: `Opers(U0, A)` restricts each operation of `U0` to `A`. -/
noncomputable def Opers (U0 : UAStr.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (RELAT_1.dom U0.charact) (PARTFUN1.PFuncs (FINSEQ_1.finSeqs A) A))
    (fun p => ∃ n, n ∈ RELAT_1.dom U0.charact ∧
      p = TARSKI.pair n (opRestrict (FUNCT_1.apply U0.charact n) A))

theorem Opers_props {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hcl : isOpersClosed U0 A) :
    MARGREL1.isPFuncFinSequence A (Opers U0 A) ∧
    RELAT_1.dom (Opers U0 A) = RELAT_1.dom U0.charact ∧
    ∀ n, n ∈ RELAT_1.dom (Opers U0 A) →
      FUNCT_1.apply (Opers U0 A) n = opRestrict (FUNCT_1.apply U0.charact n) A := by
  have hfs := U0.charact_isPFuncFinSequence.1
  have hrel : RELAT_1.isRelation (Opers U0 A) := fun p hp => by
    rcases ((AXIOMS.sep_iff _ _ p).mp hp).2 with ⟨n, _, rfl⟩
    exact ⟨n, _, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike (Opers U0 A) := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨n1, _, e1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨n2, _, e2⟩
    rcases TARSKI.pair_inj.mp e1 with ⟨rfl, rfl⟩
    rcases TARSKI.pair_inj.mp e2 with ⟨rfl, rfl⟩
    rfl
  have hmem : ∀ n, n ∈ RELAT_1.dom U0.charact →
      TARSKI.pair n (opRestrict (FUNCT_1.apply U0.charact n) A) ∈ Opers U0 A := fun n hn => by
    have ho : isOperation U0 (FUNCT_1.apply U0.charact n) :=
      (FUNCT_1.def3 hfs.1.2).mpr ⟨n, hn, rfl⟩
    have hpf := (opRestrict_props hU0 hAsub hAne ho (hcl _ ho)).1
    have hpmem : opRestrict (FUNCT_1.apply U0.charact n) A ∈
        PARTFUN1.PFuncs (FINSEQ_1.finSeqs A) A :=
      (PARTFUN1.def3 _ _ _).mpr ⟨_, hpf.1, rfl, pf_dom_sub hpf, pf_rng_sub hpf⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hn, hpmem⟩, n, hn, rfl⟩
  have hdom : RELAT_1.dom (Opers U0 A) = RELAT_1.dom U0.charact := by
    apply TARSKI.extensionality; intro n
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      rcases ((AXIOMS.sep_iff _ _ _).mp hy).2 with ⟨m, hm, heq⟩
      rcases TARSKI.pair_inj.mp heq with ⟨rfl, _⟩
      exact hm
    · intro hn; exact ⟨_, hmem n hn⟩
  have hrng : RELAT_1.rng (Opers U0 A) ⊆ PARTFUN1.PFuncs (FINSEQ_1.finSeqs A) A := fun y hy => by
    rcases (RELAT_1.rng_iff _ _).mp hy with ⟨n, hn⟩
    exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hn).1).2
  have hop_fs : FINSEQ_1.isFinSequence (Opers U0 A) :=
    ⟨⟨hrel, hfunlike⟩, FINSEQ_1.len U0.charact, FINSEQ_1.len_isNatural hfs,
      hdom.trans (FINSEQ_1.def3 hfs).symm⟩
  refine ⟨⟨hop_fs, hrng⟩, hdom, fun n hn => ?_⟩
  rw [hdom] at hn
  exact ((FUNCT_1.th1 hfunlike).mp (hmem n hn)).2.symm

/-- Mizar `UNIALG_2:def 6` characterization of `Opers(U0, A)`. -/
theorem def6 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hcl : isOpersClosed U0 A) :
    RELAT_1.dom (Opers U0 A) = RELAT_1.dom U0.charact ∧
    ∀ n o, n ∈ RELAT_1.dom (Opers U0 A) → o = FUNCT_1.apply U0.charact n →
      FUNCT_1.apply (Opers U0 A) n = opRestrict o A :=
  ⟨(Opers_props hU0 hAsub hAne hcl).2.1,
    fun n _ hn heq => heq ▸ (Opers_props hU0 hAsub hAne hcl).2.2 n hn⟩

/-- Uniqueness of `Opers(U0, A)`. -/
theorem def6_unique {U0 : UAStr.{u}} {A x y : TarskiSet.{u}}
    (hx : MARGREL1.isPFuncFinSequence A x) (hy : MARGREL1.isPFuncFinSequence A y)
    (hdx : RELAT_1.dom x = RELAT_1.dom U0.charact)
    (hvx : ∀ n o, n ∈ RELAT_1.dom x → o = FUNCT_1.apply U0.charact n →
      FUNCT_1.apply x n = opRestrict o A)
    (hdy : RELAT_1.dom y = RELAT_1.dom U0.charact)
    (hvy : ∀ n o, n ∈ RELAT_1.dom y → o = FUNCT_1.apply U0.charact n →
      FUNCT_1.apply y n = opRestrict o A) :
    x = y :=
  FUNCT_1.th2 hx.1.1 hy.1.1 (hdx.trans hdy.symm) fun n hn => by
    have hny : n ∈ RELAT_1.dom y := hdy ▸ hdx ▸ hn
    rw [hvx n _ hn rfl, hvy n _ hny rfl]

/-- Mizar `UNIALG_2:4` (`Th4`): `B = the carrier of U0` is `opers_closed` and `o/.B = o`. -/
theorem th4 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    isOpersClosed U0 U0.carrier ∧
    ∀ o, isOperation U0 o → opRestrict o U0.carrier = o := by
  have hcl : isOpersClosed U0 U0.carrier := fun o ho s hsfs hslen => by
    rcases operation_props hU0 ho with ⟨hpf, hhom, hqt, hone⟩
    have hsdom : s ∈ RELAT_1.dom o := by
      rw [MARGREL1.th22 hpf hhom hqt hone]
      exact (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨hsfs, hslen⟩
    have hrng : FUNCT_1.apply o s ∈ RELAT_1.rng o :=
      (FUNCT_1.def3 hpf.1.2).mpr ⟨s, hsdom, rfl⟩
    exact pf_rng_sub hpf _ hrng
  refine ⟨hcl, fun o ho => ?_⟩
  rcases operation_props hU0 ho with ⟨hpf, hhom, hqt, hone⟩
  rw [opRestrict, ← MARGREL1.th22 hpf hhom hqt hone]
  exact RELAT_1.th68 hpf.1.1 (fun _ h => h)

/-- Mizar `UNIALG_2:5`: `arity (o/.A) = arity o`. -/
theorem th5 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A o : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (ho : isOperation U0 o) (hcl : isClosedOn U0 A o) :
    MARGREL1.arity (opRestrict o A) = MARGREL1.arity o := by
  rcases opRestrict_props hU0 hAsub hAne ho hcl with ⟨_, hhom', _, _, hdom'⟩
  have hne_dom : RELAT_1.dom (opRestrict o A) ≠ (∅ : TarskiSet.{u}) := by
    rw [hdom']; exact tuplesOn_nonempty (MARGREL1.def25_isNatural o) hAne
  rcases exists_mem_of_ne_empty hne_dom with ⟨s, hsdom⟩
  have hs : FINSEQ_1.isFinSequenceOf A s ∧ FINSEQ_1.len s = MARGREL1.arity o :=
    (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp (hdom' ▸ hsdom)
  exact ((MARGREL1.def25 hhom').1 ⟨s, hs.1.1, hsdom⟩ s hs.1.1 hsdom).trans hs.2

/-! ## `Def7`–`Def8` and `Th6`–`Th14`: Subalgebras -/

/-- Mizar `UNIALG_2:def 7`: `U1 is SubAlgebra of U0`. -/
def isSubAlgebra (U0 U1 : UAStr.{u}) : Prop :=
  isUniversalAlgebra U1 ∧
  U1.carrier ⊆ U0.carrier ∧
  U1.charact = Opers U0 U1.carrier ∧
  isOpersClosed U0 U1.carrier

theorem def7 (U0 U1 : UAStr.{u}) :
    isSubAlgebra U0 U1 ↔
      isUniversalAlgebra U1 ∧ U1.carrier ⊆ U0.carrier ∧
        U1.charact = Opers U0 U1.carrier ∧ isOpersClosed U0 U1.carrier :=
  Iff.rfl

/-- Mizar `UNIALG_2:14` (`Th14`): for `A` a non-empty `opers_closed` subset of `U0`,
`UAStr (# A, Opers(U0, A) #)` is a `Universal_Algebra`. -/
theorem th14 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hcl : isOpersClosed U0 A) :
    isUniversalAlgebra (UAStr.mk (STRUCT_0.OneSorted.mk A) (Opers U0 A)
      (Opers_props hU0 hAsub hAne hcl).1) := by
  have hop := Opers_props hU0 hAsub hAne hcl
  have hfs := U0.charact_isPFuncFinSequence.1
  have hpart : isPartial (UAStr.mk (STRUCT_0.OneSorted.mk A) (Opers U0 A) hop.1) := by
    intro n h hn heq
    rw [heq, hop.2.2 n hn]
    have hn0 : n ∈ RELAT_1.dom U0.charact := hop.2.1 ▸ hn
    have ho : isOperation U0 (FUNCT_1.apply U0.charact n) :=
      (FUNCT_1.def3 hfs.1.2).mpr ⟨n, hn0, rfl⟩
    exact (opRestrict_props hU0 hAsub hAne ho (hcl _ ho)).2.1
  have hqt : isQuasiTotal (UAStr.mk (STRUCT_0.OneSorted.mk A) (Opers U0 A) hop.1) := by
    intro n h hn heq
    rw [heq, hop.2.2 n hn]
    have hn0 : n ∈ RELAT_1.dom U0.charact := hop.2.1 ▸ hn
    have ho : isOperation U0 (FUNCT_1.apply U0.charact n) :=
      (FUNCT_1.def3 hfs.1.2).mpr ⟨n, hn0, rfl⟩
    exact (opRestrict_props hU0 hAsub hAne ho (hcl _ ho)).2.2.1
  have hcne : Opers U0 A ≠ (∅ : TarskiSet.{u}) := by
    have hdom_ne : RELAT_1.dom U0.charact ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hU0.2.2.2.1 (RELAT_1.th41 hfs.1.1 (Or.inl h0))
    intro h0
    apply hdom_ne
    rw [← hop.2.1, h0]; exact dom_empty_eq
  have hneval : ∀ n, n ∈ RELAT_1.dom (Opers U0 A) →
      FUNCT_1.apply (Opers U0 A) n ≠ (∅ : TarskiSet.{u}) := fun n hn => by
    rw [hop.2.2 n hn]
    have hn0 : n ∈ RELAT_1.dom U0.charact := hop.2.1 ▸ hn
    have ho : isOperation U0 (FUNCT_1.apply U0.charact n) :=
      (FUNCT_1.def3 hfs.1.2).mpr ⟨n, hn0, rfl⟩
    exact (opRestrict_props hU0 hAsub hAne ho (hcl _ ho)).2.2.2.1
  exact ⟨hAne, hpart, hqt, hcne, hneval⟩

/-- Mizar `UNIALG_2:def 8`: `UniAlgSetClosed(A) = UAStr (# A, Opers(U0, A) #)`. -/
noncomputable def UniAlgSetClosed {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hcl : isOpersClosed U0 A) : UAStr.{u} :=
  UAStr.mk (STRUCT_0.OneSorted.mk A) (Opers U0 A) (Opers_props hU0 hAsub hAne hcl).1

theorem UniAlgSetClosed_isSubAlgebra {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hcl : isOpersClosed U0 A) :
    isSubAlgebra U0 (UniAlgSetClosed hU0 hAsub hAne hcl) :=
  ⟨th14 hU0 hAsub hAne hcl, hAsub, rfl, hcl⟩

/-- Mizar `UNIALG_2:8`: `U0 is SubAlgebra of U0`. -/
theorem th8 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    isSubAlgebra U0 U0 := by
  rcases th4 hU0 with ⟨hcl, hres⟩
  have hop := Opers_props hU0 (fun _ h => h) hU0.1 hcl
  have heq : U0.charact = Opers U0 U0.carrier :=
    FUNCT_1.th2 U0.charact_isPFuncFinSequence.1.1 hop.1.1.1 hop.2.1.symm fun n hn => by
      have hn' : n ∈ RELAT_1.dom (Opers U0 U0.carrier) := hop.2.1.symm ▸ hn
      rw [hop.2.2 n hn']
      have ho : isOperation U0 (FUNCT_1.apply U0.charact n) :=
        (FUNCT_1.def3 U0.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩
      exact (hres _ ho).symm
  exact ⟨hU0, fun _ h => h, heq, hcl⟩

/-- Existence registration: every `Universal_Algebra` has a `strict SubAlgebra`. -/
theorem SubAlgebra_exists {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    ∃ U1 : UAStr.{u}, isSubAlgebra U0 U1 :=
  ⟨U0, th8 hU0⟩

/-- Mizar `UNIALG_2:7` (`Th7`): `U0 is SubAlgebra of U1 → dom (charact U0) = dom (charact U1)`. -/
theorem th7 {U0 U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1) (hsub : isSubAlgebra U1 U0) :
    RELAT_1.dom U0.charact = RELAT_1.dom U1.charact := by
  rw [hsub.2.2.1]
  exact (Opers_props hU1 hsub.2.1 hsub.1.1 hsub.2.2.2).2.1

/-- Mizar `UNIALG_2:6` (`Th6`): subalgebras preserve operation arities. -/
theorem th6 {U0 U1 : UAStr.{u}} (hU1 : isUniversalAlgebra U1)
    (hsub : isSubAlgebra U1 U0) {n o0 o1 : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom U0.charact)
    (ho0 : o0 = FUNCT_1.apply U0.charact n) (ho1 : o1 = FUNCT_1.apply U1.charact n) :
    MARGREL1.arity o0 = MARGREL1.arity o1 := by
  have hop := Opers_props hU1 hsub.2.1 hsub.1.1 hsub.2.2.2
  have hn' : n ∈ RELAT_1.dom (Opers U1 U0.carrier) := hsub.2.2.1 ▸ hn
  have hn1 : n ∈ RELAT_1.dom U1.charact := hop.2.1 ▸ hn'
  have ho1_op : isOperation U1 o1 :=
    ho1 ▸ (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩
  rw [ho0, hsub.2.2.1, hop.2.2 n hn', ← ho1]
  exact th5 hU1 hsub.2.1 hsub.1.1 ho1_op (hsub.2.2.2 o1 ho1_op)

/-- Helper: restricting an already-restricted operation `(o/.B)/.A = o/.A` when `A ⊆ B`. -/
private theorem opRestrict_opRestrict {U2 : UAStr.{u}} (hU2 : isUniversalAlgebra U2)
    {A B o : TarskiSet.{u}} (hAB : A ⊆ B) (hBsub : B ⊆ U2.carrier)
    (hBne : B ≠ (∅ : TarskiSet.{u})) (ho : isOperation U2 o) (hclB : isClosedOn U2 B o) :
    opRestrict (opRestrict o B) A = opRestrict o A := by
  have hpf := (operation_props hU2 ho).1
  have har : MARGREL1.arity (opRestrict o B) = MARGREL1.arity o :=
    th5 hU2 hBsub hBne ho hclB
  rw [opRestrict, har, opRestrict, opRestrict, RELAT_1.th71, MARGREL1.th21 hAB]

/-- Mizar `UNIALG_2:9`: transitivity of `isSubAlgebra`. -/
theorem th9 {U0 U1 U2 : UAStr.{u}} (hU2 : isUniversalAlgebra U2)
    (h01 : isSubAlgebra U1 U0) (h12 : isSubAlgebra U2 U1) :
    isSubAlgebra U2 U0 := by
  have hU1 : isUniversalAlgebra U1 := h12.1
  have h02sub : U0.carrier ⊆ U2.carrier := XBOOLE_1.th1 h01.2.1 h12.2.1
  have hop12 := Opers_props hU2 h12.2.1 hU1.1 h12.2.2.2
  have hop01 := Opers_props hU1 h01.2.1 h01.1.1 h01.2.2.2
  have hcl02 : isOpersClosed U2 U0.carrier := fun o ho s hsfs hslen => by
    rcases (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mp ho with ⟨n, hn2, rfl⟩
    have hn1 : n ∈ RELAT_1.dom U1.charact := h12.2.2.1.symm ▸ hop12.2.1.symm ▸ hn2
    have ho1 : isOperation U1 (FUNCT_1.apply U1.charact n) :=
      (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩
    have ho1_eq : FUNCT_1.apply U1.charact n = opRestrict (FUNCT_1.apply U2.charact n) U1.carrier := by
      rw [h12.2.2.1]; exact hop12.2.2 n (hop12.2.1.symm ▸ hn2)
    have har : MARGREL1.arity (FUNCT_1.apply U1.charact n) = MARGREL1.arity (FUNCT_1.apply U2.charact n) :=
      th6 hU2 h12 hn1 rfl rfl
    have hcl01 := h01.2.2.2 _ ho1 s hsfs (hslen.trans har.symm)
    rw [ho1_eq] at hcl01
    have hs_tup : s ∈ FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U2.charact n)) U1.carrier :=
      (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨⟨hsfs.1, XBOOLE_1.th1 hsfs.2 h01.2.1⟩, hslen⟩
    have hpf := (operation_props hU2 ho).1
    rwa [opRestrict, FUNCT_1.th49 hpf.1.2 hs_tup] at hcl01
  have hop02 := Opers_props hU2 h02sub h01.1.1 hcl02
  have hchar : U0.charact = Opers U2 U0.carrier := by
    have hdom_eq : RELAT_1.dom U0.charact = RELAT_1.dom (Opers U2 U0.carrier) := by
      rw [th7 hU1 h01, th7 hU2 h12, hop02.2.1]
    exact FUNCT_1.th2 U0.charact_isPFuncFinSequence.1.1 hop02.1.1.1 hdom_eq fun n hn => by
      have hn01 : n ∈ RELAT_1.dom (Opers U1 U0.carrier) := h01.2.2.1 ▸ hn
      have hn1 : n ∈ RELAT_1.dom U1.charact := hop01.2.1 ▸ hn01
      have hn12 : n ∈ RELAT_1.dom (Opers U2 U1.carrier) := h12.2.2.1 ▸ hn1
      have hn2 : n ∈ RELAT_1.dom U2.charact := hop12.2.1 ▸ hn12
      have hn02 : n ∈ RELAT_1.dom (Opers U2 U0.carrier) := hop02.2.1.symm ▸ hn2
      have ho2 : isOperation U2 (FUNCT_1.apply U2.charact n) :=
        (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩
      rw [h01.2.2.1, hop01.2.2 n hn01, h12.2.2.1, hop12.2.2 n hn12, hop02.2.2 n hn02]
      exact opRestrict_opRestrict hU2 h01.2.1 h12.2.1 hU1.1 ho2 (h12.2.2.2 _ ho2)
  exact ⟨h01.1, h02sub, hchar, hcl02⟩

/-- Mizar `UNIALG_2:10` (`Th10`): antisymmetry of `isSubAlgebra`. -/
theorem th10 {U1 U2 : UAStr.{u}} (h12 : isSubAlgebra U2 U1) (h21 : isSubAlgebra U1 U2) :
    U1 = U2 := by
  have hc : U1.carrier = U2.carrier := XBOOLE_0.def10.mpr ⟨h12.2.1, h21.2.1⟩
  have hU2 : isUniversalAlgebra U2 := h21.1
  have ho : U1.charact = U2.charact := by
    rw [h12.2.2.1, hc]
    exact (th8 hU2).2.2.1.symm
  exact UAStr_eq hc ho

/-- Mizar `UNIALG_2:11` (`Th11`): for two subalgebras of `U0`, carrier inclusion implies subalgebra. -/
theorem th11 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) (hc : U1.carrier ⊆ U2.carrier) :
    isSubAlgebra U2 U1 := by
  have hU2 : isUniversalAlgebra U2 := h2.1
  have hop1 := Opers_props hU0 h1.2.1 h1.1.1 h1.2.2.2
  have hop2 := Opers_props hU0 h2.2.1 hU2.1 h2.2.2.2
  have hcl : isOpersClosed U2 U1.carrier := fun o2 ho2 s hsfs hslen => by
    rcases (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mp ho2 with ⟨n, hn2, rfl⟩
    have hn0 : n ∈ RELAT_1.dom U0.charact := hop2.2.1 ▸ h2.2.2.1 ▸ hn2
    have ho0 : isOperation U0 (FUNCT_1.apply U0.charact n) :=
      (FUNCT_1.def3 U0.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn0, rfl⟩
    have ho2_eq : FUNCT_1.apply U2.charact n = opRestrict (FUNCT_1.apply U0.charact n) U2.carrier := by
      rw [h2.2.2.1]; exact hop2.2.2 n (hop2.2.1.symm ▸ hn0)
    have har : MARGREL1.arity (FUNCT_1.apply U2.charact n) = MARGREL1.arity (FUNCT_1.apply U0.charact n) :=
      th6 hU0 h2 hn2 rfl rfl
    have hs_tup : s ∈ FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U0.charact n)) U2.carrier :=
      (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨⟨hsfs.1, XBOOLE_1.th1 hsfs.2 hc⟩, hslen.trans har⟩
    have hpf := (operation_props hU0 ho0).1
    rw [ho2_eq, opRestrict, FUNCT_1.th49 hpf.1.2 hs_tup]
    exact h1.2.2.2 _ ho0 s hsfs (hslen.trans har)
  have hop12 := Opers_props hU2 hc h1.1.1 hcl
  have hchar : U1.charact = Opers U2 U1.carrier := by
    have hdom_eq : RELAT_1.dom U1.charact = RELAT_1.dom (Opers U2 U1.carrier) := by
      rw [th7 hU0 h1, ← th7 hU0 h2, hop12.2.1]
    exact FUNCT_1.th2 U1.charact_isPFuncFinSequence.1.1 hop12.1.1.1 hdom_eq fun n hn => by
      have hn1 : n ∈ RELAT_1.dom (Opers U0 U1.carrier) := h1.2.2.1 ▸ hn
      have hn0 : n ∈ RELAT_1.dom U0.charact := hop1.2.1 ▸ hn1
      have hn2 : n ∈ RELAT_1.dom U2.charact := hop2.2.1.symm ▸ hn0 |> fun h => h2.2.2.1.symm ▸ h
      have hn12 : n ∈ RELAT_1.dom (Opers U2 U1.carrier) := hop12.2.1.symm ▸ hn2
      have ho0 : isOperation U0 (FUNCT_1.apply U0.charact n) :=
        (FUNCT_1.def3 U0.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn0, rfl⟩
      rw [h1.2.2.1, hop1.2.2 n hn1, hop12.2.2 n hn12, h2.2.2.1, hop2.2.2 n (hop2.2.1.symm ▸ hn0)]
      exact (opRestrict_opRestrict hU0 hc h2.2.1 hU2.1 ho0 (h2.2.2.2 _ ho0)).symm
  exact ⟨h1.1, hc, hchar, hcl⟩

/-- Mizar `UNIALG_2:12` (`Th12`): two subalgebras of `U0` with equal carriers are equal. -/
theorem th12 {U0 U1 U2 : UAStr.{u}} (_hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) (hc : U1.carrier = U2.carrier) :
    U1 = U2 :=
  UAStr_eq hc (by rw [h1.2.2.1, h2.2.2.1, hc])

/-- Mizar `UNIALG_2:13`: `U1 is SubAlgebra of U2 → U1, U2 are_similar`. -/
theorem th13 {U1 U2 : UAStr.{u}} (hU2 : isUniversalAlgebra U2) (hsub : isSubAlgebra U2 U1) :
    areSimilar U1 U2 := by
  have hdom : RELAT_1.dom U1.charact = RELAT_1.dom U2.charact := th7 hU2 hsub
  have hlen : FINSEQ_1.len U1.charact = FINSEQ_1.len U2.charact :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural U1.charact_isPFuncFinSequence.1)
      (FINSEQ_1.len_isNatural U2.charact_isPFuncFinSequence.1)
      ((FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1).trans
        (hdom.trans (FINSEQ_1.def3 U2.charact_isPFuncFinSequence.1).symm))
  have hs1 := UNIALG_1.signature_isFinSequenceOf_NAT U1
  have hs2 := UNIALG_1.signature_isFinSequenceOf_NAT U2
  have hd1 : RELAT_1.dom (UNIALG_1.signature U1) = RELAT_1.dom U1.charact := by
    rw [← FINSEQ_1.def3 hs1.1, (UNIALG_1.def4 U1).1, FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1]
  have hd2 : RELAT_1.dom (UNIALG_1.signature U2) = RELAT_1.dom U2.charact := by
    rw [← FINSEQ_1.def3 hs2.1, (UNIALG_1.def4 U2).1, FINSEQ_1.def3 U2.charact_isPFuncFinSequence.1]
  exact FUNCT_1.th2 hs1.1.1 hs2.1.1 (hd1.trans (hdom.trans hd2.symm)) fun n hn => by
    have hn2 : n ∈ RELAT_1.dom (UNIALG_1.signature U2) := hd2.symm ▸ hdom ▸ hd1 ▸ hn
    rw [(UNIALG_1.def4 U1).2 n hn _ rfl, (UNIALG_1.def4 U2).2 n hn2 _ rfl]
    exact th6 hU2 hsub (hd1 ▸ hn) rfl rfl


/-! ## `Def9`–`Def13` and `Th15`–`Th23`: Intersection, Constants, Generated Subalgebra, Join -/

/-- Helper: intersection of two `opers_closed` subsets is `opers_closed`. -/
theorem inter_isOpersClosed {U0 : UAStr.{u}} {A B : TarskiSet.{u}}
    (hA : isOpersClosed U0 A) (hB : isOpersClosed U0 B) :
    isOpersClosed U0 (A ∩ B) := fun o ho s hsfs hslen =>
  (XBOOLE_0.def4 A B _).mpr
    ⟨hA o ho s ⟨hsfs.1, XBOOLE_1.th1 hsfs.2 XBOOLE_1.th17⟩ hslen,
     hB o ho s ⟨hsfs.1, XBOOLE_1.th1 hsfs.2 (fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2)⟩ hslen⟩

/-- Mizar `UNIALG_2:def 9`: meet `U1 /\ U2` of two subalgebras of `U0` with intersecting carriers. -/
noncomputable def meetSubAlg {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2)
    (hmeet : U1.carrier ∩ U2.carrier ≠ (∅ : TarskiSet.{u})) : UAStr.{u} :=
  UniAlgSetClosed hU0
    (XBOOLE_1.th1 XBOOLE_1.th17 h1.2.1)
    hmeet
    (inter_isOpersClosed h1.2.2.2 h2.2.2.2)

theorem def9 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2)
    (hmeet : U1.carrier ∩ U2.carrier ≠ (∅ : TarskiSet.{u})) :
    isSubAlgebra U0 (meetSubAlg hU0 h1 h2 hmeet) ∧
    (meetSubAlg hU0 h1 h2 hmeet).carrier = U1.carrier ∩ U2.carrier ∧
    (meetSubAlg hU0 h1 h2 hmeet).charact = Opers U0 (U1.carrier ∩ U2.carrier) :=
  ⟨UniAlgSetClosed_isSubAlgebra hU0 _ hmeet _, rfl, rfl⟩

/-- Mizar `UNIALG_2:def 10`: `Constants(U0) = {a ∈ U0 : ∃ o ∈ Operations(U0), arity o = 0 ∧ a ∈ rng o}`. -/
noncomputable def Constants (U0 : UAStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep U0.carrier (fun a => ∃ o, isOperation U0 o ∧ MARGREL1.arity o = (∅ : TarskiSet.{u}) ∧ a ∈ RELAT_1.rng o)

theorem def10 (U0 : UAStr.{u}) (a : TarskiSet.{u}) :
    a ∈ Constants U0 ↔
      a ∈ U0.carrier ∧ ∃ o, isOperation U0 o ∧ MARGREL1.arity o = (∅ : TarskiSet.{u}) ∧ a ∈ RELAT_1.rng o :=
  AXIOMS.sep_iff _ _ _

/-- Mizar `UNIALG_2:def 11`: `U0 is with_const_op`. -/
def isWithConstOp (U0 : UAStr.{u}) : Prop :=
  ∃ o, isOperation U0 o ∧ MARGREL1.arity o = (∅ : TarskiSet.{u})

theorem def11 (U0 : UAStr.{u}) :
    isWithConstOp U0 ↔ ∃ o, isOperation U0 o ∧ MARGREL1.arity o = (∅ : TarskiSet.{u}) :=
  Iff.rfl

/-- Existence registration: there exists a `with_const_op Universal_Algebra`. -/
theorem withConstOp_exists : ∃ U : UAStr.{u}, isUniversalAlgebra U ∧ isWithConstOp U := by
  let A : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  have hA0 : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty (∅ : TarskiSet.{u}) (h ▸ hA0)
  let w : TarskiSet.{u} := FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have h20 := MARGREL1.th20 (A := A) (a := (∅ : TarskiSet.{u})) (x := w) hA0 rfl
  let U : UAStr.{u} := UAStr.mk (STRUCT_0.OneSorted.mk A) (FINSEQ_1.singletonSeq w) h20.1
  have hs := FINSEQ_1.singletonSeq_isFinSequence w
  have hdom1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq w) := by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have hval1 : FUNCT_1.apply (FINSEQ_1.singletonSeq w) FUNCT_3.one = w :=
    ((FINSEQ_1.th40 hs).mp rfl).2
  have hcne : FINSEQ_1.singletonSeq w ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ (FUNCT_1.th1 hs.1.2).mpr ⟨hdom1, hval1.symm⟩)
  have hU : isUniversalAlgebra U := ⟨hAne, h20.2.1, h20.2.2.1, hcne, h20.2.2.2⟩
  have hw_op : isOperation U w := (FUNCT_1.def3 hs.1.2).mpr ⟨FUNCT_3.one, hdom1, hval1.symm⟩
  have hw_hom : MARGREL1.isHomogeneous w := (operation_props hU hw_op).2.1
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom w := by
    unfold w FUNCOP_1.dotArrow; rw [(FUNCOP_1.th13 (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})).1]; exact (TARSKI.def1 _ _).mpr rfl
  have h0fs : FINSEQ_1.isFinSequence (∅ : TarskiSet.{u}) := FINSEQ_1.empty_isFinSequence
  have har0 : MARGREL1.arity w = (∅ : TarskiSet.{u}) :=
    ((MARGREL1.def25 hw_hom).1 ⟨∅, h0fs, h0dom⟩ ∅ h0fs h0dom).trans FINSEQ_1.len_empty
  exact ⟨U, hU, w, hw_op, har0⟩

/-- Registration: for `with_const_op Universal_Algebra`, `Constants(U0)` is non-empty. -/
theorem Constants_nonempty {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (hwc : isWithConstOp U0) : Constants U0 ≠ (∅ : TarskiSet.{u}) := by
  rcases hwc with ⟨o, ho, har0⟩
  rcases operation_props hU0 ho with ⟨hpf, _, _, hone⟩
  have hrng_ne : RELAT_1.rng o ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hone (RELAT_1.th41 hpf.1.1 (Or.inr h0))
  rcases exists_mem_of_ne_empty hrng_ne with ⟨a, ha⟩
  have haU : a ∈ U0.carrier := pf_rng_sub hpf a ha
  have hamem : a ∈ Constants U0 := (def10 U0 a).mpr ⟨haU, o, ho, har0, ha⟩
  exact fun h0 => not_mem_empty a (h0 ▸ hamem)

/-- Mizar `UNIALG_2:15` (`Th15`): `Constants(U0) ⊆ U1.carrier` for every `SubAlgebra U1` of `U0`. -/
theorem th15 {U0 U1 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (hsub : isSubAlgebra U0 U1) : Constants U0 ⊆ U1.carrier := by
  intro a ha
  rcases (def10 U0 a).mp ha with ⟨_, o, ho, har0, harng⟩
  rcases operation_props hU0 ho with ⟨hpf, hhom, hqt, hone⟩
  rcases (FUNCT_1.def3 hpf.1.2).mp harng with ⟨s, hsdom, rfl⟩
  have hstup : s ∈ FINSEQ_2.tuplesOn (∅ : TarskiSet.{u}) U0.carrier := by
    rw [← har0, ← MARGREL1.th22 hpf hhom hqt hone]; exact hsdom
  rcases (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hstup with ⟨hsfs, hslen⟩
  have hs0 : s = (∅ : TarskiSet.{u}) := by
    have hdom0 : RELAT_1.dom s = (∅ : TarskiSet.{u}) := by
      rw [← FINSEQ_1.def3 hsfs.1, hslen, seg_zero_eq]
    exact RELAT_1.th41 hsfs.1.1.1 (Or.inl hdom0)
  rw [hs0]
  have h0fs : FINSEQ_1.isFinSequenceOf U1.carrier (∅ : TarskiSet.{u}) :=
    ⟨FINSEQ_1.empty_isFinSequence, fun y h => (not_mem_empty y (Eq.mp (congrArg (fun S => y ∈ S) rng_empty_eq) h)).elim⟩
  exact hsub.2.2.2 o ho ∅ h0fs (FINSEQ_1.len_empty.trans har0.symm)

/-- Mizar `UNIALG_2:16`: for `with_const_op U0`, `Constants(U0)` is a non-empty subset of `U1.carrier`. -/
theorem th16 {U0 U1 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0)
    (hsub : isSubAlgebra U0 U1) :
    Constants U0 ≠ (∅ : TarskiSet.{u}) ∧ Constants U0 ⊆ U1.carrier :=
  ⟨Constants_nonempty hU0 hwc, th15 hU0 hsub⟩

/-- Mizar `UNIALG_2:17` (`Th17`): for `with_const_op U0`, any two subalgebras have meeting carriers. -/
theorem th17 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) :
    U1.carrier ∩ U2.carrier ≠ (∅ : TarskiSet.{u}) := by
  rcases exists_mem_of_ne_empty (Constants_nonempty hU0 hwc) with ⟨c, hc⟩
  have hmem : c ∈ U1.carrier ∩ U2.carrier :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨th15 hU0 h1 c hc, th15 hU0 h2 c hc⟩
  exact fun h0 => not_mem_empty c (h0 ▸ hmem)

/-- Helper: carrier of `GenUnivAlg(A)` — intersection of all `opers_closed` subsets of `U0` containing `A`. -/
noncomputable def genCarrier (U0 : UAStr.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep U0.carrier (fun x => ∀ B, B ⊆ U0.carrier → isOpersClosed U0 B → A ⊆ B → x ∈ B)

theorem genCarrier_props {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier)
    (hne : Constants U0 ≠ (∅ : TarskiSet.{u}) ∨ A ≠ (∅ : TarskiSet.{u})) :
    genCarrier U0 A ⊆ U0.carrier ∧
    A ⊆ genCarrier U0 A ∧
    genCarrier U0 A ≠ (∅ : TarskiSet.{u}) ∧
    isOpersClosed U0 (genCarrier U0 A) ∧
    ∀ B, B ⊆ U0.carrier → isOpersClosed U0 B → A ⊆ B → genCarrier U0 A ⊆ B := by
  have hsub : genCarrier U0 A ⊆ U0.carrier := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hA : A ⊆ genCarrier U0 A := fun a ha =>
    (AXIOMS.sep_iff _ _ a).mpr ⟨hAsub a ha, fun _ _ _ hAB => hAB a ha⟩
  have hmin : ∀ B, B ⊆ U0.carrier → isOpersClosed U0 B → A ⊆ B → genCarrier U0 A ⊆ B :=
    fun B hB hBcl hAB x hx => ((AXIOMS.sep_iff _ _ x).mp hx).2 B hB hBcl hAB
  have hcl : isOpersClosed U0 (genCarrier U0 A) := fun o ho s hsfs hslen => by
    have hsU : FINSEQ_1.isFinSequenceOf U0.carrier s := ⟨hsfs.1, XBOOLE_1.th1 hsfs.2 hsub⟩
    have hinU : FUNCT_1.apply o s ∈ U0.carrier := (th4 hU0).1 o ho s hsU hslen
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨hinU, fun B hB hBcl hAB => ?_⟩
    have hsB : FINSEQ_1.isFinSequenceOf B s := ⟨hsfs.1, XBOOLE_1.th1 hsfs.2 (hmin B hB hBcl hAB)⟩
    exact hBcl o ho s hsB hslen
  have hgne : genCarrier U0 A ≠ (∅ : TarskiSet.{u}) := by
    rcases hne with hC | hAne
    · rcases exists_mem_of_ne_empty hC with ⟨c, hc⟩
      have hcG : c ∈ genCarrier U0 A := by
        rcases (def10 U0 c).mp hc with ⟨hcU, o, ho, har0, harng⟩
        refine (AXIOMS.sep_iff _ _ c).mpr ⟨hcU, fun B hB hBcl _ => ?_⟩
        by_cases hBne : B = (∅ : TarskiSet.{u})
        · -- Even if B = ∅, empty tuple is a FinSequence of B so o.∅ ∈ B!
          rcases operation_props hU0 ho with ⟨hpf, hhom, hqt, hone⟩
          rcases (FUNCT_1.def3 hpf.1.2).mp harng with ⟨s, hsdom, rfl⟩
          have hstup : s ∈ FINSEQ_2.tuplesOn (∅ : TarskiSet.{u}) U0.carrier := by
            rw [← har0, ← MARGREL1.th22 hpf hhom hqt hone]; exact hsdom
          rcases (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hstup with ⟨hsfs, hslen⟩
          have hs0 : s = (∅ : TarskiSet.{u}) := by
            have hdom0 : RELAT_1.dom s = (∅ : TarskiSet.{u}) := by
              rw [← FINSEQ_1.def3 hsfs.1, hslen, seg_zero_eq]
            exact RELAT_1.th41 hsfs.1.1.1 (Or.inl hdom0)
          rw [hs0]
          have h0fs : FINSEQ_1.isFinSequenceOf B (∅ : TarskiSet.{u}) :=
            ⟨FINSEQ_1.empty_isFinSequence, fun y h => (not_mem_empty y (Eq.mp (congrArg (fun S => y ∈ S) rng_empty_eq) h)).elim⟩
          exact hBcl o ho ∅ h0fs (FINSEQ_1.len_empty.trans har0.symm)
        · exact th15 hU0 (UniAlgSetClosed_isSubAlgebra hU0 hB hBne hBcl) c hc
      exact fun h0 => not_mem_empty c (h0 ▸ hcG)
    · rcases exists_mem_of_ne_empty hAne with ⟨a, ha⟩
      exact fun h0 => not_mem_empty a (h0 ▸ hA a ha)
  exact ⟨hsub, hA, hgne, hcl, hmin⟩

/-- Mizar `UNIALG_2:def 12`: `GenUnivAlg(A)`, the subalgebra of `U0` generated by `A`. -/
noncomputable def GenUnivAlg {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier)
    (hne : Constants U0 ≠ (∅ : TarskiSet.{u}) ∨ A ≠ (∅ : TarskiSet.{u})) : UAStr.{u} :=
  UniAlgSetClosed hU0
    (genCarrier_props hU0 hAsub hne).1
    (genCarrier_props hU0 hAsub hne).2.2.1
    (genCarrier_props hU0 hAsub hne).2.2.2.1

theorem def12 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier)
    (hne : Constants U0 ≠ (∅ : TarskiSet.{u}) ∨ A ≠ (∅ : TarskiSet.{u})) :
    isSubAlgebra U0 (GenUnivAlg hU0 hAsub hne) ∧
    A ⊆ (GenUnivAlg hU0 hAsub hne).carrier ∧
    ∀ U1, isSubAlgebra U0 U1 → A ⊆ U1.carrier →
      isSubAlgebra U1 (GenUnivAlg hU0 hAsub hne) := by
  have hp := genCarrier_props hU0 hAsub hne
  have hGsub : isSubAlgebra U0 (GenUnivAlg hU0 hAsub hne) :=
    UniAlgSetClosed_isSubAlgebra hU0 hp.1 hp.2.2.1 hp.2.2.2.1
  refine ⟨hGsub, hp.2.1, fun U1 hU1 hAU1 => ?_⟩
  exact th11 hU0 hGsub hU1 (hp.2.2.2.2 U1.carrier hU1.2.1 hU1.2.2.2 hAU1)

/-- Mizar `UNIALG_2:18`: `GenUnivAlg(the carrier of U0) = U0`. -/
theorem th18 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    GenUnivAlg hU0 (fun _ h => h) (Or.inr hU0.1) = U0 := by
  have hd := def12 hU0 (fun _ h => h) (Or.inr hU0.1)
  exact th10 hd.1 (th11 hU0 (th8 hU0) hd.1 hd.2.1)

/-- Mizar `UNIALG_2:19` (`Th19`): for `U1` a subalgebra of `U0`, `GenUnivAlg(U1.carrier) = U1`. -/
theorem th19 {U0 U1 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (h1 : isSubAlgebra U0 U1) :
    GenUnivAlg hU0 h1.2.1 (Or.inr h1.1.1) = U1 := by
  have hd := def12 hU0 h1.2.1 (Or.inr h1.1.1)
  have h1G : isSubAlgebra (GenUnivAlg hU0 h1.2.1 (Or.inr h1.1.1)) U1 :=
    th11 hU0 h1 hd.1 hd.2.1
  have hG1 : isSubAlgebra U1 (GenUnivAlg hU0 h1.2.1 (Or.inr h1.1.1)) :=
    hd.2.2 U1 h1 (fun _ h => h)
  exact th10 hG1 h1G

/-- Mizar `UNIALG_2:def 13`: join `U1 "\/" U2 = GenUnivAlg(U1.carrier ∪ U2.carrier)`. -/
noncomputable def joinSubAlg {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) : UAStr.{u} :=
  GenUnivAlg hU0
    (XBOOLE_1.th8 h1.2.1 h2.2.1)
    (Or.inr fun h0 => by
      rcases exists_mem_of_ne_empty h1.1.1 with ⟨x, hx⟩
      exact not_mem_empty x (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)))

theorem def13 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) :
    isSubAlgebra U0 (joinSubAlg hU0 h1 h2) ∧
    (U1.carrier ∪ U2.carrier) ⊆ (joinSubAlg hU0 h1 h2).carrier ∧
    ∀ U3, isSubAlgebra U0 U3 → (U1.carrier ∪ U2.carrier) ⊆ U3.carrier →
      isSubAlgebra U3 (joinSubAlg hU0 h1 h2) :=
  def12 hU0 _ _

/-- Mizar `UNIALG_2:20` (`Th20`): `GenUnivAlg(A) "\/" U1 = GenUnivAlg(A ∪ U1.carrier)`. -/
theorem th20 {U0 U1 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (h1 : isSubAlgebra U0 U1)
    {A : TarskiSet.{u}} (hAsub : A ⊆ U0.carrier)
    (hne : Constants U0 ≠ (∅ : TarskiSet.{u}) ∨ A ≠ (∅ : TarskiSet.{u})) :
    joinSubAlg hU0 (def12 hU0 hAsub hne).1 h1 =
      GenUnivAlg hU0 (XBOOLE_1.th8 hAsub h1.2.1)
        (Or.inr fun h0 => by
          rcases exists_mem_of_ne_empty h1.1.1 with ⟨x, hx⟩
          exact not_mem_empty x (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx))) := by
  let GA := GenUnivAlg hU0 hAsub hne
  have hGA := def12 hU0 hAsub hne
  let J := joinSubAlg hU0 hGA.1 h1
  have hJ := def13 hU0 hGA.1 h1
  have hBne : Constants U0 ≠ (∅ : TarskiSet.{u}) ∨ (A ∪ U1.carrier) ≠ (∅ : TarskiSet.{u}) :=
    Or.inr fun h0 => by
      rcases exists_mem_of_ne_empty h1.1.1 with ⟨x, hx⟩
      exact not_mem_empty x (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx))
  let GB := GenUnivAlg hU0 (XBOOLE_1.th8 hAsub h1.2.1) hBne
  have hGB := def12 hU0 (XBOOLE_1.th8 hAsub h1.2.1) hBne
  have hGA_GB : isSubAlgebra GB GA :=
    hGA.2.2 GB hGB.1 (XBOOLE_1.th1 XBOOLE_1.th7 hGB.2.1)
  have hJ_GB : isSubAlgebra GB J :=
    hJ.2.2 GB hGB.1 (XBOOLE_1.th8 hGA_GB.2.1 (XBOOLE_1.th1 (by
      intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) hGB.2.1))
  have hGB_J : isSubAlgebra J GB :=
    hGB.2.2 J hJ.1 (XBOOLE_1.th8
      (XBOOLE_1.th1 hGA.2.1 (XBOOLE_1.th1 XBOOLE_1.th7 hJ.2.1))
      (XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) hJ.2.1))
  exact th10 hJ_GB hGB_J

/-- Mizar `UNIALG_2:21` (`Th21`): `U1 "\/" U2 = U2 "\/" U1`. -/
theorem th21 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) :
    joinSubAlg hU0 h1 h2 = joinSubAlg hU0 h2 h1 := by
  have h12 := def13 hU0 h1 h2
  have h21 := def13 hU0 h2 h1
  have hsub1 : isSubAlgebra (joinSubAlg hU0 h2 h1) (joinSubAlg hU0 h1 h2) :=
    h12.2.2 _ h21.1 (by rw [XBOOLE_0.union_comm]; exact h21.2.1)
  have hsub2 : isSubAlgebra (joinSubAlg hU0 h1 h2) (joinSubAlg hU0 h2 h1) :=
    h21.2.2 _ h12.1 (by rw [XBOOLE_0.union_comm]; exact h12.2.1)
  exact th10 hsub1 hsub2

/-- Mizar `UNIALG_2:22` (`Th22`): `U1 /\ (U1 "\/" U2) = U1`. -/
theorem th22 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) :
    meetSubAlg hU0 h1 (def13 hU0 h1 h2).1
      (th17 hU0 hwc h1 (def13 hU0 h1 h2).1) = U1 := by
  have hJ := def13 hU0 h1 h2
  have hM := def9 hU0 h1 hJ.1 (th17 hU0 hwc h1 hJ.1)
  have hc : (meetSubAlg hU0 h1 hJ.1 (th17 hU0 hwc h1 hJ.1)).carrier = U1.carrier := by
    rw [hM.2.1]
    exact XBOOLE_1.th28 (XBOOLE_1.th1 XBOOLE_1.th7 hJ.2.1)
  exact th12 hU0 hM.1 h1 hc

/-- Mizar `UNIALG_2:23` (`Th23`): `(U1 /\ U2) "\/" U2 = U2`. -/
theorem th23 {U0 U1 U2 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) :
    joinSubAlg hU0 (def9 hU0 h1 h2 (th17 hU0 hwc h1 h2)).1 h2 = U2 := by
  have hM := def9 hU0 h1 h2 (th17 hU0 hwc h1 h2)
  have hJ := def13 hU0 hM.1 h2
  have h2_J : isSubAlgebra (joinSubAlg hU0 hM.1 h2) U2 :=
    th11 hU0 h2 hJ.1 (XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) hJ.2.1)
  have hJ_2 : isSubAlgebra U2 (joinSubAlg hU0 hM.1 h2) :=
    hJ.2.2 U2 h2 (XBOOLE_1.th8 (by rw [hM.2.1]; intro x hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2)
      (fun _ h => h))
  exact th10 hJ_2 h2_J

/-! ## `Def14`–`Def17` and `Th24`–`Th27`: `Sub(U0)` and `UnSubAlLattice(U0)` -/

/-- Set-theoretic encoding of a `UAStr` as the ordered pair `(carrier, charact)`. -/
noncomputable def encodeUAStr (U : UAStr.{u}) : TarskiSet.{u} :=
  TARSKI.pair U.carrier U.charact

theorem encodeUAStr_inj {U1 U2 : UAStr.{u}} (h : encodeUAStr U1 = encodeUAStr U2) :
    U1 = U2 := by
  rcases TARSKI.pair_inj.mp h with ⟨hc, ho⟩
  exact UAStr_eq hc ho

/-- Bounding set containing `encodeUAStr U1` for every `SubAlgebra U1` of `U0`. -/
noncomputable def subBound (U0 : UAStr.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (ZFMISC_1.bool U0.carrier)
    (ZFMISC_1.bool (ZFMISC_1.product (RELAT_1.dom U0.charact)
      (PARTFUN1.PFuncs (FINSEQ_1.finSeqs U0.carrier) U0.carrier)))

private theorem encodeUAStr_mem_subBound {U0 U1 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) : encodeUAStr U1 ∈ subBound U0 := by
  apply (ZFMISC_1.th87).mpr
  refine ⟨(ZFMISC_1.def1 _ _).mpr h1.2.1, (ZFMISC_1.def1 _ _).mpr ?_⟩
  intro p hp
  have hfs1 := U1.charact_isPFuncFinSequence
  rcases hfs1.1.1.1 p hp with ⟨n, f, rfl⟩
  have hn1 : n ∈ RELAT_1.dom U1.charact := (RELAT_1.dom_iff _ _).mpr ⟨f, hp⟩
  have hn0 : n ∈ RELAT_1.dom U0.charact := th7 hU0 h1 ▸ hn1
  have hf1 : f ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs U1.carrier) U1.carrier :=
    hfs1.2 f ((RELAT_1.rng_iff _ _).mpr ⟨n, hp⟩)
  rcases (PARTFUN1.def3 _ _ _).mp hf1 with ⟨g, hgfun, hfg, hdom, hrng⟩
  have hfs_sub : FINSEQ_1.finSeqs U1.carrier ⊆ FINSEQ_1.finSeqs U0.carrier := fun s hs => by
    have hs1 := (FINSEQ_1.def11 U1.carrier s).mp hs
    exact (FINSEQ_1.def11 U0.carrier s).mpr ⟨hs1.1, XBOOLE_1.th1 hs1.2 h1.2.1⟩
  have hf0 : f ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs U0.carrier) U0.carrier :=
    (PARTFUN1.def3 _ _ _).mpr ⟨g, hgfun, hfg, XBOOLE_1.th1 hdom hfs_sub, XBOOLE_1.th1 hrng h1.2.1⟩
  exact (ZFMISC_1.th87).mpr ⟨hn0, hf0⟩

/-- Mizar `UNIALG_2:def 14`: `Sub(U0)`, the set of all (encoded) strict subalgebras of `U0`. -/
noncomputable def Sub (U0 : UAStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (subBound U0) (fun x => ∃ U1 : UAStr.{u}, isSubAlgebra U0 U1 ∧ x = encodeUAStr U1)

theorem def14 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (x : TarskiSet.{u}) :
    x ∈ Sub U0 ↔ ∃ U1 : UAStr.{u}, isSubAlgebra U0 U1 ∧ x = encodeUAStr U1 := by
  unfold Sub; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨U1, h1, hx⟩ => ⟨hx ▸ encodeUAStr_mem_subBound hU0 h1, U1, h1, hx⟩⟩

/-- Registration: `Sub(U0)` is non-empty. -/
theorem Sub_nonempty {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    Sub U0 ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  not_mem_empty (encodeUAStr U0) (h0 ▸ (def14 hU0 _).mpr ⟨U0, th8 hU0, rfl⟩)

/-- Mizar `UNIALG_2:def 15`: `UniAlg_join(U0)`, binary join operation on `Sub(U0)`. -/
noncomputable def UniAlg_join {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product (Sub U0) (Sub U0)) (Sub U0))
    (fun p => ∃ U1 U2 : UAStr.{u}, ∃ (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      p = TARSKI.pair (TARSKI.pair (encodeUAStr U1) (encodeUAStr U2))
        (encodeUAStr (joinSubAlg hU0 h1 h2)))

theorem UniAlg_join_props {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    BINOP_1.isBinOp (UniAlg_join hU0) (Sub U0) ∧
    ∀ (U1 U2 : UAStr.{u}) (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      BINOP_1.apply2 (UniAlg_join hU0) (encodeUAStr U1) (encodeUAStr U2) =
        encodeUAStr (joinSubAlg hU0 h1 h2) := by
  have hrel : RELAT_1.isRelation (UniAlg_join hU0) := fun p hp => by
    rcases ((AXIOMS.sep_iff _ _ p).mp hp).2 with ⟨U1, U2, _, _, rfl⟩
    exact ⟨_, _, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike (UniAlg_join hU0) := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨A1, B1, hA1, hB1, e1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨A2, B2, hA2, hB2, e2⟩
    rcases TARSKI.pair_inj.mp e1 with ⟨hx1, rfl⟩
    rcases TARSKI.pair_inj.mp e2 with ⟨hx2, rfl⟩
    rcases TARSKI.pair_inj.mp (hx1.symm.trans hx2) with ⟨eA, eB⟩
    have hAeq : A1 = A2 := encodeUAStr_inj eA
    have hBeq : B1 = B2 := encodeUAStr_inj eB
    subst hAeq; subst hBeq; rfl
  have hmem : ∀ (U1 U2 : UAStr.{u}) (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      TARSKI.pair (TARSKI.pair (encodeUAStr U1) (encodeUAStr U2))
        (encodeUAStr (joinSubAlg hU0 h1 h2)) ∈ UniAlg_join hU0 := fun U1 U2 h1 h2 => by
    have hm1 : encodeUAStr U1 ∈ Sub U0 := (def14 hU0 _).mpr ⟨U1, h1, rfl⟩
    have hm2 : encodeUAStr U2 ∈ Sub U0 := (def14 hU0 _).mpr ⟨U2, h2, rfl⟩
    have hmJ : encodeUAStr (joinSubAlg hU0 h1 h2) ∈ Sub U0 :=
      (def14 hU0 _).mpr ⟨joinSubAlg hU0 h1 h2, (def13 hU0 h1 h2).1, rfl⟩
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hm1, hm2⟩, hmJ⟩, U1, U2, h1, h2, rfl⟩
  have hdom : RELAT_1.dom (UniAlg_join hU0) = ZFMISC_1.product (Sub U0) (Sub U0) := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hy).1).1
    · intro hx
      rcases (ZFMISC_1.def2 _ _ _).mp hx with ⟨a, b, ha, hb, rfl⟩
      rcases (def14 hU0 a).mp ha with ⟨U1, h1, rfl⟩
      rcases (def14 hU0 b).mp hb with ⟨U2, h2, rfl⟩
      exact ⟨_, hmem U1 U2 h1 h2⟩
  have hrng : RELAT_1.rng (UniAlg_join hU0) ⊆ Sub U0 := fun y hy => by
    rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hx⟩
    exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hx).1).2
  have hbin : BINOP_1.isBinOp (UniAlg_join hU0) (Sub U0) :=
    ⟨⟨⟨hrel, hfunlike⟩, fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1⟩, ⟨fun _ => hdom, fun h0 => absurd h0 (Sub_nonempty hU0)⟩⟩
  refine ⟨hbin, fun U1 U2 h1 h2 => ?_⟩
  exact ((FUNCT_1.th1 hfunlike).mp (hmem U1 U2 h1 h2)).2.symm

theorem def15 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    BINOP_1.isBinOp (UniAlg_join hU0) (Sub U0) ∧
    ∀ (U1 U2 : UAStr.{u}) (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      BINOP_1.apply2 (UniAlg_join hU0) (encodeUAStr U1) (encodeUAStr U2) =
        encodeUAStr (joinSubAlg hU0 h1 h2) :=
  UniAlg_join_props hU0

/-- Mizar `UNIALG_2:def 16`: `UniAlg_meet(U0)`, binary meet operation on `Sub(U0)`
(for `with_const_op U0`). -/
noncomputable def UniAlg_meet {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (hwc : isWithConstOp U0) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product (Sub U0) (Sub U0)) (Sub U0))
    (fun p => ∃ U1 U2 : UAStr.{u}, ∃ (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      p = TARSKI.pair (TARSKI.pair (encodeUAStr U1) (encodeUAStr U2))
        (encodeUAStr (meetSubAlg hU0 h1 h2 (th17 hU0 hwc h1 h2))))

theorem UniAlg_meet_props {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (hwc : isWithConstOp U0) :
    BINOP_1.isBinOp (UniAlg_meet hU0 hwc) (Sub U0) ∧
    ∀ (U1 U2 : UAStr.{u}) (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      BINOP_1.apply2 (UniAlg_meet hU0 hwc) (encodeUAStr U1) (encodeUAStr U2) =
        encodeUAStr (meetSubAlg hU0 h1 h2 (th17 hU0 hwc h1 h2)) := by
  have hrel : RELAT_1.isRelation (UniAlg_meet hU0 hwc) := fun p hp => by
    rcases ((AXIOMS.sep_iff _ _ p).mp hp).2 with ⟨U1, U2, _, _, rfl⟩
    exact ⟨_, _, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike (UniAlg_meet hU0 hwc) := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨A1, B1, hA1, hB1, e1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨A2, B2, hA2, hB2, e2⟩
    rcases TARSKI.pair_inj.mp e1 with ⟨hx1, rfl⟩
    rcases TARSKI.pair_inj.mp e2 with ⟨hx2, rfl⟩
    rcases TARSKI.pair_inj.mp (hx1.symm.trans hx2) with ⟨eA, eB⟩
    have hAeq : A1 = A2 := encodeUAStr_inj eA
    have hBeq : B1 = B2 := encodeUAStr_inj eB
    subst hAeq; subst hBeq; rfl
  have hmem : ∀ (U1 U2 : UAStr.{u}) (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      TARSKI.pair (TARSKI.pair (encodeUAStr U1) (encodeUAStr U2))
        (encodeUAStr (meetSubAlg hU0 h1 h2 (th17 hU0 hwc h1 h2))) ∈ UniAlg_meet hU0 hwc :=
    fun U1 U2 h1 h2 => by
      have hm1 : encodeUAStr U1 ∈ Sub U0 := (def14 hU0 _).mpr ⟨U1, h1, rfl⟩
      have hm2 : encodeUAStr U2 ∈ Sub U0 := (def14 hU0 _).mpr ⟨U2, h2, rfl⟩
      have hmM : encodeUAStr (meetSubAlg hU0 h1 h2 (th17 hU0 hwc h1 h2)) ∈ Sub U0 :=
        (def14 hU0 _).mpr ⟨_, (def9 hU0 h1 h2 (th17 hU0 hwc h1 h2)).1, rfl⟩
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hm1, hm2⟩, hmM⟩, U1, U2, h1, h2, rfl⟩
  have hdom : RELAT_1.dom (UniAlg_meet hU0 hwc) = ZFMISC_1.product (Sub U0) (Sub U0) := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hy).1).1
    · intro hx
      rcases (ZFMISC_1.def2 _ _ _).mp hx with ⟨a, b, ha, hb, rfl⟩
      rcases (def14 hU0 a).mp ha with ⟨U1, h1, rfl⟩
      rcases (def14 hU0 b).mp hb with ⟨U2, h2, rfl⟩
      exact ⟨_, hmem U1 U2 h1 h2⟩
  have hbin : BINOP_1.isBinOp (UniAlg_meet hU0 hwc) (Sub U0) :=
    ⟨⟨⟨hrel, hfunlike⟩, fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1⟩, ⟨fun _ => hdom, fun h0 => absurd h0 (Sub_nonempty hU0)⟩⟩
  refine ⟨hbin, fun U1 U2 h1 h2 => ?_⟩
  exact ((FUNCT_1.th1 hfunlike).mp (hmem U1 U2 h1 h2)).2.symm

theorem def16 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0) :
    BINOP_1.isBinOp (UniAlg_meet hU0 hwc) (Sub U0) ∧
    ∀ (U1 U2 : UAStr.{u}) (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2),
      BINOP_1.apply2 (UniAlg_meet hU0 hwc) (encodeUAStr U1) (encodeUAStr U2) =
        encodeUAStr (meetSubAlg hU0 h1 h2 (th17 hU0 hwc h1 h2)) :=
  UniAlg_meet_props hU0 hwc

/-- Helper: associativity of `joinSubAlg`. -/
private theorem joinSubAlg_assoc {U0 U1 U2 U3 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (h1 : isSubAlgebra U0 U1) (h2 : isSubAlgebra U0 U2) (h3 : isSubAlgebra U0 U3) :
    joinSubAlg hU0 h1 (def13 hU0 h2 h3).1 = joinSubAlg hU0 (def13 hU0 h1 h2).1 h3 := by
  have h23 := def13 hU0 h2 h3
  have h12 := def13 hU0 h1 h2
  have hL := def13 hU0 h1 h23.1
  have hR := def13 hU0 h12.1 h3
  have h1R : U1.carrier ⊆ (joinSubAlg hU0 h12.1 h3).carrier :=
    XBOOLE_1.th1 (XBOOLE_1.th1 XBOOLE_1.th7 h12.2.1)
      (XBOOLE_1.th1 XBOOLE_1.th7 hR.2.1)
  have h2R : U2.carrier ⊆ (joinSubAlg hU0 h12.1 h3).carrier :=
    XBOOLE_1.th1 (XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) h12.2.1)
      (XBOOLE_1.th1 XBOOLE_1.th7 hR.2.1)
  have h3R : U3.carrier ⊆ (joinSubAlg hU0 h12.1 h3).carrier :=
    XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) hR.2.1
  have h23R : isSubAlgebra (joinSubAlg hU0 h12.1 h3) (joinSubAlg hU0 h2 h3) :=
    h23.2.2 _ hR.1 (XBOOLE_1.th8 h2R h3R)
  have hLR : isSubAlgebra (joinSubAlg hU0 h12.1 h3) (joinSubAlg hU0 h1 h23.1) :=
    hL.2.2 _ hR.1 (XBOOLE_1.th8 h1R h23R.2.1)
  have h1L : U1.carrier ⊆ (joinSubAlg hU0 h1 h23.1).carrier :=
    XBOOLE_1.th1 XBOOLE_1.th7 hL.2.1
  have h2L : U2.carrier ⊆ (joinSubAlg hU0 h1 h23.1).carrier :=
    XBOOLE_1.th1 (XBOOLE_1.th1 XBOOLE_1.th7 h23.2.1)
      (XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) hL.2.1)
  have h3L : U3.carrier ⊆ (joinSubAlg hU0 h1 h23.1).carrier :=
    XBOOLE_1.th1 (XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) h23.2.1)
      (XBOOLE_1.th1 (by intro x hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)) hL.2.1)
  have h12L : isSubAlgebra (joinSubAlg hU0 h1 h23.1) (joinSubAlg hU0 h1 h2) :=
    h12.2.2 _ hL.1 (XBOOLE_1.th8 h1L h2L)
  have hRL : isSubAlgebra (joinSubAlg hU0 h1 h23.1) (joinSubAlg hU0 h12.1 h3) :=
    hR.2.2 _ hL.1 (XBOOLE_1.th8 h12L.2.1 h3L)
  exact th10 hLR hRL

/-- Mizar `UNIALG_2:24` (`Th24`): `UniAlg_join(U0)` is commutative. -/
theorem th24 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    BINOP_1.isCommutative (UniAlg_join hU0) (Sub U0) := by
  intro a b ha hb
  have ha' : a ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) ha
  have hb' : b ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) hb
  rcases (def14 hU0 a).mp ha' with ⟨U1, h1, rfl⟩
  rcases (def14 hU0 b).mp hb' with ⟨U2, h2, rfl⟩
  rw [(UniAlg_join_props hU0).2 U1 U2 h1 h2, (UniAlg_join_props hU0).2 U2 U1 h2 h1, th21 hU0 h1 h2]

/-- Mizar `UNIALG_2:25` (`Th25`): `UniAlg_join(U0)` is associative. -/
theorem th25 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) :
    BINOP_1.isAssociative (UniAlg_join hU0) (Sub U0) := by
  intro a b c ha hb hc
  have ha' : a ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) ha
  have hb' : b ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) hb
  have hc' : c ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) hc
  rcases (def14 hU0 a).mp ha' with ⟨U1, h1, rfl⟩
  rcases (def14 hU0 b).mp hb' with ⟨U2, h2, rfl⟩
  rcases (def14 hU0 c).mp hc' with ⟨U3, h3, rfl⟩
  have h12 := (def13 hU0 h1 h2).1
  have h23 := (def13 hU0 h2 h3).1
  rw [(UniAlg_join_props hU0).2 U1 U2 h1 h2,
      (UniAlg_join_props hU0).2 _ U3 h12 h3,
      (UniAlg_join_props hU0).2 U2 U3 h2 h3,
      (UniAlg_join_props hU0).2 U1 _ h1 h23,
      joinSubAlg_assoc hU0 h1 h2 h3]

/-- Mizar `UNIALG_2:26` (`Th26`): `UniAlg_meet(U0)` is commutative. -/
theorem th26 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0) :
    BINOP_1.isCommutative (UniAlg_meet hU0 hwc) (Sub U0) := by
  intro a b ha hb
  have ha' : a ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) ha
  have hb' : b ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) hb
  rcases (def14 hU0 a).mp ha' with ⟨U1, h1, rfl⟩
  rcases (def14 hU0 b).mp hb' with ⟨U2, h2, rfl⟩
  rw [(UniAlg_meet_props hU0 hwc).2 U1 U2 h1 h2, (UniAlg_meet_props hU0 hwc).2 U2 U1 h2 h1]
  congr 1
  exact th12 hU0 (def9 hU0 h1 h2 _).1 (def9 hU0 h2 h1 _).1 (by change U1.carrier ∩ U2.carrier = U2.carrier ∩ U1.carrier; exact XBOOLE_0.inter_comm _ _)

/-- Mizar `UNIALG_2:27` (`Th27`): `UniAlg_meet(U0)` is associative. -/
theorem th27 {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0) (hwc : isWithConstOp U0) :
    BINOP_1.isAssociative (UniAlg_meet hU0 hwc) (Sub U0) := by
  intro a b c ha hb hc
  have ha' : a ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) ha
  have hb' : b ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) hb
  have hc' : c ∈ Sub U0 := elem_mem_of_ne_empty (Sub_nonempty hU0) hc
  rcases (def14 hU0 a).mp ha' with ⟨U1, h1, rfl⟩
  rcases (def14 hU0 b).mp hb' with ⟨U2, h2, rfl⟩
  rcases (def14 hU0 c).mp hc' with ⟨U3, h3, rfl⟩
  have h12 := (def9 hU0 h1 h2 (th17 hU0 hwc h1 h2)).1
  have h23 := (def9 hU0 h2 h3 (th17 hU0 hwc h2 h3)).1
  rw [(UniAlg_meet_props hU0 hwc).2 U1 U2 h1 h2,
      (UniAlg_meet_props hU0 hwc).2 _ U3 h12 h3,
      (UniAlg_meet_props hU0 hwc).2 U2 U3 h2 h3,
      (UniAlg_meet_props hU0 hwc).2 U1 _ h1 h23]
  congr 1
  exact th12 hU0 (def9 hU0 h1 h23 _).1 (def9 hU0 h12 h3 _).1
    (by change U1.carrier ∩ (U2.carrier ∩ U3.carrier) = (U1.carrier ∩ U2.carrier) ∩ U3.carrier
        exact XBOOLE_1.th16.symm)

/-- Mizar `UNIALG_2:def 17`: `UnSubAlLattice(U0) = LattStr (# Sub(U0), UniAlg_join(U0), UniAlg_meet(U0) #)`. -/
noncomputable def UnSubAlLattice {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (hwc : isWithConstOp U0) : LATTICES.LattStr.{u} where
  carrier := Sub U0
  L_meet := UniAlg_meet hU0 hwc
  hMeet := (UniAlg_meet_props hU0 hwc).1
  L_join := UniAlg_join hU0
  hJoin := (UniAlg_join_props hU0).1

/-- Coherence registration: `UnSubAlLattice(U0)` is a `Lattice`. -/
theorem UnSubAlLattice_isLattice {U0 : UAStr.{u}} (hU0 : isUniversalAlgebra U0)
    (hwc : isWithConstOp U0) :
    LATTICES.isLattice (UnSubAlLattice hU0 hwc) := by
  have hne : ¬ STRUCT_0.isEmpty (UnSubAlLattice hU0 hwc).toOneSorted :=
    fun h0 => Sub_nonempty hU0 h0
  have hjc : LATTICES.isJoinCommutative (UnSubAlLattice hU0 hwc).toJoinSemiLattStr :=
    fun a b ha hb => th24 hU0 a b (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨a, ha⟩), ha⟩)
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨b, hb⟩), hb⟩)
  have hja : LATTICES.isJoinAssociative (UnSubAlLattice hU0 hwc).toJoinSemiLattStr :=
    fun a b c ha hb hc => th25 hU0 a b c
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨a, ha⟩), ha⟩)
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨b, hb⟩), hb⟩)
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨c, hc⟩), hc⟩)
  have hmc : LATTICES.isMeetCommutative (UnSubAlLattice hU0 hwc).toMeetSemiLattStr :=
    fun a b ha hb => th26 hU0 hwc a b (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨a, ha⟩), ha⟩)
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨b, hb⟩), hb⟩)
  have hma : LATTICES.isMeetAssociative (UnSubAlLattice hU0 hwc).toMeetSemiLattStr :=
    fun a b c ha hb hc => th27 hU0 hwc a b c
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨a, ha⟩), ha⟩)
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨b, hb⟩), hb⟩)
      (Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨c, hc⟩), hc⟩)
  have hmabs : LATTICES.isMeetAbsorbing (UnSubAlLattice hU0 hwc) := fun a b ha hb => by
    rcases (def14 hU0 a).mp ha with ⟨U1, h1, rfl⟩
    rcases (def14 hU0 b).mp hb with ⟨U2, h2, rfl⟩
    change BINOP_1.apply2 (UniAlg_join hU0)
      (BINOP_1.apply2 (UniAlg_meet hU0 hwc) (encodeUAStr U1) (encodeUAStr U2))
      (encodeUAStr U2) = encodeUAStr U2
    rw [(UniAlg_meet_props hU0 hwc).2 U1 U2 h1 h2,
        (UniAlg_join_props hU0).2 _ U2 (def9 hU0 h1 h2 _).1 h2,
        th23 hU0 hwc h1 h2]
  have hjabs : LATTICES.isJoinAbsorbing (UnSubAlLattice hU0 hwc) := fun a b ha hb => by
    rcases (def14 hU0 a).mp ha with ⟨U1, h1, rfl⟩
    rcases (def14 hU0 b).mp hb with ⟨U2, h2, rfl⟩
    change BINOP_1.apply2 (UniAlg_meet hU0 hwc) (encodeUAStr U1)
      (BINOP_1.apply2 (UniAlg_join hU0) (encodeUAStr U1) (encodeUAStr U2)) = encodeUAStr U1
    rw [(UniAlg_join_props hU0).2 U1 U2 h1 h2,
        (UniAlg_meet_props hU0 hwc).2 U1 _ h1 (def13 hU0 h1 h2).1,
        th22 hU0 hwc h1 h2]
  exact ⟨hne, hjc, hja, hmabs, hmc, hma, hjabs⟩

end UNIALG_2

