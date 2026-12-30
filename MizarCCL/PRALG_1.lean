/-
Copyright (c) 1993-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/pralg_1.miz`.
Authors: Beata Madras (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.MCART_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_5
public import MizarCCL.CARD_3
public import MizarCCL.MARGREL1
public import MizarCCL.UNIALG_1
public import MizarCCL.UNIALG_2
public import MizarCCL.PBOOLE

/-!
# Product of Family of Universal Algebras

1–1 Lean 4 translation of Mizar article `PRALG_1`
(`vendor/mml/pralg_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 231 in `mizarccl_translation_order.yaml`).

Covers:
- Product of two universal algebras: `pr1`/`pr2` on finite sequences of pairs (`def1`–`def2`),
  binary product of operations `[[:f1, f2:]]` (`def3`), `Opers(U1, U2)` (`def4`),
  `[:U1, U2:]` (`def5`), `Inv(A, B)` (`def6`), and theorems `th1`–`th7`;
- Trivial algebra: `TrivialOp k` (`def7`), `TrivialOps f` (`def8`),
  `Trivial_Algebra f` (`def9`), and theorems `th8`–`th10`;
- Product of a family of universal algebras: `Univ_Alg-yielding` (`def10`),
  `1-sorted-yielding` (`def11`), `equal-signature` (`def12`), `Carrier A` (`def13`),
  `ComSign A` (`def14`), `ManySortedOperation` (`def15`), `equal-arity` (`def16`),
  `th11`, `F..f` (`def17`–`def18`), `ComAr O` (`def19`), `EmptySeq A` (`def20`),
  `[[: O :]]` (`def21`), `ProdOp(A, n)` (`def22`), `ProdOpSeq A` (`def23`),
  `ProdUnivAlg A` (`def24`), and all cluster/redefinition registrations.
-/

@[expose] public section

universe u

namespace PRALG_1

attribute [local instance] Classical.propDecidable

open TarskiSet UNIALG_1 UNIALG_2
open scoped XBOOLE_0

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem pf_dom_sub {f X Y : TarskiSet.{u}} (hpf : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.dom f ⊆ X := fun x hx => by
  rcases (RELAT_1.dom_iff f x).mp hx with ⟨y, hxy⟩
  exact ((ZFMISC_1.th87).mp (hpf.2 _ hxy)).1

private theorem pf_rng_sub {f X Y : TarskiSet.{u}} (hpf : PARTFUN1.isPartFunc f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
  exact ((ZFMISC_1.th87).mp (hpf.2 _ hxy)).2

/-- Helper: a relation `f` that is a function with `dom f ⊆ X` and `rng f ⊆ Y` is a `PartFunc of X, Y`. -/
private theorem partFunc_of_dom_rng {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hd : RELAT_1.dom f ⊆ X) (hr : RELAT_1.rng f ⊆ Y) :
    PARTFUN1.isPartFunc f X Y :=
  ⟨hf, fun p hp => by
    rcases hf.1 p hp with ⟨x, y, rfl⟩
    exact (ZFMISC_1.th87).mpr ⟨hd x ((RELAT_1.dom_iff f x).mpr ⟨y, hp⟩),
      hr y ((RELAT_1.rng_iff f y).mpr ⟨x, hp⟩)⟩⟩

/-- Helper: for a homogeneous, quasi-total, non-empty `PartFunc of A*, A`,
`dom f = (arity f)-tuples_on A`. -/
theorem hqn_dom_eq_tuplesOn {A f : TarskiSet.{u}}
    (hpf : PARTFUN1.isPartFunc f (FINSEQ_1.finSeqs A) A)
    (hhom : MARGREL1.isHomogeneous f) (hqt : MARGREL1.isQuasiTotal A f)
    (hne : f ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = FINSEQ_2.tuplesOn (MARGREL1.arity f) A := by
  have hdne : RELAT_1.dom f ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hne (RELAT_1.th41 hpf.1.1 (Or.inl h0))
  rcases exists_mem_of_ne_empty hdne with ⟨x0, hx0⟩
  have hx0_fs : FINSEQ_1.isFinSequenceOf A x0 :=
    (FINSEQ_1.def11 A x0).mp (pf_dom_sub hpf x0 hx0)
  have har : MARGREL1.arity f = FINSEQ_1.len x0 :=
    (MARGREL1.def25 hhom).1 ⟨x0, hx0_fs.1, hx0⟩ x0 hx0_fs.1 hx0
  apply TARSKI.extensionality; intro s
  rw [FINSEQ_2.mem_tuplesOn_iff]
  constructor
  · intro hs
    have hs_fs : FINSEQ_1.isFinSequenceOf A s :=
      (FINSEQ_1.def11 A s).mp (pf_dom_sub hpf s hs)
    exact ⟨hs_fs, ((MARGREL1.def25 hhom).1 ⟨s, hs_fs.1, hs⟩ s hs_fs.1 hs).symm⟩
  · rintro ⟨hs_fs, hslen⟩
    exact hqt x0 s hx0_fs hs_fs (har.symm.trans hslen.symm) hx0

/-- Helper: `(k-tuples_on A)` is non-empty when `A ≠ ∅` and `k : Nat`. -/
private theorem tuplesOn_nonempty {k A : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hA : A ≠ (∅ : TarskiSet.{u})) :
    FINSEQ_2.tuplesOn k A ≠ (∅ : TarskiSet.{u}) := by
  rcases exists_mem_of_ne_empty hA with ⟨a, ha⟩
  have hfun := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg k) a
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a) = FINSEQ_1.Seg k :=
    (FUNCOP_1.th13 (FINSEQ_1.Seg k) a).1
  have hrng : RELAT_1.rng (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a) ⊆ A := fun y hy => by
    rw [(TARSKI.def1 a y).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg k) a).2 y hy)]
    exact ha
  have hfs : FINSEQ_1.isFinSequence (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a) := ⟨hfun, k, hk, hdom⟩
  have hlen : FINSEQ_1.len (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a) = k :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hk ((FINSEQ_1.def3 hfs).trans hdom)
  intro h0
  have hm : FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a ∈ FINSEQ_2.tuplesOn k A :=
    (FINSEQ_2.mem_tuplesOn_iff k A _).mpr ⟨⟨hfs, hrng⟩, hlen⟩
  rw [h0] at hm; exact not_mem_empty _ hm

/-- Helper: if `dom f = k-tuples_on A` with `A ≠ ∅` and `k : Nat`, then `f` is
homogeneous, quasi-total, non-empty, and `arity f = k`. -/
theorem hqn_of_dom_tuplesOn {k A f : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hA : A ≠ (∅ : TarskiSet.{u})) (_hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = FINSEQ_2.tuplesOn k A) :
    MARGREL1.isHomogeneous f ∧ MARGREL1.isQuasiTotal A f ∧
    f ≠ (∅ : TarskiSet.{u}) ∧ MARGREL1.arity f = k := by
  have hhom : MARGREL1.isHomogeneous f := by
    intro g1 g2 _ _ hg1 hg2
    rw [hdom, FINSEQ_2.mem_tuplesOn_iff] at hg1 hg2
    exact (FINSEQ_3.th29 hg1.1.1 hg2.1.1).mp (hg1.2.trans hg2.2.symm)
  have hqt : MARGREL1.isQuasiTotal A f := by
    intro x y _ hy hlen hx
    rw [hdom, FINSEQ_2.mem_tuplesOn_iff] at hx ⊢
    exact ⟨hy, hlen.symm.trans hx.2⟩
  have hne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hdom0 : RELAT_1.dom f = ∅ := h0 ▸ RELAT_1.th38.1
    exact tuplesOn_nonempty hk hA (hdom.symm.trans hdom0)
  rcases exists_mem_of_ne_empty (tuplesOn_nonempty hk hA) with ⟨x0, hx0⟩
  have hx0' := (FINSEQ_2.mem_tuplesOn_iff k A x0).mp hx0
  have har : MARGREL1.arity f = k :=
    ((MARGREL1.def25 hhom).1 ⟨x0, hx0'.1.1, hdom.symm ▸ hx0⟩ x0 hx0'.1.1 (hdom.symm ▸ hx0)).trans hx0'.2
  exact ⟨hhom, hqt, hne, har⟩

/-! ## Product of Two Algebras (`Def1`–`Def6`, `Th1`–`Th7`) -/

/-- Mizar `PRALG_1:def 1`: for `h1 : FinSequence of [:A, B:]`, `pr1 h1` is a `FinSequence of A`
with `len (pr1 h1) = len h1` and `(pr1 h1).n = (h1.n)`1`. -/
theorem def1 {A B h1 : TarskiSet.{u}}
    (hh : FINSEQ_1.isFinSequenceOf (ZFMISC_1.product A B) h1) :
    FINSEQ_1.isFinSequenceOf A (MCART_1.pr1 h1) ∧
    FINSEQ_1.len (MCART_1.pr1 h1) = FINSEQ_1.len h1 ∧
    ∀ n, n ∈ RELAT_1.dom (MCART_1.pr1 h1) →
      FUNCT_1.apply (MCART_1.pr1 h1) n = XTUPLE_0.fst (FUNCT_1.apply h1 n) := by
  have hs := MCART_1.pr1_spec h1
  have hfs : FINSEQ_1.isFinSequence (MCART_1.pr1 h1) :=
    ⟨hs.1, FINSEQ_1.len h1, FINSEQ_1.len_isNatural hh.1, hs.2.1.trans (FINSEQ_1.def3 hh.1).symm⟩
  have hlen : FINSEQ_1.len (MCART_1.pr1 h1) = FINSEQ_1.len h1 :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hh.1)
      ((FINSEQ_1.def3 hfs).trans (hs.2.1.trans (FINSEQ_1.def3 hh.1).symm))
  have hrng : RELAT_1.rng (MCART_1.pr1 h1) ⊆ A := by
    intro y hy
    rcases (FUNCT_1.def3 hs.1.2).mp hy with ⟨n, hn, rfl⟩
    have hnh : n ∈ RELAT_1.dom h1 := hs.2.1 ▸ hn
    rw [hs.2.2 n hnh]
    have hp : FUNCT_1.apply h1 n ∈ ZFMISC_1.product A B :=
      hh.2 _ ((FUNCT_1.def3 hh.1.1.2).mpr ⟨n, hnh, rfl⟩)
    rcases (ZFMISC_1.def2 A B _).mp hp with ⟨a, b, ha, _, hab⟩
    rw [hab, XTUPLE_0.fst_pair]; exact ha
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => hs.2.2 n (hs.2.1 ▸ hn)⟩

/-- Mizar `PRALG_1:def 2`: for `h1 : FinSequence of [:A, B:]`, `pr2 h1` is a `FinSequence of B`
with `len (pr2 h1) = len h1` and `(pr2 h1).n = (h1.n)`2`. -/
theorem def2 {A B h1 : TarskiSet.{u}}
    (hh : FINSEQ_1.isFinSequenceOf (ZFMISC_1.product A B) h1) :
    FINSEQ_1.isFinSequenceOf B (MCART_1.pr2 h1) ∧
    FINSEQ_1.len (MCART_1.pr2 h1) = FINSEQ_1.len h1 ∧
    ∀ n, n ∈ RELAT_1.dom (MCART_1.pr2 h1) →
      FUNCT_1.apply (MCART_1.pr2 h1) n = XTUPLE_0.snd (FUNCT_1.apply h1 n) := by
  have hs := MCART_1.pr2_spec h1
  have hfs : FINSEQ_1.isFinSequence (MCART_1.pr2 h1) :=
    ⟨hs.1, FINSEQ_1.len h1, FINSEQ_1.len_isNatural hh.1, hs.2.1.trans (FINSEQ_1.def3 hh.1).symm⟩
  have hlen : FINSEQ_1.len (MCART_1.pr2 h1) = FINSEQ_1.len h1 :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hh.1)
      ((FINSEQ_1.def3 hfs).trans (hs.2.1.trans (FINSEQ_1.def3 hh.1).symm))
  have hrng : RELAT_1.rng (MCART_1.pr2 h1) ⊆ B := by
    intro y hy
    rcases (FUNCT_1.def3 hs.1.2).mp hy with ⟨n, hn, rfl⟩
    have hnh : n ∈ RELAT_1.dom h1 := hs.2.1 ▸ hn
    rw [hs.2.2 n hnh]
    have hp : FUNCT_1.apply h1 n ∈ ZFMISC_1.product A B :=
      hh.2 _ ((FUNCT_1.def3 hh.1.1.2).mpr ⟨n, hnh, rfl⟩)
    rcases (ZFMISC_1.def2 A B _).mp hp with ⟨a, b, _, hb, hab⟩
    rw [hab, XTUPLE_0.snd_pair]; exact hb
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => hs.2.2 n (hs.2.1 ▸ hn)⟩

/-- Mizar `PRALG_1:def 3`: `[[:f1, f2:]]`, the binary product of two operations
`f1 : PartFunc of A*, A` and `f2 : PartFunc of B*, B`. -/
noncomputable def prodOp2 (A B f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (FINSEQ_2.tuplesOn (MARGREL1.arity f1) (ZFMISC_1.product A B))
      (fun h => TARSKI.pair (FUNCT_1.apply f1 (MCART_1.pr1 h)) (FUNCT_1.apply f2 (MCART_1.pr2 h))))

theorem def3 {A B f1 f2 : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hpf1 : PARTFUN1.isPartFunc f1 (FINSEQ_1.finSeqs A) A)
    (hhom1 : MARGREL1.isHomogeneous f1) (hqt1 : MARGREL1.isQuasiTotal A f1) (hne1 : f1 ≠ ∅)
    (hpf2 : PARTFUN1.isPartFunc f2 (FINSEQ_1.finSeqs B) B)
    (hhom2 : MARGREL1.isHomogeneous f2) (hqt2 : MARGREL1.isQuasiTotal B f2) (hne2 : f2 ≠ ∅)
    (har : MARGREL1.arity f1 = MARGREL1.arity f2) :
    PARTFUN1.isPartFunc (prodOp2 A B f1 f2) (FINSEQ_1.finSeqs (ZFMISC_1.product A B)) (ZFMISC_1.product A B) ∧
    MARGREL1.isHomogeneous (prodOp2 A B f1 f2) ∧
    MARGREL1.isQuasiTotal (ZFMISC_1.product A B) (prodOp2 A B f1 f2) ∧
    prodOp2 A B f1 f2 ≠ (∅ : TarskiSet.{u}) ∧
    RELAT_1.dom (prodOp2 A B f1 f2) = FINSEQ_2.tuplesOn (MARGREL1.arity f1) (ZFMISC_1.product A B) ∧
    ∀ h, h ∈ RELAT_1.dom (prodOp2 A B f1 f2) →
      FUNCT_1.apply (prodOp2 A B f1 f2) h =
        TARSKI.pair (FUNCT_1.apply f1 (MCART_1.pr1 h)) (FUNCT_1.apply f2 (MCART_1.pr2 h)) := by
  have hspec := Classical.choose_spec
    (FUNCT_1.sch_Lambda (FINSEQ_2.tuplesOn (MARGREL1.arity f1) (ZFMISC_1.product A B))
      (fun h => TARSKI.pair (FUNCT_1.apply f1 (MCART_1.pr1 h)) (FUNCT_1.apply f2 (MCART_1.pr2 h))))
  change FUNCT_1.isFunction (prodOp2 A B f1 f2) ∧
    RELAT_1.dom (prodOp2 A B f1 f2) = FINSEQ_2.tuplesOn (MARGREL1.arity f1) (ZFMISC_1.product A B) ∧
    ∀ h, h ∈ FINSEQ_2.tuplesOn (MARGREL1.arity f1) (ZFMISC_1.product A B) →
      FUNCT_1.apply (prodOp2 A B f1 f2) h =
        TARSKI.pair (FUNCT_1.apply f1 (MCART_1.pr1 h)) (FUNCT_1.apply f2 (MCART_1.pr2 h)) at hspec
  have hAB : ZFMISC_1.product A B ≠ (∅ : TarskiSet.{u}) := by
    rcases exists_mem_of_ne_empty hA with ⟨a, ha⟩
    rcases exists_mem_of_ne_empty hB with ⟨b, hb⟩
    intro h0
    have hm : TARSKI.pair a b ∈ ZFMISC_1.product A B := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  have hhqn := hqn_of_dom_tuplesOn (MARGREL1.def25_isNatural f1) hAB hspec.1 hspec.2.1
  have hdom1 := hqn_dom_eq_tuplesOn hpf1 hhom1 hqt1 hne1
  have hdom2 := hqn_dom_eq_tuplesOn hpf2 hhom2 hqt2 hne2
  have hdom_sub : RELAT_1.dom (prodOp2 A B f1 f2) ⊆ FINSEQ_1.finSeqs (ZFMISC_1.product A B) := by
    intro h hh
    rw [hspec.2.1, FINSEQ_2.mem_tuplesOn_iff] at hh
    exact (FINSEQ_1.def11 _ _).mpr hh.1
  have hrng_sub : RELAT_1.rng (prodOp2 A B f1 f2) ⊆ ZFMISC_1.product A B := by
    intro y hy
    rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨h, hh, rfl⟩
    have hh' : h ∈ FINSEQ_2.tuplesOn (MARGREL1.arity f1) (ZFMISC_1.product A B) := hspec.2.1 ▸ hh
    rw [hspec.2.2 h hh']
    rcases (FINSEQ_2.mem_tuplesOn_iff _ _ h).mp hh' with ⟨hh_fs, hh_len⟩
    have hp1 := def1 hh_fs
    have hp2 := def2 hh_fs
    have h1dom : MCART_1.pr1 h ∈ RELAT_1.dom f1 := by
      rw [hdom1, FINSEQ_2.mem_tuplesOn_iff]
      exact ⟨hp1.1, hp1.2.1.trans hh_len⟩
    have h2dom : MCART_1.pr2 h ∈ RELAT_1.dom f2 := by
      rw [hdom2, FINSEQ_2.mem_tuplesOn_iff]
      exact ⟨hp2.1, hp2.2.1.trans (hh_len.trans har)⟩
    have h1mem : FUNCT_1.apply f1 (MCART_1.pr1 h) ∈ A :=
      pf_rng_sub hpf1 _ ((FUNCT_1.def3 hpf1.1.2).mpr ⟨_, h1dom, rfl⟩)
    have h2mem : FUNCT_1.apply f2 (MCART_1.pr2 h) ∈ B :=
      pf_rng_sub hpf2 _ ((FUNCT_1.def3 hpf2.1.2).mpr ⟨_, h2dom, rfl⟩)
    exact (ZFMISC_1.th87).mpr ⟨h1mem, h2mem⟩
  exact ⟨partFunc_of_dom_rng hspec.1 hdom_sub hrng_sub, hhqn.1, hhqn.2.1, hhqn.2.2.1,
    hspec.2.1, fun h hh => hspec.2.2 h (hspec.2.1 ▸ hh)⟩

theorem prodOp2_arity {A B f1 f2 : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hpf1 : PARTFUN1.isPartFunc f1 (FINSEQ_1.finSeqs A) A)
    (hhom1 : MARGREL1.isHomogeneous f1) (hqt1 : MARGREL1.isQuasiTotal A f1) (hne1 : f1 ≠ ∅)
    (hpf2 : PARTFUN1.isPartFunc f2 (FINSEQ_1.finSeqs B) B)
    (hhom2 : MARGREL1.isHomogeneous f2) (hqt2 : MARGREL1.isQuasiTotal B f2) (hne2 : f2 ≠ ∅)
    (har : MARGREL1.arity f1 = MARGREL1.arity f2) :
    MARGREL1.arity (prodOp2 A B f1 f2) = MARGREL1.arity f1 := by
  have hd := def3 hA hB hpf1 hhom1 hqt1 hne1 hpf2 hhom2 hqt2 hne2 har
  have hAB : ZFMISC_1.product A B ≠ (∅ : TarskiSet.{u}) := by
    rcases exists_mem_of_ne_empty hA with ⟨a, ha⟩
    rcases exists_mem_of_ne_empty hB with ⟨b, hb⟩
    intro h0
    have hm : TARSKI.pair a b ∈ ZFMISC_1.product A B := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  exact (hqn_of_dom_tuplesOn (MARGREL1.def25_isNatural f1) hAB hd.1.1 hd.2.2.2.2.1).2.2.2

/-- Mizar `PRALG_1:def 4`: `Opers(U1, U2)`, the sequence of binary product operations. -/
noncomputable def Opers2 (U1 U2 : UAStr.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len U1.charact))
      (fun n => prodOp2 U1.carrier U2.carrier (FUNCT_1.apply U1.charact n) (FUNCT_1.apply U2.charact n)))

private theorem Opers2_spec (U1 U2 : UAStr.{u}) :
    FUNCT_1.isFunction (Opers2 U1 U2) ∧
    RELAT_1.dom (Opers2 U1 U2) = FINSEQ_1.Seg (FINSEQ_1.len U1.charact) ∧
    ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len U1.charact) →
      FUNCT_1.apply (Opers2 U1 U2) n =
        prodOp2 U1.carrier U2.carrier (FUNCT_1.apply U1.charact n) (FUNCT_1.apply U2.charact n) :=
  Classical.choose_spec
    (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len U1.charact))
      (fun n => prodOp2 U1.carrier U2.carrier (FUNCT_1.apply U1.charact n) (FUNCT_1.apply U2.charact n)))

/-- Helper: if `U1, U2` are similar universal algebras and `n ∈ dom U1.charact`, then
`n ∈ dom U2.charact` and `arity (U1.charact.n) = arity (U2.charact.n)`. -/
private theorem similar_op_arity {U1 U2 : UAStr.{u}}
    (hsim : UNIALG_2.areSimilar U1 U2) {n : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom U1.charact) :
    n ∈ RELAT_1.dom U2.charact ∧
    MARGREL1.arity (FUNCT_1.apply U1.charact n) = MARGREL1.arity (FUNCT_1.apply U2.charact n) := by
  have hs1 := UNIALG_1.def4 U1
  have hs2 := UNIALG_1.def4 U2
  have hfs1 := (UNIALG_1.signature_isFinSequenceOf_NAT U1).1
  have hlen : FINSEQ_1.len U1.charact = FINSEQ_1.len U2.charact :=
    hs1.1.symm.trans ((congrArg FINSEQ_1.len hsim).trans hs2.1)
  have hdom_eq : RELAT_1.dom U1.charact = RELAT_1.dom U2.charact :=
    (FINSEQ_3.th29 U1.charact_isPFuncFinSequence.1 U2.charact_isPFuncFinSequence.1).mp hlen
  have hn2 : n ∈ RELAT_1.dom U2.charact := hdom_eq ▸ hn
  have hns1 : n ∈ RELAT_1.dom (UNIALG_1.signature U1) :=
    ((FINSEQ_3.th29 hfs1 U1.charact_isPFuncFinSequence.1).mp hs1.1).symm ▸ hn
  have hns2 : n ∈ RELAT_1.dom (UNIALG_1.signature U2) := hsim ▸ hns1
  have har : MARGREL1.arity (FUNCT_1.apply U1.charact n) =
      MARGREL1.arity (FUNCT_1.apply U2.charact n) := by
    rw [← hs1.2 n hns1 _ rfl, ← hs2.2 n hns2 _ rfl, hsim]
  exact ⟨hn2, har⟩

theorem def4 {U1 U2 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2) :
    MARGREL1.isPFuncFinSequence (ZFMISC_1.product U1.carrier U2.carrier) (Opers2 U1 U2) ∧
    FINSEQ_1.len (Opers2 U1 U2) = FINSEQ_1.len U1.charact ∧
    ∀ n, n ∈ RELAT_1.dom (Opers2 U1 U2) →
      FUNCT_1.apply (Opers2 U1 U2) n =
        prodOp2 U1.carrier U2.carrier (FUNCT_1.apply U1.charact n) (FUNCT_1.apply U2.charact n) := by
  have hs := Opers2_spec U1 U2
  have hlen1N := FINSEQ_1.len_isNatural U1.charact_isPFuncFinSequence.1
  have hfs : FINSEQ_1.isFinSequence (Opers2 U1 U2) := ⟨hs.1, FINSEQ_1.len U1.charact, hlen1N, hs.2.1⟩
  have hlen : FINSEQ_1.len (Opers2 U1 U2) = FINSEQ_1.len U1.charact :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hlen1N ((FINSEQ_1.def3 hfs).trans hs.2.1)
  have hrng : RELAT_1.rng (Opers2 U1 U2) ⊆
      PARTFUN1.PFuncs (FINSEQ_1.finSeqs (ZFMISC_1.product U1.carrier U2.carrier))
        (ZFMISC_1.product U1.carrier U2.carrier) := by
    intro y hy
    rcases (FUNCT_1.def3 hs.1.2).mp hy with ⟨n, hn, rfl⟩
    have hnseg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len U1.charact) := hs.2.1 ▸ hn
    have hn1 : n ∈ RELAT_1.dom U1.charact := (FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1).symm ▸ hnseg
    rcases similar_op_arity hsim hn1 with ⟨hn2, har⟩
    have hop1 := UNIALG_2.operation_props hU1 ((FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩)
    have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩)
    have hd3 := def3 hU1.1 hU2.1 hop1.1 hop1.2.1 hop1.2.2.1 hop1.2.2.2
      hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2 har
    rw [hs.2.2 n hnseg]
    exact PARTFUN1.th45 hd3.1
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => hs.2.2 n (hs.2.1 ▸ hn)⟩

/-- Mizar `PRALG_1:def 5`: `[:U1, U2:]`, the product of two similar universal algebras. -/
noncomputable def prodUAStr {U1 U2 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2) : UAStr.{u} where
  carrier := ZFMISC_1.product U1.carrier U2.carrier
  charact := Opers2 U1 U2
  charact_isPFuncFinSequence := (def4 hU1 hU2 hsim).1

/-- Mizar `PRALG_1:1` (`Th1`): `[:U1, U2:]` is a `Universal_Algebra`. -/
theorem th1 {U1 U2 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2) :
    isUniversalAlgebra (prodUAStr hU1 hU2 hsim) := by
  have hd4 := def4 hU1 hU2 hsim
  have hspec := Opers2_spec U1 U2
  have hAB : ZFMISC_1.product U1.carrier U2.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases exists_mem_of_ne_empty hU1.1 with ⟨a, ha⟩
    rcases exists_mem_of_ne_empty hU2.1 with ⟨b, hb⟩
    intro h0
    have hm : TARSKI.pair a b ∈ ZFMISC_1.product U1.carrier U2.carrier := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  have hdom_eq : RELAT_1.dom (Opers2 U1 U2) = RELAT_1.dom U1.charact :=
    hspec.2.1.trans (FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1)
  have hhom : isPartial (prodUAStr hU1 hU2 hsim) := by
    intro n h hn heq
    have hn1 : n ∈ RELAT_1.dom U1.charact := hdom_eq ▸ hn
    rcases similar_op_arity hsim hn1 with ⟨hn2, har⟩
    have hop1 := UNIALG_2.operation_props hU1 ((FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩)
    have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩)
    rw [heq, show (prodUAStr hU1 hU2 hsim).charact = Opers2 U1 U2 from rfl, hd4.2.2 n hn]
    exact (def3 hU1.1 hU2.1 hop1.1 hop1.2.1 hop1.2.2.1 hop1.2.2.2
      hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2 har).2.1
  have hqt : isQuasiTotal (prodUAStr hU1 hU2 hsim) := by
    intro n h hn heq
    have hn1 : n ∈ RELAT_1.dom U1.charact := hdom_eq ▸ hn
    rcases similar_op_arity hsim hn1 with ⟨hn2, har⟩
    have hop1 := UNIALG_2.operation_props hU1 ((FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩)
    have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩)
    rw [heq, show (prodUAStr hU1 hU2 hsim).charact = Opers2 U1 U2 from rfl, hd4.2.2 n hn]
    exact (def3 hU1.1 hU2.1 hop1.1 hop1.2.1 hop1.2.2.1 hop1.2.2.2
      hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2 har).2.2.1
  have hne_ch : Opers2 U1 U2 ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hdom0 : RELAT_1.dom U1.charact = ∅ := hdom_eq.symm.trans (h0 ▸ RELAT_1.th38.1)
    exact hU1.2.2.2.1 (RELAT_1.th41 U1.charact_isPFuncFinSequence.1.1.1 (Or.inl hdom0))
  have hne_val : ∀ n, n ∈ RELAT_1.dom (Opers2 U1 U2) → FUNCT_1.apply (Opers2 U1 U2) n ≠ ∅ := by
    intro n hn
    have hn1 : n ∈ RELAT_1.dom U1.charact := hdom_eq ▸ hn
    rcases similar_op_arity hsim hn1 with ⟨hn2, har⟩
    have hop1 := UNIALG_2.operation_props hU1 ((FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn1, rfl⟩)
    have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩)
    rw [hd4.2.2 n hn]
    exact (def3 hU1.1 hU2.1 hop1.1 hop1.2.1 hop1.2.2.1 hop1.2.2.2
      hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2 har).2.2.2.1
  exact ⟨hAB, hhom, hqt, hne_ch, hne_val⟩

/-- Mizar `PRALG_1:def 6`: `Inv(A, B)`, the swap bijection `[:A, B:] → [:B, A:]`. -/
noncomputable def Inv (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (ZFMISC_1.product A B)
      (fun a => TARSKI.pair (XTUPLE_0.snd a) (XTUPLE_0.fst a)))

theorem def6 {A B : TarskiSet.{u}} :
    FUNCT_2.isFunctionOf (Inv A B) (ZFMISC_1.product A B) (ZFMISC_1.product B A) ∧
    ∀ a, a ∈ ZFMISC_1.product A B →
      FUNCT_1.apply (Inv A B) a = TARSKI.pair (XTUPLE_0.snd a) (XTUPLE_0.fst a) := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda (ZFMISC_1.product A B)
      (fun a => TARSKI.pair (XTUPLE_0.snd a) (XTUPLE_0.fst a)))
  change FUNCT_1.isFunction (Inv A B) ∧
    RELAT_1.dom (Inv A B) = ZFMISC_1.product A B ∧
    ∀ a, a ∈ ZFMISC_1.product A B →
      FUNCT_1.apply (Inv A B) a = TARSKI.pair (XTUPLE_0.snd a) (XTUPLE_0.fst a) at hs
  have hrel : RELSET_1.isRelationOf (Inv A B) (ZFMISC_1.product A B) (ZFMISC_1.product B A) := by
    intro p hp
    rcases hs.1.1 p hp with ⟨a, y, rfl⟩
    have ha : a ∈ ZFMISC_1.product A B := hs.2.1 ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply (Inv A B) a := (FUNCT_1.th1 hs.1.2).mp hp |>.2
    rw [hy, hs.2.2 a ha]
    rcases (ZFMISC_1.def2 A B a).mp ha with ⟨x1, x2, hx1, hx2, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact (ZFMISC_1.th87).mpr ⟨ha, (ZFMISC_1.th87).mpr ⟨hx2, hx1⟩⟩
  have hq : FUNCT_2.isQuasiTotal (Inv A B) (ZFMISC_1.product A B) (ZFMISC_1.product B A) :=
    ⟨fun _ => hs.2.1, fun h0 => by
      have : ZFMISC_1.product A B = ∅ := by
        apply TARSKI.extensionality; intro x
        constructor
        · intro hx
          rcases (ZFMISC_1.def2 A B x).mp hx with ⟨a, b, ha, hb, _⟩
          have hm : TARSKI.pair b a ∈ ZFMISC_1.product B A := (ZFMISC_1.th87).mpr ⟨hb, ha⟩
          rw [h0] at hm; exact (not_mem_empty _ hm).elim
        · intro hx; exact (not_mem_empty _ hx).elim
      exact RELAT_1.th41 hs.1.1 (Or.inl (hs.2.1.trans this))⟩
  exact ⟨⟨⟨hs.1, hrel⟩, hq⟩, hs.2.2⟩

/-- Mizar `PRALG_1:2`: `rng (Inv(A, B)) = [:B, A:]`. -/
theorem th2 {A B : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (Inv A B) = ZFMISC_1.product B A := by
  have hd := def6 (A := A) (B := B)
  have hBA : ZFMISC_1.product B A ≠ (∅ : TarskiSet.{u}) := by
    rcases exists_mem_of_ne_empty hB with ⟨b, hb⟩
    rcases exists_mem_of_ne_empty hA with ⟨a, ha⟩
    intro h0
    have hm : TARSKI.pair b a ∈ ZFMISC_1.product B A := (ZFMISC_1.th87).mpr ⟨hb, ha⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  apply TARSKI.extensionality; intro y
  constructor
  · intro hy
    rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hd.1.1.2 _ hxy)).2
  · intro hy
    rcases (ZFMISC_1.def2 B A y).mp hy with ⟨b, a, hb, ha, rfl⟩
    have hab : TARSKI.pair a b ∈ ZFMISC_1.product A B := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    have hdom : TARSKI.pair a b ∈ RELAT_1.dom (Inv A B) := (hd.1.2.1 hBA).symm ▸ hab
    refine (FUNCT_1.def3 hd.1.1.1.2).mpr ⟨TARSKI.pair a b, hdom, ?_⟩
    rw [hd.2 _ hab, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `PRALG_1:3`: `Inv(A, B)` is one-to-one. -/
theorem th3 {A B : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.isOneToOne (Inv A B) := by
  have hd := def6 (A := A) (B := B)
  have hBA : ZFMISC_1.product B A ≠ (∅ : TarskiSet.{u}) := by
    rcases exists_mem_of_ne_empty hB with ⟨b, hb⟩
    rcases exists_mem_of_ne_empty hA with ⟨a, ha⟩
    intro h0
    have hm : TARSKI.pair b a ∈ ZFMISC_1.product B A := (ZFMISC_1.th87).mpr ⟨hb, ha⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  intro x1 x2 hx1 hx2 heq
  have hx1' : x1 ∈ ZFMISC_1.product A B := hd.1.2.1 hBA ▸ hx1
  have hx2' : x2 ∈ ZFMISC_1.product A B := hd.1.2.1 hBA ▸ hx2
  rw [hd.2 x1 hx1', hd.2 x2 hx2'] at heq
  rcases TARSKI.pair_inj.mp heq with ⟨hsnd, hfst⟩
  rcases (ZFMISC_1.def2 A B x1).mp hx1' with ⟨a1, b1, _, _, rfl⟩
  rcases (ZFMISC_1.def2 A B x2).mp hx2' with ⟨a2, b2, _, _, rfl⟩
  rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair] at hfst
  rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair] at hsnd
  rw [hfst, hsnd]

/-- Mizar `PRALG_1:4`: `Inv(U1.carrier, U2.carrier)` is a `Function of [:U1, U2:].carrier, [:U2, U1:].carrier`. -/
theorem th4 {U1 U2 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2) :
    FUNCT_2.isFunctionOf (Inv U1.carrier U2.carrier)
      (prodUAStr hU1 hU2 hsim).carrier (prodUAStr hU2 hU1 (UNIALG_2.areSimilar_symm hsim)).carrier :=
  def6.1

/-- Mizar `PRALG_1:5` (`Th5`): operations of `[:U1, U2:]` have the same arity as those of `U1` and `U2`,
and equal `[[:o1, o2:]]`. -/
theorem th5 {U1 U2 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2) {o1 o2 o n : TarskiSet.{u}}
    (ho1 : o1 = FUNCT_1.apply U1.charact n) (ho2 : o2 = FUNCT_1.apply U2.charact n)
    (ho : o = FUNCT_1.apply (prodUAStr hU1 hU2 hsim).charact n)
    (hn : n ∈ RELAT_1.dom U1.charact) :
    MARGREL1.arity o = MARGREL1.arity o1 ∧
    MARGREL1.arity o = MARGREL1.arity o2 ∧
    o = prodOp2 U1.carrier U2.carrier o1 o2 := by
  have hd4 := def4 hU1 hU2 hsim
  have hspec := Opers2_spec U1 U2
  have hn_op : n ∈ RELAT_1.dom (Opers2 U1 U2) :=
    hspec.2.1.symm ▸ (FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1 ▸ hn)
  rcases similar_op_arity hsim hn with ⟨hn2, har⟩
  have hop1 := UNIALG_2.operation_props hU1 ((FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn, rfl⟩)
  have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩)
  have hoeq : o = prodOp2 U1.carrier U2.carrier o1 o2 := by
    rw [ho, ho1, ho2]; exact hd4.2.2 n hn_op
  have har1 : MARGREL1.arity o = MARGREL1.arity o1 := by
    rw [hoeq, ho1, ho2]
    exact prodOp2_arity hU1.1 hU2.1 hop1.1 hop1.2.1 hop1.2.2.1 hop1.2.2.2
      hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2 har
  exact ⟨har1, har1.trans (ho1 ▸ ho2 ▸ har), hoeq⟩

/-- Mizar `PRALG_1:6`: `[:U1, U2:]` and `U1` are similar. -/
theorem th6 {U1 U2 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2) :
    UNIALG_2.areSimilar (prodUAStr hU1 hU2 hsim) U1 := by
  have hd4 := def4 hU1 hU2 hsim
  have hsP := UNIALG_1.def4 (prodUAStr hU1 hU2 hsim)
  have hs1 := UNIALG_1.def4 U1
  have hfsP := (UNIALG_1.signature_isFinSequenceOf_NAT (prodUAStr hU1 hU2 hsim)).1
  have hfs1 := (UNIALG_1.signature_isFinSequenceOf_NAT U1).1
  have hlen : FINSEQ_1.len (UNIALG_1.signature (prodUAStr hU1 hU2 hsim)) =
      FINSEQ_1.len (UNIALG_1.signature U1) :=
    hsP.1.trans (hd4.2.1.trans hs1.1.symm)
  refine FINSEQ_1.th14 hfsP hfs1 hlen fun k hk h1k hkle => ?_
  have hk_sP : k ∈ RELAT_1.dom (UNIALG_1.signature (prodUAStr hU1 hU2 hsim)) := by
    rw [← FINSEQ_1.def3 hfsP]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
  have hk_s1 : k ∈ RELAT_1.dom (UNIALG_1.signature U1) :=
    (FINSEQ_3.th29 hfsP hfs1).mp hlen ▸ hk_sP
  have hk_c1 : k ∈ RELAT_1.dom U1.charact :=
    (FINSEQ_3.th29 hfs1 U1.charact_isPFuncFinSequence.1).mp hs1.1 ▸ hk_s1
  rw [hsP.2 k hk_sP _ rfl, hs1.2 k hk_s1 _ rfl]
  exact (th5 hU1 hU2 hsim rfl rfl rfl hk_c1).1

/-- Mizar `PRALG_1:7`: if `U1` is a subalgebra of `U2`, `U3` is a subalgebra of `U4`,
and `U2, U4` are similar, then `[:U1, U3:]` is a subalgebra of `[:U2, U4:]`. -/
theorem th7 {U1 U2 U3 U4 : UAStr.{u}}
    (hU1 : isUniversalAlgebra U1) (hU2 : isUniversalAlgebra U2)
    (hU3 : isUniversalAlgebra U3) (hU4 : isUniversalAlgebra U4)
    (h12 : UNIALG_2.isSubAlgebra U2 U1) (h34 : UNIALG_2.isSubAlgebra U4 U3)
    (h24 : UNIALG_2.areSimilar U2 U4) :
    UNIALG_2.isSubAlgebra (prodUAStr hU2 hU4 h24)
      (prodUAStr hU1 hU3 (UNIALG_2.th2 (UNIALG_2.th13 hU2 h12)
        (UNIALG_2.th2 h24 (UNIALG_2.areSimilar_symm (UNIALG_2.th13 hU4 h34))))) := by
  have h13 : UNIALG_2.areSimilar U1 U3 :=
    UNIALG_2.th2 (UNIALG_2.th13 hU2 h12)
      (UNIALG_2.th2 h24 (UNIALG_2.areSimilar_symm (UNIALG_2.th13 hU4 h34)))
  have hsub : ZFMISC_1.product U1.carrier U3.carrier ⊆ ZFMISC_1.product U2.carrier U4.carrier :=
    ZFMISC_1.th96 h12.2.1 h34.2.1
  have h13ne : ZFMISC_1.product U1.carrier U3.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases exists_mem_of_ne_empty hU1.1 with ⟨a, ha⟩
    rcases exists_mem_of_ne_empty hU3.1 with ⟨b, hb⟩
    intro h0
    have hm : TARSKI.pair a b ∈ ZFMISC_1.product U1.carrier U3.carrier := (ZFMISC_1.th87).mpr ⟨ha, hb⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  have hP24 := th1 hU2 hU4 h24
  have hcl : UNIALG_2.isOpersClosed (prodUAStr hU2 hU4 h24) (ZFMISC_1.product U1.carrier U3.carrier) := by
    intro o ho s hs hslen
    rcases (FUNCT_1.def3 (prodUAStr hU2 hU4 h24).charact_isPFuncFinSequence.1.1.2).mp ho with ⟨n, hn, rfl⟩
    have hn2 : n ∈ RELAT_1.dom U2.charact :=
      (FINSEQ_1.def3 U2.charact_isPFuncFinSequence.1) ▸ ((Opers2_spec U2 U4).2.1 ▸ hn)
    rcases similar_op_arity h24 hn2 with ⟨hn4, har24⟩
    have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩)
    have hop4 := UNIALG_2.operation_props hU4 ((FUNCT_1.def3 U4.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn4, rfl⟩)
    have hd4_24 := def4 hU2 hU4 h24
    have hd3_24 := def3 hU2.1 hU4.1 hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2
      hop4.1 hop4.2.1 hop4.2.2.1 hop4.2.2.2 har24
    have harP : MARGREL1.arity (FUNCT_1.apply (prodUAStr hU2 hU4 h24).charact n) =
        MARGREL1.arity (FUNCT_1.apply U2.charact n) := (th5 hU2 hU4 h24 rfl rfl rfl hn2).1
    have hdom_s : s ∈ RELAT_1.dom (prodOp2 U2.carrier U4.carrier (FUNCT_1.apply U2.charact n) (FUNCT_1.apply U4.charact n)) := by
      rw [hd3_24.2.2.2.2.1, FINSEQ_2.mem_tuplesOn_iff]
      exact ⟨⟨hs.1, XBOOLE_1.th1 hs.2 hsub⟩, hslen.trans harP⟩
    rw [show (prodUAStr hU2 hU4 h24).charact = Opers2 U2 U4 from rfl, hd4_24.2.2 n hn,
        hd3_24.2.2.2.2.2 s hdom_s]
    have hp1 := def1 hs
    have hp2 := def2 hs
    have hcl1 : UNIALG_2.isOpersClosed U2 U1.carrier := h12.2.2.2
    have hcl3 : UNIALG_2.isOpersClosed U4 U3.carrier := h34.2.2.2
    have ho2_mem : FUNCT_1.apply U2.charact n ∈ UNIALG_2.Operations U2 :=
      (FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn2, rfl⟩
    have ho4_mem : FUNCT_1.apply U4.charact n ∈ UNIALG_2.Operations U4 :=
      (FUNCT_1.def3 U4.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn4, rfl⟩
    exact (ZFMISC_1.th87).mpr
      ⟨hcl1 _ ho2_mem _ hp1.1 (hp1.2.1.trans (hslen.trans harP)),
       hcl3 _ ho4_mem _ hp2.1 (hp2.2.1.trans (hslen.trans (harP.trans har24)))⟩
  refine ⟨th1 hU1 hU3 h13, hsub, ?_, hcl⟩
  have hOpP := UNIALG_2.def6 hP24 hsub h13ne hcl
  have hOpP_fs := (UNIALG_2.Opers_props hP24 hsub h13ne hcl).1.1
  have hd4_13 := def4 hU1 hU3 h13
  have hd4_24 := def4 hU2 hU4 h24
  have hOp12 := h12.2.2.1
  have hOp34 := h34.2.2.1
  have hOp1 := UNIALG_2.def6 hU2 h12.2.1 hU1.1 h12.2.2.2
  have hOp3 := UNIALG_2.def6 hU4 h34.2.1 hU3.1 h34.2.2.2
  have hdom12 : RELAT_1.dom U1.charact = RELAT_1.dom U2.charact := hOp12 ▸ hOp1.1
  have hlen12 : FINSEQ_1.len U1.charact = FINSEQ_1.len U2.charact :=
    (FINSEQ_3.th29 U1.charact_isPFuncFinSequence.1 U2.charact_isPFuncFinSequence.1).mpr hdom12
  have hlenP : FINSEQ_1.len (UNIALG_2.Opers (prodUAStr hU2 hU4 h24) (ZFMISC_1.product U1.carrier U3.carrier)) =
      FINSEQ_1.len (Opers2 U2 U4) :=
    (FINSEQ_3.th29 hOpP_fs hd4_24.1.1).mpr hOpP.1
  have hlen_eq : FINSEQ_1.len (Opers2 U1 U3) =
      FINSEQ_1.len (UNIALG_2.Opers (prodUAStr hU2 hU4 h24) (ZFMISC_1.product U1.carrier U3.carrier)) :=
    hd4_13.2.1.trans (hlen12.trans (hd4_24.2.1.symm.trans hlenP.symm))
  refine FINSEQ_1.th14 hd4_13.1.1 hOpP_fs hlen_eq fun k hk h1k hkle => ?_
  have hk_13 : k ∈ RELAT_1.dom (Opers2 U1 U3) := by
    rw [← FINSEQ_1.def3 hd4_13.1.1]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
  have hk_OpP : k ∈ RELAT_1.dom (UNIALG_2.Opers (prodUAStr hU2 hU4 h24) (ZFMISC_1.product U1.carrier U3.carrier)) :=
    (FINSEQ_3.th29 hd4_13.1.1 hOpP_fs).mp hlen_eq ▸ hk_13
  have hk_24 : k ∈ RELAT_1.dom (Opers2 U2 U4) := hOpP.1 ▸ hk_OpP
  have hk_1 : k ∈ RELAT_1.dom U1.charact :=
    (FINSEQ_3.th29 hd4_13.1.1 U1.charact_isPFuncFinSequence.1).mp hd4_13.2.1 ▸ hk_13
  have hk_2 : k ∈ RELAT_1.dom U2.charact := hdom12 ▸ hk_1
  rcases similar_op_arity h13 hk_1 with ⟨hk_3, har13⟩
  rcases similar_op_arity h24 hk_2 with ⟨hk_4, har24⟩
  have hop1 := UNIALG_2.operation_props hU1 ((FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨k, hk_1, rfl⟩)
  have hop2 := UNIALG_2.operation_props hU2 ((FUNCT_1.def3 U2.charact_isPFuncFinSequence.1.1.2).mpr ⟨k, hk_2, rfl⟩)
  have hop3 := UNIALG_2.operation_props hU3 ((FUNCT_1.def3 U3.charact_isPFuncFinSequence.1.1.2).mpr ⟨k, hk_3, rfl⟩)
  have hop4 := UNIALG_2.operation_props hU4 ((FUNCT_1.def3 U4.charact_isPFuncFinSequence.1.1.2).mpr ⟨k, hk_4, rfl⟩)
  have hd3_13 := def3 hU1.1 hU3.1 hop1.1 hop1.2.1 hop1.2.2.1 hop1.2.2.2
    hop3.1 hop3.2.1 hop3.2.2.1 hop3.2.2.2 har13
  have hd3_24 := def3 hU2.1 hU4.1 hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2
    hop4.1 hop4.2.1 hop4.2.2.1 hop4.2.2.2 har24
  have h1_eq : FUNCT_1.apply U1.charact k = UNIALG_2.opRestrict (FUNCT_1.apply U2.charact k) U1.carrier := by
    rw [hOp12]; exact hOp1.2 k _ (hOp12 ▸ hk_1) rfl
  have h3_eq : FUNCT_1.apply U3.charact k = UNIALG_2.opRestrict (FUNCT_1.apply U4.charact k) U3.carrier := by
    rw [hOp34]; exact hOp3.2 k _ (hOp34 ▸ hk_3) rfl
  have har12 : MARGREL1.arity (FUNCT_1.apply U1.charact k) = MARGREL1.arity (FUNCT_1.apply U2.charact k) := by
    have hsim12 := UNIALG_2.th13 hU2 h12
    exact (similar_op_arity hsim12 hk_1).2
  change FUNCT_1.apply (Opers2 U1 U3) k =
    FUNCT_1.apply (UNIALG_2.Opers (prodUAStr hU2 hU4 h24) (ZFMISC_1.product U1.carrier U3.carrier)) k
  rw [hd4_13.2.2 k hk_13, hOpP.2 k _ hk_OpP rfl, show (prodUAStr hU2 hU4 h24).charact = Opers2 U2 U4 from rfl,
      hd4_24.2.2 k hk_24]
  -- Compare prodOp2 U1 U3 o1 o3 and opRestrict (prodOp2 U2 U4 o2 o4) [:U1, U3:]
  have hdom_lhs : RELAT_1.dom (prodOp2 U1.carrier U3.carrier (FUNCT_1.apply U1.charact k) (FUNCT_1.apply U3.charact k)) =
      FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U2.charact k)) (ZFMISC_1.product U1.carrier U3.carrier) := by
    rw [hd3_13.2.2.2.2.1, har12]
  have har_prod24 : MARGREL1.arity (prodOp2 U2.carrier U4.carrier
      (FUNCT_1.apply U2.charact k) (FUNCT_1.apply U4.charact k)) =
      MARGREL1.arity (FUNCT_1.apply U2.charact k) :=
    prodOp2_arity hU2.1 hU4.1 hop2.1 hop2.2.1 hop2.2.2.1 hop2.2.2.2
      hop4.1 hop4.2.1 hop4.2.2.1 hop4.2.2.2 har24
  have hdom_rhs : RELAT_1.dom (UNIALG_2.opRestrict
      (prodOp2 U2.carrier U4.carrier (FUNCT_1.apply U2.charact k) (FUNCT_1.apply U4.charact k))
      (ZFMISC_1.product U1.carrier U3.carrier)) =
      FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U2.charact k)) (ZFMISC_1.product U1.carrier U3.carrier) := by
    unfold UNIALG_2.opRestrict
    rw [RELAT_1.th61, hd3_24.2.2.2.2.1, har_prod24]
    apply TARSKI.extensionality; intro s
    rw [XBOOLE_0.def4, FINSEQ_2.mem_tuplesOn_iff, FINSEQ_2.mem_tuplesOn_iff]
    exact ⟨fun ⟨_, hs⟩ => hs, fun ⟨hs, hlen⟩ => ⟨⟨⟨hs.1, XBOOLE_1.th1 hs.2 hsub⟩, hlen⟩, ⟨hs, hlen⟩⟩⟩
  have hrhs_fn : FUNCT_1.isFunction (UNIALG_2.opRestrict
      (prodOp2 U2.carrier U4.carrier (FUNCT_1.apply U2.charact k) (FUNCT_1.apply U4.charact k))
      (ZFMISC_1.product U1.carrier U3.carrier)) :=
    FUNCT_1.restrict_isFunction hd3_24.1.1
  refine FUNCT_1.th2 hd3_13.1.1 hrhs_fn (hdom_lhs.trans hdom_rhs.symm) fun s hs => ?_
  have hs_tup : s ∈ FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U2.charact k))
      (ZFMISC_1.product U1.carrier U3.carrier) := hdom_lhs ▸ hs
  rcases (FINSEQ_2.mem_tuplesOn_iff _ _ s).mp hs_tup with ⟨hs_fs, hs_len⟩
  have hs_fs24 : FINSEQ_1.isFinSequenceOf (ZFMISC_1.product U2.carrier U4.carrier) s :=
    ⟨hs_fs.1, XBOOLE_1.th1 hs_fs.2 hsub⟩
  have hs_dom24 : s ∈ RELAT_1.dom (prodOp2 U2.carrier U4.carrier (FUNCT_1.apply U2.charact k) (FUNCT_1.apply U4.charact k)) :=
    hd3_24.2.2.2.2.1.symm ▸ (FINSEQ_2.mem_tuplesOn_iff _ _ s).mpr ⟨hs_fs24, hs_len⟩
  rw [hd3_13.2.2.2.2.2 s hs]
  unfold UNIALG_2.opRestrict
  rw [har_prod24, FUNCT_1.th49 hd3_24.1.1.2 hs_tup, hd3_24.2.2.2.2.2 s hs_dom24]
  have hp1 := def1 hs_fs
  have hp2 := def2 hs_fs
  have hp1_tup : MCART_1.pr1 s ∈ FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U2.charact k)) U1.carrier :=
    (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨hp1.1, hp1.2.1.trans hs_len⟩
  have hp2_tup : MCART_1.pr2 s ∈ FINSEQ_2.tuplesOn (MARGREL1.arity (FUNCT_1.apply U4.charact k)) U3.carrier :=
    (FINSEQ_2.mem_tuplesOn_iff _ _ _).mpr ⟨hp2.1, hp2.2.1.trans (hs_len.trans har24)⟩
  rw [h1_eq, h3_eq]; unfold UNIALG_2.opRestrict
  rw [FUNCT_1.th49 hop2.1.1.2 hp1_tup, FUNCT_1.th49 hop4.1.1.2 hp2_tup]

/-! ## Trivial Algebra (`Def7`–`Def9`, `Th8`–`Th10`) -/

/-- Mizar `PRALG_1:def 7`: `TrivialOp k`, the unique `k`-ary operation on `{{}}`. -/
noncomputable def TrivialOp (k : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.dotArrow (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})

theorem def7 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    PARTFUN1.isPartFunc (TrivialOp k) (FINSEQ_1.finSeqs (TARSKI.singleton (∅ : TarskiSet.{u})))
      (TARSKI.singleton (∅ : TarskiSet.{u})) ∧
    RELAT_1.dom (TrivialOp k) = TARSKI.singleton (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) ∧
    RELAT_1.rng (TrivialOp k) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  have hfun := FUNCOP_1.dotArrow_isFunction (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})
  have hdom : RELAT_1.dom (TrivialOp k) = TARSKI.singleton (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) :=
    (FUNCOP_1.th13 _ _).1
  have hrng_sub : RELAT_1.rng (TrivialOp k) ⊆ TARSKI.singleton (∅ : TarskiSet.{u}) :=
    (FUNCOP_1.th13 _ _).2
  have hrng : RELAT_1.rng (TrivialOp k) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro y
    constructor
    · exact hrng_sub y
    · intro hy
      rw [(TARSKI.def1 _ y).mp hy]
      have hx : FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (TrivialOp k) :=
        hdom ▸ (TARSKI.def1 _ _).mpr rfl
      refine (FUNCT_1.def3 hfun.2).mpr ⟨_, hx, ?_⟩
      exact (FUNCOP_1.th7 ((TARSKI.def1 _ _).mpr rfl)).symm
  have hdom_sub : RELAT_1.dom (TrivialOp k) ⊆ FINSEQ_1.finSeqs (TARSKI.singleton (∅ : TarskiSet.{u})) := by
    intro x hx
    rw [hdom] at hx; rw [(TARSKI.def1 _ x).mp hx]
    have hm_fn := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})
    have hm_dom := (FUNCOP_1.th13 (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})).1
    have hm_rng := (FUNCOP_1.th13 (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})).2
    exact (FINSEQ_1.def11 _ _).mpr ⟨⟨hm_fn, k, hk, hm_dom⟩, hm_rng⟩
  exact ⟨partFunc_of_dom_rng hfun hdom_sub hrng_sub, hdom, hrng⟩

/-- Helper: `k-tuples_on {{}} = { k |-> {} }`. -/
private theorem tuplesOn_singleton_empty {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_2.tuplesOn k (TARSKI.singleton (∅ : TarskiSet.{u})) =
      TARSKI.singleton (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) := by
  have hm_fn := FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})
  have hm_dom := (FUNCOP_1.th13 (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})).1
  have hm_rng := (FUNCOP_1.th13 (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})).2
  have hm_fs : FINSEQ_1.isFinSequence (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) :=
    ⟨hm_fn, k, hk, hm_dom⟩
  have hm_len : FINSEQ_1.len (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) (∅ : TarskiSet.{u})) = k :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hm_fs) hk ((FINSEQ_1.def3 hm_fs).trans hm_dom)
  apply TARSKI.extensionality; intro s
  rw [FINSEQ_2.mem_tuplesOn_iff, TARSKI.def1]
  constructor
  · rintro ⟨hs, hslen⟩
    refine FUNCT_1.th2 hs.1.1 hm_fn ((FINSEQ_1.def3 hs.1).symm.trans (hslen ▸ hm_dom.symm)) fun i hi => ?_
    have hiseg : i ∈ FINSEQ_1.Seg k := hslen ▸ ((FINSEQ_1.def3 hs.1).symm ▸ hi)
    rw [FUNCOP_1.th7 hiseg]
    exact (TARSKI.def1 _ _).mp (hs.2 _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨i, hi, rfl⟩))
  · rintro rfl
    exact ⟨⟨hm_fs, hm_rng⟩, hm_len⟩

/-- Cluster registration: `TrivialOp k` is homogeneous, quasi-total, and non-empty. -/
theorem TrivialOp_hqn {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    MARGREL1.isHomogeneous (TrivialOp k) ∧
    MARGREL1.isQuasiTotal (TARSKI.singleton (∅ : TarskiSet.{u})) (TrivialOp k) ∧
    TrivialOp k ≠ (∅ : TarskiSet.{u}) := by
  have hd := def7 hk
  have hne : TARSKI.singleton (∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [h0] at hm; exact not_mem_empty _ hm
  have h := hqn_of_dom_tuplesOn hk hne hd.1.1 (hd.2.1.trans (tuplesOn_singleton_empty hk).symm)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Mizar `PRALG_1:8`: `arity (TrivialOp k) = k`. -/
theorem th8 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    MARGREL1.arity (TrivialOp k) = k := by
  have hd := def7 hk
  have hne : TARSKI.singleton (∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [h0] at hm; exact not_mem_empty _ hm
  exact (hqn_of_dom_tuplesOn hk hne hd.1.1 (hd.2.1.trans (tuplesOn_singleton_empty hk).symm)).2.2.2

/-- Mizar `PRALG_1:def 8`: `TrivialOps f`, the sequence of trivial operations of signature `f`. -/
noncomputable def TrivialOps (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len f))
      (fun n => TrivialOp (FUNCT_1.apply f n)))

theorem def8 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.NAT f) :
    MARGREL1.isPFuncFinSequence (TARSKI.singleton (∅ : TarskiSet.{u})) (TrivialOps f) ∧
    FINSEQ_1.len (TrivialOps f) = FINSEQ_1.len f ∧
    ∀ n, n ∈ RELAT_1.dom (TrivialOps f) →
      FUNCT_1.apply (TrivialOps f) n = TrivialOp (FUNCT_1.apply f n) := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len f))
      (fun n => TrivialOp (FUNCT_1.apply f n)))
  change FUNCT_1.isFunction (TrivialOps f) ∧
    RELAT_1.dom (TrivialOps f) = FINSEQ_1.Seg (FINSEQ_1.len f) ∧
    ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len f) →
      FUNCT_1.apply (TrivialOps f) n = TrivialOp (FUNCT_1.apply f n) at hs
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hfs : FINSEQ_1.isFinSequence (TrivialOps f) := ⟨hs.1, FINSEQ_1.len f, hlenN, hs.2.1⟩
  have hlen : FINSEQ_1.len (TrivialOps f) = FINSEQ_1.len f :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hlenN ((FINSEQ_1.def3 hfs).trans hs.2.1)
  have hrng : RELAT_1.rng (TrivialOps f) ⊆
      PARTFUN1.PFuncs (FINSEQ_1.finSeqs (TARSKI.singleton (∅ : TarskiSet.{u})))
        (TARSKI.singleton (∅ : TarskiSet.{u})) := by
    intro y hy
    rcases (FUNCT_1.def3 hs.1.2).mp hy with ⟨n, hn, rfl⟩
    have hnseg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := hs.2.1 ▸ hn
    have hnf : n ∈ RELAT_1.dom f := (FINSEQ_1.def3 hf.1).symm ▸ hnseg
    have hnat : ORDINAL1.isNatural (FUNCT_1.apply f n) :=
      (ORDINAL1.def12 _).mpr (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hnf, rfl⟩))
    rw [hs.2.2 n hnseg]
    exact PARTFUN1.th45 (def7 hnat).1
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => hs.2.2 n (hs.2.1 ▸ hn)⟩

/-- Mizar `PRALG_1:9` (`Th9`): `TrivialOps f` is homogeneous, quasi-total, and non-empty-valued. -/
theorem th9 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.NAT f) :
    MARGREL1.isHomogeneousPFS (TrivialOps f) ∧
    MARGREL1.isQuasiTotalPFS (TARSKI.singleton (∅ : TarskiSet.{u})) (TrivialOps f) ∧
    ∀ n, n ∈ RELAT_1.dom (TrivialOps f) → FUNCT_1.apply (TrivialOps f) n ≠ (∅ : TarskiSet.{u}) := by
  have hd := def8 hf
  have hdom_eq : RELAT_1.dom (TrivialOps f) = RELAT_1.dom f :=
    (FINSEQ_3.th29 hd.1.1 hf.1).mp hd.2.1
  have hfn : ∀ n, n ∈ RELAT_1.dom (TrivialOps f) → ORDINAL1.isNatural (FUNCT_1.apply f n) := fun n hn =>
    (ORDINAL1.def12 _).mpr (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hdom_eq ▸ hn, rfl⟩))
  exact ⟨fun n h hn heq => heq ▸ hd.2.2 n hn ▸ (TrivialOp_hqn (hfn n hn)).1,
    fun n h hn heq => heq ▸ hd.2.2 n hn ▸ (TrivialOp_hqn (hfn n hn)).2.1,
    fun n hn => hd.2.2 n hn ▸ (TrivialOp_hqn (hfn n hn)).2.2⟩

/-- Existence registration: for non-empty `D`, there exists a non-empty `Element of D*`. -/
theorem nonempty_finSeq_exists {D : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u})) :
    ∃ s, s ∈ FINSEQ_1.finSeqs D ∧ s ≠ (∅ : TarskiSet.{u}) := by
  rcases exists_mem_of_ne_empty hD with ⟨d, hd⟩
  have hs := FINSEQ_1.singletonSeq_isFinSequence d
  have hmem : FINSEQ_1.singletonSeq d ∈ FINSEQ_1.finSeqs D :=
    (FINSEQ_1.def11 D _).mpr ⟨hs, fun y hy => by
      rw [((FINSEQ_1.th38 hs).mp rfl).2] at hy
      rw [(TARSKI.def1 d y).mp hy]; exact hd⟩
  have hne : FINSEQ_1.singletonSeq d ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq d) := by
      rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
    rw [h0, RELAT_1.th38.1] at h1; exact not_mem_empty _ h1
  exact ⟨FINSEQ_1.singletonSeq d, hmem, hne⟩

/-- Mizar `PRALG_1:def 9`: `Trivial_Algebra f`, the trivial universal algebra of signature `f`. -/
noncomputable def Trivial_Algebra {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.NAT f) : UAStr.{u} where
  carrier := TARSKI.singleton (∅ : TarskiSet.{u})
  charact := TrivialOps f
  charact_isPFuncFinSequence := (def8 hf).1

/-- Mizar `PRALG_1:10` (`Th10`): for non-empty `f : FinSequence of NAT`,
`Trivial_Algebra f` is a `Universal_Algebra`. -/
theorem th10 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.NAT f)
    (hfne : f ≠ (∅ : TarskiSet.{u})) :
    isUniversalAlgebra (Trivial_Algebra hf) := by
  have h9 := th9 hf
  have hd := def8 hf
  have hcar : TARSKI.singleton (∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [h0] at hm; exact not_mem_empty _ hm
  have hch_ne : TrivialOps f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hdom_eq : RELAT_1.dom (TrivialOps f) = RELAT_1.dom f :=
      (FINSEQ_3.th29 hd.1.1 hf.1).mp hd.2.1
    exact hfne (RELAT_1.th41 hf.1.1.1 (Or.inl (hdom_eq.symm.trans (h0 ▸ RELAT_1.th38.1))))
  exact ⟨hcar, h9.1, h9.2.1, hch_ne, h9.2.2⟩

/-- Helper: `signature (Trivial_Algebra hf) = f`. -/
theorem Trivial_Algebra_signature {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.NAT f) :
    UNIALG_1.signature (Trivial_Algebra hf) = f := by
  have hs := UNIALG_1.def4 (Trivial_Algebra hf)
  have hfs := (UNIALG_1.signature_isFinSequenceOf_NAT (Trivial_Algebra hf)).1
  have hd := def8 hf
  have hlen : FINSEQ_1.len (UNIALG_1.signature (Trivial_Algebra hf)) = FINSEQ_1.len f :=
    hs.1.trans hd.2.1
  refine FINSEQ_1.th14 hfs hf.1 hlen fun k hk h1k hkle => ?_
  have hk_s : k ∈ RELAT_1.dom (UNIALG_1.signature (Trivial_Algebra hf)) := by
    rw [← FINSEQ_1.def3 hfs]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
  have hk_t : k ∈ RELAT_1.dom (TrivialOps f) :=
    (FINSEQ_3.th29 hfs hd.1.1).mp hs.1 ▸ hk_s
  have hk_f : k ∈ RELAT_1.dom f :=
    (FINSEQ_3.th29 hfs hf.1).mp hlen ▸ hk_s
  have hnat : ORDINAL1.isNatural (FUNCT_1.apply f k) :=
    (ORDINAL1.def12 _).mpr (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨k, hk_f, rfl⟩))
  rw [hs.2 k hk_s _ rfl, show (Trivial_Algebra hf).charact = TrivialOps f from rfl,
      hd.2.2 k hk_t, th8 hnat]

/-! ## Product of a Family of Universal Algebras (`Def10`–`Def24`, `Th11`) -/

/-- Set-theoretic encoding of a `1-sorted` structure: any ordered pair `(carrier, _)`.
This makes `UNIALG_2.encodeUAStr U = (U.carrier, U.charact)` automatically an encoded `1-sorted`. -/
def isEncodedOneSorted (x : TarskiSet.{u}) : Prop :=
  ∃ R : STRUCT_0.OneSorted.{u}, ∃ tag, x = TARSKI.pair R.carrier tag

/-- Set-theoretic encoding of a `Universal_Algebra` via `UNIALG_2.encodeUAStr`. -/
def isEncodedUniversalAlgebra (x : TarskiSet.{u}) : Prop :=
  ∃ U : UAStr.{u}, isUniversalAlgebra U ∧ x = UNIALG_2.encodeUAStr U

/-- Mizar `PRALG_1:def 10`: `IT is Univ_Alg-yielding`. -/
def isUnivAlgYielding (IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.dom IT → isEncodedUniversalAlgebra (FUNCT_1.apply IT x)

/-- Mizar `PRALG_1:def 11`: `IT is 1-sorted-yielding`. -/
def isOneSortedYielding (IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ RELAT_1.dom IT → isEncodedOneSorted (FUNCT_1.apply IT x)

/-- Cluster registration: `Univ_Alg-yielding → 1-sorted-yielding`. -/
theorem isUnivAlgYielding_to_isOneSortedYielding {IT : TarskiSet.{u}}
    (h : isUnivAlgYielding IT) : isOneSortedYielding IT := fun x hx => by
  rcases h x hx with ⟨U, _, hU⟩
  exact ⟨U.toOneSorted, U.charact, hU⟩

/-- Existence registration: there exists a `Univ_Alg-yielding` function. -/
theorem isUnivAlgYielding_exists : ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ isUnivAlgYielding f := by
  refine ⟨∅, FUNCT_1.empty_isFunction, fun x hx => ?_⟩
  rw [RELAT_1.th38.1] at hx; exact (not_mem_empty _ hx).elim

/-- Existence registration: for any set `I`, there exists a `1-sorted-yielding ManySortedSet of I`. -/
theorem isOneSortedYielding_manySorted_exists (I : TarskiSet.{u}) :
    ∃ A : TarskiSet.{u}, PBOOLE.isManySortedSet I A ∧ isOneSortedYielding A := by
  rcases UNIALG_1.UAStr_universal_exists.{u} with ⟨U, _⟩
  refine ⟨FUNCOP_1.mapsTo I (UNIALG_2.encodeUAStr U),
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩, fun x hx => ?_⟩
  have hxI : x ∈ I := (FUNCOP_1.th13 I _).1 ▸ hx
  rw [FUNCOP_1.th7 hxI]
  exact ⟨U.toOneSorted, U.charact, rfl⟩

/-- Mizar `PRALG_1:def 12`: `IT is equal-signature`. -/
def isEqualSignature (IT : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ RELAT_1.dom IT → y ∈ RELAT_1.dom IT →
    ∀ U1 U2 : UAStr.{u}, FUNCT_1.apply IT x = UNIALG_2.encodeUAStr U1 →
      FUNCT_1.apply IT y = UNIALG_2.encodeUAStr U2 →
      UNIALG_1.signature U1 = UNIALG_1.signature U2

/-- Existence registration: for any set `J`, there exists an `equal-signature Univ_Alg-yielding ManySortedSet of J`. -/
theorem isEqualSignature_UnivAlgYielding_exists (J : TarskiSet.{u}) :
    ∃ A : TarskiSet.{u}, PBOOLE.isManySortedSet J A ∧ isUnivAlgYielding A ∧ isEqualSignature A := by
  rcases UNIALG_1.UAStr_universal_exists.{u} with ⟨U, hU⟩
  refine ⟨FUNCOP_1.mapsTo J (UNIALG_2.encodeUAStr U),
    ⟨FUNCOP_1.mapsTo_isFunction J _, (FUNCOP_1.th13 J _).1⟩, ?_, ?_⟩
  · intro x hx
    have hxJ : x ∈ J := (FUNCOP_1.th13 J _).1 ▸ hx
    rw [FUNCOP_1.th7 hxJ]
    exact ⟨U, hU, rfl⟩
  · intro x y hx hy U1 U2 h1 h2
    have hxJ : x ∈ J := (FUNCOP_1.th13 J _).1 ▸ hx
    have hyJ : y ∈ J := (FUNCOP_1.th13 J _).1 ▸ hy
    rw [FUNCOP_1.th7 hxJ] at h1
    rw [FUNCOP_1.th7 hyJ] at h2
    rw [← UNIALG_2.encodeUAStr_inj h1, ← UNIALG_2.encodeUAStr_inj h2]

/-- Mizar `PRALG_1:def 13`: `Carrier A`, the many-sorted set of carriers of a `1-sorted-yielding` family `A`. -/
noncomputable def Carrier (J A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda J (fun j => XTUPLE_0.fst (FUNCT_1.apply A j)))

theorem def13 {J A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet J A) (h1s : isOneSortedYielding A) :
    PBOOLE.isManySortedSet J (Carrier J A) ∧
    ∀ j, j ∈ J → ∃ R : STRUCT_0.OneSorted.{u}, ∃ tag,
      FUNCT_1.apply A j = TARSKI.pair R.carrier tag ∧
      FUNCT_1.apply (Carrier J A) j = R.carrier := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda J (fun j => XTUPLE_0.fst (FUNCT_1.apply A j)))
  change FUNCT_1.isFunction (Carrier J A) ∧ RELAT_1.dom (Carrier J A) = J ∧
    ∀ j, j ∈ J → FUNCT_1.apply (Carrier J A) j = XTUPLE_0.fst (FUNCT_1.apply A j) at hs
  refine ⟨⟨hs.1, hs.2.1⟩, fun j hj => ?_⟩
  rcases h1s j (hA.2.symm ▸ hj) with ⟨R, tag, hR⟩
  exact ⟨R, tag, hR, by rw [hs.2.2 j hj, hR, XTUPLE_0.fst_pair]⟩

/-- Helper: for `A.j = encodeUAStr U`, `(Carrier J A).j = U.carrier`. -/
theorem Carrier_apply_UAStr {J A j : TarskiSet.{u}} {U : UAStr.{u}}
    (hj : j ∈ J) (hU : FUNCT_1.apply A j = UNIALG_2.encodeUAStr U) :
    FUNCT_1.apply (Carrier J A) j = U.carrier := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda J (fun j => XTUPLE_0.fst (FUNCT_1.apply A j)))
  change FUNCT_1.isFunction (Carrier J A) ∧ RELAT_1.dom (Carrier J A) = J ∧
    ∀ j, j ∈ J → FUNCT_1.apply (Carrier J A) j = XTUPLE_0.fst (FUNCT_1.apply A j) at hs
  rw [hs.2.2 j hj, hU]; unfold UNIALG_2.encodeUAStr; exact XTUPLE_0.fst_pair _ _

/-- Cluster registration: for `Univ_Alg-yielding` `A`, `Carrier J A` is `non-empty`
(every component is non-empty). -/
theorem Carrier_isNonEmpty {J A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet J A) (hUA : isUnivAlgYielding A) :
    ∀ j, j ∈ J → FUNCT_1.apply (Carrier J A) j ≠ (∅ : TarskiSet.{u}) := by
  intro j hj
  rcases hUA j (hA.2.symm ▸ hj) with ⟨U, hU, hUj⟩
  rw [Carrier_apply_UAStr hj hUj]
  exact hU.1

/-- Cluster registration: for non-empty `ManySortedSet B` of `J`, `product B ≠ ∅`. -/
theorem product_nonempty_of_manySorted {J B : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet J B)
    (hne : ∀ j, j ∈ J → FUNCT_1.apply B j ≠ (∅ : TarskiSet.{u})) :
    CARD_3.product B ≠ (∅ : TarskiSet.{u}) :=
  CARD_3.product_nonempty hB.1 (fun h0 => by
    rcases (FUNCT_1.def3 hB.1.2).mp h0 with ⟨j, hj, hj0⟩
    exact hne j (hB.2 ▸ hj) hj0.symm)

/-- Helper: decode a `UAStr` at index `j` from a `Univ_Alg-yielding` family `A`. -/
noncomputable def decodeAt {J A j : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet J A) (hUA : isUnivAlgYielding A) (hj : j ∈ J) : UAStr.{u} :=
  Classical.choose (hUA j (hA.2.symm ▸ hj))

theorem decodeAt_spec {J A j : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet J A) (hUA : isUnivAlgYielding A) (hj : j ∈ J) :
    isUniversalAlgebra (decodeAt hA hUA hj) ∧
    FUNCT_1.apply A j = UNIALG_2.encodeUAStr (decodeAt hA hUA hj) :=
  Classical.choose_spec (hUA j (hA.2.symm ▸ hj))

/-- Mizar `PRALG_1:def 14`: `ComSign A`, the common signature of an `equal-signature Univ_Alg-yielding` family. -/
noncomputable def ComSign {J A : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) : TarskiSet.{u} :=
  UNIALG_1.signature (decodeAt hA hUA (Classical.choose_spec (exists_mem_of_ne_empty hJ)))

theorem def14 {J A : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) (heq : isEqualSignature A) :
    FINSEQ_1.isFinSequenceOf NUMBERS.NAT (ComSign hJ hA hUA) ∧
    ∀ j, j ∈ J → ∀ U : UAStr.{u}, FUNCT_1.apply A j = UNIALG_2.encodeUAStr U →
      ComSign hJ hA hUA = UNIALG_1.signature U := by
  have hj0 := Classical.choose_spec (exists_mem_of_ne_empty hJ)
  have hU0 := decodeAt_spec hA hUA hj0
  refine ⟨UNIALG_1.signature_isFinSequenceOf_NAT _, fun j hj U hU => ?_⟩
  exact heq _ j (hA.2.symm ▸ hj0) (hA.2.symm ▸ hj) _ U hU0.2 hU

/-- Mizar `PRALG_1:def 15`: `ManySortedOperation of B`. -/
def isManySortedOperation (J B O : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedFunction J O ∧
  ∀ j, j ∈ J →
    PARTFUN1.isPartFunc (FUNCT_1.apply O j)
      (FINSEQ_1.finSeqs (FUNCT_1.apply B j)) (FUNCT_1.apply B j) ∧
    MARGREL1.isHomogeneous (FUNCT_1.apply O j) ∧
    MARGREL1.isQuasiTotal (FUNCT_1.apply B j) (FUNCT_1.apply O j) ∧
    FUNCT_1.apply O j ≠ (∅ : TarskiSet.{u})

/-- Mizar `PRALG_1:def 16`: `IT is equal-arity`. -/
def isEqualArity (IT : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ RELAT_1.dom IT → y ∈ RELAT_1.dom IT →
    ∀ f g, FUNCT_1.apply IT x = f → FUNCT_1.apply IT y = g →
    ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
    ∀ X Y, X ≠ (∅ : TarskiSet.{u}) → Y ≠ (∅ : TarskiSet.{u}) →
      RELAT_1.dom f = FINSEQ_2.tuplesOn n X → RELAT_1.dom g = FINSEQ_2.tuplesOn m Y →
      MARGREL1.isHomogeneous f → MARGREL1.isQuasiTotal X f → f ≠ ∅ →
      MARGREL1.isHomogeneous g → MARGREL1.isQuasiTotal Y g → g ≠ ∅ →
      MARGREL1.arity f = MARGREL1.arity g

/-- Existence registration: for non-empty `ManySortedSet B` of `J`, there exists an
`equal-arity ManySortedOperation of B`. -/
theorem isEqualArity_ManySortedOperation_exists {J B : TarskiSet.{u}}
    (hne : ∀ j, j ∈ J → FUNCT_1.apply B j ≠ (∅ : TarskiSet.{u})) :
    ∃ O, isManySortedOperation J B O ∧ isEqualArity O := by
  let mkOp : TarskiSet.{u} → TarskiSet.{u} := fun j =>
    if h : j ∈ J then
      FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (Classical.choose (exists_mem_of_ne_empty (hne j h)))
    else ∅
  rcases FUNCT_1.sch_Lambda J mkOp with ⟨O, hOfn, hOdom, hOapp⟩
  have hOp : ∀ j, j ∈ J →
      PARTFUN1.isPartFunc (FUNCT_1.apply O j)
        (FINSEQ_1.finSeqs (FUNCT_1.apply B j)) (FUNCT_1.apply B j) ∧
      MARGREL1.isHomogeneous (FUNCT_1.apply O j) ∧
      MARGREL1.isQuasiTotal (FUNCT_1.apply B j) (FUNCT_1.apply O j) ∧
      FUNCT_1.apply O j ≠ (∅ : TarskiSet.{u}) := by
    intro j hj
    rw [hOapp j hj]; simp only [mkOp, dite_eq_left hj]
    exact MARGREL1.th18 (Classical.choose_spec (exists_mem_of_ne_empty (hne j hj)))
  have hMSO : isManySortedOperation J B O :=
    ⟨⟨⟨hOfn, hOdom⟩, fun x hx => (hOp x (hOdom ▸ hx)).1.1⟩, hOp⟩
  have hEA : isEqualArity O := by
    intro x y hx hy f g hf hg _ _ _ _ _ _ _ _ _ _ hhf _ _ hhg _ _
    have hxJ : x ∈ J := hOdom ▸ hx
    have hyJ : y ∈ J := hOdom ▸ hy
    have hf0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f := by
      rw [← hf, hOapp x hxJ]; simp only [mkOp, dite_eq_left hxJ]
      exact (FUNCOP_1.th13 _ _).1.symm ▸ (TARSKI.def1 _ _).mpr rfl
    have hg0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom g := by
      rw [← hg, hOapp y hyJ]; simp only [mkOp, dite_eq_left hyJ]
      exact (FUNCOP_1.th13 _ _).1.symm ▸ (TARSKI.def1 _ _).mpr rfl
    have haf : MARGREL1.arity f = ∅ :=
      ((MARGREL1.def25 hhf).1 ⟨∅, FINSEQ_1.empty_isFinSequence, hf0⟩ ∅ FINSEQ_1.empty_isFinSequence hf0).trans FINSEQ_1.len_empty
    have hag : MARGREL1.arity g = ∅ :=
      ((MARGREL1.def25 hhg).1 ⟨∅, FINSEQ_1.empty_isFinSequence, hg0⟩ ∅ FINSEQ_1.empty_isFinSequence hg0).trans FINSEQ_1.len_empty
    exact haf.trans hag.symm
  exact ⟨O, hMSO, hEA⟩

/-- Mizar `PRALG_1:11` (`Th11`): for `O : ManySortedOperation of B`,
`O is equal-arity ↔ ∀ i j ∈ J, arity (O.i) = arity (O.j)`. -/
theorem th11 {J B O : TarskiSet.{u}}
    (hne : ∀ j, j ∈ J → FUNCT_1.apply B j ≠ (∅ : TarskiSet.{u}))
    (hO : isManySortedOperation J B O) :
    isEqualArity O ↔ ∀ i j, i ∈ J → j ∈ J →
      MARGREL1.arity (FUNCT_1.apply O i) = MARGREL1.arity (FUNCT_1.apply O j) := by
  constructor
  · intro hea i j hi hj
    have hOi := hO.2 i hi
    have hOj := hO.2 j hj
    exact hea i j (hO.1.1.2.symm ▸ hi) (hO.1.1.2.symm ▸ hj) _ _ rfl rfl
      (MARGREL1.arity (FUNCT_1.apply O i)) (MARGREL1.arity (FUNCT_1.apply O j))
      (MARGREL1.def25_isNatural _) (MARGREL1.def25_isNatural _)
      (FUNCT_1.apply B i) (FUNCT_1.apply B j) (hne i hi) (hne j hj)
      (hqn_dom_eq_tuplesOn hOi.1 hOi.2.1 hOi.2.2.1 hOi.2.2.2)
      (hqn_dom_eq_tuplesOn hOj.1 hOj.2.1 hOj.2.2.1 hOj.2.2.2)
      hOi.2.1 hOi.2.2.1 hOi.2.2.2 hOj.2.1 hOj.2.2.1 hOj.2.2.2
  · intro hall x y hx hy f g hf hg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [← hf, ← hg]
    exact hall x y (hO.1.1.2 ▸ hx) (hO.1.1.2 ▸ hy)

/-- Mizar `PRALG_1:def 17`: `F..f`, pointwise application of a function-yielding function `F` to `f`. -/
noncomputable def applyFamily (F f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (RELAT_1.dom F)
      (fun x => FUNCT_1.apply (FUNCT_1.apply F x) (FUNCT_1.apply f x)))

theorem def17 (F f : TarskiSet.{u}) :
    FUNCT_1.isFunction (applyFamily F f) ∧
    RELAT_1.dom (applyFamily F f) = RELAT_1.dom F ∧
    ∀ x, x ∈ RELAT_1.dom F →
      FUNCT_1.apply (applyFamily F f) x = FUNCT_1.apply (FUNCT_1.apply F x) (FUNCT_1.apply f x) :=
  Classical.choose_spec
    (FUNCT_1.sch_Lambda (RELAT_1.dom F)
      (fun x => FUNCT_1.apply (FUNCT_1.apply F x) (FUNCT_1.apply f x)))

/-- Mizar `PRALG_1:def 18` (and `I`-defined / total registrations):
for `f : ManySortedFunction of I` and `x : ManySortedSet of I`, `f..x` is a `ManySortedSet of I`. -/
theorem def18 {I f x : TarskiSet.{u}} (hf : PBOOLE.isManySortedFunction I f) :
    PBOOLE.isManySortedSet I (applyFamily f x) ∧
    ∀ i, i ∈ I → FUNCT_1.apply (applyFamily f x) i = FUNCT_1.apply (FUNCT_1.apply f i) (FUNCT_1.apply x i) := by
  have h17 := def17 f x
  exact ⟨⟨h17.1, h17.2.1.trans hf.1.2⟩, fun i hi => h17.2.2 i (hf.1.2.symm ▸ hi)⟩

/-- Mizar `PRALG_1:def 19`: `ComAr O`, the common arity of an `equal-arity ManySortedOperation`. -/
noncomputable def ComAr {J : TarskiSet.{u}} (hJ : J ≠ (∅ : TarskiSet.{u})) (O : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MARGREL1.arity (FUNCT_1.apply O (Classical.choose (exists_mem_of_ne_empty hJ)))

theorem def19 {J B O : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u}))
    (hne : ∀ j, j ∈ J → FUNCT_1.apply B j ≠ (∅ : TarskiSet.{u}))
    (hO : isManySortedOperation J B O) (hea : isEqualArity O) :
    ORDINAL1.isNatural (ComAr hJ O) ∧
    ∀ j, j ∈ J → ComAr hJ O = MARGREL1.arity (FUNCT_1.apply O j) := by
  have hj0 := Classical.choose_spec (exists_mem_of_ne_empty hJ)
  exact ⟨MARGREL1.def25_isNatural _, fun j hj => (th11 hne hO).mp hea _ j hj0 hj⟩

/-- Mizar `PRALG_1:def 20`: `EmptySeq A`, the many-sorted set constantly equal to `{}`. -/
noncomputable def EmptySeq (I : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo I (∅ : TarskiSet.{u})

theorem def20 (I : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (EmptySeq I) ∧
    ∀ i, i ∈ I → FUNCT_1.apply (EmptySeq I) i = (∅ : TarskiSet.{u}) :=
  ⟨⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩, fun _ hi => FUNCOP_1.th7 hi⟩

/-- Helper registrations for `uncurry`, `swapDom` (`~`), and `curry` on a non-empty `p : (product B)*`. -/
theorem uncurry_dom_eq {J B p : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet J B)
    (hp : FINSEQ_1.isFinSequenceOf (CARD_3.product B) p) :
    RELAT_1.dom (FUNCT_5.uncurry p) = ZFMISC_1.product (RELAT_1.dom p) J := by
  have hdu := (FUNCT_5.def2 p).1
  apply TARSKI.extensionality; intro t
  rw [hdu t]
  constructor
  · rintro ⟨x, g, y, rfl, hxp, _, hgp, hyg⟩
    have hgm : g ∈ CARD_3.product B := hgp ▸ hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hxp, rfl⟩)
    rcases (CARD_3.def5 hB.1 g).mp hgm with ⟨g', _, rfl, hgdom, _⟩
    exact (ZFMISC_1.th87).mpr ⟨hxp, hB.2 ▸ (hgdom ▸ hyg)⟩
  · intro ht
    rcases (ZFMISC_1.def2 _ _ t).mp ht with ⟨x, y, hxp, hyJ, rfl⟩
    have hgm : FUNCT_1.apply p x ∈ CARD_3.product B :=
      hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hxp, rfl⟩)
    rcases (CARD_3.def5 hB.1 _).mp hgm with ⟨g, hgfn, hgeq, hgdom, _⟩
    exact ⟨x, g, y, rfl, hxp, hgfn, hgeq.symm, hgdom.symm ▸ (hB.2.symm ▸ hyJ)⟩

theorem swapDom_uncurry_dom_eq {J B p : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet J B)
    (hp : FINSEQ_1.isFinSequenceOf (CARD_3.product B) p) :
    RELAT_1.dom (FUNCT_4.swapDom (FUNCT_5.uncurry p)) = ZFMISC_1.product J (RELAT_1.dom p) := by
  have hs := FUNCT_4.def2 (FUNCT_5.uncurry p)
  have hu := uncurry_dom_eq hB hp
  apply TARSKI.extensionality; intro t
  constructor
  · intro ht
    rcases (hs.1 t).mp ht with ⟨y, z, rfl, hyz⟩
    rcases (ZFMISC_1.th87).mp (hu ▸ hyz) with ⟨hy, hz⟩
    exact (ZFMISC_1.th87).mpr ⟨hz, hy⟩
  · intro ht
    rcases (ZFMISC_1.def2 J (RELAT_1.dom p) t).mp ht with ⟨j, k, hj, hk, rfl⟩
    exact (FUNCT_4.th42 (FUNCT_5.uncurry p) k j).mp (hu.symm ▸ (ZFMISC_1.th87).mpr ⟨hk, hj⟩)

theorem curry_swapDom_uncurry_spec {J B p : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet J B)
    (hp : FINSEQ_1.isFinSequenceOf (CARD_3.product B) p)
    (hpne : RELAT_1.dom p ≠ (∅ : TarskiSet.{u})) :
    let w := FUNCT_4.swapDom (FUNCT_5.uncurry p)
    PBOOLE.isManySortedSet J (FUNCT_5.curry w) ∧
    ∀ j, j ∈ J →
      FINSEQ_2.isTupleOf (FINSEQ_1.len p) (FUNCT_1.apply B j) (FUNCT_1.apply (FUNCT_5.curry w) j) ∧
      ∀ k, k ∈ RELAT_1.dom p →
        FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry w) j) k = FUNCT_1.apply (FUNCT_1.apply p k) j := by
  intro w
  have hw_dom : RELAT_1.dom w = ZFMISC_1.product J (RELAT_1.dom p) := swapDom_uncurry_dom_eq hB hp
  have hc_def := FUNCT_5.def1 w
  have hc_fn : FUNCT_1.isFunction (FUNCT_5.curry w) := FUNCT_5.curry_isFunction w
  have hc_dom : RELAT_1.dom (FUNCT_5.curry w) = J := by
    rw [hc_def.1, hw_dom]
    apply TARSKI.extensionality; intro j
    rw [XTUPLE_0.def4]
    constructor
    · rintro ⟨k, hjk⟩; exact ((ZFMISC_1.th87).mp hjk).1
    · intro hj
      rcases exists_mem_of_ne_empty hpne with ⟨k, hk⟩
      exact ⟨k, (ZFMISC_1.th87).mpr ⟨hj, hk⟩⟩
  refine ⟨⟨hc_fn, hc_dom⟩, fun j hj => ?_⟩
  have hjp : j ∈ XTUPLE_0.proj1 (RELAT_1.dom w) := hc_def.1 ▸ (hc_dom.symm ▸ hj)
  rcases hc_def.2 j hjp with ⟨g, hgfn, hgj, hgdom, hgapp⟩
  have hgd : RELAT_1.dom g = RELAT_1.dom p := by
    rw [hgdom]
    apply TARSKI.extensionality; intro k
    rw [FUNCT_5.currySliceDom_iff, hw_dom, ZFMISC_1.th87]
    exact ⟨fun h => h.2, fun hk => ⟨hj, hk⟩⟩
  have hfs : FINSEQ_1.isFinSequence g :=
    ⟨hgfn, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp.1, hgd.trans (FINSEQ_1.def3 hp.1).symm⟩
  have hlen : FINSEQ_1.len g = FINSEQ_1.len p :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hp.1)
      ((FINSEQ_1.def3 hfs).trans (hgd.trans (FINSEQ_1.def3 hp.1).symm))
  have happ : ∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply g k = FUNCT_1.apply (FUNCT_1.apply p k) j := by
    intro k hk
    have hkg : k ∈ RELAT_1.dom g := hgd.symm ▸ hk
    rw [hgapp k hkg]
    have hjk_w : TARSKI.pair j k ∈ RELAT_1.dom w := hw_dom.symm ▸ (ZFMISC_1.th87).mpr ⟨hj, hk⟩
    have hkj_u : TARSKI.pair k j ∈ RELAT_1.dom (FUNCT_5.uncurry p) :=
      (uncurry_dom_eq hB hp).symm ▸ (ZFMISC_1.th87).mpr ⟨hk, hj⟩
    rw [FUNCT_4.th43 hjk_w]
    have hu_eq := (FUNCT_5.def2 p).2 (TARSKI.pair k j) (FUNCT_1.apply p k) hkj_u (by rw [XTUPLE_0.fst_pair])
    rw [XTUPLE_0.snd_pair] at hu_eq
    exact hu_eq
  have hrng : RELAT_1.rng g ⊆ FUNCT_1.apply B j := by
    intro y hy
    rcases (FUNCT_1.def3 hgfn.2).mp hy with ⟨k, hk, rfl⟩
    have hkp : k ∈ RELAT_1.dom p := hgd ▸ hk
    rw [happ k hkp]
    have hpm : FUNCT_1.apply p k ∈ CARD_3.product B :=
      hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨k, hkp, rfl⟩)
    rcases (CARD_3.def5 hB.1 _).mp hpm with ⟨g', _, hg'eq, _, hpk_mem⟩
    rw [hg'eq]
    exact hpk_mem j (hB.2.symm ▸ hj)
  rw [hgj]
  exact ⟨⟨⟨hfs, hrng⟩, hlen⟩, happ⟩

/-- Mizar `PRALG_1:def 21`: `[[: O :]]`, the product operation of an `equal-arity ManySortedOperation O`. -/
noncomputable def prodOpFamily {J : TarskiSet.{u}} (hJ : J ≠ (∅ : TarskiSet.{u}))
    (B O : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (FINSEQ_2.tuplesOn (ComAr hJ O) (CARD_3.product B))
      (fun p =>
        if RELAT_1.dom p = (∅ : TarskiSet.{u}) then
          applyFamily O (EmptySeq J)
        else
          applyFamily O (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry p)))))

theorem def21 {J B O : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hB : PBOOLE.isManySortedSet J B)
    (hne : ∀ j, j ∈ J → FUNCT_1.apply B j ≠ (∅ : TarskiSet.{u}))
    (hO : isManySortedOperation J B O) (hea : isEqualArity O) :
    PARTFUN1.isPartFunc (prodOpFamily hJ B O) (FINSEQ_1.finSeqs (CARD_3.product B)) (CARD_3.product B) ∧
    MARGREL1.isHomogeneous (prodOpFamily hJ B O) ∧
    MARGREL1.isQuasiTotal (CARD_3.product B) (prodOpFamily hJ B O) ∧
    prodOpFamily hJ B O ≠ (∅ : TarskiSet.{u}) ∧
    RELAT_1.dom (prodOpFamily hJ B O) = FINSEQ_2.tuplesOn (ComAr hJ O) (CARD_3.product B) ∧
    ∀ p, p ∈ RELAT_1.dom (prodOpFamily hJ B O) →
      (RELAT_1.dom p = (∅ : TarskiSet.{u}) →
        FUNCT_1.apply (prodOpFamily hJ B O) p = applyFamily O (EmptySeq J)) ∧
      (RELAT_1.dom p ≠ (∅ : TarskiSet.{u}) →
        FUNCT_1.apply (prodOpFamily hJ B O) p =
          applyFamily O (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry p)))) := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda (FINSEQ_2.tuplesOn (ComAr hJ O) (CARD_3.product B))
      (fun p =>
        if RELAT_1.dom p = (∅ : TarskiSet.{u}) then
          applyFamily O (EmptySeq J)
        else
          applyFamily O (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry p)))))
  change FUNCT_1.isFunction (prodOpFamily hJ B O) ∧
    RELAT_1.dom (prodOpFamily hJ B O) = FINSEQ_2.tuplesOn (ComAr hJ O) (CARD_3.product B) ∧
    ∀ p, p ∈ FINSEQ_2.tuplesOn (ComAr hJ O) (CARD_3.product B) →
      FUNCT_1.apply (prodOpFamily hJ B O) p =
        if RELAT_1.dom p = (∅ : TarskiSet.{u}) then
          applyFamily O (EmptySeq J)
        else
          applyFamily O (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry p))) at hs
  have h19 := def19 hJ hne hO hea
  have hPBne := product_nonempty_of_manySorted hB hne
  have hhqn := hqn_of_dom_tuplesOn h19.1 hPBne hs.1 hs.2.1
  have hdom_sub : RELAT_1.dom (prodOpFamily hJ B O) ⊆ FINSEQ_1.finSeqs (CARD_3.product B) := by
    intro p hp
    rw [hs.2.1, FINSEQ_2.mem_tuplesOn_iff] at hp
    exact (FINSEQ_1.def11 _ _).mpr hp.1
  have hrng_sub : RELAT_1.rng (prodOpFamily hJ B O) ⊆ CARD_3.product B := by
    intro y hy
    rcases (FUNCT_1.def3 hs.1.2).mp hy with ⟨p, hp, rfl⟩
    have hp' : p ∈ FINSEQ_2.tuplesOn (ComAr hJ O) (CARD_3.product B) := hs.2.1 ▸ hp
    rcases (FINSEQ_2.mem_tuplesOn_iff _ _ p).mp hp' with ⟨hp_fs, hp_len⟩
    rw [hs.2.2 p hp']
    by_cases hdp : RELAT_1.dom p = (∅ : TarskiSet.{u})
    · rw [ite_eq_left hdp]
      have h18 := def18 (x := EmptySeq J) hO.1
      refine (CARD_3.def5 hB.1 _).mpr ⟨_, h18.1.1, rfl, h18.1.2.trans hB.2.symm, fun j hj => ?_⟩
      have hjJ : j ∈ J := hB.2 ▸ hj
      rw [h18.2 j hjJ, (def20 J).2 j hjJ]
      have hOj := hO.2 j hjJ
      have hdomOj := hqn_dom_eq_tuplesOn hOj.1 hOj.2.1 hOj.2.2.1 hOj.2.2.2
      have hlen0 : FINSEQ_1.len p = ∅ :=
        ((FINSEQ_3.th29 hp_fs.1 FINSEQ_1.empty_isFinSequence).mpr
          (hdp.trans RELAT_1.th38.1.symm)).trans FINSEQ_1.len_empty
      have har0 : MARGREL1.arity (FUNCT_1.apply O j) = ∅ :=
        (h19.2 j hjJ).symm.trans (hp_len.symm.trans hlen0)
      have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCT_1.apply O j) := by
        rw [hdomOj, har0, FINSEQ_2.mem_tuplesOn_iff]
        exact ⟨⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩,
          FINSEQ_1.len_empty⟩
      exact pf_rng_sub hOj.1 _ ((FUNCT_1.def3 hOj.1.1.2).mpr ⟨∅, h0dom, rfl⟩)
    · rw [ite_eq_right hdp]
      have hcw := curry_swapDom_uncurry_spec hB hp_fs hdp
      have h18 := def18 (x := FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry p))) hO.1
      refine (CARD_3.def5 hB.1 _).mpr ⟨_, h18.1.1, rfl, h18.1.2.trans hB.2.symm, fun j hj => ?_⟩
      have hjJ : j ∈ J := hB.2 ▸ hj
      rw [h18.2 j hjJ]
      have hOj := hO.2 j hjJ
      have hdomOj := hqn_dom_eq_tuplesOn hOj.1 hOj.2.1 hOj.2.2.1 hOj.2.2.2
      have htup := (hcw.2 j hjJ).1
      have harg_dom : FUNCT_1.apply (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry p))) j ∈
          RELAT_1.dom (FUNCT_1.apply O j) := by
        rw [hdomOj, FINSEQ_2.mem_tuplesOn_iff]
        exact ⟨htup.1, htup.2.trans (hp_len.trans (h19.2 j hjJ))⟩
      exact pf_rng_sub hOj.1 _ ((FUNCT_1.def3 hOj.1.1.2).mpr ⟨_, harg_dom, rfl⟩)
  refine ⟨partFunc_of_dom_rng hs.1 hdom_sub hrng_sub, hhqn.1, hhqn.2.1, hhqn.2.2.1, hs.2.1,
    fun p hp => ⟨fun h0 => by rw [hs.2.2 p (hs.2.1 ▸ hp), ite_eq_left h0],
      fun hne0 => by rw [hs.2.2 p (hs.2.1 ▸ hp), ite_eq_right hne0]⟩⟩

/-- Mizar `PRALG_1:def 22`: `ProdOp(A, n)`, the many-sorted `n`-th operation of a family `A`. -/
noncomputable def ProdOp (J A n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda J (fun j => FUNCT_1.apply (XTUPLE_0.snd (FUNCT_1.apply A j)) n))

theorem def22 {J A n : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) (heq : isEqualSignature A)
    (hn : n ∈ RELAT_1.dom (ComSign hJ hA hUA)) :
    isManySortedOperation J (Carrier J A) (ProdOp J A n) ∧
    isEqualArity (ProdOp J A n) ∧
    ∀ j, j ∈ J → ∀ U : UAStr.{u}, FUNCT_1.apply A j = UNIALG_2.encodeUAStr U →
      FUNCT_1.apply (ProdOp J A n) j = FUNCT_1.apply U.charact n := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda J (fun j => FUNCT_1.apply (XTUPLE_0.snd (FUNCT_1.apply A j)) n))
  change FUNCT_1.isFunction (ProdOp J A n) ∧ RELAT_1.dom (ProdOp J A n) = J ∧
    ∀ j, j ∈ J → FUNCT_1.apply (ProdOp J A n) j = FUNCT_1.apply (XTUPLE_0.snd (FUNCT_1.apply A j)) n at hs
  have h14 := def14 hJ hA hUA heq
  have happU : ∀ j, j ∈ J → ∀ U : UAStr.{u}, FUNCT_1.apply A j = UNIALG_2.encodeUAStr U →
      FUNCT_1.apply (ProdOp J A n) j = FUNCT_1.apply U.charact n := by
    intro j hj U hU
    rw [hs.2.2 j hj, hU]; unfold UNIALG_2.encodeUAStr; rw [XTUPLE_0.snd_pair]
  have hOp : ∀ j, j ∈ J →
      PARTFUN1.isPartFunc (FUNCT_1.apply (ProdOp J A n) j)
        (FINSEQ_1.finSeqs (FUNCT_1.apply (Carrier J A) j)) (FUNCT_1.apply (Carrier J A) j) ∧
      MARGREL1.isHomogeneous (FUNCT_1.apply (ProdOp J A n) j) ∧
      MARGREL1.isQuasiTotal (FUNCT_1.apply (Carrier J A) j) (FUNCT_1.apply (ProdOp J A n) j) ∧
      FUNCT_1.apply (ProdOp J A n) j ≠ (∅ : TarskiSet.{u}) := by
    intro j hj
    rcases hUA j (hA.2.symm ▸ hj) with ⟨U, hU, hUj⟩
    rw [happU j hj U hUj, Carrier_apply_UAStr hj hUj]
    have hsig := UNIALG_1.def4 U
    have hfsU := (UNIALG_1.signature_isFinSequenceOf_NAT U).1
    have hn_s : n ∈ RELAT_1.dom (UNIALG_1.signature U) := h14.2 j hj U hUj ▸ hn
    have hn_c : n ∈ RELAT_1.dom U.charact :=
      (FINSEQ_3.th29 hfsU U.charact_isPFuncFinSequence.1).mp hsig.1 ▸ hn_s
    exact UNIALG_2.operation_props hU ((FUNCT_1.def3 U.charact_isPFuncFinSequence.1.1.2).mpr ⟨n, hn_c, rfl⟩)
  have hMSO : isManySortedOperation J (Carrier J A) (ProdOp J A n) :=
    ⟨⟨⟨hs.1, hs.2.1⟩, fun j hj => (hOp j (hs.2.1 ▸ hj)).1.1⟩, hOp⟩
  have hEA : isEqualArity (ProdOp J A n) :=
    (th11 (Carrier_isNonEmpty hA hUA) hMSO).mpr fun i j hi hj => by
      rcases hUA i (hA.2.symm ▸ hi) with ⟨Ui, _, hUi⟩
      rcases hUA j (hA.2.symm ▸ hj) with ⟨Uj, _, hUj⟩
      rw [happU i hi Ui hUi, happU j hj Uj hUj]
      have hsi := UNIALG_1.def4 Ui
      have hsj := UNIALG_1.def4 Uj
      have hni : n ∈ RELAT_1.dom (UNIALG_1.signature Ui) := h14.2 i hi Ui hUi ▸ hn
      have hnj : n ∈ RELAT_1.dom (UNIALG_1.signature Uj) := h14.2 j hj Uj hUj ▸ hn
      rw [← hsi.2 n hni _ rfl, ← hsj.2 n hnj _ rfl, ← h14.2 i hi Ui hUi, ← h14.2 j hj Uj hUj]
  exact ⟨hMSO, hEA, happU⟩

/-- Mizar `PRALG_1:def 23`: `ProdOpSeq A`, the sequence of product operations of a family `A`. -/
noncomputable def ProdOpSeq {J A : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) : TarskiSet.{u} :=
  Classical.choose
    (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len (ComSign hJ hA hUA)))
      (fun n => prodOpFamily hJ (Carrier J A) (ProdOp J A n)))

theorem def23 {J A : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) (heq : isEqualSignature A) :
    MARGREL1.isPFuncFinSequence (CARD_3.product (Carrier J A)) (ProdOpSeq hJ hA hUA) ∧
    FINSEQ_1.len (ProdOpSeq hJ hA hUA) = FINSEQ_1.len (ComSign hJ hA hUA) ∧
    ∀ n, n ∈ RELAT_1.dom (ProdOpSeq hJ hA hUA) →
      FUNCT_1.apply (ProdOpSeq hJ hA hUA) n = prodOpFamily hJ (Carrier J A) (ProdOp J A n) := by
  have hs := Classical.choose_spec
    (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len (ComSign hJ hA hUA)))
      (fun n => prodOpFamily hJ (Carrier J A) (ProdOp J A n)))
  change FUNCT_1.isFunction (ProdOpSeq hJ hA hUA) ∧
    RELAT_1.dom (ProdOpSeq hJ hA hUA) = FINSEQ_1.Seg (FINSEQ_1.len (ComSign hJ hA hUA)) ∧
    ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len (ComSign hJ hA hUA)) →
      FUNCT_1.apply (ProdOpSeq hJ hA hUA) n = prodOpFamily hJ (Carrier J A) (ProdOp J A n) at hs
  have h14 := def14 hJ hA hUA heq
  have hlenN := FINSEQ_1.len_isNatural h14.1.1
  have hfs : FINSEQ_1.isFinSequence (ProdOpSeq hJ hA hUA) :=
    ⟨hs.1, FINSEQ_1.len (ComSign hJ hA hUA), hlenN, hs.2.1⟩
  have hlen : FINSEQ_1.len (ProdOpSeq hJ hA hUA) = FINSEQ_1.len (ComSign hJ hA hUA) :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hlenN ((FINSEQ_1.def3 hfs).trans hs.2.1)
  have hC := (def13 hA (isUnivAlgYielding_to_isOneSortedYielding hUA)).1
  have hCne := Carrier_isNonEmpty hA hUA
  have hrng : RELAT_1.rng (ProdOpSeq hJ hA hUA) ⊆
      PARTFUN1.PFuncs (FINSEQ_1.finSeqs (CARD_3.product (Carrier J A))) (CARD_3.product (Carrier J A)) := by
    intro y hy
    rcases (FUNCT_1.def3 hs.1.2).mp hy with ⟨n, hn, rfl⟩
    have hnseg : n ∈ FINSEQ_1.Seg (FINSEQ_1.len (ComSign hJ hA hUA)) := hs.2.1 ▸ hn
    have hndom : n ∈ RELAT_1.dom (ComSign hJ hA hUA) := (FINSEQ_1.def3 h14.1.1).symm ▸ hnseg
    have h22 := def22 hJ hA hUA heq hndom
    have h21 := def21 hJ hC hCne h22.1 h22.2.1
    rw [hs.2.2 n hnseg]
    exact PARTFUN1.th45 h21.1
  exact ⟨⟨hfs, hrng⟩, hlen, fun n hn => hs.2.2 n (hs.2.1 ▸ hn)⟩

/-- Mizar `PRALG_1:def 24`: `ProdUnivAlg A`, the product universal algebra of a family `A`. -/
noncomputable def ProdUnivAlg {J A : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) (heq : isEqualSignature A) : UAStr.{u} where
  carrier := CARD_3.product (Carrier J A)
  charact := ProdOpSeq hJ hA hUA
  charact_isPFuncFinSequence := (def23 hJ hA hUA heq).1

/-- Coherence registration for `PRALG_1:def 24`: `ProdUnivAlg A` is a `Universal_Algebra`. -/
theorem ProdUnivAlg_isUniversalAlgebra {J A : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet J A)
    (hUA : isUnivAlgYielding A) (heq : isEqualSignature A) :
    isUniversalAlgebra (ProdUnivAlg hJ hA hUA heq) := by
  have hC := (def13 hA (isUnivAlgYielding_to_isOneSortedYielding hUA)).1
  have hCne := Carrier_isNonEmpty hA hUA
  have h23 := def23 hJ hA hUA heq
  have h14 := def14 hJ hA hUA heq
  have hdom_eq : RELAT_1.dom (ProdOpSeq hJ hA hUA) = RELAT_1.dom (ComSign hJ hA hUA) :=
    (FINSEQ_3.th29 h23.1.1 h14.1.1).mp h23.2.1
  have hcar : CARD_3.product (Carrier J A) ≠ (∅ : TarskiSet.{u}) :=
    product_nonempty_of_manySorted hC hCne
  have hhom : isPartial (ProdUnivAlg hJ hA hUA heq) := fun n h hn heq' => by
    have h22 := def22 hJ hA hUA heq (hdom_eq ▸ hn)
    rw [heq', show (ProdUnivAlg hJ hA hUA heq).charact = ProdOpSeq hJ hA hUA from rfl, h23.2.2 n hn]
    exact (def21 hJ hC hCne h22.1 h22.2.1).2.1
  have hqt : isQuasiTotal (ProdUnivAlg hJ hA hUA heq) := fun n h hn heq' => by
    have h22 := def22 hJ hA hUA heq (hdom_eq ▸ hn)
    rw [heq', show (ProdUnivAlg hJ hA hUA heq).charact = ProdOpSeq hJ hA hUA from rfl, h23.2.2 n hn]
    exact (def21 hJ hC hCne h22.1 h22.2.1).2.2.1
  have hch_ne : ProdOpSeq hJ hA hUA ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hj0 := Classical.choose_spec (exists_mem_of_ne_empty hJ)
    have hU0 := decodeAt_spec hA hUA hj0
    have hsig0 := UNIALG_1.def4 (decodeAt hA hUA hj0)
    have hfs0 := (UNIALG_1.signature_isFinSequenceOf_NAT (decodeAt hA hUA hj0)).1
    have hdom_cs : RELAT_1.dom (ComSign hJ hA hUA) = ∅ := hdom_eq.symm.trans (h0 ▸ RELAT_1.th38.1)
    have hdom_c : RELAT_1.dom (decodeAt hA hUA hj0).charact = ∅ :=
      ((FINSEQ_3.th29 hfs0 (decodeAt hA hUA hj0).charact_isPFuncFinSequence.1).mp hsig0.1).symm.trans hdom_cs
    exact hU0.1.2.2.2.1 (RELAT_1.th41 (decodeAt hA hUA hj0).charact_isPFuncFinSequence.1.1.1 (Or.inl hdom_c))
  have hne_val : ∀ n, n ∈ RELAT_1.dom (ProdOpSeq hJ hA hUA) →
      FUNCT_1.apply (ProdOpSeq hJ hA hUA) n ≠ (∅ : TarskiSet.{u}) := fun n hn => by
    have h22 := def22 hJ hA hUA heq (hdom_eq ▸ hn)
    rw [h23.2.2 n hn]
    exact (def21 hJ hC hCne h22.1 h22.2.1).2.2.2.1
  exact ⟨hcar, hhom, hqt, hch_ne, hne_val⟩

end PRALG_1
