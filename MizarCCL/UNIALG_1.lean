/-
Copyright (c) 1992-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/unialg_1.miz`.
Authors: Jaroslaw Kotowicz, Beata Madras, Malgorzata Korolkiewicz (Mizar),
  Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PARTFUN1
public import MizarCCL.XXREAL_0
public import MizarCCL.MARGREL1

/-!
# Basic Notation of Universal Algebra

1–1 Lean 4 translation of Mizar article `UNIALG_1`
(`vendor/mml/unialg_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 227 in `mizarccl_translation_order.yaml`).

Covers:
- `UAStr` structure extending `STRUCT_0.OneSorted` with `charact : PFuncFinSequence of carrier`;
- All 4 definitions (`def1` `isPartial`, `def2` `isQuasiTotal`, `def3` `isNonEmptyUAStr`,
  `def4` `signature` with existence and uniqueness);
- Mode `isUniversalAlgebra` (`Universal_Algebra`);
- Theorem `th1` (`UNIALG_1:1`);
- All cluster registrations (existence of non-empty and universal `UAStr`,
  coherence of `charact` attributes, and `charact_isFunctionYielding`).
-/

@[expose] public section

universe u

namespace UNIALG_1

attribute [local instance] Classical.propDecidable

open TarskiSet

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

/-- Mizar `UNIALG_1`: `struct (1-sorted) UAStr (# carrier -> set, charact -> PFuncFinSequence of the carrier #)`. -/
structure UAStr extends STRUCT_0.OneSorted.{u} where
  charact : TarskiSet.{u}
  charact_isPFuncFinSequence : MARGREL1.isPFuncFinSequence carrier charact

/-- Coherence registration: `UAStr (# D, c #)` is non-empty when `D ≠ ∅`. -/
theorem UAStr_mk_nonempty {D c : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hc : MARGREL1.isPFuncFinSequence D c) :
    (UAStr.mk (STRUCT_0.OneSorted.mk D) c hc).carrier ≠ (∅ : TarskiSet.{u}) :=
  hD

/-- Mizar `UNIALG_1:def 1`: `IT is partial` iff `the charact of IT is homogeneous`. -/
def isPartial (IT : UAStr.{u}) : Prop :=
  MARGREL1.isHomogeneousPFS IT.charact

theorem def1 (IT : UAStr.{u}) :
    isPartial IT ↔ MARGREL1.isHomogeneousPFS IT.charact :=
  Iff.rfl

/-- Mizar `UNIALG_1:def 2`: `IT is quasi_total` iff `the charact of IT is quasi_total`. -/
def isQuasiTotal (IT : UAStr.{u}) : Prop :=
  MARGREL1.isQuasiTotalPFS IT.carrier IT.charact

theorem def2 (IT : UAStr.{u}) :
    isQuasiTotal IT ↔ MARGREL1.isQuasiTotalPFS IT.carrier IT.charact :=
  Iff.rfl

/-- Mizar `UNIALG_1:def 3`: `IT is non-empty` iff `the charact of IT ≠ ∅` and
every operation in `the charact of IT` is non-empty. -/
def isNonEmptyUAStr (IT : UAStr.{u}) : Prop :=
  IT.charact ≠ (∅ : TarskiSet.{u}) ∧
    ∀ n, n ∈ RELAT_1.dom IT.charact → FUNCT_1.apply IT.charact n ≠ (∅ : TarskiSet.{u})

theorem def3 (IT : UAStr.{u}) :
    isNonEmptyUAStr IT ↔
      IT.charact ≠ (∅ : TarskiSet.{u}) ∧
        ∀ n, n ∈ RELAT_1.dom IT.charact → FUNCT_1.apply IT.charact n ≠ (∅ : TarskiSet.{u}) :=
  Iff.rfl

/-- Mizar `UNIALG_1`: mode `Universal_Algebra` is a `quasi_total partial non-empty non empty UAStr`. -/
def isUniversalAlgebra (IT : UAStr.{u}) : Prop :=
  IT.carrier ≠ (∅ : TarskiSet.{u}) ∧ isPartial IT ∧ isQuasiTotal IT ∧ isNonEmptyUAStr IT

/-- Existence registration: there exists a `quasi_total partial non-empty non empty UAStr`. -/
theorem UAStr_universal_exists : ∃ U : UAStr.{u}, isUniversalAlgebra U := by
  let A : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  have hA0 : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty (∅ : TarskiSet.{u}) (h ▸ hA0)
  let w : TarskiSet.{u} := FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have h20 := MARGREL1.th20 (A := A) (a := (∅ : TarskiSet.{u})) (x := w) hA0 rfl
  let U : UAStr.{u} := UAStr.mk (STRUCT_0.OneSorted.mk A) (FINSEQ_1.singletonSeq w) h20.1
  have hcne : FINSEQ_1.singletonSeq w ≠ (∅ : TarskiSet.{u}) := by
    have h1 : TARSKI.pair FUNCT_3.one w ∈ FINSEQ_1.singletonSeq w := by
      have hs := FINSEQ_1.singletonSeq_isFinSequence w
      have hdom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq w) := by
        rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]
        exact (TARSKI.def1 _ _).mpr rfl
      have hval : FUNCT_1.apply (FINSEQ_1.singletonSeq w) FUNCT_3.one = w :=
        ((FINSEQ_1.th40 hs).mp rfl).2
      exact (FUNCT_1.th1 hs.1.2).mpr ⟨hdom, hval.symm⟩
    intro h0; rw [h0] at h1; exact not_mem_empty _ h1
  exact ⟨U, hAne, h20.2.1, h20.2.2.1, hcne, h20.2.2.2⟩

/-- Existence registration: there exists a `non empty UAStr`. -/
theorem UAStr_nonempty_exists : ∃ U : UAStr.{u}, U.carrier ≠ (∅ : TarskiSet.{u}) := by
  rcases UAStr_universal_exists with ⟨U, hU⟩
  exact ⟨U, hU.1⟩

/-- Coherence registration: for a `partial UAStr`, `the charact of U1` is homogeneous. -/
theorem charact_isHomogeneous {U1 : UAStr.{u}} (h : isPartial U1) :
    MARGREL1.isHomogeneousPFS U1.charact :=
  h

/-- Coherence registration: for a `quasi_total UAStr`, `the charact of U1` is quasi-total. -/
theorem charact_isQuasiTotal {U1 : UAStr.{u}} (h : isQuasiTotal U1) :
    MARGREL1.isQuasiTotalPFS U1.carrier U1.charact :=
  h

/-- Coherence registration: for a `non-empty UAStr`, `the charact of U1` is non-empty and non-empty-valued. -/
theorem charact_isNonEmpty {U1 : UAStr.{u}} (h : isNonEmptyUAStr U1) :
    U1.charact ≠ (∅ : TarskiSet.{u}) ∧
      ∀ n, n ∈ RELAT_1.dom U1.charact → FUNCT_1.apply U1.charact n ≠ (∅ : TarskiSet.{u}) :=
  h

/-- Mizar `UNIALG_1:1` (`Th1`): for `n ∈ dom (the charact of U1)`,
`(the charact of U1).n` is a `PartFunc of (the carrier of U1)*, the carrier of U1`. -/
theorem th1 {U1 : UAStr.{u}} {n : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom U1.charact) :
    PARTFUN1.isPartFunc (FUNCT_1.apply U1.charact n) (FINSEQ_1.finSeqs U1.carrier) U1.carrier := by
  have hfs := U1.charact_isPFuncFinSequence
  have hrng : FUNCT_1.apply U1.charact n ∈ RELAT_1.rng U1.charact :=
    (FUNCT_1.def3 hfs.1.1.2).mpr ⟨n, hn, rfl⟩
  have hmem : FUNCT_1.apply U1.charact n ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs U1.carrier) U1.carrier :=
    hfs.2 _ hrng
  exact PARTFUN1.th47 hmem

/-- Mizar `UNIALG_1:def 4`: `signature U1` is the `FinSequence of NAT` of length
`len (the charact of U1)` whose `n`-th entry is `arity ((the charact of U1).n)`. -/
noncomputable def signature (U1 : UAStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (FINSEQ_1.Seg (FINSEQ_1.len U1.charact)) NUMBERS.NAT)
    (fun p => ∃ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len U1.charact) ∧
      p = TARSKI.pair n (MARGREL1.arity (FUNCT_1.apply U1.charact n)))

private theorem signature_props (U1 : UAStr.{u}) :
    FINSEQ_1.isFinSequenceOf NUMBERS.NAT (signature U1) ∧
    FINSEQ_1.len (signature U1) = FINSEQ_1.len U1.charact ∧
    ∀ n, n ∈ RELAT_1.dom (signature U1) →
      FUNCT_1.apply (signature U1) n = MARGREL1.arity (FUNCT_1.apply U1.charact n) := by
  have hfs := U1.charact_isPFuncFinSequence.1
  have hlenN : ORDINAL1.isNatural (FINSEQ_1.len U1.charact) := FINSEQ_1.len_isNatural hfs
  have hrel : RELAT_1.isRelation (signature U1) := fun p hp => by
    rcases ((AXIOMS.sep_iff _ _ p).mp hp).2 with ⟨n, _, rfl⟩
    exact ⟨n, _, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike (signature U1) := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨n1, _, e1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨n2, _, e2⟩
    rcases TARSKI.pair_inj.mp e1 with ⟨rfl, rfl⟩
    rcases TARSKI.pair_inj.mp e2 with ⟨rfl, rfl⟩
    rfl
  have hmem : ∀ n, n ∈ FINSEQ_1.Seg (FINSEQ_1.len U1.charact) →
      TARSKI.pair n (MARGREL1.arity (FUNCT_1.apply U1.charact n)) ∈ signature U1 := fun n hn => by
    have har : MARGREL1.arity (FUNCT_1.apply U1.charact n) ∈ NUMBERS.NAT :=
      (ORDINAL1.def12 _).mp (MARGREL1.def25_isNatural _)
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hn, har⟩, n, hn, rfl⟩
  have hdom : RELAT_1.dom (signature U1) = FINSEQ_1.Seg (FINSEQ_1.len U1.charact) := by
    apply TARSKI.extensionality; intro n
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      rcases ((AXIOMS.sep_iff _ _ _).mp hy).2 with ⟨m, hm, heq⟩
      rcases TARSKI.pair_inj.mp heq with ⟨rfl, _⟩
      exact hm
    · intro hn; exact ⟨_, hmem n hn⟩
  have hrng : RELAT_1.rng (signature U1) ⊆ NUMBERS.NAT := fun y hy => by
    rcases (RELAT_1.rng_iff _ _).mp hy with ⟨n, hn⟩
    exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hn).1).2
  have hsig_fs : FINSEQ_1.isFinSequence (signature U1) :=
    ⟨⟨hrel, hfunlike⟩, FINSEQ_1.len U1.charact, hlenN, hdom⟩
  have hlen_eq : FINSEQ_1.len (signature U1) = FINSEQ_1.len U1.charact :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hsig_fs) hlenN ((FINSEQ_1.def3 hsig_fs).trans hdom)
  refine ⟨⟨hsig_fs, hrng⟩, hlen_eq, fun n hn => ?_⟩
  rw [hdom] at hn
  exact ((FUNCT_1.th1 hfunlike).mp (hmem n hn)).2.symm

/-- Type registration: `signature U1` is a `FinSequence of NAT`. -/
theorem signature_isFinSequenceOf_NAT (U1 : UAStr.{u}) :
    FINSEQ_1.isFinSequenceOf NUMBERS.NAT (signature U1) :=
  (signature_props U1).1

/-- Mizar `UNIALG_1:def 4` specification of `signature U1`. -/
theorem def4 (U1 : UAStr.{u}) :
    FINSEQ_1.len (signature U1) = FINSEQ_1.len U1.charact ∧
    ∀ n, n ∈ RELAT_1.dom (signature U1) →
      ∀ h, h = FUNCT_1.apply U1.charact n →
        FUNCT_1.apply (signature U1) n = MARGREL1.arity h :=
  ⟨(signature_props U1).2.1, fun n hn _ heq => heq ▸ (signature_props U1).2.2 n hn⟩

/-- Uniqueness of `signature U1` (`UNIALG_1:def 4`). -/
theorem def4_unique {x y : TarskiSet.{u}} {U : UAStr.{u}}
    (hx : FINSEQ_1.isFinSequenceOf NUMBERS.NAT x)
    (hy : FINSEQ_1.isFinSequenceOf NUMBERS.NAT y)
    (hxlen : FINSEQ_1.len x = FINSEQ_1.len U.charact)
    (hxval : ∀ n, n ∈ RELAT_1.dom x →
      ∀ h, h = FUNCT_1.apply U.charact n → FUNCT_1.apply x n = MARGREL1.arity h)
    (hylen : FINSEQ_1.len y = FINSEQ_1.len U.charact)
    (hyval : ∀ n, n ∈ RELAT_1.dom y →
      ∀ h, h = FUNCT_1.apply U.charact n → FUNCT_1.apply y n = MARGREL1.arity h) :
    x = y := by
  have hdomx : RELAT_1.dom x = FINSEQ_1.Seg (FINSEQ_1.len U.charact) := by
    rw [← hxlen]; exact (FINSEQ_1.def3 hx.1).symm
  have hdomy : RELAT_1.dom y = FINSEQ_1.Seg (FINSEQ_1.len U.charact) := by
    rw [← hylen]; exact (FINSEQ_1.def3 hy.1).symm
  exact FUNCT_1.th2 hx.1.1 hy.1.1 (hdomx.trans hdomy.symm) fun n hn => by
    have hny : n ∈ RELAT_1.dom y := hdomy ▸ hdomx ▸ hn
    rw [hxval n hn _ rfl, hyval n hny _ rfl]

/-- Addendum registration (from `MSSUBLAT`): for any `Universal_Algebra` `U0`,
`the charact of U0` is `Function-yielding`. -/
theorem charact_isFunctionYielding (U0 : UAStr.{u}) :
    FUNCOP_1.isFunctionYielding U0.charact := fun _ hn =>
  (th1 hn).1

end UNIALG_1

