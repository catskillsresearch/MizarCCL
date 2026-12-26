/-
Copyright (c) 1993-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/lang1.miz`.
Authors: Patricia L. Carlson & Grzegorz Bancerek (Mizar),
  Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.DOMAIN_1
public import MizarCCL.RELAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.FUNCT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSET_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3

/-!
# Context-Free Grammar — Part 1

1–1 Lean 4 translation of Mizar article `LANG1`
(`vendor/mml/lang1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 229 in `mizarccl_translation_order.yaml`).

Covers:
- Structures `DTConstrStr` and `GrammarStr` with non-empty existence registrations;
- Modes `isSymbol` and `isString`;
- All 14 definitions (`def1` `symDerives` `s ==> n`, `def2` `Terminals`,
  `def3` `NonTerminals`, `def4` `strDerives` `n ==> m`, `def5` `isDerivableFrom`,
  `def6` `Lang`, `def7` `EmptyGrammar`, `def8` `SingleGrammar`,
  `def9` `IterGrammar`, `def10` `TotalGrammar`, `def11` `isEfective`,
  `def12` `isFiniteGrammar`, `def13` `finSeqMap` `f*`, `def14` `imageGrammar` `G.f`);
- All 18 numbered theorems (`th1`–`th18`, 0 canceled) and all cluster/redefinition registrations.
-/

@[expose] public section

universe u

namespace LANG1

attribute [local instance] Classical.propDecidable

open TarskiSet
open scoped XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

/-! ## Basic numeric and sequence helpers -/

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

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := nat_isComplex one_isNatural

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1; exact not_mem_empty _ h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨NAT_1.th2 one_isNatural, zero_ne_one⟩

private theorem rE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem le_antisymm {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (rE ha) (rE hb) h1 h2

private theorem le_trans {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (rE ha) (rE hb) (rE hc) h1 h2

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc h1.1 h2, fun heq => h1.2 (le_antisymm ha hb h1.1 (heq ▸ h2))⟩

private theorem zero_add {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ +ᶜ a = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex zero_isReal zero_isReal hr hs,
      ARYTM_0.add_comm zero_isReal hr, ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]

private theorem add_zero {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_comm ha (nat_isComplex zero_isNatural), zero_add ha]

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h2c : XCMPLX_0.isComplex (XCMPLX_1.two : TarskiSet.{u}) :=
    nat_isComplex (ORDINAL1.succ_isNatural one_isNatural)
  have h := XCMPLX_1.th11 one_isComplex
  have h1 : (XCMPLX_1.two : TarskiSet.{u}) *ᶜ FUNCT_3.one = XCMPLX_1.two := by
    obtain ⟨r, s, hr, hs, h2eq⟩ := ARYTM_0.th9 h2c
    have h1' : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
      ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
    rw [h2eq, h1', XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
        ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl, ARYTM_0.opp_zero,
        ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th12 hr zero_isReal rfl,
        ARYTM_0.th19 hs one_isReal rfl, ARYTM_0.add_comm zero_isReal hs,
        ARYTM_0.th11 hs zero_isReal rfl]
  rwa [h1] at h

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := by
  rw [two_eq_one_add_one]; exact NAT_1.add_isNatural one_isNatural one_isNatural

private theorem rng_empty_eq : RELAT_1.rng (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun y =>
    ⟨fun hy => by rcases (RELAT_1.rng_iff _ _).mp hy with ⟨_, hx⟩; exact (not_mem_empty _ hx).elim,
     fun hy => (not_mem_empty y hy).elim⟩

private theorem dom_empty_eq : RELAT_1.dom (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  TARSKI.extensionality fun x =>
    ⟨fun hx => by rcases (RELAT_1.dom_iff _ _).mp hx with ⟨_, hy⟩; exact (not_mem_empty _ hy).elim,
     fun hx => (not_mem_empty x hx).elim⟩

private theorem seg_zero_eq : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have h := FINSEQ_1.def3 FINSEQ_1.empty_isFinSequence
  rw [FINSEQ_1.len_empty, dom_empty_eq] at h
  exact h

private theorem num2_eq_one_add_one : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have hp : FINSEQ_1.isFinSequence (FINSEQ_1.pairSeq (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) :=
    FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence ∅)
      (FINSEQ_1.singletonSeq_isFinSequence ∅)
  have h1 := ((FINSEQ_1.th44 hp).mp rfl).1
  have h2 : FINSEQ_1.len (FINSEQ_1.pairSeq (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) =
      FUNCT_3.one +ᶜ FUNCT_3.one := by
    change FINSEQ_1.len (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ^ᶠ FINSEQ_1.singletonSeq ∅) = _
    rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence ∅) (FINSEQ_1.singletonSeq_isFinSequence ∅),
        ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence ∅)).mp rfl).1]
  exact h1.symm.trans h2

theorem empty_mem_finSeqs (D : TarskiSet.{u}) :
    (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs D :=
  (FINSEQ_1.def11 D ∅).mpr
    ⟨FINSEQ_1.empty_isFinSequence, fun y hy => (not_mem_empty y (by rwa [rng_empty_eq] at hy)).elim⟩

theorem singleton_mem_finSeqs {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.singletonSeq x ∈ FINSEQ_1.finSeqs D := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  refine (FINSEQ_1.def11 D _).mpr ⟨hs, fun y hy => ?_⟩
  rw [((FINSEQ_1.th38 hs).mp rfl).2] at hy
  rw [(TARSKI.def1 x y).mp hy]; exact hx

theorem pairSeq_mem_finSeqs {D x y : TarskiSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    FINSEQ_1.pairSeq x y ∈ FINSEQ_1.finSeqs D := by
  have h1 := singleton_mem_finSeqs hx
  have h2 := singleton_mem_finSeqs hy
  have h1f := (FINSEQ_1.def11 D _).mp h1
  have h2f := (FINSEQ_1.def11 D _).mp h2
  have hc : FINSEQ_1.pairSeq x y = FINSEQ_1.singletonSeq x ^ᶠ FINSEQ_1.singletonSeq y := rfl
  rw [hc]
  refine (FINSEQ_1.def11 D _).mpr ⟨FINSEQ_1.concat_isFinSequence h1f.1 h2f.1, ?_⟩
  rw [FINSEQ_1.th31 h1f.1 h2f.1]
  exact XBOOLE_1.th8 h1f.2 h2f.2

private theorem concat_mem_finSeqs {D p q : TarskiSet.{u}}
    (hp : p ∈ FINSEQ_1.finSeqs D) (hq : q ∈ FINSEQ_1.finSeqs D) :
    (p ^ᶠ q) ∈ FINSEQ_1.finSeqs D := by
  have hpf := (FINSEQ_1.def11 D p).mp hp
  have hqf := (FINSEQ_1.def11 D q).mp hq
  refine (FINSEQ_1.def11 D _).mpr ⟨FINSEQ_1.concat_isFinSequence hpf.1 hqf.1, ?_⟩
  rw [FINSEQ_1.th31 hpf.1 hqf.1]
  exact XBOOLE_1.th8 hpf.2 hqf.2

private theorem concat_eq_empty_iff {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    p ^ᶠ q = (∅ : TarskiSet.{u}) ↔ p = (∅ : TarskiSet.{u}) ∧ q = (∅ : TarskiSet.{u}) := by
  constructor
  · intro heq
    have hlen : FINSEQ_1.len p +ᶜ FINSEQ_1.len q = (∅ : TarskiSet.{u}) := by
      rw [← FINSEQ_1.th22 hp hq, heq, FINSEQ_1.len_empty]
    have hlp : FINSEQ_1.len p = (∅ : TarskiSet.{u}) := by
      have hle : FINSEQ_1.len p ≤ᵉ (∅ : TarskiSet.{u}) := by
        rw [← hlen]
        have := XREAL_1.th31 (nat_isReal (FINSEQ_1.len_isNatural hq))
          (nat_isReal (FINSEQ_1.len_isNatural hp)) (NAT_1.th2 (FINSEQ_1.len_isNatural hq))
        rwa [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hq))
          (nat_isComplex (FINSEQ_1.len_isNatural hp))] at this
      exact le_antisymm (nat_isReal (FINSEQ_1.len_isNatural hp)) zero_isReal hle
        (NAT_1.th2 (FINSEQ_1.len_isNatural hp))
    have hlq : FINSEQ_1.len q = (∅ : TarskiSet.{u}) := by
      rw [hlp, zero_add (nat_isComplex (FINSEQ_1.len_isNatural hq))] at hlen; exact hlen
    have hp0 : p = (∅ : TarskiSet.{u}) := by
      have hdom : RELAT_1.dom p = (∅ : TarskiSet.{u}) := by
        rw [← FINSEQ_1.def3 hp, hlp, seg_zero_eq]
      exact RELAT_1.th41 hp.1.1 (Or.inl hdom)
    have hq0 : q = (∅ : TarskiSet.{u}) := by
      have hdom : RELAT_1.dom q = (∅ : TarskiSet.{u}) := by
        rw [← FINSEQ_1.def3 hq, hlq, seg_zero_eq]
      exact RELAT_1.th41 hq.1.1 (Or.inl hdom)
    exact ⟨hp0, hq0⟩
  · rintro ⟨rfl, rfl⟩
    exact (FINSEQ_1.th34 FINSEQ_1.empty_isFinSequence).1

private theorem singletonSeq_eq_concat_iff {x p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.singletonSeq x = p ^ᶠ q ↔
      (p = FINSEQ_1.singletonSeq x ∧ q = ∅) ∨ (p = ∅ ∧ q = FINSEQ_1.singletonSeq x) := by
  constructor
  · intro heq
    have hlen : FINSEQ_1.len p +ᶜ FINSEQ_1.len q = FUNCT_3.one := by
      rw [← FINSEQ_1.th22 hp hq, ← heq, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1]
    rcases NAT_1.th6 (FINSEQ_1.len_isNatural hp) with hlp0 | ⟨kp, hkp, hlp_eq⟩
    · have hp0 : p = (∅ : TarskiSet.{u}) := by
        have hdom : RELAT_1.dom p = (∅ : TarskiSet.{u}) := by
          rw [← FINSEQ_1.def3 hp, hlp0, seg_zero_eq]
        exact RELAT_1.th41 hp.1.1 (Or.inl hdom)
      rw [hp0, (FINSEQ_1.th34 hq).2] at heq
      exact Or.inr ⟨hp0, heq.symm⟩
    · have hq0 : q = (∅ : TarskiSet.{u}) := by
        rcases NAT_1.th6 (FINSEQ_1.len_isNatural hq) with hlq0 | ⟨kq, hkq, hlq_eq⟩
        · have hdom : RELAT_1.dom q = (∅ : TarskiSet.{u}) := by
            rw [← FINSEQ_1.def3 hq, hlq0, seg_zero_eq]
          exact RELAT_1.th41 hq.1.1 (Or.inl hdom)
        · exfalso
          have hge1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := by
            rw [hlp_eq]; exact XREAL_1.th31 (nat_isReal hkp) one_isReal (NAT_1.th2 hkp)
          have hge2 : FUNCT_3.one ≤ᵉ FINSEQ_1.len q := by
            rw [hlq_eq]; exact XREAL_1.th31 (nat_isReal hkq) one_isReal (NAT_1.th2 hkq)
          have hsum : XCMPLX_1.two ≤ᵉ (FINSEQ_1.len p +ᶜ FINSEQ_1.len q) := by
            rw [two_eq_one_add_one]
            exact XREAL_1.th7 one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))
              one_isReal (nat_isReal (FINSEQ_1.len_isNatural hq)) hge1 hge2
          rw [hlen] at hsum
          have h12 : FUNCT_3.one <ᵉ XCMPLX_1.two := by
            rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one
          exact h12.2 (le_antisymm one_isReal (nat_isReal two_isNatural) h12.1 hsum)
      rw [hq0, (FINSEQ_1.th34 hp).1] at heq
      exact Or.inl ⟨heq.symm, hq0⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ((FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence x)).1).symm
    · exact ((FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence x)).2).symm

/-! ## Structures `DTConstrStr` and `GrammarStr` -/

/-- Mizar `LANG1`: `struct (1-sorted) DTConstrStr (# carrier -> set, Rules -> Relation of carrier, carrier* #)`. -/
structure DTConstrStr extends STRUCT_0.OneSorted.{u} where
  Rules : TarskiSet.{u}
  Rules_isRel : RELSET_1.isRelationOf Rules carrier (FINSEQ_1.finSeqs carrier)

/-- Existence registration: there exists a `non empty DTConstrStr`. -/
theorem DTConstrStr_nonempty_exists :
    ∃ G : DTConstrStr.{u}, G.carrier ≠ (∅ : TarskiSet.{u}) := by
  let A : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  have hA0 : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hA0)
  exact ⟨DTConstrStr.mk (STRUCT_0.OneSorted.mk A) ∅ (fun _ h => (not_mem_empty _ h).elim), hAne⟩

/-- Mizar `LANG1`: `struct (DTConstrStr) GrammarStr (# carrier, InitialSym, Rules #)`. -/
structure GrammarStr extends DTConstrStr.{u} where
  InitialSym : TarskiSet.{u}
  InitialSym_isElem : SUBSET_1.isElement InitialSym carrier

/-- Existence registration: there exists a `non empty GrammarStr`. -/
theorem GrammarStr_nonempty_exists :
    ∃ G : GrammarStr.{u}, G.carrier ≠ (∅ : TarskiSet.{u}) := by
  let A : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  have hA0 : (∅ : TarskiSet.{u}) ∈ A := (TARSKI.def1 _ _).mpr rfl
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hA0)
  have hElem : SUBSET_1.isElement (∅ : TarskiSet.{u}) A :=
    Or.inr ⟨fun h0 => ((XBOOLE_0.def1 _).mp h0 ⟨∅, hA0⟩), hA0⟩
  exact ⟨GrammarStr.mk (DTConstrStr.mk (STRUCT_0.OneSorted.mk A) ∅
    (fun _ h => (not_mem_empty _ h).elim)) ∅ hElem, hAne⟩

/-- Mode `Symbol of G`. -/
def isSymbol (G : DTConstrStr.{u}) (s : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement s G.carrier

/-- Mode `String of G`. -/
def isString (G : DTConstrStr.{u}) (n : TarskiSet.{u}) : Prop :=
  n ∈ FINSEQ_1.finSeqs G.carrier

/-! ## `Def1`–`Def4` and `Th1`–`Th5`: Productions, Terminals, String Derivation -/

/-- Mizar `LANG1:def 1`: `s ==> n` iff `[s, n] ∈ the Rules of G`. -/
def symDerives (G : DTConstrStr.{u}) (s n : TarskiSet.{u}) : Prop :=
  TARSKI.pair s n ∈ G.Rules

theorem def1 (G : DTConstrStr.{u}) (s n : TarskiSet.{u}) :
    symDerives G s n ↔ TARSKI.pair s n ∈ G.Rules := Iff.rfl

/-- Mizar `LANG1:def 2`: `Terminals G = {s ∈ G : ¬ ∃ n, FinSequence n ∧ s ==> n}`. -/
noncomputable def Terminals (G : DTConstrStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep G.carrier (fun s => ¬ ∃ n, FINSEQ_1.isFinSequence n ∧ symDerives G s n)

theorem def2 (G : DTConstrStr.{u}) (s : TarskiSet.{u}) :
    s ∈ Terminals G ↔ s ∈ G.carrier ∧ ¬ ∃ n, FINSEQ_1.isFinSequence n ∧ symDerives G s n :=
  AXIOMS.sep_iff _ _ _

/-- Mizar `LANG1:def 3`: `NonTerminals G = {s ∈ G : ∃ n, FinSequence n ∧ s ==> n}`. -/
noncomputable def NonTerminals (G : DTConstrStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep G.carrier (fun s => ∃ n, FINSEQ_1.isFinSequence n ∧ symDerives G s n)

theorem def3 (G : DTConstrStr.{u}) (s : TarskiSet.{u}) :
    s ∈ NonTerminals G ↔ s ∈ G.carrier ∧ ∃ n, FINSEQ_1.isFinSequence n ∧ symDerives G s n :=
  AXIOMS.sep_iff _ _ _

/-- Mizar `LANG1:1`: `Terminals(G) ∪ NonTerminals(G) = the carrier of G`. -/
theorem th1 (G : DTConstrStr.{u}) :
    Terminals G ∪ NonTerminals G = G.carrier := by
  apply TARSKI.extensionality; intro s
  rw [XBOOLE_0.def3, def2, def3]
  constructor
  · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  · intro hs
    by_cases h : ∃ n, FINSEQ_1.isFinSequence n ∧ symDerives G s n
    · exact Or.inr ⟨hs, h⟩
    · exact Or.inl ⟨hs, h⟩

/-- Mizar `LANG1:def 4`: string derivation `n ==> m`. -/
def strDerives (G : DTConstrStr.{u}) (n m : TarskiSet.{u}) : Prop :=
  ∃ n1 n2 n3 s, isString G n1 ∧ isString G n2 ∧ isString G n3 ∧ s ∈ G.carrier ∧
    n = (n1 ^ᶠ FINSEQ_1.singletonSeq s) ^ᶠ n2 ∧
    m = (n1 ^ᶠ n3) ^ᶠ n2 ∧
    symDerives G s n3

theorem def4 (G : DTConstrStr.{u}) (n m : TarskiSet.{u}) :
    strDerives G n m ↔
      ∃ n1 n2 n3 s, isString G n1 ∧ isString G n2 ∧ isString G n3 ∧ s ∈ G.carrier ∧
        n = (n1 ^ᶠ FINSEQ_1.singletonSeq s) ^ᶠ n2 ∧
        m = (n1 ^ᶠ n3) ^ᶠ n2 ∧
        symDerives G s n3 :=
  Iff.rfl

/-- Mizar `LANG1:2`: `s ==> n → n1 ^ <*s*> ^ n2 ==> n1 ^ n ^ n2`. -/
theorem th2 {G : DTConstrStr.{u}} {s n n1 n2 : TarskiSet.{u}}
    (hs : s ∈ G.carrier) (hn : isString G n) (hn1 : isString G n1) (hn2 : isString G n2)
    (h : symDerives G s n) :
    strDerives G ((n1 ^ᶠ FINSEQ_1.singletonSeq s) ^ᶠ n2) ((n1 ^ᶠ n) ^ᶠ n2) :=
  ⟨n1, n2, n, s, hn1, hn2, hn, hs, rfl, rfl, h⟩

/-- Mizar `LANG1:3` (`Th3`): `s ==> n → <*s*> ==> n`. -/
theorem th3 {G : DTConstrStr.{u}} {s n : TarskiSet.{u}}
    (hs : s ∈ G.carrier) (hn : isString G n) (h : symDerives G s n) :
    strDerives G (FINSEQ_1.singletonSeq s) n := by
  have h0 : isString G (∅ : TarskiSet.{u}) := empty_mem_finSeqs G.carrier
  have hsfs := FINSEQ_1.singletonSeq_isFinSequence s
  have hnfs := ((FINSEQ_1.def11 G.carrier n).mp hn).1
  refine ⟨∅, ∅, n, s, h0, h0, hn, hs, ?_, ?_, h⟩
  · rw [(FINSEQ_1.th34 hsfs).2, (FINSEQ_1.th34 hsfs).1]
  · rw [(FINSEQ_1.th34 hnfs).2, (FINSEQ_1.th34 hnfs).1]

/-- Mizar `LANG1:4` (`Th4`): `<*s*> ==> n → s ==> n`. -/
theorem th4 {G : DTConstrStr.{u}} {s n : TarskiSet.{u}}
    (h : strDerives G (FINSEQ_1.singletonSeq s) n) :
    symDerives G s n := by
  rcases h with ⟨n1, n2, n3, s', hn1, hn2, hn3, _, heq1, heq2, hder⟩
  have h1f := ((FINSEQ_1.def11 G.carrier n1).mp hn1).1
  have h2f := ((FINSEQ_1.def11 G.carrier n2).mp hn2).1
  have h3f := ((FINSEQ_1.def11 G.carrier n3).mp hn3).1
  have hsf := FINSEQ_1.singletonSeq_isFinSequence s'
  have hc1 := FINSEQ_1.concat_isFinSequence h1f hsf
  rcases (singletonSeq_eq_concat_iff hc1 h2f).mp heq1 with ⟨hL, h20⟩ | ⟨hL0, _⟩
  · rcases (singletonSeq_eq_concat_iff h1f hsf).mp hL.symm with ⟨_, hs0⟩ | ⟨h10, hseq⟩
    · exfalso
      have hm : TARSKI.pair FUNCT_3.one s' ∈ FINSEQ_1.singletonSeq s' := by
        have hd : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq s') := by
          rw [((FINSEQ_1.th38 hsf).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
        exact (FUNCT_1.th1 hsf.1.2).mpr ⟨hd, ((FINSEQ_1.th40 hsf).mp rfl).2.symm⟩
      rw [hs0] at hm; exact not_mem_empty _ hm
    · have hss : s = s' := by
        have hv1 := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence s)).mp rfl).2
        have hv2 := ((FINSEQ_1.th40 hsf).mp rfl).2
        rw [← hv1, ← hv2, hseq]
      rw [h10, h20, (FINSEQ_1.th34 h3f).2, (FINSEQ_1.th34 h3f).1] at heq2
      rw [hss, heq2]; exact hder
  · exfalso
    have hs0 := ((concat_eq_empty_iff h1f hsf).mp hL0).2
    have hm : TARSKI.pair FUNCT_3.one s' ∈ FINSEQ_1.singletonSeq s' := by
      have hd : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq s') := by
        rw [((FINSEQ_1.th38 hsf).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
      exact (FUNCT_1.th1 hsf.1.2).mpr ⟨hd, ((FINSEQ_1.th40 hsf).mp rfl).2.symm⟩
    rw [hs0] at hm; exact not_mem_empty _ hm

/-- Mizar `LANG1:5` (`Th5`): `n1 ==> n2 → (n ^ n1 ==> n ^ n2) ∧ (n1 ^ n ==> n2 ^ n)`. -/
theorem th5 {G : DTConstrStr.{u}} {n n1 n2 : TarskiSet.{u}}
    (hn : isString G n) (h : strDerives G n1 n2) :
    strDerives G (n ^ᶠ n1) (n ^ᶠ n2) ∧ strDerives G (n1 ^ᶠ n) (n2 ^ᶠ n) := by
  rcases h with ⟨a, b, c, s, ha, hb, hc, hs, rfl, rfl, hder⟩
  have hnf := ((FINSEQ_1.def11 G.carrier n).mp hn).1
  have haf := ((FINSEQ_1.def11 G.carrier a).mp ha).1
  have hbf := ((FINSEQ_1.def11 G.carrier b).mp hb).1
  have hcf := ((FINSEQ_1.def11 G.carrier c).mp hc).1
  have hsf := FINSEQ_1.singletonSeq_isFinSequence s
  constructor
  · refine ⟨n ^ᶠ a, b, c, s, concat_mem_finSeqs hn ha, hb, hc, hs, ?_, ?_, hder⟩
    · rw [← FINSEQ_1.th32 hnf (FINSEQ_1.concat_isFinSequence haf hsf) hbf,
          ← FINSEQ_1.th32 hnf haf hsf]
    · rw [← FINSEQ_1.th32 hnf (FINSEQ_1.concat_isFinSequence haf hcf) hbf,
          ← FINSEQ_1.th32 hnf haf hcf]
  · refine ⟨a, b ^ᶠ n, c, s, ha, concat_mem_finSeqs hb hn, hc, hs, ?_, ?_, hder⟩
    · rw [FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence haf hsf) hbf hnf]
    · rw [FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence haf hcf) hbf hnf]

/-! ## `Def5`–`Def6` and `Th6`–`Th9`: Derivability and Language -/

/-- Mizar `LANG1:def 5`: `m is_derivable_from n`. -/
def isDerivableFrom (G : DTConstrStr.{u}) (m n : TarskiSet.{u}) : Prop :=
  ∃ p, FINSEQ_1.isFinSequence p ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len p ∧
    FUNCT_1.apply p FUNCT_3.one = n ∧ FUNCT_1.apply p (FINSEQ_1.len p) = m ∧
    ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ FINSEQ_1.len p →
      ∃ a b, isString G a ∧ isString G b ∧
        FUNCT_1.apply p i = a ∧ FUNCT_1.apply p (i +ᶜ FUNCT_3.one) = b ∧
        strDerives G a b

theorem def5 (G : DTConstrStr.{u}) (m n : TarskiSet.{u}) :
    isDerivableFrom G m n ↔
      ∃ p, FINSEQ_1.isFinSequence p ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len p ∧
        FUNCT_1.apply p FUNCT_3.one = n ∧ FUNCT_1.apply p (FINSEQ_1.len p) = m ∧
        ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ FINSEQ_1.len p →
          ∃ a b, isString G a ∧ isString G b ∧
            FUNCT_1.apply p i = a ∧ FUNCT_1.apply p (i +ᶜ FUNCT_3.one) = b ∧
            strDerives G a b :=
  Iff.rfl

/-- Mizar `LANG1:6` (`Th6`): `n is_derivable_from n`. -/
theorem th6 (G : DTConstrStr.{u}) (n : TarskiSet.{u}) :
    isDerivableFrom G n n := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence n
  have h40 := (FINSEQ_1.th40 hs).mp rfl
  refine ⟨FINSEQ_1.singletonSeq n, hs, h40.1.symm ▸ XXREAL_0.le_refl (rE one_isReal),
    h40.2, h40.1.symm ▸ h40.2, fun i hi h1i hilt => ?_⟩
  rw [h40.1] at hilt
  exact absurd (le_antisymm (nat_isReal hi) one_isReal hilt.1 h1i) hilt.2

/-- Mizar `LANG1:7` (`Th7`): `n ==> m → m is_derivable_from n`. -/
theorem th7 {G : DTConstrStr.{u}} {n m : TarskiSet.{u}}
    (hn : isString G n) (hm : isString G m) (h : strDerives G n m) :
    isDerivableFrom G m n := by
  have hp : FINSEQ_1.isFinSequence (FINSEQ_1.pairSeq n m) :=
    FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n)
      (FINSEQ_1.singletonSeq_isFinSequence m)
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have h12 : FUNCT_3.one ≤ᵉ CARD_1.num2 :=
    num2_eq_one_add_one.symm ▸ (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1
  refine ⟨FINSEQ_1.pairSeq n m, hp, h44.1.symm ▸ h12, h44.2.1, h44.1.symm ▸ h44.2.2,
    fun i hi h1i hilt => ?_⟩
  rw [h44.1, num2_eq_one_add_one] at hilt
  have hi1 : i = FUNCT_3.one :=
    le_antisymm (nat_isReal hi) one_isReal ((NAT_1.th13 hi one_isNatural).mp hilt) h1i
  rw [hi1, ← num2_eq_one_add_one]
  exact ⟨n, m, hn, hm, h44.2.1, h44.2.2, h⟩

/-- Helper: induction along a derivation sequence `m is_derivable_from n`. -/
theorem isDerivableFrom_ind {G : DTConstrStr.{u}} {P : TarskiSet.{u} → Prop} {n m : TarskiSet.{u}}
    (h0 : P n)
    (hstep : ∀ a b, isString G a → isString G b → P a → strDerives G a b → P b)
    (hder : isDerivableFrom G m n) : P m := by
  rcases hder with ⟨p, hpfs, hlen1, hp1, hplen, hsteps⟩
  have hP := NAT_1.sch_NatInd
    (P := fun k => ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len p →
      i = k +ᶜ FUNCT_3.one → P (FUNCT_1.apply p i))
    (fun i _ _ _ hi => by rw [hi, zero_add one_isComplex, hp1]; exact h0)
    (fun k hk ih i hi _ hile heq => by
      have hk1N := NAT_1.add_isNatural hk one_isNatural
      have h1k1 : FUNCT_3.one ≤ᵉ (k +ᶜ FUNCT_3.one) :=
        XREAL_1.th31 (nat_isReal hk) one_isReal (NAT_1.th2 hk)
      have hk1lt : (k +ᶜ FUNCT_3.one) <ᵉ FINSEQ_1.len p :=
        lt_of_lt_of_le (nat_isReal hk1N) (nat_isReal hi)
          (nat_isReal (FINSEQ_1.len_isNatural hpfs))
          (heq ▸ XREAL_1.th29 one_isReal (nat_isReal hk1N) zero_lt_one) hile
      have hPk : P (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) :=
        ih (k +ᶜ FUNCT_3.one) hk1N h1k1 hk1lt.1 rfl
      rcases hsteps (k +ᶜ FUNCT_3.one) hk1N h1k1 hk1lt with ⟨a, b, ha, hb, hpa, hpb, hab⟩
      rw [heq, hpb]
      exact hstep a b ha hb (hpa ▸ hPk) hab)
  rcases NAT_1.th6 (FINSEQ_1.len_isNatural hpfs) with h0len | ⟨k, hk, hkeq⟩
  · rw [h0len] at hlen1
    exact absurd (le_antisymm one_isReal zero_isReal hlen1 zero_lt_one.1) zero_ne_one.symm
  · rw [← hplen]
    exact hP k hk (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hpfs) hlen1
      (XXREAL_0.le_refl (rE (nat_isReal (FINSEQ_1.len_isNatural hpfs)))) hkeq

/-- Helper: appending a single derivation step to a derivation sequence. -/
private theorem isDerivableFrom_snoc {G : DTConstrStr.{u}} {n a b : TarskiSet.{u}}
    (hna : isDerivableFrom G a n) (ha : isString G a) (hb : isString G b)
    (hab : strDerives G a b) : isDerivableFrom G b n := by
  rcases hna with ⟨p, hpfs, hlen1, hp1, hplen, hsteps⟩
  let q := p ^ᶠ FINSEQ_1.singletonSeq b
  have hsb := FINSEQ_1.singletonSeq_isFinSequence b
  have hqfs := FINSEQ_1.concat_isFinSequence hpfs hsb
  have hqlen : FINSEQ_1.len q = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hpfs hsb, ((FINSEQ_1.th40 hsb).mp rfl).1]
  have hqlen1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len q := by
    rw [hqlen]
    exact le_trans one_isReal (nat_isReal (FINSEQ_1.len_isNatural hpfs))
      (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural))
      hlen1 (XREAL_1.th29 one_isReal (nat_isReal (FINSEQ_1.len_isNatural hpfs)) zero_lt_one).1
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom p :=
    (FINSEQ_1.def3 hpfs) ▸ (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (rE one_isReal), hlen1⟩
  have hq1 : FUNCT_1.apply q FUNCT_3.one = n := by
    rw [(FINSEQ_1.def7 hpfs hsb).2.1 FUNCT_3.one h1dom, hp1]
  have h1sdom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq b) := by
    rw [((FINSEQ_1.th38 hsb).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have hqlast : FUNCT_1.apply q (FINSEQ_1.len q) = b := by
    rw [hqlen, (FINSEQ_1.def7 hpfs hsb).2.2 FUNCT_3.one h1sdom, ((FINSEQ_1.th40 hsb).mp rfl).2]
  refine ⟨q, hqfs, hqlen1, hq1, hqlast, fun i hi h1i hilt => ?_⟩
  rw [hqlen] at hilt
  have hile : i ≤ᵉ FINSEQ_1.len p := (NAT_1.th13 hi (FINSEQ_1.len_isNatural hpfs)).mp hilt
  have hidom : i ∈ RELAT_1.dom p :=
    (FINSEQ_1.def3 hpfs) ▸ (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  by_cases heq : i = FINSEQ_1.len p
  · rw [heq]
    have hqi : FUNCT_1.apply q (FINSEQ_1.len p) = a := by
      rw [(FINSEQ_1.def7 hpfs hsb).2.1 (FINSEQ_1.len p) (heq ▸ hidom), hplen]
    have hqi1 : FUNCT_1.apply q (FINSEQ_1.len p +ᶜ FUNCT_3.one) = b := by
      rw [← hqlen]; exact hqlast
    exact ⟨a, b, ha, hb, hqi, hqi1, hab⟩
  · have hiltp : i <ᵉ FINSEQ_1.len p := ⟨hile, heq⟩
    have hi1N := NAT_1.add_isNatural hi one_isNatural
    have hi1le : (i +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len p := by
      rcases NAT_1.th6 (FINSEQ_1.len_isNatural hpfs) with h0 | ⟨k, hk, hkeq⟩
      · rw [h0] at hiltp
        exact absurd (le_antisymm (nat_isReal hi) zero_isReal hiltp.1 (NAT_1.th2 hi)) hiltp.2
      · rw [hkeq] at hiltp ⊢
        exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal hk) one_isReal).mp ((NAT_1.th13 hi hk).mp hiltp)
    have hi1dom : (i +ᶜ FUNCT_3.one) ∈ RELAT_1.dom p :=
      (FINSEQ_1.def3 hpfs) ▸ (FINSEQ_1.th1 hi1N).mpr
        ⟨XREAL_1.th31 (nat_isReal hi) one_isReal (NAT_1.th2 hi), hi1le⟩
    rcases hsteps i hi h1i hiltp with ⟨a', b', ha', hb', hpa', hpb', hab'⟩
    exact ⟨a', b', ha', hb',
      by rw [(FINSEQ_1.def7 hpfs hsb).2.1 i hidom]; exact hpa',
      by rw [(FINSEQ_1.def7 hpfs hsb).2.1 _ hi1dom]; exact hpb', hab'⟩

/-- Mizar `LANG1:8` (`Th8`): transitivity of `isDerivableFrom`. -/
theorem th8 {G : DTConstrStr.{u}} {n1 n2 n3 : TarskiSet.{u}}
    (h12 : isDerivableFrom G n1 n2) (h23 : isDerivableFrom G n2 n3) :
    isDerivableFrom G n1 n3 :=
  isDerivableFrom_ind (P := fun x => isDerivableFrom G x n3) h23
    (fun _ _ ha hb hxa hab => isDerivableFrom_snoc hxa ha hb hab) h12

/-- Mizar `LANG1:def 6`: `Lang(G) = {a ∈ carrier* : rng a ⊆ Terminals G ∧ a is_derivable_from <*InitialSym*>}`. -/
noncomputable def Lang (G : GrammarStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FINSEQ_1.finSeqs G.carrier)
    (fun a => RELAT_1.rng a ⊆ Terminals G.toDTConstrStr ∧
      isDerivableFrom G.toDTConstrStr a (FINSEQ_1.singletonSeq G.InitialSym))

/-- Mizar `LANG1:9`: membership characterization of `Lang(G)`. -/
theorem th9 {G : GrammarStr.{u}} {n : TarskiSet.{u}} (hn : isString G.toDTConstrStr n) :
    n ∈ Lang G ↔
      RELAT_1.rng n ⊆ Terminals G.toDTConstrStr ∧
      isDerivableFrom G.toDTConstrStr n (FINSEQ_1.singletonSeq G.InitialSym) := by
  unfold Lang; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩


/-! ## `Def7`–`Def10` and `Th10`–`Th17`: Canonical Grammars -/

/-- Redefinition registration: `{a}` is a `Relation of D, E` for `a ∈ [:D, E:]`. -/
theorem singleton_isRelationOf {D E a : TarskiSet.{u}} (ha : a ∈ ZFMISC_1.product D E) :
    RELSET_1.isRelationOf (TARSKI.singleton a) D E := fun x hx => by
  rw [(TARSKI.def1 a x).mp hx]; exact ha

/-- Helper: `GrammarStr` extensionality. -/
private theorem GrammarStr_eq {G1 G2 : GrammarStr.{u}}
    (hc : G1.carrier = G2.carrier) (hi : G1.InitialSym = G2.InitialSym)
    (hr : G1.Rules = G2.Rules) : G1 = G2 := by
  cases G1 with
  | mk dt1 i1 hi1 =>
    cases G2 with
    | mk dt2 i2 hi2 =>
      cases dt1 with
      | mk os1 r1 hr1 =>
        cases dt2 with
        | mk os2 r2 hr2 =>
          cases os1; cases os2
          simp only at hc hi hr
          subst hc; subst hi; subst hr; rfl

/-- Mizar `LANG1:def 7`: `EmptyGrammar a`. -/
noncomputable def EmptyGrammar (a : TarskiSet.{u}) : GrammarStr.{u} where
  carrier := TARSKI.singleton a
  Rules := TARSKI.singleton (TARSKI.pair a (∅ : TarskiSet.{u}))
  Rules_isRel := singleton_isRelationOf
    ((ZFMISC_1.th87).mpr ⟨(TARSKI.def1 _ _).mpr rfl, empty_mem_finSeqs _⟩)
  InitialSym := a
  InitialSym_isElem := Or.inr ⟨fun h0 => (XBOOLE_0.def1 _).mp h0 ⟨a, (TARSKI.def1 _ _).mpr rfl⟩,
    (TARSKI.def1 _ _).mpr rfl⟩

theorem def7 (a : TarskiSet.{u}) :
    (EmptyGrammar a).carrier = TARSKI.singleton a ∧
    (EmptyGrammar a).InitialSym = a ∧
    (EmptyGrammar a).Rules = TARSKI.singleton (TARSKI.pair a (∅ : TarskiSet.{u})) :=
  ⟨rfl, rfl, rfl⟩

theorem EmptyGrammar_nonempty (a : TarskiSet.{u}) :
    (EmptyGrammar a).carrier ≠ (∅ : TarskiSet.{u}) := fun h =>
  not_mem_empty a (h ▸ (TARSKI.def1 _ _).mpr rfl)

/-- Mizar `LANG1:def 8`: `SingleGrammar(a, b)`. -/
noncomputable def SingleGrammar (a b : TarskiSet.{u}) : GrammarStr.{u} where
  carrier := TARSKI.upair a b
  Rules := TARSKI.singleton (TARSKI.pair a (FINSEQ_1.singletonSeq b))
  Rules_isRel := singleton_isRelationOf
    ((ZFMISC_1.th87).mpr ⟨(TARSKI.def2 _ _ _).mpr (Or.inl rfl),
      singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))⟩)
  InitialSym := a
  InitialSym_isElem := Or.inr ⟨fun h0 => (XBOOLE_0.def1 _).mp h0 ⟨a, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩,
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩

theorem def8 (a b : TarskiSet.{u}) :
    (SingleGrammar a b).carrier = TARSKI.upair a b ∧
    (SingleGrammar a b).InitialSym = a ∧
    (SingleGrammar a b).Rules = TARSKI.singleton (TARSKI.pair a (FINSEQ_1.singletonSeq b)) :=
  ⟨rfl, rfl, rfl⟩

theorem SingleGrammar_nonempty (a b : TarskiSet.{u}) :
    (SingleGrammar a b).carrier ≠ (∅ : TarskiSet.{u}) := fun h =>
  not_mem_empty a (h ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl))

/-- Mizar `LANG1:def 9`: `IterGrammar(a, b)`. -/
noncomputable def IterGrammar (a b : TarskiSet.{u}) : GrammarStr.{u} where
  carrier := TARSKI.upair a b
  Rules := TARSKI.upair (TARSKI.pair a (FINSEQ_1.pairSeq b a)) (TARSKI.pair a (∅ : TarskiSet.{u}))
  Rules_isRel := fun x hx => by
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · exact (ZFMISC_1.th87).mpr ⟨(TARSKI.def2 _ _ _).mpr (Or.inl rfl),
        pairSeq_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)) ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))⟩
    · exact (ZFMISC_1.th87).mpr ⟨(TARSKI.def2 _ _ _).mpr (Or.inl rfl), empty_mem_finSeqs _⟩
  InitialSym := a
  InitialSym_isElem := Or.inr ⟨fun h0 => (XBOOLE_0.def1 _).mp h0 ⟨a, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩,
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩

theorem def9 (a b : TarskiSet.{u}) :
    (IterGrammar a b).carrier = TARSKI.upair a b ∧
    (IterGrammar a b).InitialSym = a ∧
    (IterGrammar a b).Rules =
      TARSKI.upair (TARSKI.pair a (FINSEQ_1.pairSeq b a)) (TARSKI.pair a (∅ : TarskiSet.{u})) :=
  ⟨rfl, rfl, rfl⟩

theorem IterGrammar_nonempty (a b : TarskiSet.{u}) :
    (IterGrammar a b).carrier ≠ (∅ : TarskiSet.{u}) := fun h =>
  not_mem_empty a (h ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl))

/-- Mizar `LANG1:def 10`: `TotalGrammar D`. -/
noncomputable def TotalGrammarRules (D : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ORDINAL1.succ D) (FINSEQ_1.finSeqs (ORDINAL1.succ D)))
    (fun p => (∃ d, d ∈ D ∧ p = TARSKI.pair D (FINSEQ_1.pairSeq d D)) ∨
      p = TARSKI.pair D (∅ : TarskiSet.{u}))

noncomputable def TotalGrammar (D : TarskiSet.{u}) : GrammarStr.{u} where
  carrier := ORDINAL1.succ D
  Rules := TotalGrammarRules D
  Rules_isRel := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
  InitialSym := D
  InitialSym_isElem := Or.inr ⟨fun h0 => (XBOOLE_0.def1 _).mp h0
      ⟨D, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩,
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩

theorem def10 (D : TarskiSet.{u}) :
    (TotalGrammar D).carrier = ORDINAL1.succ D ∧
    (TotalGrammar D).InitialSym = D ∧
    ∀ p, p ∈ (TotalGrammar D).Rules ↔
      (∃ d, d ∈ D ∧ p = TARSKI.pair D (FINSEQ_1.pairSeq d D)) ∨
      p = TARSKI.pair D (∅ : TarskiSet.{u}) := by
  refine ⟨rfl, rfl, fun p => ?_⟩
  change p ∈ TotalGrammarRules D ↔ _
  unfold TotalGrammarRules; rw [AXIOMS.sep_iff]
  have hDs : D ∈ ORDINAL1.succ D := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨d, hd, rfl⟩ | rfl
  · have hds : d ∈ ORDINAL1.succ D := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hd)
    exact (ZFMISC_1.th87).mpr ⟨hDs, pairSeq_mem_finSeqs hds hDs⟩
  · exact (ZFMISC_1.th87).mpr ⟨hDs, empty_mem_finSeqs _⟩

theorem TotalGrammar_nonempty (D : TarskiSet.{u}) :
    (TotalGrammar D).carrier ≠ (∅ : TarskiSet.{u}) := fun h =>
  not_mem_empty D (h ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))

/-- Mizar `LANG1:10` (`Th10`): `Terminals (EmptyGrammar a) = ∅`. -/
theorem th10 (a : TarskiSet.{u}) :
    Terminals (EmptyGrammar a).toDTConstrStr = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [def2]
  refine ⟨fun ⟨hx, hno⟩ => ?_, fun hx => (not_mem_empty x hx).elim⟩
  have hxa : x = a := (TARSKI.def1 a x).mp hx
  exfalso; apply hno
  exact ⟨∅, FINSEQ_1.empty_isFinSequence, hxa ▸ (TARSKI.def1 _ _).mpr rfl⟩

/-- Mizar `LANG1:11` (`Th11`): `Lang (EmptyGrammar a) = {∅}`. -/
theorem th11 (a : TarskiSet.{u}) :
    Lang (EmptyGrammar a) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def1]
  constructor
  · intro hx
    have hxfs : isString (EmptyGrammar a).toDTConstrStr x := ((AXIOMS.sep_iff _ _ _).mp hx).1
    have hrng : RELAT_1.rng x ⊆ (∅ : TarskiSet.{u}) := by
      rw [← th10 a]; exact ((th9 hxfs).mp hx).1
    have hr0 : RELAT_1.rng x = (∅ : TarskiSet.{u}) :=
      TARSKI.extensionality fun y => ⟨fun hy => hrng y hy, fun hy => (not_mem_empty y hy).elim⟩
    exact RELAT_1.th41 ((FINSEQ_1.def11 _ x).mp hxfs).1.1.1 (Or.inr hr0)
  · rintro rfl
    have h0s : isString (EmptyGrammar a).toDTConstrStr (∅ : TarskiSet.{u}) := empty_mem_finSeqs _
    apply (th9 h0s).mpr
    refine ⟨fun y hy => (not_mem_empty y (by rwa [rng_empty_eq] at hy)).elim, ?_⟩
    exact th7 (singleton_mem_finSeqs ((TARSKI.def1 _ _).mpr rfl)) h0s
      (th3 ((TARSKI.def1 _ _).mpr rfl) h0s ((TARSKI.def1 _ _).mpr rfl))

/-- Mizar `LANG1:12` (`Th12`): `a ≠ b → Terminals (SingleGrammar a b) = {b}`. -/
theorem th12 {a b : TarskiSet.{u}} (hab : a ≠ b) :
    Terminals (SingleGrammar a b).toDTConstrStr = TARSKI.singleton b := by
  apply TARSKI.extensionality; intro x
  rw [def2, TARSKI.def1]
  constructor
  · rintro ⟨hx, hno⟩
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · exfalso; exact hno ⟨FINSEQ_1.singletonSeq b, FINSEQ_1.singletonSeq_isFinSequence b,
        (TARSKI.def1 _ _).mpr rfl⟩
    · rfl
  · rintro rfl
    refine ⟨(TARSKI.def2 _ _ _).mpr (Or.inr rfl), fun ⟨_, _, hder⟩ => ?_⟩
    exact hab (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp hder)).1.symm

/-- Mizar `LANG1:13`: `a ≠ b → Lang (SingleGrammar a b) = {<*b*>}`. -/
theorem th13 {a b : TarskiSet.{u}} (hab : a ≠ b) :
    Lang (SingleGrammar a b) = TARSKI.singleton (FINSEQ_1.singletonSeq b) := by
  let G := SingleGrammar a b
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def1]
  constructor
  · intro hx
    have hxfs : isString G.toDTConstrStr x := ((AXIOMS.sep_iff _ _ _).mp hx).1
    rcases (th9 hxfs).mp hx with ⟨hrng, hder⟩
    have hinv : x = FINSEQ_1.singletonSeq a ∨ x = FINSEQ_1.singletonSeq b :=
      isDerivableFrom_ind (P := fun z => z = FINSEQ_1.singletonSeq a ∨ z = FINSEQ_1.singletonSeq b)
        (Or.inl rfl)
        (fun u v _ _ hu huv => by
          rcases hu with rfl | rfl
          · have hsym := th4 huv
            have heq := TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp hsym)
            exact Or.inr heq.2
          · have hsym := th4 huv
            exact absurd (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp hsym)).1.symm hab)
        hder
    rcases hinv with rfl | rfl
    · exfalso
      have ha_rng : a ∈ RELAT_1.rng (FINSEQ_1.singletonSeq a) := by
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2]
        exact (TARSKI.def1 _ _).mpr rfl
      have ha_term := hrng a ha_rng
      rw [th12 hab] at ha_term
      exact hab ((TARSKI.def1 _ _).mp ha_term)
    · rfl
  · rintro rfl
    have hsb : isString G.toDTConstrStr (FINSEQ_1.singletonSeq b) :=
      singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
    have hsa : isString G.toDTConstrStr (FINSEQ_1.singletonSeq a) :=
      singleton_mem_finSeqs ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
    apply (th9 hsb).mpr
    refine ⟨?_, th7 hsa hsb (th3 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)) hsb ((TARSKI.def1 _ _).mpr rfl))⟩
    rw [th12 hab, ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence b)).mp rfl).2]

/-- Mizar `LANG1:14` (`Th14`): `a ≠ b → Terminals (IterGrammar a b) = {b}`. -/
theorem th14 {a b : TarskiSet.{u}} (hab : a ≠ b) :
    Terminals (IterGrammar a b).toDTConstrStr = TARSKI.singleton b := by
  apply TARSKI.extensionality; intro x
  rw [def2, TARSKI.def1]
  constructor
  · rintro ⟨hx, hno⟩
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · exfalso; exact hno ⟨∅, FINSEQ_1.empty_isFinSequence,
        (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
    · rfl
  · rintro rfl
    refine ⟨(TARSKI.def2 _ _ _).mpr (Or.inr rfl), fun ⟨_, _, hder⟩ => ?_⟩
    rcases (TARSKI.def2 _ _ _).mp hder with h1 | h2
    · exact hab (TARSKI.pair_inj.mp h1).1.symm
    · exact hab (TARSKI.pair_inj.mp h2).1.symm

/-- Helper: in `TotalGrammar D` (or `IterGrammar a b`), every `x ∈ D*` is derivable from `<*S*>`. -/
private theorem derive_all_star {G : GrammarStr.{u}} {D : TarskiSet.{u}}
    (hDsub : D ⊆ G.carrier) (hS : G.InitialSym ∈ G.carrier)
    (hstep : ∀ d, d ∈ D → symDerives G.toDTConstrStr G.InitialSym (FINSEQ_1.pairSeq d G.InitialSym))
    (hstop : symDerives G.toDTConstrStr G.InitialSym (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.finSeqs D) :
    isDerivableFrom G.toDTConstrStr x (FINSEQ_1.singletonSeq G.InitialSym) := by
  -- Prove by induction on len x that x ^ <*S*> is derivable from <*S*>, then erase <*S*>.
  have hxG : isString G.toDTConstrStr x := FINSEQ_1.th62 hDsub x hx
  have hSstr : isString G.toDTConstrStr (FINSEQ_1.singletonSeq G.InitialSym) :=
    singleton_mem_finSeqs hS
  have hP := NAT_1.sch_NatInd
    (P := fun k => ∀ y, y ∈ FINSEQ_1.finSeqs D → FINSEQ_1.len y = k →
      isDerivableFrom G.toDTConstrStr (y ^ᶠ FINSEQ_1.singletonSeq G.InitialSym)
        (FINSEQ_1.singletonSeq G.InitialSym))
    (fun y hy hlen0 => by
      have hyfs := ((FINSEQ_1.def11 D y).mp hy).1
      have hy0 : y = (∅ : TarskiSet.{u}) := by
        have hdom : RELAT_1.dom y = (∅ : TarskiSet.{u}) := by
          rw [← FINSEQ_1.def3 hyfs, hlen0, seg_zero_eq]
        exact RELAT_1.th41 hyfs.1.1 (Or.inl hdom)
      rw [hy0, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence G.InitialSym)).2]
      exact th6 G.toDTConstrStr _)
    (fun k hk ih y hy hlen => by
      have hyfs := (FINSEQ_1.def11 D y).mp hy
      have hk1N := NAT_1.add_isNatural hk one_isNatural
      -- Split y = y1 ^ <*d*> where y1 = y | Seg k and d = y.(k+1)
      let y1 := RELAT_1.restrict y (FINSEQ_1.Seg k)
      have hrel1 : RELAT_1.isRelation y1 := RELAT_1.restrict_isRelation y _
      have hfun1 : FUNCT_1.isFunctionLike y1 := FUNCT_1.restrict_isFunctionLike hyfs.1.1.2
      have hseg_sub : FINSEQ_1.Seg k ⊆ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := fun i hi => by
        rcases (FINSEQ_1.def1 _ _).mp hi with ⟨hiN, h1i, hik⟩
        exact (FINSEQ_1.th1 hiN).mpr ⟨h1i, le_trans (nat_isReal hiN) (nat_isReal hk) (nat_isReal hk1N)
          hik (XREAL_1.th29 one_isReal (nat_isReal hk) zero_lt_one).1⟩
      have hdom1 : RELAT_1.dom y1 = FINSEQ_1.Seg k := by
        rw [RELAT_1.th61, ← FINSEQ_1.def3 hyfs.1, hlen, XBOOLE_0.inter_comm]
        exact XBOOLE_1.th28 hseg_sub
      have hy1fs : FINSEQ_1.isFinSequence y1 := ⟨⟨hrel1, hfun1⟩, k, hk, hdom1⟩
      have hy1len : FINSEQ_1.len y1 = k :=
        FINSEQ_1.th6 (FINSEQ_1.len_isNatural hy1fs) hk ((FINSEQ_1.def3 hy1fs).trans hdom1)
      have hy1mem : y1 ∈ FINSEQ_1.finSeqs D :=
        (FINSEQ_1.def11 D y1).mpr ⟨hy1fs, XBOOLE_1.th1 RELAT_1.th70 hyfs.2⟩
      have hk1dom : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom y := by
        rw [← FINSEQ_1.def3 hyfs.1, hlen]
        exact (FINSEQ_1.th1 hk1N).mpr ⟨XREAL_1.th31 (nat_isReal hk) one_isReal (NAT_1.th2 hk),
          XXREAL_0.le_refl (rE (nat_isReal hk1N))⟩
      let d := FUNCT_1.apply y (k +ᶜ FUNCT_3.one)
      have hdD : d ∈ D := hyfs.2 d ((FUNCT_1.def3 hyfs.1.1.2).mpr ⟨_, hk1dom, rfl⟩)
      have hsd := FINSEQ_1.singletonSeq_isFinSequence d
      have hy_eq : y = y1 ^ᶠ FINSEQ_1.singletonSeq d := by
        have hclen : FINSEQ_1.len (y1 ^ᶠ FINSEQ_1.singletonSeq d) = k +ᶜ FUNCT_3.one := by
          rw [FINSEQ_1.th22 hy1fs hsd, hy1len, ((FINSEQ_1.th40 hsd).mp rfl).1]
        refine FINSEQ_1.th14 hyfs.1 (FINSEQ_1.concat_isFinSequence hy1fs hsd) (hlen.trans hclen.symm)
          fun i hi h1i hile => ?_
        rw [hlen] at hile
        by_cases heq : i = k +ᶜ FUNCT_3.one
        · rw [heq]
          have h1sdom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq d) := by
            rw [((FINSEQ_1.th38 hsd).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
          rw [← hy1len, (FINSEQ_1.def7 hy1fs hsd).2.2 FUNCT_3.one h1sdom, ((FINSEQ_1.th40 hsd).mp rfl).2, hy1len]
        · have hik : i ≤ᵉ k := (NAT_1.th13 hi hk).mp ⟨hile, heq⟩
          have hiseg : i ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hi).mpr ⟨h1i, hik⟩
          have hidom1 : i ∈ RELAT_1.dom y1 := hdom1.symm ▸ hiseg
          rw [(FINSEQ_1.def7 hy1fs hsd).2.1 i hidom1, FUNCT_1.th49 hyfs.1.1.2 hiseg]
      have hih := ih y1 hy1mem hy1len
      have hy1G : isString G.toDTConstrStr y1 := FINSEQ_1.th62 hDsub y1 hy1mem
      have hdS : isString G.toDTConstrStr (FINSEQ_1.pairSeq d G.InitialSym) :=
        pairSeq_mem_finSeqs (hDsub d hdD) hS
      have hstep1 : strDerives G.toDTConstrStr
          (y1 ^ᶠ FINSEQ_1.singletonSeq G.InitialSym)
          (y1 ^ᶠ FINSEQ_1.pairSeq d G.InitialSym) :=
        (th5 hy1G (th3 hS hdS (hstep d hdD))).1
      have hassoc : y1 ^ᶠ FINSEQ_1.pairSeq d G.InitialSym =
          y ^ᶠ FINSEQ_1.singletonSeq G.InitialSym := by
        rw [hy_eq]; exact (FINSEQ_1.th32 hy1fs hsd (FINSEQ_1.singletonSeq_isFinSequence G.InitialSym)).symm
      rw [← hassoc]
      exact isDerivableFrom_snoc hih (concat_mem_finSeqs hy1G hSstr) (concat_mem_finSeqs hy1G hdS) hstep1)
  have hxS := hP (FINSEQ_1.len x) (FINSEQ_1.len_isNatural ((FINSEQ_1.def11 D x).mp hx).1) x hx rfl
  have hstop_step : strDerives G.toDTConstrStr
      (x ^ᶠ FINSEQ_1.singletonSeq G.InitialSym) (x ^ᶠ (∅ : TarskiSet.{u})) :=
    (th5 hxG (th3 hS (empty_mem_finSeqs G.carrier) hstop)).1
  rw [(FINSEQ_1.th34 ((FINSEQ_1.def11 D x).mp hx).1).1] at hstop_step
  exact isDerivableFrom_snoc hxS (concat_mem_finSeqs hxG hSstr) hxG hstop_step

/-- Mizar `LANG1:15`: `a ≠ b → Lang (IterGrammar a b) = {b}*`. -/
theorem th15 {a b : TarskiSet.{u}} (hab : a ≠ b) :
    Lang (IterGrammar a b) = FINSEQ_1.finSeqs (TARSKI.singleton b) := by
  let G := IterGrammar a b
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hxG : isString G.toDTConstrStr x := ((AXIOMS.sep_iff _ _ _).mp hx).1
    have hrng := ((th9 hxG).mp hx).1
    rw [th14 hab] at hrng
    exact (FINSEQ_1.def11 _ x).mpr ⟨((FINSEQ_1.def11 _ x).mp hxG).1, hrng⟩
  · intro hx
    have hDsub : TARSKI.singleton b ⊆ G.carrier := fun y hy => by
      rw [(TARSKI.def1 b y).mp hy]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    have hxG : isString G.toDTConstrStr x := FINSEQ_1.th62 hDsub x hx
    apply (th9 hxG).mpr
    refine ⟨by rw [th14 hab]; exact ((FINSEQ_1.def11 _ x).mp hx).2, ?_⟩
    exact derive_all_star hDsub ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
      (fun d hd => by rw [(TARSKI.def1 b d).mp hd]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl))
      ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)) hx

/-- Mizar `LANG1:16` (`Th16`): `Terminals (TotalGrammar D) = D`. -/
theorem th16 (D : TarskiSet.{u}) :
    Terminals (TotalGrammar D).toDTConstrStr = D := by
  apply TARSKI.extensionality; intro x
  rw [def2]
  constructor
  · rintro ⟨hx, hno⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hxD | hxEq
    · exact hxD
    · exfalso
      have hEq : x = D := (TARSKI.def1 D x).mp hxEq
      exact hno ⟨∅, FINSEQ_1.empty_isFinSequence,
        hEq ▸ ((def10 D).2.2 _).mpr (Or.inr rfl)⟩
  · intro hxD
    have hxs : x ∈ ORDINAL1.succ D := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hxD)
    refine ⟨hxs, fun ⟨_, _, hder⟩ => ?_⟩
    have hxEq : x = D := by
      rcases ((def10 D).2.2 _).mp hder with ⟨_, _, heq⟩ | heq
      · exact (TARSKI.pair_inj.mp heq).1
      · exact (TARSKI.pair_inj.mp heq).1
    rw [hxEq] at hxD
    exact XREGULAR.th7 ⟨hxD, hxD, hxD⟩

/-- Mizar `LANG1:17`: `Lang (TotalGrammar D) = D*`. -/
theorem th17 (D : TarskiSet.{u}) :
    Lang (TotalGrammar D) = FINSEQ_1.finSeqs D := by
  let G := TotalGrammar D
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hxG : isString G.toDTConstrStr x := ((AXIOMS.sep_iff _ _ _).mp hx).1
    have hrng := ((th9 hxG).mp hx).1
    rw [th16 D] at hrng
    exact (FINSEQ_1.def11 D x).mpr ⟨((FINSEQ_1.def11 _ x).mp hxG).1, hrng⟩
  · intro hx
    have hDsub : D ⊆ G.carrier := fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)
    have hxG : isString G.toDTConstrStr x := FINSEQ_1.th62 hDsub x hx
    apply (th9 hxG).mpr
    refine ⟨by rw [th16 D]; exact ((FINSEQ_1.def11 D x).mp hx).2, ?_⟩
    exact derive_all_star hDsub
      ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
      (fun d hd => ((def10 D).2.2 _).mpr (Or.inl ⟨d, hd, rfl⟩))
      (((def10 D).2.2 _).mpr (Or.inr rfl)) hx

/-! ## `Def11`–`Def14` and `Th18`: Effective/Finite Grammars, `f*`, `R[*]`, `G.f` -/

/-- Mizar `LANG1:def 11`: `IT is efective`. -/
def isEfective (IT : GrammarStr.{u}) : Prop :=
  Lang IT ≠ (∅ : TarskiSet.{u}) ∧
  IT.InitialSym ∈ NonTerminals IT.toDTConstrStr ∧
  ∀ s, s ∈ Terminals IT.toDTConstrStr → ∃ p, p ∈ Lang IT ∧ s ∈ RELAT_1.rng p

theorem def11 (IT : GrammarStr.{u}) :
    isEfective IT ↔
      Lang IT ≠ (∅ : TarskiSet.{u}) ∧
      IT.InitialSym ∈ NonTerminals IT.toDTConstrStr ∧
      ∀ s, s ∈ Terminals IT.toDTConstrStr → ∃ p, p ∈ Lang IT ∧ s ∈ RELAT_1.rng p :=
  Iff.rfl

/-- Mizar `LANG1:def 12`: `IT is finite` iff `the Rules of IT is finite`. -/
def isFiniteGrammar (IT : GrammarStr.{u}) : Prop :=
  FINSET_1.isFinite IT.Rules

theorem def12 (IT : GrammarStr.{u}) :
    isFiniteGrammar IT ↔ FINSET_1.isFinite IT.Rules := Iff.rfl

/-- Existence registration: there exists an `efective finite non empty GrammarStr`. -/
theorem efective_finite_GrammarStr_exists :
    ∃ G : GrammarStr.{u}, G.carrier ≠ (∅ : TarskiSet.{u}) ∧ isEfective G ∧ isFiniteGrammar G := by
  let G := SingleGrammar (∅ : TarskiSet.{u}) FUNCT_3.one
  have hne : G.carrier ≠ (∅ : TarskiSet.{u}) := SingleGrammar_nonempty _ _
  have hL : Lang G = TARSKI.singleton (FINSEQ_1.singletonSeq FUNCT_3.one) := th13 zero_ne_one
  have hLne : Lang G ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ hL.symm ▸ (TARSKI.def1 _ _).mpr rfl)
  have hNT : G.InitialSym ∈ NonTerminals G.toDTConstrStr :=
    (def3 _ _).mpr ⟨(TARSKI.def2 _ _ _).mpr (Or.inl rfl),
      FINSEQ_1.singletonSeq FUNCT_3.one, FINSEQ_1.singletonSeq_isFinSequence _,
      (TARSKI.def1 _ _).mpr rfl⟩
  have hT : ∀ s, s ∈ Terminals G.toDTConstrStr → ∃ p, p ∈ Lang G ∧ s ∈ RELAT_1.rng p := fun s hs => by
    rw [th12 zero_ne_one] at hs
    have hs1 : s = FUNCT_3.one := (TARSKI.def1 _ _).mp hs
    refine ⟨FINSEQ_1.singletonSeq FUNCT_3.one, hL.symm ▸ (TARSKI.def1 _ _).mpr rfl, ?_⟩
    rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one)).mp rfl).2, hs1]
    exact (TARSKI.def1 _ _).mpr rfl
  have hfin : isFiniteGrammar G := FINSET_1.singleton_isFinite _
  exact ⟨G, hne, ⟨hLne, hNT, hT⟩, hfin⟩

/-- Redefinition registration: for `efective G`, `NonTerminals G` is a non-empty subset of `G`. -/
theorem NonTerminals_nonempty_of_efective {G : GrammarStr.{u}} (hef : isEfective G) :
    NonTerminals G.toDTConstrStr ≠ (∅ : TarskiSet.{u}) ∧
    NonTerminals G.toDTConstrStr ⊆ G.carrier :=
  ⟨fun h0 => not_mem_empty _ (h0 ▸ hef.2.1), fun _ hx => ((def3 _ _).mp hx).1⟩

/-- Helper: for `f : Function of X, Y` and `p ∈ X*`, `p * f ∈ Y*` (Mizar `f*p`, i.e., `RELAT_1.comp p f`). -/
theorem comp_mem_finSeqs {X Y f p : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f X Y)
    (hp : p ∈ FINSEQ_1.finSeqs X) :
    RELAT_1.comp p f ∈ FINSEQ_1.finSeqs Y := by
  have hpfs := (FINSEQ_1.def11 X p).mp hp
  have hfdom : RELAT_1.dom f = X := hf.2.1 hY
  have hrel : RELAT_1.isRelation (RELAT_1.comp p f) := RELAT_1.comp_isRelation p f
  have hfunlike : FUNCT_1.isFunctionLike (RELAT_1.comp p f) :=
    FUNCT_1.comp_isFunctionLike hpfs.1.1.2 hf.1.1.2
  have hdom : RELAT_1.dom (RELAT_1.comp p f) = RELAT_1.dom p := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff, RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hz⟩
      rcases (RELAT_1.def8 p f x z).mp hz with ⟨y, hxy, _⟩
      exact ⟨y, hxy⟩
    · rintro ⟨y, hxy⟩
      have hyX : y ∈ X := hpfs.2 y ((RELAT_1.rng_iff p y).mpr ⟨x, hxy⟩)
      have hydom : y ∈ RELAT_1.dom f := hfdom.symm ▸ hyX
      rcases (RELAT_1.dom_iff f y).mp hydom with ⟨z, hyz⟩
      exact ⟨z, (RELAT_1.def8 p f x z).mpr ⟨y, hxy, hyz⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp p f) ⊆ Y := fun z hz => by
    rcases (RELAT_1.rng_iff _ _).mp hz with ⟨x, hxz⟩
    rcases (RELAT_1.def8 p f x z).mp hxz with ⟨y, _, hyz⟩
    exact ((ZFMISC_1.th87).mp (hf.1.2 _ hyz)).2
  have hfs : FINSEQ_1.isFinSequence (RELAT_1.comp p f) :=
    ⟨⟨hrel, hfunlike⟩, FINSEQ_1.len p, FINSEQ_1.len_isNatural hpfs.1,
      hdom.trans (FINSEQ_1.def3 hpfs.1).symm⟩
  exact (FINSEQ_1.def11 Y _).mpr ⟨hfs, hrng⟩

/-- Mizar `LANG1:def 13`: `finSeqMap X Y f` (`f*`), the induced function `X* → Y*` sending `p ↦ p * f`. -/
noncomputable def finSeqMap (X Y f : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (FINSEQ_1.finSeqs X) (FINSEQ_1.finSeqs Y))
    (fun q => ∃ p, p ∈ FINSEQ_1.finSeqs X ∧ q = TARSKI.pair p (RELAT_1.comp p f))

theorem def13 {X Y f : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f X Y) :
    FUNCT_2.isFunctionOf (finSeqMap X Y f) (FINSEQ_1.finSeqs X) (FINSEQ_1.finSeqs Y) ∧
    ∀ p, p ∈ FINSEQ_1.finSeqs X →
      FUNCT_1.apply (finSeqMap X Y f) p = RELAT_1.comp p f := by
  have hrel : RELAT_1.isRelation (finSeqMap X Y f) := fun q hq => by
    rcases ((AXIOMS.sep_iff _ _ q).mp hq).2 with ⟨p, _, rfl⟩; exact ⟨p, _, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike (finSeqMap X Y f) := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨p1, _, e1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨p2, _, e2⟩
    rcases TARSKI.pair_inj.mp e1 with ⟨rfl, rfl⟩
    rcases TARSKI.pair_inj.mp e2 with ⟨rfl, rfl⟩
    rfl
  have hmem : ∀ p, p ∈ FINSEQ_1.finSeqs X →
      TARSKI.pair p (RELAT_1.comp p f) ∈ finSeqMap X Y f := fun p hp =>
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hp, comp_mem_finSeqs hY hf hp⟩, p, hp, rfl⟩
  have hdom : RELAT_1.dom (finSeqMap X Y f) = FINSEQ_1.finSeqs X := by
    apply TARSKI.extensionality; intro p
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hy).1).1
    · intro hp; exact ⟨_, hmem p hp⟩
  have hYstar_ne : FINSEQ_1.finSeqs Y ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ empty_mem_finSeqs Y)
  have hfn : FUNCT_2.isFunctionOf (finSeqMap X Y f) (FINSEQ_1.finSeqs X) (FINSEQ_1.finSeqs Y) :=
    ⟨⟨⟨hrel, hfunlike⟩, fun q hq => ((AXIOMS.sep_iff _ _ q).mp hq).1⟩,
     ⟨fun _ => hdom, fun h0 => absurd h0 hYstar_ne⟩⟩
  refine ⟨hfn, fun p hp => ?_⟩
  exact ((FUNCT_1.th1 hfunlike).mp (hmem p hp)).2.symm

/-- Mizar `LANG1:18`: for any relation `R`, `R ⊆ R[*]`. -/
theorem th18 {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    R ⊆ FINSEQ_1.transClosure R := fun z hz => by
  rcases hR z hz with ⟨x, y, rfl⟩
  have hxf : x ∈ RELAT_1.field R :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((RELAT_1.dom_iff R x).mpr ⟨y, hz⟩))
  have hyf : y ∈ RELAT_1.field R :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((RELAT_1.rng_iff R y).mpr ⟨x, hz⟩))
  have hp : FINSEQ_1.isFinSequence (FINSEQ_1.pairSeq x y) :=
    FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x)
      (FINSEQ_1.singletonSeq_isFinSequence y)
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have h12 : FUNCT_3.one ≤ᵉ CARD_1.num2 :=
    num2_eq_one_add_one.symm ▸ (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1
  apply ((FINSEQ_1.def16 R).2 x y).mpr
  refine ⟨hxf, hyf, FINSEQ_1.pairSeq x y, hp, h44.1.symm ▸ h12, h44.2.1, h44.1.symm ▸ h44.2.2,
    fun i hi h1i hilt => ?_⟩
  rw [h44.1, num2_eq_one_add_one] at hilt
  have hi1 : i = FUNCT_3.one :=
    le_antisymm (nat_isReal hi) one_isReal ((NAT_1.th13 hi one_isNatural).mp hilt) h1i
  rw [hi1, ← num2_eq_one_add_one, h44.2.1, h44.2.2]
  exact hz

/-- Redefinition registration: for `R` a `Relation of X, X`, `R[*]` is a `Relation of X, X`. -/
theorem transClosure_isRelationOf {X R : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R X X) :
    RELSET_1.isRelationOf (FINSEQ_1.transClosure R) X X := fun z hz => by
  rcases (FINSEQ_1.def16 R).1 z hz with ⟨x, y, rfl⟩
  rcases ((FINSEQ_1.def16 R).2 x y).mp hz with ⟨hxf, hyf, _⟩
  have hfsub : RELAT_1.field R ⊆ X := fun u hu => by
    rcases (XBOOLE_0.def3 _ _ _).mp hu with hdom | hrng
    · rcases (RELAT_1.dom_iff R u).mp hdom with ⟨v, huv⟩
      exact ((ZFMISC_1.th87).mp (hR _ huv)).1
    · rcases (RELAT_1.rng_iff R u).mp hrng with ⟨v, hvu⟩
      exact ((ZFMISC_1.th87).mp (hR _ hvu)).2
  exact (ZFMISC_1.th87).mpr ⟨hfsub x hxf, hfsub y hyf⟩

/-- Mizar `LANG1:def 14`: `G.f = GrammarStr (# X, f.(InitialSym G), (f~ * Rules G) * f* #)`. -/
noncomputable def imageGrammar {G : GrammarStr.{u}} {X f : TarskiSet.{u}}
    (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f G.carrier X) : GrammarStr.{u} where
  carrier := X
  Rules := RELAT_1.comp (RELAT_1.comp (RELAT_1.converse f) G.Rules) (finSeqMap G.carrier X f)
  Rules_isRel := fun z hz => by
    rcases RELAT_1.comp_isRelation _ _ z hz with ⟨x, w, rfl⟩
    rcases (RELAT_1.def8 _ _ x w).mp hz with ⟨u, hxu, huw⟩
    rcases (RELAT_1.def8 _ _ x u).mp hxu with ⟨s, hxs, _⟩
    have hxs' : TARSKI.pair s x ∈ f := (RELAT_1.def7 f x s).mp hxs
    have hxX : x ∈ X := ((ZFMISC_1.th87).mp (hf.1.2 _ hxs')).2
    have hwX : w ∈ FINSEQ_1.finSeqs X := ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp huw).1).2
    exact (ZFMISC_1.th87).mpr ⟨hxX, hwX⟩
  InitialSym := FUNCT_1.apply f G.InitialSym
  InitialSym_isElem := by
    have hiG : G.InitialSym ∈ G.carrier :=
      (G.InitialSym_isElem.resolve_left fun h0 => hGne (TARSKI.extensionality fun z =>
        ⟨fun hz => ((XBOOLE_0.def1 _).mp h0.1 ⟨z, hz⟩).elim, fun hz => (not_mem_empty z hz).elim⟩)).2
    have hidom : G.InitialSym ∈ RELAT_1.dom f := (hf.2.1 hXne).symm ▸ hiG
    have hfmem : FUNCT_1.apply f G.InitialSym ∈ X := by
      have hrng : FUNCT_1.apply f G.InitialSym ∈ RELAT_1.rng f :=
        (FUNCT_1.def3 hf.1.1.2).mpr ⟨G.InitialSym, hidom, rfl⟩
      rcases (RELAT_1.rng_iff f _).mp hrng with ⟨a, ha⟩
      exact ((ZFMISC_1.th87).mp (hf.1.2 _ ha)).2
    exact Or.inr ⟨fun h0 => (XBOOLE_0.def1 _).mp h0 ⟨_, hfmem⟩, hfmem⟩

theorem def14 {G : GrammarStr.{u}} {X f : TarskiSet.{u}}
    (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f G.carrier X) :
    (imageGrammar hGne hXne hf).carrier = X ∧
    (imageGrammar hGne hXne hf).InitialSym = FUNCT_1.apply f G.InitialSym ∧
    (imageGrammar hGne hXne hf).Rules =
      RELAT_1.comp (RELAT_1.comp (RELAT_1.converse f) G.Rules) (finSeqMap G.carrier X f) :=
  ⟨rfl, rfl, rfl⟩

end LANG1

