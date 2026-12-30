module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.CARD_3
public import MizarCCL.EQREL_1
public import MizarCCL.STRUCT_0
public import MizarCCL.REALSET1
public import MizarCCL.LATTICES
public import MizarCCL.NAT_LAT
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_4
public import MizarCCL.MSAFREE

/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.*.
-/

/-!
# MSUALG_5: Lattice of Congruences in a Many Sorted Algebra

Lean 4 translation of Mizar article MSUALG_5 (by Robert Milewski, 1995).
Covers:
- Single-sorted equivalence closure EqCl (Def1), th1-th2, EqRelLatt (Def2), th21
- Many-sorted equivalence closure EqClMS (Def3), th3, many-sorted equivalence join
  msEqJoin (Def4), th4-th11, EqRelLattMS (Def5)
- Many-sorted congruences: th12-th16, CongrLatt (Def6, a SubLattice of
  EqRelLattMS A.Sorts), th17-th18, boundedness registration, th19 (Bottom),
  th20 (Top)
-/

@[expose] public section

namespace MSUALG_5

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.REAL :=
  NUMBERS.th19 n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))).mp rfl).1
  rw [← h1]; exact FINSEQ_1.len_isNatural (FINSEQ_1.singletonSeq_isFinSequence ∅)

private theorem add_one_isNatural {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) :=
  NAT_1.add_isNatural hn one_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  have hle : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one := NAT_1.th2 one_isNatural
  have hne : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := fun h => by
    have hs := FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})
    have hlen := ((FINSEQ_1.th40 hs).mp rfl).1
    have hdom : RELAT_1.dom (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
      rw [← FINSEQ_1.def3 hs, hlen, ← h]; exact FINSEQ_1.seg_zero
    have heq : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
      FUNCT_1.th2 hs.1 FINSEQ_1.empty_isFinSequence.1 (hdom.trans RELAT_1.th38.1.symm)
        fun x hx => absurd (hdom ▸ hx) ((XBOOLE_0.empty_iff x).mp)
    exact FINSEQ_1.singletonSeq_nonempty ∅ heq
  exact ⟨hle, hne⟩

private theorem one_le_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one :=
  XREAL_1.th31 (nat_isReal hn) (nat_isReal one_isNatural) (NAT_1.th2 hn)

private theorem lt_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ n +ᶜ FUNCT_3.one :=
  XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hn) zero_lt_one

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) hab hbc

private theorem not_le_of_lt {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (h : a <ᵉ b) : ¬ (b ≤ᵉ a) :=
  fun hba => h.2 (XXREAL_0.th1 ha hb h.1 hba)

private theorem le_of_not_lt {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (h : ¬ (a <ᵉ b)) : b ≤ᵉ a :=
  (XXREAL_0.le_connected ha hb).elim
    (fun hab => by
      by_cases heq : a = b
      · rw [heq]; exact XXREAL_0.le_refl hb
      · exact absurd ⟨hab, heq⟩ h)
    id

private theorem lt_of_not_le {a b : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (h : ¬ (a ≤ᵉ b)) : b <ᵉ a :=
  ⟨(XXREAL_0.le_connected ha hb).resolve_left h, fun heq => h (by rw [heq]; exact XXREAL_0.le_refl ha)⟩

private theorem one_le_of_ne_zero {n : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hne : n ≠ (∅ : TarskiSet.{u})) :
    FUNCT_3.one ≤ᵉ n :=
  le_of_not_lt (nat_isExtReal hn) (nat_isExtReal one_isNatural) fun hlt =>
    hne (NAT_1.th14 hn hlt)

private theorem add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b :=
  le_of_not_lt (nat_isExtReal hb) (nat_isExtReal (add_one_isNatural ha)) fun hlt =>
    not_le_of_lt (nat_isExtReal ha) (nat_isExtReal hb) h ((NAT_1.th13 hb ha).mp hlt)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  NUMBERS.th20 n ((ORDINAL1.def12 n).mp hn)

private theorem add_zero_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ (∅ : TarskiSet.{u}) = n := by
  have hc := nat_isComplex hn
  have h0r := nat_isReal zero_isNatural
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hc
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0r h0r,
      ARYTM_0.th11 hr h0r rfl, ARYTM_0.th11 hs h0r rfl]

private theorem zero_add_one : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one := by
  rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex one_isNatural)]
  exact add_zero_nat one_isNatural

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_bunion_iff {x A B : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_binter_iff {x A B : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem bunion_comm (A B : TarskiSet.{u}) : A ∪ B = B ∪ A :=
  TARSKI.extensionality fun x => by rw [mem_bunion_iff, mem_bunion_iff]; exact Or.comm

private theorem binter_comm (A B : TarskiSet.{u}) : A ∩ B = B ∩ A :=
  TARSKI.extensionality fun x => by rw [mem_binter_iff, mem_binter_iff]; exact And.comm

private theorem eq_of_sub_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨fun hx => h1 x hx, fun hx => h2 x hx⟩

private theorem pair_inj {a b c d : TarskiSet.{u}}
    (h : TARSKI.pair a b = TARSKI.pair c d) : a = c ∧ b = d :=
  ⟨by rw [← (MCART_1.th7 a b).1, h, (MCART_1.th7 c d).1],
   by rw [← (MCART_1.th7 a b).2, h, (MCART_1.th7 c d).2]⟩

theorem mkBinOp_isBinOp {A : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, x ∈ A → y ∈ A → F x y ∈ A) :
    BINOP_1.isBinOp (MSAFREE.mkFunc (ZFMISC_1.product A A) (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p))) A := by
  have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (ZFMISC_1.product A A)
    (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 fun z hz => ?_
  obtain ⟨p, hpd, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hz
  have hp : p ∈ ZFMISC_1.product A A := hspec.2.1 ▸ hpd
  rw [hspec.2.2 p hp]
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 A A p).mp hp
  rw [(MCART_1.th7 a b).1, (MCART_1.th7 a b).2]
  exact hF a b ha hb

private theorem mkBinOp_apply {A x y : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hx : x ∈ A) (hy : y ∈ A) :
    FUNCT_1.apply (MSAFREE.mkFunc (ZFMISC_1.product A A) (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
      (TARSKI.pair x y) = F x y := by
  have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (ZFMISC_1.product A A)
    (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hp : TARSKI.pair x y ∈ ZFMISC_1.product A A := (ZFMISC_1.def2 A A _).mpr ⟨x, y, hx, hy, rfl⟩
  unfold MSAFREE.mkFunc
  rw [hspec.2.2 _ hp, (MCART_1.th7 x y).1, (MCART_1.th7 x y).2]

private theorem eqRel_inter {X R1 R2 : TarskiSet.{u}}
    (h1 : EQREL_1.isEquivalenceRelation X R1) (h2 : EQREL_1.isEquivalenceRelation X R2) :
    EQREL_1.isEquivalenceRelation X (R1 ∩ R2) :=
  EQREL_1.inter_isEquivalenceRelation h1 h2

private theorem idRel_isEquivalenceRelation (X : TarskiSet.{u}) :
    EQREL_1.isEquivalenceRelation X (RELAT_1.id X) :=
  EQREL_1.th3 X

private theorem totalRel_isEquivalenceRelation (X : TarskiSet.{u}) :
    EQREL_1.isEquivalenceRelation X (ZFMISC_1.product X X) :=
  EQREL_1.th4 X

private theorem eqRefl {X R x : TarskiSet.{u}}
    (hE : EQREL_1.isEquivalenceRelation X R) (hx : x ∈ X) :
    TARSKI.pair x x ∈ R :=
  EQREL_1.th5 hE.1 hE.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hE) hx

private theorem eqTrans {X R x y z : TarskiSet.{u}}
    (hE : EQREL_1.isEquivalenceRelation X R)
    (h1 : TARSKI.pair x y ∈ R) (h2 : TARSKI.pair y z ∈ R) :
    TARSKI.pair x z ∈ R :=
  EQREL_1.th7 hE.1 hE.2.1 hE.2.2.2 h1 h2

/-! ## Section 1: Single-Sorted Equivalence Closure and EqRelLatt X (Def1-Def2, Th1-Th2, Th21) -/

/-- MSUALG_5:def 1 (Def1): EqCl X R, the smallest equivalence relation on X containing R. -/
noncomputable def EqCl (X R : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : RELSET_1.isRelationOf R X X then Classical.choose (EQREL_1.th12 h) else (∅ : TarskiSet.{u})

theorem EqCl_spec {X R : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X) :
    EQREL_1.isEquivalenceRelation X (EqCl X R) ∧ R ⊆ EqCl X R ∧
      ∀ EqR2, EQREL_1.isEquivalenceRelation X EqR2 → R ⊆ EqR2 → EqCl X R ⊆ EqR2 := by
  unfold EqCl; rw [dite_eq_left hR]
  exact Classical.choose_spec (EQREL_1.th12 hR)

theorem EqCl_uniq {X R E : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X X)
    (hE : EQREL_1.isEquivalenceRelation X E) (hRE : R ⊆ E)
    (hmin : ∀ EqR2, EQREL_1.isEquivalenceRelation X EqR2 → R ⊆ EqR2 → E ⊆ EqR2) :
    E = EqCl X R := by
  have hS := EqCl_spec hR
  exact eq_of_sub_sub (hmin _ hS.1 hS.2.1) (hS.2.2 E hE hRE)

/-- MSUALG_5:1 (Th1): EqR1 "\/" EqR2 = EqCl (EqR1 ∪ EqR2). -/
theorem th1 {X EqR1 EqR2 : TarskiSet.{u}}
    (h1 : EQREL_1.isEquivalenceRelation X EqR1) (h2 : EQREL_1.isEquivalenceRelation X EqR2) :
    EQREL_1.eqJoin X EqR1 EqR2 = EqCl X (EqR1 ∪ EqR2) := by
  have hR : RELSET_1.isRelationOf (EqR1 ∪ EqR2) X X := fun p hp =>
    (mem_bunion_iff.mp hp).elim (h1.1 p) (h2.1 p)
  have hS := EQREL_1.eqJoin_spec h1 h2
  exact EqCl_uniq hR hS.1 hS.2.1 hS.2.2

/-- MSUALG_5:2 (Th2): EqCl EqR1 = EqR1. -/
theorem th2 {X EqR1 : TarskiSet.{u}} (h1 : EQREL_1.isEquivalenceRelation X EqR1) :
    EqCl X EqR1 = EqR1 :=
  (EqCl_uniq h1.1 h1 (fun _ h => h) fun _ _ h => h).symm

/-- MSUALG_5:def 2 (Def2): The lattice EqRelLatt X of equivalence relations on X. -/
noncomputable def EqRelLattCarrier (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product X X)) (fun R => EQREL_1.isEquivalenceRelation X R)

/-- MSUALG_5:21 (unlabeled theorem): x ∈ (EqRelLatt X).carrier ↔ isEquivalenceRelation X x. -/
theorem th21 {X x : TarskiSet.{u}} :
    x ∈ EqRelLattCarrier X ↔ EQREL_1.isEquivalenceRelation X x := by
  unfold EqRelLattCarrier; rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

noncomputable def EqRelLatt (X : TarskiSet.{u}) : LATTICES.LattStr.{u} where
  carrier := EqRelLattCarrier X
  L_meet := MSAFREE.mkFunc (ZFMISC_1.product (EqRelLattCarrier X) (EqRelLattCarrier X))
    (fun p => XTUPLE_0.fst p ∩ XTUPLE_0.snd p)
  hMeet := mkBinOp_isBinOp (fun a b => a ∩ b) fun _ _ ha hb =>
    th21.mpr (EQREL_1.inter_isEquivalenceRelation (th21.mp ha) (th21.mp hb))
  L_join := MSAFREE.mkFunc (ZFMISC_1.product (EqRelLattCarrier X) (EqRelLattCarrier X))
    (fun p => EQREL_1.eqJoin X (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  hJoin := mkBinOp_isBinOp (fun a b => EQREL_1.eqJoin X a b) fun _ _ ha hb =>
    th21.mpr (EQREL_1.eqJoin_spec (th21.mp ha) (th21.mp hb)).1

theorem EqRelLatt_meet {X a b : TarskiSet.{u}}
    (ha : EQREL_1.isEquivalenceRelation X a) (hb : EQREL_1.isEquivalenceRelation X b) :
    LATTICES.meet (EqRelLatt X).toMeetSemiLattStr a b = a ∩ b :=
  mkBinOp_apply (fun x y => x ∩ y) (th21.mpr ha) (th21.mpr hb)

theorem EqRelLatt_join {X a b : TarskiSet.{u}}
    (ha : EQREL_1.isEquivalenceRelation X a) (hb : EQREL_1.isEquivalenceRelation X b) :
    LATTICES.join (EqRelLatt X).toJoinSemiLattStr a b = EQREL_1.eqJoin X a b :=
  mkBinOp_apply (fun x y => EQREL_1.eqJoin X x y) (th21.mpr ha) (th21.mpr hb)

theorem EqRelLatt_isLattice (X : TarskiSet.{u}) : LATTICES.isLattice (EqRelLatt X) := by
  refine ⟨fun he => not_mem_empty (RELAT_1.id X) (he ▸ th21.mpr (idRel_isEquivalenceRelation X)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have h1 := th21.mp ha; have h2 := th21.mp hb
    rw [EqRelLatt_join h1 h2, EqRelLatt_join h2 h1, th1 h1 h2, th1 h2 h1, bunion_comm]
  · intro a b c ha hb hc
    have h1 := th21.mp ha; have h2 := th21.mp hb; have h3 := th21.mp hc
    have h12 := (EQREL_1.eqJoin_spec h1 h2).1
    have h23 := (EQREL_1.eqJoin_spec h2 h3).1
    rw [EqRelLatt_join h1 h2, EqRelLatt_join h12 h3, EqRelLatt_join h2 h3, EqRelLatt_join h1 h23]
    exact (EQREL_1.th13 h1 h2 h3).symm
  · intro a b ha hb
    have h1 := th21.mp ha; have h2 := th21.mp hb
    have hab := eqRel_inter h1 h2
    rw [EqRelLatt_meet h1 h2, EqRelLatt_join hab h2, th1 hab h2]
    have hEq : (a ∩ b) ∪ b = b := by
      apply TARSKI.extensionality; intro x; rw [mem_bunion_iff, mem_binter_iff]
      exact ⟨fun h => h.elim (fun h' => h'.2) id, Or.inr⟩
    rw [hEq]; exact th2 h2
  · intro a b ha hb
    rw [EqRelLatt_meet (th21.mp ha) (th21.mp hb), EqRelLatt_meet (th21.mp hb) (th21.mp ha), binter_comm]
  · intro a b c ha hb hc
    have h1 := th21.mp ha; have h2 := th21.mp hb; have h3 := th21.mp hc
    rw [EqRelLatt_meet h1 h2, EqRelLatt_meet (eqRel_inter h1 h2) h3,
        EqRelLatt_meet h2 h3, EqRelLatt_meet h1 (eqRel_inter h2 h3), XBOOLE_1.th16]
  · intro a b ha hb
    have h1 := th21.mp ha; have h2 := th21.mp hb
    have hab := (EQREL_1.eqJoin_spec h1 h2).1
    rw [EqRelLatt_join h1 h2, EqRelLatt_meet h1 hab]
    exact XBOOLE_1.th28 (fun p hp => (EQREL_1.eqJoin_spec h1 h2).2.1 p (mem_bunion_iff.mpr (Or.inl hp)))

/-! ## Section 2: Many-Sorted Equivalence Closure, Join, Meet, and EqRelLattMS M (Def3-Def5, Th3-Th11) -/

/-- Mode Equivalence_Relation of M over index set I. -/
def isMSEquivalenceRelation (I M R : TarskiSet.{u}) : Prop :=
  MSUALG_4.isManySortedRelationOf I M M R ∧ MSUALG_4.isMSEquivalenceRelationLike I M R

/-- Existence registration: id M is an Equivalence_Relation of M. -/
theorem msId_isMSEquivalenceRelation {I M : TarskiSet.{u}} :
    isMSEquivalenceRelation I M (MSUALG_3.msId I M) := by
  refine ⟨⟨PBOOLE.msLambda_isManySortedSet I _, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [MSUALG_3.def1 hi]; exact (idRel_isEquivalenceRelation _).1
  · rw [MSUALG_3.def1 hi]; exact idRel_isEquivalenceRelation _

private theorem ms_eq {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (heq : ∀ i, i ∈ I → FUNCT_1.apply A i = FUNCT_1.apply B i) : A = B :=
  FUNCT_1.th2 hA.1 hB.1 (hA.2.trans hB.2.symm) fun i hi => heq i (hA.2 ▸ hi)

/-- MSUALG_5:def 3 (Def3): EqClMS I M R, componentwise equivalence closure of a
ManySortedRelation R of M. -/
noncomputable def EqClMS (I M R : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => EqCl (FUNCT_1.apply M i) (FUNCT_1.apply R i))

theorem EqClMS_apply {I M R i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (EqClMS I M R) i = EqCl (FUNCT_1.apply M i) (FUNCT_1.apply R i) :=
  PBOOLE.msLambda_apply _ hi

theorem EqClMS_isMSEquivalenceRelation {I M R : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf I M M R) :
    isMSEquivalenceRelation I M (EqClMS I M R) := by
  refine ⟨⟨PBOOLE.msLambda_isManySortedSet I _, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [EqClMS_apply hi]; exact (EqCl_spec (hR.2 i hi)).1.1
  · rw [EqClMS_apply hi]; exact (EqCl_spec (hR.2 i hi)).1

/-- MSUALG_5:3 (unlabeled theorem): EqClMS EqR = EqR. -/
theorem th3 {I M EqR : TarskiSet.{u}} (hE : isMSEquivalenceRelation I M EqR) :
    EqClMS I M EqR = EqR :=
  ms_eq (PBOOLE.msLambda_isManySortedSet I _) hE.1.1 fun i hi => by
    rw [EqClMS_apply hi]; exact th2 (hE.2 i hi)

/-- MSUALG_5:def 4 (Def4): msEqJoin I M EqR1 EqR2 = EqClMS (EqR1 ∪ EqR2). -/
noncomputable def msEqJoin (I M EqR1 EqR2 : TarskiSet.{u}) : TarskiSet.{u} :=
  EqClMS I M (PBOOLE.msUnion I EqR1 EqR2)

theorem msEqJoin_apply {I M EqR1 EqR2 i : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2)
    (hi : i ∈ I) :
    FUNCT_1.apply (msEqJoin I M EqR1 EqR2) i =
      EQREL_1.eqJoin (FUNCT_1.apply M i) (FUNCT_1.apply EqR1 i) (FUNCT_1.apply EqR2 i) := by
  unfold msEqJoin
  rw [EqClMS_apply hi, PBOOLE.def4 hi]
  exact (th1 (h1.2 i hi) (h2.2 i hi)).symm

theorem msEqJoin_isMSEquivalenceRelation {I M EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2) :
    isMSEquivalenceRelation I M (msEqJoin I M EqR1 EqR2) := by
  have hU : MSUALG_4.isManySortedRelationOf I M M (PBOOLE.msUnion I EqR1 EqR2) :=
    ⟨PBOOLE.msUnion_isManySortedSet I EqR1 EqR2, fun i hi p hp => by
      rw [PBOOLE.def4 hi] at hp
      exact (mem_bunion_iff.mp hp).elim ((h1.1.2 i hi) p) ((h2.1.2 i hi) p)⟩
  exact EqClMS_isMSEquivalenceRelation hU

/-- MSUALG_5:4 (Th4): EqR1 ∪ EqR2 ⊆ EqR1 "\/" EqR2. -/
theorem th4 {I M EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2) :
    PBOOLE.msSub I (PBOOLE.msUnion I EqR1 EqR2) (msEqJoin I M EqR1 EqR2) := by
  intro i hi
  rw [PBOOLE.def4 hi, msEqJoin_apply h1 h2 hi]
  exact (EQREL_1.eqJoin_spec (h1.2 i hi) (h2.2 i hi)).2.1

/-- MSUALG_5:5 (Th5): If EqR1 ∪ EqR2 ⊆ EqR, then EqR1 "\/" EqR2 ⊆ EqR. -/
theorem th5 {I M EqR1 EqR2 EqR : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2)
    (hE : isMSEquivalenceRelation I M EqR)
    (hsub : PBOOLE.msSub I (PBOOLE.msUnion I EqR1 EqR2) EqR) :
    PBOOLE.msSub I (msEqJoin I M EqR1 EqR2) EqR := by
  intro i hi
  rw [msEqJoin_apply h1 h2 hi]
  have hsi := hsub i hi
  rw [PBOOLE.def4 hi] at hsi
  exact (EQREL_1.eqJoin_spec (h1.2 i hi) (h2.2 i hi)).2.2 _ (hE.2 i hi) hsi

/-- MSUALG_5:6 (Th6): Universal property characterizing EqR1 "\/" EqR2. -/
theorem th6 {I M EqR1 EqR2 EqR3 : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2)
    (h3 : isMSEquivalenceRelation I M EqR3)
    (hsub : PBOOLE.msSub I (PBOOLE.msUnion I EqR1 EqR2) EqR3)
    (hmin : ∀ EqR, isMSEquivalenceRelation I M EqR →
      PBOOLE.msSub I (PBOOLE.msUnion I EqR1 EqR2) EqR → PBOOLE.msSub I EqR3 EqR) :
    EqR3 = msEqJoin I M EqR1 EqR2 := by
  have hJ := msEqJoin_isMSEquivalenceRelation h1 h2
  have hle1 := hmin _ hJ (th4 h1 h2)
  have hle2 := th5 h1 h2 h3 hsub
  exact ms_eq h3.1.1 hJ.1.1 fun i hi => eq_of_sub_sub (hle1 i hi) (hle2 i hi)

/-- MSUALG_5:7 (unlabeled theorem): EqR "\/" EqR = EqR. -/
theorem th7 {I M EqR : TarskiSet.{u}} (hE : isMSEquivalenceRelation I M EqR) :
    msEqJoin I M EqR EqR = EqR :=
  ms_eq (msEqJoin_isMSEquivalenceRelation hE hE).1.1 hE.1.1 fun i hi => by
    rw [msEqJoin_apply hE hE hi]; exact EQREL_1.th14 (hE.2 i hi)

/-- MSUALG_5:8 (Th8): Associativity of msEqJoin. -/
theorem th8 {I M EqR1 EqR2 EqR3 : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2)
    (h3 : isMSEquivalenceRelation I M EqR3) :
    msEqJoin I M (msEqJoin I M EqR1 EqR2) EqR3 = msEqJoin I M EqR1 (msEqJoin I M EqR2 EqR3) := by
  have h12 := msEqJoin_isMSEquivalenceRelation h1 h2
  have h23 := msEqJoin_isMSEquivalenceRelation h2 h3
  exact ms_eq (msEqJoin_isMSEquivalenceRelation h12 h3).1.1 (msEqJoin_isMSEquivalenceRelation h1 h23).1.1
    fun i hi => by
      rw [msEqJoin_apply h12 h3 hi, msEqJoin_apply h1 h2 hi,
          msEqJoin_apply h1 h23 hi, msEqJoin_apply h2 h3 hi]
      exact EQREL_1.th13 (h1.2 i hi) (h2.2 i hi) (h3.2 i hi)

/-- MSUALG_5:9 (Th9): Absorption EqR1 ∩ (EqR1 "\/" EqR2) = EqR1. -/
theorem th9 {I M EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2) :
    PBOOLE.msInter I EqR1 (msEqJoin I M EqR1 EqR2) = EqR1 :=
  ms_eq (PBOOLE.msInter_isManySortedSet I _ _) h1.1.1 fun i hi => by
    rw [PBOOLE.def5 hi, msEqJoin_apply h1 h2 hi]
    exact XBOOLE_1.th28 (fun p hp => (EQREL_1.eqJoin_spec (h1.2 i hi) (h2.2 i hi)).2.1 p (mem_bunion_iff.mpr (Or.inl hp)))

/-- MSUALG_5:11 (Th11): EqR1 ∩ EqR2 is an Equivalence_Relation of M. -/
theorem th11 {I M EqR1 EqR2 : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2) :
    isMSEquivalenceRelation I M (PBOOLE.msInter I EqR1 EqR2) := by
  refine ⟨⟨PBOOLE.msInter_isManySortedSet I EqR1 EqR2, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [PBOOLE.def5 hi]; exact (eqRel_inter (h1.2 i hi) (h2.2 i hi)).1
  · rw [PBOOLE.def5 hi]; exact eqRel_inter (h1.2 i hi) (h2.2 i hi)

/-- MSUALG_5:10 (Th10): Absorption EqR1 "\/" (EqR1 ∩ EqR2) = EqR1. -/
theorem th10 {I M EqR1 EqR2 EqR : TarskiSet.{u}}
    (h1 : isMSEquivalenceRelation I M EqR1) (h2 : isMSEquivalenceRelation I M EqR2)
    (hEq : EqR = PBOOLE.msInter I EqR1 EqR2) :
    msEqJoin I M EqR1 EqR = EqR1 := by
  subst hEq
  have h12 := th11 h1 h2
  exact ms_eq (msEqJoin_isMSEquivalenceRelation h1 h12).1.1 h1.1.1 fun i hi => by
    rw [msEqJoin_apply h1 h12 hi, PBOOLE.def5 hi, th1 (h1.2 i hi) (eqRel_inter (h1.2 i hi) (h2.2 i hi))]
    have hU : FUNCT_1.apply EqR1 i ∪ (FUNCT_1.apply EqR1 i ∩ FUNCT_1.apply EqR2 i) = FUNCT_1.apply EqR1 i := by
      apply TARSKI.extensionality; intro x; rw [mem_bunion_iff, mem_binter_iff]
      exact ⟨fun h => h.elim id (fun h' => h'.1), Or.inl⟩
    rw [hU]; exact th2 (h1.2 i hi)

/-- Ambient set containing all ManySortedRelation of M. -/
noncomputable def msRelAmbient (I M : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.product (PBOOLE.msLambda I (fun i => ZFMISC_1.bool (ZFMISC_1.product (FUNCT_1.apply M i) (FUNCT_1.apply M i))))

private theorem mem_msRelAmbient {I M R : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf I M M R) : R ∈ msRelAmbient I M := by
  unfold msRelAmbient
  have hL := PBOOLE.msLambda_isManySortedSet I (fun i => ZFMISC_1.bool (ZFMISC_1.product (FUNCT_1.apply M i) (FUNCT_1.apply M i)))
  refine (CARD_3.def5 hL.1 R).mpr ⟨R, hR.1.1, rfl, hR.1.2.trans hL.2.symm, fun i hi => ?_⟩
  have hiI : i ∈ I := hL.2 ▸ hi
  rw [PBOOLE.msLambda_apply _ hiI, ZFMISC_1.def1]
  exact hR.2 i hiI

/-- MSUALG_5:def 5 (Def5): Carrier and lattice EqRelLattMS I M of many-sorted equivalence relations. -/
noncomputable def EqRelLattMSCarrier (I M : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (msRelAmbient I M) (fun R => isMSEquivalenceRelation I M R)

theorem EqRelLattMSCarrier_mem {I M x : TarskiSet.{u}} :
    x ∈ EqRelLattMSCarrier I M ↔ isMSEquivalenceRelation I M x := by
  unfold EqRelLattMSCarrier; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_msRelAmbient h.1, h⟩⟩

noncomputable def EqRelLattMS (I M : TarskiSet.{u}) : LATTICES.LattStr.{u} where
  carrier := EqRelLattMSCarrier I M
  L_meet := MSAFREE.mkFunc (ZFMISC_1.product (EqRelLattMSCarrier I M) (EqRelLattMSCarrier I M))
    (fun p => PBOOLE.msInter I (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  hMeet := mkBinOp_isBinOp (fun a b => PBOOLE.msInter I a b) fun _ _ ha hb =>
    EqRelLattMSCarrier_mem.mpr (th11 (EqRelLattMSCarrier_mem.mp ha) (EqRelLattMSCarrier_mem.mp hb))
  L_join := MSAFREE.mkFunc (ZFMISC_1.product (EqRelLattMSCarrier I M) (EqRelLattMSCarrier I M))
    (fun p => msEqJoin I M (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  hJoin := mkBinOp_isBinOp (fun a b => msEqJoin I M a b) fun _ _ ha hb =>
    EqRelLattMSCarrier_mem.mpr (msEqJoin_isMSEquivalenceRelation (EqRelLattMSCarrier_mem.mp ha) (EqRelLattMSCarrier_mem.mp hb))

theorem EqRelLattMS_meet {I M a b : TarskiSet.{u}}
    (ha : isMSEquivalenceRelation I M a) (hb : isMSEquivalenceRelation I M b) :
    LATTICES.meet (EqRelLattMS I M).toMeetSemiLattStr a b = PBOOLE.msInter I a b :=
  mkBinOp_apply (fun x y => PBOOLE.msInter I x y) (EqRelLattMSCarrier_mem.mpr ha) (EqRelLattMSCarrier_mem.mpr hb)

theorem EqRelLattMS_join {I M a b : TarskiSet.{u}}
    (ha : isMSEquivalenceRelation I M a) (hb : isMSEquivalenceRelation I M b) :
    LATTICES.join (EqRelLattMS I M).toJoinSemiLattStr a b = msEqJoin I M a b :=
  mkBinOp_apply (fun x y => msEqJoin I M x y) (EqRelLattMSCarrier_mem.mpr ha) (EqRelLattMSCarrier_mem.mpr hb)

theorem EqRelLattMS_isLattice (I M : TarskiSet.{u}) : LATTICES.isLattice (EqRelLattMS I M) := by
  refine ⟨fun he => not_mem_empty (MSUALG_3.msId I M) (he ▸ EqRelLattMSCarrier_mem.mpr msId_isMSEquivalenceRelation),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have h1 := EqRelLattMSCarrier_mem.mp ha; have h2 := EqRelLattMSCarrier_mem.mp hb
    rw [EqRelLattMS_join h1 h2, EqRelLattMS_join h2 h1]
    unfold msEqJoin; rw [PBOOLE.msUnion_comm]
  · intro a b c ha hb hc
    have h1 := EqRelLattMSCarrier_mem.mp ha; have h2 := EqRelLattMSCarrier_mem.mp hb; have h3 := EqRelLattMSCarrier_mem.mp hc
    rw [EqRelLattMS_join h1 h2, EqRelLattMS_join (msEqJoin_isMSEquivalenceRelation h1 h2) h3,
        EqRelLattMS_join h2 h3, EqRelLattMS_join h1 (msEqJoin_isMSEquivalenceRelation h2 h3)]
    exact (th8 h1 h2 h3).symm
  · intro a b ha hb
    have h1 := EqRelLattMSCarrier_mem.mp ha; have h2 := EqRelLattMSCarrier_mem.mp hb
    have hab := th11 h1 h2
    rw [EqRelLattMS_meet h1 h2, EqRelLattMS_join hab h2]
    have hcomm : msEqJoin I M (PBOOLE.msInter I a b) b = msEqJoin I M b (PBOOLE.msInter I b a) := by
      unfold msEqJoin; rw [PBOOLE.msUnion_comm, PBOOLE.msInter_comm]
    rw [hcomm]; exact th10 h2 h1 rfl
  · intro a b ha hb
    rw [EqRelLattMS_meet (EqRelLattMSCarrier_mem.mp ha) (EqRelLattMSCarrier_mem.mp hb),
        EqRelLattMS_meet (EqRelLattMSCarrier_mem.mp hb) (EqRelLattMSCarrier_mem.mp ha), PBOOLE.msInter_comm]
  · intro a b c ha hb hc
    have h1 := EqRelLattMSCarrier_mem.mp ha; have h2 := EqRelLattMSCarrier_mem.mp hb; have h3 := EqRelLattMSCarrier_mem.mp hc
    rw [EqRelLattMS_meet h1 h2, EqRelLattMS_meet (th11 h1 h2) h3,
        EqRelLattMS_meet h2 h3, EqRelLattMS_meet h1 (th11 h2 h3)]
    exact ms_eq (PBOOLE.msInter_isManySortedSet I _ _) (PBOOLE.msInter_isManySortedSet I _ _) fun i hi => by
      rw [PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, XBOOLE_1.th16]
  · intro a b ha hb
    have h1 := EqRelLattMSCarrier_mem.mp ha; have h2 := EqRelLattMSCarrier_mem.mp hb
    rw [EqRelLattMS_join h1 h2, EqRelLattMS_meet h1 (msEqJoin_isMSEquivalenceRelation h1 h2)]
    exact th9 h1 h2

/-! ## Section 3: Many-Sorted Congruences and CongrLatt A (Th12-Th20, Def6) -/

private noncomputable def updateArg (x k v : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  MSAFREE.mkFunc (RELAT_1.dom x) (fun i => if i = k then v else FUNCT_1.apply x i)

private theorem updateArg_apply_eq {x k v : TarskiSet.{u}} (hk : k ∈ RELAT_1.dom x) :
    FUNCT_1.apply (updateArg x k v) k = v := by
  unfold updateArg MSAFREE.mkFunc
  have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
    (open Classical in fun i => if i = k then v else FUNCT_1.apply x i))
  rw [hspec.2.2 k hk, ite_eq_left rfl]

private theorem updateArg_apply_ne {x k v i : TarskiSet.{u}} (hi : i ∈ RELAT_1.dom x) (hne : i ≠ k) :
    FUNCT_1.apply (updateArg x k v) i = FUNCT_1.apply x i := by
  unfold updateArg MSAFREE.mkFunc
  have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
    (open Classical in fun j => if j = k then v else FUNCT_1.apply x j))
  rw [hspec.2.2 i hi, ite_eq_right hne]

private theorem updateArg_mem_Args {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {A : MSUALG_1.MSAlgebra S}
    {o x k v : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o A) (hk : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hv : v ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k)) :
    updateArg x k v ∈ MSUALG_1.Args o A := by
  have h6 := MSUALG_3.th6 hSne ho hx
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
    (open Classical in fun i => if i = k then v else FUNCT_1.apply x i))
  have hdomU : RELAT_1.dom (updateArg x k v) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
    hspec.2.1.trans h6.2.1
  have hcompFun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction hArOf.1.1 A.sorts_ms.1
  have hdomComp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro m
    rw [FUNCT_1.th11 hArOf.1.1.2, A.sorts_ms.2]
    exact ⟨fun h => h.1, fun hm => ⟨hm, hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨m, hm, rfl⟩)⟩⟩
  rw [MSUALG_1.Args_eq ho]
  refine (CARD_3.def5 hcompFun _).mpr ⟨_, hspec.1, rfl, hdomU.trans hdomComp.symm, fun m hm => ?_⟩
  have hmAr : m ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdomComp ▸ hm
  have hmx : m ∈ RELAT_1.dom x := h6.2.1.symm ▸ hmAr
  rw [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hm]
  rw [hspec.2.2 m hmx]
  by_cases hmk : m = k
  · subst hmk; rw [ite_eq_left rfl]; exact hv
  · rw [ite_eq_right hmk]
    have hxm := h6.2.2 m hm
    rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hm] at hxm

private theorem den_one_step_union {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {A : MSUALG_1.MSAlgebra S}
    {o C1 C2 x y k : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hx : x ∈ MSUALG_1.Args o A) (hy : y ∈ MSUALG_1.Args o A)
    (hother : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) → n ≠ k → FUNCT_1.apply x n = FUNCT_1.apply y n)
    (hpair : TARSKI.pair (FUNCT_1.apply x k) (FUNCT_1.apply y k) ∈
      FUNCT_1.apply C1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) ∪
      FUNCT_1.apply C2 (FUNCT_1.apply (MSUALG_1.theArityOf S o) k)) :
    TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x) (FUNCT_1.apply (MSUALG_1.Den o A) y) ∈
      FUNCT_1.apply C1 (MSUALG_1.theResultSortOf S o) ∪
      FUNCT_1.apply C2 (MSUALG_1.theResultSortOf S o) := by
  have h6 := MSUALG_3.th6 hSne ho hx
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hxn_mem : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      FUNCT_1.apply x n ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
    intro n hn
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
    have hdomCA : n ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) := by
      rw [FUNCT_1.th11 hArOf.1.1.2, A.sorts_ms.2]; exact ⟨hn, hsn⟩
    have hxn := h6.2.2 n hdomCA
    rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hdomCA] at hxn
  rcases mem_bunion_iff.mp hpair with h1 | h2
  · refine mem_bunion_iff.mpr (Or.inl (hC1.2 o x y ho hx hy fun n hn => ?_))
    by_cases hnk : n = k
    · subst hnk; exact h1
    · rw [← hother n hn hnk]
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
      exact eqRefl (hC1.1.2 _ hsn) (hxn_mem n hn)
  · refine mem_bunion_iff.mpr (Or.inr (hC2.2 o x y ho hx hy fun n hn => ?_))
    by_cases hnk : n = k
    · subst hnk; exact h2
    · rw [← hother n hn hnk]
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
      exact eqRefl (hC2.1.2 _ hsn) (hxn_mem n hn)

private theorem den_one_coord_join {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {A : MSUALG_1.MSAlgebra S}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {o C1 C2 x y k : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hx : x ∈ MSUALG_1.Args o A) (hy : y ∈ MSUALG_1.Args o A)
    (hk : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hother : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) → n ≠ k → FUNCT_1.apply x n = FUNCT_1.apply y n)
    (hpair : TARSKI.pair (FUNCT_1.apply x k) (FUNCT_1.apply y k) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (FUNCT_1.apply (MSUALG_1.theArityOf S o) k)) :
    TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x) (FUNCT_1.apply (MSUALG_1.Den o A) y) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o) := by
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
    hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)
  have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hC := msEqJoin_isMSEquivalenceRelation hC1.1 hC2.1
  have hResNe := MSUALG_1.Result_nonEmpty hSne hAne ho
  have hDenMem : ∀ z, z ∈ MSUALG_1.Args o A →
      FUNCT_1.apply (MSUALG_1.Den o A) z ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := fun z hz => by
    have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := A) ho) hResNe hz
    rwa [MSUALG_1.Result_eq hSne ho] at hv
  have h6x := MSUALG_3.th6 hSne ho hx
  have h6y := MSUALG_3.th6 hSne ho hy
  have hkx : k ∈ RELAT_1.dom x := h6x.2.1.symm ▸ hk
  have hdomCA : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) := by
    rw [FUNCT_1.th11 hArOf.1.1.2, A.sorts_ms.2]; exact ⟨hk, hsk⟩
  have hxkMem : FUNCT_1.apply x k ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) := by
    have h := h6x.2.2 k hdomCA; rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hdomCA] at h
  rw [msEqJoin_apply hC1.1 hC2.1 hsk] at hpair
  obtain ⟨f, hfFS, hlen1, hf1, hflen, hstep⟩ :=
    (EQREL_1.th28 (hC1.1.2 _ hsk) (hC2.1.2 _ hsk) hxkMem).mp hpair
  have hfmMem : ∀ m, ORDINAL1.isNatural m → FUNCT_3.one ≤ᵉ m → m ≤ᵉ FINSEQ_1.len f →
      FUNCT_1.apply f m ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) := by
    intro m hm h1m hmle
    by_cases hlt : m <ᵉ FINSEQ_1.len f
    · have hp := hstep m hm h1m hlt
      have hrel : TARSKI.pair (FUNCT_1.apply f m) (FUNCT_1.apply f (m +ᶜ FUNCT_3.one)) ∈
          ZFMISC_1.product (FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k))
            (FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k)) :=
        (mem_bunion_iff.mp hp).elim ((hC1.1.2 _ hsk).1 _) ((hC2.1.2 _ hsk).1 _)
      obtain ⟨a, _, ha, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hrel
      exact (pair_inj heq).1 ▸ ha
    · have hmeq : m = FINSEQ_1.len f :=
        XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal (FINSEQ_1.len_isNatural hfFS)) hmle
          (le_of_not_lt (nat_isExtReal hm) (nat_isExtReal (FINSEQ_1.len_isNatural hfFS)) hlt)
      rw [hmeq, ← hflen]
      have h := h6y.2.2 k hdomCA; rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hdomCA] at h
  have hind : ∀ m, ORDINAL1.isNatural m → FUNCT_3.one ≤ᵉ m → m ≤ᵉ FINSEQ_1.len f →
      TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x)
        (FUNCT_1.apply (MSUALG_1.Den o A) (updateArg x k (FUNCT_1.apply f m))) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o) := by
    refine NAT_1.sch_NatInd (fun m => FUNCT_3.one ≤ᵉ m → m ≤ᵉ FINSEQ_1.len f →
      TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x)
        (FUNCT_1.apply (MSUALG_1.Den o A) (updateArg x k (FUNCT_1.apply f m))) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o)) ?_ ?_
    · intro h10 _
      exact absurd h10 (not_le_of_lt (nat_isExtReal zero_isNatural) (nat_isExtReal one_isNatural) zero_lt_one)
    · intro m hm hih _ hle
      by_cases hm0 : m = (∅ : TarskiSet.{u})
      · subst hm0
        rw [zero_add_one, ← hf1]
        have hEq : updateArg x k (FUNCT_1.apply x k) = x := by
          have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
            (open Classical in fun i => if i = k then FUNCT_1.apply x k else FUNCT_1.apply x i))
          refine FUNCT_1.th2 hspec.1 h6x.1 hspec.2.1 fun i hi => ?_
          have hix : i ∈ RELAT_1.dom x := hspec.2.1 ▸ hi
          by_cases hik : i = k
          · subst hik; exact updateArg_apply_eq hix
          · exact updateArg_apply_ne hix hik
        rw [hEq]
        exact eqRefl (hC.2 _ hres) (hDenMem x hx)
      · have h1m : FUNCT_3.one ≤ᵉ m := one_le_of_ne_zero hm hm0
        have hlt : m <ᵉ FINSEQ_1.len f :=
          ⟨le_trans_nat hm (add_one_isNatural hm) (FINSEQ_1.len_isNatural hfFS) (lt_add_one hm).1 hle, fun heq =>
            not_le_of_lt (nat_isExtReal hm) (nat_isExtReal (add_one_isNatural hm)) (lt_add_one hm) (heq ▸ hle)⟩
        have hmlen : m ≤ᵉ FINSEQ_1.len f := And.left hlt
        have hprev := hih h1m hmlen
        let xm := updateArg x k (FUNCT_1.apply f m)
        let xm1 := updateArg x k (FUNCT_1.apply f (m +ᶜ FUNCT_3.one))
        have hxmArgs : xm ∈ MSUALG_1.Args o A :=
          updateArg_mem_Args hSne ho hx hk (hfmMem m hm h1m hmlen)
        have hxm1Args : xm1 ∈ MSUALG_1.Args o A :=
          updateArg_mem_Args hSne ho hx hk (hfmMem _ (add_one_isNatural hm) (one_le_add_one hm) hle)
        have hstepU : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) xm) (FUNCT_1.apply (MSUALG_1.Den o A) xm1) ∈
            FUNCT_1.apply C1 (MSUALG_1.theResultSortOf S o) ∪ FUNCT_1.apply C2 (MSUALG_1.theResultSortOf S o) := by
          refine den_one_step_union (k := k) hSne ho hC1 hC2 hxmArgs hxm1Args (fun n hn hnk => ?_) ?_
          · have hnx : n ∈ RELAT_1.dom x := h6x.2.1.symm ▸ hn
            rw [updateArg_apply_ne hnx hnk, updateArg_apply_ne hnx hnk]
          · rw [updateArg_apply_eq hkx, updateArg_apply_eq hkx]
            exact hstep m hm h1m hlt
        have hstepC : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) xm) (FUNCT_1.apply (MSUALG_1.Den o A) xm1) ∈
            FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o) := by
          have hsub := th4 hC1.1 hC2.1 _ hres
          rw [PBOOLE.def4 hres] at hsub
          exact hsub _ hstepU
        exact eqTrans (hC.2 _ hres) hprev hstepC
  have hfinal := hind (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hfFS) hlen1
    (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hfFS)))
  rw [← hflen] at hfinal
  have hyEq : updateArg x k (FUNCT_1.apply y k) = y := by
    have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
      (open Classical in fun i => if i = k then FUNCT_1.apply y k else FUNCT_1.apply x i))
    refine FUNCT_1.th2 hspec.1 h6y.1 (hspec.2.1.trans (h6x.2.1.trans h6y.2.1.symm)) fun i hi => ?_
    have hix : i ∈ RELAT_1.dom x := hspec.2.1 ▸ hi
    have hiAr : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6x.2.1 ▸ hix
    by_cases hik : i = k
    · subst hik; exact updateArg_apply_eq hix
    · rw [updateArg_apply_ne hix hik]; exact hother i hiAr hik
  rwa [hyEq] at hfinal

private theorem concat3_apply_eq {a1 b1 x1 y1 : TarskiSet.{u}}
    (ha1 : FINSEQ_1.isFinSequence a1) (hb1 : FINSEQ_1.isFinSequence b1) :
    let p := (a1 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1
    let q := (a1 ^ᶠ FINSEQ_1.singletonSeq y1) ^ᶠ b1
    FUNCT_1.apply p (FINSEQ_1.len a1 +ᶜ FUNCT_3.one) = x1 ∧
    FUNCT_1.apply q (FINSEQ_1.len a1 +ᶜ FUNCT_3.one) = y1 ∧
    ∀ n, n ∈ RELAT_1.dom p → n ≠ FINSEQ_1.len a1 +ᶜ FUNCT_3.one →
      FUNCT_1.apply p n = FUNCT_1.apply q n := by
  intro p q
  have hsx := FINSEQ_1.singletonSeq_isFinSequence x1
  have hsy := FINSEQ_1.singletonSeq_isFinSequence y1
  have hax := FINSEQ_1.concat_isFinSequence ha1 hsx
  have hay := FINSEQ_1.concat_isFinSequence ha1 hsy
  have hpFS := FINSEQ_1.concat_isFinSequence hax hb1
  have hlenSx : FINSEQ_1.len (FINSEQ_1.singletonSeq x1) = FUNCT_3.one :=
    ((FINSEQ_1.th40 hsx).mp rfl).1
  have hlenSy : FINSEQ_1.len (FINSEQ_1.singletonSeq y1) = FUNCT_3.one :=
    ((FINSEQ_1.th40 hsy).mp rfl).1
  have hlenAx : FINSEQ_1.len (a1 ^ᶠ FINSEQ_1.singletonSeq x1) = FINSEQ_1.len a1 +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 ha1 hsx, hlenSx]
  have hlenAy : FINSEQ_1.len (a1 ^ᶠ FINSEQ_1.singletonSeq y1) = FINSEQ_1.len a1 +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 ha1 hsy, hlenSy]
  have hna := FINSEQ_1.len_isNatural ha1
  have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len a1 +ᶜ FUNCT_3.one := one_le_add_one hna
  have hpx : FUNCT_1.apply p (FINSEQ_1.len a1 +ᶜ FUNCT_3.one) = x1 := by
    rw [FINSEQ_1.th64 hax hb1 (add_one_isNatural hna) h1le
      (hlenAx.symm ▸ XXREAL_0.le_refl (nat_isExtReal (add_one_isNatural hna)))]
    rw [FINSEQ_1.th65 ha1 hsx one_isNatural
      (XXREAL_0.le_refl (nat_isExtReal one_isNatural))
      (hlenSx.symm ▸ XXREAL_0.le_refl (nat_isExtReal one_isNatural))]
    exact ((FINSEQ_1.th40 hsx).mp rfl).2
  have hqy : FUNCT_1.apply q (FINSEQ_1.len a1 +ᶜ FUNCT_3.one) = y1 := by
    rw [FINSEQ_1.th64 hay hb1 (add_one_isNatural hna) h1le
      (hlenAy.symm ▸ XXREAL_0.le_refl (nat_isExtReal (add_one_isNatural hna)))]
    rw [FINSEQ_1.th65 ha1 hsy one_isNatural
      (XXREAL_0.le_refl (nat_isExtReal one_isNatural))
      (hlenSy.symm ▸ XXREAL_0.le_refl (nat_isExtReal one_isNatural))]
    exact ((FINSEQ_1.th40 hsy).mp rfl).2
  refine ⟨hpx, hqy, fun n hn hne => ?_⟩
  have hnnat : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (FINSEQ_1.dom_subset_NAT hpFS n hn)
  have ⟨h1n, hnle⟩ := (FINSEQ_1.th1 hnnat).mp ((FINSEQ_1.def3 hpFS).symm ▸ hn)
  rw [FINSEQ_1.th22 hax hb1, hlenAx] at hnle
  by_cases hleA : n ≤ᵉ FINSEQ_1.len a1
  · have hleAx : n ≤ᵉ FINSEQ_1.len (a1 ^ᶠ FINSEQ_1.singletonSeq x1) :=
      hlenAx.symm ▸ le_trans_nat hnnat hna (add_one_isNatural hna) hleA (lt_add_one hna).1
    have hleAy : n ≤ᵉ FINSEQ_1.len (a1 ^ᶠ FINSEQ_1.singletonSeq y1) :=
      hlenAy.symm ▸ le_trans_nat hnnat hna (add_one_isNatural hna) hleA (lt_add_one hna).1
    rw [FINSEQ_1.th64 hax hb1 hnnat h1n hleAx, FINSEQ_1.th64 hay hb1 hnnat h1n hleAy,
        FINSEQ_1.th64 ha1 hsx hnnat h1n hleA, FINSEQ_1.th64 ha1 hsy hnnat h1n hleA]
  · have hgtA : FINSEQ_1.len a1 <ᵉ n :=
      lt_of_not_le (nat_isExtReal hnnat) (nat_isExtReal hna) hleA
    have hgeA1 : FINSEQ_1.len a1 +ᶜ FUNCT_3.one ≤ᵉ n := add_one_le_of_lt hna hnnat hgtA
    obtain ⟨j, hjnat, hneq⟩ := NAT_1.th10 (add_one_isNatural hna) hnnat hgeA1
    have hjne0 : j ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      rw [h0, add_zero_nat (add_one_isNatural hna)] at hneq
      exact hne hneq
    have h1j : FUNCT_3.one ≤ᵉ j := one_le_of_ne_zero hjnat hjne0
    have hjle : j ≤ᵉ FINSEQ_1.len b1 := by
      rw [hneq] at hnle
      exact (XREAL_1.th6 (nat_isReal hjnat) (nat_isReal (FINSEQ_1.len_isNatural hb1)) (nat_isReal (add_one_isNatural hna))).mpr
        (by rwa [XCMPLX_0.add_comm (nat_isComplex hjnat) (nat_isComplex (add_one_isNatural hna)),
                 XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hb1)) (nat_isComplex (add_one_isNatural hna))])
    rw [hneq, ← hlenAx, FINSEQ_1.th65 hax hb1 hjnat h1j hjle, hlenAx, ← hlenAy, FINSEQ_1.th65 hay hb1 hjnat h1j hjle]

/-- MSUALG_5:12 (Th12): Single-coordinate replacement in C1 ∪ C2. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {o C1 C2 x1 y1 a1 b1 x y : TarskiSet.{u}}
    (ho : o ∈ S.carrier')
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (ha1 : FINSEQ_1.isFinSequence a1) (hb1 : FINSEQ_1.isFinSequence b1)
    (hpair : TARSKI.pair x1 y1 ∈
      FUNCT_1.apply C1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) (FINSEQ_1.len a1 +ᶜ FUNCT_3.one)) ∪
      FUNCT_1.apply C2 (FUNCT_1.apply (MSUALG_1.theArityOf S o) (FINSEQ_1.len a1 +ᶜ FUNCT_3.one)))
    (hx : x ∈ MSUALG_1.Args o A) (hy : y ∈ MSUALG_1.Args o A)
    (hxeq : x = (a1 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1)
    (hyeq : y = (a1 ^ᶠ FINSEQ_1.singletonSeq y1) ^ᶠ b1) :
    TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x) (FUNCT_1.apply (MSUALG_1.Den o A) y) ∈
      FUNCT_1.apply C1 (MSUALG_1.theResultSortOf S o) ∪
      FUNCT_1.apply C2 (MSUALG_1.theResultSortOf S o) := by
  have ⟨hpx, hqy, hother⟩ := concat3_apply_eq (x1 := x1) (y1 := y1) ha1 hb1
  have h6x := MSUALG_3.th6 hSne ho hx
  subst hxeq; subst hyeq
  refine den_one_step_union hSne ho hC1 hC2 hx hy (fun n hn hne => hother n (h6x.2.1.symm ▸ hn) hne) ?_
  rw [hpx, hqy]; exact hpair

/-- MSUALG_5:13 (Th13): Single-coordinate replacement along C = C1 "\/" C2. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {o C1 C2 C x1 y1 n a1 a2 b1 x : TarskiSet.{u}}
    (ho : o ∈ S.carrier')
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hCeq : C = msEqJoin S.carrier A.Sorts C1 C2)
    (hn : ORDINAL1.isNatural n)
    (_ha1 : FINSEQ_1.isFinSequence a1) (ha2 : FINSEQ_1.isFinSequence a2) (hb1 : FINSEQ_1.isFinSequence b1)
    (hlen1 : FINSEQ_1.len a1 = n) (hlen2 : FINSEQ_1.len a1 = FINSEQ_1.len a2)
    (hprev : TARSKI.pair
      (FUNCT_1.apply (MSUALG_1.Den o A) ((a1 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1))
      (FUNCT_1.apply (MSUALG_1.Den o A) ((a2 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1)) ∈
      FUNCT_1.apply C (MSUALG_1.theResultSortOf S o))
    (hxy1 : TARSKI.pair x1 y1 ∈ FUNCT_1.apply C (FUNCT_1.apply (MSUALG_1.theArityOf S o) (n +ᶜ FUNCT_3.one)))
    (hx : x ∈ MSUALG_1.Args o A) (hxeq : x = (a1 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1)
    (hx2 : (a2 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1 ∈ MSUALG_1.Args o A)
    (hy2 : (a2 ^ᶠ FINSEQ_1.singletonSeq y1) ^ᶠ b1 ∈ MSUALG_1.Args o A) :
    TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x)
      (FUNCT_1.apply (MSUALG_1.Den o A) ((a2 ^ᶠ FINSEQ_1.singletonSeq y1) ^ᶠ b1)) ∈
      FUNCT_1.apply C (MSUALG_1.theResultSortOf S o) := by
  subst hCeq; subst hxeq
  have hlenA2 : FINSEQ_1.len a2 = n := hlen2.symm.trans hlen1
  have ⟨hpx, hqy, hother⟩ := concat3_apply_eq (x1 := x1) (y1 := y1) ha2 hb1
  have h6x2 := MSUALG_3.th6 hSne ho hx2
  have hax2 := FINSEQ_1.concat_isFinSequence ha2 (FINSEQ_1.singletonSeq_isFinSequence x1)
  have hx2FS := FINSEQ_1.concat_isFinSequence hax2 hb1
  have hkDom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    rw [← h6x2.2.1, ← FINSEQ_1.def3 hx2FS]
    refine (FINSEQ_1.th1 (add_one_isNatural hn)).mpr ⟨one_le_add_one hn, ?_⟩
    rw [FINSEQ_1.th22 hax2 hb1, FINSEQ_1.th22 ha2 (FINSEQ_1.singletonSeq_isFinSequence x1),
        ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x1)).mp rfl).1, hlenA2]
    exact NAT_1.th11 (add_one_isNatural hn) (FINSEQ_1.len_isNatural hb1)
  have hstep : TARSKI.pair
      (FUNCT_1.apply (MSUALG_1.Den o A) ((a2 ^ᶠ FINSEQ_1.singletonSeq x1) ^ᶠ b1))
      (FUNCT_1.apply (MSUALG_1.Den o A) ((a2 ^ᶠ FINSEQ_1.singletonSeq y1) ^ᶠ b1)) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o) := by
    refine den_one_coord_join hSne hAne ho hC1 hC2 hx2 hy2 hkDom
      (fun m hm hne => hother m (h6x2.2.1.symm ▸ hm) (hlenA2.symm ▸ hne)) ?_
    rw [← hlenA2, hpx, hqy, hlenA2]; exact hxy1
  have hC := msEqJoin_isMSEquivalenceRelation hC1.1 hC2.1
  have hres := MSUALG_1.theResultSortOf_mem hSne ho
  have hResNe := MSUALG_1.Result_nonEmpty hSne hAne ho
  have hDenMem : ∀ z, z ∈ MSUALG_1.Args o A →
      FUNCT_1.apply (MSUALG_1.Den o A) z ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := fun z hz => by
    have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := A) ho) hResNe hz
    rwa [MSUALG_1.Result_eq hSne ho] at hv
  exact eqTrans (hC.2 _ hres) hprev hstep

/-- Helper: blend the first m coordinates of y with the remaining coordinates of x. -/
private noncomputable def blendArgs (x y m : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  MSAFREE.mkFunc (RELAT_1.dom x) (fun i => if i ≤ᵉ m then FUNCT_1.apply y i else FUNCT_1.apply x i)

private theorem blendArgs_mem_Args {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {A : MSUALG_1.MSAlgebra S}
    {o x y m : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o A) (hy : y ∈ MSUALG_1.Args o A) :
    blendArgs x y m ∈ MSUALG_1.Args o A := by
  have h6x := MSUALG_3.th6 hSne ho hx
  have h6y := MSUALG_3.th6 hSne ho hy
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
    (open Classical in fun i => if i ≤ᵉ m then FUNCT_1.apply y i else FUNCT_1.apply x i))
  have hcompFun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction hArOf.1.1 A.sorts_ms.1
  have hdomComp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2, A.sorts_ms.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  rw [MSUALG_1.Args_eq ho]
  refine (CARD_3.def5 hcompFun _).mpr ⟨_, hspec.1, rfl, (hspec.2.1.trans h6x.2.1).trans hdomComp.symm, fun k hk => ?_⟩
  have hkAr : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdomComp ▸ hk
  have hkx : k ∈ RELAT_1.dom x := h6x.2.1.symm ▸ hkAr
  rw [hspec.2.2 k hkx]
  split
  · exact h6y.2.2 k hk
  · exact h6x.2.2 k hk

/-- MSUALG_5:14 (Th14): C = C1 "\/" C2 preserves every operation Den(o, A). -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {o C1 C2 C x y : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hCeq : C = msEqJoin S.carrier A.Sorts C1 C2)
    (hx : x ∈ MSUALG_1.Args o A) (hy : y ∈ MSUALG_1.Args o A)
    (hrel : ∀ n, n ∈ RELAT_1.dom x →
      TARSKI.pair (FUNCT_1.apply x n) (FUNCT_1.apply y n) ∈
        FUNCT_1.apply C (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) :
    TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x) (FUNCT_1.apply (MSUALG_1.Den o A) y) ∈
      FUNCT_1.apply C (MSUALG_1.theResultSortOf S o) := by
  subst hCeq
  have h6x := MSUALG_3.th6 hSne ho hx
  have h6y := MSUALG_3.th6 hSne ho hy
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hC := msEqJoin_isMSEquivalenceRelation hC1.1 hC2.1
  have hres := MSUALG_1.theResultSortOf_mem hSne ho
  have hResNe := MSUALG_1.Result_nonEmpty hSne hAne ho
  have hDenMem : ∀ z, z ∈ MSUALG_1.Args o A →
      FUNCT_1.apply (MSUALG_1.Den o A) z ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := fun z hz => by
    have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := A) ho) hResNe hz
    rwa [MSUALG_1.Result_eq hSne ho] at hv
  have hind : ∀ m, ORDINAL1.isNatural m → m ≤ᵉ FINSEQ_1.len (MSUALG_1.theArityOf S o) →
      TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x)
        (FUNCT_1.apply (MSUALG_1.Den o A) (blendArgs x y m)) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o) := by
    refine NAT_1.sch_NatInd (fun m => m ≤ᵉ FINSEQ_1.len (MSUALG_1.theArityOf S o) →
      TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) x)
        (FUNCT_1.apply (MSUALG_1.Den o A) (blendArgs x y m)) ∈
      FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o)) ?_ ?_
    · intro _
      have hEq : blendArgs x y (∅ : TarskiSet.{u}) = x := by
        have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
          (open Classical in fun i => if i ≤ᵉ (∅ : TarskiSet.{u}) then FUNCT_1.apply y i else FUNCT_1.apply x i))
        refine FUNCT_1.th2 hspec.1 h6x.1 hspec.2.1 fun i hi => ?_
        have hix : i ∈ RELAT_1.dom x := hspec.2.1 ▸ hi
        have hiAr : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6x.2.1 ▸ hix
        have hinat : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr (FINSEQ_1.dom_subset_NAT hArOf.1 i hiAr)
        have h1i : FUNCT_3.one ≤ᵉ i := ((FINSEQ_1.th1 hinat).mp ((FINSEQ_1.def3 hArOf.1).symm ▸ hiAr)).1
        have hnot : ¬ (i ≤ᵉ (∅ : TarskiSet.{u})) := fun hle =>
          not_le_of_lt (nat_isExtReal zero_isNatural) (nat_isExtReal one_isNatural) zero_lt_one
            (le_trans_nat one_isNatural hinat zero_isNatural h1i hle)
        unfold blendArgs MSAFREE.mkFunc; rw [hspec.2.2 i hix, ite_eq_right hnot]
      rw [hEq]; exact eqRefl (hC.2 _ hres) (hDenMem x hx)
    · intro m hm hih hle
      have hprev := hih (le_trans_nat hm (add_one_isNatural hm) (FINSEQ_1.len_isNatural hArOf.1) (lt_add_one hm).1 hle)
      let bm := blendArgs x y m
      let bm1 := blendArgs x y (m +ᶜ FUNCT_3.one)
      have hbmArgs : bm ∈ MSUALG_1.Args o A := blendArgs_mem_Args hSne ho hx hy
      have hbm1Args : bm1 ∈ MSUALG_1.Args o A := blendArgs_mem_Args hSne ho hx hy
      have hkAr : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        rw [← FINSEQ_1.def3 hArOf.1]
        exact (FINSEQ_1.th1 (add_one_isNatural hm)).mpr ⟨one_le_add_one hm, hle⟩
      have hkx : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom x := h6x.2.1.symm ▸ hkAr
      have hspecM := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
        (open Classical in fun i => if i ≤ᵉ m then FUNCT_1.apply y i else FUNCT_1.apply x i))
      have hspecM1 := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
        (open Classical in fun i => if i ≤ᵉ m +ᶜ FUNCT_3.one then FUNCT_1.apply y i else FUNCT_1.apply x i))
      have hstep : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) bm) (FUNCT_1.apply (MSUALG_1.Den o A) bm1) ∈
          FUNCT_1.apply (msEqJoin S.carrier A.Sorts C1 C2) (MSUALG_1.theResultSortOf S o) := by
        refine den_one_coord_join hSne hAne ho hC1 hC2 hbmArgs hbm1Args hkAr (fun i hi hne => ?_) ?_
        · have hix : i ∈ RELAT_1.dom x := h6x.2.1.symm ▸ hi
          have hinat : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr (FINSEQ_1.dom_subset_NAT hArOf.1 i hi)
          change FUNCT_1.apply (blendArgs x y m) i = FUNCT_1.apply (blendArgs x y (m +ᶜ FUNCT_3.one)) i
          unfold blendArgs MSAFREE.mkFunc; rw [hspecM.2.2 i hix, hspecM1.2.2 i hix]
          by_cases him : i ≤ᵉ m
          · rw [ite_eq_left him, ite_eq_left (le_trans_nat hinat hm (add_one_isNatural hm) him (lt_add_one hm).1)]
          · have hgt : m <ᵉ i := lt_of_not_le (nat_isExtReal hinat) (nat_isExtReal hm) him
            have hge1 : m +ᶜ FUNCT_3.one ≤ᵉ i := add_one_le_of_lt hm hinat hgt
            have hgt1 : m +ᶜ FUNCT_3.one <ᵉ i := ⟨hge1, hne.symm⟩
            rw [ite_eq_right him, ite_eq_right (not_le_of_lt (nat_isExtReal (add_one_isNatural hm)) (nat_isExtReal hinat) hgt1)]
        · change TARSKI.pair (FUNCT_1.apply (blendArgs x y m) (m +ᶜ FUNCT_3.one))
            (FUNCT_1.apply (blendArgs x y (m +ᶜ FUNCT_3.one)) (m +ᶜ FUNCT_3.one)) ∈ _
          unfold blendArgs MSAFREE.mkFunc; rw [hspecM.2.2 _ hkx, hspecM1.2.2 _ hkx]
          rw [ite_eq_right (not_le_of_lt (nat_isExtReal hm) (nat_isExtReal (add_one_isNatural hm)) (lt_add_one hm)),
              ite_eq_left (XXREAL_0.le_refl (nat_isExtReal (add_one_isNatural hm)))]
          exact hrel _ hkx
      exact eqTrans (hC.2 _ hres) hprev hstep
  have hfinal := hind (FINSEQ_1.len (MSUALG_1.theArityOf S o)) (FINSEQ_1.len_isNatural hArOf.1)
    (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hArOf.1)))
  have hyEq : blendArgs x y (FINSEQ_1.len (MSUALG_1.theArityOf S o)) = y := by
    have hspec := Classical.choose_spec (MSAFREE.mkFunc_exists (RELAT_1.dom x)
      (open Classical in fun i => if i ≤ᵉ FINSEQ_1.len (MSUALG_1.theArityOf S o) then FUNCT_1.apply y i else FUNCT_1.apply x i))
    refine FUNCT_1.th2 hspec.1 h6y.1 (hspec.2.1.trans (h6x.2.1.trans h6y.2.1.symm)) fun i hi => ?_
    have hix : i ∈ RELAT_1.dom x := hspec.2.1 ▸ hi
    have hiAr : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6x.2.1 ▸ hix
    have hinat : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr (FINSEQ_1.dom_subset_NAT hArOf.1 i hiAr)
    have hle := ((FINSEQ_1.th1 hinat).mp ((FINSEQ_1.def3 hArOf.1).symm ▸ hiAr)).2
    unfold blendArgs MSAFREE.mkFunc; rw [hspec.2.2 i hix, ite_eq_left hle]
  rwa [hyEq] at hfinal

/-- MSUALG_5:15 (Th15): C1 "\/" C2 is an MSCongruence of A. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {C1 C2 : TarskiSet.{u}}
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2) :
    MSUALG_4.isMSCongruence A (msEqJoin S.carrier A.Sorts C1 C2) :=
  ⟨msEqJoin_isMSEquivalenceRelation hC1.1 hC2.1, fun _ _ _ ho hx hy hrel =>
    th14 hSne hAne ho hC1 hC2 rfl hx hy fun n hn =>
      hrel n ((MSUALG_3.th6 hSne ho hx).2.1 ▸ hn)⟩

/-- MSUALG_5:16 (Th16): C1 ∩ C2 is an MSCongruence of A. -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {C1 C2 : TarskiSet.{u}}
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2) :
    MSUALG_4.isMSCongruence A (PBOOLE.msInter S.carrier C1 C2) := by
  refine ⟨th11 hC1.1 hC2.1, fun o x y ho hx hy hrel => ?_⟩
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hres := MSUALG_1.theResultSortOf_mem hSne ho
  rw [PBOOLE.def5 hres]
  refine mem_binter_iff.mpr ⟨hC1.2 o x y ho hx hy fun n hn => ?_, hC2.2 o x y ho hx hy fun n hn => ?_⟩
  · have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
    have h := hrel n hn; rw [PBOOLE.def5 hsn] at h; exact (mem_binter_iff.mp h).1
  · have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
    have h := hrel n hn; rw [PBOOLE.def5 hsn] at h; exact (mem_binter_iff.mp h).2

/-- MSUALG_5:17 (Th17): id (the Sorts of A) is an MSCongruence of A. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_4.isMSCongruence A (MSUALG_3.msId S.carrier A.Sorts) := by
  refine ⟨msId_isMSEquivalenceRelation, fun o x y ho hx hy hrel => ?_⟩
  have h6x := MSUALG_3.th6 hSne ho hx
  have h6y := MSUALG_3.th6 hSne ho hy
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hxy : x = y := by
    refine FUNCT_1.th2 h6x.1 h6y.1 (h6x.2.1.trans h6y.2.1.symm) fun n hn => ?_
    have hnAr : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6x.2.1 ▸ hn
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hnAr, rfl⟩)
    have h := hrel n hnAr; rw [MSUALG_3.def1 hsn] at h
    exact ((RELAT_1.def10 _ _ _).mp h).2
  subst hxy
  have hres := MSUALG_1.theResultSortOf_mem hSne ho
  rw [MSUALG_3.def1 hres]
  have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := A) ho) (MSUALG_1.Result_nonEmpty hSne hAne ho) hx
  rw [MSUALG_1.Result_eq hSne ho] at hv
  exact (RELAT_1.def10 _ _ _).mpr ⟨hv, rfl⟩

/-- MSUALG_5:18 (Th18): [|A.Sorts, A.Sorts|] is an MSCongruence of A. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_4.isMSCongruence A (PBOOLE.msProd S.carrier A.Sorts A.Sorts) := by
  refine ⟨⟨⟨PBOOLE.msProd_isManySortedSet S.carrier A.Sorts A.Sorts, fun s hs => ?_⟩, fun s hs => ?_⟩,
    fun o x y ho hx hy _ => ?_⟩
  · rw [PBOOLE.def16 hs]; exact fun _ h => h
  · rw [PBOOLE.def16 hs]; exact totalRel_isEquivalenceRelation _
  · have hres := MSUALG_1.theResultSortOf_mem hSne ho
    rw [PBOOLE.def16 hres]
    have hResNe := MSUALG_1.Result_nonEmpty hSne hAne ho
    have hvx := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := A) ho) hResNe hx
    have hvy := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := A) ho) hResNe hy
    rw [MSUALG_1.Result_eq hSne ho] at hvx hvy
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨_, _, hvx, hvy, rfl⟩

/-- MSUALG_5:def 6 (Def6): Carrier and SubLattice CongrLatt A of EqRelLattMS A.Sorts. -/
noncomputable def CongrLattCarrier {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) :
    TarskiSet.{u} :=
  AXIOMS.sep (EqRelLattMSCarrier S.carrier A.Sorts) (fun R => MSUALG_4.isMSCongruence A R)

theorem CongrLattCarrier_mem {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {x : TarskiSet.{u}} :
    x ∈ CongrLattCarrier A ↔ MSUALG_4.isMSCongruence A x := by
  unfold CongrLattCarrier; rw [AXIOMS.sep_iff, EqRelLattMSCarrier_mem]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

noncomputable def CongrLatt {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra S) (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    LATTICES.LattStr.{u} where
  carrier := CongrLattCarrier A
  L_meet := REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_meet (CongrLattCarrier A)
  hMeet := by
    have hfun := FUNCT_2.functionOf_isFunction (EqRelLattMS S.carrier A.Sorts).hMeet
    have hdomE := (EqRelLattMS S.carrier A.Sorts).hMeet.2.1 (EqRelLattMS_isLattice S.carrier A.Sorts).1
    have hsub : CongrLattCarrier A ⊆ EqRelLattMSCarrier S.carrier A.Sorts :=
      fun _ h => EqRelLattMSCarrier_mem.mpr (CongrLattCarrier_mem.mp h).1
    have hprodSub : ZFMISC_1.product (CongrLattCarrier A) (CongrLattCarrier A) ⊆
        ZFMISC_1.product (EqRelLattMSCarrier S.carrier A.Sorts) (EqRelLattMSCarrier S.carrier A.Sorts) :=
      ZFMISC_1.th96 hsub hsub
    have hdomR : RELAT_1.dom (REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_meet (CongrLattCarrier A)) =
        ZFMISC_1.product (CongrLattCarrier A) (CongrLattCarrier A) := by
      rw [REALSET1.def2, RELAT_1.th61, hdomE]
      rw [binter_comm]; exact XBOOLE_1.th28 hprodSub
    refine FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hfun) hdomR fun z hz => ?_
    obtain ⟨p, hpd, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hfun).2).mp hz
    rw [FUNCT_1.th47 hfun.2 hpd]
    have hp : p ∈ ZFMISC_1.product (CongrLattCarrier A) (CongrLattCarrier A) := hdomR ▸ hpd
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have haC := CongrLattCarrier_mem.mp ha; have hbC := CongrLattCarrier_mem.mp hb
    change LATTICES.meet (EqRelLattMS S.carrier A.Sorts).toMeetSemiLattStr a b ∈ CongrLattCarrier A
    rw [EqRelLattMS_meet haC.1 hbC.1]
    exact CongrLattCarrier_mem.mpr (th16 hSne haC hbC)
  L_join := REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_join (CongrLattCarrier A)
  hJoin := by
    have hfun := FUNCT_2.functionOf_isFunction (EqRelLattMS S.carrier A.Sorts).hJoin
    have hdomE := (EqRelLattMS S.carrier A.Sorts).hJoin.2.1 (EqRelLattMS_isLattice S.carrier A.Sorts).1
    have hsub : CongrLattCarrier A ⊆ EqRelLattMSCarrier S.carrier A.Sorts :=
      fun _ h => EqRelLattMSCarrier_mem.mpr (CongrLattCarrier_mem.mp h).1
    have hprodSub : ZFMISC_1.product (CongrLattCarrier A) (CongrLattCarrier A) ⊆
        ZFMISC_1.product (EqRelLattMSCarrier S.carrier A.Sorts) (EqRelLattMSCarrier S.carrier A.Sorts) :=
      ZFMISC_1.th96 hsub hsub
    have hdomR : RELAT_1.dom (REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_join (CongrLattCarrier A)) =
        ZFMISC_1.product (CongrLattCarrier A) (CongrLattCarrier A) := by
      rw [REALSET1.def2, RELAT_1.th61, hdomE]
      rw [binter_comm]; exact XBOOLE_1.th28 hprodSub
    refine FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hfun) hdomR fun z hz => ?_
    obtain ⟨p, hpd, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hfun).2).mp hz
    rw [FUNCT_1.th47 hfun.2 hpd]
    have hp : p ∈ ZFMISC_1.product (CongrLattCarrier A) (CongrLattCarrier A) := hdomR ▸ hpd
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have haC := CongrLattCarrier_mem.mp ha; have hbC := CongrLattCarrier_mem.mp hb
    change LATTICES.join (EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr a b ∈ CongrLattCarrier A
    rw [EqRelLattMS_join haC.1 hbC.1]
    exact CongrLattCarrier_mem.mpr (th15 hSne hAne haC hbC)

theorem CongrLatt_meet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {a b : TarskiSet.{u}}
    (ha : MSUALG_4.isMSCongruence A a) (hb : MSUALG_4.isMSCongruence A b) :
    LATTICES.meet (CongrLatt hSne A hAne).toMeetSemiLattStr a b = PBOOLE.msInter S.carrier a b := by
  have hfun := FUNCT_2.functionOf_isFunction (EqRelLattMS S.carrier A.Sorts).hMeet
  have hdomE := (EqRelLattMS S.carrier A.Sorts).hMeet.2.1 (EqRelLattMS_isLattice S.carrier A.Sorts).1
  have hp : TARSKI.pair a b ∈ RELAT_1.dom (REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_meet (CongrLattCarrier A)) := by
    rw [REALSET1.def2, RELAT_1.th61, hdomE]
    exact mem_binter_iff.mpr
      ⟨(ZFMISC_1.def2 _ _ _).mpr ⟨a, b, EqRelLattMSCarrier_mem.mpr ha.1, EqRelLattMSCarrier_mem.mpr hb.1, rfl⟩,
       (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, CongrLattCarrier_mem.mpr ha, CongrLattCarrier_mem.mpr hb, rfl⟩⟩
  change FUNCT_1.apply (REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_meet (CongrLattCarrier A)) (TARSKI.pair a b) = _
  rw [REALSET1.def2, FUNCT_1.th47 hfun.2 (by rw [← REALSET1.def2]; exact hp)]
  exact EqRelLattMS_meet ha.1 hb.1

theorem CongrLatt_join {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {a b : TarskiSet.{u}}
    (ha : MSUALG_4.isMSCongruence A a) (hb : MSUALG_4.isMSCongruence A b) :
    LATTICES.join (CongrLatt hSne A hAne).toJoinSemiLattStr a b = msEqJoin S.carrier A.Sorts a b := by
  have hfun := FUNCT_2.functionOf_isFunction (EqRelLattMS S.carrier A.Sorts).hJoin
  have hdomE := (EqRelLattMS S.carrier A.Sorts).hJoin.2.1 (EqRelLattMS_isLattice S.carrier A.Sorts).1
  have hp : TARSKI.pair a b ∈ RELAT_1.dom (REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_join (CongrLattCarrier A)) := by
    rw [REALSET1.def2, RELAT_1.th61, hdomE]
    exact mem_binter_iff.mpr
      ⟨(ZFMISC_1.def2 _ _ _).mpr ⟨a, b, EqRelLattMSCarrier_mem.mpr ha.1, EqRelLattMSCarrier_mem.mpr hb.1, rfl⟩,
       (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, CongrLattCarrier_mem.mpr ha, CongrLattCarrier_mem.mpr hb, rfl⟩⟩
  change FUNCT_1.apply (REALSET1.restrictBinOp (EqRelLattMS S.carrier A.Sorts).L_join (CongrLattCarrier A)) (TARSKI.pair a b) = _
  rw [REALSET1.def2, FUNCT_1.th47 hfun.2 (by rw [← REALSET1.def2]; exact hp)]
  exact EqRelLattMS_join ha.1 hb.1

theorem CongrLatt_isSubLattice {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra S) (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    NAT_LAT.isSubLattice (EqRelLattMS S.carrier A.Sorts) (CongrLatt hSne A hAne) := by
  have hE := EqRelLattMS_isLattice S.carrier A.Sorts
  have hLat : LATTICES.isLattice (CongrLatt hSne A hAne) := by
    refine ⟨fun he => not_mem_empty (MSUALG_3.msId S.carrier A.Sorts) (he ▸ CongrLattCarrier_mem.mpr (th17 hSne hAne)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      have h1 := CongrLattCarrier_mem.mp ha; have h2 := CongrLattCarrier_mem.mp hb
      rw [CongrLatt_join hSne hAne h1 h2, CongrLatt_join hSne hAne h2 h1]
      unfold msEqJoin; rw [PBOOLE.msUnion_comm]
    · intro a b c ha hb hc
      have h1 := CongrLattCarrier_mem.mp ha; have h2 := CongrLattCarrier_mem.mp hb; have h3 := CongrLattCarrier_mem.mp hc
      rw [CongrLatt_join hSne hAne h1 h2, CongrLatt_join hSne hAne (th15 hSne hAne h1 h2) h3,
          CongrLatt_join hSne hAne h2 h3, CongrLatt_join hSne hAne h1 (th15 hSne hAne h2 h3)]
      exact (th8 h1.1 h2.1 h3.1).symm
    · intro a b ha hb
      have h1 := CongrLattCarrier_mem.mp ha; have h2 := CongrLattCarrier_mem.mp hb
      rw [CongrLatt_meet hSne hAne h1 h2, CongrLatt_join hSne hAne (th16 hSne h1 h2) h2]
      have hcomm : msEqJoin S.carrier A.Sorts (PBOOLE.msInter S.carrier a b) b =
          msEqJoin S.carrier A.Sorts b (PBOOLE.msInter S.carrier b a) := by
        unfold msEqJoin; rw [PBOOLE.msUnion_comm, PBOOLE.msInter_comm]
      rw [hcomm]; exact th10 h2.1 h1.1 rfl
    · intro a b ha hb
      have h1 := CongrLattCarrier_mem.mp ha; have h2 := CongrLattCarrier_mem.mp hb
      rw [CongrLatt_meet hSne hAne h1 h2, CongrLatt_meet hSne hAne h2 h1, PBOOLE.msInter_comm]
    · intro a b c ha hb hc
      have h1 := CongrLattCarrier_mem.mp ha; have h2 := CongrLattCarrier_mem.mp hb; have h3 := CongrLattCarrier_mem.mp hc
      rw [CongrLatt_meet hSne hAne h1 h2, CongrLatt_meet hSne hAne (th16 hSne h1 h2) h3,
          CongrLatt_meet hSne hAne h2 h3, CongrLatt_meet hSne hAne h1 (th16 hSne h2 h3)]
      exact ms_eq (PBOOLE.msInter_isManySortedSet _ _ _) (PBOOLE.msInter_isManySortedSet _ _ _) fun i hi => by
        rw [PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, XBOOLE_1.th16]
    · intro a b ha hb
      have h1 := CongrLattCarrier_mem.mp ha; have h2 := CongrLattCarrier_mem.mp hb
      rw [CongrLatt_join hSne hAne h1 h2, CongrLatt_meet hSne hAne h1 (th15 hSne hAne h1 h2)]
      exact th9 h1.1 h2.1
  exact ⟨hLat, fun _ h => EqRelLattMSCarrier_mem.mpr (CongrLattCarrier_mem.mp h).1, rfl, rfl⟩

/-- Registration: CongrLatt A is bounded. -/
theorem CongrLatt_isBounded {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra S) (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    LATTICES.isBounded (CongrLatt hSne A hAne) := by
  have hId := th17 hSne hAne
  have hTot := th18 hSne hAne
  constructor
  · refine ⟨MSUALG_3.msId S.carrier A.Sorts, CongrLattCarrier_mem.mpr hId, fun a ha => ?_⟩
    have haC := CongrLattCarrier_mem.mp ha
    have hIdSub : ∀ s, s ∈ S.carrier → FUNCT_1.apply (MSUALG_3.msId S.carrier A.Sorts) s ⊆ FUNCT_1.apply a s := by
      intro s hs p hp
      rw [MSUALG_3.def1 hs] at hp
      obtain ⟨x, y, rfl⟩ := RELAT_1.id_isRelation _ p hp
      have ⟨hx, hxy⟩ := (RELAT_1.def10 _ x y).mp hp
      subst hxy; exact eqRefl (haC.1.2 s hs) hx
    have h1 : PBOOLE.msInter S.carrier (MSUALG_3.msId S.carrier A.Sorts) a = MSUALG_3.msId S.carrier A.Sorts :=
      ms_eq (PBOOLE.msInter_isManySortedSet _ _ _) hId.1.1.1 fun s hs => by
        rw [PBOOLE.def5 hs]; exact XBOOLE_1.th28 (hIdSub s hs)
    rw [CongrLatt_meet hSne hAne hId haC, CongrLatt_meet hSne hAne haC hId]
    exact ⟨h1, (PBOOLE.msInter_comm _ _ _).trans h1⟩
  · refine ⟨PBOOLE.msProd S.carrier A.Sorts A.Sorts, CongrLattCarrier_mem.mpr hTot, fun a ha => ?_⟩
    have haC := CongrLattCarrier_mem.mp ha
    have hEq : msEqJoin S.carrier A.Sorts (PBOOLE.msProd S.carrier A.Sorts A.Sorts) a =
        PBOOLE.msProd S.carrier A.Sorts A.Sorts := by
      exact (th6 hTot.1 haC.1 hTot.1
        (fun s hs p hp => by
          rw [PBOOLE.def4 hs] at hp
          rcases mem_bunion_iff.mp hp with h1 | h2
          · exact h1
          · rw [PBOOLE.def16 hs]; exact (haC.1.1.2 s hs) p h2)
        (fun E _ hsub s hs p hp => by
          have h := hsub s hs p; rw [PBOOLE.def4 hs] at h
          exact h (mem_bunion_iff.mpr (Or.inl hp)))).symm
    rw [CongrLatt_join hSne hAne hTot haC, CongrLatt_join hSne hAne haC hTot]
    have hEq2 : msEqJoin S.carrier A.Sorts a (PBOOLE.msProd S.carrier A.Sorts A.Sorts) =
        PBOOLE.msProd S.carrier A.Sorts A.Sorts := by
      exact (th6 haC.1 hTot.1 hTot.1
        (fun s hs p hp => by
          rw [PBOOLE.def4 hs] at hp
          rcases mem_bunion_iff.mp hp with h1 | h2
          · rw [PBOOLE.def16 hs]; exact (haC.1.1.2 s hs) p h1
          · exact h2)
        (fun E _ hsub s hs p hp => by
          have h := hsub s hs p; rw [PBOOLE.def4 hs] at h
          exact h (mem_bunion_iff.mpr (Or.inr hp)))).symm
    exact ⟨hEq, hEq2⟩