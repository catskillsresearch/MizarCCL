module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.CARD_3
public import MizarCCL.EQREL_1
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.NAT_LAT
public import MizarCCL.PBOOLE
public import MizarCCL.MSSUBFAM
public import MizarCCL.CLOSURE2
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_4
public import MizarCCL.MSUALG_5
public import MizarCCL.MSUALG_7

/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# MSUALG_8: More on the Lattice of Congruences in a Many Sorted Algebra

Faithful 1-to-1 Lean 4 translation of Mizar MML article `MSUALG_8`
(`vendor/mml/msualg_8.miz`) by Robert Milewski (1996).

Covers:
- `Th1`, `sch_NonUniqSeqEx`, `Th2`–`Th10`, and cluster registrations
  `EqRelLatt_isBounded` and `EqRelLatt_isComplete`.
- `Th11`, `Def1` (`CongrCl_elem`), `Def2` (`CongrCl_set`), `Th12`–`Th16`,
  `Def3` (`EqRelSet`), `Th17`–`Th20`, and cluster registration
  `CongrLatt_isMeetAndJoinInheriting`.
-/

@[expose] public section

namespace MSUALG_8

universe u

/-! ## Local Arithmetic and Relation Helpers -/

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  unfold FUNCT_3.one ORDINAL1.succ
  exact TARSKI.extensionality fun z => by
    rw [XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff z).mp h0).elim) id⟩

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  one_eq_succ_zero ▸ ORDINAL1.succ_isNatural zero_isNat

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th19 n hn

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  NUMBERS.th31 n (nat_isReal hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  NUMBERS.th11 n (nat_isReal hn)

private theorem le_refl_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.le n n :=
  XXREAL_0.le_refl (nat_isExtReal hn)

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem lt_of_lt_of_le_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c :=
  ⟨le_trans_nat ha hb hc h1.1 h2, fun heq => h1.2 (le_antisymm_nat ha hb h1.1 (heq ▸ h2))⟩

private theorem add_comm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XCMPLX_0.add a b = XCMPLX_0.add b a := by
  rw [XCMPLX_0.add_real (nat_isReal ha) (nat_isReal hb), XCMPLX_0.add_real (nat_isReal hb) (nat_isReal ha)]
  exact ARYTM_0.add_comm (nat_isReal ha) (nat_isReal hb)

private theorem add_assoc_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    XCMPLX_0.add (XCMPLX_0.add a b) c = XCMPLX_0.add a (XCMPLX_0.add b c) :=
  (XCMPLX_1.th1 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc)).symm

private theorem add_zero_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    XCMPLX_0.add a (∅ : TarskiSet.{u}) = a := by
  have hc := nat_isComplex ha
  rw [← XCMPLX_1.th14 hc, XCMPLX_0.add_comm hc (XCMPLX_0.sub_isComplex hc hc)]
  exact (XCMPLX_1.th27 hc hc).symm

private theorem zero_add_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) a = a :=
  (add_comm_nat zero_isNat ha).trans (add_zero_nat ha)

private theorem add_le_right_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XXREAL_0.le a (XCMPLX_0.add a b) :=
  NAT_1.th11 ha hb

private theorem lt_succ_iff_le_nat {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    XXREAL_0.lt m (XCMPLX_0.add n (FUNCT_3.one : TarskiSet.{u})) ↔ XXREAL_0.le m n :=
  NAT_1.th13 hm hn

private theorem succ_le_iff_lt_nat {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    XXREAL_0.le (XCMPLX_0.add m (FUNCT_3.one : TarskiSet.{u})) n ↔ XXREAL_0.lt m n := by
  have hm1 := NAT_1.add_isNatural hm one_isNat
  constructor
  · intro hle
    have hlt1 : XXREAL_0.lt m (XCMPLX_0.add m FUNCT_3.one) :=
      (lt_succ_iff_le_nat hm hm).mpr (le_refl_nat hm)
    exact lt_of_lt_of_le_nat hm hm1 hn hlt1 hle
  · intro hlt
    rcases XXREAL_0.le_connected (nat_isExtReal hm1) (nat_isExtReal hn) with hle | hge
    · exact hle
    · by_cases heq : XCMPLX_0.add m FUNCT_3.one = n
      · rw [heq]; exact le_refl_nat hn
      · have hlt2 : XXREAL_0.lt n (XCMPLX_0.add m FUNCT_3.one) := ⟨hge, fun h => heq h.symm⟩
        have hnm : XXREAL_0.le n m := (lt_succ_iff_le_nat hn hm).mp hlt2
        exact False.elim (hlt.2 (le_antisymm_nat hm hn hlt.1 hnm))

private theorem sub_add_cancel_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    XCMPLX_0.sub (XCMPLX_0.add a b) b = a :=
  (XCMPLX_1.th26 (nat_isComplex ha) (nat_isComplex hb)).symm

private theorem relOf_isRelation {R A B : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R A B) :
    RELAT_1.isRelation R := by
  intro p hp
  rcases (ZFMISC_1.def2 A B p).mp (hR p hp) with ⟨a, b, _, _, rfl⟩
  exact ⟨a, b, rfl⟩

private theorem seg_mem_iff {n k : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n) :
    k ∈ FINSEQ_1.Seg n ↔ ORDINAL1.isNatural k ∧ XXREAL_0.le FUNCT_3.one k ∧ XXREAL_0.le k n := by
  rw [FINSEQ_1.def1 n k]; rfl

/-! ## Section 1: More on the Lattice of Equivalence Relations (`Th1`–`Th10`) -/

/-- `MSUALG_8:1` (`Th1`) — for a natural number `n` and finite sequence `p`,
    `1 ≤ n ∧ n < len p ↔ n ∈ dom p ∧ n + 1 ∈ dom p`. -/
theorem th1 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hp : FINSEQ_1.isFinSequence p) :
    (XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) n ∧ XXREAL_0.lt n (FINSEQ_1.len p)) ↔
      (n ∈ RELAT_1.dom p ∧ XCMPLX_0.add n (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p) := by
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp).symm
  have hlp : ORDINAL1.isNatural (FINSEQ_1.len p) := FINSEQ_1.len_isNatural hp
  have hn1 : ORDINAL1.isNatural (XCMPLX_0.add n FUNCT_3.one) := NAT_1.add_isNatural hn one_isNat
  rw [hdom, seg_mem_iff hlp, seg_mem_iff hlp]
  constructor
  · rintro ⟨h1n, hnlt⟩
    have hn1_le : XXREAL_0.le (XCMPLX_0.add n FUNCT_3.one) (FINSEQ_1.len p) :=
      (succ_le_iff_lt_nat hn hlp).mpr hnlt
    have h1_n1 : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) (XCMPLX_0.add n FUNCT_3.one) :=
      le_trans_nat one_isNat hn hn1 h1n (add_le_right_nat hn one_isNat)
    exact ⟨⟨hn, h1n, hnlt.1⟩, ⟨hn1, h1_n1, hn1_le⟩⟩
  · rintro ⟨⟨_, h1n, _⟩, ⟨_, _, hn1_le⟩⟩
    exact ⟨h1n, (succ_le_iff_lt_nat hn hlp).mp hn1_le⟩

/-- `MSUALG_8:sch 1` (`NonUniqSeqEx`) — existence of a finite sequence `p` with `dom p = Seg A`
    and `∀ k ∈ Seg A, P k (p.k)` given `∀ k ∈ Seg A, ∃ x, P k x`. -/
theorem sch_NonUniqSeqEx {A : TarskiSet.{u}} (hA : ORDINAL1.isNatural A)
    {P : TarskiSet.{u} → TarskiSet.{u} → Prop}
    (hEx : ∀ k, k ∈ FINSEQ_1.Seg A → ∃ x, P k x) :
    ∃ p, FINSEQ_1.isFinSequence p ∧ RELAT_1.dom p = FINSEQ_1.Seg A ∧
      ∀ k, k ∈ FINSEQ_1.Seg A → P k (FUNCT_1.apply p k) := by
  have hExAll : ∀ k, ∃ x, (k ∈ FINSEQ_1.Seg A → P k x) := fun k =>
    Classical.byCases
      (fun hk : k ∈ FINSEQ_1.Seg A => let ⟨x, hx⟩ := hEx k hk; ⟨x, fun _ => hx⟩)
      (fun hk => ⟨∅, fun h => False.elim (hk h)⟩)
  let f : TarskiSet.{u} → TarskiSet.{u} := fun k => Classical.choose (hExAll k)
  let p := PBOOLE.msLambda (FINSEQ_1.Seg A) f
  have hp_ms := PBOOLE.msLambda_isManySortedSet (FINSEQ_1.Seg A) f
  have hp_fs : FINSEQ_1.isFinSequence p := ⟨hp_ms.1, A, hA, hp_ms.2⟩
  refine ⟨p, hp_fs, hp_ms.2, fun k hk => ?_⟩
  rw [PBOOLE.msLambda_apply f hk]
  exact Classical.choose_spec (hExAll k) hk

/-- `MSUALG_8:2` (`Th2`) — order in `EqRelLatt Y` is inclusion: `a [= b ↔ A ⊆ B`. -/
theorem th2 {Y a b : TarskiSet.{u}}
    (ha : EQREL_1.isEquivalenceRelation Y a) (hb : EQREL_1.isEquivalenceRelation Y b) :
    LATTICES.le (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr a b ↔ a ⊆ b := by
  unfold LATTICES.le
  rw [MSUALG_5.EqRelLatt_join ha hb, MSUALG_5.th1 ha hb]
  constructor
  · intro heq
    have hsub_u : a ⊆ a ∪ b := XBOOLE_1.th7
    have hu_sub : a ∪ b ⊆ MSUALG_5.EqCl Y (a ∪ b) :=
      (MSUALG_5.EqCl_spec (XBOOLE_1.th8 ha.1 hb.1)).2.1
    rw [heq] at hu_sub
    exact XBOOLE_1.th1 hsub_u hu_sub
  · intro hab
    have hu : a ∪ b = b := XBOOLE_1.th12 hab
    rw [hu]
    exact MSUALG_5.th2 hb

/-- Cluster registration: `EqRelLatt Y` is bounded. -/
theorem EqRelLatt_isBounded (Y : TarskiSet.{u}) :
    LATTICES.isBounded (MSUALG_5.EqRelLatt Y) := by
  have hLat := MSUALG_5.EqRelLatt_isLattice Y
  have hid : EQREL_1.isEquivalenceRelation Y (RELAT_1.id Y) := EQREL_1.th3 Y
  have hnab : EQREL_1.isEquivalenceRelation Y (EQREL_1.nabla Y) := EQREL_1.th4 Y
  refine ⟨?_, ?_⟩
  · -- lower-bounded by id Y
    refine ⟨RELAT_1.id Y, MSUALG_5.th21.mpr hid, fun a ha => ?_⟩
    have haE := MSUALG_5.th21.mp ha
    have hmeet : LATTICES.meet (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr (RELAT_1.id Y) a = RELAT_1.id Y := by
      rw [MSUALG_5.EqRelLatt_meet hid haE]
      exact EQREL_1.th10 haE
    exact ⟨hmeet, (hLat.2.2.2.2.1 _ _ ha (MSUALG_5.th21.mpr hid)).trans hmeet⟩
  · -- upper-bounded by nabla Y
    refine ⟨EQREL_1.nabla Y, MSUALG_5.th21.mpr hnab, fun a ha => ?_⟩
    have haE := MSUALG_5.th21.mp ha
    have hjoin : LATTICES.join (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr (EQREL_1.nabla Y) a = EQREL_1.nabla Y := by
      rw [MSUALG_5.EqRelLatt_join hnab haE, MSUALG_5.th1 hnab haE]
      have hu : EQREL_1.nabla Y ∪ a = EQREL_1.nabla Y := by
        rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th12 haE.1
      rw [hu]; exact MSUALG_5.th2 hnab
    exact ⟨hjoin, (hLat.2.1 _ _ (MSUALG_5.th21.mpr hnab) ha).symm.trans hjoin⟩

/-- `MSUALG_8:3` (`Th3`) — `Bottom (EqRelLatt Y) = id Y`. -/
theorem th3 (Y : TarskiSet.{u}) :
    LATTICES.Bottom (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr = RELAT_1.id Y := by
  have hB := EqRelLatt_isBounded Y
  have hspec := LATTICES.Bottom_spec hB.1
  have hid : EQREL_1.isEquivalenceRelation Y (RELAT_1.id Y) := EQREL_1.th3 Y
  have h1 : LATTICES.meet (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr
      (LATTICES.Bottom (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr) (RELAT_1.id Y) =
      LATTICES.Bottom (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr :=
    (hspec.2 (RELAT_1.id Y) (MSUALG_5.th21.mpr hid)).1
  have h2 : LATTICES.meet (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr
      (LATTICES.Bottom (MSUALG_5.EqRelLatt Y).toMeetSemiLattStr) (RELAT_1.id Y) = RELAT_1.id Y := by
    have hbE := MSUALG_5.th21.mp hspec.1
    rw [MSUALG_5.EqRelLatt_meet hbE hid, XBOOLE_0.inter_comm]
    exact EQREL_1.th10 hbE
  exact h1.symm.trans h2

/-- `MSUALG_8:4` (`Th4`) — `Top (EqRelLatt Y) = nabla Y`. -/
theorem th4 (Y : TarskiSet.{u}) :
    LATTICES.Top (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr = EQREL_1.nabla Y := by
  have hB := EqRelLatt_isBounded Y
  have hspec := LATTICES.Top_spec hB.2
  have hnab : EQREL_1.isEquivalenceRelation Y (EQREL_1.nabla Y) := EQREL_1.th4 Y
  have h1 : LATTICES.join (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr
      (LATTICES.Top (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr) (EQREL_1.nabla Y) =
      LATTICES.Top (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr :=
    (hspec.2 (EQREL_1.nabla Y) (MSUALG_5.th21.mpr hnab)).1
  have h2 : LATTICES.join (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr
      (LATTICES.Top (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr) (EQREL_1.nabla Y) = EQREL_1.nabla Y := by
    have htE := MSUALG_5.th21.mp hspec.1
    rw [MSUALG_5.EqRelLatt_join htE hnab, MSUALG_5.th1 htE hnab]
    have hsub : LATTICES.Top (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr ⊆ EQREL_1.nabla Y := htE.1
    rw [XBOOLE_1.th12 hsub]
    exact MSUALG_5.th2 hnab
  exact h1.symm.trans h2

/-- `MSUALG_8:6` (`Th6`) — for `X ⊆ EqRelLatt Y`, `⋃ X` is a relation on `Y`. -/
theorem th6 {Y X : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.EqRelLatt Y).carrier) :
    RELSET_1.isRelationOf (TARSKI.union X) Y Y := by
  intro p hp
  rcases (TARSKI.def4 X p).mp hp with ⟨E, hpE, hEX⟩
  exact (MSUALG_5.th21.mp (hX E hEX)).1 p hpE

/-- `MSUALG_8:5` (`Th5`) — `EqRelLatt Y` is a complete lattice. -/
theorem th5 (Y : TarskiSet.{u}) :
    LATTICE3.isCompleteLattice (MSUALG_5.EqRelLatt Y) := by
  rw [MSUALG_7.isCompleteLattice_iff_subset]
  intro X hX
  have hU_rel : RELSET_1.isRelationOf (TARSKI.union X) Y Y := th6 hX
  have hEqCl := MSUALG_5.EqCl_spec hU_rel
  refine ⟨MSUALG_5.EqCl Y (TARSKI.union X), MSUALG_5.th21.mpr hEqCl.1, ?_, ?_⟩
  · intro a ha haX
    have haE := MSUALG_5.th21.mp ha
    refine (th2 haE hEqCl.1).mpr (fun p hp => hEqCl.2.1 p ((TARSKI.def4 X p).mpr ⟨a, hp, haX⟩))
  · intro b hb hXle
    have hbE := MSUALG_5.th21.mp hb
    refine (th2 hEqCl.1 hbE).mpr (hEqCl.2.2 _ hbE (fun p hp => ?_))
    rcases (TARSKI.def4 X p).mp hp with ⟨a, hpa, haX⟩
    have haE := MSUALG_5.th21.mp (hX a haX)
    exact ((th2 haE hbE).mp (hXle a (hX a haX) haX)) p hpa

/-- Cluster registration: `EqRelLatt Y` is complete. -/
theorem EqRelLatt_isComplete (Y : TarskiSet.{u}) :
    LATTICE3.isCompleteLattice (MSUALG_5.EqRelLatt Y) := th5 Y

/-- `MSUALG_8:7` (`Th7`) — for `X ⊆ EqRelLatt Y`, `⋃ X ⊆ "\/" X`. -/
theorem th7 {Y X : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.EqRelLatt Y).carrier) :
    TARSKI.union X ⊆ LATTICE3.Sup X (MSUALG_5.EqRelLatt Y) := by
  have hSup := LATTICE3.Sup_spec (th5 Y) X
  have hSupE := MSUALG_5.th21.mp hSup.1
  intro p hp
  rcases (TARSKI.def4 X p).mp hp with ⟨a, hpa, haX⟩
  have haE := MSUALG_5.th21.mp (hX a haX)
  exact ((th2 haE hSupE).mp (hSup.2.1 a (hX a haX) haX)) p hpa

/-- `MSUALG_8:8` (`Th8`) — for `X ⊆ EqRelLatt Y` and `R = ⋃ X`, `"\/" X = EqCl R`. -/
theorem th8 {Y X R : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.EqRelLatt Y).carrier)
    (hR : R = TARSKI.union X) :
    LATTICE3.Sup X (MSUALG_5.EqRelLatt Y) = MSUALG_5.EqCl Y R := by
  subst hR
  have hComp := th5 Y
  have hSup := LATTICE3.Sup_spec hComp X
  have hSupE := MSUALG_5.th21.mp hSup.1
  have hU_rel : RELSET_1.isRelationOf (TARSKI.union X) Y Y := th6 hX
  have hEqCl := MSUALG_5.EqCl_spec hU_rel
  have hsub1 : MSUALG_5.EqCl Y (TARSKI.union X) ⊆ LATTICE3.Sup X (MSUALG_5.EqRelLatt Y) :=
    hEqCl.2.2 _ hSupE (th7 hX)
  have hsub2 : LATTICE3.Sup X (MSUALG_5.EqRelLatt Y) ⊆ MSUALG_5.EqCl Y (TARSKI.union X) := by
    have hle : LATTICES.le (MSUALG_5.EqRelLatt Y).toJoinSemiLattStr
        (LATTICE3.Sup X (MSUALG_5.EqRelLatt Y)) (MSUALG_5.EqCl Y (TARSKI.union X)) :=
      hSup.2.2 _ (MSUALG_5.th21.mpr hEqCl.1) (fun a ha haX =>
        (th2 (MSUALG_5.th21.mp ha) hEqCl.1).mpr (fun p hp => hEqCl.2.1 p ((TARSKI.def4 X p).mpr ⟨a, hp, haX⟩)))
    exact (th2 hSupE hEqCl.1).mp hle
  exact XBOOLE_0.def10.mpr ⟨hsub2, hsub1⟩

/-- `MSUALG_8:9` (`Th9`) — for `X ⊆ EqRelLatt Y` and `R = ⋃ X`, `R = R~`. -/
theorem th9 {Y X R : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.EqRelLatt Y).carrier)
    (hR : R = TARSKI.union X) :
    R = RELAT_1.converse R := by
  subst hR
  refine TARSKI.extensionality fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases (TARSKI.def4 X p).mp hp with ⟨E, hpE, hEX⟩
    have hEE := MSUALG_5.th21.mp (hX E hEX)
    rcases (RELAT_1.def1 _).mp (relOf_isRelation hEE.1) p hpE with ⟨x, y, rfl⟩
    have hyx : TARSKI.pair y x ∈ E := EQREL_1.th6 hEE.1 hEE.2.1 hEE.2.2.1 hpE
    exact (RELAT_1.def7 _ _ _).mpr ((TARSKI.def4 X _).mpr ⟨E, hyx, hEX⟩)
  · rcases (RELAT_1.def1 _).mp (RELAT_1.converse_isRelation _) p hp with ⟨x, y, rfl⟩
    have hyx := (RELAT_1.def7 _ _ _).mp hp
    rcases (TARSKI.def4 X _).mp hyx with ⟨E, hyxE, hEX⟩
    have hEE := MSUALG_5.th21.mp (hX E hEX)
    exact (TARSKI.def4 X _).mpr ⟨E, EQREL_1.th6 hEE.1 hEE.2.1 hEE.2.2.1 hyxE, hEX⟩

/-- `MSUALG_8:10` (`Th10`) — characterization of `"\/" X` via finite chains of steps in `⋃ X`. -/
theorem th10 {Y X x y : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.EqRelLatt Y).carrier)
    (hx : x ∈ Y) (hy : y ∈ Y) :
    TARSKI.pair x y ∈ LATTICE3.Sup X (MSUALG_5.EqRelLatt Y) ↔
      ∃ f, FINSEQ_1.isFinSequence f ∧ XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) (FINSEQ_1.len f) ∧
        x = FUNCT_1.apply f (FUNCT_3.one : TarskiSet.{u}) ∧
        y = FUNCT_1.apply f (FINSEQ_1.len f) ∧
        ∀ i, ORDINAL1.isNatural i → XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) i →
          XXREAL_0.lt i (FINSEQ_1.len f) →
          TARSKI.pair (FUNCT_1.apply f i)
            (FUNCT_1.apply f (XCMPLX_0.add i (FUNCT_3.one : TarskiSet.{u}))) ∈ TARSKI.union X := by
  have hSup_eq : LATTICE3.Sup X (MSUALG_5.EqRelLatt Y) = MSUALG_5.EqCl Y (TARSKI.union X) :=
    th8 hX rfl
  have hU_rel : RELSET_1.isRelationOf (TARSKI.union X) Y Y := th6 hX
  have hEqCl := MSUALG_5.EqCl_spec hU_rel
  let Chain (u v : TarskiSet.{u}) : Prop :=
    ∃ f, FINSEQ_1.isFinSequence f ∧ XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) (FINSEQ_1.len f) ∧
      u = FUNCT_1.apply f (FUNCT_3.one : TarskiSet.{u}) ∧
      v = FUNCT_1.apply f (FINSEQ_1.len f) ∧
      ∀ i, ORDINAL1.isNatural i → XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) i →
        XXREAL_0.lt i (FINSEQ_1.len f) →
        TARSKI.pair (FUNCT_1.apply f i)
          (FUNCT_1.apply f (XCMPLX_0.add i (FUNCT_3.one : TarskiSet.{u}))) ∈ TARSKI.union X
  let Q := AXIOMS.sep (ZFMISC_1.product Y Y)
    (fun p => ∃ u v, p = TARSKI.pair u v ∧ Chain u v)
  have hQ_mem : ∀ {u v : TarskiSet.{u}}, u ∈ Y → v ∈ Y → (TARSKI.pair u v ∈ Q ↔ Chain u v) := by
    intro u v hu hv
    rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨_, u', v', heq, hc⟩
      rcases XTUPLE_0.th1 heq with ⟨rfl, rfl⟩
      exact hc
    · intro hc
      exact ⟨ZFMISC_1.th87.mpr ⟨hu, hv⟩, u, v, rfl, hc⟩
  have hQ_sub : RELSET_1.isRelationOf Q Y Y := fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
  have hQ_refl : ∀ u, u ∈ Y → TARSKI.pair u u ∈ Q := by
    intro u hu
    refine (hQ_mem hu hu).mpr ?_
    let f := PBOOLE.msLambda (FINSEQ_1.Seg (FUNCT_3.one : TarskiSet.{u})) (fun _ => u)
    have hf_ms := PBOOLE.msLambda_isManySortedSet (FINSEQ_1.Seg (FUNCT_3.one : TarskiSet.{u})) (fun _ => u)
    have hf_fs : FINSEQ_1.isFinSequence f := ⟨hf_ms.1, FUNCT_3.one, one_isNat, hf_ms.2⟩
    have hf_len : FINSEQ_1.len f = FUNCT_3.one :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) one_isNat ((FINSEQ_1.def3 hf_fs).trans hf_ms.2)
    have h1_seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (FUNCT_3.one : TarskiSet.{u}) :=
      (seg_mem_iff one_isNat).mpr ⟨one_isNat, le_refl_nat one_isNat, le_refl_nat one_isNat⟩
    have hf1 : FUNCT_1.apply f FUNCT_3.one = u := PBOOLE.msLambda_apply (fun _ => u) h1_seg
    refine ⟨f, hf_fs, by rw [hf_len]; exact le_refl_nat one_isNat, hf1.symm, hf_len ▸ hf1.symm, fun i hi h1i hilt => ?_⟩
    rw [hf_len] at hilt
    exact False.elim (hilt.2 (le_antisymm_nat hi one_isNat hilt.1 h1i))
  have hQ_symm : ∀ u v, TARSKI.pair u v ∈ Q → TARSKI.pair v u ∈ Q := by
    intro u v huv
    have huv_prod := ZFMISC_1.th87.mp (hQ_sub _ huv)
    rcases (hQ_mem huv_prod.1 huv_prod.2).mp huv with ⟨f, hf_fs, h1f, hfu, hfv, hstep⟩
    have hlf : ORDINAL1.isNatural (FINSEQ_1.len f) := FINSEQ_1.len_isNatural hf_fs
    let g := PBOOLE.msLambda (FINSEQ_1.Seg (FINSEQ_1.len f))
      (fun k => FUNCT_1.apply f (XCMPLX_0.sub (XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one) k))
    have hg_ms := PBOOLE.msLambda_isManySortedSet (FINSEQ_1.Seg (FINSEQ_1.len f))
      (fun k => FUNCT_1.apply f (XCMPLX_0.sub (XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one) k))
    have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg_ms.1, FINSEQ_1.len f, hlf, hg_ms.2⟩
    have hg_len : FINSEQ_1.len g = FINSEQ_1.len f :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) hlf ((FINSEQ_1.def3 hg_fs).trans hg_ms.2)
    have h1_seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
      (seg_mem_iff hlf).mpr ⟨one_isNat, le_refl_nat one_isNat, h1f⟩
    have hlf_seg : FINSEQ_1.len f ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
      (seg_mem_iff hlf).mpr ⟨hlf, h1f, le_refl_nat hlf⟩
    refine (hQ_mem huv_prod.2 huv_prod.1).mpr ⟨g, hg_fs, hg_len ▸ h1f, ?_, ?_, ?_⟩
    · rw [PBOOLE.msLambda_apply _ h1_seg, sub_add_cancel_nat hlf one_isNat, ← hfv]
    · rw [hg_len, PBOOLE.msLambda_apply _ hlf_seg, add_comm_nat hlf one_isNat, sub_add_cancel_nat one_isNat hlf, ← hfu]
    · intro i hi h1i hilt
      rw [hg_len] at hilt
      have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
        (seg_mem_iff hlf).mpr ⟨hi, h1i, hilt.1⟩
      have hi1_seg : XCMPLX_0.add i FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
        (FINSEQ_1.def3 hf_fs ▸ ((th1 hi hf_fs).mp ⟨h1i, hilt⟩).2)
      rw [PBOOLE.msLambda_apply _ hi_seg, PBOOLE.msLambda_apply _ hi1_seg]
      obtain ⟨j, hj, hji⟩ := NAT_1.th10 hi hlf hilt.1
      have hi1_nat := NAT_1.add_isNatural hi one_isNat
      have hj1_nat := NAT_1.add_isNatural hj one_isNat
      have hj_eq : XCMPLX_0.sub (XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one) (XCMPLX_0.add i FUNCT_3.one) = j := by
        have h1 : XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one = XCMPLX_0.add j (XCMPLX_0.add i FUNCT_3.one) := by
          rw [hji, add_comm_nat hi hj, add_assoc_nat hj hi one_isNat]
        rw [h1, sub_add_cancel_nat hj hi1_nat]
      have hj1_eq : XCMPLX_0.sub (XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one) i = XCMPLX_0.add j FUNCT_3.one := by
        have h1 : XCMPLX_0.add (FINSEQ_1.len f) FUNCT_3.one = XCMPLX_0.add (XCMPLX_0.add j FUNCT_3.one) i := by
          rw [hji, add_assoc_nat hi hj one_isNat, add_comm_nat hi hj1_nat]
        rw [h1, sub_add_cancel_nat hj1_nat hi]
      rw [hj_eq, hj1_eq]
      have hj_ne0 : j ≠ (∅ : TarskiSet.{u}) := by
        intro hj0; rw [hj0, add_zero_nat hi] at hji; exact hilt.2 hji.symm
      have h1j : XXREAL_0.le FUNCT_3.one j := by
        have h0lt : XXREAL_0.lt (∅ : TarskiSet.{u}) j := ⟨NAT_1.th2 hj, hj_ne0.symm⟩
        have := (succ_le_iff_lt_nat zero_isNat hj).mpr h0lt
        rwa [zero_add_nat one_isNat] at this
      have hj_lt : XXREAL_0.lt j (FINSEQ_1.len f) := by
        have hle_j : XXREAL_0.le j (FINSEQ_1.len f) := by
          rw [hji, add_comm_nat hi hj]; exact add_le_right_nat hj hi
        refine ⟨hle_j, fun hjeq => ?_⟩
        have hi0 : i = (∅ : TarskiSet.{u}) := by
          have := congrArg (fun z => XCMPLX_0.sub z j) (hji.symm.trans hjeq.symm)
          rw [sub_add_cancel_nat hi hj, XCMPLX_1.th14 (nat_isComplex hj)] at this
          exact this
        have h01 : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one :=
          ⟨NAT_1.th2 one_isNat, fun h => by
            have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
            rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩
        exact h01.2 (le_antisymm_nat zero_isNat one_isNat h01.1 (hi0 ▸ h1i))
      have hstep_j := hstep j hj h1j hj_lt
      have hsym := th9 hX rfl
      rw [hsym]
      exact (RELAT_1.def7 _ _ _).mpr hstep_j
  have hQ_trans : ∀ u v w, TARSKI.pair u v ∈ Q → TARSKI.pair v w ∈ Q → TARSKI.pair u w ∈ Q := by
    intro u v w huv hvw
    have huv_p := ZFMISC_1.th87.mp (hQ_sub _ huv)
    have hvw_p := ZFMISC_1.th87.mp (hQ_sub _ hvw)
    rcases (hQ_mem huv_p.1 huv_p.2).mp huv with ⟨f, hf_fs, h1f, hfu, hfv, hstepf⟩
    rcases (hQ_mem hvw_p.1 hvw_p.2).mp hvw with ⟨g, hg_fs, h1g, hgv, hgw, hstepg⟩
    have hlf : ORDINAL1.isNatural (FINSEQ_1.len f) := FINSEQ_1.len_isNatural hf_fs
    have hlg : ORDINAL1.isNatural (FINSEQ_1.len g) := FINSEQ_1.len_isNatural hg_fs
    obtain ⟨m, hm, hm1⟩ := NAT_1.th10 one_isNat hlg h1g
    have htot_nat : ORDINAL1.isNatural (XCMPLX_0.add (FINSEQ_1.len f) m) :=
      NAT_1.add_isNatural hlf hm
    let h := PBOOLE.msLambda (FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len f) m))
      (fun k => @ite _ (XXREAL_0.le k (FINSEQ_1.len f)) (Classical.propDecidable _)
        (FUNCT_1.apply f k)
        (FUNCT_1.apply g (XCMPLX_0.add (XCMPLX_0.sub k (FINSEQ_1.len f)) FUNCT_3.one)))
    have hh_ms := PBOOLE.msLambda_isManySortedSet (FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len f) m))
      (fun k => @ite _ (XXREAL_0.le k (FINSEQ_1.len f)) (Classical.propDecidable _)
        (FUNCT_1.apply f k)
        (FUNCT_1.apply g (XCMPLX_0.add (XCMPLX_0.sub k (FINSEQ_1.len f)) FUNCT_3.one)))
    have hh_fs : FINSEQ_1.isFinSequence h := ⟨hh_ms.1, XCMPLX_0.add (FINSEQ_1.len f) m, htot_nat, hh_ms.2⟩
    have hh_len : FINSEQ_1.len h = XCMPLX_0.add (FINSEQ_1.len f) m :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hh_fs) htot_nat ((FINSEQ_1.def3 hh_fs).trans hh_ms.2)
    have hlf_le_tot : XXREAL_0.le (FINSEQ_1.len f) (XCMPLX_0.add (FINSEQ_1.len f) m) :=
      add_le_right_nat hlf hm
    have h1_tot : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) (XCMPLX_0.add (FINSEQ_1.len f) m) :=
      le_trans_nat one_isNat hlf htot_nat h1f hlf_le_tot
    refine (hQ_mem huv_p.1 hvw_p.2).mpr ⟨h, hh_fs, hh_len ▸ h1_tot, ?_, ?_, ?_⟩
    · have h1_seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len f) m) :=
        (seg_mem_iff htot_nat).mpr ⟨one_isNat, le_refl_nat one_isNat, h1_tot⟩
      rw [PBOOLE.msLambda_apply _ h1_seg, ite_eq_left h1f, hfu]
    · rw [hh_len]
      have htot_seg : XCMPLX_0.add (FINSEQ_1.len f) m ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len f) m) :=
        (seg_mem_iff htot_nat).mpr ⟨htot_nat, h1_tot, le_refl_nat htot_nat⟩
      rw [PBOOLE.msLambda_apply _ htot_seg]
      by_cases hm0 : m = (∅ : TarskiSet.{u})
      · have htot_eq : XCMPLX_0.add (FINSEQ_1.len f) m = FINSEQ_1.len f := by rw [hm0, add_zero_nat hlf]
        have hlg1 : FINSEQ_1.len g = FUNCT_3.one := by rw [hm1, hm0, add_zero_nat one_isNat]
        have hle_tot : XXREAL_0.le (XCMPLX_0.add (FINSEQ_1.len f) m) (FINSEQ_1.len f) := by
          rw [htot_eq]; exact le_refl_nat hlf
        rw [ite_eq_left hle_tot, htot_eq, ← hfv, hgv, ← hlg1, hgw]
      · have hnot : ¬ XXREAL_0.le (XCMPLX_0.add (FINSEQ_1.len f) m) (FINSEQ_1.len f) := fun hle => by
          have heq := le_antisymm_nat htot_nat hlf hle hlf_le_tot
          have := congrArg (fun z => XCMPLX_0.sub z (FINSEQ_1.len f)) heq
          rw [add_comm_nat hlf hm, sub_add_cancel_nat hm hlf, XCMPLX_1.th14 (nat_isComplex hlf)] at this
          exact hm0 this
        rw [ite_eq_right hnot, add_comm_nat hlf hm, sub_add_cancel_nat hm hlf, add_comm_nat hm one_isNat, ← hm1, hgw]
    · intro i hi h1i hilt
      rw [hh_len] at hilt
      have hi_seg : i ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len f) m) :=
        (seg_mem_iff htot_nat).mpr ⟨hi, h1i, hilt.1⟩
      have hi1_nat : ORDINAL1.isNatural (XCMPLX_0.add i FUNCT_3.one) := NAT_1.add_isNatural hi one_isNat
      have hi1_le_tot : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (XCMPLX_0.add (FINSEQ_1.len f) m) :=
        (succ_le_iff_lt_nat hi htot_nat).mpr hilt
      have hi1_seg : XCMPLX_0.add i FUNCT_3.one ∈ FINSEQ_1.Seg (XCMPLX_0.add (FINSEQ_1.len f) m) :=
        (seg_mem_iff htot_nat).mpr ⟨hi1_nat, le_trans_nat one_isNat hi hi1_nat h1i (add_le_right_nat hi one_isNat), hi1_le_tot⟩
      rw [PBOOLE.msLambda_apply _ hi_seg, PBOOLE.msLambda_apply _ hi1_seg]
      by_cases hltf : XXREAL_0.lt i (FINSEQ_1.len f)
      · have hi1_lef : XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len f) :=
          (succ_le_iff_lt_nat hi hlf).mpr hltf
        rw [ite_eq_left hltf.1, ite_eq_left hi1_lef]
        exact hstepf i hi h1i hltf
      · have hf_lei : XXREAL_0.le (FINSEQ_1.len f) i := by
          rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hlf) with h1 | h2
          · by_cases heq : i = FINSEQ_1.len f
            · exact heq ▸ le_refl_nat hi
            · exact False.elim (hltf ⟨h1, heq⟩)
          · exact h2
        obtain ⟨k, hk, hki⟩ := NAT_1.th10 hlf hi hf_lei
        have hnot1 : ¬ XXREAL_0.le (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len f) := fun hle => by
          have hlt : XXREAL_0.lt i (XCMPLX_0.add i FUNCT_3.one) :=
            (succ_le_iff_lt_nat hi hi1_nat).mp (le_refl_nat hi1_nat)
          exact hltf (lt_of_lt_of_le_nat hi hi1_nat hlf hlt hle)
        rw [ite_eq_right hnot1]
        have hk1_nat : ORDINAL1.isNatural (XCMPLX_0.add k FUNCT_3.one) := NAT_1.add_isNatural hk one_isNat
        have hsub1 : XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.add i FUNCT_3.one) (FINSEQ_1.len f)) FUNCT_3.one =
            XCMPLX_0.add (XCMPLX_0.add k FUNCT_3.one) FUNCT_3.one := by
          have h1 : XCMPLX_0.add i FUNCT_3.one = XCMPLX_0.add (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len f) := by
            rw [hki, add_assoc_nat hlf hk one_isNat, add_comm_nat hlf hk1_nat]
          rw [h1, sub_add_cancel_nat hk1_nat hlf]
        have h1_k1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add k FUNCT_3.one) := by
          rw [add_comm_nat hk one_isNat]; exact add_le_right_nat one_isNat hk
        have hk_lt_m : XXREAL_0.lt k m := by
          have h1 : XXREAL_0.lt (XCMPLX_0.add (FINSEQ_1.len f) k) (XCMPLX_0.add (FINSEQ_1.len f) m) := hki ▸ hilt
          rcases XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal hm) with hkm | hmk
          · refine ⟨hkm, fun heq => h1.2 (by rw [heq])⟩
          · exfalso
            have hge : XXREAL_0.le (XCMPLX_0.add (FINSEQ_1.len f) m) (XCMPLX_0.add (FINSEQ_1.len f) k) := by
              rw [add_comm_nat hlf hm, add_comm_nat hlf hk]
              exact (XREAL_1.th6 (nat_isReal hm) (nat_isReal hk) (nat_isReal hlf)).mp hmk
            exact h1.2 (le_antisymm_nat (NAT_1.add_isNatural hlf hk) htot_nat h1.1 hge)
        have hk1_ltg : XXREAL_0.lt (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len g) := by
          rw [hm1, add_comm_nat one_isNat hm]
          have hle : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (XCMPLX_0.add m FUNCT_3.one) :=
            (XREAL_1.th6 (nat_isReal hk) (nat_isReal hm) (nat_isReal one_isNat)).mp hk_lt_m.1
          refine ⟨hle, fun heq => hk_lt_m.2 ?_⟩
          have := congrArg (fun z => XCMPLX_0.sub z FUNCT_3.one) heq
          rwa [sub_add_cancel_nat hk one_isNat, sub_add_cancel_nat hm one_isNat] at this
        by_cases hk0 : k = (∅ : TarskiSet.{u})
        · have hi_eq : i = FINSEQ_1.len f := by rw [hki, hk0, add_zero_nat hlf]
          have hle_i : XXREAL_0.le i (FINSEQ_1.len f) := by rw [hi_eq]; exact le_refl_nat hlf
          rw [ite_eq_left hle_i, hsub1, hi_eq, ← hfv, hgv, hk0, zero_add_nat one_isNat]
          exact hstepg FUNCT_3.one one_isNat (le_refl_nat one_isNat) (by rwa [hk0, zero_add_nat one_isNat] at hk1_ltg)
        · have hnoti : ¬ XXREAL_0.le i (FINSEQ_1.len f) := fun hle => by
            have heq := le_antisymm_nat hi hlf hle hf_lei
            have := congrArg (fun z => XCMPLX_0.sub z (FINSEQ_1.len f)) (hki.symm.trans heq)
            rw [add_comm_nat hlf hk, sub_add_cancel_nat hk hlf, XCMPLX_1.th14 (nat_isComplex hlf)] at this
            exact hk0 this
          rw [ite_eq_right hnoti, hsub1]
          have hsub0 : XCMPLX_0.add (XCMPLX_0.sub i (FINSEQ_1.len f)) FUNCT_3.one = XCMPLX_0.add k FUNCT_3.one := by
            rw [hki, add_comm_nat hlf hk, sub_add_cancel_nat hk hlf]
          rw [hsub0]
          exact hstepg (XCMPLX_0.add k FUNCT_3.one) hk1_nat h1_k1 hk1_ltg
  have hQ_eq : EQREL_1.isEquivalenceRelation Y Q := by
    refine ⟨hQ_sub, ?_, ?_, ?_⟩
    · -- PARTFUN1.isTotal Q Y : dom Q = Y
      exact TARSKI.extensionality fun u => ⟨fun hu => by
        rcases (RELAT_1.dom_iff Q u).mp hu with ⟨v, huv⟩
        exact (ZFMISC_1.th87.mp (hQ_sub _ huv)).1,
        fun hu => (RELAT_1.dom_iff Q u).mpr ⟨u, hQ_refl u hu⟩⟩
    · -- RELAT_2.isSymmetric Q
      intro u v _ _ huv
      exact hQ_symm u v huv
    · -- RELAT_2.isTransitive Q
      intro u v w _ _ _ huv hvw
      exact hQ_trans u v w huv hvw
  have hU_sub_Q : TARSKI.union X ⊆ Q := by
    intro p hp
    have hp_prod := hU_rel p hp
    rcases (RELAT_1.def1 _).mp (relOf_isRelation hU_rel) p hp with ⟨u, v, rfl⟩
    have huv := ZFMISC_1.th87.mp hp_prod
    refine (hQ_mem huv.1 huv.2).mpr ?_
    have h2_nat : ORDINAL1.isNatural (XCMPLX_0.add FUNCT_3.one FUNCT_3.one : TarskiSet.{u}) :=
      NAT_1.add_isNatural one_isNat one_isNat
    let two : TarskiSet.{u} := XCMPLX_0.add FUNCT_3.one FUNCT_3.one
    let f := PBOOLE.msLambda (FINSEQ_1.Seg two) (fun k => @ite _ (k = FUNCT_3.one) (Classical.propDecidable _) u v)
    have hf_ms := PBOOLE.msLambda_isManySortedSet (FINSEQ_1.Seg two) (fun k => @ite _ (k = FUNCT_3.one) (Classical.propDecidable _) u v)
    have hf_fs : FINSEQ_1.isFinSequence f := ⟨hf_ms.1, two, h2_nat, hf_ms.2⟩
    have hf_len : FINSEQ_1.len f = two :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) h2_nat ((FINSEQ_1.def3 hf_fs).trans hf_ms.2)
    have h12 : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) two := add_le_right_nat one_isNat one_isNat
    have h1_seg : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg two :=
      (seg_mem_iff h2_nat).mpr ⟨one_isNat, le_refl_nat one_isNat, h12⟩
    have h2_seg : two ∈ FINSEQ_1.Seg two :=
      (seg_mem_iff h2_nat).mpr ⟨h2_nat, h12, le_refl_nat h2_nat⟩
    have h2_ne1 : two ≠ (FUNCT_3.one : TarskiSet.{u}) :=
      ((succ_le_iff_lt_nat one_isNat h2_nat).mp (le_refl_nat h2_nat)).2.symm
    have hf1 : FUNCT_1.apply f FUNCT_3.one = u := by
      rw [PBOOLE.msLambda_apply _ h1_seg, ite_eq_left rfl]
    have hf2 : FUNCT_1.apply f two = v := by
      rw [PBOOLE.msLambda_apply _ h2_seg, ite_eq_right h2_ne1]
    refine ⟨f, hf_fs, hf_len ▸ h12, hf1.symm, hf_len ▸ hf2.symm, fun i hi h1i hilt => ?_⟩
    rw [hf_len] at hilt
    have hi1 : i = FUNCT_3.one :=
      le_antisymm_nat hi one_isNat ((lt_succ_iff_le_nat hi one_isNat).mp hilt) h1i
    rw [hi1]
    change TARSKI.pair (FUNCT_1.apply f FUNCT_3.one) (FUNCT_1.apply f two) ∈ TARSKI.union X
    rw [hf1, hf2]
    exact hp
  rw [hSup_eq]
  constructor
  · intro hxy
    have hsub : MSUALG_5.EqCl Y (TARSKI.union X) ⊆ Q := hEqCl.2.2 Q hQ_eq hU_sub_Q
    exact (hQ_mem hx hy).mp (hsub _ hxy)
  · rintro ⟨f, hf_fs, h1f, hfx, hfy, hstep⟩
    have hlf : ORDINAL1.isNatural (FINSEQ_1.len f) := FINSEQ_1.len_isNatural hf_fs
    have hclaim : ∀ k, ORDINAL1.isNatural k → XXREAL_0.le FUNCT_3.one k →
        XXREAL_0.le k (FINSEQ_1.len f) →
        TARSKI.pair (FUNCT_1.apply f FUNCT_3.one) (FUNCT_1.apply f k) ∈ MSUALG_5.EqCl Y (TARSKI.union X) := by
      refine NAT_1.sch_NatInd (fun n => XXREAL_0.le FUNCT_3.one n → XXREAL_0.le n (FINSEQ_1.len f) →
        TARSKI.pair (FUNCT_1.apply f FUNCT_3.one) (FUNCT_1.apply f n) ∈ MSUALG_5.EqCl Y (TARSKI.union X)) ?_ ?_
      · intro h10 _
        exfalso
        have h01 : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one :=
          ⟨NAT_1.th2 one_isNat, fun h => by
            have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
            rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩
        exact h01.2 (le_antisymm_nat zero_isNat one_isNat h01.1 h10)
      · intro n hn ih _ hsn_le
        by_cases hn0 : n = (∅ : TarskiSet.{u})
        · have hsn1 : XCMPLX_0.add n FUNCT_3.one = FUNCT_3.one := by rw [hn0, zero_add_nat one_isNat]
          rw [hsn1, ← hfx]
          exact EQREL_1.th5 hEqCl.1.1 hEqCl.1.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hEqCl.1) hx
        · have h1n : XXREAL_0.le FUNCT_3.one n := by
            have := (succ_le_iff_lt_nat zero_isNat hn).mpr ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩
            rwa [zero_add_nat one_isNat] at this
          have hn_lt : XXREAL_0.lt n (FINSEQ_1.len f) := (succ_le_iff_lt_nat hn hlf).mp hsn_le
          have hprev := ih h1n hn_lt.1
          have hst := hstep n hn h1n hn_lt
          exact EQREL_1.th7 hEqCl.1.1 hEqCl.1.2.1 hEqCl.1.2.2.2 hprev (hEqCl.2.1 _ hst)
    rw [hfx, hfy]
    exact hclaim (FINSEQ_1.len f) hlf h1f (le_refl_nat hlf)

/-! ## Section 2: Lattice of Congruences in a Many Sorted Algebra (`Th11`–`Th20`) -/

/-- `MSUALG_8:11` (`Th11`) — for `B ⊆ CongrLatt A`, `"/\"(B, EqRelLatt A.Sorts)` is an `MSCongruence of A`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {B : TarskiSet.{u}} (hB : B ⊆ (MSUALG_5.CongrLatt hSne A hAne).carrier) :
    MSUALG_4.isMSCongruence A (LATTICE3.Inf B (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice S.carrier A.Sorts
  have hComp := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  have hB_sub : B ⊆ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier := fun x hx =>
    MSUALG_5.EqRelLattMSCarrier_mem.mpr (MSUALG_5.CongrLattCarrier_mem.mp (hB x hx)).1
  have hInf_spec := LATTICE3.Inf_spec hLat hComp B
  have hInf_eq : MSUALG_5.isMSEquivalenceRelation S.carrier A.Sorts
      (LATTICE3.Inf B (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) :=
    MSUALG_5.EqRelLattMSCarrier_mem.mp hInf_spec.1
  refine ⟨hInf_eq, ?_⟩
  by_cases hBne : B = (∅ : TarskiSet.{u})
  · -- When B = ∅, Inf ∅ = Top (EqRelLattMS) = msProd S.carrier A.Sorts A.Sorts, which is a congruence
    have hTop_eq : LATTICE3.Inf B (MSUALG_5.EqRelLattMS S.carrier A.Sorts) =
        PBOOLE.msProd S.carrier A.Sorts A.Sorts := by
      have hTop_mem : PBOOLE.msProd S.carrier A.Sorts A.Sorts ∈ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier :=
        MSUALG_5.EqRelLattMSCarrier_mem.mpr MSUALG_7.th2
      symm
      refine (LATTICE3.th34 hLat hComp hTop_mem).mpr ⟨?_, ?_⟩
      · intro q _ hqB; rw [hBne] at hqB; exact False.elim ((XBOOLE_0.empty_iff q).mp hqB)
      · intro b hb _
        have hbE := MSUALG_5.EqRelLattMSCarrier_mem.mp hb
        exact (MSUALG_7.th6 hbE MSUALG_7.th2).mpr (fun i hi => by
          rw [PBOOLE.def16 hi]; exact (hbE.2 i hi).1)
    rw [hTop_eq]
    intro o x y ho hx hy _
    have hDen := MSUALG_1.Den_isFunctionOf (A := A) ho
    have hres_mem : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    have hres_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := by
      rw [MSUALG_1.Result_eq hSne ho]
      intro h0
      exact hAne (h0 ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨_, A.sorts_ms.2.symm ▸ hres_mem, rfl⟩)
    have hfx : FUNCT_1.apply (MSUALG_1.Den o A) x ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
      have h1 := FUNCT_2.th5 hDen hres_ne hx
      rwa [MSUALG_1.Result_eq hSne ho] at h1
    have hfy : FUNCT_1.apply (MSUALG_1.Den o A) y ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
      have h1 := FUNCT_2.th5 hDen hres_ne hy
      rwa [MSUALG_1.Result_eq hSne ho] at h1
    rw [PBOOLE.def16 hres_mem]
    exact ZFMISC_1.th87.mpr ⟨hfx, hfy⟩
  · -- Non-empty B: use MSUALG_7.th10
    have hInf_meet := MSUALG_7.th10 hB_sub hBne
    have hSF := MSUALG_7.th5 hB_sub
    have hProd_ms : PBOOLE.isManySortedSet S.carrier (PBOOLE.msProd S.carrier A.Sorts A.Sorts) :=
      MSUALG_7.th2.1.1
    intro o x y ho hx hy hxy
    have hres_mem : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
    rw [hInf_meet, MSSUBFAM.def1 hres_mem, CLOSURE2.th14 hProd_ms hSF hBne hres_mem]
    have hres_nonempty : CLOSURE2.evalSet B (MSUALG_1.theResultSortOf S o) ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨C, hCB⟩ := XBOOLE_0.th7 hBne
      intro h0
      exact (XBOOLE_0.empty_iff _).mp (h0 ▸ (CLOSURE2.mem_evalSet (S := B) (i := MSUALG_1.theResultSortOf S o)).mpr ⟨C, hCB, rfl⟩)
    rw [SETFAM_1.def9 hres_nonempty]
    refine (SETFAM_1.def1 hres_nonempty).mpr (fun Z hZ => ?_)
    rcases (CLOSURE2.mem_evalSet (S := B) (i := MSUALG_1.theResultSortOf S o)).mp hZ with ⟨C, hCB, rfl⟩
    have hC_cong : MSUALG_4.isMSCongruence A C := MSUALG_5.CongrLattCarrier_mem.mp (hB C hCB)
    have hInf_le_C : LATTICES.le (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr
        (LATTICE3.Inf B (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) C :=
      hInf_spec.2.1 C (hB_sub C hCB) hCB
    have hInf_sub_C : PBOOLE.msSub S.carrier (LATTICE3.Inf B (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) C :=
      (MSUALG_7.th6 hInf_eq hC_cong.1).mp hInf_le_C
    have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
    refine hC_cong.2 o x y ho hx hy (fun n hn => ?_)
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
    exact hInf_sub_C _ hsn _ (hxy n hn)

/-- `MSUALG_8:def 1` (`Def1`) — congruence closure of an element `E` of `EqRelLatt A.Sorts`. -/
noncomputable def CongrCl_elem {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (E : TarskiSet.{u}) : TarskiSet.{u} :=
  LATTICE3.Inf
    (AXIOMS.sep (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier
      (fun x => MSUALG_4.isMSCongruence A x ∧
        LATTICES.le (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr E x))
    (MSUALG_5.EqRelLattMS S.carrier A.Sorts)

theorem CongrCl_elem_isMSCongruence {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (E : TarskiSet.{u}) :
    MSUALG_4.isMSCongruence A (CongrCl_elem A E) := by
  refine th11 hSne hAne (fun z hz => ?_)
  exact MSUALG_5.CongrLattCarrier_mem.mpr ((AXIOMS.sep_iff _ _ _).mp hz).2.1

/-- `MSUALG_8:def 2` (`Def2`) — congruence closure of a subset `X` of `EqRelLatt A.Sorts`. -/
noncomputable def CongrCl_set {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (X : TarskiSet.{u}) : TarskiSet.{u} :=
  LATTICE3.Inf
    (AXIOMS.sep (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier
      (fun x => MSUALG_4.isMSCongruence A x ∧
        LATTICE3.isSetLessThan (MSUALG_5.EqRelLattMS S.carrier A.Sorts) X x))
    (MSUALG_5.EqRelLattMS S.carrier A.Sorts)

theorem CongrCl_set_isMSCongruence {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (X : TarskiSet.{u}) :
    MSUALG_4.isMSCongruence A (CongrCl_set A X) := by
  refine th11 hSne hAne (fun z hz => ?_)
  exact MSUALG_5.CongrLattCarrier_mem.mpr ((AXIOMS.sep_iff _ _ _).mp hz).2.1

/-- `MSUALG_8:12` (`Th12`) — if `C` is an `MSCongruence of A`, then `CongrCl C = C`. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} {C : TarskiSet.{u}}
    (hC : MSUALG_4.isMSCongruence A C) :
    CongrCl_elem A C = C := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice S.carrier A.Sorts
  have hComp := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  have hCm : C ∈ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier :=
    MSUALG_5.EqRelLattMSCarrier_mem.mpr hC.1
  symm
  refine (LATTICE3.th34 hLat hComp hCm).mpr ⟨?_, ?_⟩
  · intro q _ hqZ
    exact ((AXIOMS.sep_iff _ _ _).mp hqZ).2.2
  · intro b _ hbless
    have hC_in : C ∈ AXIOMS.sep (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier
        (fun x => MSUALG_4.isMSCongruence A x ∧
          LATTICES.le (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C x) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hCm, hC, (MSUALG_7.th6 hC.1 hC.1).mpr (PBOOLE.msSub_refl _ _)⟩
    exact hbless C hCm hC_in

/-- `MSUALG_8:13` (`Th13`) — for `X ⊆ EqRelLatt A.Sorts`, `CongrCl ("\/" X) = CongrCl X`. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} {X : TarskiSet.{u}}
    (_hX : X ⊆ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier) :
    CongrCl_elem A (LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) = CongrCl_set A X := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice S.carrier A.Sorts
  have hComp := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  have hSup := LATTICE3.Sup_spec hComp X
  unfold CongrCl_elem CongrCl_set
  congr 1
  refine TARSKI.extensionality fun z => by
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hz, hzC, hle⟩
      refine ⟨hz, hzC, fun q hq hqX => ?_⟩
      have hqE := MSUALG_5.EqRelLattMSCarrier_mem.mp hq
      have hsE := MSUALG_5.EqRelLattMSCarrier_mem.mp hSup.1
      have hzE := MSUALG_5.EqRelLattMSCarrier_mem.mp hz
      have h1 := (MSUALG_7.th6 hqE hsE).mp (hSup.2.1 q hq hqX)
      have h2 := (MSUALG_7.th6 hsE hzE).mp hle
      exact (MSUALG_7.th6 hqE hzE).mpr (fun i hi => XBOOLE_1.th1 (h1 i hi) (h2 i hi))
    · rintro ⟨hz, hzC, hXle⟩
      exact ⟨hz, hzC, hSup.2.2 z hz hXle⟩

/-- `MSUALG_8:14` (`Th14`) — if `C1 = "\/" B1` and `C2 = "\/" B2` in `EqRelLatt A.Sorts`,
    then `C1 "\/" C2 = "\/" (B1 ∪ B2)`. -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {B1 B2 C1 C2 : TarskiSet.{u}}
    (_hB1 : B1 ⊆ (MSUALG_5.CongrLatt hSne A hAne).carrier)
    (_hB2 : B2 ⊆ (MSUALG_5.CongrLatt hSne A hAne).carrier)
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (heq1 : C1 = LATTICE3.Sup B1 (MSUALG_5.EqRelLattMS S.carrier A.Sorts))
    (heq2 : C2 = LATTICE3.Sup B2 (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) :
    LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2 =
      LATTICE3.Sup (B1 ∪ B2) (MSUALG_5.EqRelLattMS S.carrier A.Sorts) := by
  have hComp := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  have hSup1 := LATTICE3.Sup_spec hComp B1
  have hSup2 := LATTICE3.Sup_spec hComp B2
  have hSupU := LATTICE3.Sup_spec hComp (B1 ∪ B2)
  have hJ_eq : MSUALG_5.isMSEquivalenceRelation S.carrier A.Sorts
      (LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2) := by
    rw [MSUALG_5.EqRelLattMS_join hC1.1 hC2.1]
    exact MSUALG_5.msEqJoin_isMSEquivalenceRelation hC1.1 hC2.1
  have hJ_mem : LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2 ∈
      (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier :=
    MSUALG_5.EqRelLattMSCarrier_mem.mpr hJ_eq
  have hSupU_eq := MSUALG_5.EqRelLattMSCarrier_mem.mp hSupU.1
  -- C1 ⊆ C1 "/" C2 and C2 ⊆ C1 "/" C2
  have hC1_sub_J : PBOOLE.msSub S.carrier C1
      (LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2) := by
    rw [MSUALG_5.EqRelLattMS_join hC1.1 hC2.1]
    intro i hi
    have h1 := MSUALG_5.th4 hC1.1 hC2.1 i hi
    rw [PBOOLE.def4 hi] at h1
    exact XBOOLE_1.th1 XBOOLE_1.th7 h1
  have hC2_sub_J : PBOOLE.msSub S.carrier C2
      (LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2) := by
    rw [MSUALG_5.EqRelLattMS_join hC1.1 hC2.1]
    intro i hi
    have h1 := MSUALG_5.th4 hC1.1 hC2.1 i hi
    rw [PBOOLE.def4 hi] at h1
    exact XBOOLE_1.th1 (XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th7) h1
  -- Sup (B1 ∪ B2) ⊆ C1 "/" C2
  have h1 : PBOOLE.msSub S.carrier (LATTICE3.Sup (B1 ∪ B2) (MSUALG_5.EqRelLattMS S.carrier A.Sorts))
      (LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2) := by
    refine (MSUALG_7.th6 hSupU_eq hJ_eq).mp (hSupU.2.2 _ hJ_mem (fun q hq hqU => ?_))
    have hqE := MSUALG_5.EqRelLattMSCarrier_mem.mp hq
    rcases (XBOOLE_0.def3 _ _ _).mp hqU with hq1 | hq2
    · have hqC1 := (MSUALG_7.th6 hqE hC1.1).mp (heq1 ▸ hSup1.2.1 q hq hq1)
      exact (MSUALG_7.th6 hqE hJ_eq).mpr (fun i hi => XBOOLE_1.th1 (hqC1 i hi) (hC1_sub_J i hi))
    · have hqC2 := (MSUALG_7.th6 hqE hC2.1).mp (heq2 ▸ hSup2.2.1 q hq hq2)
      exact (MSUALG_7.th6 hqE hJ_eq).mpr (fun i hi => XBOOLE_1.th1 (hqC2 i hi) (hC2_sub_J i hi))
  -- C1 "/" C2 ⊆ Sup (B1 ∪ B2)
  have hC1_sub_U : PBOOLE.msSub S.carrier C1 (LATTICE3.Sup (B1 ∪ B2) (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
    rw [heq1]
    exact (MSUALG_7.th6 (heq1 ▸ hC1.1) hSupU_eq).mp (hSup1.2.2 _ hSupU.1 (fun q hq hq1 =>
      hSupU.2.1 q hq ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hq1))))
  have hC2_sub_U : PBOOLE.msSub S.carrier C2 (LATTICE3.Sup (B1 ∪ B2) (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
    rw [heq2]
    exact (MSUALG_7.th6 (heq2 ▸ hC2.1) hSupU_eq).mp (hSup2.2.2 _ hSupU.1 (fun q hq hq2 =>
      hSupU.2.1 q hq ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hq2))))
  have h2 : PBOOLE.msSub S.carrier
      (LATTICES.join (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C1 C2)
      (LATTICE3.Sup (B1 ∪ B2) (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
    rw [MSUALG_5.EqRelLattMS_join hC1.1 hC2.1]
    refine MSUALG_5.th5 hC1.1 hC2.1 hSupU_eq (fun i hi => ?_)
    rw [PBOOLE.def4 hi]
    exact XBOOLE_1.th8 (hC1_sub_U i hi) (hC2_sub_U i hi)
  exact PBOOLE.th146 hJ_eq.1.1 hSupU_eq.1.1 h2 h1

/-- `MSUALG_8:15` (`Th15`) — for `X ⊆ CongrLatt A`, `"\/" X = "\/" { "\/" X0 : X0 is finite subset of X }`. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {X : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.CongrLatt hSne A hAne).carrier) :
    LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts) =
      LATTICE3.Sup
        (AXIOMS.sep (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier
          (fun y => ∃ X0, X0 ⊆ X ∧ FINSET_1.isFinite X0 ∧
            y = LATTICE3.Sup X0 (MSUALG_5.EqRelLattMS S.carrier A.Sorts)))
        (MSUALG_5.EqRelLattMS S.carrier A.Sorts) := by
  have hComp := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  let F := AXIOMS.sep (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier
    (fun y => ∃ X0, X0 ⊆ X ∧ FINSET_1.isFinite X0 ∧
      y = LATTICE3.Sup X0 (MSUALG_5.EqRelLattMS S.carrier A.Sorts))
  have hSupX := LATTICE3.Sup_spec hComp X
  have hSupF := LATTICE3.Sup_spec hComp F
  have hSupX_eq := MSUALG_5.EqRelLattMSCarrier_mem.mp hSupX.1
  have hSupF_eq := MSUALG_5.EqRelLattMSCarrier_mem.mp hSupF.1
  have hX_sub : X ⊆ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier := fun x hx =>
    MSUALG_5.EqRelLattMSCarrier_mem.mpr (MSUALG_5.CongrLattCarrier_mem.mp (hX x hx)).1
  -- Sup X ⊆ Sup F: every x ∈ X has {x} finite subset of X with Sup {x} = x ∈ F
  have h1 : PBOOLE.msSub S.carrier (LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts))
      (LATTICE3.Sup F (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
    refine (MSUALG_7.th6 hSupX_eq hSupF_eq).mp (hSupX.2.2 _ hSupF.1 (fun x hx hxX => ?_))
    have hxE := MSUALG_5.EqRelLattMSCarrier_mem.mp hx
    have hsing_eq : LATTICE3.Sup (TARSKI.singleton x) (MSUALG_5.EqRelLattMS S.carrier A.Sorts) = x := by
      have hs := LATTICE3.Sup_spec hComp (TARSKI.singleton x)
      have hsE := MSUALG_5.EqRelLattMSCarrier_mem.mp hs.1
      have hle1 := (MSUALG_7.th6 hxE hsE).mp (hs.2.1 x hx ((TARSKI.def1 x x).mpr rfl))
      have hle2 := (MSUALG_7.th6 hsE hxE).mp (hs.2.2 x hx (fun q _ hq => by
        rw [(TARSKI.def1 x q).mp hq]
        exact (MSUALG_7.th6 hxE hxE).mpr (PBOOLE.msSub_refl _ _)))
      exact PBOOLE.th146 hsE.1.1 hxE.1.1 hle2 hle1
    have hxF : x ∈ F := (AXIOMS.sep_iff _ _ _).mpr ⟨hx, TARSKI.singleton x,
      fun q hq => ((TARSKI.def1 x q).mp hq) ▸ hxX, FINSET_1.singleton_isFinite x, hsing_eq.symm⟩
    exact hSupF.2.1 x hx hxF
  -- Sup F ⊆ Sup X: every Sup X0 for X0 ⊆ X satisfies Sup X0 ⊆ Sup X
  have h2 : PBOOLE.msSub S.carrier (LATTICE3.Sup F (MSUALG_5.EqRelLattMS S.carrier A.Sorts))
      (LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
    refine (MSUALG_7.th6 hSupF_eq hSupX_eq).mp (hSupF.2.2 _ hSupX.1 (fun y _ hyF => ?_))
    rcases ((AXIOMS.sep_iff _ _ _).mp hyF).2 with ⟨X0, hX0_sub, _, rfl⟩
    have hSup0 := LATTICE3.Sup_spec hComp X0
    exact hSup0.2.2 _ hSupX.1 (fun q hq hq0 => hSupX.2.1 q hq (hX0_sub q hq0))
  exact PBOOLE.th146 hSupX_eq.1.1 hSupF_eq.1.1 h1 h2

/-- `MSUALG_8:16` (`Th16`) — for `i ∈ I` and equivalence relation `e` on `M.i`,
    there exists an MS equivalence relation `E` on `M` with `E.i = e` and `E.j = nabla (M.j)` for `j ≠ i`. -/
theorem th16 {I M i e : TarskiSet.{u}} (hi : i ∈ I)
    (he : EQREL_1.isEquivalenceRelation (FUNCT_1.apply M i) e) :
    ∃ E, MSUALG_5.isMSEquivalenceRelation I M E ∧
      FUNCT_1.apply E i = e ∧
      ∀ j, j ∈ I → j ≠ i → FUNCT_1.apply E j = EQREL_1.nabla (FUNCT_1.apply M j) := by
  let f : TarskiSet.{u} → TarskiSet.{u} :=
    fun j => @ite _ (j = i) (Classical.propDecidable _) e (EQREL_1.nabla (FUNCT_1.apply M j))
  let E := PBOOLE.msLambda I f
  have hE_ms := PBOOLE.msLambda_isManySortedSet I f
  have hE_eq : MSUALG_5.isMSEquivalenceRelation I M E := by
    refine ⟨⟨hE_ms, fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [PBOOLE.msLambda_apply f hj]; dsimp only [f]
      by_cases hji : j = i
      · rw [ite_eq_left hji, hji]; exact he.1
      · rw [ite_eq_right hji]; exact (EQREL_1.th4 _).1
    · rw [PBOOLE.msLambda_apply f hj]; dsimp only [f]
      by_cases hji : j = i
      · rw [ite_eq_left hji, hji]; exact he
      · rw [ite_eq_right hji]; exact EQREL_1.th4 _
  refine ⟨E, hE_eq, ?_, ?_⟩
  · rw [PBOOLE.msLambda_apply f hi]; dsimp only [f]; rw [ite_eq_left rfl]
  · intro j hj hne
    rw [PBOOLE.msLambda_apply f hj]; dsimp only [f]; rw [ite_eq_right hne]

/-- `MSUALG_8:def 3` (`EqRelSet`) — synonym for `pi(X, i)`: projections of `X ⊆ EqRelLatt M` at sort `i`. -/
noncomputable def EqRelSet (X i : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.pi X i

/-- Coherence of `EqRelSet`: `EqRelSet X i ⊆ (EqRelLatt M.i).carrier`. -/
theorem EqRelSet_subset {I M i X : TarskiSet.{u}} (hi : i ∈ I)
    (hX : X ⊆ (MSUALG_5.EqRelLattMS I M).carrier) :
    EqRelSet X i ⊆ (MSUALG_5.EqRelLatt (FUNCT_1.apply M i)).carrier := by
  intro z hz
  rcases (CARD_3.def6 X i z).mp hz with ⟨f, _, hfX, rfl⟩
  exact MSUALG_5.th21.mpr ((MSUALG_5.EqRelLattMSCarrier_mem.mp (hX f hfX)).2 i hi)

/-- `MSUALG_8:def 3` characterization (`Def3`). -/
theorem def3 {I M i X x : TarskiSet.{u}}
    (hX : X ⊆ (MSUALG_5.EqRelLattMS I M).carrier) :
    x ∈ EqRelSet X i ↔ ∃ Eq, MSUALG_5.isMSEquivalenceRelation I M Eq ∧ x = FUNCT_1.apply Eq i ∧ Eq ∈ X := by
  rw [EqRelSet, CARD_3.def6 X i x]
  constructor
  · rintro ⟨f, _, hfX, rfl⟩
    exact ⟨f, MSUALG_5.EqRelLattMSCarrier_mem.mp (hX f hfX), rfl, hfX⟩
  · rintro ⟨Eq, hEq, rfl, hEqX⟩
    exact ⟨Eq, hEq.1.1.1, hEqX, rfl⟩

/-- `MSUALG_8:17` (`Th17`) — for `B = "\/" X` in `EqRelLatt A.Sorts`,
    `B.i = "\/" (EqRelSet X i, EqRelLatt (A.Sorts.i))`. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {i X B : TarskiSet.{u}} (hi : i ∈ S.carrier)
    (hX : X ⊆ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier)
    (_hB : MSUALG_5.isMSEquivalenceRelation S.carrier A.Sorts B)
    (hBeq : B = LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) :
    FUNCT_1.apply B i = LATTICE3.Sup (EqRelSet X i) (MSUALG_5.EqRelLatt (FUNCT_1.apply A.Sorts i)) := by
  have hCompMS := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  have hCompI := th5 (FUNCT_1.apply A.Sorts i)
  have hSupX := LATTICE3.Sup_spec hCompMS X
  have hSupI := LATTICE3.Sup_spec hCompI (EqRelSet X i)
  have hBE : MSUALG_5.isMSEquivalenceRelation S.carrier A.Sorts B := hBeq ▸ MSUALG_5.EqRelLattMSCarrier_mem.mp hSupX.1
  have hBiE : EQREL_1.isEquivalenceRelation (FUNCT_1.apply A.Sorts i) (FUNCT_1.apply B i) := hBE.2 i hi
  have hSupIE : EQREL_1.isEquivalenceRelation (FUNCT_1.apply A.Sorts i)
      (LATTICE3.Sup (EqRelSet X i) (MSUALG_5.EqRelLatt (FUNCT_1.apply A.Sorts i))) :=
    MSUALG_5.th21.mp hSupI.1
  -- Sup (EqRelSet X i) ⊆ B.i
  have hsub1 : LATTICE3.Sup (EqRelSet X i) (MSUALG_5.EqRelLatt (FUNCT_1.apply A.Sorts i)) ⊆
      FUNCT_1.apply B i := by
    refine (th2 hSupIE hBiE).mp (hSupI.2.2 _ (MSUALG_5.th21.mpr hBiE) (fun e _ he => ?_))
    rcases (def3 hX).mp he with ⟨E, hEE, rfl, hEX⟩
    have hEB : LATTICES.le (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr E B :=
      hBeq ▸ hSupX.2.1 E (hX E hEX) hEX
    exact (th2 (hEE.2 i hi) hBiE).mpr (((MSUALG_7.th6 hEE hBE).mp hEB) i hi)
  -- B.i ⊆ Sup (EqRelSet X i): use Th16
  obtain ⟨Es, hEs_eq, hEs_i, hEs_other⟩ := th16 hi hSupIE
  have hX_le_Es : LATTICE3.isSetLessThan (MSUALG_5.EqRelLattMS S.carrier A.Sorts) X Es := by
    intro E hE hEX
    have hEE := MSUALG_5.EqRelLattMSCarrier_mem.mp hE
    refine (MSUALG_7.th6 hEE hEs_eq).mpr (fun j hj => ?_)
    by_cases hji : j = i
    · rw [hji, hEs_i]
      have hEi_mem : FUNCT_1.apply E i ∈ EqRelSet X i := (def3 hX).mpr ⟨E, hEE, rfl, hEX⟩
      exact (th2 (hEE.2 i hi) hSupIE).mp (hSupI.2.1 _ (MSUALG_5.th21.mpr (hEE.2 i hi)) hEi_mem)
    · rw [hEs_other j hj hji]
      exact (hEE.2 j hj).1
  have hB_le_Es : LATTICES.le (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr B Es :=
    hBeq ▸ hSupX.2.2 Es (MSUALG_5.EqRelLattMSCarrier_mem.mpr hEs_eq) hX_le_Es
  have hsub2 : FUNCT_1.apply B i ⊆ LATTICE3.Sup (EqRelSet X i) (MSUALG_5.EqRelLatt (FUNCT_1.apply A.Sorts i)) := by
    rw [← hEs_i]
    exact ((MSUALG_7.th6 hBE hEs_eq).mp hB_le_Es) i hi
  exact XBOOLE_0.def10.mpr ⟨hsub2, hsub1⟩

/-- `MSUALG_8:18` (`Th18`) — for `X ⊆ CongrLatt A`, `"\/"(X, EqRelLatt A.Sorts)` is an `MSCongruence of A`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {X : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.CongrLatt hSne A hAne).carrier) :
    MSUALG_4.isMSCongruence A (LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts)) := by
  have hCompMS := MSUALG_7.EqRelLattMS_isComplete S.carrier A.Sorts
  have hX_sub : X ⊆ (MSUALG_5.EqRelLattMS S.carrier A.Sorts).carrier := fun C hC =>
    MSUALG_5.EqRelLattMSCarrier_mem.mpr (MSUALG_5.CongrLattCarrier_mem.mp (hX C hC)).1
  have hSupX := LATTICE3.Sup_spec hCompMS X
  let B := LATTICE3.Sup X (MSUALG_5.EqRelLattMS S.carrier A.Sorts)
  have hBE : MSUALG_5.isMSEquivalenceRelation S.carrier A.Sorts B :=
    MSUALG_5.EqRelLattMSCarrier_mem.mp hSupX.1
  refine ⟨hBE, ?_⟩
  intro o x y ho hx hy hxy
  let ar := MSUALG_1.theArityOf S o
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier ar :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hk_nat : ORDINAL1.isNatural (FINSEQ_1.len ar) := FINSEQ_1.len_isNatural hArOf.1
  have hdom_ar : RELAT_1.dom ar = FINSEQ_1.Seg (FINSEQ_1.len ar) := (FINSEQ_1.def3 hArOf.1).symm
  have hres_mem : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hBres : EQREL_1.isEquivalenceRelation (FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o))
      (FUNCT_1.apply B (MSUALG_1.theResultSortOf S o)) := hBE.2 _ hres_mem
  have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp ar A.Sorts) :=
    FUNCT_1.comp_isFunction hArOf.1.1 A.sorts_ms.1
  have hcomp_dom : RELAT_1.dom (RELAT_1.comp ar A.Sorts) = RELAT_1.dom ar := by
    refine TARSKI.extensionality fun n => by
      rw [FUNCT_1.th11 hArOf.1.1.2]
      exact ⟨fun h => h.1, fun hn => ⟨hn, A.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)⟩⟩
  have hDen := MSUALG_1.Den_isFunctionOf (A := A) ho
  have hres_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := by
    rw [MSUALG_1.Result_eq hSne ho]
    intro h0
    exact hAne (h0 ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨_, A.sorts_ms.2.symm ▸ hres_mem, rfl⟩)
  -- Helper: replace coordinate j of tuple u ∈ Args o A with v ∈ A.Sorts.(ar.j)
  have hupd : ∀ u j v, u ∈ MSUALG_1.Args o A → j ∈ RELAT_1.dom ar →
      v ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply ar j) →
      ∃ w, w ∈ MSUALG_1.Args o A ∧ FUNCT_1.apply w j = v ∧
        ∀ n, n ∈ RELAT_1.dom ar → n ≠ j → FUNCT_1.apply w n = FUNCT_1.apply u n := by
    intro u j v hu hj hv
    obtain ⟨_, hu_fun, rfl, hu_dom, hu_val⟩ := (CARD_3.def5 hcomp_fun u).mp (MSUALG_1.Args_eq ho ▸ hu)
    let fw : TarskiSet.{u} → TarskiSet.{u} :=
      fun n => @ite _ (n = j) (Classical.propDecidable _) v (FUNCT_1.apply u n)
    let w := PBOOLE.msLambda (RELAT_1.dom ar) fw
    have hw_ms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom ar) fw
    have hw_mem : w ∈ MSUALG_1.Args o A := by
      rw [MSUALG_1.Args_eq ho, CARD_3.def5 hcomp_fun]
      refine ⟨w, hw_ms.1, rfl, hw_ms.2.trans hcomp_dom.symm, fun n hn => ?_⟩
      have hna : n ∈ RELAT_1.dom ar := hcomp_dom ▸ hn
      rw [PBOOLE.msLambda_apply fw hna, FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hn]; dsimp only [fw]
      by_cases hnj : n = j
      · rw [ite_eq_left hnj, hnj]; exact hv
      · rw [ite_eq_right hnj]
        have h1 := hu_val n hn
        rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hn] at h1
    refine ⟨w, hw_mem, ?_, ?_⟩
    · rw [PBOOLE.msLambda_apply fw hj]; dsimp only [fw]; rw [ite_eq_left rfl]
    · intro n hn hnj
      rw [PBOOLE.msLambda_apply fw hn]; dsimp only [fw]; rw [ite_eq_right hnj]
  -- Coordinate-by-coordinate induction on m ≤ len ar
  have hind : ∀ m, ORDINAL1.isNatural m → XXREAL_0.le m (FINSEQ_1.len ar) →
      ∀ u v, u ∈ MSUALG_1.Args o A → v ∈ MSUALG_1.Args o A →
        (∀ n, n ∈ RELAT_1.dom ar → XXREAL_0.le n m →
          TARSKI.pair (FUNCT_1.apply u n) (FUNCT_1.apply v n) ∈ FUNCT_1.apply B (FUNCT_1.apply ar n)) →
        (∀ n, n ∈ RELAT_1.dom ar → XXREAL_0.lt m n → FUNCT_1.apply u n = FUNCT_1.apply v n) →
        TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) u) (FUNCT_1.apply (MSUALG_1.Den o A) v) ∈
          FUNCT_1.apply B (MSUALG_1.theResultSortOf S o) := by
    refine NAT_1.sch_NatInd (fun m => XXREAL_0.le m (FINSEQ_1.len ar) →
      ∀ u v, u ∈ MSUALG_1.Args o A → v ∈ MSUALG_1.Args o A →
        (∀ n, n ∈ RELAT_1.dom ar → XXREAL_0.le n m →
          TARSKI.pair (FUNCT_1.apply u n) (FUNCT_1.apply v n) ∈ FUNCT_1.apply B (FUNCT_1.apply ar n)) →
        (∀ n, n ∈ RELAT_1.dom ar → XXREAL_0.lt m n → FUNCT_1.apply u n = FUNCT_1.apply v n) →
        TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) u) (FUNCT_1.apply (MSUALG_1.Den o A) v) ∈
          FUNCT_1.apply B (MSUALG_1.theResultSortOf S o)) ?_ ?_
    · -- Base m = 0: u = v
      intro _ u v hu hv _ hag
      obtain ⟨_, hu_fun, rfl, hu_dom, _⟩ := (CARD_3.def5 hcomp_fun u).mp (MSUALG_1.Args_eq ho ▸ hu)
      obtain ⟨_, hv_fun, rfl, hv_dom, _⟩ := (CARD_3.def5 hcomp_fun v).mp (MSUALG_1.Args_eq ho ▸ hv)
      have huv : u = v := by
        refine FUNCT_1.th2 hu_fun hv_fun (hu_dom.trans hv_dom.symm) (fun n hn => ?_)
        have hna : n ∈ RELAT_1.dom ar := hcomp_dom ▸ (hu_dom ▸ hn)
        have ⟨hn_nat, h1n, _⟩ := (seg_mem_iff hk_nat).mp (hdom_ar ▸ hna)
        have h0lt : XXREAL_0.lt (∅ : TarskiSet.{u}) n :=
          (succ_le_iff_lt_nat zero_isNat hn_nat).mp (by rwa [zero_add_nat one_isNat])
        exact hag n hna h0lt
      rw [huv]
      have hfv : FUNCT_1.apply (MSUALG_1.Den o A) v ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
        have h1 := FUNCT_2.th5 hDen hres_ne hv; rwa [MSUALG_1.Result_eq hSne ho] at h1
      exact EQREL_1.th5 hBres.1 hBres.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hBres) hfv
    · -- Step m → m + 1
      intro m hm ih hm1_le u v hu hv hrel hag
      have hm1_nat : ORDINAL1.isNatural (XCMPLX_0.add m FUNCT_3.one) := NAT_1.add_isNatural hm one_isNat
      have hm_le : XXREAL_0.le m (FINSEQ_1.len ar) :=
        le_trans_nat hm hm1_nat hk_nat (add_le_right_nat hm one_isNat) hm1_le
      have h1_m1 : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add m FUNCT_3.one) := by
        rw [add_comm_nat hm one_isNat]; exact add_le_right_nat one_isNat hm
      have hm1_dom : XCMPLX_0.add m FUNCT_3.one ∈ RELAT_1.dom ar :=
        hdom_ar.symm ▸ (seg_mem_iff hk_nat).mpr ⟨hm1_nat, h1_m1, hm1_le⟩
      have hsm1 : FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one) ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨_, hm1_dom, rfl⟩)
      -- Get v.(m+1) ∈ A.Sorts.(ar.(m+1)) and u.(m+1) ∈ A.Sorts.(ar.(m+1))
      have hvm1_mem : FUNCT_1.apply v (XCMPLX_0.add m FUNCT_3.one) ∈
          FUNCT_1.apply A.Sorts (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)) := by
        obtain ⟨_, _, rfl, _, hv_val⟩ := (CARD_3.def5 hcomp_fun v).mp (MSUALG_1.Args_eq ho ▸ hv)
        have h1 := hv_val _ (hcomp_dom.symm ▸ hm1_dom)
        rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 (hcomp_dom.symm ▸ hm1_dom)] at h1
      have hum1_mem : FUNCT_1.apply u (XCMPLX_0.add m FUNCT_3.one) ∈
          FUNCT_1.apply A.Sorts (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)) := by
        obtain ⟨_, _, rfl, _, hu_val⟩ := (CARD_3.def5 hcomp_fun u).mp (MSUALG_1.Args_eq ho ▸ hu)
        have h1 := hu_val _ (hcomp_dom.symm ▸ hm1_dom)
        rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 (hcomp_dom.symm ▸ hm1_dom)] at h1
      -- Build intermediate tuple z = u with coordinate m+1 set to v.(m+1)
      obtain ⟨z, hz, hzm1, hz_oth⟩ := hupd u (XCMPLX_0.add m FUNCT_3.one)
        (FUNCT_1.apply v (XCMPLX_0.add m FUNCT_3.one)) hu hm1_dom hvm1_mem
      -- By IH on (z, v) at m: [Den z, Den v] ∈ B.(res o)
      have hzv : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) z) (FUNCT_1.apply (MSUALG_1.Den o A) v) ∈
          FUNCT_1.apply B (MSUALG_1.theResultSortOf S o) := by
        refine ih hm_le z v hz hv (fun n hn hnm => ?_) (fun n hn hm_lt_n => ?_)
        · have hn_nat := ((seg_mem_iff hk_nat).mp (hdom_ar ▸ hn)).1
          have hne : n ≠ XCMPLX_0.add m FUNCT_3.one :=
            ((lt_succ_iff_le_nat hn_nat hm).mpr hnm).2
          rw [hz_oth n hn hne]
          exact hrel n hn (le_trans_nat hn_nat hm hm1_nat hnm (add_le_right_nat hm one_isNat))
        · have hn_nat := ((seg_mem_iff hk_nat).mp (hdom_ar ▸ hn)).1
          have hm1_len : XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) n :=
            (succ_le_iff_lt_nat hm hn_nat).mpr hm_lt_n
          by_cases hne : n = XCMPLX_0.add m FUNCT_3.one
          · rw [hne, hzm1]
          · rw [hz_oth n hn hne]
            exact hag n hn ⟨hm1_len, fun h => hne h.symm⟩
      -- Show [Den u, Den z] ∈ B.(res o) via Th17 + Th10 chain on coordinate m+1
      have hBm1_eq : FUNCT_1.apply B (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)) =
          LATTICE3.Sup (EqRelSet X (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)))
            (MSUALG_5.EqRelLatt (FUNCT_1.apply A.Sorts (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)))) :=
        th17 hsm1 hX_sub hBE rfl
      have hpair_B : TARSKI.pair (FUNCT_1.apply u (XCMPLX_0.add m FUNCT_3.one))
          (FUNCT_1.apply v (XCMPLX_0.add m FUNCT_3.one)) ∈
          LATTICE3.Sup (EqRelSet X (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)))
            (MSUALG_5.EqRelLatt (FUNCT_1.apply A.Sorts (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)))) := by
        rw [← hBm1_eq]
        exact hrel _ hm1_dom (le_refl_nat hm1_nat)
      obtain ⟨f, hf_fs, h1f, hfu, hfv, hstep⟩ :=
        (th10 (EqRelSet_subset hsm1 hX_sub) hum1_mem hvm1_mem).mp hpair_B
      have hlf_nat : ORDINAL1.isNatural (FINSEQ_1.len f) := FINSEQ_1.len_isNatural hf_fs
      -- Induction on t (1 ≤ t ≤ len f): for any w_t matching u except at m+1 where w_t.(m+1) = f.t,
      -- [Den u, Den w_t] ∈ B.(res o)
      have hchain : ∀ t, ORDINAL1.isNatural t → XXREAL_0.le FUNCT_3.one t →
          XXREAL_0.le t (FINSEQ_1.len f) →
          ∀ w, w ∈ MSUALG_1.Args o A →
            FUNCT_1.apply w (XCMPLX_0.add m FUNCT_3.one) = FUNCT_1.apply f t →
            (∀ n, n ∈ RELAT_1.dom ar → n ≠ XCMPLX_0.add m FUNCT_3.one → FUNCT_1.apply w n = FUNCT_1.apply u n) →
            TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) u) (FUNCT_1.apply (MSUALG_1.Den o A) w) ∈
              FUNCT_1.apply B (MSUALG_1.theResultSortOf S o) := by
        refine NAT_1.sch_NatInd (fun t => XXREAL_0.le FUNCT_3.one t →
          XXREAL_0.le t (FINSEQ_1.len f) →
          ∀ w, w ∈ MSUALG_1.Args o A →
            FUNCT_1.apply w (XCMPLX_0.add m FUNCT_3.one) = FUNCT_1.apply f t →
            (∀ n, n ∈ RELAT_1.dom ar → n ≠ XCMPLX_0.add m FUNCT_3.one → FUNCT_1.apply w n = FUNCT_1.apply u n) →
            TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) u) (FUNCT_1.apply (MSUALG_1.Den o A) w) ∈
              FUNCT_1.apply B (MSUALG_1.theResultSortOf S o)) ?_ ?_
        · intro h10 _
          exfalso
          have h01 : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one :=
            ⟨NAT_1.th2 one_isNat, fun h => by
              have hm0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
              rw [← h] at hm0; exact (XBOOLE_0.empty_iff _).mp hm0⟩
          exact h01.2 (le_antisymm_nat zero_isNat one_isNat h01.1 h10)
        · intro t ht iht _ ht1_le w hw hwm1 hw_oth
          by_cases ht0 : t = (∅ : TarskiSet.{u})
          · have ht1 : XCMPLX_0.add t FUNCT_3.one = FUNCT_3.one := by rw [ht0, zero_add_nat one_isNat]
            have huw : u = w := by
              obtain ⟨_, hu_fun, rfl, hu_dom, _⟩ := (CARD_3.def5 hcomp_fun u).mp (MSUALG_1.Args_eq ho ▸ hu)
              obtain ⟨_, hw_fun, rfl, hw_dom, _⟩ := (CARD_3.def5 hcomp_fun w).mp (MSUALG_1.Args_eq ho ▸ hw)
              refine FUNCT_1.th2 hu_fun hw_fun (hu_dom.trans hw_dom.symm) (fun n hn => ?_)
              have hna : n ∈ RELAT_1.dom ar := hcomp_dom ▸ (hu_dom ▸ hn)
              by_cases hne : n = XCMPLX_0.add m FUNCT_3.one
              · rw [hne, hwm1, ht1, ← hfu]
              · exact (hw_oth n hna hne).symm
            rw [← huw]
            have hfu_mem : FUNCT_1.apply (MSUALG_1.Den o A) u ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
              have h1 := FUNCT_2.th5 hDen hres_ne hu; rwa [MSUALG_1.Result_eq hSne ho] at h1
            exact EQREL_1.th5 hBres.1 hBres.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hBres) hfu_mem
          · have h1t : XXREAL_0.le FUNCT_3.one t := by
              have := (succ_le_iff_lt_nat zero_isNat ht).mpr ⟨NAT_1.th2 ht, fun h => ht0 h.symm⟩
              rwa [zero_add_nat one_isNat] at this
            have ht_lt : XXREAL_0.lt t (FINSEQ_1.len f) := (succ_le_iff_lt_nat ht hlf_nat).mp ht1_le
            have hst := hstep t ht h1t ht_lt
            rcases (TARSKI.def4 _ _).mp hst with ⟨e, hpe, he_set⟩
            rcases (def3 hX_sub).mp he_set with ⟨C, hCE, rfl, hCX⟩
            have hC_cong : MSUALG_4.isMSCongruence A C := MSUALG_5.CongrLattCarrier_mem.mp (hX C hCX)
            have hft_mem : FUNCT_1.apply f t ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply ar (XCMPLX_0.add m FUNCT_3.one)) :=
              (ZFMISC_1.th87.mp ((hCE.2 _ hsm1).1 _ hpe)).1
            obtain ⟨wt, hwt, hwtm1, hwt_oth⟩ := hupd u (XCMPLX_0.add m FUNCT_3.one) (FUNCT_1.apply f t) hu hm1_dom hft_mem
            have hprev := iht h1t ht_lt.1 wt hwt hwtm1 hwt_oth
            -- Congruence of C on (wt, w)
            have hC_step : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) wt) (FUNCT_1.apply (MSUALG_1.Den o A) w) ∈
                FUNCT_1.apply C (MSUALG_1.theResultSortOf S o) := by
              refine hC_cong.2 o wt w ho hwt hw (fun n hn => ?_)
              by_cases hne : n = XCMPLX_0.add m FUNCT_3.one
              · rw [hne, hwtm1, hwm1]; exact hpe
              · rw [hwt_oth n hn hne, hw_oth n hn hne]
                have hsn : FUNCT_1.apply ar n ∈ S.carrier :=
                  hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hn, rfl⟩)
                have hun_mem : FUNCT_1.apply u n ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply ar n) := by
                  obtain ⟨_, _, rfl, _, hu_val⟩ := (CARD_3.def5 hcomp_fun u).mp (MSUALG_1.Args_eq ho ▸ hu)
                  have h1 := hu_val n (hcomp_dom.symm ▸ hn)
                  rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 (hcomp_dom.symm ▸ hn)] at h1
                have hCs := hCE.2 _ hsn
                exact EQREL_1.th5 hCs.1 hCs.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hCs) hun_mem
            have hC_le_B : LATTICES.le (MSUALG_5.EqRelLattMS S.carrier A.Sorts).toJoinSemiLattStr C B :=
              hSupX.2.1 C (hX_sub C hCX) hCX
            have hB_step : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) wt) (FUNCT_1.apply (MSUALG_1.Den o A) w) ∈
                FUNCT_1.apply B (MSUALG_1.theResultSortOf S o) :=
              ((MSUALG_7.th6 hCE hBE).mp hC_le_B) _ hres_mem _ hC_step
            exact EQREL_1.th7 hBres.1 hBres.2.1 hBres.2.2.2 hprev hB_step
      have huz : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) u) (FUNCT_1.apply (MSUALG_1.Den o A) z) ∈
          FUNCT_1.apply B (MSUALG_1.theResultSortOf S o) :=
        hchain (FINSEQ_1.len f) hlf_nat h1f (le_refl_nat hlf_nat) z hz (hzm1.trans hfv) hz_oth
      exact EQREL_1.th7 hBres.1 hBres.2.1 hBres.2.2.2 huz hzv
  -- Apply hind at m = len ar
  refine hind (FINSEQ_1.len ar) hk_nat (le_refl_nat hk_nat) x y hx hy (fun n hn _ => hxy n hn) (fun n hn hlt => ?_)
  have ⟨hn_nat, _, hn_le⟩ := (seg_mem_iff hk_nat).mp (hdom_ar ▸ hn)
  exact False.elim (hlt.2 (le_antisymm_nat hk_nat hn_nat hlt.1 hn_le))

/-- `MSUALG_8:19` (`Th19`) — `CongrLatt A` is `meet-inheriting`. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_7.isMeetInheriting (MSUALG_5.EqRelLattMS S.carrier A.Sorts) (MSUALG_5.CongrLatt hSne A hAne) :=
  fun _ hB => MSUALG_5.CongrLattCarrier_mem.mpr (th11 hSne hAne hB)

/-- `MSUALG_8:20` (`Th20`) — `CongrLatt A` is `join-inheriting`. -/
theorem th20 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_7.isJoinInheriting (MSUALG_5.EqRelLattMS S.carrier A.Sorts) (MSUALG_5.CongrLatt hSne A hAne) :=
  fun _ hX => MSUALG_5.CongrLattCarrier_mem.mpr (th18 hSne hAne hX)

/-- Cluster registration: `CongrLatt A` is `meet-inheriting` and `join-inheriting`. -/
theorem CongrLatt_isMeetAndJoinInheriting {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_7.isMeetInheriting (MSUALG_5.EqRelLattMS S.carrier A.Sorts) (MSUALG_5.CongrLatt hSne A hAne) ∧
    MSUALG_7.isJoinInheriting (MSUALG_5.EqRelLattMS S.carrier A.Sorts) (MSUALG_5.CongrLatt hSne A hAne) :=
  ⟨th19 hSne hAne, th20 hSne hAne⟩

end MSUALG_8
