/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.COMPTS_1
public import MizarCCL.ALI2
public import MizarCCL.NEWTON
public import MizarCCL.SEQ_4

/-!
# TBSP_1 — Totally Bounded Metric Spaces

1–1 translation of Mizar's `TBSP_1` (`vendor/mml/tbsp_1.miz`,
*Totally Bounded Metric Spaces*, by Alicia de la Cruz).

Covers:
- Real powers for `0 < L < 1` (`th1`–`th3`)
- Totally bounded metric spaces (`isTotallyBounded`), sequences (`th4`),
  convergence (`isConvergent`), limits (`lim`), Cauchy sequences (`isCauchy`),
  and completeness (`isComplete`, `th5`–`th6`)
- Banach Fixed Point Theorem for complete metric spaces (`th7`),
  compactness implies completeness (`th8`) and total boundedness (`th9`)
- Bounded metric spaces and subsets (`isBoundedSpace`, `isBoundedSubset`, `th10`–`th19`),
  registrations, and diameter of bounded subsets (`diameter`, `th20`–`th26`).
-/

@[expose] public section

namespace TBSP_1

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 FUNCT_2 FINSET_1
open ORDINAL1 NUMBERS XCMPLX_0 XREAL_0 XXREAL_0 XREAL_1 NEWTON
open STRUCT_0 METRIC_1 PRE_TOPC TOPS_1 TOPS_2 COMPTS_1 PCOMPS_1 ALI2

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    X ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem toEl {M : METRIC_1.MetrStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ M.carrier) :
    STRUCT_0.isElement x M.toOneSorted :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem dist_refl {M : METRIC_1.MetrStruct.{u}} (href : METRIC_1.isReflexive M)
    {x : TarskiSet.{u}} (hx : x ∈ M.carrier) : METRIC_1.dist M x x = (∅ : TarskiSet.{u}) :=
  href x (toEl hx)

private theorem dist_symm {M : METRIC_1.MetrStruct.{u}} (hsym : METRIC_1.isSymmetric M)
    {x y : TarskiSet.{u}} (hx : x ∈ M.carrier) (hy : y ∈ M.carrier) :
    METRIC_1.dist M x y = METRIC_1.dist M y x :=
  hsym x y (toEl hx) (toEl hy)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := by
  rw [XCMPLX_1.two]; exact ORDINAL1.succ_isNatural one_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ two_isNatural

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  NUMBERS.th11 _ ha

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  NUMBERS.th31 _ ha

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨XREAL_0.lm8, fun h => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hmem

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem one_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rC one_isReal) (rC ha), mul_one_r ha]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem one_add_one_eq_two : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = XCMPLX_1.two := by
  unfold XCMPLX_1.two; exact (NAT_1.th38 one_isNatural).symm

private theorem two_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_1.two *ᶜ a = a +ᶜ a := by
  rw [← one_add_one_eq_two, XCMPLX_0.mul_comm (rC (XREAL_0.add_isReal one_isReal one_isReal)) (rC ha),
      XCMPLX_1.th8 (rC ha) (rC one_isReal) (rC one_isReal), mul_one_r ha]

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [← one_add_one_eq_two]
  exact XREAL_1.th34 one_isReal one_isReal XREAL_0.lm8 zero_lt_one

private theorem le_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (rE ha) (rE hb) (rE hc) hab hbc

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun h => hbc.2 (XXREAL_0.th1 (rE hb) (rE hc) hbc.1 (h ▸ hab))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc, fun h => hab.2 (XXREAL_0.th1 (rE ha) (rE hb) hab.1 (h.symm ▸ hbc))⟩

private theorem real_not_le_iff_lt {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ¬ (a ≤ᵉ b) ↔ b <ᵉ a := by
  constructor
  · intro h
    rcases XXREAL_0.le_connected (rE ha) (rE hb) with hab | hba
    · exact False.elim (h hab)
    · exact ⟨hba, fun heq => h (by rw [heq]; exact XXREAL_0.le_refl (rE ha))⟩
  · intro h hle; exact h.2 (XXREAL_0.th1 (rE hb) (rE ha) h.1 hle)

private theorem dist_isReal {M : METRIC_1.MetrStruct.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ M.carrier) (hy : y ∈ M.carrier) : XREAL_0.isReal (METRIC_1.dist M x y) := by
  have hne : M.carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hx
  have hmem : TARSKI.pair x y ∈ ZFMISC_1.product M.carrier M.carrier := (ZFMISC_1.th87).mpr ⟨hx, hy⟩
  have hdom : TARSKI.pair x y ∈ RELAT_1.dom M.distance := (M.distance_isFunctionOf.2.1 (ne_empty_of_mem zero_isReal)).symm ▸ hmem
  exact ((ZFMISC_1.th87).mp (M.distance_isFunctionOf.1.2 _ ((@FUNCT_1.def2 _ _).1 hdom))).2

private theorem half_pos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    (∅ : TarskiSet.{u}) <ᵉ (r /ᶜ XCMPLX_1.two) ∧ (r /ᶜ XCMPLX_1.two) +ᶜ (r /ᶜ XCMPLX_1.two) = r := by
  have hhalf_r : XREAL_0.isReal (r /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hr two_isReal
  have hpos' : (∅ : TarskiSet.{u}) <ᵉ (r /ᶜ XCMPLX_1.two) := XREAL_1.th139 hr two_isReal hpos zero_lt_two
  have hsum : (r /ᶜ XCMPLX_1.two) +ᶜ (r /ᶜ XCMPLX_1.two) = r := by
    rw [← two_mul_r hhalf_r, XCMPLX_0.mul_comm (rC two_isReal) (rC hhalf_r),
        XCMPLX_1.th87 (rC hr) (rC two_isReal) zero_lt_two.2.symm]
  exact ⟨hpos', hsum⟩

private noncomputable def natEmb : Nat → TarskiSet.{u}
  | 0 => (∅ : TarskiSet.{u})
  | k + 1 => ORDINAL1.succ (natEmb k)

private theorem natEmb_isNatural (k : Nat) : ORDINAL1.isNatural (natEmb.{u} k) := by
  induction k with
  | zero => exact ORDINAL1.empty_isNatural
  | succ k ih => exact ORDINAL1.succ_isNatural ih

private theorem natEmb_isReal (k : Nat) : XREAL_0.isReal (natEmb.{u} k) :=
  NUMBERS.th19 _ (natEmb_isNatural k)

private theorem natEmb_succ (k : Nat) :
    natEmb.{u} (k + 1) = natEmb.{u} k +ᶜ FUNCT_3.one :=
  NAT_1.th38 (natEmb_isNatural k)

private theorem natEmb_add (m k : Nat) :
    natEmb.{u} (m + k) = natEmb.{u} m +ᶜ natEmb.{u} k := by
  induction k with
  | zero => exact (add_zero_r (natEmb_isReal m)).symm
  | succ k ih =>
    rw [Nat.add_succ, natEmb_succ, ih, natEmb_succ,
        XCMPLX_1.th1 (rC (natEmb_isReal m)) (rC (natEmb_isReal k)) (rC one_isReal)]

private theorem exists_natEmb {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ∃ k : Nat, n = natEmb.{u} k :=
  NAT_1.sch_NatInd (fun m => ∃ k : Nat, m = natEmb.{u} k)
    ⟨0, rfl⟩ (fun m _ ⟨k, hk⟩ => ⟨k + 1, by rw [natEmb_succ, ← hk]⟩) n hn

private theorem natEmb_le_iff {m n : Nat} :
    m ≤ n ↔ natEmb.{u} m ≤ᵉ natEmb.{u} n := by
  constructor
  · intro hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction k with
    | zero => exact XXREAL_0.le_refl (rE (natEmb_isReal m))
    | succ k ih =>
      have hstep : natEmb.{u} (m + k) ≤ᵉ natEmb.{u} (m + (k + 1)) := by
        rw [Nat.add_succ, natEmb_succ]
        have h := XREAL_1.th7 (natEmb_isReal (m + k)) (natEmb_isReal (m + k)) zero_isReal one_isReal
          (XXREAL_0.le_refl (rE (natEmb_isReal (m + k)))) XREAL_0.lm8
        rwa [add_zero_r (natEmb_isReal (m + k))] at h
      exact le_trans_r (natEmb_isReal m) (natEmb_isReal (m + k)) (natEmb_isReal (m + (k + 1))) ih hstep
  · intro hle
    apply Classical.byContradiction; intro hnot
    have hgt : n + 1 ≤ m := Nat.lt_of_not_le hnot
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgt
    have h1 : natEmb.{u} (n + 1) ≤ᵉ natEmb.{u} m := by
      have : n + 1 ≤ m := hgt
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this
      clear hk hgt hnot hle this
      induction j with
      | zero => exact XXREAL_0.le_refl (rE (natEmb_isReal (n + 1)))
      | succ j ih =>
        have hstep : natEmb.{u} (n + 1 + j) ≤ᵉ natEmb.{u} (n + 1 + (j + 1)) := by
          change natEmb.{u} (n + 1 + j) ≤ᵉ natEmb.{u} ((n + 1 + j) + 1)
          rw [natEmb_succ]
          have h := XREAL_1.th7 (natEmb_isReal (n + 1 + j)) (natEmb_isReal (n + 1 + j)) zero_isReal one_isReal
            (XXREAL_0.le_refl (rE (natEmb_isReal (n + 1 + j)))) XREAL_0.lm8
          rwa [add_zero_r (natEmb_isReal (n + 1 + j))] at h
        exact le_trans_r (natEmb_isReal (n + 1)) (natEmb_isReal (n + 1 + j)) (natEmb_isReal (n + 1 + (j + 1))) ih hstep
    have hlt : natEmb.{u} n <ᵉ natEmb.{u} (n + 1) := by
      rw [natEmb_succ]
      have h := XREAL_1.th8 zero_isReal one_isReal (natEmb_isReal n) (natEmb_isReal n)
        zero_lt_one (XXREAL_0.le_refl (rE (natEmb_isReal n)))
      rwa [zero_add_r (natEmb_isReal n), XCMPLX_0.add_comm (rC one_isReal) (rC (natEmb_isReal n))] at h
    exact (lt_of_lt_of_le_r (natEmb_isReal n) (natEmb_isReal (n + 1)) (natEmb_isReal m) hlt h1).2
      (XXREAL_0.th1 (rE (natEmb_isReal n)) (rE (natEmb_isReal m))
        (lt_of_lt_of_le_r (natEmb_isReal n) (natEmb_isReal (n + 1)) (natEmb_isReal m) hlt h1).1 hle)

-- ============================================================================
-- Section 1: Real Powers for 0 < L < 1 (Th1 - Th3)
-- ============================================================================

/-- Mizar TBSP_1:2: 0 < L < 1 → 0 < L |^ k ∧ L |^ k ≤ 1. -/
theorem th2 {L k : TarskiSet.{u}} (hL : XREAL_0.isReal L) (hk : ORDINAL1.isNatural k)
    (hL0 : (∅ : TarskiSet.{u}) <ᵉ L) (hL1 : L <ᵉ FUNCT_3.one) :
    NEWTON.pow L k ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow L k := by
  rcases exists_natEmb hk with ⟨m, rfl⟩
  clear hk
  induction m with
  | zero =>
    rw [natEmb, NEWTON.th4]
    exact ⟨XXREAL_0.le_refl (rE one_isReal), zero_lt_one⟩
  | succ m ih =>
    rw [natEmb_succ, NEWTON.th6 (rC hL) (natEmb_isNatural m)]
    have hpr : XREAL_0.isReal (NEWTON.pow L (natEmb m)) := NEWTON.pow_isReal hL (natEmb_isNatural m)
    have hpos : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow L (natEmb m) *ᶜ L :=
      XREAL_1.th129 hpr hL ih.2 hL0
    have hle1 : NEWTON.pow L (natEmb m) *ᶜ L ≤ᵉ FUNCT_3.one := by
      have h1 := XREAL_1.th64 hpr one_isReal hL ih.1 hL0.1
      rw [one_mul_r hL] at h1
      exact le_trans_r (XREAL_0.mul_isReal hpr hL) hL one_isReal h1 hL1.1
    exact ⟨hle1, hpos⟩

/-- Mizar TBSP_1:1: 0 < L < 1 ∧ n ≤ m → L |^ m ≤ L |^ n. -/
theorem th1 {L n m : TarskiSet.{u}} (hL : XREAL_0.isReal L)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hL0 : (∅ : TarskiSet.{u}) <ᵉ L) (hL1 : L <ᵉ FUNCT_3.one) (hnm : n ≤ᵉ m) :
    NEWTON.pow L m ≤ᵉ NEWTON.pow L n := by
  rcases exists_natEmb hn with ⟨a, rfl⟩
  rcases exists_natEmb hm with ⟨b, rfl⟩
  have hab : a ≤ b := natEmb_le_iff.mpr hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hn hm hnm hab
  induction k with
  | zero => exact XXREAL_0.le_refl (rE (NEWTON.pow_isReal hL (natEmb_isNatural a)))
  | succ k ih =>
    rw [Nat.add_succ, natEmb_succ, NEWTON.th6 (rC hL) (natEmb_isNatural (a + k))]
    have hpr := NEWTON.pow_isReal hL (natEmb_isNatural (a + k))
    have hpos := (th2 hL (natEmb_isNatural (a + k)) hL0 hL1).2
    have hstep : NEWTON.pow L (natEmb (a + k)) *ᶜ L ≤ᵉ NEWTON.pow L (natEmb (a + k)) := by
      have h := XREAL_1.th64 hL one_isReal hpr hL1.1 hpos.1
      rw [one_mul_r hpr, XCMPLX_0.mul_comm (rC hL) (rC hpr)] at h
      exact h
    exact le_trans_r (XREAL_0.mul_isReal hpr hL) hpr (NEWTON.pow_isReal hL (natEmb_isNatural a)) hstep ih

/-- Mizar TBSP_1:3: 0 < L < 1 ∧ 0 < s → ∃ n ∈ NAT, L |^ n < s. -/
theorem th3 {L s : TarskiSet.{u}} (hL : XREAL_0.isReal L) (hs : XREAL_0.isReal s)
    (hL0 : (∅ : TarskiSet.{u}) <ᵉ L) (hL1 : L <ᵉ FUNCT_3.one) (hs0 : (∅ : TarskiSet.{u}) <ᵉ s) :
    ∃ n, ORDINAL1.isNatural n ∧ NEWTON.pow L n <ᵉ s := by
  -- Bernoulli: let d = (1 - L) / L > 0, then (1 / L) = 1 + d and (1 + d)^n ≥ 1 + n*d > 1/s
  let d := (FUNCT_3.one -ᶜ L) /ᶜ L
  have h1mL : XREAL_0.isReal (FUNCT_3.one -ᶜ L) := XREAL_0.sub_isReal one_isReal hL
  have h1mL_pos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one -ᶜ L) := XREAL_1.th50 hL one_isReal hL1
  have hd : XREAL_0.isReal d := XREAL_0.div_isReal h1mL hL
  have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := XREAL_1.th139 h1mL hL h1mL_pos hL0
  have h1pd : FUNCT_3.one +ᶜ d = FUNCT_3.one /ᶜ L := by
    have hLne : L ≠ (∅ : TarskiSet.{u}) := hL0.2.symm
    have hLdiv : L /ᶜ L = FUNCT_3.one := XCMPLX_1.th60 (rC hL) hLne
    calc FUNCT_3.one +ᶜ d
        = (L /ᶜ L) +ᶜ ((FUNCT_3.one -ᶜ L) /ᶜ L) := by rw [hLdiv]
      _ = (L +ᶜ (FUNCT_3.one -ᶜ L)) /ᶜ L := XCMPLX_1.th62 (rC hL) (rC h1mL) (rC hL)
      _ = FUNCT_3.one /ᶜ L := by
          rw [XCMPLX_0.add_comm (rC hL) (rC h1mL), ← XCMPLX_1.th27 (rC one_isReal) (rC hL)]
  have hbern : ∀ k : Nat, FUNCT_3.one +ᶜ (natEmb.{u} k *ᶜ d) ≤ᵉ NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb.{u} k) := by
    intro k
    induction k with
    | zero =>
      rw [natEmb, NEWTON.th4, XCMPLX_0.mul_comm (rC zero_isReal) (rC hd), mul_zero_r hd, add_zero_r one_isReal]
      exact XXREAL_0.le_refl (rE one_isReal)
    | succ k ih =>
      rw [natEmb_succ, NEWTON.th6 (rC (XREAL_0.div_isReal one_isReal hL)) (natEmb_isNatural k)]
      have hkd : XREAL_0.isReal (natEmb.{u} k *ᶜ d) := XREAL_0.mul_isReal (natEmb_isReal k) hd
      have h1kd : XREAL_0.isReal (FUNCT_3.one +ᶜ (natEmb.{u} k *ᶜ d)) := XREAL_0.add_isReal one_isReal hkd
      have hpow_r := NEWTON.pow_isReal (XREAL_0.div_isReal one_isReal hL) (natEmb_isNatural k)
      have hstep0 : NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb.{u} k) *ᶜ (FUNCT_3.one +ᶜ d) =
                    NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb.{u} k) *ᶜ (FUNCT_3.one /ᶜ L) := by rw [h1pd]
      rw [← hstep0]
      have h1pd_pos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ d) :=
        lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal hd) zero_lt_one
          (by have h := XREAL_1.th7 one_isReal one_isReal zero_isReal hd (XXREAL_0.le_refl (rE one_isReal)) hd_pos.1
              rwa [add_zero_r one_isReal] at h)
      have hstep := XREAL_1.th64 h1kd hpow_r (XREAL_0.add_isReal one_isReal hd) ih h1pd_pos.1
      -- (1 + k*d)*(1 + d) = 1 + (k+1)*d + k*d^2 ≥ 1 + (k+1)*d
      have hkd2_nn : (∅ : TarskiSet.{u}) ≤ᵉ (natEmb.{u} k *ᶜ d) *ᶜ d := by
        have hkn : (∅ : TarskiSet.{u}) ≤ᵉ natEmb.{u} k := natEmb_le_iff.mp (Nat.zero_le k)
        have hkd_nn : (∅ : TarskiSet.{u}) ≤ᵉ natEmb.{u} k *ᶜ d := by
          have h := XREAL_1.th64 zero_isReal (natEmb_isReal k) hd hkn hd_pos.1
          rwa [XCMPLX_0.mul_comm (rC zero_isReal) (rC hd), mul_zero_r hd] at h
        have h := XREAL_1.th64 zero_isReal hkd hd hkd_nn hd_pos.1
        rwa [XCMPLX_0.mul_comm (rC zero_isReal) (rC hd), mul_zero_r hd] at h
      have hexp : (FUNCT_3.one +ᶜ (natEmb.{u} k *ᶜ d)) *ᶜ (FUNCT_3.one +ᶜ d) =
                  (FUNCT_3.one +ᶜ ((natEmb.{u} k +ᶜ FUNCT_3.one) *ᶜ d)) +ᶜ ((natEmb.{u} k *ᶜ d) *ᶜ d) := by
        rw [XCMPLX_1.th8 (rC h1kd) (rC one_isReal) (rC hd), mul_one_r h1kd,
            XCMPLX_0.mul_comm (rC h1kd) (rC hd), XCMPLX_1.th8 (rC hd) (rC one_isReal) (rC hkd),
            mul_one_r hd, XCMPLX_0.mul_comm (rC hd) (rC hkd),
            XCMPLX_0.mul_comm (rC (XREAL_0.add_isReal (natEmb_isReal k) one_isReal)) (rC hd),
            XCMPLX_1.th8 (rC hd) (rC (natEmb_isReal k)) (rC one_isReal),
            mul_one_r hd, XCMPLX_0.mul_comm (rC hd) (rC (natEmb_isReal k)),
            XCMPLX_1.th1 (rC one_isReal) (rC hkd) (rC hd),
            XCMPLX_1.th1 (rC h1kd) (rC hd) (rC (XREAL_0.mul_isReal hkd hd))]
      have hge : FUNCT_3.one +ᶜ ((natEmb.{u} k +ᶜ FUNCT_3.one) *ᶜ d) ≤ᵉ
                 (FUNCT_3.one +ᶜ (natEmb.{u} k *ᶜ d)) *ᶜ (FUNCT_3.one +ᶜ d) := by
        rw [hexp]
        have hlhs_r := XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.add_isReal (natEmb_isReal k) one_isReal) hd)
        have h := XREAL_1.th7 hlhs_r hlhs_r zero_isReal (XREAL_0.mul_isReal hkd hd)
          (XXREAL_0.le_refl (rE hlhs_r)) hkd2_nn
        rwa [add_zero_r hlhs_r] at h
      exact le_trans_r (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.add_isReal (natEmb_isReal k) one_isReal) hd))
        (XREAL_0.mul_isReal h1kd (XREAL_0.add_isReal one_isReal hd))
        (XREAL_0.mul_isReal hpow_r (XREAL_0.add_isReal one_isReal hd)) hge hstep
  have hprod1 : ∀ k : Nat, NEWTON.pow L (natEmb.{u} k) *ᶜ NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb.{u} k) = FUNCT_3.one := by
    intro k
    induction k with
    | zero => rw [natEmb, NEWTON.th4, NEWTON.th4, mul_one_r one_isReal]
    | succ k ih =>
      rw [natEmb_succ, NEWTON.th6 (rC hL) (natEmb_isNatural k),
          NEWTON.th6 (rC (XREAL_0.div_isReal one_isReal hL)) (natEmb_isNatural k)]
      have hp1 := NEWTON.pow_isReal hL (natEmb_isNatural k)
      have hp2 := NEWTON.pow_isReal (XREAL_0.div_isReal one_isReal hL) (natEmb_isNatural k)
      have hinv := XREAL_0.div_isReal one_isReal hL
      have hLL : L *ᶜ (FUNCT_3.one /ᶜ L) = FUNCT_3.one := by
        rw [XCMPLX_0.mul_comm (rC hL) (rC hinv), XCMPLX_1.th87 (rC one_isReal) (rC hL) hL0.2.symm]
      calc (NEWTON.pow L (natEmb k) *ᶜ L) *ᶜ (NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb k) *ᶜ (FUNCT_3.one /ᶜ L))
          = (NEWTON.pow L (natEmb k) *ᶜ NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb k)) *ᶜ (L *ᶜ (FUNCT_3.one /ᶜ L)) := by
              rw [← XCMPLX_1.th4 (rC hp1) (rC hL) (rC (XREAL_0.mul_isReal hp2 hinv)),
                  XCMPLX_1.th4 (rC hL) (rC hp2) (rC hinv),
                  XCMPLX_0.mul_comm (rC hL) (rC hp2),
                  ← XCMPLX_1.th4 (rC hp2) (rC hL) (rC hinv),
                  XCMPLX_1.th4 (rC hp1) (rC hp2) (rC (XREAL_0.mul_isReal hL hinv))]
        _ = FUNCT_3.one := by rw [ih, hLL, mul_one_r one_isReal]
  -- Choose n ∈ NAT with (1 / s) / d < n
  have htarget : XREAL_0.isReal ((FUNCT_3.one /ᶜ s) /ᶜ d) := XREAL_0.div_isReal (XREAL_0.div_isReal one_isReal hs) hd
  rcases SEQ_4.th3 htarget with ⟨n, hn, hlt⟩
  rcases exists_natEmb hn with ⟨k, rfl⟩
  refine ⟨natEmb k, hn, ?_⟩
  have h1s_lt : FUNCT_3.one /ᶜ s <ᵉ natEmb.{u} k *ᶜ d := by
    have h := XREAL_1.th68 htarget (natEmb_isReal k) hd hd_pos hlt
    rwa [XCMPLX_1.th87 (rC (XREAL_0.div_isReal one_isReal hs)) (rC hd) hd_pos.2.symm] at h
  have h1s_lt2 : FUNCT_3.one /ᶜ s <ᵉ NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb.{u} k) := by
    have hkd_r := XREAL_0.mul_isReal (natEmb_isReal k) hd
    have hlt1 : natEmb.{u} k *ᶜ d <ᵉ FUNCT_3.one +ᶜ (natEmb.{u} k *ᶜ d) := by
      have h := XREAL_1.th8 zero_isReal one_isReal hkd_r hkd_r zero_lt_one (XXREAL_0.le_refl (rE hkd_r))
      rwa [zero_add_r hkd_r] at h
    exact lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hs) (XREAL_0.add_isReal one_isReal hkd_r)
      (NEWTON.pow_isReal (XREAL_0.div_isReal one_isReal hL) hn)
      (lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hs) hkd_r (XREAL_0.add_isReal one_isReal hkd_r) h1s_lt hlt1.1)
      (hbern k)
  -- Multiply both sides by L^k * s > 0
  have hLk_r := NEWTON.pow_isReal hL hn
  have hLk_pos := (th2 hL hn hL0 hL1).2
  have hLks_pos : (∅ : TarskiSet.{u}) <ᵉ (NEWTON.pow L (natEmb k) *ᶜ s) :=
    XREAL_1.th129 hLk_r hs hLk_pos hs0
  have hmul := XREAL_1.th68 (XREAL_0.div_isReal one_isReal hs)
    (NEWTON.pow_isReal (XREAL_0.div_isReal one_isReal hL) hn)
    (XREAL_0.mul_isReal hLk_r hs) hLks_pos h1s_lt2
  have hlhs : (FUNCT_3.one /ᶜ s) *ᶜ (NEWTON.pow L (natEmb k) *ᶜ s) = NEWTON.pow L (natEmb k) := by
    rw [XCMPLX_0.mul_comm (rC hLk_r) (rC hs),
        XCMPLX_1.th4 (rC (XREAL_0.div_isReal one_isReal hs)) (rC hs) (rC hLk_r),
        XCMPLX_1.th87 (rC one_isReal) (rC hs) hs0.2.symm, one_mul_r hLk_r]
  have hrhs : NEWTON.pow (FUNCT_3.one /ᶜ L) (natEmb k) *ᶜ (NEWTON.pow L (natEmb k) *ᶜ s) = s := by
    rw [XCMPLX_1.th4 (rC (NEWTON.pow_isReal (XREAL_0.div_isReal one_isReal hL) hn)) (rC hLk_r) (rC hs),
        XCMPLX_0.mul_comm (rC (NEWTON.pow_isReal (XREAL_0.div_isReal one_isReal hL) hn)) (rC hLk_r),
        hprod1 k, one_mul_r hs]
  rwa [hlhs, hrhs] at hmul

-- ============================================================================
-- Section 2: Totally Bounded, Sequences, Convergence, Cauchy, Completeness
-- ============================================================================

/-- Mizar TBSP_1:def 1: N is totally_bounded. -/
def isTotallyBounded (N : METRIC_1.MetrStruct.{u}) : Prop :=
  ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
    ∃ G, SETFAM_1.isSubsetFamily G N.carrier ∧ FINSET_1.isFinite G ∧
      N.carrier = TARSKI.union G ∧
      ∀ C, C ∈ G → ∃ w, w ∈ N.carrier ∧ C = METRIC_1.Ball N w r

/-- Mizar TBSP_1:4: f is sequence of N iff dom f = NAT ∧ ∀ n ∈ NAT, f.n ∈ N. -/
theorem th4 {N : METRIC_1.MetrStruct.{u}} (hNne : N.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) :
    FUNCT_2.isFunctionOf f NUMBERS.NAT N.carrier ↔
      RELAT_1.dom f = NUMBERS.NAT ∧ ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply f n ∈ N.carrier := by
  constructor
  · intro hfn
    refine ⟨hfn.2.1 hNne, fun n hn => ?_⟩
    have hd : n ∈ RELAT_1.dom f := (hfn.2.1 hNne).symm ▸ hn
    exact ((ZFMISC_1.th87).mp (hfn.1.2 _ ((@FUNCT_1.def2 f n).1 hd))).2
  · rintro ⟨hdom, happ⟩
    refine FUNCT_2.functionOf_of hf hdom (fun y hy => ?_)
    rcases (FUNCT_1.def3 hf.2).mp hy with ⟨n, hn, rfl⟩
    rw [hdom] at hn; exact happ n hn

/-- Mizar TBSP_1:def 2: S is convergent in N. -/
def isConvergent (N : METRIC_1.MetrStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  ∃ x, x ∈ N.carrier ∧ ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
    ∃ n, ORDINAL1.isNatural n ∧ ∀ m, ORDINAL1.isNatural m → n ≤ᵉ m →
      METRIC_1.dist N (FUNCT_1.apply S m) x <ᵉ r

open Classical in
/-- Mizar TBSP_1:def 3: lim S (unique limit of a convergent sequence in a MetrSpace M). -/
noncomputable def lim (M : METRIC_1.MetrStruct.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConvergent M S then Classical.choose h else ∅

theorem lim_spec {M : METRIC_1.MetrStruct.{u}} {S : TarskiSet.{u}} (hc : isConvergent M S) :
    lim M S ∈ M.carrier ∧
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
        ∃ n, ORDINAL1.isNatural n ∧ ∀ m, ORDINAL1.isNatural m → n ≤ᵉ m →
          METRIC_1.dist M (FUNCT_1.apply S m) (lim M S) <ᵉ r := by
  unfold lim; rw [dite_eq_left hc]; exact Classical.choose_spec hc

theorem lim_unique {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {S x y : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT M.carrier)
    (hx : x ∈ M.carrier) (hy : y ∈ M.carrier)
    (hlx : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ n, ORDINAL1.isNatural n ∧ ∀ m, ORDINAL1.isNatural m → n ≤ᵉ m →
        METRIC_1.dist M (FUNCT_1.apply S m) x <ᵉ r)
    (hly : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      ∃ n, ORDINAL1.isNatural n ∧ ∀ m, ORDINAL1.isNatural m → n ≤ᵉ m →
        METRIC_1.dist M (FUNCT_1.apply S m) y <ᵉ r) : x = y := by
  apply Classical.byContradiction; intro hxy
  have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hx
  have hd_pos : (∅ : TarskiSet.{u}) <ᵉ METRIC_1.dist M x y := METRIC_1.th7 hM (toEl hx) (toEl hy) hxy
  have hd_r := dist_isReal (M := M) hx hy
  rcases half_pos hd_r hd_pos with ⟨hr_pos, hr_sum⟩
  have hr_r := XREAL_0.div_isReal hd_r two_isReal
  rcases hlx _ hr_r hr_pos with ⟨n1, hn1, h1⟩
  rcases hly _ hr_r hr_pos with ⟨n2, hn2, h2⟩
  rcases exists_natEmb hn1 with ⟨k1, rfl⟩
  rcases exists_natEmb hn2 with ⟨k2, rfl⟩
  let m := natEmb.{u} (max k1 k2)
  have hm := natEmb_isNatural (max k1 k2)
  have hmM : FUNCT_1.apply S m ∈ M.carrier := (th4 hMne hS.1.1).mp hS |>.2 m hm
  have h1m := h1 m hm (natEmb_le_iff.mp (Nat.le_max_left k1 k2))
  have h2m := h2 m hm (natEmb_le_iff.mp (Nat.le_max_right k1 k2))
  have htri := hM.2.2.2 x (FUNCT_1.apply S m) y (toEl hx) (toEl hmM) (toEl hy)
  rw [hM.2.2.1 x (FUNCT_1.apply S m) (toEl hx) (toEl hmM)] at htri
  have hsum := XREAL_1.th8 (dist_isReal hmM hx) hr_r (dist_isReal hmM hy) hr_r h1m h2m.1
  rw [hr_sum] at hsum
  exact (lt_of_le_of_lt_r hd_r (XREAL_0.add_isReal (dist_isReal hmM hx) (dist_isReal hmM hy)) hd_r htri hsum).2 rfl

/-- Mizar TBSP_1:def 4: S is Cauchy in N. -/
def isCauchy (N : METRIC_1.MetrStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
    ∃ p, ORDINAL1.isNatural p ∧ ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
      p ≤ᵉ n → p ≤ᵉ m → METRIC_1.dist N (FUNCT_1.apply S n) (FUNCT_1.apply S m) <ᵉ r

/-- Mizar TBSP_1:def 5: N is complete. -/
def isComplete (N : METRIC_1.MetrStruct.{u}) : Prop :=
  ∀ S, FUNCT_2.isFunctionOf S NUMBERS.NAT N.carrier → isCauchy N S → isConvergent N S

/-- Mizar TBSP_1:5 & Registration 1: in a symmetric triangle MetrStruct, convergent → Cauchy. -/
theorem th5 {N : METRIC_1.MetrStruct.{u}} (hsym : METRIC_1.isSymmetric N) (htri : METRIC_1.isTriangle N)
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT N.carrier)
    (hconv : isConvergent N S) : isCauchy N S := by
  rcases hconv with ⟨x, hx, hlim⟩
  have hNne : N.carrier ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hx
  intro r hr hpos
  rcases half_pos hr hpos with ⟨hr2_pos, hr2_sum⟩
  have hr2_r := XREAL_0.div_isReal hr two_isReal
  rcases hlim _ hr2_r hr2_pos with ⟨p, hp, hpm⟩
  refine ⟨p, hp, fun n m hn hm hpn hpm' => ?_⟩
  have hnN : FUNCT_1.apply S n ∈ N.carrier := (th4 hNne hS.1.1).mp hS |>.2 n hn
  have hmN : FUNCT_1.apply S m ∈ N.carrier := (th4 hNne hS.1.1).mp hS |>.2 m hm
  have h1 := hpm n hn hpn
  have h2 := hpm m hm hpm'
  have ht := htri (FUNCT_1.apply S n) x (FUNCT_1.apply S m) (toEl hnN) (toEl hx) (toEl hmN)
  rw [hsym x (FUNCT_1.apply S m) (toEl hx) (toEl hmN)] at ht
  have hsum := XREAL_1.th8 (dist_isReal hnN hx) hr2_r (dist_isReal hmN hx) hr2_r h1 h2.1
  rw [hr2_sum] at hsum
  exact lt_of_le_of_lt_r (dist_isReal hnN hmN) (XREAL_0.add_isReal (dist_isReal hnN hx) (dist_isReal hmN hx)) hr ht hsum

/-- Mizar TBSP_1:6: in a symmetric MetrStruct, S is Cauchy ↔ ∀ r > 0, ∃ p, ∀ n ≥ p, ∀ k, dist(S.(n+k), S.n) < r. -/
theorem th6 {N : METRIC_1.MetrStruct.{u}} (hsym : METRIC_1.isSymmetric N)
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT N.carrier) :
    isCauchy N S ↔
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
        ∃ p, ORDINAL1.isNatural p ∧ ∀ n k, ORDINAL1.isNatural n → ORDINAL1.isNatural k →
          p ≤ᵉ n → METRIC_1.dist N (FUNCT_1.apply S (n +ᶜ k)) (FUNCT_1.apply S n) <ᵉ r := by
  constructor
  · intro hc r hr hpos
    rcases hc r hr hpos with ⟨p, hp, hpm⟩
    refine ⟨p, hp, fun n k hn hk hpn => ?_⟩
    rcases exists_natEmb hn with ⟨a, rfl⟩
    rcases exists_natEmb hk with ⟨b, rfl⟩
    have hnk : ORDINAL1.isNatural (natEmb a +ᶜ natEmb b) := by
      rw [← natEmb_add]; exact natEmb_isNatural (a + b)
    have hpnk : p ≤ᵉ natEmb a +ᶜ natEmb b := by
      rcases exists_natEmb hp with ⟨c, rfl⟩
      rw [← natEmb_add]; exact natEmb_le_iff.mp (Nat.le_trans (natEmb_le_iff.mpr hpn) (Nat.le_add_right a b))
    exact hpm _ _ hnk hn hpnk hpn
  · intro h r hr hpos
    rcases h r hr hpos with ⟨p, hp, hpk⟩
    refine ⟨p, hp, fun n m hn hm hpn hpm => ?_⟩
    rcases exists_natEmb hn with ⟨a, rfl⟩
    rcases exists_natEmb hm with ⟨b, rfl⟩
    by_cases hab : a ≤ b
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [natEmb_add]
      have h1 := hpk (natEmb a) (natEmb k) hn (natEmb_isNatural k) hpn
      have haN : FUNCT_1.apply S (natEmb a) ∈ N.carrier := (th4 hNne hS.1.1).mp hS |>.2 _ hn
      have habN : FUNCT_1.apply S (natEmb a +ᶜ natEmb k) ∈ N.carrier :=
        (th4 hNne hS.1.1).mp hS |>.2 _ (by rw [← natEmb_add]; exact natEmb_isNatural (a + k))
      rwa [dist_symm hsym habN haN] at h1
    · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le hab)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
      rw [natEmb_add]
      exact hpk (natEmb b) (natEmb k) hm (natEmb_isNatural k) hpm

/-- Mizar TBSP_1:7 (Banach Fixed Point Theorem for complete metric spaces). -/
theorem th7 {M : METRIC_1.MetrStruct.{u}} (hMne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hM : METRIC_1.isMetrSpace M) (hcomp : isComplete M)
    {f : TarskiSet.{u}} (hf : ALI2.isContraction M f) :
    ∃ c, c ∈ M.carrier ∧ FUNCT_1.apply f c = c ∧
      ∀ y, y ∈ M.carrier → FUNCT_1.apply f y = y → y = c := by
  rcases hf with ⟨hffn, L, hL, hL0, hL1, hlip⟩
  rcases XBOOLE_0.th7 hMne with ⟨x0, hx0⟩
  -- Define iterate sequence S(n) = f^n(x0)
  let iter : Nat → TarskiSet.{u} := Nat.rec x0 (fun _ prev => FUNCT_1.apply f prev)
  have hiter_mem : ∀ k : Nat, iter k ∈ M.carrier := by
    intro k; induction k with
    | zero => exact hx0
    | succ k ih =>
      have hd : iter k ∈ RELAT_1.dom f := (hffn.2.1 hMne).symm ▸ ih
      exact ((ZFMISC_1.th87).mp (hffn.1.2 _ ((@FUNCT_1.def2 f _).1 hd))).2
  -- Package iter as a Mizar sequence S : NAT → M.carrier
  have hexS : ∃ S, FUNCT_2.isFunctionOf S NUMBERS.NAT M.carrier ∧
      ∀ k : Nat, FUNCT_1.apply S (natEmb.{u} k) = iter k := by
    classical
    let phi : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      if h : ORDINAL1.isNatural n then iter (Classical.choose (exists_natEmb h)) else ∅
    rcases FUNCT_1.sch_Lambda NUMBERS.NAT phi with ⟨S, hSfn, hSdom, hSapp⟩
    have hnatInj : ∀ a b : Nat, natEmb.{u} a = natEmb.{u} b → a = b := fun a b heq =>
      Nat.le_antisymm (natEmb_le_iff.mpr (heq ▸ XXREAL_0.le_refl (rE (natEmb_isReal a))))
        (natEmb_le_iff.mpr (heq.symm ▸ XXREAL_0.le_refl (rE (natEmb_isReal b))))
    have hSval : ∀ k : Nat, FUNCT_1.apply S (natEmb.{u} k) = iter k := by
      intro k
      rw [hSapp _ (natEmb_isNatural k)]
      dsimp only [phi]; rw [dite_eq_left (natEmb_isNatural k)]
      have hch := Classical.choose_spec (exists_natEmb (natEmb_isNatural k))
      rw [hnatInj _ k hch.symm]
    have hSrng : RELAT_1.rng S ⊆ M.carrier := by
      intro y hy
      rcases (FUNCT_1.def3 hSfn.2).mp hy with ⟨n, hnd, rfl⟩
      rw [hSdom] at hnd
      rcases exists_natEmb hnd with ⟨k, rfl⟩
      rw [hSval k]; exact hiter_mem k
    exact ⟨S, FUNCT_2.functionOf_of hSfn hSdom hSrng, hSval⟩
  rcases hexS with ⟨S, hSfn, hSval⟩
  -- Step bound: dist(iter (k+1), iter k) ≤ dist(iter 1, iter 0) * L^k
  let d0 := METRIC_1.dist M (iter 1) (iter 0)
  have hd0_r : XREAL_0.isReal d0 := dist_isReal (hiter_mem 1) (hiter_mem 0)
  have hd0_nn : (∅ : TarskiSet.{u}) ≤ᵉ d0 := METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 (toEl (hiter_mem 1)) (toEl (hiter_mem 0))
  have hstep : ∀ k : Nat, METRIC_1.dist M (iter (k + 1)) (iter k) ≤ᵉ d0 *ᶜ NEWTON.pow L (natEmb.{u} k) := by
    intro k; induction k with
    | zero => rw [natEmb, NEWTON.th4, mul_one_r hd0_r]; exact XXREAL_0.le_refl (rE hd0_r)
    | succ k ih =>
      have h1 := hlip (iter (k + 1)) (iter k) (toEl (hiter_mem (k + 1))) (toEl (hiter_mem k))
      have h2 := XREAL_1.th64 (dist_isReal (hiter_mem (k + 1)) (hiter_mem k))
        (XREAL_0.mul_isReal hd0_r (NEWTON.pow_isReal hL (natEmb_isNatural k))) hL ih hL0.1
      rw [XCMPLX_0.mul_comm (rC (dist_isReal (hiter_mem (k + 1)) (hiter_mem k))) (rC hL)] at h2
      rw [natEmb_succ, NEWTON.th6 (rC hL) (natEmb_isNatural k),
          XCMPLX_1.th4 (rC hd0_r) (rC (NEWTON.pow_isReal hL (natEmb_isNatural k))) (rC hL)]
      exact le_trans_r (dist_isReal (hiter_mem (k + 2)) (hiter_mem (k + 1)))
        (XREAL_0.mul_isReal hL (dist_isReal (hiter_mem (k + 1)) (hiter_mem k)))
        (XREAL_0.mul_isReal (XREAL_0.mul_isReal hd0_r (NEWTON.pow_isReal hL (natEmb_isNatural k))) hL) h1 h2
  -- Geometric tail bound: dist(iter (a + k), iter a) ≤ d0 * L^a / (1 - L)
  have h1mL_r : XREAL_0.isReal (FUNCT_3.one -ᶜ L) := XREAL_0.sub_isReal one_isReal hL
  have h1mL_pos : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one -ᶜ L) := XREAL_1.th50 hL one_isReal hL1
  have htail : ∀ a k : Nat,
      METRIC_1.dist M (iter (a + k)) (iter a) ≤ᵉ (d0 *ᶜ (NEWTON.pow L (natEmb.{u} a) -ᶜ NEWTON.pow L (natEmb.{u} (a + k)))) /ᶜ (FUNCT_3.one -ᶜ L) := by
    intro a k; induction k with
    | zero =>
      rw [Nat.add_zero, dist_refl hM.1 (hiter_mem a),
          XCMPLX_1.th14 (rC (NEWTON.pow_isReal hL (natEmb_isNatural a))),
          mul_zero_r hd0_r, XCMPLX_0.def9,
          XCMPLX_0.mul_comm (rC zero_isReal) (rC (XREAL_0.inv_isReal h1mL_r)),
          mul_zero_r (XREAL_0.inv_isReal h1mL_r)]
      exact XXREAL_0.le_refl (rE zero_isReal)
    | succ k ih =>
      have htr := hM.2.2.2 (iter (a + k + 1)) (iter (a + k)) (iter a) (toEl (hiter_mem (a + k + 1))) (toEl (hiter_mem (a + k))) (toEl (hiter_mem a))
      have hst := hstep (a + k)
      have hsum := XREAL_1.th7 (dist_isReal (hiter_mem (a + k + 1)) (hiter_mem (a + k)))
        (XREAL_0.mul_isReal hd0_r (NEWTON.pow_isReal hL (natEmb_isNatural (a + k))))
        (dist_isReal (hiter_mem (a + k)) (hiter_mem a))
        (XREAL_0.div_isReal (XREAL_0.mul_isReal hd0_r (XREAL_0.sub_isReal (NEWTON.pow_isReal hL (natEmb_isNatural a)) (NEWTON.pow_isReal hL (natEmb_isNatural (a + k))))) h1mL_r)
        hst ih
      -- Algebraic identity: d0*L^(a+k) + d0*(L^a - L^(a+k))/(1-L) = d0*(L^a - L^(a+k+1))/(1-L)
      have halg : d0 *ᶜ NEWTON.pow L (natEmb.{u} (a + k)) +ᶜ
                  (d0 *ᶜ (NEWTON.pow L (natEmb.{u} a) -ᶜ NEWTON.pow L (natEmb.{u} (a + k)))) /ᶜ (FUNCT_3.one -ᶜ L) =
                  (d0 *ᶜ (NEWTON.pow L (natEmb.{u} a) -ᶜ NEWTON.pow L (natEmb.{u} (a + k + 1)))) /ᶜ (FUNCT_3.one -ᶜ L) := by
        have hLa := NEWTON.pow_isReal hL (natEmb_isNatural a)
        have hLak := NEWTON.pow_isReal hL (natEmb_isNatural (a + k))
        have h1ne : (FUNCT_3.one -ᶜ L) ≠ (∅ : TarskiSet.{u}) := h1mL_pos.2.symm
        have hmul1 : d0 *ᶜ NEWTON.pow L (natEmb (a + k)) =
                     ((d0 *ᶜ NEWTON.pow L (natEmb (a + k))) *ᶜ (FUNCT_3.one -ᶜ L)) /ᶜ (FUNCT_3.one -ᶜ L) :=
          XCMPLX_1.th89 (rC (XREAL_0.mul_isReal hd0_r hLak)) (rC h1mL_r) h1ne
        rw [hmul1, XCMPLX_1.th62 (rC (XREAL_0.mul_isReal (XREAL_0.mul_isReal hd0_r hLak) h1mL_r))
            (rC (XREAL_0.mul_isReal hd0_r (XREAL_0.sub_isReal hLa hLak))) (rC h1mL_r)]
        congr 1
        rw [natEmb_succ, NEWTON.th6 (rC hL) (natEmb_isNatural (a + k)),
            ← XCMPLX_1.th4 (rC hd0_r) (rC hLak) (rC h1mL_r),
            ← XCMPLX_1.th8 (rC hd0_r) (rC (XREAL_0.mul_isReal hLak h1mL_r)) (rC (XREAL_0.sub_isReal hLa hLak))]
        congr 1
        -- L^(a+k)*(1-L) + (L^a - L^(a+k)) = L^a - L^(a+k)*L
        rw [XCMPLX_1.th40 (rC hLak) (rC one_isReal) (rC hL), mul_one_r hLak,
            XCMPLX_0.add_comm (rC (XREAL_0.sub_isReal hLak (XREAL_0.mul_isReal hLak hL))) (rC (XREAL_0.sub_isReal hLa hLak)),
            @XCMPLX_0.def8 (NEWTON.pow L (natEmb (a + k))) (NEWTON.pow L (natEmb (a + k)) *ᶜ L),
            XCMPLX_1.th1 (rC (XREAL_0.sub_isReal hLa hLak)) (rC hLak) (XCMPLX_0.neg_isComplex (rC (XREAL_0.mul_isReal hLak hL))),
            ← XCMPLX_1.th27 (rC hLa) (rC hLak),
            ← @XCMPLX_0.def8 (NEWTON.pow L (natEmb a)) (NEWTON.pow L (natEmb (a + k)) *ᶜ L)]
      rw [halg] at hsum
      exact le_trans_r (dist_isReal (hiter_mem (a + k + 1)) (hiter_mem a))
        (XREAL_0.add_isReal (dist_isReal (hiter_mem (a + k + 1)) (hiter_mem (a + k))) (dist_isReal (hiter_mem (a + k)) (hiter_mem a)))
        (XREAL_0.div_isReal (XREAL_0.mul_isReal hd0_r (XREAL_0.sub_isReal (NEWTON.pow_isReal hL (natEmb_isNatural a)) (NEWTON.pow_isReal hL (natEmb_isNatural (a + k + 1))))) h1mL_r)
        htr hsum
  -- Therefore S is Cauchy!
  have hCauchy : isCauchy M S := by
    rw [th6 hM.2.2.1 hMne hSfn]
    intro r hr hpos
    -- Choose p such that L^p < r*(1-L)/(d0+1)
    have hd0p1_r : XREAL_0.isReal (d0 +ᶜ FUNCT_3.one) := XREAL_0.add_isReal hd0_r one_isReal
    have hd0p1_pos : (∅ : TarskiSet.{u}) <ᵉ (d0 +ᶜ FUNCT_3.one) :=
      XREAL_1.th34 hd0_r one_isReal hd0_nn zero_lt_one
    have hs_r : XREAL_0.isReal ((r *ᶜ (FUNCT_3.one -ᶜ L)) /ᶜ (d0 +ᶜ FUNCT_3.one)) :=
      XREAL_0.div_isReal (XREAL_0.mul_isReal hr h1mL_r) hd0p1_r
    have hs_pos : (∅ : TarskiSet.{u}) <ᵉ ((r *ᶜ (FUNCT_3.one -ᶜ L)) /ᶜ (d0 +ᶜ FUNCT_3.one)) :=
      XREAL_1.th139 (XREAL_0.mul_isReal hr h1mL_r) hd0p1_r (XREAL_1.th129 hr h1mL_r hpos h1mL_pos) hd0p1_pos
    rcases th3 hL hs_r hL0 hL1 hs_pos with ⟨p, hp, hLp⟩
    refine ⟨p, hp, fun n k hn hk hpn => ?_⟩
    rcases exists_natEmb hn with ⟨a, rfl⟩
    rcases exists_natEmb hk with ⟨b, rfl⟩
    rw [← natEmb_add, hSval (a + b), hSval a]
    have hLa_le_Lp := th1 hL hp hn hL0 hL1 hpn
    have hLa_r := NEWTON.pow_isReal hL hn
    have hLab_r := NEWTON.pow_isReal hL (natEmb_isNatural (a + b))
    have hLab_pos := (th2 hL (natEmb_isNatural (a + b)) hL0 hL1).2
    have hdiff_le : NEWTON.pow L (natEmb a) -ᶜ NEWTON.pow L (natEmb (a + b)) ≤ᵉ NEWTON.pow L (natEmb a) := by
      have hadd := XREAL_1.th7 hLa_r hLa_r zero_isReal hLab_r (XXREAL_0.le_refl (rE hLa_r)) hLab_pos.1
      rw [add_zero_r hLa_r] at hadd
      have hsub := (XREAL_1.th9 hLa_r (XREAL_0.add_isReal hLa_r hLab_r) hLab_r).mp hadd
      rwa [← XCMPLX_1.th26 (rC hLa_r) (rC hLab_r)] at hsub
    have h1 := XREAL_1.th64 (XREAL_0.sub_isReal hLa_r hLab_r) hLa_r hd0_r hdiff_le hd0_nn
    rw [XCMPLX_0.mul_comm (rC (XREAL_0.sub_isReal hLa_r hLab_r)) (rC hd0_r),
        XCMPLX_0.mul_comm (rC hLa_r) (rC hd0_r)] at h1
    have h2 : d0 *ᶜ NEWTON.pow L (natEmb a) <ᵉ r *ᶜ (FUNCT_3.one -ᶜ L) := by
      have hd0_lt : d0 <ᵉ d0 +ᶜ FUNCT_3.one := by
        have h := XREAL_1.th8 zero_isReal one_isReal hd0_r hd0_r zero_lt_one (XXREAL_0.le_refl (rE hd0_r))
        rwa [zero_add_r hd0_r, XCMPLX_0.add_comm (rC one_isReal) (rC hd0_r)] at h
      have hLa_pos := (th2 hL hn hL0 hL1).2
      have ha1 := XREAL_1.th68 hd0_r hd0p1_r hLa_r hLa_pos hd0_lt
      have ha2 : (d0 +ᶜ FUNCT_3.one) *ᶜ NEWTON.pow L (natEmb a) <ᵉ r *ᶜ (FUNCT_3.one -ᶜ L) := by
        have hLa_lt := lt_of_le_of_lt_r hLa_r (NEWTON.pow_isReal hL hp) hs_r hLa_le_Lp hLp
        have hm := XREAL_1.th68 hLa_r hs_r hd0p1_r hd0p1_pos hLa_lt
        rw [XCMPLX_0.mul_comm (rC hLa_r) (rC hd0p1_r),
            XCMPLX_1.th87 (rC (XREAL_0.mul_isReal hr h1mL_r)) (rC hd0p1_r) hd0p1_pos.2.symm] at hm
        exact hm
      exact lt_of_lt_of_le_r (XREAL_0.mul_isReal hd0_r hLa_r) (XREAL_0.mul_isReal hd0p1_r hLa_r)
        (XREAL_0.mul_isReal hr h1mL_r) ha1 ha2.1
    have h3 : (d0 *ᶜ (NEWTON.pow L (natEmb a) -ᶜ NEWTON.pow L (natEmb (a + b)))) /ᶜ (FUNCT_3.one -ᶜ L) <ᵉ r := by
      have hnum := lt_of_le_of_lt_r (XREAL_0.mul_isReal hd0_r (XREAL_0.sub_isReal hLa_r hLab_r))
        (XREAL_0.mul_isReal hd0_r hLa_r) (XREAL_0.mul_isReal hr h1mL_r) h1 h2
      have hdiv := XREAL_1.th74 (XREAL_0.mul_isReal hd0_r (XREAL_0.sub_isReal hLa_r hLab_r))
        (XREAL_0.mul_isReal hr h1mL_r) h1mL_r h1mL_pos hnum
      rw [← XCMPLX_1.th89 (rC hr) (rC h1mL_r) h1mL_pos.2.symm] at hdiv; exact hdiv
    exact lt_of_le_of_lt_r (dist_isReal (hiter_mem (a + b)) (hiter_mem a))
      (XREAL_0.div_isReal (XREAL_0.mul_isReal hd0_r (XREAL_0.sub_isReal hLa_r hLab_r)) h1mL_r) hr
      (htail a b) h3
  -- By completeness, S converges to c ∈ M
  rcases hcomp S hSfn hCauchy with ⟨c, hcM, hclim⟩
  have hfcM : FUNCT_1.apply f c ∈ M.carrier := by
    have hd : c ∈ RELAT_1.dom f := (hffn.2.1 hMne).symm ▸ hcM
    exact ((ZFMISC_1.th87).mp (hffn.1.2 _ ((@FUNCT_1.def2 f c).1 hd))).2
  -- Show f.c = c
  have hfix : FUNCT_1.apply f c = c := by
    apply Classical.byContradiction; intro hne
    have hd_pos := METRIC_1.th7 hM (toEl hfcM) (toEl hcM) hne
    have hd_r := dist_isReal hfcM hcM
    rcases half_pos hd_r hd_pos with ⟨hr_pos, hr_sum⟩
    have hr_r := XREAL_0.div_isReal hd_r two_isReal
    rcases hclim _ hr_r hr_pos with ⟨p, hp, hpm⟩
    rcases exists_natEmb hp with ⟨k, rfl⟩
    have h1 := hpm (natEmb k) hp (XXREAL_0.le_refl (rE (natEmb_isReal k)))
    have h2 := hpm (natEmb (k + 1)) (natEmb_isNatural (k + 1)) (natEmb_le_iff.mp (Nat.le_succ k))
    rw [hSval k] at h1; rw [hSval (k + 1)] at h2
    have h3 : METRIC_1.dist M (FUNCT_1.apply f c) (iter (k + 1)) ≤ᵉ L *ᶜ METRIC_1.dist M c (iter k) :=
      hlip c (iter k) (toEl hcM) (toEl (hiter_mem k))
    have h4 : METRIC_1.dist M (FUNCT_1.apply f c) (iter (k + 1)) <ᵉ (METRIC_1.dist M (FUNCT_1.apply f c) c) /ᶜ XCMPLX_1.two := by
      have hdk_r := dist_isReal (hiter_mem k) hcM
      have hdk_nn := METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 (toEl (hiter_mem k)) (toEl hcM)
      rw [dist_symm hM.2.2.1 hcM (hiter_mem k)] at h3
      have hLle : L *ᶜ METRIC_1.dist M (iter k) c ≤ᵉ METRIC_1.dist M (iter k) c := by
        have h := XREAL_1.th64 hL one_isReal hdk_r hL1.1 hdk_nn
        rwa [one_mul_r hdk_r] at h
      exact lt_of_le_of_lt_r (dist_isReal hfcM (hiter_mem (k + 1))) hdk_r hr_r
        (le_trans_r (dist_isReal hfcM (hiter_mem (k + 1))) (XREAL_0.mul_isReal hL hdk_r) hdk_r h3 hLle) h1
    have htri := hM.2.2.2 (FUNCT_1.apply f c) (iter (k + 1)) c (toEl hfcM) (toEl (hiter_mem (k + 1))) (toEl hcM)
    have hsum := XREAL_1.th8 (dist_isReal hfcM (hiter_mem (k + 1))) hr_r (dist_isReal (hiter_mem (k + 1)) hcM) hr_r h4 h2.1
    rw [hr_sum] at hsum
    exact (lt_of_le_of_lt_r hd_r (XREAL_0.add_isReal (dist_isReal hfcM (hiter_mem (k + 1))) (dist_isReal (hiter_mem (k + 1)) hcM)) hd_r htri hsum).2 rfl
  -- Uniqueness
  refine ⟨c, hcM, hfix, fun y hyM hyfix => ?_⟩
  apply Classical.byContradiction; intro hyc
  have hd_pos := METRIC_1.th7 hM (toEl hyM) (toEl hcM) hyc
  have hd_r := dist_isReal hyM hcM
  have h1 := hlip y c (toEl hyM) (toEl hcM)
  rw [hyfix, hfix] at h1
  have h2 : L *ᶜ METRIC_1.dist M y c <ᵉ METRIC_1.dist M y c := by
    have h := XREAL_1.th68 hL one_isReal hd_r hd_pos hL1
    rwa [one_mul_r hd_r] at h
  exact (lt_of_le_of_lt_r hd_r (XREAL_0.mul_isReal hL hd_r) hd_r h1 h2).2 rfl


/-- Mizar TBSP_1:8: TopSpaceMetr(T) compact → T is complete (for symmetric triangle Reflexive T). -/
theorem th8 {T : METRIC_1.MetrStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    (hCmp : COMPTS_1.isCompact (PCOMPS_1.TopSpaceMetr T)) : isComplete T := by
  intro S hSfn hCauchy
  -- Suppose S does not converge. Then every x ∈ T has a radius r_x > 0 such that Ball(x, r_x) contains
  -- only finitely many indices (or rather: ∃ r_x > 0, ∀ n, ∃ m ≥ n, dist(S.m, x) ≥ r_x).
  -- By compactness, cover T by finitely many Ball(x_i, r_i / 2); let r = min_i (r_i / 2) > 0.
  -- Since S is Cauchy, ∃ p, ∀ m ≥ p, dist(S.m, S.p) < r. Pick x_i with S.p ∈ Ball(x_i, r_i / 2).
  -- Then for all m ≥ p, dist(S.m, x_i) ≤ dist(S.m, S.p) + dist(S.p, x_i) < r + r_i/2 ≤ r_i, contradiction!
  apply Classical.byContradiction; intro hnotConv
  have hbad : ∀ x, x ∈ T.carrier → ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ n, ORDINAL1.isNatural n → ∃ m, ORDINAL1.isNatural m ∧ n ≤ᵉ m ∧ r ≤ᵉ METRIC_1.dist T (FUNCT_1.apply S m) x := by
    intro x hx
    apply Classical.byContradiction; intro hno
    apply hnotConv; refine ⟨x, hx, fun r hr hpos => ?_⟩
    apply Classical.byContradiction; intro hnoN
    apply hno; refine ⟨r, hr, hpos, fun n hn => ?_⟩
    apply Classical.byContradiction; intro hnoM
    apply hnoN; refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmT : FUNCT_1.apply S m ∈ T.carrier := (th4 hTne hSfn.1.1).mp hSfn |>.2 m hm
    exact (real_not_le_iff_lt hr (dist_isReal hmT hx)).mp (fun hle => hnoM ⟨m, hm, hnm, hle⟩)
  -- Build open cover F = { Ball(x, r_x / 2) | x ∈ T }
  classical
  let rad : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if hx : x ∈ T.carrier then Classical.choose (hbad x hx) else FUNCT_3.one
  have hrad_spec : ∀ x, (hx : x ∈ T.carrier) →
      XREAL_0.isReal (rad x) ∧ (∅ : TarskiSet.{u}) <ᵉ rad x ∧
      ∀ n, ORDINAL1.isNatural n → ∃ m, ORDINAL1.isNatural m ∧ n ≤ᵉ m ∧ rad x ≤ᵉ METRIC_1.dist T (FUNCT_1.apply S m) x := by
    intro x hx; dsimp only [rad]; rw [dite_eq_left hx]; exact Classical.choose_spec (hbad x hx)
  let F := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun B => ∃ x, x ∈ T.carrier ∧ B = METRIC_1.Ball T x (rad x /ᶜ XCMPLX_1.two))
  have hFfam : SETFAM_1.isSubsetFamily F (PCOMPS_1.TopSpaceMetr T).carrier :=
    fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
  have hFcov : SETFAM_1.isCover F (PCOMPS_1.TopSpaceMetr T).carrier := by
    intro x hx
    have hrx := hrad_spec x hx
    have hhalf := (half_pos hrx.1 hrx.2.1).1
    have hxB : x ∈ METRIC_1.Ball T x (rad x /ᶜ XCMPLX_1.two) :=
      (METRIC_1.th11 (toEl hx) (toEl hx)).mpr ⟨hTne, by rw [dist_refl hTref hx]; exact hhalf⟩
    refine (TARSKI.def4 F x).mpr ⟨METRIC_1.Ball T x (rad x /ᶜ XCMPLX_1.two), hxB,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (METRIC_1.Ball_sub T x _), x, hx, rfl⟩⟩
  have hFo : TOPS_2.isOpenFamily (PCOMPS_1.TopSpaceMetr T) F := by
    intro B hB
    rcases ((AXIOMS.sep_iff _ _ B).mp hB).2 with ⟨x, hx, rfl⟩
    exact PCOMPS_1.th29 hTtri (toEl hx) (XREAL_0.div_isReal (hrad_spec x hx).1 two_isReal)
  rcases hCmp F hFfam hFcov hFo with ⟨G, _, hGsub, hGcov, hGfin⟩
  -- For each B ∈ G, choose center x_B ∈ T with B = Ball(x_B, rad(x_B)/2).
  -- Since G is finite and non-empty (T ≠ ∅), the set of positive reals { rad(x_B)/2 | B ∈ G } has a positive lower bound eps > 0!
  have hGne : G ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rcases XBOOLE_0.th7 hTne with ⟨x, hx⟩
    have hxU := hGcov x hx; rw [h0, ZFMISC_1.th2] at hxU; exact (XBOOLE_0.empty_iff x).mp hxU
  -- Prove by finite induction on G that ∃ eps > 0, ∀ B ∈ G, ∃ x ∈ T, B = Ball(x, rad x / 2) ∧ eps ≤ rad x / 2
  have hexEps : ∀ H, FINSET_1.isFinite H → H ⊆ F → H ≠ (∅ : TarskiSet.{u}) →
      ∃ eps, XREAL_0.isReal eps ∧ (∅ : TarskiSet.{u}) <ᵉ eps ∧
        ∀ B, B ∈ H → ∃ x, x ∈ T.carrier ∧ B = METRIC_1.Ball T x (rad x /ᶜ XCMPLX_1.two) ∧
          eps ≤ᵉ (rad x /ᶜ XCMPLX_1.two) := by
    intro H hHfin
    refine FINSET_1.sch_Finite (A := H) (fun K => K ⊆ F → K ≠ (∅ : TarskiSet.{u}) →
      ∃ eps, XREAL_0.isReal eps ∧ (∅ : TarskiSet.{u}) <ᵉ eps ∧
        ∀ B, B ∈ K → ∃ x, x ∈ T.carrier ∧ B = METRIC_1.Ball T x (rad x /ᶜ XCMPLX_1.two) ∧
          eps ≤ᵉ (rad x /ᶜ XCMPLX_1.two)) hHfin ?_ ?_
    · intro _ h0; exact False.elim (h0 rfl)
    · intro B H0 _ _ ih hSub _
      have hBF : B ∈ F := hSub B ((XBOOLE_0.def3 _ _ B).mpr (Or.inr ((TARSKI.def1 B B).mpr rfl)))
      rcases ((AXIOMS.sep_iff _ _ B).mp hBF).2 with ⟨xB, hxB, hBeq⟩
      have hrxB := hrad_spec xB hxB
      have hhalfB_r := XREAL_0.div_isReal hrxB.1 two_isReal
      have hhalfB_pos := (half_pos hrxB.1 hrxB.2.1).1
      by_cases hH0 : H0 = (∅ : TarskiSet.{u})
      · refine ⟨rad xB /ᶜ XCMPLX_1.two, hhalfB_r, hhalfB_pos, fun C hC => ?_⟩
        rcases (XBOOLE_0.def3 _ _ C).mp hC with h1 | h2
        · rw [hH0] at h1; exact False.elim ((XBOOLE_0.empty_iff C).mp h1)
        · rw [(TARSKI.def1 B C).mp h2]; exact ⟨xB, hxB, hBeq, XXREAL_0.le_refl (rE hhalfB_r)⟩
      · have hH0F : H0 ⊆ F := fun C hC => hSub C ((XBOOLE_0.def3 _ _ C).mpr (Or.inl hC))
        rcases ih hH0F hH0 with ⟨eps0, heps0_r, heps0_pos, heps0⟩
        by_cases hle : eps0 ≤ᵉ (rad xB /ᶜ XCMPLX_1.two)
        · refine ⟨eps0, heps0_r, heps0_pos, fun C hC => ?_⟩
          rcases (XBOOLE_0.def3 _ _ C).mp hC with h1 | h2
          · exact heps0 C h1
          · rw [(TARSKI.def1 B C).mp h2]; exact ⟨xB, hxB, hBeq, hle⟩
        · have hlt := (real_not_le_iff_lt heps0_r hhalfB_r).mp hle
          refine ⟨rad xB /ᶜ XCMPLX_1.two, hhalfB_r, hhalfB_pos, fun C hC => ?_⟩
          rcases (XBOOLE_0.def3 _ _ C).mp hC with h1 | h2
          · rcases heps0 C h1 with ⟨xC, hxC, hCeq, hCle⟩
            exact ⟨xC, hxC, hCeq, le_trans_r hhalfB_r heps0_r (XREAL_0.div_isReal (hrad_spec xC hxC).1 two_isReal) hlt.1 hCle⟩
          · rw [(TARSKI.def1 B C).mp h2]; exact ⟨xB, hxB, hBeq, XXREAL_0.le_refl (rE hhalfB_r)⟩
  rcases hexEps G hGfin hGsub hGne with ⟨eps, heps_r, heps_pos, heps⟩
  rcases hCauchy eps heps_r heps_pos with ⟨p, hp, hpm⟩
  have hSpT : FUNCT_1.apply S p ∈ T.carrier := (th4 hTne hSfn.1.1).mp hSfn |>.2 p hp
  rcases (TARSKI.def4 G _).mp (hGcov _ hSpT) with ⟨B, hSpB, hBG⟩
  rcases heps B hBG with ⟨xB, hxB, hBeq, heps_le⟩
  rw [hBeq] at hSpB
  have hdist_Sp_xB : METRIC_1.dist T xB (FUNCT_1.apply S p) <ᵉ (rad xB /ᶜ XCMPLX_1.two) :=
    ((METRIC_1.th11 (toEl hxB) (toEl hSpT)).mp hSpB).2
  rcases (hrad_spec xB hxB).2.2 p hp with ⟨m, hm, hpm_le, hrad_le⟩
  have hSmT : FUNCT_1.apply S m ∈ T.carrier := (th4 hTne hSfn.1.1).mp hSfn |>.2 m hm
  have hdist_Sm_Sp : METRIC_1.dist T (FUNCT_1.apply S m) (FUNCT_1.apply S p) <ᵉ eps :=
    hpm m p hm hp hpm_le (XXREAL_0.le_refl (rE (NUMBERS.th19 p hp)))
  have hdist_Sm_Sp2 : METRIC_1.dist T (FUNCT_1.apply S m) (FUNCT_1.apply S p) <ᵉ (rad xB /ᶜ XCMPLX_1.two) :=
    lt_of_lt_of_le_r (dist_isReal hSmT hSpT) heps_r (XREAL_0.div_isReal (hrad_spec xB hxB).1 two_isReal) hdist_Sm_Sp heps_le
  have htri := hTtri (FUNCT_1.apply S m) (FUNCT_1.apply S p) xB (toEl hSmT) (toEl hSpT) (toEl hxB)
  rw [hTsym (FUNCT_1.apply S p) xB (toEl hSpT) (toEl hxB)] at htri
  have hsum := XREAL_1.th8 (dist_isReal hSmT hSpT) (XREAL_0.div_isReal (hrad_spec xB hxB).1 two_isReal)
    (dist_isReal hxB hSpT) (XREAL_0.div_isReal (hrad_spec xB hxB).1 two_isReal) hdist_Sm_Sp2 hdist_Sp_xB.1
  rw [(half_pos (hrad_spec xB hxB).1 (hrad_spec xB hxB).2.1).2] at hsum
  have hlt := lt_of_le_of_lt_r (dist_isReal hSmT hxB)
    (XREAL_0.add_isReal (dist_isReal hSmT hSpT) (dist_isReal hxB hSpT)) (hrad_spec xB hxB).1 htri hsum
  exact (lt_of_le_of_lt_r (hrad_spec xB hxB).1 (dist_isReal hSmT hxB) (hrad_spec xB hxB).1 hrad_le hlt).2 rfl

/-- Mizar TBSP_1:9: Reflexive triangle N with TopSpaceMetr(N) compact → N is totally_bounded. -/
theorem th9 {N : METRIC_1.MetrStruct.{u}} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNref : METRIC_1.isReflexive N) (hNtri : METRIC_1.isTriangle N)
    (hCmp : COMPTS_1.isCompact (PCOMPS_1.TopSpaceMetr N)) : isTotallyBounded N := by
  intro r hr hpos
  let F := AXIOMS.sep (ZFMISC_1.bool N.carrier) (fun B => ∃ w, w ∈ N.carrier ∧ B = METRIC_1.Ball N w r)
  have hFfam : SETFAM_1.isSubsetFamily F (PCOMPS_1.TopSpaceMetr N).carrier :=
    fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
  have hFcov : SETFAM_1.isCover F (PCOMPS_1.TopSpaceMetr N).carrier := by
    intro w hw
    have hwB : w ∈ METRIC_1.Ball N w r := (METRIC_1.th11 (toEl hw) (toEl hw)).mpr ⟨hNne, by rw [dist_refl hNref hw]; exact hpos⟩
    exact (TARSKI.def4 F w).mpr ⟨METRIC_1.Ball N w r, hwB,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (METRIC_1.Ball_sub N w r), w, hw, rfl⟩⟩
  have hFo : TOPS_2.isOpenFamily (PCOMPS_1.TopSpaceMetr N) F := by
    intro B hB
    rcases ((AXIOMS.sep_iff _ _ B).mp hB).2 with ⟨w, hw, rfl⟩
    exact PCOMPS_1.th29 hNtri (toEl hw) hr
  rcases hCmp F hFfam hFcov hFo with ⟨G, hGfam, hGsub, hGcov, hGfin⟩
  refine ⟨G, hGfam, hGfin, ?_, fun C hC => ((AXIOMS.sep_iff _ _ C).mp (hGsub C hC)).2⟩
  apply XBOOLE_0.eq_iff_subset.mpr
  refine ⟨hGcov, fun x hx => ?_⟩
  rcases (TARSKI.def4 G x).mp hx with ⟨C, hxC, hCG⟩
  exact (ZFMISC_1.def1 _ C).mp (hGfam C hCG) x hxC

-- ============================================================================
-- Section 3: Bounded Metric Spaces and Subsets (Def6 - Def7, Th10 - Th19)
-- ============================================================================

/-- Mizar TBSP_1:def 6: N is bounded. -/
def isBoundedSpace (N : METRIC_1.MetrStruct.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
    ∀ x y, x ∈ N.carrier → y ∈ N.carrier → METRIC_1.dist N x y ≤ᵉ r

/-- Mizar TBSP_1:def 7: C is bounded (subset of N). -/
def isBoundedSubset (N : METRIC_1.MetrStruct.{u}) (C : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
    ∀ x y, x ∈ C → y ∈ C → METRIC_1.dist N x y ≤ᵉ r

/-- Registration 2 & 3: DiscreteSpace(A) is bounded (so bounded MetrSpace exists). -/
theorem DiscreteSpace_isBounded {A : TarskiSet.{u}} (_hA : A ≠ (∅ : TarskiSet.{u})) :
    isBoundedSpace (METRIC_1.DiscreteSpace A) := by
  refine ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun x y hx hy => ?_⟩
  have h10 := METRIC_1.def10 (A := A) (Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩) (Or.inr ⟨fun h => h ⟨y, hy⟩, hy⟩)
  by_cases hxy : x = y
  · subst hxy; change BINOP_1.apply2 (METRIC_1.discrete_dist A) x x ≤ᵉ FUNCT_3.one
    rw [h10.1]; exact XREAL_0.lm8
  · change BINOP_1.apply2 (METRIC_1.discrete_dist A) x y ≤ᵉ FUNCT_3.one
    rw [h10.2 hxy]; exact XXREAL_0.le_refl (rE one_isReal)

/-- Registration 4 & 5: empty subset is bounded (so bounded Subset of N exists). -/
theorem empty_isBounded (N : METRIC_1.MetrStruct.{u}) : isBoundedSubset N (∅ : TarskiSet.{u}) :=
  ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun x _ hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

/-- Mizar TBSP_1:10: characterization of bounded subsets via a basepoint w. -/
theorem th10 {N : METRIC_1.MetrStruct.{u}} {C : TarskiSet.{u}} (hCN : C ⊆ N.carrier) :
    (C ≠ (∅ : TarskiSet.{u}) → isBoundedSubset N C →
      ∃ r w, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧ w ∈ C ∧
        ∀ z, z ∈ C → METRIC_1.dist N w z ≤ᵉ r) ∧
    (METRIC_1.isSymmetric N → METRIC_1.isTriangle N →
      (∃ r w, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧ w ∈ N.carrier ∧
        ∀ z, z ∈ C → METRIC_1.dist N w z ≤ᵉ r) → isBoundedSubset N C) := by
  constructor
  · rintro hCne ⟨r, hr, hpos, hbd⟩
    rcases XBOOLE_0.th7 hCne with ⟨w, hwC⟩
    exact ⟨r, w, hr, hpos, hwC, fun z hz => hbd w z hwC hz⟩
  · rintro hsym htri ⟨r, w, hr, hpos, hwN, hbd⟩
    refine ⟨XCMPLX_1.two *ᶜ r, XREAL_0.mul_isReal two_isReal hr, XREAL_1.th129 two_isReal hr zero_lt_two hpos,
      fun x y hx hy => ?_⟩
    have hxN := hCN x hx; have hyN := hCN y hy
    have ht := htri x w y (toEl hxN) (toEl hwN) (toEl hyN)
    rw [hsym x w (toEl hxN) (toEl hwN)] at ht
    have hsum := XREAL_1.th7 (dist_isReal hwN hxN) hr (dist_isReal hwN hyN) hr (hbd x hx) (hbd y hy)
    rw [← two_mul_r hr] at hsum
    exact le_trans_r (dist_isReal hxN hyN) (XREAL_0.add_isReal (dist_isReal hwN hxN) (dist_isReal hwN hyN))
      (XREAL_0.mul_isReal two_isReal hr) ht hsum

/-- Mizar TBSP_1:11: Reflexive N ∧ 0 < r → w ∈ Ball(w, r). -/
theorem th11 {N : METRIC_1.MetrStruct.{u}} (hNref : METRIC_1.isReflexive N)
    {w r : TarskiSet.{u}} (hw : w ∈ N.carrier) (hpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    w ∈ METRIC_1.Ball N w r :=
  (METRIC_1.th11 (toEl hw) (toEl hw)).mpr ⟨ne_empty_of_mem hw, by rw [dist_refl hNref hw]; exact hpos⟩

/-- Mizar TBSP_1:12: r ≤ 0 → Ball(t1, r) = ∅ (for symmetric triangle Reflexive N). -/
theorem th12 {N : METRIC_1.MetrStruct.{u}}
    (hNref : METRIC_1.isReflexive N) (hNsym : METRIC_1.isSymmetric N) (hNtri : METRIC_1.isTriangle N)
    {t1 r : TarskiSet.{u}} (ht1 : t1 ∈ N.carrier) (hr : XREAL_0.isReal r) (hr0 : r ≤ᵉ (∅ : TarskiSet.{u})) :
    METRIC_1.Ball N t1 r = (∅ : TarskiSet.{u}) := by
  apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
  have hxN : x ∈ N.carrier := METRIC_1.Ball_sub N t1 r x hx
  have hlt : METRIC_1.dist N t1 x <ᵉ r := ((METRIC_1.th11 (toEl ht1) (toEl hxN)).mp hx).2
  have hnn : (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist N t1 x := METRIC_1.th5 hNsym hNtri hNref (toEl ht1) (toEl hxN)
  have hlt0 := lt_of_lt_of_le_r (dist_isReal ht1 hxN) hr zero_isReal hlt hr0
  exact (lt_of_le_of_lt_r zero_isReal (dist_isReal ht1 hxN) zero_isReal hnn hlt0).2 rfl

/-- Registration 6: Ball(t1, r) is bounded in a symmetric triangle Reflexive MetrStruct. -/
theorem Ball_isBounded {T : METRIC_1.MetrStruct.{u}}
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {t1 r : TarskiSet.{u}} (ht1 : t1 ∈ T.carrier) (hr : XREAL_0.isReal r) :
    isBoundedSubset T (METRIC_1.Ball T t1 r) := by
  by_cases hpos : (∅ : TarskiSet.{u}) <ᵉ r
  · exact (th10 (METRIC_1.Ball_sub T t1 r)).2 hTsym hTtri
      ⟨r, t1, hr, hpos, ht1, fun z hz => (((METRIC_1.th11 (toEl ht1) (toEl (METRIC_1.Ball_sub T t1 r z hz))).mp hz).2).1⟩
  · have hle : r ≤ᵉ (∅ : TarskiSet.{u}) := Classical.byContradiction fun hn => hpos ((real_not_le_iff_lt hr zero_isReal).mp hn)
    rw [th12 hTref hTsym hTtri ht1 hr hle]; exact empty_isBounded T

/-- Mizar TBSP_1:13: P bounded ∧ Q bounded → P ∪ Q bounded (in symmetric triangle Reflexive T). -/
theorem th13 {T : METRIC_1.MetrStruct.{u}}
    (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {P Q : TarskiSet.{u}} (hPT : P ⊆ T.carrier) (hQT : Q ⊆ T.carrier)
    (hPb : isBoundedSubset T P) (hQb : isBoundedSubset T Q) :
    isBoundedSubset T (P ∪ Q) := by
  by_cases hP0 : P = (∅ : TarskiSet.{u})
  · have : (∅ : TarskiSet.{u}) ∪ Q = Q := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
      exact ⟨fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id, Or.inr⟩
    rw [hP0, this]; exact hQb
  · by_cases hQ0 : Q = (∅ : TarskiSet.{u})
    · have : P ∪ (∅ : TarskiSet.{u}) = P := by
        apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
        exact ⟨fun h => h.elim id (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)), Or.inl⟩
      rw [hQ0, this]; exact hPb
    · rcases hPb with ⟨r1, hr1, hr1_pos, hbd1⟩
      rcases hQb with ⟨r2, hr2, hr2_pos, hbd2⟩
      rcases XBOOLE_0.th7 hP0 with ⟨p0, hp0⟩
      rcases XBOOLE_0.th7 hQ0 with ⟨q0, hq0⟩
      have hp0T := hPT p0 hp0; have hq0T := hQT q0 hq0
      let d := METRIC_1.dist T p0 q0
      have hd_r := dist_isReal hp0T hq0T
      let R := r1 +ᶜ r2 +ᶜ d
      have hR_r : XREAL_0.isReal R := XREAL_0.add_isReal (XREAL_0.add_isReal hr1 hr2) hd_r
      -- Make sure R > 0 (since d ≥ 0? Wait: we didn't assume Reflexive, so use R' = r1 + r2 + (|d|? No, take max or assume d ≥ 0 or r1 + r2 + max(d, 0)))
      -- Actually, even without Reflexive, dist(p0, p0) might not be 0, wait: let's take R0 = if 0 ≤ d then r1 + r2 + d else r1 + r2
      -- Even cleaner: for x ∈ P, y ∈ Q: dist(x, y) ≤ dist(x, p0) + dist(p0, q0) + dist(q0, y) ≤ r1 + d + r2!
      -- And if R = max(r1 + r2, r1 + r2 + d), then R ≥ r1 + r2 > 0, R ≥ r1, R ≥ r2, R ≥ r1 + r2 + d!
      classical
      let M := if (∅ : TarskiSet.{u}) ≤ᵉ d then r1 +ᶜ r2 +ᶜ d else r1 +ᶜ r2
      have hM_r : XREAL_0.isReal M := by dsimp only [M]; split; exact hR_r; exact XREAL_0.add_isReal hr1 hr2
      have hr12_pos : (∅ : TarskiSet.{u}) <ᵉ r1 +ᶜ r2 :=
        XREAL_1.th34 hr1 hr2 hr1_pos.1 hr2_pos
      have hM_ge_r12 : r1 +ᶜ r2 ≤ᵉ M := by
        dsimp only [M]; split
        · rename_i hnn
          have h := XREAL_1.th7 (XREAL_0.add_isReal hr1 hr2) (XREAL_0.add_isReal hr1 hr2) zero_isReal hd_r
            (XXREAL_0.le_refl (rE (XREAL_0.add_isReal hr1 hr2))) hnn
          rwa [add_zero_r (XREAL_0.add_isReal hr1 hr2)] at h
        · exact XXREAL_0.le_refl (rE (XREAL_0.add_isReal hr1 hr2))
      have hM_ge_R : r1 +ᶜ r2 +ᶜ d ≤ᵉ M := by
        dsimp only [M]; split
        · exact XXREAL_0.le_refl (rE hR_r)
        · rename_i hneg
          have hd0 : d ≤ᵉ (∅ : TarskiSet.{u}) := ((real_not_le_iff_lt zero_isReal hd_r).mp hneg).1
          have h := XREAL_1.th7 (XREAL_0.add_isReal hr1 hr2) (XREAL_0.add_isReal hr1 hr2) hd_r zero_isReal
            (XXREAL_0.le_refl (rE (XREAL_0.add_isReal hr1 hr2))) hd0
          rwa [add_zero_r (XREAL_0.add_isReal hr1 hr2)] at h
      have hM_pos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal (XREAL_0.add_isReal hr1 hr2) hM_r hr12_pos hM_ge_r12
      have hr1_le_M : r1 ≤ᵉ M := le_trans_r hr1 (XREAL_0.add_isReal hr1 hr2) hM_r
        (by have h := XREAL_1.th7 hr1 hr1 zero_isReal hr2 (XXREAL_0.le_refl (rE hr1)) hr2_pos.1; rwa [add_zero_r hr1] at h) hM_ge_r12
      have hr2_le_M : r2 ≤ᵉ M := le_trans_r hr2 (XREAL_0.add_isReal hr1 hr2) hM_r
        (by have h := XREAL_1.th7 zero_isReal hr1 hr2 hr2 hr1_pos.1 (XXREAL_0.le_refl (rE hr2)); rwa [zero_add_r hr2] at h) hM_ge_r12
      refine ⟨M, hM_r, hM_pos, fun x y hx hy => ?_⟩
      rcases (XBOOLE_0.def3 P Q x).mp hx with hxP | hxQ <;>
      rcases (XBOOLE_0.def3 P Q y).mp hy with hyP | hyQ
      · exact le_trans_r (dist_isReal (hPT x hxP) (hPT y hyP)) hr1 hM_r (hbd1 x y hxP hyP) hr1_le_M
      · have hxT := hPT x hxP; have hyT := hQT y hyQ
        have ht1 := hTtri x p0 y (toEl hxT) (toEl hp0T) (toEl hyT)
        have ht2 := hTtri p0 q0 y (toEl hp0T) (toEl hq0T) (toEl hyT)
        have h1 := hbd1 x p0 hxP hp0
        have h2 := hbd2 q0 y hq0 hyQ
        have h3 := XREAL_1.th7 (dist_isReal hxT hp0T) hr1 (dist_isReal hp0T hyT) (XREAL_0.add_isReal hd_r hr2) h1
          (le_trans_r (dist_isReal hp0T hyT) (XREAL_0.add_isReal hd_r (dist_isReal hq0T hyT)) (XREAL_0.add_isReal hd_r hr2) ht2
            (XREAL_1.th7 hd_r hd_r (dist_isReal hq0T hyT) hr2 (XXREAL_0.le_refl (rE hd_r)) h2))
        have heq : r1 +ᶜ (d +ᶜ r2) = r1 +ᶜ r2 +ᶜ d := by
          rw [XCMPLX_0.add_comm (rC hd_r) (rC hr2), ← XCMPLX_1.th1 (rC hr1) (rC hr2) (rC hd_r)]
        rw [heq] at h3
        exact le_trans_r (dist_isReal hxT hyT) hR_r hM_r
          (le_trans_r (dist_isReal hxT hyT) (XREAL_0.add_isReal (dist_isReal hxT hp0T) (dist_isReal hp0T hyT)) hR_r ht1 h3) hM_ge_R
      · have hxT := hQT x hxQ; have hyT := hPT y hyP
        rw [dist_symm hTsym hxT hyT]
        have ht1 := hTtri y p0 x (toEl hyT) (toEl hp0T) (toEl hxT)
        have ht2 := hTtri p0 q0 x (toEl hp0T) (toEl hq0T) (toEl hxT)
        have h1 := hbd1 y p0 hyP hp0
        have h2 := hbd2 q0 x hq0 hxQ
        have h3 := XREAL_1.th7 (dist_isReal hyT hp0T) hr1 (dist_isReal hp0T hxT) (XREAL_0.add_isReal hd_r hr2) h1
          (le_trans_r (dist_isReal hp0T hxT) (XREAL_0.add_isReal hd_r (dist_isReal hq0T hxT)) (XREAL_0.add_isReal hd_r hr2) ht2
            (XREAL_1.th7 hd_r hd_r (dist_isReal hq0T hxT) hr2 (XXREAL_0.le_refl (rE hd_r)) h2))
        have heq : r1 +ᶜ (d +ᶜ r2) = r1 +ᶜ r2 +ᶜ d := by
          rw [XCMPLX_0.add_comm (rC hd_r) (rC hr2), ← XCMPLX_1.th1 (rC hr1) (rC hr2) (rC hd_r)]
        rw [heq] at h3
        exact le_trans_r (dist_isReal hyT hxT) hR_r hM_r
          (le_trans_r (dist_isReal hyT hxT) (XREAL_0.add_isReal (dist_isReal hyT hp0T) (dist_isReal hp0T hxT)) hR_r ht1 h3) hM_ge_R
      · exact le_trans_r (dist_isReal (hQT x hxQ) (hQT y hyQ)) hr2 hM_r (hbd2 x y hxQ hyQ) hr2_le_M

/-- Mizar TBSP_1:14: C bounded ∧ D ⊆ C → D bounded. -/
theorem th14 {N : METRIC_1.MetrStruct.{u}} {C D : TarskiSet.{u}}
    (hCb : isBoundedSubset N C) (hDC : D ⊆ C) : isBoundedSubset N D := by
  rcases hCb with ⟨r, hr, hpos, hbd⟩
  exact ⟨r, hr, hpos, fun x y hx hy => hbd x y (hDC x hx) (hDC y hy)⟩

/-- Mizar TBSP_1:15: {t1} is bounded (in Reflexive T). -/
theorem th15 {T : METRIC_1.MetrStruct.{u}} (hTref : METRIC_1.isReflexive T)
    {t1 : TarskiSet.{u}} (ht1 : t1 ∈ T.carrier) : isBoundedSubset T (TARSKI.singleton t1) := by
  refine ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun x y hx hy => ?_⟩
  rw [(TARSKI.def1 t1 x).mp hx, (TARSKI.def1 t1 y).mp hy, dist_refl hTref ht1]
  exact XREAL_0.lm8

/-- Mizar TBSP_1:16 & Registration 7: finite subset of symmetric triangle Reflexive T is bounded. -/
theorem th16 {T : METRIC_1.MetrStruct.{u}}
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {P : TarskiSet.{u}} (hPT : P ⊆ T.carrier) (hPfin : FINSET_1.isFinite P) :
    isBoundedSubset T P := by
  refine FINSET_1.sch_Finite (A := P) (fun Q => Q ⊆ T.carrier → isBoundedSubset T Q)
    hPfin (fun _ => empty_isBounded T) ?_ hPT
  intro x B _ _ ih hSub
  have hxT : x ∈ T.carrier := hSub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
  have hBT : B ⊆ T.carrier := fun y hy => hSub y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
  exact th13 hTsym hTtri hBT (fun y hy => (TARSKI.def1 x y).mp hy ▸ hxT) (ih hBT) (th15 hTref hxT)

/-- Registration 8: finite non-empty subset exists in non-empty T. -/
theorem finite_nonempty_subset_exists {T : METRIC_1.MetrStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ P, P ⊆ T.carrier ∧ FINSET_1.isFinite P ∧ P ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hTne with ⟨x, hx⟩
  exact ⟨TARSKI.singleton x, fun y hy => (TARSKI.def1 x y).mp hy ▸ hx,
         FINSET_1.singleton_isFinite x, ne_empty_of_mem ((TARSKI.def1 x x).mpr rfl)⟩

/-- Mizar TBSP_1:17: finite union of bounded subsets is bounded. -/
theorem th17 {T : METRIC_1.MetrStruct.{u}}
    (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {Y : TarskiSet.{u}} (hYfam : SETFAM_1.isSubsetFamily Y T.carrier)
    (hYfin : FINSET_1.isFinite Y) (hYbd : ∀ P, P ∈ Y → isBoundedSubset T P) :
    isBoundedSubset T (TARSKI.union Y) := by
  refine FINSET_1.sch_Finite (A := Y)
    (fun Z => SETFAM_1.isSubsetFamily Z T.carrier → (∀ P, P ∈ Z → isBoundedSubset T P) → isBoundedSubset T (TARSKI.union Z))
    hYfin (fun _ _ => by rw [ZFMISC_1.th2]; exact empty_isBounded T) ?_ hYfam hYbd
  intro P Z _ _ ih hZfam hZbd
  have hPU : TARSKI.union (Z ∪ TARSKI.singleton P) = TARSKI.union Z ∪ P := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4, XBOOLE_0.def3, TARSKI.def4]
    constructor
    · rintro ⟨Q, hxQ, hQ⟩
      rcases (XBOOLE_0.def3 _ _ Q).mp hQ with h1 | h2
      · exact Or.inl ⟨Q, hxQ, h1⟩
      · exact Or.inr ((TARSKI.def1 P Q).mp h2 ▸ hxQ)
    · rintro (⟨Q, hxQ, hQZ⟩ | hxP)
      · exact ⟨Q, hxQ, (XBOOLE_0.def3 _ _ Q).mpr (Or.inl hQZ)⟩
      · exact ⟨P, hxP, (XBOOLE_0.def3 _ _ P).mpr (Or.inr ((TARSKI.def1 P P).mpr rfl))⟩
  rw [hPU]
  have hZfam0 : SETFAM_1.isSubsetFamily Z T.carrier := fun Q hQ => hZfam Q ((XBOOLE_0.def3 _ _ Q).mpr (Or.inl hQ))
  have hZbd0 : ∀ Q, Q ∈ Z → isBoundedSubset T Q := fun Q hQ => hZbd Q ((XBOOLE_0.def3 _ _ Q).mpr (Or.inl hQ))
  have hUZsub : TARSKI.union Z ⊆ T.carrier := fun x hx => by
    rcases (TARSKI.def4 Z x).mp hx with ⟨Q, hxQ, hQZ⟩
    exact (ZFMISC_1.def1 _ Q).mp (hZfam0 Q hQZ) x hxQ
  have hPsub : P ⊆ T.carrier := (ZFMISC_1.def1 _ P).mp (hZfam P ((XBOOLE_0.def3 _ _ P).mpr (Or.inr ((TARSKI.def1 P P).mpr rfl))))
  exact th13 hTsym hTtri hUZsub hPsub (ih hZfam0 hZbd0) (hZbd P ((XBOOLE_0.def3 _ _ P).mpr (Or.inr ((TARSKI.def1 P P).mpr rfl))))

/-- Mizar TBSP_1:18 & Registration 9: N is bounded ↔ [#]N is bounded. -/
theorem th18 (N : METRIC_1.MetrStruct.{u}) :
    isBoundedSpace N ↔ isBoundedSubset N N.carrier := Iff.rfl

/-- Mizar TBSP_1:19: totally_bounded → bounded (in symmetric triangle Reflexive T). -/
theorem th19 {T : METRIC_1.MetrStruct.{u}}
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    (hTB : isTotallyBounded T) : isBoundedSpace T := by
  rcases hTB FUNCT_3.one one_isReal zero_lt_one with ⟨G, hGfam, hGfin, hGeq, hGball⟩
  rw [th18, hGeq]
  refine th17 hTsym hTtri hGfam hGfin (fun P hP => ?_)
  rcases hGball P hP with ⟨w, hw, rfl⟩
  exact Ball_isBounded hTref hTsym hTtri hw one_isReal

-- ============================================================================
-- Section 4: Diameter of Bounded Subsets (Def8, Th20 - Th26)
-- ============================================================================

/-- Set of pairwise distances { dist(x, y) | x, y ∈ C } ⊆ REAL. -/
noncomputable def distSet (N : METRIC_1.MetrStruct.{u}) (C : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep NUMBERS.REAL (fun d => ∃ x y, x ∈ C ∧ y ∈ C ∧ d = METRIC_1.dist N x y)

/-- Mizar TBSP_1:def 8: diameter C = sup { dist(x, y) | x, y ∈ C } if C ≠ ∅ else 0. -/
noncomputable def diameter (N : METRIC_1.MetrStruct.{u}) (C : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if C = (∅ : TarskiSet.{u}) then (∅ : TarskiSet.{u}) else XXREAL_2.sup (distSet N C)

theorem diameter_empty (N : METRIC_1.MetrStruct.{u}) : diameter N (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold diameter; rw [ite_eq_left rfl]

theorem diameter_spec {N : METRIC_1.MetrStruct.{u}} (hNref : METRIC_1.isReflexive N)
    {C : TarskiSet.{u}} (hCN : C ⊆ N.carrier) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hCbd : isBoundedSubset N C) :
    XREAL_0.isReal (diameter N C) ∧
    (∀ x y, x ∈ C → y ∈ C → METRIC_1.dist N x y ≤ᵉ diameter N C) ∧
    (∀ s, XREAL_0.isReal s → (∀ x y, x ∈ C → y ∈ C → METRIC_1.dist N x y ≤ᵉ s) → diameter N C ≤ᵉ s) := by
  rcases hCbd with ⟨r, hr, _, hbd⟩
  rcases XBOOLE_0.th7 hCne with ⟨x0, hx0⟩
  have hDS_sub : distSet N C ⊆ NUMBERS.REAL := fun d hd => ((AXIOMS.sep_iff _ _ d).mp hd).1
  have hDS_ext : MEMBERED.isExtRealMembered (distSet N C) := fun d hd => rE (hDS_sub d hd)
  have hDS_ne : distSet N C ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem ((AXIOMS.sep_iff _ _ _).mpr ⟨dist_isReal (hCN x0 hx0) (hCN x0 hx0), x0, x0, hx0, hx0, rfl⟩)
  have h0_mem : (∅ : TarskiSet.{u}) ∈ distSet N C :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨zero_isReal, x0, x0, hx0, hx0, (hNref x0 (toEl (hCN x0 hx0))).symm⟩
  have hsup_ub : ∀ d, d ∈ distSet N C → d ≤ᵉ XXREAL_2.sup (distSet N C) :=
    fun d hd => XXREAL_2.th4 hDS_ext hd
  have hsup_lub : ∀ s, XXREAL_0.isExtReal s → (∀ d, d ∈ distSet N C → d ≤ᵉ s) → XXREAL_2.sup (distSet N C) ≤ᵉ s :=
    fun s hs hub => (XXREAL_2.def3_spec hDS_ext).2 s ⟨hs, hub⟩
  have hsup_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ XXREAL_2.sup (distSet N C) := hsup_ub ∅ h0_mem
  have hsup_le_r : XXREAL_2.sup (distSet N C) ≤ᵉ r := hsup_lub r (rE hr) (fun d hd => by
    rcases ((AXIOMS.sep_iff _ _ d).mp hd).2 with ⟨x, y, hx, hy, rfl⟩; exact hbd x y hx hy)
  have hsup_ext : XXREAL_0.isExtReal (XXREAL_2.sup (distSet N C)) := XXREAL_2.sup_isExtReal (distSet N C)
  have hsup_real : XREAL_0.isReal (XXREAL_2.sup (distSet N C)) := by
    rcases XXREAL_0.th10 zero_isReal hsup_ext hsup_ge0 with hR | hinf
    · exact hR
    · rw [hinf] at hsup_le_r
      exact False.elim (XXREAL_0.th8 (XXREAL_0.th4 hsup_le_r ▸ hr))
  have hdeq : diameter N C = XXREAL_2.sup (distSet N C) := by unfold diameter; rw [ite_eq_right hCne]
  rw [hdeq]
  refine ⟨hsup_real, fun x y hx hy => hsup_ub _ ((AXIOMS.sep_iff _ _ _).mpr ⟨dist_isReal (hCN x hx) (hCN y hy), x, y, hx, hy, rfl⟩),
    fun s hs hle => hsup_lub s (rE hs) (fun d hd => by
      rcases ((AXIOMS.sep_iff _ _ d).mp hd).2 with ⟨x, y, hx, hy, rfl⟩; exact hle x y hx hy)⟩

/-- Mizar TBSP_1:20: diameter {x} = 0. -/
theorem th20 {T : METRIC_1.MetrStruct.{u}} (hTref : METRIC_1.isReflexive T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    diameter T (TARSKI.singleton x) = (∅ : TarskiSet.{u}) := by
  have hsub : TARSKI.singleton x ⊆ T.carrier := fun y hy => (TARSKI.def1 x y).mp hy ▸ hx
  have hne : TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem ((TARSKI.def1 x x).mpr rfl)
  have hsp := diameter_spec hTref hsub hne (th15 hTref hx)
  have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ diameter T (TARSKI.singleton x) := by
    have h := hsp.2.1 x x ((TARSKI.def1 x x).mpr rfl) ((TARSKI.def1 x x).mpr rfl)
    rwa [dist_refl hTref hx] at h
  have hle0 : diameter T (TARSKI.singleton x) ≤ᵉ (∅ : TarskiSet.{u}) :=
    hsp.2.2 ∅ zero_isReal (fun a b ha hb => by
      rw [(TARSKI.def1 x a).mp ha, (TARSKI.def1 x b).mp hb, dist_refl hTref hx]
      exact XXREAL_0.le_refl (rE zero_isReal))
  exact XXREAL_0.th1 (rE hsp.1) (rE zero_isReal) hle0 hge0

/-- Mizar TBSP_1:21: S bounded → 0 ≤ diameter S. -/
theorem th21 {R : METRIC_1.MetrStruct.{u}} (hRref : METRIC_1.isReflexive R)
    {S : TarskiSet.{u}} (hSR : S ⊆ R.carrier) (hSbd : isBoundedSubset R S) :
    (∅ : TarskiSet.{u}) ≤ᵉ diameter R S := by
  by_cases hS0 : S = (∅ : TarskiSet.{u})
  · rw [hS0, diameter_empty]; exact XXREAL_0.le_refl (rE zero_isReal)
  · rcases XBOOLE_0.th7 hS0 with ⟨x, hx⟩
    have h := (diameter_spec hRref hSR hS0 hSbd).2.1 x x hx hx
    rwa [dist_refl hRref (hSR x hx)] at h

/-- Mizar TBSP_1:22: A ≠ ∅ ∧ A bounded ∧ diameter A = 0 → ∃ g ∈ M, A = {g} (in MetrSpace M). -/
theorem th22 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {A : TarskiSet.{u}} (hAM : A ⊆ M.carrier) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hAbd : isBoundedSubset M A) (hd0 : diameter M A = (∅ : TarskiSet.{u})) :
    ∃ g, g ∈ M.carrier ∧ A = TARSKI.singleton g := by
  rcases XBOOLE_0.th7 hAne with ⟨g, hgA⟩
  refine ⟨g, hAM g hgA, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def1]
  constructor
  · intro hxA
    have hle : METRIC_1.dist M g x ≤ᵉ (∅ : TarskiSet.{u}) :=
      hd0 ▸ (diameter_spec hM.1 hAM hAne hAbd).2.1 g x hgA hxA
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist M g x :=
      METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 (toEl (hAM g hgA)) (toEl (hAM x hxA))
    have hdist0 : METRIC_1.dist M g x = (∅ : TarskiSet.{u}) :=
      XXREAL_0.th1 (rE (dist_isReal (hAM g hgA) (hAM x hxA))) (rE zero_isReal) hle hge
    exact (hM.2.1 g x (toEl (hAM g hgA)) (toEl (hAM x hxA)) hdist0).symm
  · intro h; rw [h]; exact hgA

/-- Mizar TBSP_1:23: 0 < r → diameter Ball(t1, r) ≤ 2 * r. -/
theorem th23 {T : METRIC_1.MetrStruct.{u}}
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {t1 r : TarskiSet.{u}} (ht1 : t1 ∈ T.carrier) (hr : XREAL_0.isReal r) (hpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    diameter T (METRIC_1.Ball T t1 r) ≤ᵉ XCMPLX_1.two *ᶜ r := by
  have hBne : METRIC_1.Ball T t1 r ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (th11 hTref ht1 hpos)
  have hsp := diameter_spec hTref (METRIC_1.Ball_sub T t1 r) hBne (Ball_isBounded hTref hTsym hTtri ht1 hr)
  refine hsp.2.2 (XCMPLX_1.two *ᶜ r) (XREAL_0.mul_isReal two_isReal hr) (fun x y hx hy => ?_)
  have hxT := METRIC_1.Ball_sub T t1 r x hx
  have hyT := METRIC_1.Ball_sub T t1 r y hy
  have h1 := ((METRIC_1.th11 (toEl ht1) (toEl hxT)).mp hx).2.1
  have h2 := ((METRIC_1.th11 (toEl ht1) (toEl hyT)).mp hy).2.1
  have ht := hTtri x t1 y (toEl hxT) (toEl ht1) (toEl hyT)
  rw [hTsym x t1 (toEl hxT) (toEl ht1)] at ht
  have hsum := XREAL_1.th7 (dist_isReal ht1 hxT) hr (dist_isReal ht1 hyT) hr h1 h2
  rw [← two_mul_r hr] at hsum
  exact le_trans_r (dist_isReal hxT hyT) (XREAL_0.add_isReal (dist_isReal ht1 hxT) (dist_isReal ht1 hyT))
    (XREAL_0.mul_isReal two_isReal hr) ht hsum

/-- Mizar TBSP_1:24: S bounded ∧ V ⊆ S → diameter V ≤ diameter S. -/
theorem th24 {R : METRIC_1.MetrStruct.{u}} (hRref : METRIC_1.isReflexive R)
    {S V : TarskiSet.{u}} (hSR : S ⊆ R.carrier) (hSbd : isBoundedSubset R S) (hVS : V ⊆ S) :
    diameter R V ≤ᵉ diameter R S := by
  by_cases hV0 : V = (∅ : TarskiSet.{u})
  · rw [hV0, diameter_empty]; exact th21 hRref hSR hSbd
  · have hSne : S ≠ (∅ : TarskiSet.{u}) := by
      rcases XBOOLE_0.th7 hV0 with ⟨v, hv⟩; exact ne_empty_of_mem (hVS v hv)
    have hspS := diameter_spec hRref hSR hSne hSbd
    have hspV := diameter_spec hRref (fun x hx => hSR x (hVS x hx)) hV0 (th14 hSbd hVS)
    exact hspV.2.2 _ hspS.1 (fun x y hx hy => hspS.2.1 x y (hVS x hx) (hVS y hy))

/-- Mizar TBSP_1:25: P bounded ∧ Q bounded ∧ P ∩ Q ≠ ∅ → diameter(P ∪ Q) ≤ diameter P + diameter Q. -/
theorem th25 {T : METRIC_1.MetrStruct.{u}}
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {P Q : TarskiSet.{u}} (hPT : P ⊆ T.carrier) (hQT : Q ⊆ T.carrier)
    (hPb : isBoundedSubset T P) (hQb : isBoundedSubset T Q)
    (hmeet : P ∩ Q ≠ (∅ : TarskiSet.{u})) :
    diameter T (P ∪ Q) ≤ᵉ diameter T P +ᶜ diameter T Q := by
  rcases XBOOLE_0.th7 hmeet with ⟨z, hz⟩
  rcases (XBOOLE_0.def4 P Q z).mp hz with ⟨hzP, hzQ⟩
  have hPne : P ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hzP
  have hQne : Q ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hzQ
  have hPQne : P ∪ Q ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem ((XBOOLE_0.def3 P Q z).mpr (Or.inl hzP))
  have hPQsub : P ∪ Q ⊆ T.carrier := fun x hx =>
    (XBOOLE_0.def3 P Q x).mp hx |>.elim (hPT x) (hQT x)
  have hspP := diameter_spec hTref hPT hPne hPb
  have hspQ := diameter_spec hTref hQT hQne hQb
  have hspPQ := diameter_spec hTref hPQsub hPQne (th13 hTsym hTtri hPT hQT hPb hQb)
  have hdP_nn := th21 hTref hPT hPb
  have hdQ_nn := th21 hTref hQT hQb
  refine hspPQ.2.2 _ (XREAL_0.add_isReal hspP.1 hspQ.1) (fun x y hx hy => ?_)
  rcases (XBOOLE_0.def3 P Q x).mp hx with hxP | hxQ <;>
  rcases (XBOOLE_0.def3 P Q y).mp hy with hyP | hyQ
  · have h1 := hspP.2.1 x y hxP hyP
    have h2 := XREAL_1.th7 hspP.1 hspP.1 zero_isReal hspQ.1 (XXREAL_0.le_refl (rE hspP.1)) hdQ_nn
    rw [add_zero_r hspP.1] at h2
    exact le_trans_r (dist_isReal (hPT x hxP) (hPT y hyP)) hspP.1 (XREAL_0.add_isReal hspP.1 hspQ.1) h1 h2
  · have ht := hTtri x z y (toEl (hPT x hxP)) (toEl (hPT z hzP)) (toEl (hQT y hyQ))
    have hsum := XREAL_1.th7 (dist_isReal (hPT x hxP) (hPT z hzP)) hspP.1
      (dist_isReal (hQT z hzQ) (hQT y hyQ)) hspQ.1 (hspP.2.1 x z hxP hzP) (hspQ.2.1 z y hzQ hyQ)
    exact le_trans_r (dist_isReal (hPT x hxP) (hQT y hyQ))
      (XREAL_0.add_isReal (dist_isReal (hPT x hxP) (hPT z hzP)) (dist_isReal (hQT z hzQ) (hQT y hyQ)))
      (XREAL_0.add_isReal hspP.1 hspQ.1) ht hsum
  · have ht := hTtri x z y (toEl (hQT x hxQ)) (toEl (hQT z hzQ)) (toEl (hPT y hyP))
    have hsum := XREAL_1.th7 (dist_isReal (hQT x hxQ) (hQT z hzQ)) hspQ.1
      (dist_isReal (hPT z hzP) (hPT y hyP)) hspP.1 (hspQ.2.1 x z hxQ hzQ) (hspP.2.1 z y hzP hyP)
    rw [XCMPLX_0.add_comm (rC hspQ.1) (rC hspP.1)] at hsum
    exact le_trans_r (dist_isReal (hQT x hxQ) (hPT y hyP))
      (XREAL_0.add_isReal (dist_isReal (hQT x hxQ) (hQT z hzQ)) (dist_isReal (hPT z hzP) (hPT y hyP)))
      (XREAL_0.add_isReal hspP.1 hspQ.1) ht hsum
  · have h1 := hspQ.2.1 x y hxQ hyQ
    have h2 := XREAL_1.th7 zero_isReal hspP.1 hspQ.1 hspQ.1 hdP_nn (XXREAL_0.le_refl (rE hspQ.1))
    rw [zero_add_r hspQ.1] at h2
    exact le_trans_r (dist_isReal (hQT x hxQ) (hQT y hyQ)) hspQ.1 (XREAL_0.add_isReal hspP.1 hspQ.1) h1 h2

/-- Mizar TBSP_1:26: S is Cauchy → rng S is bounded (in symmetric triangle Reflexive T). -/
theorem th26 {T : METRIC_1.MetrStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTref : METRIC_1.isReflexive T) (hTsym : METRIC_1.isSymmetric T) (hTtri : METRIC_1.isTriangle T)
    {S : TarskiSet.{u}} (hSfn : FUNCT_2.isFunctionOf S NUMBERS.NAT T.carrier)
    (hCauchy : isCauchy T S) : isBoundedSubset T (RELAT_1.rng S) := by
  rcases hCauchy FUNCT_3.one one_isReal zero_lt_one with ⟨p, hp, hpm⟩
  rcases exists_natEmb hp with ⟨k0, rfl⟩
  -- Split rng S into finite prefix { S(0), ..., S(k0) } and tail contained in Ball(S(k0), 1)
  have hpref : ∀ k : Nat, isBoundedSubset T (AXIOMS.sep T.carrier (fun y => ∃ j : Nat, j ≤ k ∧ y = FUNCT_1.apply S (natEmb.{u} j))) := by
    intro k; induction k with
    | zero =>
      have h0T : FUNCT_1.apply S (natEmb.{u} 0) ∈ T.carrier := (th4 hTne hSfn.1.1).mp hSfn |>.2 _ (natEmb_isNatural 0)
      have heq : AXIOMS.sep T.carrier (fun y => ∃ j : Nat, j ≤ 0 ∧ y = FUNCT_1.apply S (natEmb.{u} j)) =
                 TARSKI.singleton (FUNCT_1.apply S (natEmb.{u} 0)) := by
        apply TARSKI.extensionality; intro y
        rw [AXIOMS.sep_iff, TARSKI.def1]
        exact ⟨fun ⟨_, j, hj, hy⟩ => by rw [Nat.le_zero.mp hj] at hy; exact hy,
               fun hy => ⟨hy ▸ h0T, 0, Nat.le_refl 0, hy⟩⟩
      rw [heq]; exact th15 hTref h0T
    | succ k ih =>
      have hskT : FUNCT_1.apply S (natEmb.{u} (k + 1)) ∈ T.carrier :=
        (th4 hTne hSfn.1.1).mp hSfn |>.2 _ (natEmb_isNatural (k + 1))
      have heq : AXIOMS.sep T.carrier (fun y => ∃ j : Nat, j ≤ k + 1 ∧ y = FUNCT_1.apply S (natEmb.{u} j)) =
                 AXIOMS.sep T.carrier (fun y => ∃ j : Nat, j ≤ k ∧ y = FUNCT_1.apply S (natEmb.{u} j)) ∪
                 TARSKI.singleton (FUNCT_1.apply S (natEmb.{u} (k + 1))) := by
        apply TARSKI.extensionality; intro y
        rw [AXIOMS.sep_iff, XBOOLE_0.def3, AXIOMS.sep_iff, TARSKI.def1]
        constructor
        · rintro ⟨hyT, j, hj, rfl⟩
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hyT, j, Nat.le_of_lt_succ hlt, rfl⟩
        · rintro (⟨hyT, j, hj, rfl⟩ | rfl)
          · exact ⟨hyT, j, Nat.le_succ_of_le hj, rfl⟩
          · exact ⟨hskT, k + 1, Nat.le_refl _, rfl⟩
      rw [heq]
      exact th13 hTsym hTtri (fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1)
        (fun y hy => (TARSKI.def1 _ y).mp hy ▸ hskT) ih (th15 hTref hskT)
  have hSk0T : FUNCT_1.apply S (natEmb.{u} k0) ∈ T.carrier := (th4 hTne hSfn.1.1).mp hSfn |>.2 _ hp
  have hsub : RELAT_1.rng S ⊆
      AXIOMS.sep T.carrier (fun y => ∃ j : Nat, j ≤ k0 ∧ y = FUNCT_1.apply S (natEmb.{u} j)) ∪
      METRIC_1.Ball T (FUNCT_1.apply S (natEmb.{u} k0)) FUNCT_3.one := by
    intro y hy
    rcases (FUNCT_1.def3 hSfn.1.1.2).mp hy with ⟨n, hnd, rfl⟩
    rw [hSfn.2.1 hTne] at hnd
    rcases exists_natEmb hnd with ⟨j, rfl⟩
    have hSjT : FUNCT_1.apply S (natEmb.{u} j) ∈ T.carrier := (th4 hTne hSfn.1.1).mp hSfn |>.2 _ hnd
    by_cases hjk : j ≤ k0
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((AXIOMS.sep_iff _ _ _).mpr ⟨hSjT, j, hjk, rfl⟩))
    · have hkj : k0 ≤ j := Nat.le_of_lt (Nat.lt_of_not_le hjk)
      have hdist := hpm (natEmb k0) (natEmb j) hp hnd (XXREAL_0.le_refl (rE (natEmb_isReal k0))) (natEmb_le_iff.mp hkj)
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((METRIC_1.th11 (toEl hSk0T) (toEl hSjT)).mpr ⟨hTne, hdist⟩))
  exact th14 (th13 hTsym hTtri (fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1)
    (METRIC_1.Ball_sub T _ _) (hpref k0) (Ball_isBounded hTref hTsym hTtri hSk0T one_isReal)) hsub

end TBSP_1

end
