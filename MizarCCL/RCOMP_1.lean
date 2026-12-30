module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.VALUED_0
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4

/-!
# RCOMP_1 — Topological Properties of Subsets in Real Numbers

Translation of `vendor/mml/rcomp_1.miz` (23 theorems, 4 definitions, 4 redefinitions,
4 registrations, 0 schemes, 0 canceled).
-/

@[expose] public section

namespace RCOMP_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Internal helpers
-- ============================================================================

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ XREAL_0.add_isReal one_isReal one_isReal

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNatural, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem⟩

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h0 : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := rc zero_isReal
  have h1 := XCMPLX_0.def6 h0
  rw [XCMPLX_0.add_comm h0 (XCMPLX_0.neg_isComplex h0)] at h1
  have h2 := XCMPLX_1.th17 (XCMPLX_0.neg_isComplex h0) h0
  have h3 : (∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    have := XCMPLX_1.th27 h0 h0
    rw [XCMPLX_0.def8, XCMPLX_0.def6 h0] at this; exact this.symm
  exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex h0) h0 h0 (h1.trans h3.symm)

private theorem add_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x +ᶜ ∅ = x := by
  have h := XCMPLX_1.th17 (rc hx) (rc hx)
  have h0 : x -ᶜ x = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 (rc hx)
  rw [h0, XCMPLX_0.def8, neg_zero_c] at h
  exact h.symm

private theorem neg_neg_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : -ᶜ (-ᶜ x) = x := by
  have hnx := XCMPLX_0.neg_isComplex hx
  have h1 : (-ᶜ (-ᶜ x)) +ᶜ (-ᶜ x) = ∅ := by
    rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hnx) hnx]; exact XCMPLX_0.def6 hnx
  have h2 : x +ᶜ (-ᶜ x) = ∅ := XCMPLX_0.def6 hx
  exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex hnx) hx hnx (h1.trans h2.symm)

private theorem sub_add_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a := (XCMPLX_1.th27 (rc ha) (rc hb)).symm

private theorem add_sub_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a := (XCMPLX_1.th26 (rc ha) (rc hb)).symm

private theorem add_sub_left_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ a = b := by rw [XCMPLX_0.add_comm (rc ha) (rc hb)]; exact add_sub_c hb ha

private theorem sub_sub_swap {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a -ᶜ b) -ᶜ c = (a -ᶜ c) -ᶜ b := by
  rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
    ← XCMPLX_1.th1 (rc ha) (rc (XREAL_0.neg_isReal hb)) (rc (XREAL_0.neg_isReal hc)),
    XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal hb)) (rc (XREAL_0.neg_isReal hc)),
    XCMPLX_1.th1 (rc ha) (rc (XREAL_0.neg_isReal hc)) (rc (XREAL_0.neg_isReal hb))]

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (re ha) (re hb) (re hc) hab hbc

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (re ha) (re hb) hab hba

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm_r hb hc hbc.1 (h ▸ hab))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc, fun h => hab.2 (le_antisymm_r ha hb hab.1 (h ▸ hbc))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le_r ha hb hc hab hbc.1

private theorem lt_asymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h1 : a <ᵉ b) (h2 : b <ᵉ a) : False :=
  h1.2 (le_antisymm_r ha hb h1.1 h2.1)

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]
  exact lt_trans_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal one_isReal)
    zero_lt_one (XREAL_1.th29 one_isReal one_isReal zero_lt_one)

private theorem neg_lt_neg_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : a <ᵉ b) : (-ᶜ b) <ᵉ (-ᶜ a) :=
  ⟨(XREAL_1.th24 ha hb).mp h.1, fun heq => h.2 (by
    have := congrArg XCMPLX_0.neg heq
    rw [neg_neg_c (rc hb), neg_neg_c (rc ha)] at this; exact this.symm)⟩

private theorem cabs_lt_iff {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    COMPLEX1.cabs x <ᵉ y ↔ (-ᶜ y) <ᵉ x ∧ x <ᵉ y := by
  have hny : XREAL_0.isReal (-ᶜ y) := XREAL_0.neg_isReal hy
  have hax : XREAL_0.isReal (COMPLEX1.cabs x) := COMPLEX1.cabs_isReal x
  have hna : XREAL_0.isReal (-ᶜ COMPLEX1.cabs x) := XREAL_0.neg_isReal hax
  constructor
  · intro hlt
    have h4 := ABSVALUE.th4 hx
    have hny_lt : (-ᶜ y) <ᵉ (-ᶜ COMPLEX1.cabs x) := neg_lt_neg_r hax hy hlt
    exact ⟨lt_of_lt_of_le_r hny hna hx hny_lt h4.1, lt_of_le_of_lt_r hx hax hy h4.2 hlt⟩
  · rintro ⟨h1, h2⟩
    have hle : COMPLEX1.cabs x ≤ᵉ y := (ABSVALUE.th5 hx hy).mp ⟨h1.1, h2.1⟩
    refine ⟨hle, fun heq => ?_⟩
    rcases XXREAL_0.le_connected (re zero_isReal) (re hx) with h0 | h0
    · rw [COMPLEX1.th43 hx h0] at heq; exact h2.2 heq
    · have hnx : COMPLEX1.cabs x = -ᶜ x := COMPLEX1.th70 hx h0
      rw [hnx] at heq
      have hxe : x = -ᶜ y := by rw [← heq, neg_neg_c (rc hx)]
      exact h1.2 hxe.symm

private theorem NAT_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
    rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

private theorem seq_dom {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.dom s = NUMBERS.NAT :=
  hs.2.1 REAL_nonempty

private theorem realSeq_apply_isReal {s n : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    XREAL_0.isReal (FUNCT_1.apply s n) :=
  FUNCT_2.th5 hs REAL_nonempty hn

private theorem realSeq_apply_mem_rng {s n : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply s n ∈ RELAT_1.rng s :=
  (FUNCT_1.def3 hs.1.1.2).mpr ⟨n, (seq_dom hs).symm ▸ hn, rfl⟩

private theorem mkRealSeq {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ n, n ∈ NUMBERS.NAT → F n ∈ NUMBERS.REAL) :
    ∃ s, SEQ_1.isRealSequence s ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = F n :=
  FUNCT_2.sch_LambdaD NUMBERS.NAT NUMBERS.REAL NAT_nonempty REAL_nonempty F hF

private theorem constRealSeq {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ s, SEQ_1.isRealSequence s ∧ (∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = r) ∧
      COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = r := by
  obtain ⟨s, hs, happ⟩ := mkRealSeq (fun _ _ => hr)
  have hconst : FUNCT_1.isConstant s := fun x y hx hy => by
    rw [happ x ((seq_dom hs) ▸ hx), happ y ((seq_dom hs) ▸ hy)]
  obtain ⟨hc, hlim⟩ := SEQ_4.th25 hs hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, happ ∅ NUMBERS.zero_mem_NAT⟩)
  exact ⟨s, hs, happ, hc, hlim⟩

-- ============================================================================
-- Interval redefinitions (Def1, Def2, Def7, Def8)
-- ============================================================================

/-- `RCOMP_1:def 1` (redefinition): `[.g, s.] ⊆ REAL` when `g, s` are real. -/
theorem closedInt_subset_REAL {g s : TarskiSet.{u}}
    (hg : XREAL_0.isReal g) (hs : XREAL_0.isReal s) :
    XXREAL_1.closedInt g s ⊆ NUMBERS.REAL := by
  intro x hx
  have hxE := XXREAL_1.closedInt_isExtRealMembered g s x hx
  obtain ⟨h1, h2⟩ := (XXREAL_1.th1 hxE).mp hx
  rcases XXREAL_0.th14 hxE with hR | rfl | rfl
  · exact hR
  · exact (XXREAL_0.th8 (XXREAL_0.th4 h2 ▸ hs)).elim
  · exact (XXREAL_0.th11 (XXREAL_0.th6 h1 ▸ hg)).elim

/-- `RCOMP_1:def 2` (redefinition): `].g, s.[ ⊆ REAL` for ext-real `g, s`. -/
theorem openInt_subset_REAL {g s : TarskiSet.{u}}
    (_hg : XXREAL_0.isExtReal g) (_hs : XXREAL_0.isExtReal s) :
    XXREAL_1.openInt g s ⊆ NUMBERS.REAL := by
  intro x hx
  have hxE := XXREAL_1.openInt_isExtRealMembered g s x hx
  obtain ⟨h1, h2⟩ := (XXREAL_1.th4 hxE).mp hx
  rcases XXREAL_0.th14 hxE with hR | rfl | rfl
  · exact hR
  · exact (h2.2 (XXREAL_0.th4 h2.1).symm).elim
  · exact (h1.2 (XXREAL_0.th6 h1.1)).elim

/-- `RCOMP_1` (end-of-file redefinition): `[.g, s.[ ⊆ REAL` for real `g`, ext-real `s`. -/
theorem halfOpenR_subset_REAL {g s : TarskiSet.{u}}
    (hg : XREAL_0.isReal g) (_hs : XXREAL_0.isExtReal s) :
    XXREAL_1.halfOpenR g s ⊆ NUMBERS.REAL := by
  intro x hx
  have hxE := XXREAL_1.halfOpenR_isExtRealMembered g s x hx
  obtain ⟨h1, h2⟩ := (XXREAL_1.th3 hxE).mp hx
  rcases XXREAL_0.th14 hxE with hR | rfl | rfl
  · exact hR
  · exact (h2.2 (XXREAL_0.th4 h2.1).symm).elim
  · exact (XXREAL_0.th11 (XXREAL_0.th6 h1 ▸ hg)).elim

/-- `RCOMP_1` (end-of-file redefinition): `].g, s.] ⊆ REAL` for ext-real `g`, real `s`. -/
theorem halfOpenL_subset_REAL {g s : TarskiSet.{u}}
    (_hg : XXREAL_0.isExtReal g) (hs : XREAL_0.isReal s) :
    XXREAL_1.halfOpenL g s ⊆ NUMBERS.REAL := by
  intro x hx
  have hxE := XXREAL_1.halfOpenL_isExtRealMembered g s x hx
  obtain ⟨h1, h2⟩ := (XXREAL_1.th2 hxE).mp hx
  rcases XXREAL_0.th14 hxE with hR | rfl | rfl
  · exact hR
  · exact (XXREAL_0.th8 (XXREAL_0.th4 h2 ▸ hs)).elim
  · exact (h1.2 (XXREAL_0.th6 h1.1)).elim

-- ============================================================================
-- Interval / absolute-value characterizations (Th1–Th3)
-- ============================================================================

/-- `RCOMP_1:1` (`Th1`): `r ∈ ].p - g, p + g.[ ↔ |r - p| < g`. -/
theorem th1 {r p g : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hg : XREAL_0.isReal g) :
    r ∈ XXREAL_1.openInt (p -ᶜ g) (p +ᶜ g) ↔ COMPLEX1.cabs (r -ᶜ p) <ᵉ g := by
  have hrp : XREAL_0.isReal (r -ᶜ p) := XREAL_0.sub_isReal hr hp
  have hng : XREAL_0.isReal (-ᶜ g) := XREAL_0.neg_isReal hg
  rw [XXREAL_1.th4 (re hr), cabs_lt_iff hrp hg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h := XREAL_1.th14 (XREAL_0.sub_isReal hp hg) hr hp hp h1 (XXREAL_0.le_refl (re hp))
      have heq : (p -ᶜ g) -ᶜ p = -ᶜ g := by
        rw [sub_sub_swap hp hg hp, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def6 (rc hp), XCMPLX_0.add_comm (rc zero_isReal) (rc hng), add_zero_r hng]
      rwa [heq] at h
    · have h := XREAL_1.th14 hr (XREAL_0.add_isReal hp hg) hp hp h2 (XXREAL_0.le_refl (re hp))
      rwa [add_sub_left_c hp hg] at h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h := XREAL_1.th8 hng hrp hp hp h1 (XXREAL_0.le_refl (re hp))
      have hl : (-ᶜ g) +ᶜ p = p -ᶜ g := by
        rw [XCMPLX_0.add_comm (rc hng) (rc hp)]; exact (XCMPLX_0.def8 p g).symm
      rwa [hl, sub_add_c hr hp] at h
    · have h := XREAL_1.th8 hrp hg hp hp h2 (XXREAL_0.le_refl (re hp))
      rwa [sub_add_c hr hp, XCMPLX_0.add_comm (rc hg) (rc hp)] at h

private theorem one_div_eq_inv {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    FUNCT_3.one /ᶜ x = XCMPLX_0.inv x := XCMPLX_1.th215 (rc hx)

private theorem two_mul_le_zero_iff {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XCMPLX_1.two *ᶜ x ≤ᵉ ∅ ↔ x ≤ᵉ ∅ := by
  constructor
  · intro h
    have hdiv := XREAL_1.th138 (XREAL_0.mul_isReal two_isReal hx) two_isReal h zero_lt_two.1
    rwa [XCMPLX_0.mul_comm (rc two_isReal) (rc hx),
      ← XCMPLX_1.th89 (rc hx) (rc two_isReal) (Ne.symm zero_lt_two.2)] at hdiv
  · intro h
    rw [XCMPLX_1.th11 (rc hx)]
    have h1 := XREAL_1.th7 hx zero_isReal hx zero_isReal h h
    rwa [add_zero_r zero_isReal] at h1

private theorem two_mul_eq_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    XCMPLX_1.two *ᶜ r = r +ᶜ r := XCMPLX_1.th11 (rc hr)

private theorem zero_add_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : ∅ +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc hx)]; exact add_zero_r hx

private theorem neg_add_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    -ᶜ (a +ᶜ b) = (-ᶜ a) +ᶜ (-ᶜ b) := by
  rw [XCMPLX_1.th160 (rc ha) (rc hb), XCMPLX_0.def8,
    XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal hb)) (rc (XREAL_0.neg_isReal ha))]

private theorem sub_le_zero_iff {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a ≤ᵉ b ↔ a -ᶜ b ≤ᵉ ∅ := by
  constructor
  · exact XREAL_1.th47 ha hb
  · intro h
    have h1 := (XREAL_1.th6 (XREAL_0.sub_isReal ha hb) zero_isReal hb).mp h
    rwa [sub_add_c ha hb, zero_add_r hb] at h1

/-- `RCOMP_1:2`: `r ∈ [.p, g.] ↔ |p + g - 2*r| ≤ g - p`. -/
theorem th2 {r p g : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hg : XREAL_0.isReal g) :
    r ∈ XXREAL_1.closedInt p g ↔
      COMPLEX1.cabs ((p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r)) ≤ᵉ g -ᶜ p := by
  have h2r : XREAL_0.isReal (XCMPLX_1.two *ᶜ r) := XREAL_0.mul_isReal two_isReal hr
  have hpg : XREAL_0.isReal (p +ᶜ g) := XREAL_0.add_isReal hp hg
  have hgp : XREAL_0.isReal (g -ᶜ p) := XREAL_0.sub_isReal hg hp
  have harg : XREAL_0.isReal ((p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r)) := XREAL_0.sub_isReal hpg h2r
  rw [XXREAL_1.th1 (re hr), ← ABSVALUE.th5 harg hgp]
  have hident1 : ((p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r)) -ᶜ (g -ᶜ p) = XCMPLX_1.two *ᶜ (p -ᶜ r) := by
    rw [two_mul_eq_add hr, two_mul_eq_add (XREAL_0.sub_isReal hp hr)]
    -- direct via sub_eq_add_neg
    rw [XCMPLX_0.def8, XCMPLX_0.def8,
      XCMPLX_1.th142 (rc hg) (rc hp), XCMPLX_0.def8]
    have hnr := XREAL_0.neg_isReal hr
    have hng := XREAL_0.neg_isReal hg
    have h1' : -ᶜ (r +ᶜ r) = (-ᶜ r) +ᶜ (-ᶜ r) := neg_add_c hr hr
    rw [h1', XCMPLX_0.def8]
    -- (p + g + (-r + -r)) + (p + -g) = (p + -r) + (p + -r)
    calc (p +ᶜ g) +ᶜ ((-ᶜ r) +ᶜ (-ᶜ r)) +ᶜ (p +ᶜ (-ᶜ g))
        = ((p +ᶜ g) +ᶜ (p +ᶜ (-ᶜ g))) +ᶜ ((-ᶜ r) +ᶜ (-ᶜ r)) := by
            rw [← XCMPLX_1.th1 (rc hpg) (rc (XREAL_0.add_isReal hnr hnr)) (rc (XREAL_0.add_isReal hp hng)),
              XCMPLX_0.add_comm (rc (XREAL_0.add_isReal hnr hnr)) (rc (XREAL_0.add_isReal hp hng)),
              XCMPLX_1.th1 (rc hpg) (rc (XREAL_0.add_isReal hp hng)) (rc (XREAL_0.add_isReal hnr hnr))]
      _ = (p +ᶜ p) +ᶜ ((-ᶜ r) +ᶜ (-ᶜ r)) := by
            have : (p +ᶜ g) +ᶜ (p +ᶜ (-ᶜ g)) = p +ᶜ p := by
              rw [← XCMPLX_1.th1 (rc hp) (rc hg) (rc (XREAL_0.add_isReal hp hng)),
                XCMPLX_0.add_comm (rc hp) (rc hng),
                XCMPLX_1.th1 (rc hg) (rc hng) (rc hp),
                ← XCMPLX_0.def8, XCMPLX_1.th14 (rc hg),
                zero_add_r hp]
            rw [this]
      _ = (p +ᶜ (-ᶜ r)) +ᶜ (p +ᶜ (-ᶜ r)) := by
            rw [← XCMPLX_1.th1 (rc hp) (rc hp) (rc (XREAL_0.add_isReal hnr hnr)),
              XCMPLX_1.th1 (rc hp) (rc hnr) (rc hnr),
              XCMPLX_0.add_comm (rc (XREAL_0.add_isReal hp hnr)) (rc hnr),
              XCMPLX_1.th1 (rc hp) (rc hnr) (rc (XREAL_0.add_isReal hp hnr))]
  have hident2 : (-ᶜ (g -ᶜ p)) -ᶜ ((p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r)) = XCMPLX_1.two *ᶜ (r -ᶜ g) := by
    rw [two_mul_eq_add hr, two_mul_eq_add (XREAL_0.sub_isReal hr hg)]
    have hng := XREAL_0.neg_isReal hg
    have hnp := XREAL_0.neg_isReal hp
    rw [XCMPLX_1.th142 (rc hg) (rc hp), XCMPLX_0.def8,
      XCMPLX_1.th142 (rc hpg) (rc (XREAL_0.add_isReal hr hr)),
      XCMPLX_0.def8, XCMPLX_0.def8,
      neg_add_c hp hg, XCMPLX_0.def8]
    calc (p +ᶜ (-ᶜ g)) +ᶜ ((r +ᶜ r) +ᶜ ((-ᶜ p) +ᶜ (-ᶜ g)))
        = (r +ᶜ r) +ᶜ ((p +ᶜ (-ᶜ g)) +ᶜ ((-ᶜ p) +ᶜ (-ᶜ g))) := by
            rw [XCMPLX_0.add_comm (rc (XREAL_0.add_isReal hr hr)) (rc (XREAL_0.add_isReal hnp hng)),
              XCMPLX_1.th1 (rc (XREAL_0.add_isReal hp hng)) (rc (XREAL_0.add_isReal hnp hng)) (rc (XREAL_0.add_isReal hr hr)),
              XCMPLX_0.add_comm (rc (XREAL_0.add_isReal (XREAL_0.add_isReal hp hng) (XREAL_0.add_isReal hnp hng))) (rc (XREAL_0.add_isReal hr hr))]
      _ = (r +ᶜ r) +ᶜ ((-ᶜ g) +ᶜ (-ᶜ g)) := by
            have : (p +ᶜ (-ᶜ g)) +ᶜ ((-ᶜ p) +ᶜ (-ᶜ g)) = (-ᶜ g) +ᶜ (-ᶜ g) := by
              rw [← XCMPLX_1.th1 (rc hp) (rc hng) (rc (XREAL_0.add_isReal hnp hng)),
                XCMPLX_1.th1 (rc hng) (rc hnp) (rc hng),
                XCMPLX_0.add_comm (rc hng) (rc hnp),
                ← XCMPLX_1.th1 (rc hnp) (rc hng) (rc hng),
                XCMPLX_1.th1 (rc hp) (rc hnp) (rc (XREAL_0.add_isReal hng hng)),
                ← XCMPLX_0.def8, XCMPLX_1.th14 (rc hp),
                zero_add_r (XREAL_0.add_isReal hng hng)]
            rw [this]
      _ = (r +ᶜ (-ᶜ g)) +ᶜ (r +ᶜ (-ᶜ g)) := by
            rw [← XCMPLX_1.th1 (rc hr) (rc hr) (rc (XREAL_0.add_isReal hng hng)),
              XCMPLX_1.th1 (rc hr) (rc hng) (rc hng),
              XCMPLX_0.add_comm (rc (XREAL_0.add_isReal hr hng)) (rc hng),
              XCMPLX_1.th1 (rc hr) (rc hng) (rc (XREAL_0.add_isReal hr hng))]
  have hpr_iff : p ≤ᵉ r ↔ (p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r) ≤ᵉ g -ᶜ p := by
    rw [sub_le_zero_iff hp hr, sub_le_zero_iff harg hgp, hident1, two_mul_le_zero_iff (XREAL_0.sub_isReal hp hr)]
  have hrg_iff : r ≤ᵉ g ↔ (-ᶜ (g -ᶜ p)) ≤ᵉ (p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r) := by
    rw [sub_le_zero_iff hr hg, sub_le_zero_iff (XREAL_0.neg_isReal hgp) harg, hident2, two_mul_le_zero_iff (XREAL_0.sub_isReal hr hg)]
  exact ⟨fun ⟨h1, h2⟩ => ⟨hrg_iff.mp h2, hpr_iff.mp h1⟩, fun ⟨h1, h2⟩ => ⟨hpr_iff.mpr h2, hrg_iff.mpr h1⟩⟩

/-- `RCOMP_1:3`: `r ∈ ].p, g.[ ↔ |p + g - 2*r| < g - p`. -/
theorem th3 {r p g : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hg : XREAL_0.isReal g) :
    r ∈ XXREAL_1.openInt p g ↔
      COMPLEX1.cabs ((p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r)) <ᵉ g -ᶜ p := by
  have h2r : XREAL_0.isReal (XCMPLX_1.two *ᶜ r) := XREAL_0.mul_isReal two_isReal hr
  have hpg : XREAL_0.isReal (p +ᶜ g) := XREAL_0.add_isReal hp hg
  have hgp : XREAL_0.isReal (g -ᶜ p) := XREAL_0.sub_isReal hg hp
  have harg : XREAL_0.isReal ((p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r)) := XREAL_0.sub_isReal hpg h2r
  rw [XXREAL_1.th4 (re hr), cabs_lt_iff harg hgp]
  -- Same two algebraic identities as in th2, using strict inequality
  have hle_iff := th2 hr hp hg
  rw [XXREAL_1.th1 (re hr), ← ABSVALUE.th5 harg hgp] at hle_iff
  -- Direct strict proof via XREAL_1.th49 (a < b ↔ a - b < 0) and th2
  have hpr_eq : p = r ↔ (p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r) = g -ᶜ p := by
    constructor
    · rintro rfl
      rw [two_mul_eq_add hp, XCMPLX_0.def8,
        neg_add_c hp hp, XCMPLX_1.th1 (rc hpg) (rc (XREAL_0.neg_isReal hp)) (rc (XREAL_0.neg_isReal hp)),
        XCMPLX_0.add_comm (rc hp) (rc hg), ← XCMPLX_1.th1 (rc hg) (rc hp) (rc (XREAL_0.neg_isReal hp)),
        XCMPLX_0.def6 (rc hp), add_zero_r hg, ← XCMPLX_0.def8]
    · intro heq
      have h1 : p +ᶜ g = (g -ᶜ p) +ᶜ (XCMPLX_1.two *ᶜ r) := by
        rw [← heq, sub_add_c hpg h2r]
      have h2 : XCMPLX_1.two *ᶜ p = XCMPLX_1.two *ᶜ r := by
        have := congrArg (fun t => t -ᶜ (g -ᶜ p)) h1
        rw [add_sub_left_c hgp h2r] at this
        rw [← this, two_mul_eq_add hp, XCMPLX_0.def8,
          XCMPLX_1.th142 (rc hg) (rc hp), XCMPLX_0.def8,
          ← XCMPLX_1.th1 (rc hp) (rc hg) (rc (XREAL_0.add_isReal hp (XREAL_0.neg_isReal hg))),
          XCMPLX_0.add_comm (rc hp) (rc (XREAL_0.neg_isReal hg)),
          XCMPLX_1.th1 (rc hg) (rc (XREAL_0.neg_isReal hg)) (rc hp),
          ← XCMPLX_0.def8, XCMPLX_1.th14 (rc hg), zero_add_r hp]
      rw [XCMPLX_0.mul_comm (rc two_isReal) (rc hp), XCMPLX_0.mul_comm (rc two_isReal) (rc hr)] at h2
      exact XCMPLX_1.th5 (rc hp) (rc hr) (rc two_isReal) (Ne.symm zero_lt_two.2) h2
  have hrg_eq : r = g ↔ (-ᶜ (g -ᶜ p)) = (p +ᶜ g) -ᶜ (XCMPLX_1.two *ᶜ r) := by
    constructor
    · rintro rfl
      rw [two_mul_eq_add hg, XCMPLX_1.th142 (rc hg) (rc hp),
        XCMPLX_0.def8, XCMPLX_0.def8,
        neg_add_c hg hg, XCMPLX_1.th1 (rc hpg) (rc (XREAL_0.neg_isReal hg)) (rc (XREAL_0.neg_isReal hg)),
        ← XCMPLX_1.th1 (rc hp) (rc hg) (rc (XREAL_0.neg_isReal hg)),
        XCMPLX_0.def6 (rc hg), add_zero_r hp]
    · intro heq
      have h1 : (p +ᶜ g) = (-ᶜ (g -ᶜ p)) +ᶜ (XCMPLX_1.two *ᶜ r) := by
        rw [heq, sub_add_c hpg h2r]
      have h2 : XCMPLX_1.two *ᶜ g = XCMPLX_1.two *ᶜ r := by
        have := congrArg (fun t => t -ᶜ (-ᶜ (g -ᶜ p))) h1
        rw [add_sub_left_c (XREAL_0.neg_isReal hgp) h2r] at this
        rw [← this, two_mul_eq_add hg, XCMPLX_0.def8,
          neg_neg_c (rc hgp), XCMPLX_0.def8,
          XCMPLX_0.add_comm (rc hp) (rc hg), ← XCMPLX_1.th1 (rc hg) (rc hp) (rc (XREAL_0.add_isReal hg (XREAL_0.neg_isReal hp))),
          XCMPLX_0.add_comm (rc hg) (rc (XREAL_0.neg_isReal hp)),
          XCMPLX_1.th1 (rc hp) (rc (XREAL_0.neg_isReal hp)) (rc hg),
          ← XCMPLX_0.def8, XCMPLX_1.th14 (rc hp), zero_add_r hg]
      rw [XCMPLX_0.mul_comm (rc two_isReal) (rc hg), XCMPLX_0.mul_comm (rc two_isReal) (rc hr)] at h2
      exact (XCMPLX_1.th5 (rc hg) (rc hr) (rc two_isReal) (Ne.symm zero_lt_two.2) h2).symm
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hle1, hle2⟩ := hle_iff.mp ⟨h1.1, h2.1⟩
    exact ⟨⟨hle1, fun heq => h2.2 (hrg_eq.mpr heq)⟩, ⟨hle2, fun heq => h1.2 (hpr_eq.mpr heq)⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hle1, hle2⟩ := hle_iff.mpr ⟨h1.1, h2.1⟩
    exact ⟨⟨hle1, fun heq => h2.2 (hpr_eq.mp heq)⟩, ⟨hle2, fun heq => h1.2 (hrg_eq.mp heq)⟩⟩

-- ============================================================================
-- Compact, Closed, Open definitions (Def3–Def5)
-- ============================================================================

/-- `RCOMP_1:def 3` (`Def3`): `X` is compact (sequentially compact). -/
def isCompact (X : TarskiSet.{u}) : Prop :=
  ∀ s1, SEQ_1.isRealSequence s1 → RELAT_1.rng s1 ⊆ X →
    ∃ s2, SEQ_1.isRealSequence s2 ∧ VALUED_0.isSubsequence s1 s2 ∧
      COMSEQ_2.isConvergent s2 ∧ SEQ_2.lim s2 ∈ X

/-- `RCOMP_1:def 4` (`Def4`): `X` is closed (sequentially closed). -/
def isClosed (X : TarskiSet.{u}) : Prop :=
  ∀ s1, SEQ_1.isRealSequence s1 → RELAT_1.rng s1 ⊆ X →
    COMSEQ_2.isConvergent s1 → SEQ_2.lim s1 ∈ X

/-- `RCOMP_1:def 5` (`Def5`): `X` is open (`X` = `REAL \ X` is closed). -/
def isOpen (X : TarskiSet.{u}) : Prop :=
  isClosed (SUBSET_1.compl NUMBERS.REAL X)

-- ============================================================================
-- Closed/compact/open intervals and Heine–Borel (Th4–Th15)
-- ============================================================================

/-- `RCOMP_1:4` (`Th4`): a sequence with range in `[.s, g.]` is bounded. -/
theorem th4 {s g s1 : TarskiSet.{u}} (hs : XREAL_0.isReal s) (hg : XREAL_0.isReal g)
    (hs1 : SEQ_1.isRealSequence s1) (hrng : RELAT_1.rng s1 ⊆ XXREAL_1.closedInt s g) :
    COMSEQ_2.isBounded s1 := by
  rw [SEQ_2.th3 hs1]
  let M := (COMPLEX1.cabs s +ᶜ COMPLEX1.cabs g) +ᶜ FUNCT_3.one
  have has := COMPLEX1.cabs_isReal s
  have hag := COMPLEX1.cabs_isReal g
  have hM : XREAL_0.isReal M := XREAL_0.add_isReal (XREAL_0.add_isReal has hag) one_isReal
  have hsg0 : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs s +ᶜ COMPLEX1.cabs g := by
    have h := XREAL_1.th7 zero_isReal has zero_isReal hag (COMPLEX1.th46 (rc hs)) (COMPLEX1.th46 (rc hg))
    rwa [add_zero_r zero_isReal] at h
  have hM0 : (∅ : TarskiSet.{u}) <ᵉ M :=
    lt_of_le_of_lt_r zero_isReal (XREAL_0.add_isReal has hag) hM hsg0
      (XREAL_1.th29 one_isReal (XREAL_0.add_isReal has hag) zero_lt_one)
  refine ⟨M, hM, hM0, fun n hn => ?_⟩
  have hxnR := realSeq_apply_isReal hs1 hn
  have hmem := hrng _ (realSeq_apply_mem_rng hs1 hn)
  obtain ⟨h1, h2⟩ := (XXREAL_1.th1 (re hxnR)).mp hmem
  have hle_M : COMPLEX1.cabs (FUNCT_1.apply s1 n) ≤ᵉ COMPLEX1.cabs s +ᶜ COMPLEX1.cabs g := by
    rw [← ABSVALUE.th5 hxnR (XREAL_0.add_isReal has hag)]
    constructor
    · have hns : (-ᶜ (COMPLEX1.cabs s +ᶜ COMPLEX1.cabs g)) ≤ᵉ -ᶜ COMPLEX1.cabs s :=
        (XREAL_1.th24 has (XREAL_0.add_isReal has hag)).mp (by rw [XCMPLX_0.add_comm (rc has) (rc hag)]; exact XREAL_1.th31 hag has (COMPLEX1.th46 (rc hg)))
      exact le_trans_r (XREAL_0.neg_isReal (XREAL_0.add_isReal has hag)) (XREAL_0.neg_isReal has) hxnR
        hns (le_trans_r (XREAL_0.neg_isReal has) hs hxnR (ABSVALUE.th4 hs).1 h1)
    · have hgg : g ≤ᵉ COMPLEX1.cabs s +ᶜ COMPLEX1.cabs g :=
        le_trans_r hg hag (XREAL_0.add_isReal has hag) (ABSVALUE.th4 hg).2
          (XREAL_1.th31 has hag (COMPLEX1.th46 (rc hs)))
      exact le_trans_r hxnR hg (XREAL_0.add_isReal has hag) h2 hgg
  have hlt_M : COMPLEX1.cabs s +ᶜ COMPLEX1.cabs g <ᵉ M :=
    XREAL_1.th29 one_isReal (XREAL_0.add_isReal has hag) zero_lt_one
  exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 n)) (XREAL_0.add_isReal has hag) hM hle_M hlt_M

/-- `RCOMP_1:5` (`Th5`): `[.s, g.]` is closed. -/
theorem th5 {s g : TarskiSet.{u}} (hs : XREAL_0.isReal s) (hg : XREAL_0.isReal g) :
    isClosed (XXREAL_1.closedInt s g) := by
  intro s1 hs1 hrng hconv
  have hlimR : XREAL_0.isReal (SEQ_2.lim s1) := SEQ_2.lim_isReal hs1 hconv
  rw [XXREAL_1.th1 (re hlimR)]
  obtain ⟨cs, hcs, hcs_app, hcs_conv, hcs_lim⟩ := constRealSeq hs
  obtain ⟨cg, hcg, hcg_app, hcg_conv, hcg_lim⟩ := constRealSeq hg
  have h1 : s ≤ᵉ SEQ_2.lim s1 := by
    rw [← hcs_lim]
    exact SEQ_2.th18 hcs hs1 hcs_conv hconv fun n hn => by
      rw [hcs_app n hn]
      exact ((XXREAL_1.th1 (re (realSeq_apply_isReal hs1 hn))).mp (hrng _ (realSeq_apply_mem_rng hs1 hn))).1
  have h2 : SEQ_2.lim s1 ≤ᵉ g := by
    rw [← hcg_lim]
    exact SEQ_2.th18 hs1 hcg hconv hcg_conv fun n hn => by
      rw [hcg_app n hn]
      exact ((XXREAL_1.th1 (re (realSeq_apply_isReal hs1 hn))).mp (hrng _ (realSeq_apply_mem_rng hs1 hn))).2
  exact ⟨h1, h2⟩

/-- `RCOMP_1:6`: `[.s, g.]` is compact. -/
theorem th6 {s g : TarskiSet.{u}} (hs : XREAL_0.isReal s) (hg : XREAL_0.isReal g) :
    isCompact (XXREAL_1.closedInt s g) := by
  intro s1 hs1 hrng
  obtain ⟨s2, hs2, hsub, hconv⟩ := SEQ_4.th40 hs1 (th4 hs hg hs1 hrng)
  have hrng2 : RELAT_1.rng s2 ⊆ XXREAL_1.closedInt s g :=
    fun z hz => hrng z (VALUED_0.th21 hsub z hz)
  exact ⟨s2, hs2, hsub, hconv, th5 hs hg s2 hs2 hrng2 hconv⟩

/-- `RCOMP_1:7` (`Th7`): `].p, q.[` is open. -/
theorem th7 {p q : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hq : XREAL_0.isReal q) :
    isOpen (XXREAL_1.openInt p q) := by
  intro s1 hs1 hrng hconv
  have hlimR : XREAL_0.isReal (SEQ_2.lim s1) := SEQ_2.lim_isReal hs1 hconv
  rw [SUBSET_1.compl, XBOOLE_0.def5]
  refine ⟨hlimR, fun hmem => ?_⟩
  obtain ⟨hpl, hlq⟩ := (XXREAL_1.th4 (re hlimR)).mp hmem
  let d1 := SEQ_2.lim s1 -ᶜ p
  let d2 := q -ᶜ SEQ_2.lim s1
  have hd1R := XREAL_0.sub_isReal hlimR hp
  have hd2R := XREAL_0.sub_isReal hq hlimR
  have hd10 : (∅ : TarskiSet.{u}) <ᵉ d1 := XREAL_1.th50 hp hlimR hpl
  have hd20 : (∅ : TarskiSet.{u}) <ᵉ d2 := XREAL_1.th50 hlimR hq hlq
  let eps := XXREAL_0.min d1 d2
  have hepsR : XREAL_0.isReal eps := by
    rcases XXREAL_0.th15 d1 d2 with h | h <;> rw [show eps = _ from h] <;> assumption
  have heps0 : (∅ : TarskiSet.{u}) <ᵉ eps := by
    rcases XXREAL_0.th15 d1 d2 with h | h <;> rw [show eps = _ from h] <;> assumption
  obtain ⟨N, hN, hclose⟩ := ((SEQ_2.def7 hs1 hconv hlimR).mp rfl) eps hepsR heps0
  have hN_in : N ∈ NUMBERS.NAT := nat_mem_NAT hN
  have hcl := hclose N hN (XXREAL_0.le_refl (re (nat_isReal hN)))
  have hxR := realSeq_apply_isReal hs1 hN_in
  have hlt_eps : COMPLEX1.cabs (FUNCT_1.apply s1 N -ᶜ SEQ_2.lim s1) <ᵉ eps := hcl
  have hle1 : eps ≤ᵉ d1 := XXREAL_0.th17 (re hd1R) (re hd2R)
  have hle2 : eps ≤ᵉ d2 := by
    unfold eps XXREAL_0.min; by_cases h : d1 ≤ᵉ d2
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact XXREAL_0.le_refl (re hd2R)
  have h1 := (cabs_lt_iff (XREAL_0.sub_isReal hxR hlimR) hd1R).mp (lt_of_lt_of_le_r (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 N -ᶜ SEQ_2.lim s1)) hepsR hd1R hlt_eps hle1)
  have h2 := (cabs_lt_iff (XREAL_0.sub_isReal hxR hlimR) hd2R).mp (lt_of_lt_of_le_r (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 N -ᶜ SEQ_2.lim s1)) hepsR hd2R hlt_eps hle2)
  have hp_lt : p <ᵉ FUNCT_1.apply s1 N := by
    have h := XREAL_1.th8 (XREAL_0.neg_isReal hd1R) (XREAL_0.sub_isReal hxR hlimR) hlimR hlimR h1.1 (XXREAL_0.le_refl (re hlimR))
    have hl : (-ᶜ d1) +ᶜ SEQ_2.lim s1 = p := by
      show (-ᶜ (SEQ_2.lim s1 -ᶜ p)) +ᶜ SEQ_2.lim s1 = p
      rw [XCMPLX_1.th142 (rc hlimR) (rc hp), XCMPLX_0.def8,
        ← XCMPLX_1.th1 (rc hp) (rc (XREAL_0.neg_isReal hlimR)) (rc hlimR),
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal hlimR)) (rc hlimR),
        ← XCMPLX_0.def8, XCMPLX_1.th14 (rc hlimR), add_zero_r hp]
    rwa [hl, sub_add_c hxR hlimR] at h
  have hq_gt : FUNCT_1.apply s1 N <ᵉ q := by
    have h := XREAL_1.th8 (XREAL_0.sub_isReal hxR hlimR) hd2R hlimR hlimR h2.2 (XXREAL_0.le_refl (re hlimR))
    rwa [sub_add_c hxR hlimR, sub_add_c hq hlimR] at h
  have hnot := ((XBOOLE_0.def5 _ _ _).mp (hrng _ (realSeq_apply_mem_rng hs1 hN_in))).2
  exact hnot ((XXREAL_1.th4 (re hxR)).mpr ⟨hp_lt, hq_gt⟩)

/-- Registration (`RCOMP_1` after `Th7`): `].p, q.[` is open. -/
theorem openInt_isOpen {p q : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hq : XREAL_0.isReal q) :
    isOpen (XXREAL_1.openInt p q) := th7 hp hq

/-- `RCOMP_1:8` (`Th8`): every compact subset of `REAL` is closed. -/
theorem th8 {X : TarskiSet.{u}} (_hX : X ⊆ NUMBERS.REAL) (hcomp : isCompact X) :
    isClosed X := by
  intro s1 hs1 hrng hconv
  obtain ⟨s2, hs2, hsub, _, hlim2⟩ := hcomp s1 hs1 hrng
  rwa [SEQ_4.th17 hs1 hs2 hsub hconv] at hlim2

/-- Registration (`RCOMP_1` after `Th8`): `compact -> closed` for `Subset of REAL`. -/
theorem compact_isClosed {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hcomp : isCompact X) :
    isClosed X := th8 hX hcomp

/-- `RCOMP_1:9` (`Th9`): if `s1` eventually stays bounded away from every `p ∈ X`, then no
    subsequence of `s1` converges to a point in `X`. -/
theorem th9 {X s1 : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hs1 : SEQ_1.isRealSequence s1)
    (haway : ∀ p, p ∈ X → ∃ r n, XREAL_0.isReal r ∧ ORDINAL1.isNatural n ∧
      (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ m, ORDINAL1.isNatural m → n <ᵉ m → r <ᵉ COMPLEX1.cabs (FUNCT_1.apply s1 m -ᶜ p)) :
    ∀ s2, SEQ_1.isRealSequence s2 → VALUED_0.isSubsequence s1 s2 →
      ¬ (COMSEQ_2.isConvergent s2 ∧ SEQ_2.lim s2 ∈ X) := by
  intro s2 hs2 hsub ⟨hconv, hlimX⟩
  have hpR : XREAL_0.isReal (SEQ_2.lim s2) := hX _ hlimX
  obtain ⟨r, n, hr, hn, hr0, hm⟩ := haway (SEQ_2.lim s2) hlimX
  obtain ⟨_, Nseq, hNseq, hNinc, heq⟩ := hsub
  obtain ⟨k, hk, hclose⟩ := ((SEQ_2.def7 hs2 hconv hpR).mp rfl) r hr hr0
  -- Pick j = max k (n + 1): then k ≤ j and n < j ≤ Nseq.j
  let n1 := n +ᶜ FUNCT_3.one
  have hn1 : ORDINAL1.isNatural n1 := NAT_1.add_isNatural hn one_isNatural
  let j := XXREAL_0.max k n1
  have hj : ORDINAL1.isNatural j := by
    rcases XXREAL_0.th16 k n1 with h | h <;> rw [show j = _ from h] <;> assumption
  have hj_in : j ∈ NUMBERS.NAT := nat_mem_NAT hj
  have hkj : k ≤ᵉ j := XXREAL_0.th25 (re (nat_isReal hk)) (re (nat_isReal hn1))
  have hn1j : n1 ≤ᵉ j := by
    unfold j XXREAL_0.max; by_cases h : n1 ≤ᵉ k
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact XXREAL_0.le_refl (re (nat_isReal hn1))
  have hn_lt_n1 : n <ᵉ n1 := (NAT_1.th13 hn hn).mpr (XXREAL_0.le_refl (re (nat_isReal hn)))
  have hNj_in : FUNCT_1.apply Nseq j ∈ NUMBERS.NAT := by
    exact FUNCT_2.th5 hNseq NAT_nonempty hj_in
  have hNj : ORDINAL1.isNatural (FUNCT_1.apply Nseq j) := mem_NAT_nat hNj_in
  have hj_le_Nj : j ≤ᵉ FUNCT_1.apply Nseq j := SEQM_3.th14 hNseq hNinc hj
  have hn_lt_Nj : n <ᵉ FUNCT_1.apply Nseq j :=
    lt_of_lt_of_le_r (nat_isReal hn) (nat_isReal hn1) (nat_isReal hNj) hn_lt_n1
      (le_trans_r (nat_isReal hn1) (nat_isReal hj) (nat_isReal hNj) hn1j hj_le_Nj)
  have hfar := hm (FUNCT_1.apply Nseq j) hNj hn_lt_Nj
  have hnear := hclose j hj hkj
  have happ : FUNCT_1.apply s2 j = FUNCT_1.apply s1 (FUNCT_1.apply Nseq j) := by
    rw [heq]
    have hdom : j ∈ RELAT_1.dom Nseq := (hNseq.2.1 NAT_nonempty).symm ▸ hj_in
    exact FUNCT_1.th13 hNseq.1.1.2 hs1.1.1.2 hdom
  rw [happ] at hnear
  exact lt_asymm_r hr (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 (FUNCT_1.apply Nseq j) -ᶜ SEQ_2.lim s2)) hfar hnear

/-- `RCOMP_1:10` (`Th10`): every compact subset of `REAL` is real-bounded. -/
theorem th10 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hcomp : isCompact X) :
    XXREAL_2.isRealBounded X := by
  have hba : XXREAL_2.isBoundedAbove X := Classical.byContradiction fun hnba => by
    have hstep : ∀ n, n ∈ NUMBERS.NAT → ∃ x, x ∈ X ∧ n <ᵉ x := fun n hn => by
      refine Classical.byContradiction fun hno => hnba ⟨n, nat_isReal (mem_NAT_nat hn),
        re (nat_isReal (mem_NAT_nat hn)), fun y hy => ?_⟩
      rcases XXREAL_0.le_connected (re (hX y hy)) (re (nat_isReal (mem_NAT_nat hn))) with hle | hle
      · exact hle
      · by_cases heq : n = y
        · rw [heq]; exact XXREAL_0.le_refl (re (hX y hy))
        · exact (hno ⟨y, hy, ⟨hle, heq⟩⟩).elim
    let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      letI := Classical.propDecidable (n ∈ NUMBERS.NAT)
      if hn : n ∈ NUMBERS.NAT then Classical.choose (hstep n hn) else ∅
    obtain ⟨s1, hs1, happ⟩ := mkRealSeq (F := F) fun n hn => by
      unfold F; rw [dite_eq_left hn]; exact hX _ (Classical.choose_spec (hstep n hn)).1
    have hrng : RELAT_1.rng s1 ⊆ X := fun y hy => by
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hs1.1.1.2).mp hy
      have hnN : n ∈ NUMBERS.NAT := (seq_dom hs1) ▸ hnd
      rw [happ n hnN]; unfold F; rw [dite_eq_left hnN]; exact (Classical.choose_spec (hstep n hnN)).1
    obtain ⟨s2, hs2, hsub, hconv, _⟩ := hcomp s1 hs1 hrng
    obtain ⟨M, hM, hM0, hbd⟩ := (SEQ_2.th3 hs2).mp (SEQ_2.th13 hs2 hconv)
    obtain ⟨_, Nseq, hNseq, hNinc, heq⟩ := hsub
    obtain ⟨k, hk, hMk⟩ := SEQ_4.th3 hM
    have hkN : k ∈ NUMBERS.NAT := nat_mem_NAT hk
    have hNk_in : FUNCT_1.apply Nseq k ∈ NUMBERS.NAT := by
      exact FUNCT_2.th5 hNseq NAT_nonempty hkN
    have hNk := mem_NAT_nat hNk_in
    have hdom : k ∈ RELAT_1.dom Nseq := (hNseq.2.1 NAT_nonempty).symm ▸ hkN
    have hs2k : FUNCT_1.apply s2 k = FUNCT_1.apply s1 (FUNCT_1.apply Nseq k) := by
      rw [heq]; exact FUNCT_1.th13 hNseq.1.1.2 hs1.1.1.2 hdom
    have hgt : FUNCT_1.apply Nseq k <ᵉ FUNCT_1.apply s1 (FUNCT_1.apply Nseq k) := by
      rw [happ _ hNk_in]; unfold F; rw [dite_eq_left hNk_in]; exact (Classical.choose_spec (hstep _ hNk_in)).2
    have hMlt : M <ᵉ FUNCT_1.apply s2 k := by
      rw [hs2k]
      exact lt_trans_r hM (nat_isReal hNk) (realSeq_apply_isReal hs1 hNk_in)
        (lt_of_lt_of_le_r hM (nat_isReal hk) (nat_isReal hNk) hMk (SEQM_3.th14 hNseq hNinc hk)) hgt
    have hle_abs := (ABSVALUE.th4 (realSeq_apply_isReal hs2 hkN)).2
    exact lt_asymm_r hM (COMPLEX1.cabs_isReal (FUNCT_1.apply s2 k))
      (lt_of_lt_of_le_r hM (realSeq_apply_isReal hs2 hkN) (COMPLEX1.cabs_isReal (FUNCT_1.apply s2 k)) hMlt hle_abs)
      (hbd k hkN)
  have hbb : XXREAL_2.isBoundedBelow X := Classical.byContradiction fun hnbb => by
    have hstep : ∀ n, n ∈ NUMBERS.NAT → ∃ x, x ∈ X ∧ x <ᵉ -ᶜ n := fun n hn => by
      have hnR := nat_isReal (mem_NAT_nat hn)
      refine Classical.byContradiction fun hno => hnbb ⟨-ᶜ n, XREAL_0.neg_isReal hnR,
        re (XREAL_0.neg_isReal hnR), fun y hy => ?_⟩
      rcases XXREAL_0.le_connected (re (XREAL_0.neg_isReal hnR)) (re (hX y hy)) with hle | hle
      · exact hle
      · by_cases heq : y = -ᶜ n
        · rw [heq]; exact XXREAL_0.le_refl (re (XREAL_0.neg_isReal hnR))
        · exact (hno ⟨y, hy, ⟨hle, heq⟩⟩).elim
    let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      letI := Classical.propDecidable (n ∈ NUMBERS.NAT)
      if hn : n ∈ NUMBERS.NAT then Classical.choose (hstep n hn) else ∅
    obtain ⟨s1, hs1, happ⟩ := mkRealSeq (F := F) fun n hn => by
      unfold F; rw [dite_eq_left hn]; exact hX _ (Classical.choose_spec (hstep n hn)).1
    have hrng : RELAT_1.rng s1 ⊆ X := fun y hy => by
      obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hs1.1.1.2).mp hy
      have hnN : n ∈ NUMBERS.NAT := (seq_dom hs1) ▸ hnd
      rw [happ n hnN]; unfold F; rw [dite_eq_left hnN]; exact (Classical.choose_spec (hstep n hnN)).1
    obtain ⟨s2, hs2, hsub, hconv, _⟩ := hcomp s1 hs1 hrng
    obtain ⟨M, hM, _, hbd⟩ := (SEQ_2.th3 hs2).mp (SEQ_2.th13 hs2 hconv)
    obtain ⟨_, Nseq, hNseq, hNinc, heq⟩ := hsub
    obtain ⟨k, hk, hMk⟩ := SEQ_4.th3 hM
    have hkN : k ∈ NUMBERS.NAT := nat_mem_NAT hk
    have hNk_in : FUNCT_1.apply Nseq k ∈ NUMBERS.NAT := by
      exact FUNCT_2.th5 hNseq NAT_nonempty hkN
    have hNk := mem_NAT_nat hNk_in
    have hdom : k ∈ RELAT_1.dom Nseq := (hNseq.2.1 NAT_nonempty).symm ▸ hkN
    have hs2k : FUNCT_1.apply s2 k = FUNCT_1.apply s1 (FUNCT_1.apply Nseq k) := by
      rw [heq]; exact FUNCT_1.th13 hNseq.1.1.2 hs1.1.1.2 hdom
    have hlt : FUNCT_1.apply s1 (FUNCT_1.apply Nseq k) <ᵉ -ᶜ FUNCT_1.apply Nseq k := by
      rw [happ _ hNk_in]; unfold F; rw [dite_eq_left hNk_in]; exact (Classical.choose_spec (hstep _ hNk_in)).2
    have hMlt : M <ᵉ -ᶜ FUNCT_1.apply s2 k := by
      rw [hs2k]
      have hNk_gt : M <ᵉ FUNCT_1.apply Nseq k :=
        lt_of_lt_of_le_r hM (nat_isReal hk) (nat_isReal hNk) hMk (SEQM_3.th14 hNseq hNinc hk)
      have hneg : FUNCT_1.apply Nseq k <ᵉ -ᶜ FUNCT_1.apply s1 (FUNCT_1.apply Nseq k) := by
        have h := neg_lt_neg_r (realSeq_apply_isReal hs1 hNk_in) (XREAL_0.neg_isReal (nat_isReal hNk)) hlt
        rwa [neg_neg_c (rc (nat_isReal hNk))] at h
      exact lt_trans_r hM (nat_isReal hNk) (XREAL_0.neg_isReal (realSeq_apply_isReal hs1 hNk_in)) hNk_gt hneg
    have hle_abs : -ᶜ FUNCT_1.apply s2 k ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply s2 k) := by
      have h4 := (ABSVALUE.th4 (realSeq_apply_isReal hs2 hkN)).1
      have h5 := (XREAL_1.th24 (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply s2 k))) (realSeq_apply_isReal hs2 hkN)).mp h4
      rwa [neg_neg_c (rc (COMPLEX1.cabs_isReal (FUNCT_1.apply s2 k)))] at h5
    exact lt_asymm_r hM (COMPLEX1.cabs_isReal (FUNCT_1.apply s2 k))
      (lt_of_lt_of_le_r hM (XREAL_0.neg_isReal (realSeq_apply_isReal hs2 hkN)) (COMPLEX1.cabs_isReal (FUNCT_1.apply s2 k)) hMlt hle_abs)
      (hbd k hkN)
  exact ⟨hbb, hba⟩

/-- `RCOMP_1:11`: every real-bounded closed subset of `REAL` is compact. -/
theorem th11 {X : TarskiSet.{u}} (_hX : X ⊆ NUMBERS.REAL)
    (hb : XXREAL_2.isRealBounded X) (hcl : isClosed X) : isCompact X := by
  obtain ⟨⟨l, hl, hlb⟩, ⟨u, hu, hub⟩⟩ := hb
  intro s1 hs1 hrng
  have hsub_int : RELAT_1.rng s1 ⊆ XXREAL_1.closedInt l u := fun y hy =>
    (XXREAL_1.th1 (re (_hX y (hrng y hy)))).mpr ⟨hlb.2 y (hrng y hy), hub.2 y (hrng y hy)⟩
  obtain ⟨s2, hs2, hsub, hconv⟩ := SEQ_4.th40 hs1 (th4 hl hu hs1 hsub_int)
  have hrng2 : RELAT_1.rng s2 ⊆ X := fun z hz => hrng z (VALUED_0.th21 hsub z hz)
  exact ⟨s2, hs2, hsub, hconv, hcl s2 hs2 hrng2 hconv⟩

/-- `RCOMP_1:12` (`Th12`): a nonempty closed bounded-above subset of `REAL` contains its `upperBound`. -/
theorem th12 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hne : X ≠ ∅)
    (hcl : isClosed X) (hba : XXREAL_2.isBoundedAbove X) : SEQ_4.upperBound X ∈ X := by
  have huR : XREAL_0.isReal (SEQ_4.upperBound X) := XXREAL_2.th16 hX hne hba
  have hstep : ∀ n, n ∈ NUMBERS.NAT → ∃ x, x ∈ X ∧ SEQ_4.upperBound X -ᶜ (FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) <ᵉ x := by
    intro n hn
    have hnN := mem_NAT_nat hn
    have hn1R := nat_isReal (NAT_1.add_isNatural hnN one_isNatural)
    have hn10 : (∅ : TarskiSet.{u}) <ᵉ n +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (rc (nat_isReal hnN)) (rc one_isReal)]
      exact lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal (nat_isReal hnN)) zero_lt_one (NAT_1.th11 one_isNatural hnN)
    have hepsR := XREAL_0.div_isReal one_isReal hn1R
    have heps0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one) :=
      XREAL_1.th139 one_isReal hn1R zero_lt_one hn10
    exact SEQ_4.sup_approx hX hne hba _ hepsR heps0
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    letI := Classical.propDecidable (n ∈ NUMBERS.NAT)
    if hn : n ∈ NUMBERS.NAT then Classical.choose (hstep n hn) else ∅
  obtain ⟨s1, hs1, happ⟩ := mkRealSeq (F := F) fun n hn => by
    unfold F; rw [dite_eq_left hn]; exact hX _ (Classical.choose_spec (hstep n hn)).1
  have hrng : RELAT_1.rng s1 ⊆ X := fun y hy => by
    obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hs1.1.1.2).mp hy
    have hnN : n ∈ NUMBERS.NAT := (seq_dom hs1) ▸ hnd
    rw [happ n hnN]; unfold F; rw [dite_eq_left hnN]; exact (Classical.choose_spec (hstep n hnN)).1
  have hconv_u : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s1 m -ᶜ SEQ_4.upperBound X) <ᵉ p := by
    intro p hp hp0
    obtain ⟨N, hN, hNgt⟩ := SEQ_4.th3 (XREAL_0.div_isReal one_isReal hp)
    refine ⟨N, hN, fun m hm hNm => ?_⟩
    have hm_in := nat_mem_NAT hm
    have hm1R := nat_isReal (NAT_1.add_isNatural hm one_isNatural)
    have hm10 : (∅ : TarskiSet.{u}) <ᵉ m +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc one_isReal)]
      exact lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal (nat_isReal hm)) zero_lt_one (NAT_1.th11 one_isNatural hm)
    have hgt1 : FUNCT_3.one /ᶜ p <ᵉ m +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hm) hm1R
        (lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hN) (nat_isReal hm) hNgt hNm)
        (NAT_1.th11 hm one_isNatural)
    have hinv_lt : FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) <ᵉ p := by
      have h := XREAL_1.th88 (XREAL_0.div_isReal one_isReal hp) hm1R (XREAL_1.th139 one_isReal hp zero_lt_one hp0) hgt1
      rwa [← one_div_eq_inv hm1R, ← one_div_eq_inv (XREAL_0.div_isReal one_isReal hp), XCMPLX_1.th56 (rc hp)] at h
    have hxmR := realSeq_apply_isReal hs1 hm_in
    have hxm_lt : SEQ_4.upperBound X -ᶜ (FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one)) <ᵉ FUNCT_1.apply s1 m := by
      rw [happ m hm_in]; unfold F; rw [dite_eq_left hm_in]; exact (Classical.choose_spec (hstep m hm_in)).2
    have hxm_le : FUNCT_1.apply s1 m ≤ᵉ SEQ_4.upperBound X :=
      XXREAL_2.th4 (fun z hz => re (hX z hz)) (hrng _ (realSeq_apply_mem_rng hs1 hm_in))
    have hsub_le0 : FUNCT_1.apply s1 m -ᶜ SEQ_4.upperBound X ≤ᵉ ∅ := XREAL_1.th47 hxmR huR hxm_le
    rw [COMPLEX1.th70 (XREAL_0.sub_isReal hxmR huR) hsub_le0, XCMPLX_1.th142 (rc hxmR) (rc huR)]
    have hdiff_lt : SEQ_4.upperBound X -ᶜ FUNCT_1.apply s1 m <ᵉ FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) := by
      have hepsR := XREAL_0.div_isReal one_isReal hm1R
      have h1 := XREAL_1.th14 (XREAL_0.sub_isReal huR hepsR) hxmR hxmR hxmR hxm_lt (XXREAL_0.le_refl (re hxmR))
      rw [XCMPLX_1.th14 (rc hxmR)] at h1
      have h2 := XREAL_1.th8 (XREAL_0.sub_isReal (XREAL_0.sub_isReal huR hepsR) hxmR) zero_isReal hepsR hepsR h1 (XXREAL_0.le_refl (re hepsR))
      rw [zero_add_r hepsR] at h2
      have hl : ((SEQ_4.upperBound X -ᶜ (FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one))) -ᶜ FUNCT_1.apply s1 m) +ᶜ (FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one))
          = SEQ_4.upperBound X -ᶜ FUNCT_1.apply s1 m := by
        rw [sub_sub_swap huR hepsR hxmR, sub_add_c (XREAL_0.sub_isReal huR hxmR) hepsR]
      rwa [hl] at h2
    exact lt_trans_r (XREAL_0.sub_isReal huR hxmR) (XREAL_0.div_isReal one_isReal hm1R) hp hdiff_lt hinv_lt
  have hconv : COMSEQ_2.isConvergent s1 := (SEQ_2.def6 hs1).mpr ⟨SEQ_4.upperBound X, huR, hconv_u⟩
  have hlim : SEQ_4.upperBound X = SEQ_2.lim s1 := (SEQ_2.def7 hs1 hconv huR).mpr hconv_u
  exact hlim ▸ hcl s1 hs1 hrng hconv

/-- `RCOMP_1:13` (`Th13`): a nonempty closed bounded-below subset of `REAL` contains its `lowerBound`. -/
theorem th13 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hne : X ≠ ∅)
    (hcl : isClosed X) (hbb : XXREAL_2.isBoundedBelow X) : SEQ_4.lowerBound X ∈ X := by
  have hlR : XREAL_0.isReal (SEQ_4.lowerBound X) := XXREAL_2.th15 hX hne hbb
  have hstep : ∀ n, n ∈ NUMBERS.NAT → ∃ x, x ∈ X ∧ x <ᵉ SEQ_4.lowerBound X +ᶜ (FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) := by
    intro n hn
    have hnN := mem_NAT_nat hn
    have hn1R := nat_isReal (NAT_1.add_isNatural hnN one_isNatural)
    have hn10 : (∅ : TarskiSet.{u}) <ᵉ n +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (rc (nat_isReal hnN)) (rc one_isReal)]
      exact lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal (nat_isReal hnN)) zero_lt_one (NAT_1.th11 one_isNatural hnN)
    have hepsR := XREAL_0.div_isReal one_isReal hn1R
    have heps0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one) :=
      XREAL_1.th139 one_isReal hn1R zero_lt_one hn10
    exact SEQ_4.inf_approx hX hne hbb _ hepsR heps0
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    letI := Classical.propDecidable (n ∈ NUMBERS.NAT)
    if hn : n ∈ NUMBERS.NAT then Classical.choose (hstep n hn) else ∅
  obtain ⟨s1, hs1, happ⟩ := mkRealSeq (F := F) fun n hn => by
    unfold F; rw [dite_eq_left hn]; exact hX _ (Classical.choose_spec (hstep n hn)).1
  have hrng : RELAT_1.rng s1 ⊆ X := fun y hy => by
    obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hs1.1.1.2).mp hy
    have hnN : n ∈ NUMBERS.NAT := (seq_dom hs1) ▸ hnd
    rw [happ n hnN]; unfold F; rw [dite_eq_left hnN]; exact (Classical.choose_spec (hstep n hnN)).1
  have hconv_l : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s1 m -ᶜ SEQ_4.lowerBound X) <ᵉ p := by
    intro p hp hp0
    obtain ⟨N, hN, hNgt⟩ := SEQ_4.th3 (XREAL_0.div_isReal one_isReal hp)
    refine ⟨N, hN, fun m hm hNm => ?_⟩
    have hm_in := nat_mem_NAT hm
    have hm1R := nat_isReal (NAT_1.add_isNatural hm one_isNatural)
    have hgt1 : FUNCT_3.one /ᶜ p <ᵉ m +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hm) hm1R
        (lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hN) (nat_isReal hm) hNgt hNm)
        (NAT_1.th11 hm one_isNatural)
    have hinv_lt : FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) <ᵉ p := by
      have h := XREAL_1.th88 (XREAL_0.div_isReal one_isReal hp) hm1R (XREAL_1.th139 one_isReal hp zero_lt_one hp0) hgt1
      rwa [← one_div_eq_inv hm1R, ← one_div_eq_inv (XREAL_0.div_isReal one_isReal hp), XCMPLX_1.th56 (rc hp)] at h
    have hxmR := realSeq_apply_isReal hs1 hm_in
    have hxm_lt : FUNCT_1.apply s1 m <ᵉ SEQ_4.lowerBound X +ᶜ (FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one)) := by
      rw [happ m hm_in]; unfold F; rw [dite_eq_left hm_in]; exact (Classical.choose_spec (hstep m hm_in)).2
    have hxm_ge : SEQ_4.lowerBound X ≤ᵉ FUNCT_1.apply s1 m :=
      XXREAL_2.th3 (fun z hz => re (hX z hz)) (hrng _ (realSeq_apply_mem_rng hs1 hm_in))
    have hsub_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s1 m -ᶜ SEQ_4.lowerBound X := XREAL_1.th48 hlR hxmR hxm_ge
    rw [COMPLEX1.th43 (XREAL_0.sub_isReal hxmR hlR) hsub_ge0]
    have hdiff_lt : FUNCT_1.apply s1 m -ᶜ SEQ_4.lowerBound X <ᵉ FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) := by
      have h := XREAL_1.th14 hxmR (XREAL_0.add_isReal hlR (XREAL_0.div_isReal one_isReal hm1R)) hlR hlR hxm_lt (XXREAL_0.le_refl (re hlR))
      rwa [add_sub_left_c hlR (XREAL_0.div_isReal one_isReal hm1R)] at h
    exact lt_trans_r (XREAL_0.sub_isReal hxmR hlR) (XREAL_0.div_isReal one_isReal hm1R) hp hdiff_lt hinv_lt
  have hconv : COMSEQ_2.isConvergent s1 := (SEQ_2.def6 hs1).mpr ⟨SEQ_4.lowerBound X, hlR, hconv_l⟩
  have hlim : SEQ_4.lowerBound X = SEQ_2.lim s1 := (SEQ_2.def7 hs1 hconv hlR).mpr hconv_l
  exact hlim ▸ hcl s1 hs1 hrng hconv

/-- `RCOMP_1:14`: a nonempty compact subset of `REAL` contains its `upperBound` and `lowerBound`. -/
theorem th14 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hne : X ≠ ∅) (hcomp : isCompact X) :
    SEQ_4.upperBound X ∈ X ∧ SEQ_4.lowerBound X ∈ X := by
  have hcl := th8 hX hcomp
  have hb := th10 hX hcomp
  exact ⟨th12 hX hne hcl hb.2, th13 hX hne hcl hb.1⟩

/-- `RCOMP_1:15`: a compact interval-convex subset of `REAL` is a closed interval `[.p, g.]`. -/
theorem th15 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hcomp : isCompact X)
    (hconv : ∀ g1 g2, g1 ∈ X → g2 ∈ X → XXREAL_1.closedInt g1 g2 ⊆ X) :
    ∃ p g, XREAL_0.isReal p ∧ XREAL_0.isReal g ∧ X = XXREAL_1.closedInt p g := by
  by_cases hne : X = ∅
  · refine ⟨FUNCT_3.one, ∅, one_isReal, zero_isReal, ?_⟩
    rw [hne]; apply TARSKI.th1; intro z
    constructor
    · intro h; exact ((XBOOLE_0.empty_iff z).mp h).elim
    · intro h
      have hzR := closedInt_subset_REAL one_isReal zero_isReal z h
      obtain ⟨h1, h2⟩ := (XXREAL_1.th1 (re hzR)).mp h
      exact (lt_asymm_r zero_isReal one_isReal zero_lt_one ⟨le_trans_r one_isReal hzR zero_isReal h1 h2, Ne.symm zero_lt_one.2⟩).elim
  · obtain ⟨huX, hlX⟩ := th14 hX hne hcomp
    refine ⟨SEQ_4.lowerBound X, SEQ_4.upperBound X, hX _ hlX, hX _ huX, ?_⟩
    apply TARSKI.th1; intro z
    constructor
    · intro hz
      exact (XXREAL_1.th1 (re (hX z hz))).mpr
        ⟨XXREAL_2.th3 (fun w hw => re (hX w hw)) hz, XXREAL_2.th4 (fun w hw => re (hX w hw)) hz⟩
    · intro hz; exact hconv _ _ hlX huX z hz

-- ============================================================================
-- Open sets and Neighbourhoods (Def6, Registrations, Th16–Th23)
-- ============================================================================

/-- Registration (`RCOMP_1` before `Def6`): existence of an open subset of `REAL`. -/
theorem exists_open_subset_REAL : ∃ X : TarskiSet.{u}, X ⊆ NUMBERS.REAL ∧ isOpen X :=
  ⟨XXREAL_1.openInt ∅ FUNCT_3.one, openInt_subset_REAL (re zero_isReal) (re one_isReal), th7 zero_isReal one_isReal⟩

/-- `RCOMP_1:def 6` (`Def6`): `N` is a `Neighbourhood of r`. -/
def isNeighbourhood (r N : TarskiSet.{u}) : Prop :=
  N ⊆ NUMBERS.REAL ∧ ∃ g, XREAL_0.isReal g ∧ (∅ : TarskiSet.{u}) <ᵉ g ∧
    N = XXREAL_1.openInt (r -ᶜ g) (r +ᶜ g)

/-- Existence of a `Neighbourhood of r`. -/
theorem exists_neighbourhood {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ N, isNeighbourhood r N :=
  ⟨XXREAL_1.openInt (r -ᶜ FUNCT_3.one) (r +ᶜ FUNCT_3.one),
    openInt_subset_REAL (re (XREAL_0.sub_isReal hr one_isReal)) (re (XREAL_0.add_isReal hr one_isReal)),
    FUNCT_3.one, one_isReal, zero_lt_one, rfl⟩

/-- Registration (`RCOMP_1` after `Def6`): every `Neighbourhood of r` is open. -/
theorem neighbourhood_isOpen {r N : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hN : isNeighbourhood r N) : isOpen N := by
  obtain ⟨_, g, hg, _, rfl⟩ := hN
  exact th7 (XREAL_0.sub_isReal hr hg) (XREAL_0.add_isReal hr hg)

/-- `RCOMP_1:16`: `r ∈ N` for every `Neighbourhood of r`. -/
theorem th16 {r N : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hN : isNeighbourhood r N) : r ∈ N := by
  obtain ⟨_, g, hg, hg0, rfl⟩ := hN
  rw [th1 hr hr hg, XCMPLX_1.th14 (rc hr), COMPLEX1.th44]
  exact hg0

/-- `RCOMP_1:17`: intersection of two neighbourhoods of `r` contains a neighbourhood of `r`. -/
theorem th17 {r N1 N2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hN1 : isNeighbourhood r N1) (hN2 : isNeighbourhood r N2) :
    ∃ N, isNeighbourhood r N ∧ N ⊆ N1 ∧ N ⊆ N2 := by
  obtain ⟨_, g1, hg1, hg10, rfl⟩ := hN1
  obtain ⟨_, g2, hg2, hg20, rfl⟩ := hN2
  let g := XXREAL_0.min g1 g2
  have hgR : XREAL_0.isReal g := by
    rcases XXREAL_0.th15 g1 g2 with h | h <;> rw [show g = _ from h] <;> assumption
  have hg0 : (∅ : TarskiSet.{u}) <ᵉ g := by
    rcases XXREAL_0.th15 g1 g2 with h | h <;> rw [show g = _ from h] <;> assumption
  have hle1 : g ≤ᵉ g1 := XXREAL_0.th17 (re hg1) (re hg2)
  have hle2 : g ≤ᵉ g2 := by
    unfold g XXREAL_0.min; by_cases h : g1 ≤ᵉ g2
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact XXREAL_0.le_refl (re hg2)
  refine ⟨XXREAL_1.openInt (r -ᶜ g) (r +ᶜ g),
    ⟨openInt_subset_REAL (re (XREAL_0.sub_isReal hr hgR)) (re (XREAL_0.add_isReal hr hgR)), g, hgR, hg0, rfl⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · have hzR := openInt_subset_REAL (re (XREAL_0.sub_isReal hr hgR)) (re (XREAL_0.add_isReal hr hgR)) z hz
    have hlt := (th1 hzR hr hgR).mp hz
    exact (th1 hzR hr hg1).mpr (lt_of_lt_of_le_r (COMPLEX1.cabs_isReal (z -ᶜ r)) hgR hg1 hlt hle1)
  · have hzR := openInt_subset_REAL (re (XREAL_0.sub_isReal hr hgR)) (re (XREAL_0.add_isReal hr hgR)) z hz
    have hlt := (th1 hzR hr hgR).mp hz
    exact (th1 hzR hr hg2).mpr (lt_of_lt_of_le_r (COMPLEX1.cabs_isReal (z -ᶜ r)) hgR hg2 hlt hle2)

/-- `RCOMP_1:18` (`Th18`): every point of an open subset `X ⊆ REAL` has a neighbourhood inside `X`. -/
theorem th18 {X r : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hopen : isOpen X) (hr : r ∈ X) :
    ∃ N, isNeighbourhood r N ∧ N ⊆ X := by
  have hrR := hX r hr
  refine Classical.byContradiction fun hno => ?_
  have hstep : ∀ n, n ∈ NUMBERS.NAT → ∃ x, x ∈ SUBSET_1.compl NUMBERS.REAL X ∧
      COMPLEX1.cabs (x -ᶜ r) <ᵉ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one) := by
    intro n hn
    have hnN := mem_NAT_nat hn
    have hn1R := nat_isReal (NAT_1.add_isNatural hnN one_isNatural)
    have hn10 : (∅ : TarskiSet.{u}) <ᵉ n +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (rc (nat_isReal hnN)) (rc one_isReal)]
      exact lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal (nat_isReal hnN)) zero_lt_one (NAT_1.th11 one_isNatural hnN)
    have hepsR := XREAL_0.div_isReal one_isReal hn1R
    have heps0 := XREAL_1.th139 one_isReal hn1R zero_lt_one hn10
    let N := XXREAL_1.openInt (r -ᶜ (FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one))) (r +ᶜ (FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)))
    have hN_sub : N ⊆ NUMBERS.REAL :=
      openInt_subset_REAL (re (XREAL_0.sub_isReal hrR hepsR)) (re (XREAL_0.add_isReal hrR hepsR))
    have hN_nb : isNeighbourhood r N := ⟨hN_sub, _, hepsR, heps0, rfl⟩
    have hnot_sub : ¬ (N ⊆ X) := fun hs => hno ⟨N, hN_nb, hs⟩
    refine Classical.byContradiction fun hall => hnot_sub fun x hx => ?_
    have hxR := hN_sub x hx
    exact Classical.byContradiction fun hxnot =>
      hall ⟨x, (XBOOLE_0.def5 _ _ _).mpr ⟨hxR, hxnot⟩, (th1 hxR hrR hepsR).mp hx⟩
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    letI := Classical.propDecidable (n ∈ NUMBERS.NAT)
    if hn : n ∈ NUMBERS.NAT then Classical.choose (hstep n hn) else ∅
  obtain ⟨s1, hs1, happ⟩ := mkRealSeq (F := F) fun n hn => by
    unfold F; rw [dite_eq_left hn]; exact ((XBOOLE_0.def5 _ _ _).mp (Classical.choose_spec (hstep n hn)).1).1
  have hrng : RELAT_1.rng s1 ⊆ SUBSET_1.compl NUMBERS.REAL X := fun y hy => by
    obtain ⟨n, hnd, rfl⟩ := (FUNCT_1.def3 hs1.1.1.2).mp hy
    have hnN : n ∈ NUMBERS.NAT := (seq_dom hs1) ▸ hnd
    rw [happ n hnN]; unfold F; rw [dite_eq_left hnN]; exact (Classical.choose_spec (hstep n hnN)).1
  have hconv_r : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s1 m -ᶜ r) <ᵉ p := by
    intro p hp hp0
    obtain ⟨N, hN, hNgt⟩ := SEQ_4.th3 (XREAL_0.div_isReal one_isReal hp)
    refine ⟨N, hN, fun m hm hNm => ?_⟩
    have hm_in := nat_mem_NAT hm
    have hm1R := nat_isReal (NAT_1.add_isNatural hm one_isNatural)
    have hgt1 : FUNCT_3.one /ᶜ p <ᵉ m +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hm) hm1R
        (lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hN) (nat_isReal hm) hNgt hNm)
        (NAT_1.th11 hm one_isNatural)
    have hinv_lt : FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) <ᵉ p := by
      have h := XREAL_1.th88 (XREAL_0.div_isReal one_isReal hp) hm1R (XREAL_1.th139 one_isReal hp zero_lt_one hp0) hgt1
      rwa [← one_div_eq_inv hm1R, ← one_div_eq_inv (XREAL_0.div_isReal one_isReal hp), XCMPLX_1.th56 (rc hp)] at h
    have hclose : COMPLEX1.cabs (FUNCT_1.apply s1 m -ᶜ r) <ᵉ FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) := by
      rw [happ m hm_in]; unfold F; rw [dite_eq_left hm_in]; exact (Classical.choose_spec (hstep m hm_in)).2
    exact lt_trans_r (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 m -ᶜ r))
      (XREAL_0.div_isReal one_isReal hm1R) hp hclose hinv_lt
  have hconv : COMSEQ_2.isConvergent s1 := (SEQ_2.def6 hs1).mpr ⟨r, hrR, hconv_r⟩
  have hlim : r = SEQ_2.lim s1 := (SEQ_2.def7 hs1 hconv hrR).mpr hconv_r
  have hr_compl : r ∈ SUBSET_1.compl NUMBERS.REAL X := hlim ▸ hopen s1 hs1 hrng hconv
  exact ((XBOOLE_0.def5 _ _ _).mp hr_compl).2 hr

/-- `RCOMP_1:19`: every point `r` of an open subset `X ⊆ REAL` has `g > 0` with `].r - g, r + g.[ ⊆ X`. -/
theorem th19 {X r : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hopen : isOpen X) (hr : r ∈ X) :
    ∃ g, XREAL_0.isReal g ∧ (∅ : TarskiSet.{u}) <ᵉ g ∧ XXREAL_1.openInt (r -ᶜ g) (r +ᶜ g) ⊆ X := by
  obtain ⟨N, ⟨_, g, hg, hg0, rfl⟩, hsub⟩ := th18 hX hopen hr
  exact ⟨g, hg, hg0, hsub⟩

/-- `RCOMP_1:20`: if every point of `X ⊆ REAL` has a neighbourhood in `X`, then `X` is open. -/
theorem th20 {X : TarskiSet.{u}} (_hX : X ⊆ NUMBERS.REAL)
    (hnb : ∀ r, r ∈ X → ∃ N, isNeighbourhood r N ∧ N ⊆ X) : isOpen X := by
  intro s1 hs1 hrng hconv
  have hlimR := SEQ_2.lim_isReal hs1 hconv
  refine (XBOOLE_0.def5 _ _ _).mpr ⟨hlimR, fun hmem => ?_⟩
  obtain ⟨N, ⟨_, g, hg, hg0, rfl⟩, hsub⟩ := hnb (SEQ_2.lim s1) hmem
  obtain ⟨k, hk, hclose⟩ := ((SEQ_2.def7 hs1 hconv hlimR).mp rfl) g hg hg0
  have hk_in := nat_mem_NAT hk
  have hlt := hclose k hk (XXREAL_0.le_refl (re (nat_isReal hk)))
  have hsk_in_X : FUNCT_1.apply s1 k ∈ X :=
    hsub _ ((th1 (realSeq_apply_isReal hs1 hk_in) hlimR hg).mpr hlt)
  exact ((XBOOLE_0.def5 _ _ _).mp (hrng _ (realSeq_apply_mem_rng hs1 hk_in))).2 hsk_in_X

/-- `RCOMP_1:21` (`Th21`): an open bounded-above subset of `REAL` does not contain its `upperBound`. -/
theorem th21 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hopen : isOpen X)
    (_hba : XXREAL_2.isBoundedAbove X) : SEQ_4.upperBound X ∉ X := by
  intro hmem
  have huR := hX _ hmem
  obtain ⟨g, hg, hg0, hsub⟩ := th19 hX hopen hmem
  have hg2R : XREAL_0.isReal (g /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hg two_isReal
  have hg20 : (∅ : TarskiSet.{u}) <ᵉ g /ᶜ XCMPLX_1.two := XREAL_1.th215 hg hg0
  let x := SEQ_4.upperBound X +ᶜ (g /ᶜ XCMPLX_1.two)
  have hxR := XREAL_0.add_isReal huR hg2R
  have hx_in : x ∈ X := by
    apply hsub; rw [th1 hxR huR hg, add_sub_left_c huR hg2R, COMPLEX1.th43 hg2R hg20.1]
    exact XREAL_1.th216 hg hg0
  have hx_le : x ≤ᵉ SEQ_4.upperBound X := XXREAL_2.th4 (fun z hz => re (hX z hz)) hx_in
  have hu_lt : SEQ_4.upperBound X <ᵉ x :=
    XREAL_1.th29 hg2R huR hg20
  exact lt_asymm_r huR hxR hu_lt ⟨hx_le, Ne.symm hu_lt.2⟩

/-- `RCOMP_1:22` (`Th22`): an open bounded-below subset of `REAL` does not contain its `lowerBound`. -/
theorem th22 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hopen : isOpen X)
    (_hbb : XXREAL_2.isBoundedBelow X) : SEQ_4.lowerBound X ∉ X := by
  intro hmem
  have hlR := hX _ hmem
  obtain ⟨g, hg, hg0, hsub⟩ := th19 hX hopen hmem
  have hg2R : XREAL_0.isReal (g /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hg two_isReal
  have hg20 : (∅ : TarskiSet.{u}) <ᵉ g /ᶜ XCMPLX_1.two := XREAL_1.th215 hg hg0
  let x := SEQ_4.lowerBound X -ᶜ (g /ᶜ XCMPLX_1.two)
  have hxR := XREAL_0.sub_isReal hlR hg2R
  have hx_in : x ∈ X := by
    apply hsub; rw [th1 hxR hlR hg]
    have hdiff : x -ᶜ SEQ_4.lowerBound X = -ᶜ (g /ᶜ XCMPLX_1.two) := by
      show (SEQ_4.lowerBound X -ᶜ (g /ᶜ XCMPLX_1.two)) -ᶜ SEQ_4.lowerBound X = -ᶜ (g /ᶜ XCMPLX_1.two)
      rw [sub_sub_swap hlR hg2R hlR, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def6 (rc hlR), XCMPLX_0.add_comm (rc zero_isReal) (rc (XREAL_0.neg_isReal hg2R)), add_zero_r (XREAL_0.neg_isReal hg2R)]
    rw [hdiff, COMPLEX1.th52 (rc hg2R), COMPLEX1.th43 hg2R hg20.1]
    exact XREAL_1.th216 hg hg0
  have hx_ge : SEQ_4.lowerBound X ≤ᵉ x := XXREAL_2.th3 (fun z hz => re (hX z hz)) hx_in
  have hx_lt : x <ᵉ SEQ_4.lowerBound X := XREAL_1.th44 hg2R hlR hg20
  exact lt_asymm_r hxR hlR hx_lt ⟨hx_ge, Ne.symm hx_lt.2⟩

/-- `RCOMP_1:23`: an open real-bounded interval-convex subset of `REAL` is an open interval `].p, g.[`. -/
theorem th23 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL) (hopen : isOpen X)
    (hb : XXREAL_2.isRealBounded X)
    (hconv : ∀ g1 g2, g1 ∈ X → g2 ∈ X → XXREAL_1.closedInt g1 g2 ⊆ X) :
    ∃ p g, XREAL_0.isReal p ∧ XREAL_0.isReal g ∧ X = XXREAL_1.openInt p g := by
  by_cases hne : X = ∅
  · refine ⟨∅, ∅, zero_isReal, zero_isReal, ?_⟩
    rw [hne]; apply TARSKI.th1; intro z
    constructor
    · intro h; exact ((XBOOLE_0.empty_iff z).mp h).elim
    · intro h
      have hzR := openInt_subset_REAL (re zero_isReal) (re zero_isReal) z h
      obtain ⟨h1, h2⟩ := (XXREAL_1.th4 (re hzR)).mp h
      exact (lt_asymm_r zero_isReal hzR h1 h2).elim
  · have hlR := XXREAL_2.th15 hX hne hb.1
    have huR := XXREAL_2.th16 hX hne hb.2
    refine ⟨SEQ_4.lowerBound X, SEQ_4.upperBound X, hlR, huR, ?_⟩
    apply TARSKI.th1; intro z
    constructor
    · intro hz
      have hzR := hX z hz
      have h1 : SEQ_4.lowerBound X ≤ᵉ z := XXREAL_2.th3 (fun w hw => re (hX w hw)) hz
      have h2 : z ≤ᵉ SEQ_4.upperBound X := XXREAL_2.th4 (fun w hw => re (hX w hw)) hz
      refine (XXREAL_1.th4 (re hzR)).mpr ⟨⟨h1, fun heq => th22 hX hopen hb.1 (heq ▸ hz)⟩,
        ⟨h2, fun heq => th21 hX hopen hb.2 (heq ▸ hz)⟩⟩
    · intro hz
      have hzR := openInt_subset_REAL (re hlR) (re huR) z hz
      obtain ⟨h1, h2⟩ := (XXREAL_1.th4 (re hzR)).mp hz
      have hd1R := XREAL_0.sub_isReal hzR hlR
      have hd10 := XREAL_1.th50 hlR hzR h1
      obtain ⟨g1, hg1X, hg1lt⟩ := SEQ_4.inf_approx hX hne hb.1 _ hd1R hd10
      have hg1_lt_z : g1 <ᵉ z := by
        rwa [XCMPLX_0.add_comm (rc hlR) (rc hd1R), sub_add_c hzR hlR] at hg1lt
      have hd2R := XREAL_0.sub_isReal huR hzR
      have hd20 := XREAL_1.th50 hzR huR h2
      obtain ⟨g2, hg2X, hg2gt⟩ := SEQ_4.sup_approx hX hne hb.2 _ hd2R hd20
      have hz_lt_g2 : z <ᵉ g2 := by
        rwa [XCMPLX_1.th18 (rc huR) (rc hzR)] at hg2gt
      exact hconv g1 g2 hg1X hg2X z ((XXREAL_1.th1 (re hzR)).mpr ⟨hg1_lt_z.1, hz_lt_g2.1⟩)

end RCOMP_1
