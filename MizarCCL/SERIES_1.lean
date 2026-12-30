module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NEWTON
public import MizarCCL.PBOOLE
public import MizarCCL.MEMBERED
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.RECDEF_1
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4
public import MizarCCL.PREPOWER
public import MizarCCL.POWER

/-!
# SERIES_1 — Series

Lean 4 translation of Mizar MML article `SERIES_1` (Series, by Konrad Raczkowski and
Andrzej Nędzusiak).

- 42 theorems (`th1`–`th42`, 0 canceled)
- 6 definitions (`PartialSums`, `isSummable`, `Sum`, `isAbsolutelySummable`, `SumN`, `SumNM`)
- 3 redefinitions (`add_isSequence`, `PartialSums_isRealSequence`, `nat_toPower_mem_NAT`)
- 3 registrations (`PartialSums_isRealValued`, `nat_toPower_isNatural`, `absolutelySummable_isSummable`)
- 0 schemes
-/

@[expose] public section

namespace SERIES_1

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

-- ============================================================================
-- Private helpers
-- ============================================================================

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn))

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 (∅ : TarskiSet.{u})).mpr NUMBERS.zero_mem_NAT

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  nat_isReal zero_isNatural

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
  apply TARSKI.th1; intro x; constructor
  · intro hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  nat_isReal one_isNatural

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  nat_isReal two_isNatural

private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_NAT_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  nat_isReal (mem_NAT_nat hn)

private theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (XREAL_0.def1 (∅ : TarskiSet.{u})).mp zero_isReal)

private theorem COMPLEX_ne_empty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (XCMPLX_0.def2 (∅ : TarskiSet.{u})).mp (rc zero_isReal))

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
  exact (XBOOLE_0.empty_iff ∅).mp (h ▸ hmem)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.nat_nonneg one_isNatural, Ne.symm one_ne_zero⟩

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]
  exact XREAL_1.th34 one_isReal one_isReal zero_lt_one.1 zero_lt_one

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem one_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rc one_isReal) (rc ha), mul_one_r ha]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem zero_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rc zero_isReal) (rc ha), mul_zero_r ha]

private theorem mul_two_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ XCMPLX_1.two = a +ᶜ a := by
  rw [two_eq_one_add_one, XCMPLX_1.th8 (rc ha) (rc one_isReal) (rc one_isReal), mul_one_r ha]

private theorem two_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_1.two *ᶜ a = a +ᶜ a := by
  rw [XCMPLX_0.mul_comm (rc two_isReal) (rc ha), mul_two_r ha]

private theorem neg_zero_r : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h : (∅ : TarskiSet.{u}) +ᶜ (-ᶜ ∅) = ∅ := XCMPLX_0.def6 (rc zero_isReal)
  rwa [zero_add_r (XREAL_0.neg_isReal zero_isReal)] at h

private theorem sub_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.def8, neg_zero_r, add_zero_r ha]

private theorem sub_self_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ a = ∅ :=
  XCMPLX_1.th14 (rc ha)

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (XREAL_0.real_isExtReal ha)

private theorem le_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) hab hbc

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun heq => hbc.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) hbc.1 (heq ▸ hab))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc, fun heq => hab.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) hab.1 (heq ▸ hbc))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le_r ha hb hc hab hbc.1

private theorem le_total_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb)

private theorem not_lt_of_le_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) : ¬ (b <ᵉ a) :=
  fun hba => hba.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal ha) hba.1 hab)

private theorem not_le_of_lt_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a <ᵉ b) : ¬ (b ≤ᵉ a) :=
  fun hba => hab.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) hab.1 hba)

private theorem le_of_not_lt_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : ¬ (b <ᵉ a)) : a ≤ᵉ b := by
  rcases le_total_r ha hb with hab | hba
  · exact hab
  · by_cases heq : b = a
    · exact heq ▸ le_refl_r hb
    · exact False.elim (h ⟨hba, heq⟩)

private theorem lt_of_not_le_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : ¬ (b ≤ᵉ a)) : a <ᵉ b := by
  rcases le_total_r ha hb with hab | hba
  · exact ⟨hab, fun heq => h (heq ▸ le_refl_r ha)⟩
  · exact False.elim (h hba)

private theorem realSeq_dom {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.dom s = NUMBERS.NAT := hs.2.1 REAL_ne_empty

private theorem realSeq_apply_isReal {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    XREAL_0.isReal (FUNCT_1.apply s n) :=
  SEQ_1.isRealSequence_apply_isReal hs

private theorem isSeq_rng_sub {X s : TarskiSet.{u}} (hs : NAT_1.isSequence X s) :
    RELAT_1.rng s ⊆ X := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
  have hpair : pair x (FUNCT_1.apply s x) ∈ s := (FUNCT_1.th1 hs.1.1.2).mpr ⟨hx, rfl⟩
  exact (ZFMISC_1.th87.mp (hs.1.2 _ hpair)).2

private theorem mkIsSeq {X f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = NUMBERS.NAT) (hrng : RELAT_1.rng f ⊆ X) :
    NAT_1.isSequence X f := by
  have h := FUNCT_2.th2 hf hrng
  rw [hdom] at h
  exact h

private theorem realSeq_rng_sub {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.rng s ⊆ NUMBERS.REAL :=
  isSeq_rng_sub hs

private theorem realSeq_isRealValued {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    VALUED_0.isRealValued s :=
  (VALUED_0.def3 s).mpr (realSeq_rng_sub hs)

private theorem realSeq_isComplexValued {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    VALUED_0.isComplexValued s :=
  VALUED_0.realValued_isComplexValued (realSeq_isRealValued hs)

private theorem realSeq_isManySortedSet {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    PBOOLE.isManySortedSet NUMBERS.NAT s :=
  ⟨hs.1.1, realSeq_dom hs⟩

private theorem mkRealSeq {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ n, n ∈ NUMBERS.NAT → XREAL_0.isReal (F n)) :
    ∃ s, SEQ_1.isRealSequence s ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = F n :=
  SEQ_1.sch_ExRealSeq F hF

private theorem shift_isRealSeq {s k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hk : ORDINAL1.isNatural k) : SEQ_1.isRealSequence (NAT_1.shift s k) :=
  NAT_1.shift_isSequence REAL_ne_empty hs hk

private theorem shift_isConvergent {s k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hk : ORDINAL1.isNatural k) (hc : COMSEQ_2.isConvergent s) :
    COMSEQ_2.isConvergent (NAT_1.shift s k) :=
  SEQ_4.th16 hs (shift_isRealSeq hs hk) (VALUED_0.shift_isSubsequence REAL_ne_empty hs hk) hc

private theorem fadd_isRealSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) :
    SEQ_1.isRealSequence (VALUED_1.fadd s1 s2) := by
  have hfun := VALUED_1.fadd_isFunction s1 s2
  have hdom : RELAT_1.dom (VALUED_1.fadd s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, realSeq_dom hs1, realSeq_dom hs2]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrng : RELAT_1.rng (VALUED_1.fadd s1 s2) ⊆ NUMBERS.REAL :=
    (VALUED_0.def3 _).mp (VALUED_1.fadd_isRealValued hs1.1.1 (realSeq_isRealValued hs1) hs2.1.1 (realSeq_isRealValued hs2))
  exact mkIsSeq hfun hdom hrng

private theorem fsub_isRealSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) :
    SEQ_1.isRealSequence (VALUED_1.fsub s1 s2) := by
  have hfun := VALUED_1.fsub_isFunction s1 s2
  have hdom : RELAT_1.dom (VALUED_1.fsub s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.th12, realSeq_dom hs1, realSeq_dom hs2]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrng : RELAT_1.rng (VALUED_1.fsub s1 s2) ⊆ NUMBERS.REAL := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.th13 hs2.1.1 (realSeq_isComplexValued hs2) hx]
    exact (XREAL_0.def1 _).mp (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs2))
  exact mkIsSeq hfun hdom hrng

private theorem smul_isRealSeq {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hs : SEQ_1.isRealSequence s) : SEQ_1.isRealSequence (VALUED_1.smul r s) := by
  have hfun := VALUED_1.smul_isFunction r s
  have hdom : RELAT_1.dom (VALUED_1.smul r s) = NUMBERS.NAT := by
    rw [VALUED_1.def5_dom, realSeq_dom hs]
  have hrng : RELAT_1.rng (VALUED_1.smul r s) ⊆ NUMBERS.REAL :=
    (VALUED_0.def3 _).mp (VALUED_1.smul_isRealValued hr hs.1.1 (realSeq_isRealValued hs))
  exact mkIsSeq hfun hdom hrng

private theorem fabs_isRealSeq {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    SEQ_1.isRealSequence (VALUED_1.fabs s) := by
  have hfun := VALUED_1.fabs_isFunction s
  have hdom : RELAT_1.dom (VALUED_1.fabs s) = NUMBERS.NAT := by
    rw [VALUED_1.def11_dom, realSeq_dom hs]
  have hrng : RELAT_1.rng (VALUED_1.fabs s) ⊆ NUMBERS.REAL :=
    (VALUED_0.def3 _).mp (VALUED_1.fabs_isRealValued s)
  exact mkIsSeq hfun hdom hrng

private theorem fadd_apply {s1 s2 n : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fadd s1 s2) n = FUNCT_1.apply s1 n +ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def1_apply (realSeq_dom (fadd_isRealSeq hs1 hs2) ▸ hn)

private theorem fsub_apply {s1 s2 n : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fsub s1 s2) n = FUNCT_1.apply s1 n -ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.th13 hs2.1.1 (realSeq_isComplexValued hs2) (realSeq_dom (fsub_isRealSeq hs1 hs2) ▸ hn)

private theorem smul_apply {r s n : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.smul r s) n = r *ᶜ FUNCT_1.apply s n :=
  VALUED_1.def5_apply (realSeq_dom (smul_isRealSeq hr hs) ▸ hn)

private theorem fabs_apply {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fabs s) n = COMPLEX1.cabs (FUNCT_1.apply s n) :=
  VALUED_1.def11_apply (realSeq_dom (fabs_isRealSeq hs) ▸ hn)

private theorem const_conv {s c : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hc : XREAL_0.isReal c)
    (hval : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = c) :
    COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = c := by
  have hconv : COMSEQ_2.isConvergent s := (SEQ_2.def6 hs).mpr ⟨c, hc, fun p _ hp =>
    ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
      rw [hval m hm, sub_self_r hc, COMPLEX1.th44]; exact hp⟩⟩
  refine ⟨hconv, ((SEQ_2.def7 hs hconv hc).mpr fun p _ hp =>
    ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
      rw [hval m hm, sub_self_r hc, COMPLEX1.th44]; exact hp⟩).symm⟩

-- ============================================================================
-- Theorems 1–3: Convergence of a^(n+1) to 0 for |a| < 1
-- ============================================================================

/-- `SERIES_1:1` (`Th1`): If `0 < a < 1` and `s.n = a to_power (n+1)`, then `s` converges to `0`. -/
theorem th1 {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hs : SEQ_1.isRealSequence s)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a <ᵉ FUNCT_3.one)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = POWER.toPower a (n +ᶜ FUNCT_3.one)) :
    COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = ∅ := by
  have hbR : XREAL_0.isReal (FUNCT_3.one /ᶜ a) := XREAL_0.div_isReal one_isReal ha
  have hb_gt1 : FUNCT_3.one <ᵉ FUNCT_3.one /ᶜ a := by
    have h := XREAL_1.th74 ha one_isReal ha ha0 ha1
    rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
  let p : TarskiSet.{u} := FUNCT_3.one /ᶜ a -ᶜ FUNCT_3.one
  have hpR : XREAL_0.isReal p := XREAL_0.sub_isReal hbR one_isReal
  have hp_pos : (∅ : TarskiSet.{u}) <ᵉ p := XREAL_1.th50 one_isReal hbR hb_gt1
  have hb_eq : FUNCT_3.one /ᶜ a = FUNCT_3.one +ᶜ p := by
    dsimp only [p]
    rw [XCMPLX_0.add_comm (rc one_isReal) (rc hpR), XCMPLX_1.th27 (rc hbR) (rc one_isReal)]
  have hlim : ∀ ε, XREAL_0.isReal ε → (∅ : TarskiSet.{u}) <ᵉ ε →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ (∅ : TarskiSet.{u})) <ᵉ ε := by
    intro ε hεR hε0
    have hpe_pos : (∅ : TarskiSet.{u}) <ᵉ p *ᶜ ε := XREAL_1.th129 hpR hεR hp_pos hε0
    obtain ⟨n0, hn0, hn0_gt⟩ := SEQ_4.th3 (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hpR hεR))
    refine ⟨n0, hn0, fun m hm hle => ?_⟩
    have hmN := mem_NAT_nat hm
    have hm1N : ORDINAL1.isNatural (m +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hmN one_isNatural
    have hm1R := nat_isReal hm1N
    have hm1_pos : (∅ : TarskiSet.{u}) <ᵉ m +ᶜ FUNCT_3.one :=
      lt_of_le_of_lt_r zero_isReal (nat_isReal hmN) hm1R (NAT_1.nat_nonneg hmN)
        (XREAL_1.th29 one_isReal (nat_isReal hmN) zero_lt_one)
    have hsm_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply s m := by
      rw [happ m hm]; exact POWER.th34 ha hm1R ha0
    rw [sub_zero_r (realSeq_apply_isReal hs), COMPLEX1.th43 (realSeq_apply_isReal hs) hsm_pos.1, happ m hm]
    -- a^(m+1) = 1 / ((1/a)^(m+1))
    have hpow_inv : POWER.toPower a (m +ᶜ FUNCT_3.one) =
        FUNCT_3.one /ᶜ POWER.toPower (FUNCT_3.one /ᶜ a) (m +ᶜ FUNCT_3.one) := by
      rw [POWER.th31 one_isReal ha hm1R zero_lt_one ha0, POWER.th26 hm1R,
          XCMPLX_1.th56 (rc (POWER.toPower_isReal ha))]
    -- (1/a)^(m+1) = (1 + p)^(m+1) ≥ 1 + (m+1)*p > (m+1)*p
    have hbern : FUNCT_3.one +ᶜ (m +ᶜ FUNCT_3.one) *ᶜ p ≤ᵉ POWER.toPower (FUNCT_3.one /ᶜ a) (m +ᶜ FUNCT_3.one) := by
      rw [hb_eq, POWER.th41 (XREAL_0.add_isReal one_isReal hpR) hm1N]
      have hneg1 : -ᶜ FUNCT_3.one <ᵉ (∅ : TarskiSet.{u}) :=
        (XREAL_1.th58 (XREAL_0.neg_isReal one_isReal)).mpr
          (by rw [XCMPLX_0.neg_involutive (rc one_isReal)]; exact zero_lt_one)
      have hp_gt : -ᶜ FUNCT_3.one <ᵉ p :=
        lt_trans_r (XREAL_0.neg_isReal one_isReal) zero_isReal hpR hneg1 hp_pos
      exact PREPOWER.th16 hpR hm1N hp_gt
    have hm1p_lt : (m +ᶜ FUNCT_3.one) *ᶜ p <ᵉ POWER.toPower (FUNCT_3.one /ᶜ a) (m +ᶜ FUNCT_3.one) := by
      have h1 : (m +ᶜ FUNCT_3.one) *ᶜ p <ᵉ FUNCT_3.one +ᶜ (m +ᶜ FUNCT_3.one) *ᶜ p := by
        rw [XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.mul_isReal hm1R hpR))]
        exact XREAL_1.th29 one_isReal (XREAL_0.mul_isReal hm1R hpR) zero_lt_one
      exact lt_of_lt_of_le_r (XREAL_0.mul_isReal hm1R hpR)
        (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hm1R hpR))
        (POWER.toPower_isReal hbR) h1 hbern
    have hm1_gt : FUNCT_3.one /ᶜ (p *ᶜ ε) <ᵉ m +ᶜ FUNCT_3.one := by
      have h1 := lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hpR hεR))
        (mem_NAT_isReal hn0) (nat_isReal hmN) hn0_gt hle
      exact lt_trans_r (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hpR hεR))
        (nat_isReal hmN) hm1R h1 (XREAL_1.th29 one_isReal (nat_isReal hmN) zero_lt_one)
    have hinv_e_lt : FUNCT_3.one /ᶜ ε <ᵉ (m +ᶜ FUNCT_3.one) *ᶜ p := by
      have h1 := XREAL_1.th68 (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hpR hεR)) hm1R hpR hp_pos hm1_gt
      have hlhs : (FUNCT_3.one /ᶜ (p *ᶜ ε)) *ᶜ p = FUNCT_3.one /ᶜ ε := by
        rw [XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hpR hεR))) (rc hpR),
            XCMPLX_1.th74 (rc hpR) (rc one_isReal) (rc (XREAL_0.mul_isReal hpR hεR)),
            mul_one_r hpR, XCMPLX_0.mul_comm (rc hpR) (rc hεR)]
        have h := XCMPLX_1.th91 (rc one_isReal) (rc hεR) (rc hpR) (Ne.symm hp_pos.2)
        rw [one_mul_r hpR] at h
        exact h.symm
      rwa [hlhs] at h1
    have hden_gt : FUNCT_3.one /ᶜ ε <ᵉ POWER.toPower (FUNCT_3.one /ᶜ a) (m +ᶜ FUNCT_3.one) :=
      lt_trans_r (XREAL_0.div_isReal one_isReal hεR) (XREAL_0.mul_isReal hm1R hpR)
        (POWER.toPower_isReal hbR) hinv_e_lt hm1p_lt
    rw [hpow_inv]
    have hfin := XREAL_1.th88 (XREAL_0.div_isReal one_isReal hεR) (POWER.toPower_isReal hbR)
      (XREAL_1.th139 one_isReal hεR zero_lt_one hε0) hden_gt
    rw [← XCMPLX_1.th215 (rc (POWER.toPower_isReal hbR)),
        ← XCMPLX_1.th215 (rc (XREAL_0.div_isReal one_isReal hεR)),
        XCMPLX_1.th56 (rc hεR)] at hfin
    exact hfin
  have hconv : COMSEQ_2.isConvergent s := (SEQ_2.def6 hs).mpr ⟨∅, zero_isReal, hlim⟩
  exact ⟨hconv, ((SEQ_2.def7 hs hconv zero_isReal).mpr hlim).symm⟩

/-- `SERIES_1:2` (`Th2`): For every real `a` and natural `n`, `|a| to_power n = |a to_power n|`. -/
theorem th2 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n) :
    POWER.toPower (COMPLEX1.cabs a) n = COMPLEX1.cabs (POWER.toPower a n) := by
  refine NAT_1.sch_NatInd
    (P := fun k => POWER.toPower (COMPLEX1.cabs a) k = COMPLEX1.cabs (POWER.toPower a k)) ?_ ?_ n hn
  · rw [POWER.th24 (COMPLEX1.cabs_isReal a), POWER.th24 ha, COMPLEX1.th43 one_isReal zero_lt_one.1]
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    rw [POWER.th41 (COMPLEX1.cabs_isReal a) hk1, POWER.th41 ha hk1,
        NEWTON.th6 (rc (COMPLEX1.cabs_isReal a)) hk, NEWTON.th6 (rc ha) hk,
        COMPLEX1.th65 (rc (PREPOWER.pow_isReal ha hk)) (rc ha),
        ← POWER.th41 (COMPLEX1.cabs_isReal a) hk, ← POWER.th41 ha hk, ih]

/-- `SERIES_1:3` (`Th3`): If `|a| < 1` and `s.n = a to_power (n+1)`, then `s` converges to `0`. -/
theorem th3 {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hs : SEQ_1.isRealSequence s)
    (ha1 : COMPLEX1.cabs a <ᵉ FUNCT_3.one)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = POWER.toPower a (n +ᶜ FUNCT_3.one)) :
    COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = ∅ := by
  by_cases ha0 : a = ∅
  · refine const_conv hs zero_isReal fun n hn => ?_
    rw [happ n hn, ha0]
    have hn1N := NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural
    have hn1_ge1 : FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th7 zero_isReal (mem_NAT_isReal hn) one_isReal one_isReal
        (NAT_1.nat_nonneg (mem_NAT_nat hn)) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    rw [POWER.th41 zero_isReal hn1N, NEWTON.th11 hn1N hn1_ge1]
  · have habs_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs a :=
      (COMPLEX1.th47 (rc ha)).mp ha0
    obtain ⟨t, ht, ht_app⟩ := mkRealSeq (F := fun n => POWER.toPower (COMPLEX1.cabs a) (n +ᶜ FUNCT_3.one))
      (fun _ _ => POWER.toPower_isReal (COMPLEX1.cabs_isReal a))
    have ⟨ht_conv, ht_lim⟩ := th1 (COMPLEX1.cabs_isReal a) ht habs_pos ha1 ht_app
    have hlim : ∀ ε, XREAL_0.isReal ε → (∅ : TarskiSet.{u}) <ᵉ ε →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ (∅ : TarskiSet.{u})) <ᵉ ε := by
      intro ε hεR hε0
      obtain ⟨n0, hn0, hnm⟩ := ((SEQ_2.def7 ht ht_conv zero_isReal).mp ht_lim.symm) ε hεR hε0
      refine ⟨n0, hn0, fun m hm hle => ?_⟩
      have hm1N := NAT_1.add_isNatural (mem_NAT_nat hm) one_isNatural
      have h1 := hnm m hm hle
      rw [sub_zero_r (realSeq_apply_isReal ht), ht_app m hm,
          COMPLEX1.th43 (POWER.toPower_isReal (COMPLEX1.cabs_isReal a))
            (POWER.th34 (COMPLEX1.cabs_isReal a) (nat_isReal hm1N) habs_pos).1] at h1
      rw [sub_zero_r (realSeq_apply_isReal hs), happ m hm, ← th2 ha hm1N]
      exact h1
    have hconv : COMSEQ_2.isConvergent s := (SEQ_2.def6 hs).mpr ⟨∅, zero_isReal, hlim⟩
    exact ⟨hconv, ((SEQ_2.def7 hs hconv zero_isReal).mpr hlim).symm⟩

-- ============================================================================
-- Redefinition: s1 + s2 is a sequence of X for add-closed complex-membered X
-- ============================================================================

/-- Redefinition (`SERIES_1`): For a non-empty add-closed complex-membered set `X`,
the pointwise sum `s1 + s2` of two sequences of `X` is a sequence of `X`. -/
theorem add_isSequence {X s1 s2 : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hXadd : MEMBERED.isAddClosed X) (hXcmplx : MEMBERED.isComplexMembered X)
    (hs1 : NAT_1.isSequence X s1) (hs2 : NAT_1.isSequence X s2) :
    NAT_1.isSequence X (VALUED_1.fadd s1 s2) := by
  have hfun := VALUED_1.fadd_isFunction s1 s2
  have hdom : RELAT_1.dom (VALUED_1.fadd s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, hs1.2.1 hXne, hs2.2.1 hXne]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrng : RELAT_1.rng (VALUED_1.fadd s1 s2) ⊆ X := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.def1_apply hn]
    have hn_nat : n ∈ NUMBERS.NAT := hdom ▸ hn
    have hn1 : n ∈ RELAT_1.dom s1 := (hs1.2.1 hXne).symm ▸ hn_nat
    have hn2 : n ∈ RELAT_1.dom s2 := (hs2.2.1 hXne).symm ▸ hn_nat
    have hy1 : FUNCT_1.apply s1 n ∈ X := isSeq_rng_sub hs1 _ ((FUNCT_1.def3 hs1.1.1.2).mpr ⟨n, hn1, rfl⟩)
    have hy2 : FUNCT_1.apply s2 n ∈ X := isSeq_rng_sub hs2 _ ((FUNCT_1.def3 hs2.1.1.2).mpr ⟨n, hn2, rfl⟩)
    exact hXadd _ _ ((MEMBERED.def1 X).mp hXcmplx _ hy1) ((MEMBERED.def1 X).mp hXcmplx _ hy2) hy1 hy2
  exact mkIsSeq hfun hdom hrng

-- ============================================================================
-- Definition 1: Partial_Sums(s)
-- ============================================================================

theorem partialSums_exists {s : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet NUMBERS.NAT s) (hcv : VALUED_0.isComplexValued s) :
    ∃ f : TarskiSet.{u}, PBOOLE.isManySortedSet NUMBERS.NAT f ∧ VALUED_0.isComplexValued f ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = FUNCT_1.apply s (∅ : TarskiSet.{u}) ∧
      ∀ n, ORDINAL1.isNatural n →
        FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = FUNCT_1.apply f n +ᶜ FUNCT_1.apply s (n +ᶜ FUNCT_3.one) := by
  have hs_app_c : ∀ k, k ∈ NUMBERS.NAT → XCMPLX_0.isComplex (FUNCT_1.apply s k) := by
    intro k hk
    have hkdom : k ∈ RELAT_1.dom s := hs.2.symm ▸ hk
    have hy : FUNCT_1.apply s k ∈ RELAT_1.rng s := (FUNCT_1.def3 hs.1.2).mpr ⟨k, hkdom, rfl⟩
    exact (XCMPLX_0.def2 _).mpr ((VALUED_0.def1 s).mp hcv _ hy)
  have hA : FUNCT_1.apply s (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX :=
    (XCMPLX_0.def2 _).mp (hs_app_c ∅ NUMBERS.zero_mem_NAT)
  obtain ⟨f, hf, h0, hstep⟩ := RECDEF_1.sch_RecExD COMPLEX_ne_empty hA
    (fun n x y => y = x +ᶜ FUNCT_1.apply s (n +ᶜ FUNCT_3.one))
    (fun n hn x hx => by
      have hxC : XCMPLX_0.isComplex x := (XCMPLX_0.def2 x).mpr hx
      have hsC := hs_app_c (n +ᶜ FUNCT_3.one) (nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural))
      exact ⟨x +ᶜ FUNCT_1.apply s (n +ᶜ FUNCT_3.one),
        (XCMPLX_0.def2 _).mp (XCMPLX_0.add_isComplex hxC hsC), rfl⟩)
  exact ⟨f, ⟨hf.1.1, hf.2.1 COMPLEX_ne_empty⟩, (VALUED_0.def1 f).mpr (isSeq_rng_sub hf), h0, hstep⟩

/-- `SERIES_1:def 1` (`Def1`): `Partial_Sums(s)`, the sequence of partial sums of `s`. -/
noncomputable def PartialSums (s : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (PBOOLE.isManySortedSet NUMBERS.NAT s ∧ VALUED_0.isComplexValued s)
  if h : PBOOLE.isManySortedSet NUMBERS.NAT s ∧ VALUED_0.isComplexValued s then
    Classical.choose (partialSums_exists h.1 h.2)
  else ∅

/-- Specification `SERIES_1:def 1` for `PartialSums`. -/
theorem def1 {s : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet NUMBERS.NAT s) (hcv : VALUED_0.isComplexValued s) :
    PBOOLE.isManySortedSet NUMBERS.NAT (PartialSums s) ∧
    VALUED_0.isComplexValued (PartialSums s) ∧
    FUNCT_1.apply (PartialSums s) (∅ : TarskiSet.{u}) = FUNCT_1.apply s (∅ : TarskiSet.{u}) ∧
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (PartialSums s) (n +ᶜ FUNCT_3.one) =
        FUNCT_1.apply (PartialSums s) n +ᶜ FUNCT_1.apply s (n +ᶜ FUNCT_3.one) := by
  unfold PartialSums; rw [dite_eq_left ⟨hs, hcv⟩]
  exact Classical.choose_spec (partialSums_exists hs hcv)

/-- Uniqueness of `PartialSums` (`SERIES_1:def 1`). -/
theorem def1_unique {s f : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet NUMBERS.NAT s) (hcv : VALUED_0.isComplexValued s)
    (hf : PBOOLE.isManySortedSet NUMBERS.NAT f)
    (h0 : FUNCT_1.apply f (∅ : TarskiSet.{u}) = FUNCT_1.apply s (∅ : TarskiSet.{u}))
    (hstep : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = FUNCT_1.apply f n +ᶜ FUNCT_1.apply s (n +ᶜ FUNCT_3.one)) :
    f = PartialSums s := by
  obtain ⟨hps, _, hps0, hps_step⟩ := def1 hs hcv
  refine FUNCT_1.th2 hf.1 hps.1 (hf.2.trans hps.2.symm) fun n hn => ?_
  have hnN := mem_NAT_nat (hf.2 ▸ hn)
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_1.apply f k = FUNCT_1.apply (PartialSums s) k) ?_ ?_ n hnN
  · rw [h0, hps0]
  · intro k hk ih
    rw [hstep k hk, hps_step k hk, ih]

/-- Registration (`SERIES_1`): `Partial_Sums s` is real-valued when `s` is real-valued. -/
theorem PartialSums_isRealValued {s : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet NUMBERS.NAT s) (hrv : VALUED_0.isRealValued s) :
    VALUED_0.isRealValued (PartialSums s) := by
  have hcv := VALUED_0.realValued_isComplexValued hrv
  obtain ⟨hps, _, hps0, hps_step⟩ := def1 hs hcv
  have hs_real : ∀ k, k ∈ NUMBERS.NAT → XREAL_0.isReal (FUNCT_1.apply s k) := by
    intro k hk
    have hy : FUNCT_1.apply s k ∈ RELAT_1.rng s := (FUNCT_1.def3 hs.1.2).mpr ⟨k, hs.2.symm ▸ hk, rfl⟩
    exact (XREAL_0.def1 _).mpr ((VALUED_0.def3 s).mp hrv _ hy)
  refine (VALUED_0.def3 _).mpr fun y hy => ?_
  obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hps.1.2).mp hy
  have hnN := mem_NAT_nat (hps.2 ▸ hn)
  refine (XREAL_0.def1 _).mp ?_
  refine NAT_1.sch_NatInd (P := fun k => XREAL_0.isReal (FUNCT_1.apply (PartialSums s) k)) ?_ ?_ n hnN
  · rw [hps0]; exact hs_real ∅ NUMBERS.zero_mem_NAT
  · intro k hk ih
    rw [hps_step k hk]
    exact XREAL_0.add_isReal ih (hs_real (k +ᶜ FUNCT_3.one) (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)))

/-- Redefinition (`SERIES_1`): `Partial_Sums s` is a `Real_Sequence` for a `Real_Sequence` `s`. -/
theorem PartialSums_isRealSequence {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    SEQ_1.isRealSequence (PartialSums s) := by
  have hms := realSeq_isManySortedSet hs
  have hrv := realSeq_isRealValued hs
  obtain ⟨hps, _, _, _⟩ := def1 hms (VALUED_0.realValued_isComplexValued hrv)
  have hrng := (VALUED_0.def3 _).mp (PartialSums_isRealValued hms hrv)
  exact mkIsSeq hps.1 hps.2 hrng

-- ============================================================================
-- Definitions 2 & 3: isSummable, Sum
-- ============================================================================

/-- `SERIES_1:def 2` (`Def2`): `s` is summable iff `Partial_Sums s` is convergent. -/
def isSummable (s : TarskiSet.{u}) : Prop :=
  COMSEQ_2.isConvergent (PartialSums s)

/-- `SERIES_1:def 3` (`Def3`): `Sum s = lim (Partial_Sums s)`. -/
noncomputable def Sum (s : TarskiSet.{u}) : TarskiSet.{u} :=
  SEQ_2.lim (PartialSums s)

theorem Sum_isReal {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hsum : isSummable s) :
    XREAL_0.isReal (Sum s) :=
  SEQ_2.lim_isReal (PartialSums_isRealSequence hs) hsum

-- ============================================================================
-- Theorems 4–21: Basic properties of PartialSums, Sum, comparison, Cauchy
-- ============================================================================

/-- `SERIES_1:4` (`Th4`): If `s` is summable then `s` converges to `0`. -/
theorem th4 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hsum : isSummable s) :
    COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = ∅ := by
  have hps := PartialSums_isRealSequence hs
  have hsh := shift_isRealSeq hps one_isNatural
  have hsh_conv := shift_isConvergent hps one_isNatural hsum
  have hdiff_eq : NAT_1.shift s FUNCT_3.one = VALUED_1.fsub (NAT_1.shift (PartialSums s) FUNCT_3.one) (PartialSums s) := by
    have h1 := shift_isRealSeq hs one_isNatural
    have h2 := fsub_isRealSeq hsh hps
    refine FUNCT_1.th2 h1.1.1 h2.1.1 ((realSeq_dom h1).trans (realSeq_dom h2).symm) fun n hn => ?_
    have hn_nat := realSeq_dom h1 ▸ hn
    have hnN := mem_NAT_nat hn_nat
    rw [NAT_1.def3 s FUNCT_3.one hnN, fsub_apply hsh hps hn_nat,
        NAT_1.def3 (PartialSums s) FUNCT_3.one hnN,
        (def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)).2.2.2 n hnN]
    rw [XCMPLX_0.add_comm (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hs))]
    exact XCMPLX_1.th26 (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hps))
  have hs1_conv : COMSEQ_2.isConvergent (NAT_1.shift s FUNCT_3.one) := by
    rw [hdiff_eq]; exact SEQ_2.th11 hsh hps hsh_conv hsum
  have hs1_lim : SEQ_2.lim (NAT_1.shift s FUNCT_3.one) = ∅ := by
    rw [hdiff_eq, SEQ_2.th12 hsh hps hsh_conv hsum,
        SEQ_4.shift_lim hps (nat_mem_NAT one_isNatural) hsum]
    exact sub_self_r (SEQ_2.lim_isReal hps hsum)
  exact ⟨SEQ_4.th21 hs (nat_mem_NAT one_isNatural) hs1_conv,
    (SEQ_4.th21b hs (nat_mem_NAT one_isNatural) hs1_conv).trans hs1_lim⟩

/-- `SERIES_1:5` (`Th5`): `Partial_Sums(s1) + Partial_Sums(s2) = Partial_Sums(s1 + s2)`. -/
theorem th5 {X s1 s2 : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hXadd : MEMBERED.isAddClosed X) (hXcmplx : MEMBERED.isComplexMembered X)
    (hs1 : NAT_1.isSequence X s1) (hs2 : NAT_1.isSequence X s2) :
    VALUED_1.fadd (PartialSums s1) (PartialSums s2) = PartialSums (VALUED_1.fadd s1 s2) := by
  have hXsub : X ⊆ NUMBERS.COMPLEX := fun x hx => (XCMPLX_0.def2 x).mp ((MEMBERED.def1 X).mp hXcmplx x hx)
  have hms1 : PBOOLE.isManySortedSet NUMBERS.NAT s1 := ⟨hs1.1.1, hs1.2.1 hXne⟩
  have hms2 : PBOOLE.isManySortedSet NUMBERS.NAT s2 := ⟨hs2.1.1, hs2.2.1 hXne⟩
  have hcv1 : VALUED_0.isComplexValued s1 := (VALUED_0.def1 s1).mpr (XBOOLE_1.th1 (isSeq_rng_sub hs1) hXsub)
  have hcv2 : VALUED_0.isComplexValued s2 := (VALUED_0.def1 s2).mpr (XBOOLE_1.th1 (isSeq_rng_sub hs2) hXsub)
  have hs12 := add_isSequence hXne hXadd hXcmplx hs1 hs2
  have hms12 : PBOOLE.isManySortedSet NUMBERS.NAT (VALUED_1.fadd s1 s2) := ⟨hs12.1.1, hs12.2.1 hXne⟩
  have hcv12 : VALUED_0.isComplexValued (VALUED_1.fadd s1 s2) := (VALUED_0.def1 _).mpr (XBOOLE_1.th1 (isSeq_rng_sub hs12) hXsub)
  obtain ⟨hps1, hpc1, hps1_0, hps1_step⟩ := def1 hms1 hcv1
  obtain ⟨hps2, hpc2, hps2_0, hps2_step⟩ := def1 hms2 hcv2
  have hdom : RELAT_1.dom (VALUED_1.fadd (PartialSums s1) (PartialSums s2)) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, hps1.2, hps2.2]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hps_app : ∀ k, k ∈ NUMBERS.NAT →
      FUNCT_1.apply (VALUED_1.fadd (PartialSums s1) (PartialSums s2)) k =
        FUNCT_1.apply (PartialSums s1) k +ᶜ FUNCT_1.apply (PartialSums s2) k :=
    fun k hk => VALUED_1.def1_apply (hdom ▸ hk)
  have hs_app : ∀ k, k ∈ NUMBERS.NAT →
      FUNCT_1.apply (VALUED_1.fadd s1 s2) k = FUNCT_1.apply s1 k +ᶜ FUNCT_1.apply s2 k :=
    fun k hk => VALUED_1.def1_apply (hms12.2 ▸ hk)
  have getC : ∀ f, PBOOLE.isManySortedSet NUMBERS.NAT f → VALUED_0.isComplexValued f →
      ∀ k, k ∈ NUMBERS.NAT → XCMPLX_0.isComplex (FUNCT_1.apply f k) := fun f hmf hcf k hk =>
    (XCMPLX_0.def2 _).mpr ((VALUED_0.def1 f).mp hcf _ ((FUNCT_1.def3 hmf.1.2).mpr ⟨k, hmf.2.symm ▸ hk, rfl⟩))
  refine def1_unique hms12 hcv12 ⟨VALUED_1.fadd_isFunction _ _, hdom⟩ ?_ ?_
  · rw [hps_app ∅ NUMBERS.zero_mem_NAT, hs_app ∅ NUMBERS.zero_mem_NAT, hps1_0, hps2_0]
  · intro n hn
    have hn_in := nat_mem_NAT hn
    have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
    rw [hps_app _ hn1_in, hps_app _ hn_in, hs_app _ hn1_in, hps1_step n hn, hps2_step n hn]
    have c1 := getC _ hps1 hpc1 n hn_in
    have c2 := getC _ hms1 hcv1 _ hn1_in
    have c3 := getC _ hps2 hpc2 n hn_in
    have c4 := getC _ hms2 hcv2 _ hn1_in
    rw [← XCMPLX_1.th1 c1 c2 (XCMPLX_0.add_isComplex c3 c4),
        XCMPLX_1.th1 c2 c3 c4, XCMPLX_0.add_comm c2 c3,
        ← XCMPLX_1.th1 c3 c2 c4, XCMPLX_1.th1 c1 c3 (XCMPLX_0.add_isComplex c2 c4)]

/-- `SERIES_1:6` (`Th6`): `Partial_Sums(s1) - Partial_Sums(s2) = Partial_Sums(s1 - s2)`. -/
theorem th6 {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) :
    VALUED_1.fsub (PartialSums s1) (PartialSums s2) = PartialSums (VALUED_1.fsub s1 s2) := by
  have hps1 := PartialSums_isRealSequence hs1
  have hps2 := PartialSums_isRealSequence hs2
  have hs12 := fsub_isRealSeq hs1 hs2
  have hdiff := fsub_isRealSeq hps1 hps2
  obtain ⟨_, _, hps1_0, hps1_step⟩ := def1 (realSeq_isManySortedSet hs1) (realSeq_isComplexValued hs1)
  obtain ⟨_, _, hps2_0, hps2_step⟩ := def1 (realSeq_isManySortedSet hs2) (realSeq_isComplexValued hs2)
  refine def1_unique (realSeq_isManySortedSet hs12) (realSeq_isComplexValued hs12)
    (realSeq_isManySortedSet hdiff) ?_ ?_
  · rw [fsub_apply hps1 hps2 NUMBERS.zero_mem_NAT, fsub_apply hs1 hs2 NUMBERS.zero_mem_NAT, hps1_0, hps2_0]
  · intro n hn
    have hn_in := nat_mem_NAT hn
    have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
    rw [fsub_apply hps1 hps2 hn1_in, fsub_apply hps1 hps2 hn_in, fsub_apply hs1 hs2 hn1_in,
        hps1_step n hn, hps2_step n hn]
    have r1 := rc (realSeq_apply_isReal (n := n) hps1)
    have r2 := rc (realSeq_apply_isReal (n := n +ᶜ FUNCT_3.one) hs1)
    have r3 := rc (realSeq_apply_isReal (n := n) hps2)
    have r4 := rc (realSeq_apply_isReal (n := n +ᶜ FUNCT_3.one) hs2)
    rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex r1 r2) r3 r4,
        XCMPLX_1.th29 r1 r2 r3,
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex r1 r3) r2,
        XCMPLX_1.th29 r2 (XCMPLX_0.sub_isComplex r1 r3) r4,
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex r2 r4) (XCMPLX_0.sub_isComplex r1 r3)]

/-- `SERIES_1:7` (`Th7`): Sum of two summable sequences is summable and `Sum(s1+s2) = Sum(s1)+Sum(s2)`. -/
theorem th7 {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (h1 : isSummable s1) (h2 : isSummable s2) :
    isSummable (VALUED_1.fadd s1 s2) ∧ Sum (VALUED_1.fadd s1 s2) = Sum s1 +ᶜ Sum s2 := by
  have heq := th5 REAL_ne_empty MEMBERED.REAL_isAddClosed
    (MEMBERED.realMembered_isComplexMembered MEMBERED.REAL_isRealMembered) hs1 hs2
  unfold isSummable Sum
  rw [← heq]
  exact ⟨SEQ_2.th5 (PartialSums_isRealSequence hs1) (PartialSums_isRealSequence hs2) h1 h2,
         SEQ_2.th6 (PartialSums_isRealSequence hs1) (PartialSums_isRealSequence hs2) h1 h2⟩

/-- `SERIES_1:8` (`Th8`): Difference of two summable sequences is summable and `Sum(s1-s2) = Sum(s1)-Sum(s2)`. -/
theorem th8 {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (h1 : isSummable s1) (h2 : isSummable s2) :
    isSummable (VALUED_1.fsub s1 s2) ∧ Sum (VALUED_1.fsub s1 s2) = Sum s1 -ᶜ Sum s2 := by
  unfold isSummable Sum
  rw [← th6 hs1 hs2]
  exact ⟨SEQ_2.th11 (PartialSums_isRealSequence hs1) (PartialSums_isRealSequence hs2) h1 h2,
         SEQ_2.th12 (PartialSums_isRealSequence hs1) (PartialSums_isRealSequence hs2) h1 h2⟩

/-- `SERIES_1:9` (`Th9`): `Partial_Sums(r (#) s) = r (#) Partial_Sums(s)`. -/
theorem th9 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence s) :
    PartialSums (VALUED_1.smul r s) = VALUED_1.smul r (PartialSums s) := by
  have hps := PartialSums_isRealSequence hs
  have hrs := smul_isRealSeq hr hs
  have hrps := smul_isRealSeq hr hps
  obtain ⟨_, _, hps0, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  symm
  refine def1_unique (realSeq_isManySortedSet hrs) (realSeq_isComplexValued hrs)
    (realSeq_isManySortedSet hrps) ?_ ?_
  · rw [smul_apply hr hps NUMBERS.zero_mem_NAT, smul_apply hr hs NUMBERS.zero_mem_NAT, hps0]
  · intro n hn
    have hn_in := nat_mem_NAT hn
    have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
    rw [smul_apply hr hps hn1_in, smul_apply hr hps hn_in, smul_apply hr hs hn1_in,
        hps_step n hn, XCMPLX_1.th8 (rc hr) (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hs))]

/-- `SERIES_1:10` (`Th10`): If `s` is summable then `r (#) s` is summable and `Sum(r (#) s) = r * Sum s`. -/
theorem th10 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence s)
    (hsum : isSummable s) :
    isSummable (VALUED_1.smul r s) ∧ Sum (VALUED_1.smul r s) = r *ᶜ Sum s := by
  unfold isSummable Sum
  rw [th9 hr hs]
  exact ⟨SEQ_2.th7 hr (PartialSums_isRealSequence hs) hsum,
         SEQ_2.th8 hr (PartialSums_isRealSequence hs) hsum⟩

/-- `SERIES_1:11` (`Th11`): If `s1.n = s.0` for all `n`, then
`Partial_Sums(s ^\ 1) = (Partial_Sums(s) ^\ 1) - s1`. -/
theorem th11 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hconst : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = FUNCT_1.apply s (∅ : TarskiSet.{u})) :
    PartialSums (NAT_1.shift s FUNCT_3.one) =
      VALUED_1.fsub (NAT_1.shift (PartialSums s) FUNCT_3.one) s1 := by
  have hps := PartialSums_isRealSequence hs
  have hs_sh := shift_isRealSeq hs one_isNatural
  have hps_sh := shift_isRealSeq hps one_isNatural
  have hrhs := fsub_isRealSeq hps_sh hs1
  obtain ⟨_, _, hps0, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  symm
  refine def1_unique (realSeq_isManySortedSet hs_sh) (realSeq_isComplexValued hs_sh)
    (realSeq_isManySortedSet hrhs) ?_ ?_
  · rw [fsub_apply hps_sh hs1 NUMBERS.zero_mem_NAT, NAT_1.def3 (PartialSums s) FUNCT_3.one zero_isNatural,
        NAT_1.def3 s FUNCT_3.one zero_isNatural, hconst ∅ NUMBERS.zero_mem_NAT,
        hps_step ∅ zero_isNatural, hps0,
        XCMPLX_0.add_comm (rc (realSeq_apply_isReal (n := ∅) hs)) (rc (realSeq_apply_isReal (n := ∅ +ᶜ FUNCT_3.one) hs)),
        ← XCMPLX_1.th26 (rc (realSeq_apply_isReal (n := ∅ +ᶜ FUNCT_3.one) hs)) (rc (realSeq_apply_isReal (n := ∅) hs))]
  · intro n hn
    have hn_in := nat_mem_NAT hn
    have hn1N := NAT_1.add_isNatural hn one_isNatural
    have hn1_in := nat_mem_NAT hn1N
    rw [fsub_apply hps_sh hs1 hn1_in, fsub_apply hps_sh hs1 hn_in,
        NAT_1.def3 (PartialSums s) FUNCT_3.one hn1N, NAT_1.def3 (PartialSums s) FUNCT_3.one hn,
        NAT_1.def3 s FUNCT_3.one hn1N, hconst _ hn1_in, hconst _ hn_in,
        hps_step (n +ᶜ FUNCT_3.one) hn1N,
        XCMPLX_1.th29 (rc (realSeq_apply_isReal (n := n +ᶜ FUNCT_3.one) hps))
          (rc (realSeq_apply_isReal (n := (n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) hs))
          (rc (realSeq_apply_isReal (n := ∅) hs))]

private theorem shift_shift {s n m : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    NAT_1.shift (NAT_1.shift s n) m = NAT_1.shift s (n +ᶜ m) := by
  have h1 := shift_isRealSeq (shift_isRealSeq hs hn) hm
  have h2 := shift_isRealSeq hs (NAT_1.add_isNatural hn hm)
  refine FUNCT_1.th2 h1.1.1 h2.1.1 ((realSeq_dom h1).trans (realSeq_dom h2).symm) fun k hk => ?_
  have hkN := mem_NAT_nat (realSeq_dom h1 ▸ hk)
  rw [NAT_1.def3 (NAT_1.shift s n) m hkN, NAT_1.def3 s n (NAT_1.add_isNatural hkN hm),
      NAT_1.def3 s (n +ᶜ m) hkN,
      ← XCMPLX_1.th1 (rc (nat_isReal hkN)) (rc (nat_isReal hm)) (rc (nat_isReal hn)),
      XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc (nat_isReal hn))]

private theorem shift_zero {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    NAT_1.shift s (∅ : TarskiSet.{u}) = s := by
  have h1 := shift_isRealSeq hs zero_isNatural
  refine FUNCT_1.th2 h1.1.1 hs.1.1 ((realSeq_dom h1).trans (realSeq_dom hs).symm) fun k hk => ?_
  have hkN := mem_NAT_nat (realSeq_dom h1 ▸ hk)
  rw [NAT_1.def3 s ∅ hkN, add_zero_r (nat_isReal hkN)]

/-- `SERIES_1:12` (`Th12`): If `s` is summable then `s ^\ n` is summable for every `n`. -/
theorem th12 {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hsum : isSummable s)
    (hn : ORDINAL1.isNatural n) : isSummable (NAT_1.shift s n) := by
  refine NAT_1.sch_NatInd (P := fun k => isSummable (NAT_1.shift s k)) ?_ ?_ n hn
  · rw [shift_zero hs]; exact hsum
  · intro k hk ih
    rw [← shift_shift hs hk one_isNatural]
    have hsk := shift_isRealSeq hs hk
    obtain ⟨s1, hs1, hs1_app⟩ := mkRealSeq (F := fun _ => FUNCT_1.apply (NAT_1.shift s k) (∅ : TarskiSet.{u}))
      (fun _ _ => realSeq_apply_isReal hsk)
    unfold isSummable
    rw [th11 hsk hs1 hs1_app]
    exact SEQ_2.th11 (shift_isRealSeq (PartialSums_isRealSequence hsk) one_isNatural) hs1
      (shift_isConvergent (PartialSums_isRealSequence hsk) one_isNatural ih)
      (const_conv hs1 (realSeq_apply_isReal hsk) hs1_app).1

/-- `SERIES_1:13` (`Th13`): If `s ^\ n` is summable for some `n`, then `s` is summable. -/
theorem th13 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hex : ∃ n, ORDINAL1.isNatural n ∧ isSummable (NAT_1.shift s n)) :
    isSummable s := by
  obtain ⟨n, hn, hsum_n⟩ := hex
  have hstep : ∀ t, SEQ_1.isRealSequence t → isSummable (NAT_1.shift t FUNCT_3.one) → isSummable t := by
    intro t ht hts1
    obtain ⟨t1, ht1, ht1_app⟩ := mkRealSeq (F := fun _ => FUNCT_1.apply t (∅ : TarskiSet.{u}))
      (fun _ _ => realSeq_apply_isReal ht)
    have hpt := PartialSums_isRealSequence ht
    have hpt1 := shift_isRealSeq hpt one_isNatural
    have hps_sh_eq : NAT_1.shift (PartialSums t) FUNCT_3.one =
        VALUED_1.fadd (PartialSums (NAT_1.shift t FUNCT_3.one)) t1 := by
      have hrhs := fadd_isRealSeq (PartialSums_isRealSequence (shift_isRealSeq ht one_isNatural)) ht1
      refine FUNCT_1.th2 hpt1.1.1 hrhs.1.1 ((realSeq_dom hpt1).trans (realSeq_dom hrhs).symm) fun k hk => ?_
      have hk_in := realSeq_dom hpt1 ▸ hk
      rw [fadd_apply (PartialSums_isRealSequence (shift_isRealSeq ht one_isNatural)) ht1 hk_in,
          th11 ht ht1 ht1_app, fsub_apply hpt1 ht1 hk_in,
          ← XCMPLX_1.th27 (rc (realSeq_apply_isReal (n := k) hpt1)) (rc (realSeq_apply_isReal (n := k) ht1))]
    have hpt1_conv : COMSEQ_2.isConvergent (NAT_1.shift (PartialSums t) FUNCT_3.one) := by
      rw [hps_sh_eq]
      exact SEQ_2.th5 (PartialSums_isRealSequence (shift_isRealSeq ht one_isNatural)) ht1 hts1
        (const_conv ht1 (realSeq_apply_isReal ht) ht1_app).1
    exact SEQ_4.th21 hpt (nat_mem_NAT one_isNatural) hpt1_conv
  have hall : ∀ k, ORDINAL1.isNatural k → isSummable (NAT_1.shift s k) → isSummable s := by
    intro k hk
    refine NAT_1.sch_NatInd (P := fun j => isSummable (NAT_1.shift s j) → isSummable s) ?_ ?_ k hk
    · rw [shift_zero hs]; exact id
    · intro j hj ih hsum_j1
      rw [← shift_shift hs hj one_isNatural] at hsum_j1
      exact ih (hstep (NAT_1.shift s j) (shift_isRealSeq hs hj) hsum_j1)
  exact hall n hn hsum_n

/-- `SERIES_1:14` (`Th14`): If `∀ n, s1.n ≤ s2.n`, then `∀ n, Partial_Sums(s1).n ≤ Partial_Sums(s2).n`. -/
theorem th14 {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n ≤ᵉ FUNCT_1.apply s2 n) :
    ∀ n, n ∈ NUMBERS.NAT →
      FUNCT_1.apply (PartialSums s1) n ≤ᵉ FUNCT_1.apply (PartialSums s2) n := by
  have hps1 := PartialSums_isRealSequence hs1
  have hps2 := PartialSums_isRealSequence hs2
  obtain ⟨_, _, hps1_0, hps1_step⟩ := def1 (realSeq_isManySortedSet hs1) (realSeq_isComplexValued hs1)
  obtain ⟨_, _, hps2_0, hps2_step⟩ := def1 (realSeq_isManySortedSet hs2) (realSeq_isComplexValued hs2)
  intro n hn
  refine NAT_1.sch_NatInd
    (P := fun k => FUNCT_1.apply (PartialSums s1) k ≤ᵉ FUNCT_1.apply (PartialSums s2) k) ?_ ?_ n (mem_NAT_nat hn)
  · rw [hps1_0, hps2_0]; exact hle ∅ NUMBERS.zero_mem_NAT
  · intro k hk ih
    rw [hps1_step k hk, hps2_step k hk]
    exact XREAL_1.th7 (realSeq_apply_isReal hps1) (realSeq_apply_isReal hps2)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs2)
      ih (hle _ (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)))

/-- `SERIES_1:15` (`Th15`): If `s` is summable then for every `n`,
`Sum s = Partial_Sums(s).n + Sum (s ^\ (n+1))`. -/
theorem th15 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hsum : isSummable s) :
    ∀ n, ORDINAL1.isNatural n →
      Sum s = FUNCT_1.apply (PartialSums s) n +ᶜ Sum (NAT_1.shift s (n +ᶜ FUNCT_3.one)) := by
  have hstep_sum : ∀ t, SEQ_1.isRealSequence t → isSummable t →
      Sum (NAT_1.shift t FUNCT_3.one) = Sum t -ᶜ FUNCT_1.apply t (∅ : TarskiSet.{u}) := by
    intro t ht hts
    obtain ⟨t1, ht1, ht1_app⟩ := mkRealSeq (F := fun _ => FUNCT_1.apply t (∅ : TarskiSet.{u}))
      (fun _ _ => realSeq_apply_isReal ht)
    have hpt := PartialSums_isRealSequence ht
    have hpt1 := shift_isRealSeq hpt one_isNatural
    unfold Sum
    rw [th11 ht ht1 ht1_app,
        SEQ_2.th12 hpt1 ht1 (shift_isConvergent hpt one_isNatural hts) (const_conv ht1 (realSeq_apply_isReal ht) ht1_app).1,
        SEQ_4.shift_lim hpt (nat_mem_NAT one_isNatural) hts,
        (const_conv ht1 (realSeq_apply_isReal ht) ht1_app).2]
  have hps := PartialSums_isRealSequence hs
  obtain ⟨_, _, hps0, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  intro n hn
  refine NAT_1.sch_NatInd
    (P := fun k => Sum s = FUNCT_1.apply (PartialSums s) k +ᶜ Sum (NAT_1.shift s (k +ᶜ FUNCT_3.one))) ?_ ?_ n hn
  · rw [zero_add_r one_isReal, hps0, hstep_sum s hs hsum,
        XCMPLX_0.add_comm (rc (realSeq_apply_isReal (n := ∅) hs))
          (rc (XREAL_0.sub_isReal (Sum_isReal hs hsum) (realSeq_apply_isReal (n := ∅) hs))),
        ← XCMPLX_1.th27 (rc (Sum_isReal hs hsum)) (rc (realSeq_apply_isReal (n := ∅) hs))]
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    have hsk1 := shift_isRealSeq hs hk1
    have hsk1_sum := th12 hs hsum hk1
    have hsh_eq : NAT_1.shift s ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = NAT_1.shift (NAT_1.shift s (k +ᶜ FUNCT_3.one)) FUNCT_3.one :=
      (shift_shift hs hk1 one_isNatural).symm
    rw [hsh_eq, hstep_sum _ hsk1 hsk1_sum, NAT_1.def3 s (k +ᶜ FUNCT_3.one) zero_isNatural,
        zero_add_r (nat_isReal hk1), hps_step k hk]
    have r1 := rc (realSeq_apply_isReal (n := k) hps)
    have r2 := rc (realSeq_apply_isReal (n := k +ᶜ FUNCT_3.one) hs)
    have r3 := rc (Sum_isReal hsk1 hsk1_sum)
    rw [← XCMPLX_1.th1 r1 r2 (XCMPLX_0.sub_isComplex r3 r2),
        XCMPLX_0.add_comm r2 (XCMPLX_0.sub_isComplex r3 r2),
        ← XCMPLX_1.th27 r3 r2]
    exact ih

/-- `SERIES_1:16` (`Th16`): If `∀ n, 0 ≤ s.n` then `Partial_Sums s` is non-decreasing. -/
theorem th16 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n) :
    VALUED_0.isNonDecreasing (PartialSums s) := by
  have hps := PartialSums_isRealSequence hs
  obtain ⟨_, _, _, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  refine (SEQM_3.th5 hps).mpr fun n k hn hk => ?_
  have hnN := mem_NAT_nat hn
  refine NAT_1.sch_NatInd
    (P := fun j => FUNCT_1.apply (PartialSums s) n ≤ᵉ FUNCT_1.apply (PartialSums s) (n +ᶜ j)) ?_ ?_ k (mem_NAT_nat hk)
  · rw [add_zero_r (nat_isReal hnN)]; exact le_refl_r (realSeq_apply_isReal hps)
  · intro j hj ih
    have hnjN := NAT_1.add_isNatural hnN hj
    rw [XCMPLX_1.th1 (rc (nat_isReal hnN)) (rc (nat_isReal hj)) (rc one_isReal), hps_step _ hnjN]
    have hstep := XREAL_1.th7 (realSeq_apply_isReal (n := n +ᶜ j) hps) (realSeq_apply_isReal (n := n +ᶜ j) hps)
      zero_isReal (realSeq_apply_isReal (n := (n +ᶜ j) +ᶜ FUNCT_3.one) hs)
      (le_refl_r (realSeq_apply_isReal hps)) (hnn _ (nat_mem_NAT (NAT_1.add_isNatural hnjN one_isNatural)))
    rw [add_zero_r (realSeq_apply_isReal hps)] at hstep
    exact le_trans_r (realSeq_apply_isReal hps) (realSeq_apply_isReal hps)
      (XREAL_0.add_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hs)) ih hstep

/-- `SERIES_1:17` (`Th17`): If `∀ n, 0 ≤ s.n`, then `Partial_Sums s` is bounded above iff `s` is summable. -/
theorem th17 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n) :
    SEQ_2.isBoundedAbove (PartialSums s) ↔ isSummable s := by
  have hps := PartialSums_isRealSequence hs
  constructor
  · intro hba
    exact SEQ_4.nondec_boundedAbove_convergent hps (th16 hs hnn) hba
  · intro hsum
    exact (SEQ_2.bounded_imp_boundedAbove_below hps.1.1 (realSeq_isRealValued hps) (SEQ_2.th13 hps hsum)).1

/-- `SERIES_1:18` (`Th18`): If `s` is summable and `∀ n, 0 ≤ s.n`, then `0 ≤ Sum s`. -/
theorem th18 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hsum : isSummable s)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n) :
    (∅ : TarskiSet.{u}) ≤ᵉ Sum s := by
  have hps := PartialSums_isRealSequence hs
  obtain ⟨_, _, hps0, _⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  have hnd := th16 hs hnn
  refine SEQ_2.th17 hps hsum fun n hn => ?_
  have h0n := (SEQM_3.th6 hps).mp hnd ∅ n NUMBERS.zero_mem_NAT hn (NAT_1.nat_nonneg (mem_NAT_nat hn))
  rw [hps0] at h0n
  exact le_trans_r zero_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hps) (hnn ∅ NUMBERS.zero_mem_NAT) h0n

/-- `SERIES_1:19` (`Th19`): Comparison test (eventual): if `0 ≤ s2.n`, `s1` is summable, and
`∃ m, ∀ n ≥ m, s2.n ≤ s1.n`, then `s2` is summable. -/
theorem th19 {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (hnn2 : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s2 n)
    (hsum1 : isSummable s1)
    (hcmp : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → FUNCT_1.apply s2 n ≤ᵉ FUNCT_1.apply s1 n) :
    isSummable s2 := by
  obtain ⟨m, hm, hle⟩ := hcmp
  have hmN := mem_NAT_nat hm
  have h1m := shift_isRealSeq hs1 hmN
  have h2m := shift_isRealSeq hs2 hmN
  have h1m_sum := th12 hs1 hsum1 hmN
  have h2m_nn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (NAT_1.shift s2 m) n := by
    intro n hn
    rw [NAT_1.def3 s2 m (mem_NAT_nat hn)]
    exact hnn2 _ (nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hn) hmN))
  have h2m_le : ∀ n, n ∈ NUMBERS.NAT →
      FUNCT_1.apply (NAT_1.shift s2 m) n ≤ᵉ FUNCT_1.apply (NAT_1.shift s1 m) n := by
    intro n hn
    have hnN := mem_NAT_nat hn
    rw [NAT_1.def3 s2 m hnN, NAT_1.def3 s1 m hnN]
    have hmn : m ≤ᵉ n +ᶜ m := by
      have h := XREAL_1.th7 zero_isReal (nat_isReal hnN) (nat_isReal hmN) (nat_isReal hmN)
        (NAT_1.nat_nonneg hnN) (le_refl_r (nat_isReal hmN))
      rwa [zero_add_r (nat_isReal hmN)] at h
    exact hle _ (nat_mem_NAT (NAT_1.add_isNatural hnN hmN)) hmn
  have hps1m := PartialSums_isRealSequence h1m
  have hps1m_ba : SEQ_2.isBoundedAbove (PartialSums (NAT_1.shift s1 m)) :=
    (SEQ_2.bounded_imp_boundedAbove_below hps1m.1.1 (realSeq_isRealValued hps1m) (SEQ_2.th13 hps1m h1m_sum)).1
  obtain ⟨r, hr, hrbnd⟩ := (SEQ_2.def3 (PartialSums_isRealSequence h1m)).mp hps1m_ba
  have hps2m_ba : SEQ_2.isBoundedAbove (PartialSums (NAT_1.shift s2 m)) :=
    (SEQ_2.def3 (PartialSums_isRealSequence h2m)).mpr ⟨r, hr, fun n hn =>
      lt_of_le_of_lt_r (realSeq_apply_isReal (PartialSums_isRealSequence h2m))
        (realSeq_apply_isReal (PartialSums_isRealSequence h1m)) hr
        (th14 h2m h1m h2m_le n hn) (hrbnd n hn)⟩
  have h2m_sum : isSummable (NAT_1.shift s2 m) := (th17 h2m h2m_nn).mp hps2m_ba
  exact th13 hs2 ⟨m, hmN, h2m_sum⟩

/-- `SERIES_1:20` (`Th20`): Comparison test: if `0 ≤ s1.n ≤ s2.n` and `s2` is summable,
then `s1` is summable and `Sum s1 ≤ Sum s2`. -/
theorem th20 {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (hcmp : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s1 n ∧ FUNCT_1.apply s1 n ≤ᵉ FUNCT_1.apply s2 n)
    (hsum2 : isSummable s2) :
    isSummable s1 ∧ Sum s1 ≤ᵉ Sum s2 := by
  have hsum1 : isSummable s1 := th19 hs2 hs1 (fun n hn => (hcmp n hn).1) hsum2
    ⟨∅, NUMBERS.zero_mem_NAT, fun n hn _ => (hcmp n hn).2⟩
  refine ⟨hsum1, SEQ_2.th18 (PartialSums_isRealSequence hs1) (PartialSums_isRealSequence hs2) hsum1 hsum2 ?_⟩
  exact th14 hs1 hs2 (fun n hn => (hcmp n hn).2)

/-- `SERIES_1:21` (`Th21`): Cauchy criterion for series. -/
theorem th21 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    isSummable s ↔
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (PartialSums s) m -ᶜ FUNCT_1.apply (PartialSums s) n) <ᵉ r :=
  SEQ_4.th41 (PartialSums_isRealSequence hs)


private theorem nat_ge_one_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n :=
  le_of_not_lt_r one_isReal (nat_isReal hn) (fun h => hne (NAT_1.th14 hn h))

private theorem pow_mono_nonneg {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a ≤ᵉ b) :
    NEWTON.pow a n ≤ᵉ NEWTON.pow b n := by
  by_cases ha_eq : a = ∅
  · rw [ha_eq]
    by_cases hn0 : n = ∅
    · rw [hn0, NEWTON.th4, NEWTON.th4]; exact le_refl_r one_isReal
    · rw [NEWTON.th11 hn (nat_ge_one_of_ne_zero hn hn0)]
      have hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b := ha_eq ▸ hab
      refine NAT_1.sch_NatInd (P := fun k => (∅ : TarskiSet.{u}) ≤ᵉ NEWTON.pow b k) ?_ ?_ n hn
      · rw [NEWTON.th4]; exact zero_lt_one.1
      · intro k hk ih
        rw [NEWTON.th6 (rc hb) hk]
        exact XREAL_1.th127 (PREPOWER.pow_isReal hb hk) hb ih hb0
  · exact PREPOWER.th9 ha hb hn ⟨ha0, Ne.symm ha_eq⟩ hab

-- ============================================================================
-- Theorems 22–25: Geometric series
-- ============================================================================

/-- `SERIES_1:22` (`Th22`): If `a ≠ 1`, then
`Partial_Sums(a GeoSeq).n = (1 - a to_power (n+1)) / (1 - a)`. -/
theorem th22 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha1 : a ≠ FUNCT_3.one)
    (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (PartialSums (PREPOWER.GeoSeq a)) n =
      (FUNCT_3.one -ᶜ POWER.toPower a (n +ᶜ FUNCT_3.one)) /ᶜ (FUNCT_3.one -ᶜ a) := by
  obtain ⟨hgs, hgs_app⟩ := PREPOWER.def1 ha
  obtain ⟨_, _, hps0, hps_step⟩ := def1 (realSeq_isManySortedSet hgs) (realSeq_isComplexValued hgs)
  have h1a_ne : FUNCT_3.one -ᶜ a ≠ ∅ := fun h => ha1 (XCMPLX_1.th15 (rc one_isReal) (rc ha) h).symm
  have h1aR : XREAL_0.isReal (FUNCT_3.one -ᶜ a) := XREAL_0.sub_isReal one_isReal ha
  refine NAT_1.sch_NatInd
    (P := fun k => FUNCT_1.apply (PartialSums (PREPOWER.GeoSeq a)) k =
      (FUNCT_3.one -ᶜ POWER.toPower a (k +ᶜ FUNCT_3.one)) /ᶜ (FUNCT_3.one -ᶜ a)) ?_ ?_ n hn
  · rw [hps0, hgs_app ∅ NUMBERS.zero_mem_NAT, NEWTON.th4, zero_add_r one_isReal,
        POWER.th25 ha, XCMPLX_1.th60 (rc h1aR) h1a_ne]
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    have hk2 := NAT_1.add_isNatural hk1 one_isNatural
    rw [hps_step k hk, ih, hgs_app _ (nat_mem_NAT hk1), ← POWER.th41 ha hk1]
    have hpowR := POWER.toPower_isReal (b := k +ᶜ FUNCT_3.one) ha
    have hcomb : (FUNCT_3.one -ᶜ POWER.toPower a (k +ᶜ FUNCT_3.one)) /ᶜ (FUNCT_3.one -ᶜ a) +ᶜ
          POWER.toPower a (k +ᶜ FUNCT_3.one) =
        ((FUNCT_3.one -ᶜ POWER.toPower a (k +ᶜ FUNCT_3.one)) +ᶜ
          POWER.toPower a (k +ᶜ FUNCT_3.one) *ᶜ (FUNCT_3.one -ᶜ a)) /ᶜ (FUNCT_3.one -ᶜ a) := by
      rw [← XCMPLX_1.th62 (rc (XREAL_0.sub_isReal one_isReal hpowR))
            (rc (XREAL_0.mul_isReal hpowR h1aR)) (rc h1aR),
          ← XCMPLX_1.th89 (rc hpowR) (rc h1aR) h1a_ne]
    rw [hcomb]
    congr 1
    rw [XCMPLX_1.th40 (rc hpowR) (rc one_isReal) (rc ha), mul_one_r hpowR,
        XCMPLX_0.add_comm (rc (XREAL_0.sub_isReal one_isReal hpowR)) (rc (XREAL_0.sub_isReal hpowR (XREAL_0.mul_isReal hpowR ha))),
        ← XCMPLX_1.th29 (rc hpowR) (rc (XREAL_0.sub_isReal one_isReal hpowR)) (rc (XREAL_0.mul_isReal hpowR ha)),
        XCMPLX_0.add_comm (rc hpowR) (rc (XREAL_0.sub_isReal one_isReal hpowR)),
        ← XCMPLX_1.th27 (rc one_isReal) (rc hpowR),
        POWER.th41 ha hk2, NEWTON.th6 (rc ha) hk1, ← POWER.th41 ha hk1]

private theorem geo_eq_smul {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hs : SEQ_1.isRealSequence s)
    (hrec : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply s (n +ᶜ FUNCT_3.one) = a *ᶜ FUNCT_1.apply s n) :
    s = VALUED_1.smul (FUNCT_1.apply s (∅ : TarskiSet.{u})) (PREPOWER.GeoSeq a) := by
  obtain ⟨hgs, hgs_app⟩ := PREPOWER.def1 ha
  have hs0R := realSeq_apply_isReal (n := ∅) hs
  have hrhs := smul_isRealSeq hs0R hgs
  refine FUNCT_1.th2 hs.1.1 hrhs.1.1 ((realSeq_dom hs).trans (realSeq_dom hrhs).symm) fun n hn => ?_
  have hnN := mem_NAT_nat (realSeq_dom hs ▸ hn)
  refine NAT_1.sch_NatInd
    (P := fun k => FUNCT_1.apply s k = FUNCT_1.apply (VALUED_1.smul (FUNCT_1.apply s ∅) (PREPOWER.GeoSeq a)) k)
    ?_ ?_ n hnN
  · rw [smul_apply hs0R hgs NUMBERS.zero_mem_NAT, hgs_app ∅ NUMBERS.zero_mem_NAT, NEWTON.th4, mul_one_r hs0R]
  · intro k hk ih
    have hk_in := nat_mem_NAT hk
    have hk1_in := nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)
    rw [hrec k hk, ih, smul_apply hs0R hgs hk_in, smul_apply hs0R hgs hk1_in,
        hgs_app k hk_in, hgs_app _ hk1_in, NEWTON.th6 (rc ha) hk,
        XCMPLX_0.mul_comm (rc ha) (rc (XREAL_0.mul_isReal hs0R (PREPOWER.pow_isReal ha hk))),
        ← XCMPLX_1.th4 (rc hs0R) (rc (PREPOWER.pow_isReal ha hk)) (rc ha)]

/-- `SERIES_1:23` (`Th23`): If `a ≠ 1` and `∀ n, s.(n+1) = a * s.n`, then
`Partial_Sums(s).n = s.0 * (1 - a to_power (n+1)) / (1 - a)`. -/
theorem th23 {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha1 : a ≠ FUNCT_3.one)
    (hs : SEQ_1.isRealSequence s)
    (hrec : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply s (n +ᶜ FUNCT_3.one) = a *ᶜ FUNCT_1.apply s n) :
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (PartialSums s) n =
        FUNCT_1.apply s (∅ : TarskiSet.{u}) *ᶜ (FUNCT_3.one -ᶜ POWER.toPower a (n +ᶜ FUNCT_3.one)) /ᶜ (FUNCT_3.one -ᶜ a) := by
  obtain ⟨hgs, _⟩ := PREPOWER.def1 ha
  have hs0R := realSeq_apply_isReal (n := ∅) hs
  have heq := geo_eq_smul ha hs hrec
  intro n hn
  have hps_eq : PartialSums s = VALUED_1.smul (FUNCT_1.apply s ∅) (PartialSums (PREPOWER.GeoSeq a)) :=
    (congrArg PartialSums heq).trans (th9 hs0R hgs)
  rw [hps_eq, smul_apply hs0R (PartialSums_isRealSequence hgs) (nat_mem_NAT hn), th22 ha ha1 hn,
      XCMPLX_1.th74 (rc hs0R) (rc (XREAL_0.sub_isReal one_isReal (POWER.toPower_isReal ha)))
        (rc (XREAL_0.sub_isReal one_isReal ha))]

/-- `SERIES_1:24` (`Th24`): If `|a| < 1`, then `a GeoSeq` is summable and `Sum(a GeoSeq) = 1 / (1 - a)`. -/
theorem th24 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha1 : COMPLEX1.cabs a <ᵉ FUNCT_3.one) :
    isSummable (PREPOWER.GeoSeq a) ∧ Sum (PREPOWER.GeoSeq a) = FUNCT_3.one /ᶜ (FUNCT_3.one -ᶜ a) := by
  have ha_ne1 : a ≠ FUNCT_3.one := by
    intro h; rw [h, COMPLEX1.th43 one_isReal zero_lt_one.1] at ha1; exact ha1.2 rfl
  obtain ⟨hgs, _⟩ := PREPOWER.def1 ha
  have hps := PartialSums_isRealSequence hgs
  have h1aR : XREAL_0.isReal (FUNCT_3.one -ᶜ a) := XREAL_0.sub_isReal one_isReal ha
  obtain ⟨t, ht, ht_app⟩ := mkRealSeq (F := fun n => POWER.toPower a (n +ᶜ FUNCT_3.one))
    (fun _ _ => POWER.toPower_isReal ha)
  have ⟨ht_conv, ht_lim⟩ := th3 ha ht ha1 ht_app
  obtain ⟨c1, hc1, hc1_app⟩ := mkRealSeq (F := fun _ => FUNCT_3.one) (fun _ _ => one_isReal)
  have ⟨hc1_conv, hc1_lim⟩ := const_conv hc1 one_isReal hc1_app
  have hps_eq : PartialSums (PREPOWER.GeoSeq a) =
      VALUED_1.smul (FUNCT_3.one /ᶜ (FUNCT_3.one -ᶜ a)) (VALUED_1.fsub c1 t) := by
    have hrhs := smul_isRealSeq (XREAL_0.div_isReal one_isReal h1aR) (fsub_isRealSeq hc1 ht)
    refine FUNCT_1.th2 hps.1.1 hrhs.1.1 ((realSeq_dom hps).trans (realSeq_dom hrhs).symm) fun n hn => ?_
    have hn_in := realSeq_dom hps ▸ hn
    have hnN := mem_NAT_nat hn_in
    rw [th22 ha ha_ne1 hnN, smul_apply (XREAL_0.div_isReal one_isReal h1aR) (fsub_isRealSeq hc1 ht) hn_in,
        fsub_apply hc1 ht hn_in, hc1_app n hn_in, ht_app n hn_in,
        XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal h1aR))
          (rc (XREAL_0.sub_isReal one_isReal (POWER.toPower_isReal ha))),
        XCMPLX_1.th74 (rc (XREAL_0.sub_isReal one_isReal (POWER.toPower_isReal ha))) (rc one_isReal) (rc h1aR),
        mul_one_r (XREAL_0.sub_isReal one_isReal (POWER.toPower_isReal ha))]
  have hdiff_conv := SEQ_2.th11 hc1 ht hc1_conv ht_conv
  have hdiff_lim : SEQ_2.lim (VALUED_1.fsub c1 t) = FUNCT_3.one := by
    rw [SEQ_2.th12 hc1 ht hc1_conv ht_conv, hc1_lim, ht_lim, sub_zero_r one_isReal]
  unfold isSummable Sum
  rw [hps_eq]
  refine ⟨SEQ_2.th7 (XREAL_0.div_isReal one_isReal h1aR) (fsub_isRealSeq hc1 ht) hdiff_conv, ?_⟩
  rw [SEQ_2.th8 (XREAL_0.div_isReal one_isReal h1aR) (fsub_isRealSeq hc1 ht) hdiff_conv, hdiff_lim,
      mul_one_r (XREAL_0.div_isReal one_isReal h1aR)]

/-- `SERIES_1:25` (`Th25`): If `|a| < 1` and `∀ n, s.(n+1) = a * s.n`, then
`s` is summable and `Sum s = s.0 / (1 - a)`. -/
theorem th25 {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha1 : COMPLEX1.cabs a <ᵉ FUNCT_3.one)
    (hs : SEQ_1.isRealSequence s)
    (hrec : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply s (n +ᶜ FUNCT_3.one) = a *ᶜ FUNCT_1.apply s n) :
    isSummable s ∧ Sum s = FUNCT_1.apply s (∅ : TarskiSet.{u}) /ᶜ (FUNCT_3.one -ᶜ a) := by
  obtain ⟨hgs, _⟩ := PREPOWER.def1 ha
  have hs0R := realSeq_apply_isReal (n := ∅) hs
  have ⟨hsum_g, hlim_g⟩ := th24 ha ha1
  have heq := geo_eq_smul ha hs hrec
  have ⟨hsum, hlim⟩ := th10 hs0R hgs hsum_g
  refine ⟨heq.symm ▸ hsum, ?_⟩
  have hsum_eq : Sum s = FUNCT_1.apply s ∅ *ᶜ Sum (PREPOWER.GeoSeq a) :=
    (congrArg Sum heq).trans hlim
  rw [hsum_eq, hlim_g, XCMPLX_1.th74 (rc hs0R) (rc one_isReal) (rc (XREAL_0.sub_isReal one_isReal ha)), mul_one_r hs0R]

-- ============================================================================
-- Theorems 26–30: Ratio test and Root test
-- ============================================================================

private theorem not_summable_of_eventually_ge {s r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r)
    (hev : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → r ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply s n)) :
    ¬ isSummable s := by
  intro hsum
  obtain ⟨hc, hlim⟩ := th4 hs hsum
  obtain ⟨m, hm, hge⟩ := hev
  obtain ⟨n0, hn0, hlt⟩ := ((SEQ_2.def7 hs hc zero_isReal).mp hlim.symm) r hr hr0
  rcases le_total_r (mem_NAT_isReal hm) (mem_NAT_isReal hn0) with h | h
  · have h1 := hlt n0 hn0 (le_refl_r (mem_NAT_isReal hn0))
    rw [sub_zero_r (realSeq_apply_isReal hs)] at h1
    exact not_le_of_lt_r (COMPLEX1.cabs_isReal _) hr h1 (hge n0 hn0 h)
  · have h1 := hlt m hm h
    rw [sub_zero_r (realSeq_apply_isReal hs)] at h1
    exact not_le_of_lt_r (COMPLEX1.cabs_isReal _) hr h1 (hge m hm (le_refl_r (mem_NAT_isReal hm)))

/-- `SERIES_1:26` (`Th26`): Ratio test (convergence): if `s.n > 0`, `s1.n = s.(n+1)/s.n`,
`s1` is convergent and `lim s1 < 1`, then `s` is summable. -/
theorem th26 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hpos : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply s n ∧
      FUNCT_1.apply s1 n = FUNCT_1.apply s (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply s n)
    (hc1 : COMSEQ_2.isConvergent s1) (hlim1 : SEQ_2.lim s1 <ᵉ FUNCT_3.one) :
    isSummable s := by
  have hlR := SEQ_2.lim_isReal hs1 hc1
  have hl_nn : (∅ : TarskiSet.{u}) ≤ᵉ SEQ_2.lim s1 := by
    refine SEQ_2.th17 hs1 hc1 fun n hn => ?_
    rw [(hpos n hn).2]
    exact (XREAL_1.th139 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (hpos _ (nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural))).1 (hpos n hn).1).1
  let r : TarskiSet.{u} := (SEQ_2.lim s1 +ᶜ FUNCT_3.one) /ᶜ XCMPLX_1.two
  have hrR : XREAL_0.isReal r := XREAL_0.div_isReal (XREAL_0.add_isReal hlR one_isReal) two_isReal
  have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r := by
    have hnum : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim s1 +ᶜ FUNCT_3.one :=
      XREAL_1.th34 hlR one_isReal hl_nn zero_lt_one
    exact XREAL_1.th139 (XREAL_0.add_isReal hlR one_isReal) two_isReal hnum zero_lt_two
  have hl_lt_r : SEQ_2.lim s1 <ᵉ r := by
    have h1 : SEQ_2.lim s1 +ᶜ SEQ_2.lim s1 <ᵉ SEQ_2.lim s1 +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th8 hlR one_isReal hlR hlR hlim1 (le_refl_r hlR)
      rwa [XCMPLX_0.add_comm (rc one_isReal) (rc hlR)] at h
    have h2 := XREAL_1.th74 (XREAL_0.add_isReal hlR hlR) (XREAL_0.add_isReal hlR one_isReal) two_isReal zero_lt_two h1
    have hll : (SEQ_2.lim s1 +ᶜ SEQ_2.lim s1) /ᶜ XCMPLX_1.two = SEQ_2.lim s1 := by
      have hmul : SEQ_2.lim s1 *ᶜ XCMPLX_1.two = SEQ_2.lim s1 +ᶜ SEQ_2.lim s1 := by
        rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hlR) (rc one_isReal) (rc one_isReal), mul_one_r hlR]
      rw [← hmul]
      exact (XCMPLX_1.th89 (rc hlR) (rc two_isReal) (Ne.symm zero_lt_two.2)).symm
    rwa [hll] at h2
  have hr_lt_1 : r <ᵉ FUNCT_3.one := by
    have h1 := XREAL_1.th8 hlR one_isReal one_isReal one_isReal hlim1 (le_refl_r one_isReal)
    have h2 := XREAL_1.th74 (XREAL_0.add_isReal hlR one_isReal) (XREAL_0.add_isReal one_isReal one_isReal) two_isReal zero_lt_two h1
    rwa [← two_eq_one_add_one, XCMPLX_1.th60 (rc two_isReal) (Ne.symm zero_lt_two.2)] at h2
  let ε : TarskiSet.{u} := r -ᶜ SEQ_2.lim s1
  have hεR : XREAL_0.isReal ε := XREAL_0.sub_isReal hrR hlR
  have hε0 : (∅ : TarskiSet.{u}) <ᵉ ε := XREAL_1.th50 hlR hrR hl_lt_r
  obtain ⟨m, hm, hnear⟩ := ((SEQ_2.def7 hs1 hc1 hlR).mp rfl) ε hεR hε0
  have hmN := mem_NAT_nat hm
  have hratio : ∀ k, ORDINAL1.isNatural k →
      FUNCT_1.apply s ((m +ᶜ k) +ᶜ FUNCT_3.one) ≤ᵉ r *ᶜ FUNCT_1.apply s (m +ᶜ k) := by
    intro k hk
    have hmk_in := nat_mem_NAT (NAT_1.add_isNatural hmN hk)
    have hle_m : m ≤ᵉ m +ᶜ k := by
      have h := XREAL_1.th7 (nat_isReal hmN) (nat_isReal hmN) zero_isReal (nat_isReal hk)
        (le_refl_r (nat_isReal hmN)) (NAT_1.nat_nonneg hk)
      rwa [add_zero_r (nat_isReal hmN)] at h
    have h1 := hnear (m +ᶜ k) hmk_in hle_m
    have h2 := ((ABSVALUE.th5 (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hεR).mpr h1.1).2
    have h3 : FUNCT_1.apply s1 (m +ᶜ k) ≤ᵉ r := by
      have h := XREAL_1.th7 (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hεR hlR hlR h2 (le_refl_r hlR)
      dsimp only [ε] at h
      rwa [← XCMPLX_1.th27 (rc (realSeq_apply_isReal hs1)) (rc hlR),
           ← XCMPLX_1.th27 (rc hrR) (rc hlR)] at h
    rw [(hpos (m +ᶜ k) hmk_in).2] at h3
    have hmul := XREAL_1.th64 (XREAL_0.div_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)) hrR
      (realSeq_apply_isReal hs) h3 (hpos (m +ᶜ k) hmk_in).1.1
    rwa [XCMPLX_1.th87 (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hs))
      (Ne.symm (hpos (m +ᶜ k) hmk_in).1.2)] at hmul
  -- Build geometric majorant g.k = s.m * r^k and compare with s ^ m
  obtain ⟨g, hg, hg_app⟩ := mkRealSeq (F := fun k => FUNCT_1.apply s m *ᶜ NEWTON.pow r k)
    (fun k hk => XREAL_0.mul_isReal (realSeq_apply_isReal hs) (PREPOWER.pow_isReal hrR (mem_NAT_nat hk)))
  have hg_rec : ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply g (k +ᶜ FUNCT_3.one) = r *ᶜ FUNCT_1.apply g k := by
    intro k hk
    rw [hg_app _ (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)), hg_app _ (nat_mem_NAT hk),
        NEWTON.th6 (rc hrR) hk,
        XCMPLX_0.mul_comm (rc hrR) (rc (XREAL_0.mul_isReal (realSeq_apply_isReal hs) (PREPOWER.pow_isReal hrR hk))),
        ← XCMPLX_1.th4 (rc (realSeq_apply_isReal hs)) (rc (PREPOWER.pow_isReal hrR hk)) (rc hrR)]
  have hr_abs : COMPLEX1.cabs r <ᵉ FUNCT_3.one := by
    rw [COMPLEX1.th43 hrR hr_pos.1]; exact hr_lt_1
  have hg_sum : isSummable g := (th25 hrR hr_abs hg hg_rec).1
  have hsm := shift_isRealSeq hs hmN
  have hle_g : ∀ k, k ∈ NUMBERS.NAT → FUNCT_1.apply (NAT_1.shift s m) k ≤ᵉ FUNCT_1.apply g k := by
    intro k hk
    refine NAT_1.sch_NatInd
      (P := fun j => FUNCT_1.apply (NAT_1.shift s m) j ≤ᵉ FUNCT_1.apply g j) ?_ ?_ k (mem_NAT_nat hk)
    · rw [NAT_1.def3 s m zero_isNatural, zero_add_r (nat_isReal hmN),
          hg_app ∅ NUMBERS.zero_mem_NAT, NEWTON.th4, mul_one_r (realSeq_apply_isReal hs)]
      exact le_refl_r (realSeq_apply_isReal hs)
    · intro j hj ih
      have hj1 := NAT_1.add_isNatural hj one_isNatural
      rw [NAT_1.def3 s m hj1, hg_rec j hj]
      have hcomm : (j +ᶜ FUNCT_3.one) +ᶜ m = (m +ᶜ j) +ᶜ FUNCT_3.one := by
        rw [XCMPLX_0.add_comm (rc (nat_isReal hj1)) (rc (nat_isReal hmN)),
            XCMPLX_1.th1 (rc (nat_isReal hmN)) (rc (nat_isReal hj)) (rc one_isReal)]
      rw [hcomm]
      have hstep := hratio j hj
      have hmul := XREAL_1.th64 (realSeq_apply_isReal hsm) (realSeq_apply_isReal hg) hrR ih hr_pos.1
      rw [NAT_1.def3 s m hj, XCMPLX_0.add_comm (rc (nat_isReal hj)) (rc (nat_isReal hmN))] at hmul
      rw [XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc hrR),
          XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hg)) (rc hrR)] at hmul
      exact le_trans_r (realSeq_apply_isReal hs) (XREAL_0.mul_isReal hrR (realSeq_apply_isReal hs))
        (XREAL_0.mul_isReal hrR (realSeq_apply_isReal hg)) hstep hmul
  have hsm_sum : isSummable (NAT_1.shift s m) :=
    th19 hg hsm (fun k hk => by
      rw [NAT_1.def3 s m (mem_NAT_nat hk)]
      exact (hpos _ (nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hk) hmN))).1.1)
      hg_sum ⟨∅, NUMBERS.zero_mem_NAT, fun k hk _ => hle_g k hk⟩
  exact th13 hs ⟨m, hmN, hsm_sum⟩

/-- `SERIES_1:27` (`Th27`): Ratio test (divergence): if `s.n > 0` and eventually `s.(n+1)/s.n ≥ 1`,
then `s` is not summable. -/
theorem th27 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hpos : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply s n)
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
      FUNCT_3.one ≤ᵉ FUNCT_1.apply s (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply s n) :
    ¬ isSummable s := by
  obtain ⟨m, hm, hrat⟩ := hge
  have hmN := mem_NAT_nat hm
  refine not_summable_of_eventually_ge hs (realSeq_apply_isReal (n := m) hs) (hpos m hm) ⟨m, hm, fun n hn hmn => ?_⟩
  rw [COMPLEX1.th43 (realSeq_apply_isReal hs) (hpos n hn).1]
  obtain ⟨k, hk, rfl⟩ := NAT_1.th10 hmN (mem_NAT_nat hn) hmn
  refine NAT_1.sch_NatInd (P := fun j => FUNCT_1.apply s m ≤ᵉ FUNCT_1.apply s (m +ᶜ j)) ?_ ?_ k hk
  · rw [add_zero_r (nat_isReal hmN)]; exact le_refl_r (realSeq_apply_isReal hs)
  · intro j hj ih
    have hmj_in := nat_mem_NAT (NAT_1.add_isNatural hmN hj)
    have hle_m : m ≤ᵉ m +ᶜ j := by
      have h := XREAL_1.th7 (nat_isReal hmN) (nat_isReal hmN) zero_isReal (nat_isReal hj)
        (le_refl_r (nat_isReal hmN)) (NAT_1.nat_nonneg hj)
      rwa [add_zero_r (nat_isReal hmN)] at h
    have h1 := hrat (m +ᶜ j) hmj_in hle_m
    have h2 := XREAL_1.th64 one_isReal (XREAL_0.div_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs))
      (realSeq_apply_isReal hs) h1 (hpos (m +ᶜ j) hmj_in).1
    rw [one_mul_r (realSeq_apply_isReal hs),
        XCMPLX_1.th87 (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hs))
          (Ne.symm (hpos (m +ᶜ j) hmj_in).2)] at h2
    rw [XCMPLX_1.th1 (rc (nat_isReal hmN)) (rc (nat_isReal hj)) (rc one_isReal)]
    exact le_trans_r (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) ih h2

/-- `SERIES_1:28` (`Th28`): Root test (convergence): if `s.n ≥ 0`, `s1.n = n-root (s.n)`,
`s1` is convergent and `lim s1 < 1`, then `s` is summable. -/
theorem th28 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n ∧
      FUNCT_1.apply s1 n = POWER.nRoot n (FUNCT_1.apply s n))
    (hc1 : COMSEQ_2.isConvergent s1) (hlim1 : SEQ_2.lim s1 <ᵉ FUNCT_3.one) :
    isSummable s := by
  have hlR := SEQ_2.lim_isReal hs1 hc1
  -- Pick r = (max(0, lim s1) + 1) / 2, or simply max(lim s1, 0) < r < 1
  -- Actually for n ≥ 1, s1.n = n-root (s.n) ≥ 0, so lim s1 = lim (s1 ^ 1) ≥ 0!
  have hl_nn : (∅ : TarskiSet.{u}) ≤ᵉ SEQ_2.lim s1 := by
    have hsh := shift_isRealSeq hs1 one_isNatural
    have hsh_c := shift_isConvergent hs1 one_isNatural hc1
    rw [← SEQ_4.shift_lim hs1 (nat_mem_NAT one_isNatural) hc1]
    refine SEQ_2.th17 hsh hsh_c fun n hn => ?_
    have hn1N := NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural
    have hn1_ge1 : FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th7 zero_isReal (mem_NAT_isReal hn) one_isReal one_isReal
        (NAT_1.nat_nonneg (mem_NAT_nat hn)) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    rw [NAT_1.def3 s1 FUNCT_3.one (mem_NAT_nat hn), (hroot _ (nat_mem_NAT hn1N)).2]
    exact POWER.th7 (realSeq_apply_isReal hs) hn1N (hroot _ (nat_mem_NAT hn1N)).1 hn1_ge1
  let r : TarskiSet.{u} := (SEQ_2.lim s1 +ᶜ FUNCT_3.one) /ᶜ XCMPLX_1.two
  have hrR : XREAL_0.isReal r := XREAL_0.div_isReal (XREAL_0.add_isReal hlR one_isReal) two_isReal
  have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r :=
    XREAL_1.th139 (XREAL_0.add_isReal hlR one_isReal) two_isReal
      (XREAL_1.th34 hlR one_isReal hl_nn zero_lt_one) zero_lt_two
  have hl_lt_r : SEQ_2.lim s1 <ᵉ r := by
    have h1 : SEQ_2.lim s1 +ᶜ SEQ_2.lim s1 <ᵉ SEQ_2.lim s1 +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th8 hlR one_isReal hlR hlR hlim1 (le_refl_r hlR)
      rwa [XCMPLX_0.add_comm (rc one_isReal) (rc hlR)] at h
    have h2 := XREAL_1.th74 (XREAL_0.add_isReal hlR hlR) (XREAL_0.add_isReal hlR one_isReal) two_isReal zero_lt_two h1
    have hll : (SEQ_2.lim s1 +ᶜ SEQ_2.lim s1) /ᶜ XCMPLX_1.two = SEQ_2.lim s1 := by
      have hmul : SEQ_2.lim s1 *ᶜ XCMPLX_1.two = SEQ_2.lim s1 +ᶜ SEQ_2.lim s1 := by
        rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hlR) (rc one_isReal) (rc one_isReal), mul_one_r hlR]
      rw [← hmul]
      exact (XCMPLX_1.th89 (rc hlR) (rc two_isReal) (Ne.symm zero_lt_two.2)).symm
    rwa [hll] at h2
  have hr_lt_1 : r <ᵉ FUNCT_3.one := by
    have h1 := XREAL_1.th8 hlR one_isReal one_isReal one_isReal hlim1 (le_refl_r one_isReal)
    have h2 := XREAL_1.th74 (XREAL_0.add_isReal hlR one_isReal) (XREAL_0.add_isReal one_isReal one_isReal) two_isReal zero_lt_two h1
    rwa [← two_eq_one_add_one, XCMPLX_1.th60 (rc two_isReal) (Ne.symm zero_lt_two.2)] at h2
  let ε : TarskiSet.{u} := r -ᶜ SEQ_2.lim s1
  have hεR : XREAL_0.isReal ε := XREAL_0.sub_isReal hrR hlR
  have hε0 : (∅ : TarskiSet.{u}) <ᵉ ε := XREAL_1.th50 hlR hrR hl_lt_r
  obtain ⟨m0, hm0, hnear⟩ := ((SEQ_2.def7 hs1 hc1 hlR).mp rfl) ε hεR hε0
  let m : TarskiSet.{u} := m0 +ᶜ FUNCT_3.one
  have hmN : ORDINAL1.isNatural m := NAT_1.add_isNatural (mem_NAT_nat hm0) one_isNatural
  have hr_abs : COMPLEX1.cabs r <ᵉ FUNCT_3.one := by rw [COMPLEX1.th43 hrR hr_pos.1]; exact hr_lt_1
  obtain ⟨hgs, hgs_app⟩ := PREPOWER.def1 hrR
  refine th19 hgs hs (fun n hn => (hroot n hn).1) (th24 hrR hr_abs).1 ⟨m, nat_mem_NAT hmN, fun n hn hmn => ?_⟩
  have hnN := mem_NAT_nat hn
  have hm0_le_n : m0 ≤ᵉ n :=
    le_trans_r (mem_NAT_isReal hm0) (nat_isReal hmN) (nat_isReal hnN)
      (XREAL_1.th29 one_isReal (mem_NAT_isReal hm0) zero_lt_one).1 hmn
  have hn_ge1 : FUNCT_3.one ≤ᵉ n := by
    have h1 : FUNCT_3.one ≤ᵉ m := by
      have h := XREAL_1.th7 zero_isReal (mem_NAT_isReal hm0) one_isReal one_isReal
        (NAT_1.nat_nonneg (mem_NAT_nat hm0)) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    exact le_trans_r one_isReal (nat_isReal hmN) (nat_isReal hnN) h1 hmn
  have h1 := ((ABSVALUE.th5 (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hεR).mpr (hnear n hn hm0_le_n).1).2
  have hle_r : FUNCT_1.apply s1 n ≤ᵉ r := by
    have h := XREAL_1.th7 (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hεR hlR hlR h1 (le_refl_r hlR)
    dsimp only [ε] at h
    rwa [← XCMPLX_1.th27 (rc (realSeq_apply_isReal hs1)) (rc hlR),
         ← XCMPLX_1.th27 (rc hrR) (rc hlR)] at h
  rw [(hroot n hn).2] at hle_r
  rw [hgs_app n hn]
  have hpow := pow_mono_nonneg (POWER.nRoot_isReal n (FUNCT_1.apply s n)) hrR hnN
    (POWER.th7 (realSeq_apply_isReal hs) hnN (hroot n hn).1 hn_ge1) hle_r
  rwa [(POWER.th4 (realSeq_apply_isReal hs) hnN (Or.inl ⟨hn_ge1, (hroot n hn).1⟩)).1] at hpow

/-- `SERIES_1:29` (`Th29`): Root test (divergence): if `s.n ≥ 0`, `s1.n = n-root (s.n)`,
and eventually `s1.n ≥ 1`, then `s` is not summable. -/
theorem th29 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (_hs1 : SEQ_1.isRealSequence s1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n ∧
      FUNCT_1.apply s1 n = POWER.nRoot n (FUNCT_1.apply s n))
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → FUNCT_3.one ≤ᵉ FUNCT_1.apply s1 n) :
    ¬ isSummable s := by
  obtain ⟨m0, hm0, hge1⟩ := hge
  let m : TarskiSet.{u} := m0 +ᶜ FUNCT_3.one
  have hmN : ORDINAL1.isNatural m := NAT_1.add_isNatural (mem_NAT_nat hm0) one_isNatural
  refine not_summable_of_eventually_ge hs one_isReal zero_lt_one ⟨m, nat_mem_NAT hmN, fun n hn hmn => ?_⟩
  have hnN := mem_NAT_nat hn
  have hm0_le_n : m0 ≤ᵉ n :=
    le_trans_r (mem_NAT_isReal hm0) (nat_isReal hmN) (nat_isReal hnN)
      (XREAL_1.th29 one_isReal (mem_NAT_isReal hm0) zero_lt_one).1 hmn
  have hn_ge1 : FUNCT_3.one ≤ᵉ n := by
    have h1 : FUNCT_3.one ≤ᵉ m := by
      have h := XREAL_1.th7 zero_isReal (mem_NAT_isReal hm0) one_isReal one_isReal
        (NAT_1.nat_nonneg (mem_NAT_nat hm0)) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    exact le_trans_r one_isReal (nat_isReal hmN) (nat_isReal hnN) h1 hmn
  rw [COMPLEX1.th43 (realSeq_apply_isReal hs) (hroot n hn).1]
  have hr1 := hge1 n hn hm0_le_n
  rw [(hroot n hn).2] at hr1
  have hpow := pow_mono_nonneg one_isReal (POWER.nRoot_isReal n (FUNCT_1.apply s n)) hnN zero_lt_one.1 hr1
  rw [← POWER.th41 one_isReal hnN, POWER.th26 (nat_isReal hnN),
      (POWER.th4 (realSeq_apply_isReal hs) hnN (Or.inl ⟨hn_ge1, (hroot n hn).1⟩)).1] at hpow
  exact hpow

/-- `SERIES_1:30` (`Th30`): Root test (divergence via limit): if `s.n ≥ 0`, `s1.n = n-root (s.n)`,
`s1` is convergent and `lim s1 > 1`, then `s` is not summable. -/
theorem th30 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n ∧
      FUNCT_1.apply s1 n = POWER.nRoot n (FUNCT_1.apply s n))
    (hc1 : COMSEQ_2.isConvergent s1) (hlim1 : FUNCT_3.one <ᵉ SEQ_2.lim s1) :
    ¬ isSummable s := by
  have hlR := SEQ_2.lim_isReal hs1 hc1
  let ε : TarskiSet.{u} := SEQ_2.lim s1 -ᶜ FUNCT_3.one
  have hεR : XREAL_0.isReal ε := XREAL_0.sub_isReal hlR one_isReal
  have hε0 : (∅ : TarskiSet.{u}) <ᵉ ε := XREAL_1.th50 one_isReal hlR hlim1
  obtain ⟨m, hm, hnear⟩ := ((SEQ_2.def7 hs1 hc1 hlR).mp rfl) ε hεR hε0
  refine th29 hs hs1 hroot ⟨m, hm, fun n hn hmn => ?_⟩
  have h1 := ((ABSVALUE.th5 (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hεR).mpr (hnear n hn hmn).1).1
  have h2 := XREAL_1.th7 (XREAL_0.neg_isReal hεR) (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hlR hlR h1 (le_refl_r hlR)
  have hlhs : -ᶜ ε +ᶜ SEQ_2.lim s1 = FUNCT_3.one := by
    dsimp only [ε]
    rw [XCMPLX_1.th142 (rc hlR) (rc one_isReal),
        ← XCMPLX_1.th27 (rc one_isReal) (rc hlR)]
  rwa [hlhs, ← XCMPLX_1.th27 (rc (realSeq_apply_isReal hs1)) (rc hlR)] at h2

-- ============================================================================
-- Registration & Redefinition: k to_power n is natural / Element of NAT
-- ============================================================================

/-- Registration (`SERIES_1`): For natural `k` and `n`, `k to_power n` is natural. -/
theorem nat_toPower_isNatural {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (POWER.toPower k n) := by
  rw [POWER.th41 (nat_isReal hk) hn]
  refine NAT_1.sch_NatInd (P := fun j => ORDINAL1.isNatural (NEWTON.pow k j)) ?_ ?_ n hn
  · rw [NEWTON.th4]; exact one_isNatural
  · intro j hj ih
    rw [NEWTON.th6 (rc (nat_isReal hk)) hj]
    exact NAT_1.mul_isNatural ih hk

/-- Redefinition (`SERIES_1`): For natural `k` and `n`, `k to_power n ∈ NAT`. -/
theorem nat_toPower_mem_NAT {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    POWER.toPower k n ∈ NUMBERS.NAT :=
  nat_mem_NAT (nat_toPower_isNatural hk hn)

-- ============================================================================
-- Theorems 31–33: Cauchy condensation test and p-series
-- ============================================================================

/-- Helper: For a non-increasing sequence `s`, summing `k` consecutive terms `s.(a+1), ..., s.(a+k)`
satisfies `k * s.(a+k) ≤ PartialSums(s).(a+k) - PartialSums(s).a ≤ k * s.(a+1)`. -/
private theorem partialSums_block_bounds {s a k : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hni : VALUED_0.isNonIncreasing s)
    (ha : ORDINAL1.isNatural a) (hk : ORDINAL1.isNatural k) :
    k *ᶜ FUNCT_1.apply s (a +ᶜ k) ≤ᵉ
      FUNCT_1.apply (PartialSums s) (a +ᶜ k) -ᶜ FUNCT_1.apply (PartialSums s) a ∧
    FUNCT_1.apply (PartialSums s) (a +ᶜ k) -ᶜ FUNCT_1.apply (PartialSums s) a ≤ᵉ
      k *ᶜ FUNCT_1.apply s (a +ᶜ FUNCT_3.one) := by
  have hps := PartialSums_isRealSequence hs
  obtain ⟨_, _, _, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  refine NAT_1.sch_NatInd
    (P := fun j =>
      j *ᶜ FUNCT_1.apply s (a +ᶜ j) ≤ᵉ
        FUNCT_1.apply (PartialSums s) (a +ᶜ j) -ᶜ FUNCT_1.apply (PartialSums s) a ∧
      FUNCT_1.apply (PartialSums s) (a +ᶜ j) -ᶜ FUNCT_1.apply (PartialSums s) a ≤ᵉ
        j *ᶜ FUNCT_1.apply s (a +ᶜ FUNCT_3.one)) ?_ ?_ k hk
  · rw [add_zero_r (nat_isReal ha), zero_mul_r (realSeq_apply_isReal hs),
        zero_mul_r (realSeq_apply_isReal hs), sub_self_r (realSeq_apply_isReal hps)]
    exact ⟨le_refl_r zero_isReal, le_refl_r zero_isReal⟩
  · intro j hj ⟨ih_lo, ih_hi⟩
    have hajN := NAT_1.add_isNatural ha hj
    have haj1N := NAT_1.add_isNatural hajN one_isNatural
    have hj1N := NAT_1.add_isNatural hj one_isNatural
    rw [XCMPLX_1.th1 (rc (nat_isReal ha)) (rc (nat_isReal hj)) (rc one_isReal),
        hps_step _ hajN,
        XCMPLX_1.th29 (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hps))]
    constructor
    · have hs_dec : FUNCT_1.apply s ((a +ᶜ j) +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply s (a +ᶜ j) :=
        (SEQM_3.th8 hs).mp hni (a +ᶜ j) ((a +ᶜ j) +ᶜ FUNCT_3.one) (nat_mem_NAT hajN) (nat_mem_NAT haj1N)
          (XREAL_1.th29 one_isReal (nat_isReal hajN) zero_lt_one).1
      have hj_mul := XREAL_1.th64 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (nat_isReal hj) hs_dec (NAT_1.nat_nonneg hj)
      rw [XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hj)),
          XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hj))] at hj_mul
      have h1 := le_trans_r (XREAL_0.mul_isReal (nat_isReal hj) (realSeq_apply_isReal hs))
        (XREAL_0.mul_isReal (nat_isReal hj) (realSeq_apply_isReal hs))
        (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps)) hj_mul ih_lo
      have h2 := XREAL_1.th7 (XREAL_0.mul_isReal (nat_isReal hj) (realSeq_apply_isReal hs))
        (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))
        (realSeq_apply_isReal (n := (a +ᶜ j) +ᶜ FUNCT_3.one) hs)
        (realSeq_apply_isReal (n := (a +ᶜ j) +ᶜ FUNCT_3.one) hs)
        h1 (le_refl_r (realSeq_apply_isReal (n := (a +ᶜ j) +ᶜ FUNCT_3.one) hs))
      have hlhs : (j +ᶜ FUNCT_3.one) *ᶜ FUNCT_1.apply s ((a +ᶜ j) +ᶜ FUNCT_3.one) =
          j *ᶜ FUNCT_1.apply s ((a +ᶜ j) +ᶜ FUNCT_3.one) +ᶜ FUNCT_1.apply s ((a +ᶜ j) +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_0.mul_comm (rc (nat_isReal hj1N)) (rc (realSeq_apply_isReal hs)),
            XCMPLX_1.th8 (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hj)) (rc one_isReal),
            mul_one_r (realSeq_apply_isReal hs),
            XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hj))]
      rwa [← hlhs] at h2
    · have ha1_le : a +ᶜ FUNCT_3.one ≤ᵉ (a +ᶜ j) +ᶜ FUNCT_3.one := by
        have h1 : a ≤ᵉ a +ᶜ j := by
          have h := XREAL_1.th7 (nat_isReal ha) (nat_isReal ha) zero_isReal (nat_isReal hj)
            (le_refl_r (nat_isReal ha)) (NAT_1.nat_nonneg hj)
          rwa [add_zero_r (nat_isReal ha)] at h
        exact XREAL_1.th7 (nat_isReal ha) (nat_isReal hajN) one_isReal one_isReal h1 (le_refl_r one_isReal)
      have hs_dec : FUNCT_1.apply s ((a +ᶜ j) +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply s (a +ᶜ FUNCT_3.one) :=
        (SEQM_3.th8 hs).mp hni (a +ᶜ FUNCT_3.one) ((a +ᶜ j) +ᶜ FUNCT_3.one)
          (nat_mem_NAT (NAT_1.add_isNatural ha one_isNatural)) (nat_mem_NAT haj1N) ha1_le
      have h2 := XREAL_1.th7 (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))
        (XREAL_0.mul_isReal (nat_isReal hj) (realSeq_apply_isReal hs))
        (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) ih_hi hs_dec
      have hrhs : (j +ᶜ FUNCT_3.one) *ᶜ FUNCT_1.apply s (a +ᶜ FUNCT_3.one) =
          j *ᶜ FUNCT_1.apply s (a +ᶜ FUNCT_3.one) +ᶜ FUNCT_1.apply s (a +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_0.mul_comm (rc (nat_isReal hj1N)) (rc (realSeq_apply_isReal hs)),
            XCMPLX_1.th8 (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hj)) (rc one_isReal),
            mul_one_r (realSeq_apply_isReal hs),
            XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hj))]
      rwa [← hrhs] at h2

private theorem two_pow_ge_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_3.one ≤ᵉ POWER.toPower XCMPLX_1.two n := by
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_3.one ≤ᵉ POWER.toPower XCMPLX_1.two k) ?_ ?_ n hn
  · rw [POWER.th24 two_isReal]; exact le_refl_r one_isReal
  · intro k hk ih
    rw [POWER.th27 two_isReal (nat_isReal hk) one_isReal zero_lt_two, POWER.th25 two_isReal]
    have h12 : FUNCT_3.one ≤ᵉ XCMPLX_1.two := by
      rw [two_eq_one_add_one]; exact (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1
    have h := XREAL_1.th66 one_isReal (POWER.toPower_isReal two_isReal) one_isReal two_isReal
      zero_lt_one.1 ih zero_lt_one.1 h12
    rwa [mul_one_r one_isReal] at h

private theorem nat_le_two_pow {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ≤ᵉ POWER.toPower XCMPLX_1.two n := by
  refine NAT_1.sch_NatInd (P := fun k => k ≤ᵉ POWER.toPower XCMPLX_1.two k) ?_ ?_ n hn
  · rw [POWER.th24 two_isReal]; exact zero_lt_one.1
  · intro k hk ih
    rw [POWER.th27 two_isReal (nat_isReal hk) one_isReal zero_lt_two, POWER.th25 two_isReal,
        mul_two_r (POWER.toPower_isReal two_isReal)]
    exact XREAL_1.th7 (nat_isReal hk) (POWER.toPower_isReal two_isReal) one_isReal (POWER.toPower_isReal two_isReal)
      ih (two_pow_ge_one hk)

/-- `SERIES_1:31` (`Th31`): Cauchy condensation test: if `s` is non-increasing, `s.n ≥ 0`,
and `s1.n = (2 to_power n) * s.(2 to_power n)`, then `s` is summable iff `s1` is summable. -/
theorem th31 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hni : VALUED_0.isNonIncreasing s)
    (hcond : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n ∧
      FUNCT_1.apply s1 n = POWER.toPower XCMPLX_1.two n *ᶜ FUNCT_1.apply s (POWER.toPower XCMPLX_1.two n)) :
    isSummable s ↔ isSummable s1 := by
  have hps := PartialSums_isRealSequence hs
  have hps1 := PartialSums_isRealSequence hs1
  obtain ⟨_, _, hps0, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  obtain ⟨_, _, hps1_0, hps1_step⟩ := def1 (realSeq_isManySortedSet hs1) (realSeq_isComplexValued hs1)
  have hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n := fun n hn => (hcond n hn).1
  have hnn1 : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s1 n := fun n hn => by
    rw [(hcond n hn).2]
    exact XREAL_1.th127 (POWER.toPower_isReal two_isReal) (realSeq_apply_isReal hs)
      (POWER.th34 two_isReal (mem_NAT_isReal hn) zero_lt_two).1
      (hnn _ (nat_toPower_mem_NAT two_isNatural (mem_NAT_nat hn)))
  -- Key bound 1: PartialSums(s).(2^(n+1) - 1) ≤ s.0 + PartialSums(s1).n
  -- Even cleaner without subtraction: let p(n) = 2^n - 1 (natural since 2^n ≥ 1), or prove for 2^(n+1) directly!
  -- Actually: PartialSums(s).(2^n) ≤ s.0 + PartialSums(s1).n is ALSO true?
  -- Check n=0: PartialSums(s).1 = s.0 + s.1 = s.0 + 1*s.1 = s.0 + s1.0. YES!!
  -- Check n -> n+1: PartialSums(s).(2^(n+1)) - PartialSums(s).(2^n) = sum of 2^n terms s.(2^n+1)..s.(2^(n+1))
  --   ≤ 2^n * s.(2^n+1) ≤ 2^n * s.(2^n) = s1.n? Wait: s1.(n+1) = 2^(n+1) * s.(2^(n+1)), not 2^n * s.(2^n)!
  -- Better: PartialSums(s).(2^(n+1)) - PartialSums(s).(2^n) ≤ 2^n * s.(2^n) = s1.n,
  --   so PartialSums(s).(2^n) ≤ s.0 + PartialSums(s1).n (in fact ≤ s.0 + s.1 + ...)!
  -- Let's check:
  --   n = 0: PartialSums(s).(2^0) = s.0 + s.1 = s.0 + s1.0 ≤ s.0 + 2 * PartialSums(s1).0!
  --   n -> n+1: PartialSums(s).(2^(n+1)) = PartialSums(s).(2^n) + (PartialSums(s).(2^n + 2^n) - PartialSums(s).(2^n))
  --     ≤ PartialSums(s).(2^n) + 2^n * s.(2^n + 1) ≤ PartialSums(s).(2^n) + 2^n * s.(2^n) = PartialSums(s).(2^n) + s1.n!
  --   WAIT A SECOND! That gives PartialSums(s).(2^n) ≤ s.0 + s.1 + PartialSums(s1).n (with NO subtraction at all)!!
  --   Let's check:
  --     n = 0: PartialSums(s).1 = s.0 + s.1 ≤ s.0 + s.1 + s1.0 (since s1.0 ≥ 0)!
  --     n -> n+1: PartialSums(s).(2^(n+1)) ≤ PartialSums(s).(2^n) + s1.n ≤ s.0 + s.1 + PartialSums(s1).n + s1.n?
  --     Wait: s1.n is already inside PartialSums(s1).n, we want s1.(n+1)!
  --     Better: PartialSums(s).(2^n) ≤ s.0 + 2 * PartialSums(s1).n? No, even simpler:
  --     PartialSums(s).(2^n) - s.0 ≤ PartialSums(s1).(n-1) + s1.n?
  --     Just prove: PartialSums(s).(2^n) ≤ s.0 + PartialSums(s1).n + s1.n (i.e. ≤ s.0 + 2 * PartialSums(s1).n)?
  --     WAIT: for n -> n+1, we add 2^n * s.(2^n) = s1.n, NOT s1.(n+1)!
  --     So prove by induction on n:
  --       PartialSums(s).(2^(n+1)) ≤ s.0 + s.1 + PartialSums(s1).n!
  --     CHECK THAT!!
  --       n = 0: 2^1 = 2, PartialSums(s).2 = s.0 + s.1 + s.2 ≤ s.0 + s.1 + s.1 = s.0 + s.1 + s1.0! YES!!
  --       n -> n+1: 2^(n+2) = 2^(n+1) + 2^(n+1), so
  --         PartialSums(s).(2^(n+2)) - PartialSums(s).(2^(n+1)) ≤ 2^(n+1) * s.(2^(n+1) + 1) ≤ 2^(n+1) * s.(2^(n+1)) = s1.(n+1)!!
  --         Adding IH: PartialSums(s).(2^(n+2)) ≤ s.0 + s.1 + PartialSums(s1).n + s1.(n+1) = s.0 + s.1 + PartialSums(s1).(n+1)!!
  --     OH!! ZERO SUBTRACTION!! PURE MAGIC!!
  have hbound1 : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ≤ᵉ
        (FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one) +ᶜ FUNCT_1.apply (PartialSums s1) n := by
    intro n hn
    refine NAT_1.sch_NatInd
      (P := fun k => FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one)) ≤ᵉ
        (FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one) +ᶜ FUNCT_1.apply (PartialSums s1) k) ?_ ?_ n hn
    · have hps_at1 : FUNCT_1.apply (PartialSums s) FUNCT_3.one = FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one := by
        have h := hps_step ∅ zero_isNatural
        rwa [zero_add_r one_isReal, hps0] at h
      rw [zero_add_r one_isReal, POWER.th25 two_isReal, two_eq_one_add_one,
          hps_step FUNCT_3.one one_isNatural, hps_at1,
          hps1_0, (hcond ∅ NUMBERS.zero_mem_NAT).2, POWER.th24 two_isReal,
          one_mul_r (realSeq_apply_isReal hs)]
      have hs21 : FUNCT_1.apply s (FUNCT_3.one +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply s FUNCT_3.one :=
        (SEQM_3.th8 hs).mp hni FUNCT_3.one (FUNCT_3.one +ᶜ FUNCT_3.one) (nat_mem_NAT one_isNatural)
          (nat_mem_NAT (NAT_1.add_isNatural one_isNatural one_isNatural))
          (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1
      exact XREAL_1.th7 (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs))
        (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs))
        (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
        (le_refl_r (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs))) hs21
    · intro k hk ih
      have hk1 := NAT_1.add_isNatural hk one_isNatural
      have hp1N := nat_toPower_isNatural two_isNatural hk1
      have hp2_eq : POWER.toPower XCMPLX_1.two ((k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) =
          POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one) +ᶜ POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one) := by
        rw [POWER.th27 two_isReal (nat_isReal hk1) one_isReal zero_lt_two, POWER.th25 two_isReal,
            mul_two_r (POWER.toPower_isReal two_isReal)]
      rw [hp2_eq, hps1_step k hk]
      have hblk := (partialSums_block_bounds hs hni hp1N hp1N).2
      have hdec : FUNCT_1.apply s (POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) ≤ᵉ
          FUNCT_1.apply s (POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one)) :=
        (SEQM_3.th8 hs).mp hni _ _ (nat_mem_NAT hp1N) (nat_mem_NAT (NAT_1.add_isNatural hp1N one_isNatural))
          (XREAL_1.th29 one_isReal (nat_isReal hp1N) zero_lt_one).1
      have hmul := XREAL_1.th64 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (nat_isReal hp1N) hdec (NAT_1.nat_nonneg hp1N)
      rw [XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hp1N)),
          XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hs)) (rc (nat_isReal hp1N)),
          ← (hcond (k +ᶜ FUNCT_3.one) (nat_mem_NAT hk1)).2] at hmul
      have hdiff_le := le_trans_r (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))
        (XREAL_0.mul_isReal (nat_isReal hp1N) (realSeq_apply_isReal hs)) (realSeq_apply_isReal hs1) hblk hmul
      have hadd := XREAL_1.th7 (realSeq_apply_isReal hps)
        (XREAL_0.add_isReal (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)) (realSeq_apply_isReal hps1))
        (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps)) (realSeq_apply_isReal hs1)
        ih hdiff_le
      rw [XCMPLX_0.add_comm (rc (realSeq_apply_isReal hps)) (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))),
          ← XCMPLX_1.th27 (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hps)),
          ← XCMPLX_1.th1 (rc (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)))
            (rc (realSeq_apply_isReal hps1)) (rc (realSeq_apply_isReal hs1))] at hadd
      exact hadd
  -- Key bound 2: PartialSums(s1).n ≤ 2 * PartialSums(s).(2^n)
  -- Check n=0: s1.0 = s.1 ≤ 2*(s.0 + s.1) = 2 * PartialSums(s).1!
  -- Check n -> n+1: 2 * (PartialSums(s).(2^(n+1)) - PartialSums(s).(2^n)) ≥ 2 * (2^n * s.(2^(n+1))) = 2^(n+1) * s.(2^(n+1)) = s1.(n+1)!
  have hbound2 : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (PartialSums s1) n ≤ᵉ
        XCMPLX_1.two *ᶜ FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two n) := by
    intro n hn
    refine NAT_1.sch_NatInd
      (P := fun k => FUNCT_1.apply (PartialSums s1) k ≤ᵉ
        XCMPLX_1.two *ᶜ FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two k)) ?_ ?_ n hn
    · have hps_at1 : FUNCT_1.apply (PartialSums s) FUNCT_3.one = FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one := by
        have h := hps_step ∅ zero_isNatural
        rwa [zero_add_r one_isReal, hps0] at h
      rw [hps1_0, (hcond ∅ NUMBERS.zero_mem_NAT).2, POWER.th24 two_isReal, one_mul_r (realSeq_apply_isReal hs),
          hps_at1, two_mul_r (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs))]
      have h01 : FUNCT_1.apply s FUNCT_3.one ≤ᵉ FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one := by
        have h := XREAL_1.th7 zero_isReal (realSeq_apply_isReal (n := ∅) hs)
          (realSeq_apply_isReal (n := FUNCT_3.one) hs) (realSeq_apply_isReal (n := FUNCT_3.one) hs)
          (hnn ∅ NUMBERS.zero_mem_NAT) (le_refl_r (realSeq_apply_isReal (n := FUNCT_3.one) hs))
        rwa [zero_add_r (realSeq_apply_isReal hs)] at h
      -- Simpler: 0 ≤ s.0 + s.1
      have hnn01 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one := by
        have h := XREAL_1.th7 zero_isReal (realSeq_apply_isReal hs) zero_isReal (realSeq_apply_isReal hs)
          (hnn ∅ NUMBERS.zero_mem_NAT) (hnn FUNCT_3.one (nat_mem_NAT one_isNatural))
        rwa [add_zero_r zero_isReal] at h
      have h2 := XREAL_1.th7 (realSeq_apply_isReal hs) (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs))
        zero_isReal (XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)) h01 hnn01
      rwa [add_zero_r (realSeq_apply_isReal hs)] at h2
    · intro k hk ih
      have hk1 := NAT_1.add_isNatural hk one_isNatural
      have hpN := nat_toPower_isNatural two_isNatural hk
      have hp1_eq : POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one) =
          POWER.toPower XCMPLX_1.two k +ᶜ POWER.toPower XCMPLX_1.two k := by
        rw [POWER.th27 two_isReal (nat_isReal hk) one_isReal zero_lt_two, POWER.th25 two_isReal,
            mul_two_r (POWER.toPower_isReal two_isReal)]
      have hblk := (partialSums_block_bounds hs hni hpN hpN).1
      rw [← hp1_eq] at hblk
      have hmul2 := XREAL_1.th64 (XREAL_0.mul_isReal (nat_isReal hpN) (realSeq_apply_isReal hs))
        (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps)) two_isReal hblk zero_lt_two.1
      have hlhs : POWER.toPower XCMPLX_1.two k *ᶜ FUNCT_1.apply s (POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one)) *ᶜ XCMPLX_1.two =
          FUNCT_1.apply s1 (k +ᶜ FUNCT_3.one) := by
        rw [(hcond (k +ᶜ FUNCT_3.one) (nat_mem_NAT hk1)).2,
            POWER.th27 two_isReal (nat_isReal hk) one_isReal zero_lt_two, POWER.th25 two_isReal,
            XCMPLX_0.mul_comm (rc (XREAL_0.mul_isReal (nat_isReal hpN) (realSeq_apply_isReal hs))) (rc two_isReal),
            XCMPLX_1.th4 (rc two_isReal) (rc (nat_isReal hpN)) (rc (realSeq_apply_isReal hs)),
            XCMPLX_0.mul_comm (rc two_isReal) (rc (nat_isReal hpN))]
      rw [hlhs, XCMPLX_0.mul_comm (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))) (rc two_isReal)] at hmul2
      rw [hps1_step k hk]
      have hadd := XREAL_1.th7 (realSeq_apply_isReal hps1) (XREAL_0.mul_isReal two_isReal (realSeq_apply_isReal hps))
        (realSeq_apply_isReal hs1) (XREAL_0.mul_isReal two_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps)))
        ih hmul2
      have hrhs : XCMPLX_1.two *ᶜ FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two k) +ᶜ
          XCMPLX_1.two *ᶜ (FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one)) -ᶜ
            FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two k)) =
          XCMPLX_1.two *ᶜ FUNCT_1.apply (PartialSums s) (POWER.toPower XCMPLX_1.two (k +ᶜ FUNCT_3.one)) := by
        rw [← XCMPLX_1.th8 (rc two_isReal) (rc (realSeq_apply_isReal hps))
              (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))),
            XCMPLX_0.add_comm (rc (realSeq_apply_isReal hps))
              (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))),
            ← XCMPLX_1.th27 (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hps))]
      rwa [hrhs] at hadd
  -- Now equivalence via th17 (bounded_above ↔ summable)
  rw [← th17 hs hnn, ← th17 hs1 hnn1]
  constructor
  · intro hba
    obtain ⟨r, hr, hrbnd⟩ := (SEQ_2.def3 hps).mp hba
    refine (SEQ_2.def3 hps1).mpr ⟨XCMPLX_1.two *ᶜ r, XREAL_0.mul_isReal two_isReal hr, fun n hn => ?_⟩
    have hnN := mem_NAT_nat hn
    have h1 := hbound2 n hnN
    have h2 := hrbnd (POWER.toPower XCMPLX_1.two n) (nat_toPower_mem_NAT two_isNatural hnN)
    have h3 := XREAL_1.th68 (realSeq_apply_isReal hps) hr two_isReal zero_lt_two h2
    rw [XCMPLX_0.mul_comm (rc (realSeq_apply_isReal hps)) (rc two_isReal),
        XCMPLX_0.mul_comm (rc hr) (rc two_isReal)] at h3
    exact lt_of_le_of_lt_r (realSeq_apply_isReal hps1) (XREAL_0.mul_isReal two_isReal (realSeq_apply_isReal hps))
      (XREAL_0.mul_isReal two_isReal hr) h1 h3
  · intro hba1
    obtain ⟨r, hr, hrbnd⟩ := (SEQ_2.def3 hps1).mp hba1
    let c := FUNCT_1.apply s ∅ +ᶜ FUNCT_1.apply s FUNCT_3.one
    have hcR : XREAL_0.isReal c := XREAL_0.add_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
    refine (SEQ_2.def3 hps).mpr ⟨c +ᶜ r, XREAL_0.add_isReal hcR hr, fun n hn => ?_⟩
    have hnN := mem_NAT_nat hn
    have hn1N := NAT_1.add_isNatural hnN one_isNatural
    have hn_le_2 : n ≤ᵉ POWER.toPower XCMPLX_1.two (n +ᶜ FUNCT_3.one) :=
      le_trans_r (nat_isReal hnN) (nat_isReal hn1N) (POWER.toPower_isReal two_isReal)
        (XREAL_1.th29 one_isReal (nat_isReal hnN) zero_lt_one).1 (nat_le_two_pow hn1N)
    have hmono := (SEQM_3.th6 hps).mp (th16 hs hnn) n (POWER.toPower XCMPLX_1.two (n +ᶜ FUNCT_3.one))
      hn (nat_toPower_mem_NAT two_isNatural hn1N) hn_le_2
    have h1 := le_trans_r (realSeq_apply_isReal hps) (realSeq_apply_isReal hps)
      (XREAL_0.add_isReal hcR (realSeq_apply_isReal hps1)) hmono (hbound1 n hnN)
    have h2 : c +ᶜ FUNCT_1.apply (PartialSums s1) n <ᵉ c +ᶜ r := by
      have h := XREAL_1.th8 (realSeq_apply_isReal hps1) hr hcR hcR (hrbnd n hn) (le_refl_r hcR)
      rwa [XCMPLX_0.add_comm (rc (realSeq_apply_isReal hps1)) (rc hcR),
           XCMPLX_0.add_comm (rc hr) (rc hcR)] at h
    exact lt_of_le_of_lt_r (realSeq_apply_isReal hps) (XREAL_0.add_isReal hcR (realSeq_apply_isReal hps1))
      (XREAL_0.add_isReal hcR hr) h1 h2

/-- `SERIES_1:32` (`Th32`): p-series (convergence): if `p > 1` and `s.n = 1 / (n to_power p)`
for `n ≥ 1`, then `s` is summable. -/
theorem th32 {p s : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hp1 : FUNCT_3.one <ᵉ p)
    (hs : SEQ_1.isRealSequence s)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_3.one ≤ᵉ n →
      FUNCT_1.apply s n = FUNCT_3.one /ᶜ POWER.toPower n p) :
    isSummable s := by
  -- Define t with t.0 = 1 and t.n = 1 / n^p for n ≥ 1
  obtain ⟨t, ht, ht_app⟩ := mkRealSeq (F := fun n =>
    letI := Classical.propDecidable (n = ∅)
    if n = ∅ then FUNCT_3.one else FUNCT_3.one /ᶜ POWER.toPower n p)
    (fun n hn => by
      by_cases h0 : n = ∅
      · rw [ite_eq_left h0]; exact one_isReal
      · rw [ite_eq_right h0]; exact XREAL_0.div_isReal one_isReal (POWER.toPower_isReal (mem_NAT_isReal hn)))
  have ht_ge1 : ∀ n, n ∈ NUMBERS.NAT → FUNCT_3.one ≤ᵉ n →
      FUNCT_1.apply t n = FUNCT_3.one /ᶜ POWER.toPower n p := by
    intro n hn hn1
    have hne : n ≠ ∅ := fun h => not_le_of_lt_r zero_isReal one_isReal zero_lt_one (h ▸ hn1)
    rw [ht_app n hn, ite_eq_right hne]
  have hp_pos : (∅ : TarskiSet.{u}) <ᵉ p := lt_trans_r zero_isReal one_isReal hp zero_lt_one hp1
  have ht_ni : VALUED_0.isNonIncreasing t := by
    refine (SEQM_3.th8 ht).mpr fun n m hn hm hnm => ?_
    by_cases hn0 : n = ∅
    · rw [hn0, ht_app ∅ NUMBERS.zero_mem_NAT, ite_eq_left rfl]
      by_cases hm0 : m = ∅
      · rw [hm0, ht_app ∅ NUMBERS.zero_mem_NAT, ite_eq_left rfl]; exact le_refl_r one_isReal
      · have hm1 : FUNCT_3.one ≤ᵉ m := nat_ge_one_of_ne_zero (mem_NAT_nat hm) hm0
        rw [ht_ge1 m hm hm1]
        have hmp_ge1 : FUNCT_3.one ≤ᵉ POWER.toPower m p := by
          by_cases hm_eq1 : m = FUNCT_3.one
          · rw [hm_eq1, POWER.th26 hp]; exact le_refl_r one_isReal
          · have h := (POWER.th37 one_isReal (mem_NAT_isReal hm) hp zero_lt_one ⟨hm1, Ne.symm hm_eq1⟩ hp_pos).1
            rwa [POWER.th26 hp] at h
        have hdiv := XREAL_1.th85 one_isReal (POWER.toPower_isReal (mem_NAT_isReal hm)) zero_lt_one hmp_ge1
        rw [← XCMPLX_1.th215 (rc (POWER.toPower_isReal (mem_NAT_isReal hm))),
            ← XCMPLX_1.th215 (rc one_isReal), XCMPLX_1.th60 (rc one_isReal) one_ne_zero] at hdiv
        exact hdiv
    · have hn1 : FUNCT_3.one ≤ᵉ n := nat_ge_one_of_ne_zero (mem_NAT_nat hn) hn0
      have hm1 : FUNCT_3.one ≤ᵉ m := le_trans_r one_isReal (mem_NAT_isReal hn) (mem_NAT_isReal hm) hn1 hnm
      rw [ht_ge1 n hn hn1, ht_ge1 m hm hm1]
      have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := lt_of_lt_of_le_r zero_isReal one_isReal (mem_NAT_isReal hn) zero_lt_one hn1
      have hpow_le : POWER.toPower n p ≤ᵉ POWER.toPower m p := by
        by_cases heq : n = m
        · rw [heq]; exact le_refl_r (POWER.toPower_isReal (mem_NAT_isReal hm))
        · exact (POWER.th37 (mem_NAT_isReal hn) (mem_NAT_isReal hm) hp hn_pos ⟨hnm, heq⟩ hp_pos).1
      have hdiv := XREAL_1.th85 (POWER.toPower_isReal (mem_NAT_isReal hn)) (POWER.toPower_isReal (mem_NAT_isReal hm))
        (POWER.th34 (mem_NAT_isReal hn) hp hn_pos) hpow_le
      rw [← XCMPLX_1.th215 (rc (POWER.toPower_isReal (mem_NAT_isReal hn))),
          ← XCMPLX_1.th215 (rc (POWER.toPower_isReal (mem_NAT_isReal hm)))] at hdiv
      exact hdiv
  -- Build condensed sequence t1.n = 2^n * t.(2^n) = (2^(1-p))^n
  let q : TarskiSet.{u} := POWER.toPower XCMPLX_1.two (FUNCT_3.one -ᶜ p)
  have hqR : XREAL_0.isReal q := POWER.toPower_isReal two_isReal
  have hq_pos : (∅ : TarskiSet.{u}) <ᵉ q := POWER.th34 two_isReal (XREAL_0.sub_isReal one_isReal hp) zero_lt_two
  have h1p_neg : FUNCT_3.one -ᶜ p <ᵉ (∅ : TarskiSet.{u}) := XREAL_1.th49 one_isReal hp hp1
  have hq_lt1 : q <ᵉ FUNCT_3.one := by
    have h := POWER.th39 (XREAL_0.sub_isReal one_isReal hp) zero_isReal two_isReal
      h1p_neg (by rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one)
    rwa [POWER.th24 two_isReal] at h
  have hq_abs : COMPLEX1.cabs q <ᵉ FUNCT_3.one := by rw [COMPLEX1.th43 hqR hq_pos.1]; exact hq_lt1
  obtain ⟨hgs, hgs_app⟩ := PREPOWER.def1 hqR
  have ht_cond : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply t n ∧
      FUNCT_1.apply (PREPOWER.GeoSeq q) n =
        POWER.toPower XCMPLX_1.two n *ᶜ FUNCT_1.apply t (POWER.toPower XCMPLX_1.two n) := by
    intro n hn
    have hnN := mem_NAT_nat hn
    constructor
    · by_cases h0 : n = ∅
      · rw [h0, ht_app ∅ NUMBERS.zero_mem_NAT, ite_eq_left rfl]; exact zero_lt_one.1
      · have hn1 : FUNCT_3.one ≤ᵉ n := nat_ge_one_of_ne_zero hnN h0
        rw [ht_ge1 n hn hn1]
        exact (XREAL_1.th139 one_isReal (POWER.toPower_isReal (mem_NAT_isReal hn)) zero_lt_one
          (POWER.th34 (mem_NAT_isReal hn) hp (lt_of_lt_of_le_r zero_isReal one_isReal (mem_NAT_isReal hn) zero_lt_one hn1))).1
    · rw [hgs_app n hn, ← POWER.th41 hqR hnN,
          ht_ge1 (POWER.toPower XCMPLX_1.two n) (nat_toPower_mem_NAT two_isNatural hnN) (two_pow_ge_one hnN),
          XCMPLX_1.th74 (rc (POWER.toPower_isReal two_isReal)) (rc one_isReal) (rc (POWER.toPower_isReal (POWER.toPower_isReal two_isReal))),
          mul_one_r (POWER.toPower_isReal two_isReal),
          POWER.th33 two_isReal (nat_isReal hnN) hp zero_lt_two,
          ← POWER.th29 two_isReal (nat_isReal hnN) (XREAL_0.mul_isReal (nat_isReal hnN) hp) zero_lt_two]
      dsimp only [q]
      rw [POWER.th33 two_isReal (XREAL_0.sub_isReal one_isReal hp) (nat_isReal hnN) zero_lt_two]
      congr 1
      rw [XCMPLX_0.mul_comm (rc (XREAL_0.sub_isReal one_isReal hp)) (rc (nat_isReal hnN)),
          XCMPLX_1.th40 (rc (nat_isReal hnN)) (rc one_isReal) (rc hp), mul_one_r (nat_isReal hnN)]
  have ht_sum : isSummable t := (th31 ht hgs ht_ni ht_cond).mpr (th24 hqR hq_abs).1
  have hsh_eq : NAT_1.shift s FUNCT_3.one = NAT_1.shift t FUNCT_3.one := by
    have h1 := shift_isRealSeq hs one_isNatural
    have h2 := shift_isRealSeq ht one_isNatural
    refine FUNCT_1.th2 h1.1.1 h2.1.1 ((realSeq_dom h1).trans (realSeq_dom h2).symm) fun n hn => ?_
    have hnN := mem_NAT_nat (realSeq_dom h1 ▸ hn)
    have hn1N := NAT_1.add_isNatural hnN one_isNatural
    have hn1_ge1 : FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th7 zero_isReal (nat_isReal hnN) one_isReal one_isReal (NAT_1.nat_nonneg hnN) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    rw [NAT_1.def3 s FUNCT_3.one hnN, NAT_1.def3 t FUNCT_3.one hnN,
        happ _ (nat_mem_NAT hn1N) hn1_ge1, ht_ge1 _ (nat_mem_NAT hn1N) hn1_ge1]
  exact th13 hs ⟨FUNCT_3.one, one_isNatural, hsh_eq ▸ th12 ht ht_sum one_isNatural⟩

/-- `SERIES_1:33` (`Th33`): p-series (divergence): if `p ≤ 1` and `s.n = 1 / (n to_power p)`
for `n ≥ 1`, then `s` is not summable. -/
theorem th33 {p s : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hp1 : p ≤ᵉ FUNCT_3.one)
    (hs : SEQ_1.isRealSequence s)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_3.one ≤ᵉ n →
      FUNCT_1.apply s n = FUNCT_3.one /ᶜ POWER.toPower n p) :
    ¬ isSummable s := by
  -- Compare s with harmonic series h.n = 1/n (for n ≥ 1): since p ≤ 1, n^p ≤ n^1 = n, so 1/n ≤ 1/n^p!
  -- And harmonic series diverges by Cauchy condensation: 2^n * (1/2^n) = 1 doesn't converge to 0!
  obtain ⟨h, hh, hh_app⟩ := mkRealSeq (F := fun n =>
    letI := Classical.propDecidable (n = ∅)
    if n = ∅ then FUNCT_3.one else FUNCT_3.one /ᶜ n)
    (fun n hn => by
      by_cases h0 : n = ∅
      · rw [ite_eq_left h0]; exact one_isReal
      · rw [ite_eq_right h0]; exact XREAL_0.div_isReal one_isReal (mem_NAT_isReal hn))
  have hh_ge1 : ∀ n, n ∈ NUMBERS.NAT → FUNCT_3.one ≤ᵉ n → FUNCT_1.apply h n = FUNCT_3.one /ᶜ n := by
    intro n hn hn1
    have hne : n ≠ ∅ := fun h => not_le_of_lt_r zero_isReal one_isReal zero_lt_one (h ▸ hn1)
    rw [hh_app n hn, ite_eq_right hne]
  have hh_ni : VALUED_0.isNonIncreasing h := by
    refine (SEQM_3.th8 hh).mpr fun n m hn hm hnm => ?_
    by_cases hn0 : n = ∅
    · rw [hn0, hh_app ∅ NUMBERS.zero_mem_NAT, ite_eq_left rfl]
      by_cases hm0 : m = ∅
      · rw [hm0, hh_app ∅ NUMBERS.zero_mem_NAT, ite_eq_left rfl]; exact le_refl_r one_isReal
      · have hm1 : FUNCT_3.one ≤ᵉ m := nat_ge_one_of_ne_zero (mem_NAT_nat hm) hm0
        rw [hh_ge1 m hm hm1]
        have hdiv := XREAL_1.th85 one_isReal (mem_NAT_isReal hm) zero_lt_one hm1
        rw [← XCMPLX_1.th215 (rc (mem_NAT_isReal hm)), ← XCMPLX_1.th215 (rc one_isReal),
            XCMPLX_1.th60 (rc one_isReal) one_ne_zero] at hdiv
        exact hdiv
    · have hn1 : FUNCT_3.one ≤ᵉ n := nat_ge_one_of_ne_zero (mem_NAT_nat hn) hn0
      have hm1 : FUNCT_3.one ≤ᵉ m := le_trans_r one_isReal (mem_NAT_isReal hn) (mem_NAT_isReal hm) hn1 hnm
      rw [hh_ge1 n hn hn1, hh_ge1 m hm hm1]
      have hdiv := XREAL_1.th85 (mem_NAT_isReal hn) (mem_NAT_isReal hm)
        (lt_of_lt_of_le_r zero_isReal one_isReal (mem_NAT_isReal hn) zero_lt_one hn1) hnm
      rw [← XCMPLX_1.th215 (rc (mem_NAT_isReal hn)), ← XCMPLX_1.th215 (rc (mem_NAT_isReal hm))] at hdiv
      exact hdiv
  obtain ⟨c1, hc1, hc1_app⟩ := mkRealSeq (F := fun _ => FUNCT_3.one) (fun _ _ => one_isReal)
  have hh_cond : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply h n ∧
      FUNCT_1.apply c1 n = POWER.toPower XCMPLX_1.two n *ᶜ FUNCT_1.apply h (POWER.toPower XCMPLX_1.two n) := by
    intro n hn
    have hnN := mem_NAT_nat hn
    constructor
    · by_cases h0 : n = ∅
      · rw [h0, hh_app ∅ NUMBERS.zero_mem_NAT, ite_eq_left rfl]; exact zero_lt_one.1
      · have hn1 : FUNCT_3.one ≤ᵉ n := nat_ge_one_of_ne_zero hnN h0
        rw [hh_ge1 n hn hn1]
        exact (XREAL_1.th139 one_isReal (mem_NAT_isReal hn) zero_lt_one
          (lt_of_lt_of_le_r zero_isReal one_isReal (mem_NAT_isReal hn) zero_lt_one hn1)).1
    · rw [hc1_app n hn, hh_ge1 _ (nat_toPower_mem_NAT two_isNatural hnN) (two_pow_ge_one hnN),
          XCMPLX_1.th74 (rc (POWER.toPower_isReal two_isReal)) (rc one_isReal) (rc (POWER.toPower_isReal two_isReal)),
          mul_one_r (POWER.toPower_isReal two_isReal),
          XCMPLX_1.th60 (rc (POWER.toPower_isReal two_isReal))
            (Ne.symm (POWER.th34 two_isReal (nat_isReal hnN) zero_lt_two).2)]
  have hc1_not_sum : ¬ isSummable c1 :=
    not_summable_of_eventually_ge hc1 one_isReal zero_lt_one ⟨∅, NUMBERS.zero_mem_NAT, fun n hn _ => by
      rw [hc1_app n hn, COMPLEX1.th43 one_isReal zero_lt_one.1]; exact le_refl_r one_isReal⟩
  have hh_not_sum : ¬ isSummable h := fun hs_h => hc1_not_sum ((th31 hh hc1 hh_ni hh_cond).mp hs_h)
  -- If s were summable, comparison with h for n ≥ 1 would make h summable!
  intro hs_sum
  refine hh_not_sum (th19 hs hh (fun n hn => (hh_cond n hn).1) hs_sum ⟨FUNCT_3.one, nat_mem_NAT one_isNatural, fun n hn hn1 => ?_⟩)
  rw [hh_ge1 n hn hn1, happ n hn hn1]
  have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := lt_of_lt_of_le_r zero_isReal one_isReal (mem_NAT_isReal hn) zero_lt_one hn1
  have hpow_le : POWER.toPower n p ≤ᵉ n := by
    by_cases heq : n = FUNCT_3.one
    · rw [heq, POWER.th26 hp]; exact le_refl_r one_isReal
    · have hn_gt1 : FUNCT_3.one <ᵉ n := ⟨hn1, Ne.symm heq⟩
      by_cases hp_eq : p = FUNCT_3.one
      · rw [hp_eq, POWER.th25 (mem_NAT_isReal hn)]; exact le_refl_r (mem_NAT_isReal hn)
      · have h := (POWER.th39 hp one_isReal (mem_NAT_isReal hn) ⟨hp1, hp_eq⟩ hn_gt1).1
        rwa [POWER.th25 (mem_NAT_isReal hn)] at h
  have hdiv := XREAL_1.th85 (POWER.toPower_isReal (mem_NAT_isReal hn)) (mem_NAT_isReal hn)
    (POWER.th34 (mem_NAT_isReal hn) hp hn_pos) hpow_le
  rw [← XCMPLX_1.th215 (rc (POWER.toPower_isReal (mem_NAT_isReal hn))),
      ← XCMPLX_1.th215 (rc (mem_NAT_isReal hn))] at hdiv
  exact hdiv

-- ============================================================================
-- Definition 4, Theorems 34–42: Absolute summability
-- ============================================================================

/-- `SERIES_1:def 4` (`Def4`): `s` is absolutely summable iff `abs s` is summable. -/
def isAbsolutelySummable (s : TarskiSet.{u}) : Prop :=
  isSummable (VALUED_1.fabs s)

/-- `SERIES_1:34` (`Th34`): For `n ≤ m`,
`|Partial_Sums(s).m - Partial_Sums(s).n| ≤ |Partial_Sums(abs s).m - Partial_Sums(abs s).n|`. -/
theorem th34 {s n m : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (hnm : n ≤ᵉ m) :
    COMPLEX1.cabs (FUNCT_1.apply (PartialSums s) m -ᶜ FUNCT_1.apply (PartialSums s) n) ≤ᵉ
      COMPLEX1.cabs (FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) m -ᶜ FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) n) := by
  have hps := PartialSums_isRealSequence hs
  have ha := fabs_isRealSeq hs
  have hpsa := PartialSums_isRealSequence ha
  obtain ⟨_, _, _, hps_step⟩ := def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  obtain ⟨_, _, _, hpsa_step⟩ := def1 (realSeq_isManySortedSet ha) (realSeq_isComplexValued ha)
  have hpsa_nd : VALUED_0.isNonDecreasing (PartialSums (VALUED_1.fabs s)) :=
    th16 ha (fun k hk => by rw [fabs_apply hs hk]; exact COMPLEX1.th46 (rc (realSeq_apply_isReal hs)))
  obtain ⟨k, hk, rfl⟩ := NAT_1.th10 hn hm hnm
  refine NAT_1.sch_NatInd
    (P := fun j =>
      COMPLEX1.cabs (FUNCT_1.apply (PartialSums s) (n +ᶜ j) -ᶜ FUNCT_1.apply (PartialSums s) n) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) (n +ᶜ j) -ᶜ FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) n))
    ?_ ?_ k hk
  · rw [add_zero_r (nat_isReal hn), sub_self_r (realSeq_apply_isReal hps), sub_self_r (realSeq_apply_isReal hpsa)]
    exact le_refl_r (COMPLEX1.cabs_isReal ∅)
  · intro j hj ih
    have hnjN := NAT_1.add_isNatural hn hj
    have hnj1N := NAT_1.add_isNatural hnjN one_isNatural
    rw [XCMPLX_1.th1 (rc (nat_isReal hn)) (rc (nat_isReal hj)) (rc one_isReal),
        hps_step _ hnjN, hpsa_step _ hnjN,
        XCMPLX_1.th29 (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hps)),
        XCMPLX_1.th29 (rc (realSeq_apply_isReal hpsa)) (rc (realSeq_apply_isReal ha)) (rc (realSeq_apply_isReal hpsa))]
    have htri := COMPLEX1.th56
      (rc (XREAL_0.sub_isReal (realSeq_apply_isReal (n := n +ᶜ j) hps) (realSeq_apply_isReal (n := n) hps)))
      (rc (realSeq_apply_isReal (n := (n +ᶜ j) +ᶜ FUNCT_3.one) hs))
    have hle_nj : n ≤ᵉ n +ᶜ j := by
      have h := XREAL_1.th7 (nat_isReal hn) (nat_isReal hn) zero_isReal (nat_isReal hj)
        (le_refl_r (nat_isReal hn)) (NAT_1.nat_nonneg hj)
      rwa [add_zero_r (nat_isReal hn)] at h
    have hdiff_nn : (∅ : TarskiSet.{u}) ≤ᵉ
        FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) (n +ᶜ j) -ᶜ FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) n :=
      XREAL_1.th48 (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa)
        ((SEQM_3.th6 hpsa).mp hpsa_nd n (n +ᶜ j) (nat_mem_NAT hn) (nat_mem_NAT hnjN) hle_nj)
    have ha_nn : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (VALUED_1.fabs s) ((n +ᶜ j) +ᶜ FUNCT_3.one) := by
      rw [fabs_apply hs (nat_mem_NAT hnj1N)]; exact COMPLEX1.th46 (rc (realSeq_apply_isReal hs))
    have hsum_nn : (∅ : TarskiSet.{u}) ≤ᵉ
        (FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) (n +ᶜ j) -ᶜ FUNCT_1.apply (PartialSums (VALUED_1.fabs s)) n) +ᶜ
          FUNCT_1.apply (VALUED_1.fabs s) ((n +ᶜ j) +ᶜ FUNCT_3.one) := by
      have h := XREAL_1.th7 zero_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa))
        zero_isReal (realSeq_apply_isReal ha) hdiff_nn ha_nn
      rwa [add_zero_r zero_isReal] at h
    rw [COMPLEX1.th43 (XREAL_0.add_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa))
          (realSeq_apply_isReal ha)) hsum_nn]
    rw [COMPLEX1.th43 (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa)) hdiff_nn] at ih
    rw [fabs_apply hs (nat_mem_NAT hnj1N)]
    have hadd := XREAL_1.th7 (COMPLEX1.cabs_isReal _)
      (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa))
      (COMPLEX1.cabs_isReal (FUNCT_1.apply s ((n +ᶜ j) +ᶜ FUNCT_3.one)))
      (COMPLEX1.cabs_isReal (FUNCT_1.apply s ((n +ᶜ j) +ᶜ FUNCT_3.one)))
      ih (le_refl_r (COMPLEX1.cabs_isReal (FUNCT_1.apply s ((n +ᶜ j) +ᶜ FUNCT_3.one))))
    exact le_trans_r (COMPLEX1.cabs_isReal _) (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _))
      (XREAL_0.add_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa)) (COMPLEX1.cabs_isReal _))
      htri hadd

/-- Registration (`SERIES_1`): Every absolutely summable real sequence is summable. -/
theorem absolutelySummable_isSummable {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (habs : isAbsolutelySummable s) : isSummable s := by
  refine (th21 hs).mpr fun r hr hr0 => ?_
  obtain ⟨n, hn, hnm⟩ := (th21 (fabs_isRealSeq hs)).mp habs r hr hr0
  exact ⟨n, hn, fun m hm hle =>
    lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hr
      (th34 hs (mem_NAT_nat hn) (mem_NAT_nat hm) hle) (hnm m hm hle)⟩

/-- `SERIES_1:35` (`Th35`): If `s` is absolutely summable then `s` is summable. -/
theorem th35 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (habs : isAbsolutelySummable s) :
    isSummable s :=
  absolutelySummable_isSummable hs habs

/-- `SERIES_1:36` (`Th36`): If `∀ n, 0 ≤ s.n` and `s` is summable then `s` is absolutely summable. -/
theorem th36 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s n)
    (hsum : isSummable s) : isAbsolutelySummable s := by
  have heq : VALUED_1.fabs s = s := by
    have ha := fabs_isRealSeq hs
    refine FUNCT_1.th2 ha.1.1 hs.1.1 ((realSeq_dom ha).trans (realSeq_dom hs).symm) fun n hn => ?_
    have hn_in := realSeq_dom ha ▸ hn
    rw [fabs_apply hs hn_in, COMPLEX1.th43 (realSeq_apply_isReal hs) (hnn n hn_in)]
  unfold isAbsolutelySummable
  rw [heq]; exact hsum

/-- `SERIES_1:37` (`Th37`): Ratio test for absolute summability. -/
theorem th37 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hcond : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n ≠ ∅ ∧
      FUNCT_1.apply s1 n = FUNCT_1.apply (VALUED_1.fabs s) (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply (VALUED_1.fabs s) n)
    (hc1 : COMSEQ_2.isConvergent s1) (hlim1 : SEQ_2.lim s1 <ᵉ FUNCT_3.one) :
    isAbsolutelySummable s := by
  refine th26 (fabs_isRealSeq hs) hs1 (fun n hn => ?_) hc1 hlim1
  refine ⟨?_, (hcond n hn).2⟩
  rw [fabs_apply hs hn]
  exact (COMPLEX1.th47 (rc (realSeq_apply_isReal hs))).mp (hcond n hn).1

/-- `SERIES_1:38` (`Th38`): If `r > 0` and eventually `|s.n| ≥ r`, then `s` does not converge to `0`. -/
theorem th38 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r)
    (hs : SEQ_1.isRealSequence s)
    (hev : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → r ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply s n)) :
    ¬ COMSEQ_2.isConvergent s ∨ SEQ_2.lim s ≠ ∅ := by
  by_cases hc : COMSEQ_2.isConvergent s
  · right
    intro hlim
    obtain ⟨m, hm, hge⟩ := hev
    obtain ⟨n0, hn0, hlt⟩ := ((SEQ_2.def7 hs hc zero_isReal).mp hlim.symm) r hr hr0
    rcases le_total_r (mem_NAT_isReal hm) (mem_NAT_isReal hn0) with h | h
    · have h1 := hlt n0 hn0 (le_refl_r (mem_NAT_isReal hn0))
      rw [sub_zero_r (realSeq_apply_isReal hs)] at h1
      exact not_le_of_lt_r (COMPLEX1.cabs_isReal _) hr h1 (hge n0 hn0 h)
    · have h1 := hlt m hm h
      rw [sub_zero_r (realSeq_apply_isReal hs)] at h1
      exact not_le_of_lt_r (COMPLEX1.cabs_isReal _) hr h1 (hge m hm (le_refl_r (mem_NAT_isReal hm)))
  · exact Or.inl hc

/-- `SERIES_1:39` (`Th39`): Ratio test (divergence for general series):
if `s.n ≠ 0` and eventually `|s|.(n+1) / |s|.n ≥ 1`, then `s` is not summable. -/
theorem th39 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hne : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n ≠ ∅)
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
      FUNCT_3.one ≤ᵉ FUNCT_1.apply (VALUED_1.fabs s) (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply (VALUED_1.fabs s) n) :
    ¬ isSummable s := by
  obtain ⟨m, hm, hrat⟩ := hge
  have hmN := mem_NAT_nat hm
  have ha := fabs_isRealSeq hs
  have ha_pos : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply (VALUED_1.fabs s) n := fun n hn => by
    rw [fabs_apply hs hn]; exact (COMPLEX1.th47 (rc (realSeq_apply_isReal hs))).mp (hne n hn)
  refine not_summable_of_eventually_ge hs (realSeq_apply_isReal (n := m) ha) (ha_pos m hm) ⟨m, hm, fun n hn hmn => ?_⟩
  rw [← fabs_apply hs hn]
  obtain ⟨k, hk, rfl⟩ := NAT_1.th10 hmN (mem_NAT_nat hn) hmn
  refine NAT_1.sch_NatInd (P := fun j => FUNCT_1.apply (VALUED_1.fabs s) m ≤ᵉ FUNCT_1.apply (VALUED_1.fabs s) (m +ᶜ j)) ?_ ?_ k hk
  · rw [add_zero_r (nat_isReal hmN)]; exact le_refl_r (realSeq_apply_isReal ha)
  · intro j hj ih
    have hmj_in := nat_mem_NAT (NAT_1.add_isNatural hmN hj)
    have hle_m : m ≤ᵉ m +ᶜ j := by
      have h := XREAL_1.th7 (nat_isReal hmN) (nat_isReal hmN) zero_isReal (nat_isReal hj)
        (le_refl_r (nat_isReal hmN)) (NAT_1.nat_nonneg hj)
      rwa [add_zero_r (nat_isReal hmN)] at h
    have h1 := hrat (m +ᶜ j) hmj_in hle_m
    have h2 := XREAL_1.th64 one_isReal (XREAL_0.div_isReal (realSeq_apply_isReal ha) (realSeq_apply_isReal ha))
      (realSeq_apply_isReal ha) h1 (ha_pos (m +ᶜ j) hmj_in).1
    rw [one_mul_r (realSeq_apply_isReal ha),
        XCMPLX_1.th87 (rc (realSeq_apply_isReal ha)) (rc (realSeq_apply_isReal ha))
          (Ne.symm (ha_pos (m +ᶜ j) hmj_in).2)] at h2
    rw [XCMPLX_1.th1 (rc (nat_isReal hmN)) (rc (nat_isReal hj)) (rc one_isReal)]
    exact le_trans_r (realSeq_apply_isReal ha) (realSeq_apply_isReal ha) (realSeq_apply_isReal ha) ih h2

/-- `SERIES_1:40` (`Th40`): Root test for absolute summability. -/
theorem th40 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = POWER.nRoot n (FUNCT_1.apply (VALUED_1.fabs s) n))
    (hc1 : COMSEQ_2.isConvergent s1) (hlim1 : SEQ_2.lim s1 <ᵉ FUNCT_3.one) :
    isAbsolutelySummable s :=
  th28 (fabs_isRealSeq hs) hs1
    (fun n hn => ⟨by rw [fabs_apply hs hn]; exact COMPLEX1.th46 (rc (realSeq_apply_isReal hs)), hroot n hn⟩)
    hc1 hlim1

/-- `SERIES_1:41` (`Th41`): Root test (divergence for general series):
if `s1.n = n-root (|s|.n)` and eventually `s1.n ≥ 1`, then `s` is not summable. -/
theorem th41 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (_hs1 : SEQ_1.isRealSequence s1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = POWER.nRoot n (FUNCT_1.apply (VALUED_1.fabs s) n))
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → FUNCT_3.one ≤ᵉ FUNCT_1.apply s1 n) :
    ¬ isSummable s := by
  obtain ⟨m0, hm0, hge1⟩ := hge
  let m : TarskiSet.{u} := m0 +ᶜ FUNCT_3.one
  have hmN : ORDINAL1.isNatural m := NAT_1.add_isNatural (mem_NAT_nat hm0) one_isNatural
  have ha := fabs_isRealSeq hs
  refine not_summable_of_eventually_ge hs one_isReal zero_lt_one ⟨m, nat_mem_NAT hmN, fun n hn hmn => ?_⟩
  have hnN := mem_NAT_nat hn
  have hm0_le_n : m0 ≤ᵉ n :=
    le_trans_r (mem_NAT_isReal hm0) (nat_isReal hmN) (nat_isReal hnN)
      (XREAL_1.th29 one_isReal (mem_NAT_isReal hm0) zero_lt_one).1 hmn
  have hn_ge1 : FUNCT_3.one ≤ᵉ n := by
    have h1 : FUNCT_3.one ≤ᵉ m := by
      have h := XREAL_1.th7 zero_isReal (mem_NAT_isReal hm0) one_isReal one_isReal
        (NAT_1.nat_nonneg (mem_NAT_nat hm0)) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    exact le_trans_r one_isReal (nat_isReal hmN) (nat_isReal hnN) h1 hmn
  have hr1 := hge1 n hn hm0_le_n
  rw [hroot n hn] at hr1
  have ha_nn : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (VALUED_1.fabs s) n := by
    rw [fabs_apply hs hn]; exact COMPLEX1.th46 (rc (realSeq_apply_isReal hs))
  have hpow := pow_mono_nonneg one_isReal (POWER.nRoot_isReal n (FUNCT_1.apply (VALUED_1.fabs s) n)) hnN zero_lt_one.1 hr1
  rw [← POWER.th41 one_isReal hnN, POWER.th26 (nat_isReal hnN),
      (POWER.th4 (realSeq_apply_isReal ha) hnN (Or.inl ⟨hn_ge1, ha_nn⟩)).1,
      fabs_apply hs hn] at hpow
  exact hpow

/-- `SERIES_1:42` (`Th42`): Root test (divergence via limit for general series):
if `s1.n = n-root (|s|.n)`, `s1` is convergent and `lim s1 > 1`, then `s` is not summable. -/
theorem th42 {s s1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (hs1 : SEQ_1.isRealSequence s1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = POWER.nRoot n (FUNCT_1.apply (VALUED_1.fabs s) n))
    (hc1 : COMSEQ_2.isConvergent s1) (hlim1 : FUNCT_3.one <ᵉ SEQ_2.lim s1) :
    ¬ isSummable s := by
  have hlR := SEQ_2.lim_isReal hs1 hc1
  let ε : TarskiSet.{u} := SEQ_2.lim s1 -ᶜ FUNCT_3.one
  have hεR : XREAL_0.isReal ε := XREAL_0.sub_isReal hlR one_isReal
  have hε0 : (∅ : TarskiSet.{u}) <ᵉ ε := XREAL_1.th50 one_isReal hlR hlim1
  obtain ⟨m, hm, hnear⟩ := ((SEQ_2.def7 hs1 hc1 hlR).mp rfl) ε hεR hε0
  refine th41 hs hs1 hroot ⟨m, hm, fun n hn hmn => ?_⟩
  have h1 := ((ABSVALUE.th5 (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hεR).mpr (hnear n hn hmn).1).1
  have h2 := XREAL_1.th7 (XREAL_0.neg_isReal hεR) (XREAL_0.sub_isReal (realSeq_apply_isReal hs1) hlR) hlR hlR h1 (le_refl_r hlR)
  have hlhs : -ᶜ ε +ᶜ SEQ_2.lim s1 = FUNCT_3.one := by
    dsimp only [ε]
    rw [XCMPLX_1.th142 (rc hlR) (rc one_isReal),
        ← XCMPLX_1.th27 (rc one_isReal) (rc hlR)]
  rwa [hlhs, ← XCMPLX_1.th27 (rc (realSeq_apply_isReal hs1)) (rc hlR)] at h2

-- ============================================================================
-- Addenda: Definitions 5 & 6 (Sum(s, n) and Sum(s, n, m))
-- ============================================================================

/-- `SERIES_1:def 5` (`Def5`): `Sum(s, n) = Partial_Sums(s).n`. -/
noncomputable def SumN (s n : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (PartialSums s) n

theorem SumN_isReal {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    XREAL_0.isReal (SumN s n) :=
  realSeq_apply_isReal (PartialSums_isRealSequence hs)

/-- `SERIES_1:def 6` (`Def6`): `Sum(s, n, m) = Sum(s, n) - Sum(s, m)`. -/
noncomputable def SumNM (s n m : TarskiSet.{u}) : TarskiSet.{u} :=
  SumN s n -ᶜ SumN s m

theorem SumNM_isReal {s n m : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    XREAL_0.isReal (SumNM s n m) :=
  XREAL_0.sub_isReal (SumN_isReal hs) (SumN_isReal hs)

end SERIES_1
end

