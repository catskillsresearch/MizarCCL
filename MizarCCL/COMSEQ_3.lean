module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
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
public import MizarCCL.SQUARE_1
public import MizarCCL.ABSVALUE
public import MizarCCL.NEWTON
public import MizarCCL.PBOOLE
public import MizarCCL.MEMBERED
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.RECDEF_1
public import MizarCCL.COMSEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4
public import MizarCCL.PREPOWER
public import MizarCCL.POWER
public import MizarCCL.SERIES_1

/-!
# COMSEQ_3 — Convergence and the Limit of Complex Sequences. Series

Lean 4 translation of Mizar MML article `COMSEQ_3` (by Krzysztof Hryniewiecki).

- 76 theorems (`th1`–`th76`, 0 canceled)
- 9 definitions (`GeoSeq`, `cPow_eq_GeoSeq`, `ReFun`, `ImFun`, `ReSeq`, `ImSeq`, `Sum`, `isSummable`, `isAbsolutelySummable`)
- Redefinitions and registrations matching all clusters in `comseq_3.miz`
- 0 schemes
-/

@[expose] public section

namespace COMSEQ_3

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

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural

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

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
  exact (XBOOLE_0.empty_iff ∅).mp (h ▸ hmem)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.nat_nonneg one_isNatural, Ne.symm one_ne_zero⟩

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]; exact XREAL_1.th34 one_isReal one_isReal zero_lt_one.1 zero_lt_one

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

private theorem one_r_eq_one : (COMPLEX1.one_r : TarskiSet.{u}) = FUNCT_3.one := rfl

private theorem add_zero_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : z +ᶜ (∅ : TarskiSet.{u}) = z := by
  rw [COMPLEX1.def5 hz (rc zero_isReal),
      COMPLEX1.Re_of_real zero_isReal, COMPLEX1.Im_of_real zero_isReal,
      XCMPLX_0.add_real (COMPLEX1.Re_isReal hz) zero_isReal, ARYTM_0.th11 (COMPLEX1.Re_isReal hz) zero_isReal rfl,
      XCMPLX_0.add_real (COMPLEX1.Im_isReal hz) zero_isReal, ARYTM_0.th11 (COMPLEX1.Im_isReal hz) zero_isReal rfl,
      COMPLEX1.th13 hz]

private theorem zero_add_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : (∅ : TarskiSet.{u}) +ᶜ z = z := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) hz, add_zero_c hz]

private theorem mul_one_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : z *ᶜ FUNCT_3.one = z := by
  rw [COMPLEX1.def6 hz (rc one_isReal),
      COMPLEX1.Re_of_real one_isReal, COMPLEX1.Im_of_real one_isReal]
  have h1 : COMPLEX1.Re z *ᶜ FUNCT_3.one = COMPLEX1.Re z := by
    rw [XCMPLX_0.mul_real (COMPLEX1.Re_isReal hz) one_isReal, ARYTM_0.th19 (COMPLEX1.Re_isReal hz) one_isReal rfl]
  have h2 : COMPLEX1.Im z *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    rw [XCMPLX_0.mul_real (COMPLEX1.Im_isReal hz) zero_isReal, ARYTM_0.th12 (COMPLEX1.Im_isReal hz) zero_isReal rfl]
  have h3 : COMPLEX1.Re z *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    rw [XCMPLX_0.mul_real (COMPLEX1.Re_isReal hz) zero_isReal, ARYTM_0.th12 (COMPLEX1.Re_isReal hz) zero_isReal rfl]
  have h4 : FUNCT_3.one *ᶜ COMPLEX1.Im z = COMPLEX1.Im z := by
    rw [XCMPLX_0.mul_comm (rc one_isReal) (rc (COMPLEX1.Im_isReal hz)),
        XCMPLX_0.mul_real (COMPLEX1.Im_isReal hz) one_isReal, ARYTM_0.th19 (COMPLEX1.Im_isReal hz) one_isReal rfl]
  have hnz : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
    have h := XCMPLX_0.def6 (rc zero_isReal); rwa [zero_add_c (XCMPLX_0.neg_isComplex (rc zero_isReal))] at h
  rw [h1, h2, h3, h4, zero_add_c (rc (COMPLEX1.Im_isReal hz)), XCMPLX_0.def8, hnz,
      add_zero_c (rc (COMPLEX1.Re_isReal hz)), COMPLEX1.th13 hz]

private theorem one_mul_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : FUNCT_3.one *ᶜ z = z := by
  rw [XCMPLX_0.mul_comm (rc one_isReal) hz, mul_one_c hz]

private theorem mul_zero_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : z *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h := XCMPLX_1.th8 hz (rc zero_isReal) (rc zero_isReal)
  rw [add_zero_c (rc zero_isReal)] at h
  have h2 := XCMPLX_1.th15 (XCMPLX_0.mul_isComplex hz (rc zero_isReal))
    (XCMPLX_0.mul_isComplex hz (rc zero_isReal))
  have h3 := congrArg (fun t => t -ᶜ (z *ᶜ (∅ : TarskiSet.{u}))) h
  rw [XCMPLX_1.th14 (XCMPLX_0.mul_isComplex hz (rc zero_isReal)),
      ← XCMPLX_1.th26 (XCMPLX_0.mul_isComplex hz (rc zero_isReal)) (XCMPLX_0.mul_isComplex hz (rc zero_isReal))] at h3
  exact h3.symm

private theorem zero_mul_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : (∅ : TarskiSet.{u}) *ᶜ z = ∅ := by
  rw [XCMPLX_0.mul_comm (rc zero_isReal) hz, mul_zero_c hz]

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h := XCMPLX_0.def6 (rc zero_isReal)
  rwa [zero_add_c (XCMPLX_0.neg_isComplex (rc zero_isReal))] at h

private theorem sub_zero_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : z -ᶜ (∅ : TarskiSet.{u}) = z := by
  rw [XCMPLX_0.def8, neg_zero_c, add_zero_c hz]

private theorem sub_self_c {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : z -ᶜ z = ∅ :=
  XCMPLX_1.th14 hz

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

private theorem not_le_of_lt_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a <ᵉ b) : ¬ (b ≤ᵉ a) :=
  fun hba => hab.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) hab.1 hba)

private theorem mkIsSeq {X f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = NUMBERS.NAT) (hrng : RELAT_1.rng f ⊆ X) :
    NAT_1.isSequence X f := by
  have h := FUNCT_2.th2 hf hrng; rw [hdom] at h; exact h

private theorem realSeq_dom {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.dom s = NUMBERS.NAT := hs.2.1 REAL_ne_empty

private theorem realSeq_apply_isReal {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    XREAL_0.isReal (FUNCT_1.apply s n) := SEQ_1.isRealSequence_apply_isReal hs

private theorem realSeq_isComplexSeq {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    COMSEQ_1.isComplexSequence s := by
  have hrng : RELAT_1.rng s ⊆ NUMBERS.COMPLEX := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
    exact (XCMPLX_0.def2 _).mp (rc (realSeq_apply_isReal hs))
  exact mkIsSeq hs.1.1 (realSeq_dom hs) hrng

private theorem cseq_dom {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    RELAT_1.dom s = NUMBERS.NAT := COMSEQ_1.isComplexSequence_dom hs

private theorem cseq_apply_isComplex {s n : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    XCMPLX_0.isComplex (FUNCT_1.apply s n) := COMSEQ_1.isComplexSequence_apply_isComplex hs

private theorem cseq_isManySortedSet {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    PBOOLE.isManySortedSet NUMBERS.NAT s := ⟨hs.1.1, cseq_dom hs⟩

private theorem cseq_isComplexValued {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    VALUED_0.isComplexValued s := COMSEQ_1.isComplexSequence_isComplexValued hs

private theorem realSeq_isManySortedSet {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    PBOOLE.isManySortedSet NUMBERS.NAT s := ⟨hs.1.1, realSeq_dom hs⟩

private theorem realSeq_isComplexValued {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    VALUED_0.isComplexValued s := cseq_isComplexValued (realSeq_isComplexSeq hs)

private theorem cseq_fadd_isCSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence s1) (hs2 : COMSEQ_1.isComplexSequence s2) :
    COMSEQ_1.isComplexSequence (VALUED_1.fadd s1 s2) :=
  SERIES_1.add_isSequence COMPLEX_ne_empty MEMBERED.COMPLEX_isAddClosed MEMBERED.COMPLEX_isComplexMembered hs1 hs2

private theorem cseq_fsub_isCSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence s1) (hs2 : COMSEQ_1.isComplexSequence s2) :
    COMSEQ_1.isComplexSequence (VALUED_1.fsub s1 s2) := by
  have hfun := VALUED_1.fsub_isFunction s1 s2
  have hdom : RELAT_1.dom (VALUED_1.fsub s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.th12, cseq_dom hs1, cseq_dom hs2]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrng : RELAT_1.rng (VALUED_1.fsub s1 s2) ⊆ NUMBERS.COMPLEX := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.th13 hs2.1.1 (cseq_isComplexValued hs2) hx]
    exact (XCMPLX_0.def2 _).mp (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2))
  exact mkIsSeq hfun hdom hrng

private theorem cseq_fneg_isCSeq {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    COMSEQ_1.isComplexSequence (VALUED_1.fneg s) := by
  have hfun := VALUED_1.fneg_isFunction s
  have h8 := VALUED_1.th8 hs.1.1 (cseq_isComplexValued hs)
  have hdom : RELAT_1.dom (VALUED_1.fneg s) = NUMBERS.NAT := h8.1.trans (cseq_dom hs)
  have hrng : RELAT_1.rng (VALUED_1.fneg s) ⊆ NUMBERS.COMPLEX :=
    (VALUED_0.def1 _).mp (VALUED_1.fneg_isComplexValued hs.1.1 (cseq_isComplexValued hs))
  exact mkIsSeq hfun hdom hrng

private theorem cseq_smul_isCSeq {z s : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z)
    (hs : COMSEQ_1.isComplexSequence s) : COMSEQ_1.isComplexSequence (VALUED_1.smul z s) := by
  have hfun := VALUED_1.smul_isFunction z s
  have hdom : RELAT_1.dom (VALUED_1.smul z s) = NUMBERS.NAT := by
    rw [VALUED_1.def5_dom, cseq_dom hs]
  have hrng : RELAT_1.rng (VALUED_1.smul z s) ⊆ NUMBERS.COMPLEX :=
    (VALUED_0.def1 _).mp (VALUED_1.smul_isComplexValued hz hs.1.1 (cseq_isComplexValued hs))
  exact mkIsSeq hfun hdom hrng

private theorem cseq_fmul_isCSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence s1) (hs2 : COMSEQ_1.isComplexSequence s2) :
    COMSEQ_1.isComplexSequence (VALUED_1.fmul s1 s2) := by
  have hfun := VALUED_1.fmul_isFunction s1 s2
  have hdom : RELAT_1.dom (VALUED_1.fmul s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def4_dom, cseq_dom hs1, cseq_dom hs2]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrng : RELAT_1.rng (VALUED_1.fmul s1 s2) ⊆ NUMBERS.COMPLEX := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.def4_apply hx]
    exact (XCMPLX_0.def2 _).mp (XCMPLX_0.mul_isComplex (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2))
  exact mkIsSeq hfun hdom hrng

private theorem cseq_fabs_isRealSeq {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    SEQ_1.isRealSequence (VALUED_1.fabs s) := by
  have hfun := VALUED_1.fabs_isFunction s
  have hdom : RELAT_1.dom (VALUED_1.fabs s) = NUMBERS.NAT := by
    rw [VALUED_1.def11_dom, cseq_dom hs]
  have hrng : RELAT_1.rng (VALUED_1.fabs s) ⊆ NUMBERS.REAL :=
    (VALUED_0.def3 _).mp (VALUED_1.fabs_isRealValued s)
  exact mkIsSeq hfun hdom hrng

private theorem cseq_fadd_apply {s1 s2 n : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence s1) (hs2 : COMSEQ_1.isComplexSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fadd s1 s2) n = FUNCT_1.apply s1 n +ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def1_apply (cseq_dom (cseq_fadd_isCSeq hs1 hs2) ▸ hn)

private theorem cseq_fsub_apply {s1 s2 n : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence s1) (hs2 : COMSEQ_1.isComplexSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fsub s1 s2) n = FUNCT_1.apply s1 n -ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.th13 hs2.1.1 (cseq_isComplexValued hs2) (cseq_dom (cseq_fsub_isCSeq hs1 hs2) ▸ hn)

private theorem cseq_fneg_apply {s n : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (_hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fneg s) n = -ᶜ FUNCT_1.apply s n :=
  (VALUED_1.th8 hs.1.1 (cseq_isComplexValued hs)).2 n

private theorem cseq_smul_apply {z s n : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z)
    (hs : COMSEQ_1.isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.smul z s) n = z *ᶜ FUNCT_1.apply s n :=
  VALUED_1.def5_apply (cseq_dom (cseq_smul_isCSeq hz hs) ▸ hn)

private theorem cseq_fmul_apply {s1 s2 n : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence s1) (hs2 : COMSEQ_1.isComplexSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fmul s1 s2) n = FUNCT_1.apply s1 n *ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def4_apply (cseq_dom (cseq_fmul_isCSeq hs1 hs2) ▸ hn)

private theorem cseq_fabs_apply {s n : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fabs s) n = COMPLEX1.cabs (FUNCT_1.apply s n) :=
  VALUED_1.def11_apply (realSeq_dom (cseq_fabs_isRealSeq hs) ▸ hn)

private theorem cseq_shift_isCSeq {s k : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s)
    (hk : ORDINAL1.isNatural k) : COMSEQ_1.isComplexSequence (NAT_1.shift s k) :=
  NAT_1.shift_isSequence COMPLEX_ne_empty hs hk

private theorem realSeq_fadd_isRealSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) :
    SEQ_1.isRealSequence (VALUED_1.fadd s1 s2) :=
  SERIES_1.add_isSequence REAL_ne_empty MEMBERED.REAL_isAddClosed
    (MEMBERED.realMembered_isComplexMembered MEMBERED.REAL_isRealMembered) hs1 hs2

private theorem realSeq_fsub_isRealSeq {s1 s2 : TarskiSet.{u}}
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

private theorem realSeq_fneg_isRealSeq {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    SEQ_1.isRealSequence (VALUED_1.fneg s) := by
  have hfun := VALUED_1.fneg_isFunction s
  have h8 := VALUED_1.th8 hs.1.1 (realSeq_isComplexValued hs)
  have hdom : RELAT_1.dom (VALUED_1.fneg s) = NUMBERS.NAT := h8.1.trans (realSeq_dom hs)
  have hrng : RELAT_1.rng (VALUED_1.fneg s) ⊆ NUMBERS.REAL := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [h8.2 x]
    exact (XREAL_0.def1 _).mp (XREAL_0.neg_isReal (realSeq_apply_isReal hs))
  exact mkIsSeq hfun hdom hrng

private theorem realSeq_smul_isRealSeq {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hs : SEQ_1.isRealSequence s) : SEQ_1.isRealSequence (VALUED_1.smul r s) := by
  have hfun := VALUED_1.smul_isFunction r s
  have hdom : RELAT_1.dom (VALUED_1.smul r s) = NUMBERS.NAT := by rw [VALUED_1.def5_dom, realSeq_dom hs]
  have hrng : RELAT_1.rng (VALUED_1.smul r s) ⊆ NUMBERS.REAL := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.def5_apply hx]
    exact (XREAL_0.def1 _).mp (XREAL_0.mul_isReal hr (realSeq_apply_isReal hs))
  exact mkIsSeq hfun hdom hrng

private theorem realSeq_fmul_isRealSeq {s1 s2 : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2) :
    SEQ_1.isRealSequence (VALUED_1.fmul s1 s2) := by
  have hfun := VALUED_1.fmul_isFunction s1 s2
  have hdom : RELAT_1.dom (VALUED_1.fmul s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def4_dom, realSeq_dom hs1, realSeq_dom hs2]
    exact TARSKI.th1 fun x => (XBOOLE_0.def4 NUMBERS.NAT NUMBERS.NAT x).trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrng : RELAT_1.rng (VALUED_1.fmul s1 s2) ⊆ NUMBERS.REAL := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [VALUED_1.def4_apply hx]
    exact (XREAL_0.def1 _).mp (XREAL_0.mul_isReal (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs2))
  exact mkIsSeq hfun hdom hrng

-- ============================================================================
-- Theorems 1–10 & Real-sequence registrations
-- ============================================================================

/-- `COMSEQ_3:1` (`Th1`): `n + 1 ≠ 0c ∧ (n + 1) * i ≠ 0c`. -/
theorem th1 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one ≠ ∅ ∧ (n +ᶜ FUNCT_3.one) *ᶜ XCMPLX_0.i ≠ ∅ := by
  have hn1R : XREAL_0.isReal (n +ᶜ FUNCT_3.one) := nat_isReal (NAT_1.add_isNatural hn one_isNatural)
  have hpos : (∅ : TarskiSet.{u}) <ᵉ n +ᶜ FUNCT_3.one :=
    lt_of_le_of_lt_r zero_isReal (nat_isReal hn) hn1R (NAT_1.nat_nonneg hn)
      (XREAL_1.th29 one_isReal (nat_isReal hn) zero_lt_one)
  have hne : n +ᶜ FUNCT_3.one ≠ ∅ := Ne.symm hpos.2
  refine ⟨hne, fun hmul => ?_⟩
  rcases XCMPLX_1.th6 (rc hn1R) XCMPLX_0.i_isComplex hmul with h1 | hi0
  · exact hne h1
  · have h := COMPLEX1.th18
    rw [hi0, mul_zero_c (rc zero_isReal)] at h
    have h1 : (FUNCT_3.one : TarskiSet.{u}) = ∅ := by
      have := congrArg XCMPLX_0.neg h.symm
      rw [one_r_eq_one, XCMPLX_0.neg_involutive (rc one_isReal), neg_zero_c] at this
      exact this
    exact one_ne_zero h1

/-- `COMSEQ_3:2` (`Th2`): If `∀ n, rseq.n = 0`, then `∀ m, (Partial_Sums (abs rseq)).m = 0`. -/
theorem th2 {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (hz : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n = ∅) :
    ∀ m, ORDINAL1.isNatural m → FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs rseq)) m = ∅ := by
  have ha := cseq_fabs_isRealSeq (realSeq_isComplexSeq hs)
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet ha) (realSeq_isComplexValued ha)
  intro m hm
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs rseq)) k = ∅) ?_ ?_ m hm
  · rw [hps0, cseq_fabs_apply (realSeq_isComplexSeq hs) NUMBERS.zero_mem_NAT, hz ∅ NUMBERS.zero_mem_NAT, COMPLEX1.th44]
  · intro k hk ih
    rw [hps_step k hk, ih, cseq_fabs_apply (realSeq_isComplexSeq hs) (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)),
        hz _ (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)), COMPLEX1.th44, add_zero_c (rc zero_isReal)]

/-- `COMSEQ_3:3` (`Th3`): If `∀ n, rseq.n = 0`, then `rseq` is absolutely summable. -/
theorem th3 {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (hz : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n = ∅) :
    SERIES_1.isAbsolutelySummable rseq := by
  have ha := cseq_fabs_isRealSeq (realSeq_isComplexSeq hs)
  have hps := SERIES_1.PartialSums_isRealSequence ha
  refine (SEQ_2.def6 hps).mpr ⟨∅, zero_isReal, fun p _ hp =>
    ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
      rw [th2 hs hz m (mem_NAT_nat hm), sub_self_c (rc zero_isReal), COMPLEX1.th44]; exact hp⟩⟩

/-- Registration (`COMSEQ_3`): `summable -> convergent` for `Real_Sequence`. -/
theorem real_summable_isConvergent {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (hsum : SERIES_1.isSummable rseq) : COMSEQ_2.isConvergent rseq :=
  (SERIES_1.th4 hs hsum).1

/-- Registration (`COMSEQ_3`): `absolutely_summable -> summable` for `Real_Sequence`. -/
theorem real_absSummable_isSummable {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (habs : SERIES_1.isAbsolutelySummable rseq) : SERIES_1.isSummable rseq :=
  SERIES_1.th35 hs habs

/-- Registration (`COMSEQ_3`): Existence of an absolutely summable `Real_Sequence`. -/
theorem exists_absSummable_RealSeq :
    ∃ rseq : TarskiSet.{u}, SEQ_1.isRealSequence rseq ∧ SERIES_1.isAbsolutelySummable rseq := by
  obtain ⟨rseq, hs, happ⟩ := SEQ_1.sch_ExRealSeq (fun _ => ∅) (fun _ _ => zero_isReal)
  exact ⟨rseq, hs, th3 hs happ⟩

/-- `COMSEQ_3:4` (`Th4`): Two-index Cauchy property of a convergent real sequence. -/
theorem th4 {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq) (hc : COMSEQ_2.isConvergent rseq) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m l, m ∈ NUMBERS.NAT → l ∈ NUMBERS.NAT → n ≤ᵉ m → n ≤ᵉ l →
        COMPLEX1.cabs (FUNCT_1.apply rseq m -ᶜ FUNCT_1.apply rseq l) <ᵉ p := by
  intro p hp hp0
  have hp2R : XREAL_0.isReal (p /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hp two_isReal
  have hp20 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ XCMPLX_1.two := XREAL_1.th215 hp hp0
  obtain ⟨n, hn, hnm⟩ := (SEQ_4.th41 hs).mp hc (p /ᶜ XCMPLX_1.two) hp2R hp20
  refine ⟨n, hn, fun m l hm hl hnm_le hnl_le => ?_⟩
  have h1 := hnm m hm hnm_le
  have h2 := hnm l hl hnl_le
  have hsym : COMPLEX1.cabs (FUNCT_1.apply rseq n -ᶜ FUNCT_1.apply rseq l) =
      COMPLEX1.cabs (FUNCT_1.apply rseq l -ᶜ FUNCT_1.apply rseq n) := by
    rw [← XCMPLX_1.th142 (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hs)),
        COMPLEX1.th52 (XCMPLX_0.sub_isComplex (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hs)))]
  have hsplit : FUNCT_1.apply rseq m -ᶜ FUNCT_1.apply rseq l =
      (FUNCT_1.apply rseq m -ᶜ FUNCT_1.apply rseq n) +ᶜ (FUNCT_1.apply rseq n -ᶜ FUNCT_1.apply rseq l) := by
    have rm := rc (realSeq_apply_isReal (n := m) hs)
    have rn := rc (realSeq_apply_isReal (n := n) hs)
    have rl := rc (realSeq_apply_isReal (n := l) hs)
    rw [XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex rm rn) (XCMPLX_0.sub_isComplex rn rl),
        ← XCMPLX_1.th29 rn (XCMPLX_0.sub_isComplex rm rn) rl,
        XCMPLX_0.add_comm rn (XCMPLX_0.sub_isComplex rm rn),
        ← XCMPLX_1.th27 rm rn]
  have htri : COMPLEX1.cabs (FUNCT_1.apply rseq m -ᶜ FUNCT_1.apply rseq l) ≤ᵉ
      COMPLEX1.cabs (FUNCT_1.apply rseq m -ᶜ FUNCT_1.apply rseq n) +ᶜ
        COMPLEX1.cabs (FUNCT_1.apply rseq n -ᶜ FUNCT_1.apply rseq l) := by
    rw [hsplit]
    exact COMPLEX1.th56 (XCMPLX_0.sub_isComplex (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hs)))
      (XCMPLX_0.sub_isComplex (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hs)))
  have hsum_lt := XREAL_1.th8 (COMPLEX1.cabs_isReal _) hp2R (COMPLEX1.cabs_isReal _) hp2R h1 (hsym ▸ h2).1
  have hhalf : p /ᶜ XCMPLX_1.two +ᶜ p /ᶜ XCMPLX_1.two = p := by
    rw [XCMPLX_1.th62 (rc hp) (rc hp) (rc two_isReal)]
    have hpp : p +ᶜ p = p *ᶜ XCMPLX_1.two := by
      rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hp) (rc one_isReal) (rc one_isReal), mul_one_c (rc hp)]
    rw [hpp, ← XCMPLX_1.th89 (rc hp) (rc two_isReal) (Ne.symm zero_lt_two.2)]
  rw [hhalf] at hsum_lt
  exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _)
    (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)) hp htri hsum_lt

/-- `COMSEQ_3:5` (`Th5`): If `∀ n, rseq.n ≤ p`, then `Partial_Sums(rseq).(n+l) - Partial_Sums(rseq).n ≤ p * l`. -/
theorem th5 {rseq p : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq) (hp : XREAL_0.isReal p)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n ≤ᵉ p) :
    ∀ n l, ORDINAL1.isNatural n → ORDINAL1.isNatural l →
      FUNCT_1.apply (SERIES_1.PartialSums rseq) (n +ᶜ l) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq) n ≤ᵉ p *ᶜ l := by
  have hps := SERIES_1.PartialSums_isRealSequence hs
  obtain ⟨_, _, _, hps_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  intro n l hn hl
  refine NAT_1.sch_NatInd
    (P := fun k => FUNCT_1.apply (SERIES_1.PartialSums rseq) (n +ᶜ k) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq) n ≤ᵉ p *ᶜ k)
    ?_ ?_ l hl
  · rw [add_zero_c (rc (nat_isReal hn)), sub_self_c (rc (realSeq_apply_isReal hps)), mul_zero_c (rc hp)]
    exact le_refl_r zero_isReal
  · intro k hk ih
    have hnkN := NAT_1.add_isNatural hn hk
    rw [XCMPLX_1.th1 (rc (nat_isReal hn)) (rc (nat_isReal hk)) (rc one_isReal),
        hps_step _ hnkN,
        XCMPLX_1.th29 (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hs)) (rc (realSeq_apply_isReal hps)),
        XCMPLX_1.th8 (rc hp) (rc (nat_isReal hk)) (rc one_isReal), mul_one_c (rc hp)]
    exact XREAL_1.th7 (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))
      (XREAL_0.mul_isReal hp (nat_isReal hk)) (realSeq_apply_isReal hs) hp ih
      (hle _ (nat_mem_NAT (NAT_1.add_isNatural hnkN one_isNatural)))

/-- `COMSEQ_3:6` (`Th6`): If `∀ n, rseq.n ≤ p`, then `Partial_Sums(rseq).n ≤ p * (n + 1)`. -/
theorem th6 {rseq p : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq) (hp : XREAL_0.isReal p)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n ≤ᵉ p) :
    ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply (SERIES_1.PartialSums rseq) n ≤ᵉ p *ᶜ (n +ᶜ FUNCT_3.one) := by
  have hps := SERIES_1.PartialSums_isRealSequence hs
  obtain ⟨_, _, hps0, _⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  intro n hn
  have h5 := th5 hs hp hle ∅ n zero_isNatural hn
  rw [zero_add_c (rc (nat_isReal hn)), hps0] at h5
  have h0 := hle ∅ NUMBERS.zero_mem_NAT
  have hsum := XREAL_1.th7 (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hs))
    (XREAL_0.mul_isReal hp (nat_isReal hn)) (realSeq_apply_isReal hs) hp h5 h0
  rw [← XCMPLX_1.th27 (rc (realSeq_apply_isReal hps)) (rc (realSeq_apply_isReal hs))] at hsum
  rw [XCMPLX_1.th8 (rc hp) (rc (nat_isReal hn)) (rc one_isReal), mul_one_c (rc hp)]
  exact hsum

/-- `COMSEQ_3:7` (`Th7`): If `∀ n ≤ m, rseq1.n ≤ p * rseq2.n`, then
`Partial_Sums(rseq1).m ≤ p * Partial_Sums(rseq2).m`. -/
theorem th7 {rseq1 rseq2 p m : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence rseq1) (hs2 : SEQ_1.isRealSequence rseq2)
    (hp : XREAL_0.isReal p) (hm : ORDINAL1.isNatural m)
    (hle : ∀ n, n ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply rseq1 n ≤ᵉ p *ᶜ FUNCT_1.apply rseq2 n) :
    FUNCT_1.apply (SERIES_1.PartialSums rseq1) m ≤ᵉ p *ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq2) m := by
  have hps1 := SERIES_1.PartialSums_isRealSequence hs1
  have hps2 := SERIES_1.PartialSums_isRealSequence hs2
  obtain ⟨_, _, hps1_0, hps1_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs1) (realSeq_isComplexValued hs1)
  obtain ⟨_, _, hps2_0, hps2_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs2) (realSeq_isComplexValued hs2)
  have hall : ∀ k, ORDINAL1.isNatural k → k ≤ᵉ m →
      FUNCT_1.apply (SERIES_1.PartialSums rseq1) k ≤ᵉ p *ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq2) k := by
    intro k hk
    refine NAT_1.sch_NatInd
      (P := fun j => j ≤ᵉ m → FUNCT_1.apply (SERIES_1.PartialSums rseq1) j ≤ᵉ p *ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq2) j)
      ?_ ?_ k hk
    · intro h0m; rw [hps1_0, hps2_0]; exact hle ∅ NUMBERS.zero_mem_NAT h0m
    · intro j hj ih hj1m
      have hjm : j ≤ᵉ m := le_trans_r (nat_isReal hj) (nat_isReal (NAT_1.add_isNatural hj one_isNatural)) (nat_isReal hm)
        (XREAL_1.th29 one_isReal (nat_isReal hj) zero_lt_one).1 hj1m
      rw [hps1_step j hj, hps2_step j hj,
          XCMPLX_1.th8 (rc hp) (rc (realSeq_apply_isReal hps2)) (rc (realSeq_apply_isReal hs2))]
      exact XREAL_1.th7 (realSeq_apply_isReal hps1) (XREAL_0.mul_isReal hp (realSeq_apply_isReal hps2))
        (realSeq_apply_isReal hs1) (XREAL_0.mul_isReal hp (realSeq_apply_isReal hs2))
        (ih hjm) (hle _ (nat_mem_NAT (NAT_1.add_isNatural hj one_isNatural)) hj1m)
  exact hall m hm (le_refl_r (nat_isReal hm))

/-- `COMSEQ_3:8` (`Th8`): Block version of `th7`. -/
theorem th8 {rseq1 rseq2 p m : TarskiSet.{u}}
    (hs1 : SEQ_1.isRealSequence rseq1) (hs2 : SEQ_1.isRealSequence rseq2)
    (hp : XREAL_0.isReal p) (hm : ORDINAL1.isNatural m)
    (hle : ∀ n, n ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply rseq1 n ≤ᵉ p *ᶜ FUNCT_1.apply rseq2 n) :
    ∀ n l, ORDINAL1.isNatural n → ORDINAL1.isNatural l → n +ᶜ l ≤ᵉ m →
      FUNCT_1.apply (SERIES_1.PartialSums rseq1) (n +ᶜ l) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq1) n ≤ᵉ
        p *ᶜ (FUNCT_1.apply (SERIES_1.PartialSums rseq2) (n +ᶜ l) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq2) n) := by
  have hps1 := SERIES_1.PartialSums_isRealSequence hs1
  have hps2 := SERIES_1.PartialSums_isRealSequence hs2
  obtain ⟨_, _, _, hps1_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs1) (realSeq_isComplexValued hs1)
  obtain ⟨_, _, _, hps2_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs2) (realSeq_isComplexValued hs2)
  intro n l hn hl
  refine NAT_1.sch_NatInd
    (P := fun k => n +ᶜ k ≤ᵉ m →
      FUNCT_1.apply (SERIES_1.PartialSums rseq1) (n +ᶜ k) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq1) n ≤ᵉ
        p *ᶜ (FUNCT_1.apply (SERIES_1.PartialSums rseq2) (n +ᶜ k) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq2) n))
    ?_ ?_ l hl
  · intro _; rw [add_zero_c (rc (nat_isReal hn)), sub_self_c (rc (realSeq_apply_isReal hps1)),
      sub_self_c (rc (realSeq_apply_isReal hps2)), mul_zero_c (rc hp)]
    exact le_refl_r zero_isReal
  · intro k hk ih hnk1m
    have hnkN := NAT_1.add_isNatural hn hk
    have hnk1N := NAT_1.add_isNatural hnkN one_isNatural
    rw [XCMPLX_1.th1 (rc (nat_isReal hn)) (rc (nat_isReal hk)) (rc one_isReal)] at hnk1m ⊢
    have hnkm : n +ᶜ k ≤ᵉ m := le_trans_r (nat_isReal hnkN) (nat_isReal hnk1N) (nat_isReal hm)
      (XREAL_1.th29 one_isReal (nat_isReal hnkN) zero_lt_one).1 hnk1m
    rw [hps1_step _ hnkN, hps2_step _ hnkN,
        XCMPLX_1.th29 (rc (realSeq_apply_isReal hps1)) (rc (realSeq_apply_isReal hs1)) (rc (realSeq_apply_isReal hps1)),
        XCMPLX_1.th29 (rc (realSeq_apply_isReal hps2)) (rc (realSeq_apply_isReal hs2)) (rc (realSeq_apply_isReal hps2)),
        XCMPLX_1.th8 (rc hp) (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hps2) (realSeq_apply_isReal hps2)))
          (rc (realSeq_apply_isReal hs2))]
    exact XREAL_1.th7 (XREAL_0.sub_isReal (realSeq_apply_isReal hps1) (realSeq_apply_isReal hps1))
      (XREAL_0.mul_isReal hp (XREAL_0.sub_isReal (realSeq_apply_isReal hps2) (realSeq_apply_isReal hps2)))
      (realSeq_apply_isReal hs1) (XREAL_0.mul_isReal hp (realSeq_apply_isReal hs2))
      (ih hnkm) (hle _ (nat_mem_NAT hnk1N) hnk1m)

/-- `COMSEQ_3:9` (`Th9`): For a non-negative real sequence, `|Partial_Sums.m - Partial_Sums.n| = Partial_Sums.m - Partial_Sums.n`
for `n ≤ m`, and `|Partial_Sums.n| = Partial_Sums.n`. -/
theorem th9 {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply rseq n) :
    (∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
      COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums rseq) m -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq) n) =
        FUNCT_1.apply (SERIES_1.PartialSums rseq) m -ᶜ FUNCT_1.apply (SERIES_1.PartialSums rseq) n) ∧
    (∀ n, n ∈ NUMBERS.NAT →
      COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums rseq) n) = FUNCT_1.apply (SERIES_1.PartialSums rseq) n) := by
  have hps := SERIES_1.PartialSums_isRealSequence hs
  have hnd := SERIES_1.th16 hs hnn
  obtain ⟨_, _, hps0, _⟩ := SERIES_1.def1 (realSeq_isManySortedSet hs) (realSeq_isComplexValued hs)
  constructor
  · intro n m hn hm hnm
    have hle := (SEQM_3.th6 hps).mp hnd n m hn hm hnm
    exact COMPLEX1.th43 (XREAL_0.sub_isReal (realSeq_apply_isReal hps) (realSeq_apply_isReal hps))
      (XREAL_1.th48 (realSeq_apply_isReal hps) (realSeq_apply_isReal hps) hle)
  · intro n hn
    have h0n := (SEQM_3.th6 hps).mp hnd ∅ n NUMBERS.zero_mem_NAT hn (NAT_1.nat_nonneg (mem_NAT_nat hn))
    rw [hps0] at h0n
    exact COMPLEX1.th43 (realSeq_apply_isReal hps)
      (le_trans_r zero_isReal (realSeq_apply_isReal hs) (realSeq_apply_isReal hps) (hnn ∅ NUMBERS.zero_mem_NAT) h0n)

/-- `COMSEQ_3:10` (`Th10`): If `seq1, seq2` are convergent and `lim (seq1 - seq2) = 0c`,
then `lim seq1 = lim seq2`. -/
theorem th10 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (hc1 : COMSEQ_2.isConvergent seq1) (hc2 : COMSEQ_2.isConvergent seq2)
    (hlim : COMSEQ_2.lim (VALUED_1.fsub seq1 seq2) = ∅) :
    COMSEQ_2.lim seq1 = COMSEQ_2.lim seq2 := by
  have h := COMSEQ_2.th26 hs1 hs2 hc1 hc2
  rw [hlim] at h
  exact XCMPLX_1.th15 (COMSEQ_2.lim_isComplex hc1) (COMSEQ_2.lim_isComplex hc2) h.symm

-- ============================================================================
-- Definitions 1–2 & Theorem 11: Complex GeoSeq
-- ============================================================================

theorem cGeoSeq_exists {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    ∃ f : TarskiSet.{u}, COMSEQ_1.isComplexSequence f ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = COMPLEX1.one_r ∧
      ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = FUNCT_1.apply f n *ᶜ z :=
  RECDEF_1.sch_RecExD COMPLEX_ne_empty COMPLEX1.one_r_mem_COMPLEX
    (fun _ x y => y = x *ᶜ z)
    (fun _ _ x hx => ⟨x *ᶜ z, (XCMPLX_0.def2 _).mp (XCMPLX_0.mul_isComplex ((XCMPLX_0.def2 x).mpr hx) hz), rfl⟩)

/-- `COMSEQ_3:def 1` (`Def1`): Complex geometric sequence `z GeoSeq`. -/
noncomputable def GeoSeq (z : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (XCMPLX_0.isComplex z)
  if hz : XCMPLX_0.isComplex z then Classical.choose (cGeoSeq_exists hz) else ∅

theorem def1 {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    COMSEQ_1.isComplexSequence (GeoSeq z) ∧
    FUNCT_1.apply (GeoSeq z) (∅ : TarskiSet.{u}) = COMPLEX1.one_r ∧
    ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply (GeoSeq z) (n +ᶜ FUNCT_3.one) = FUNCT_1.apply (GeoSeq z) n *ᶜ z := by
  unfold GeoSeq; rw [dite_eq_left hz]; exact Classical.choose_spec (cGeoSeq_exists hz)

theorem def1_unique {z f : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hf : COMSEQ_1.isComplexSequence f)
    (h0 : FUNCT_1.apply f (∅ : TarskiSet.{u}) = COMPLEX1.one_r)
    (hstep : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = FUNCT_1.apply f n *ᶜ z) :
    f = GeoSeq z := by
  obtain ⟨hg, hg0, hg_step⟩ := def1 hz
  refine FUNCT_1.th2 hf.1.1 hg.1.1 ((cseq_dom hf).trans (cseq_dom hg).symm) fun n hn => ?_
  have hnN := mem_NAT_nat (cseq_dom hf ▸ hn)
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_1.apply f k = FUNCT_1.apply (GeoSeq z) k) ?_ ?_ n hnN
  · rw [h0, hg0]
  · intro k hk ih; rw [hstep k hk, hg_step k hk, ih]

/-- `COMSEQ_3:def 2` (redefinition): `z #N n = (z GeoSeq).n`, i.e., `NEWTON.pow z n = (GeoSeq z).n`. -/
theorem def2 {z n : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hn : ORDINAL1.isNatural n) :
    NEWTON.pow z n = FUNCT_1.apply (GeoSeq z) n := by
  obtain ⟨_, hg0, hg_step⟩ := def1 hz
  refine NAT_1.sch_NatInd (P := fun k => NEWTON.pow z k = FUNCT_1.apply (GeoSeq z) k) ?_ ?_ n hn
  · rw [NEWTON.th4, hg0, one_r_eq_one]
  · intro k hk ih; rw [NEWTON.th6 hz hk, hg_step k hk, ih]

/-- `COMSEQ_3:11` (`Th11`): `z #N 0 = 1r`. -/
theorem th11 (z : TarskiSet.{u}) : NEWTON.pow z (∅ : TarskiSet.{u}) = COMPLEX1.one_r := by
  rw [NEWTON.th4, one_r_eq_one]

-- ============================================================================
-- Definitions 3–6 & Registrations/Redefinitions: Re f, Im f
-- ============================================================================

theorem reFun_exists (f : TarskiSet.{u}) :
    ∃ g : TarskiSet.{u}, FUNCT_1.isFunction g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom g → FUNCT_1.apply g x = COMPLEX1.Re (FUNCT_1.apply f x) := by
  obtain ⟨g, hg, hdom, happ⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun x => COMPLEX1.Re (FUNCT_1.apply f x))
  exact ⟨g, hg, hdom, fun x hx => happ x (hdom ▸ hx)⟩

theorem imFun_exists (f : TarskiSet.{u}) :
    ∃ g : TarskiSet.{u}, FUNCT_1.isFunction g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom g → FUNCT_1.apply g x = COMPLEX1.Im (FUNCT_1.apply f x) := by
  obtain ⟨g, hg, hdom, happ⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun x => COMPLEX1.Im (FUNCT_1.apply f x))
  exact ⟨g, hg, hdom, fun x hx => happ x (hdom ▸ hx)⟩

/-- `COMSEQ_3:def 3` (`Def3`): `Re f`, the pointwise real part of a complex-valued function `f`. -/
noncomputable def ReFun (f : TarskiSet.{u}) : TarskiSet.{u} := Classical.choose (reFun_exists f)

/-- `COMSEQ_3:def 4` (`Def4`): `Im f`, the pointwise imaginary part of a complex-valued function `f`. -/
noncomputable def ImFun (f : TarskiSet.{u}) : TarskiSet.{u} := Classical.choose (imFun_exists f)

theorem def3 (f : TarskiSet.{u}) :
    FUNCT_1.isFunction (ReFun f) ∧ RELAT_1.dom (ReFun f) = RELAT_1.dom f ∧
    ∀ x, x ∈ RELAT_1.dom (ReFun f) → FUNCT_1.apply (ReFun f) x = COMPLEX1.Re (FUNCT_1.apply f x) :=
  Classical.choose_spec (reFun_exists f)

theorem def4 (f : TarskiSet.{u}) :
    FUNCT_1.isFunction (ImFun f) ∧ RELAT_1.dom (ImFun f) = RELAT_1.dom f ∧
    ∀ x, x ∈ RELAT_1.dom (ImFun f) → FUNCT_1.apply (ImFun f) x = COMPLEX1.Im (FUNCT_1.apply f x) :=
  Classical.choose_spec (imFun_exists f)

/-- Registration (`COMSEQ_3`): `Re f` is real-valued for a complex-valued function `f`. -/
theorem ReFun_isRealValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hcv : VALUED_0.isComplexValued f) :
    VALUED_0.isRealValued (ReFun f) := by
  obtain ⟨hg, hdom, happ⟩ := def3 f
  refine (VALUED_0.def3 _).mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
  rw [happ x hx]
  have hfx : XCMPLX_0.isComplex (FUNCT_1.apply f x) :=
    (XCMPLX_0.def2 _).mpr ((VALUED_0.def1 f).mp hcv _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hdom ▸ hx, rfl⟩))
  exact COMPLEX1.Re_mem_REAL hfx

/-- Registration (`COMSEQ_3`): `Im f` is real-valued for a complex-valued function `f`. -/
theorem ImFun_isRealValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hcv : VALUED_0.isComplexValued f) :
    VALUED_0.isRealValued (ImFun f) := by
  obtain ⟨hg, hdom, happ⟩ := def4 f
  refine (VALUED_0.def3 _).mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
  rw [happ x hx]
  have hfx : XCMPLX_0.isComplex (FUNCT_1.apply f x) :=
    (XCMPLX_0.def2 _).mpr ((VALUED_0.def1 f).mp hcv _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hdom ▸ hx, rfl⟩))
  exact COMPLEX1.Im_mem_REAL hfx

/-- Redefinition (`COMSEQ_3`): `Re f` is a `PartFunc of X, REAL` when `f` is a `PartFunc of X, COMPLEX`. -/
theorem ReFun_isPartFunc {X f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f X NUMBERS.COMPLEX) :
    PARTFUN1.isPartFunc (ReFun f) X NUMBERS.REAL := by
  obtain ⟨hg, hdom, _⟩ := def3 f
  have hcv : VALUED_0.isComplexValued f := (VALUED_0.def1 f).mpr fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.2 _ ((FUNCT_1.th1 hf.1.2).mpr ⟨hx, rfl⟩))).2
  have hdom_sub : RELAT_1.dom (ReFun f) ⊆ X := by
    rw [hdom]; intro x hx
    exact (ZFMISC_1.th87.mp (hf.2 _ ((FUNCT_1.th1 hf.1.2).mpr ⟨hx, rfl⟩))).1
  have hrng_sub : RELAT_1.rng (ReFun f) ⊆ NUMBERS.REAL := (VALUED_0.def3 _).mp (ReFun_isRealValued hf.1 hcv)
  refine ⟨hg, fun p hp => ?_⟩
  obtain ⟨x, y, rfl⟩ := hg.1 p hp
  have hx : x ∈ RELAT_1.dom (ReFun f) := (FUNCT_1.th1 hg.2).mp hp |>.1
  have hy : y ∈ RELAT_1.rng (ReFun f) := (FUNCT_1.def3 hg.2).mpr ⟨x, hx, ((FUNCT_1.th1 hg.2).mp hp).2⟩
  exact ZFMISC_1.th87.mpr ⟨hdom_sub x hx, hrng_sub y hy⟩

/-- Redefinition (`COMSEQ_3`): `Im f` is a `PartFunc of X, REAL` when `f` is a `PartFunc of X, COMPLEX`. -/
theorem ImFun_isPartFunc {X f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f X NUMBERS.COMPLEX) :
    PARTFUN1.isPartFunc (ImFun f) X NUMBERS.REAL := by
  obtain ⟨hg, hdom, _⟩ := def4 f
  have hcv : VALUED_0.isComplexValued f := (VALUED_0.def1 f).mpr fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.2 _ ((FUNCT_1.th1 hf.1.2).mpr ⟨hx, rfl⟩))).2
  have hdom_sub : RELAT_1.dom (ImFun f) ⊆ X := by
    rw [hdom]; intro x hx
    exact (ZFMISC_1.th87.mp (hf.2 _ ((FUNCT_1.th1 hf.1.2).mpr ⟨hx, rfl⟩))).1
  have hrng_sub : RELAT_1.rng (ImFun f) ⊆ NUMBERS.REAL := (VALUED_0.def3 _).mp (ImFun_isRealValued hf.1 hcv)
  refine ⟨hg, fun p hp => ?_⟩
  obtain ⟨x, y, rfl⟩ := hg.1 p hp
  have hx : x ∈ RELAT_1.dom (ImFun f) := (FUNCT_1.th1 hg.2).mp hp |>.1
  have hy : y ∈ RELAT_1.rng (ImFun f) := (FUNCT_1.def3 hg.2).mpr ⟨x, hx, ((FUNCT_1.th1 hg.2).mp hp).2⟩
  exact ZFMISC_1.th87.mpr ⟨hdom_sub x hx, hrng_sub y hy⟩

/-- Redefinition `COMSEQ_3:def 5` (`Def5`): `Re c` is a `Real_Sequence` with `(Re c).n = Re (c.n)`. -/
theorem ReFun_isRealSequence {c : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) :
    SEQ_1.isRealSequence (ReFun c) := by
  obtain ⟨hg, hdom, _⟩ := def3 c
  exact mkIsSeq hg (hdom.trans (cseq_dom hc)) ((VALUED_0.def3 _).mp (ReFun_isRealValued hc.1.1 (cseq_isComplexValued hc)))

theorem def5 {c n : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (ReFun c) n = COMPLEX1.Re (FUNCT_1.apply c n) :=
  (def3 c).2.2 n ((def3 c).2.1.symm ▸ (cseq_dom hc).symm ▸ hn)

/-- Redefinition `COMSEQ_3:def 6` (`Def6`): `Im c` is a `Real_Sequence` with `(Im c).n = Im (c.n)`. -/
theorem ImFun_isRealSequence {c : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) :
    SEQ_1.isRealSequence (ImFun c) := by
  obtain ⟨hg, hdom, _⟩ := def4 c
  exact mkIsSeq hg (hdom.trans (cseq_dom hc)) ((VALUED_0.def3 _).mp (ImFun_isRealValued hc.1.1 (cseq_isComplexValued hc)))

theorem def6 {c n : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (ImFun c) n = COMPLEX1.Im (FUNCT_1.apply c n) :=
  (def4 c).2.2 n ((def4 c).2.1.symm ▸ (cseq_dom hc).symm ▸ hn)

-- ============================================================================
-- Theorems 12–23: Re/Im inequalities and algebraic laws
-- ============================================================================

/-- `COMSEQ_3:12` (`Th12`): `|.z.| ≤ |Re z| + |Im z|`. -/
theorem th12 {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    COMPLEX1.cabs z ≤ᵉ COMPLEX1.cabs (COMPLEX1.Re z) +ᶜ COMPLEX1.cabs (COMPLEX1.Im z) := by
  have h1 := COMPLEX1.th56 (rc (COMPLEX1.Re_isReal hz)) (XCMPLX_0.mul_isComplex (rc (COMPLEX1.Im_isReal hz)) XCMPLX_0.i_isComplex)
  rw [COMPLEX1.th13 hz, COMPLEX1.th65 (rc (COMPLEX1.Im_isReal hz)) XCMPLX_0.i_isComplex,
      COMPLEX1.th49, mul_one_c (rc (COMPLEX1.cabs_isReal _))] at h1
  exact h1

/-- `COMSEQ_3:13` (`Th13`): `|Re z| ≤ |.z.| ∧ |Im z| ≤ |.z.|`. -/
theorem th13 {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    COMPLEX1.cabs (COMPLEX1.Re z) ≤ᵉ COMPLEX1.cabs z ∧
    COMPLEX1.cabs (COMPLEX1.Im z) ≤ᵉ COMPLEX1.cabs z := by
  have hreR := COMPLEX1.Re_isReal hz
  have himR := COMPLEX1.Im_isReal hz
  have hsq_re_nn : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (COMPLEX1.Re z) := XREAL_1.th63 hreR
  have hsq_im_nn : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (COMPLEX1.Im z) := XREAL_1.th63 himR
  have hsq_le1 : SQUARE_1.sq (COMPLEX1.Re z) ≤ᵉ SQUARE_1.sq (COMPLEX1.Re z) +ᶜ SQUARE_1.sq (COMPLEX1.Im z) := by
    have h := XREAL_1.th7 (SQUARE_1.sq_isReal hreR) (SQUARE_1.sq_isReal hreR) zero_isReal (SQUARE_1.sq_isReal himR)
      (le_refl_r (SQUARE_1.sq_isReal hreR)) hsq_im_nn
    rwa [add_zero_c (rc (SQUARE_1.sq_isReal hreR))] at h
  have hsq_le2 : SQUARE_1.sq (COMPLEX1.Im z) ≤ᵉ SQUARE_1.sq (COMPLEX1.Re z) +ᶜ SQUARE_1.sq (COMPLEX1.Im z) := by
    have h := XREAL_1.th7 zero_isReal (SQUARE_1.sq_isReal hreR) (SQUARE_1.sq_isReal himR) (SQUARE_1.sq_isReal himR)
      hsq_re_nn (le_refl_r (SQUARE_1.sq_isReal himR))
    rwa [zero_add_c (rc (SQUARE_1.sq_isReal himR))] at h
  have hsq0 : SQUARE_1.sq (∅ : TarskiSet.{u}) = ∅ := mul_zero_c (rc zero_isReal)
  have hre_abs : COMPLEX1.cabs (COMPLEX1.Re z) = SQUARE_1.sqrt (SQUARE_1.sq (COMPLEX1.Re z)) :=
    (SQUARE_1.th22 (COMPLEX1.cabs_isReal _) (COMPLEX1.th46 (rc hreR))).symm.trans
      (congrArg SQUARE_1.sqrt (by rw [COMPLEX1.cabs_sq (rc hreR), COMPLEX1.Re_of_real hreR, COMPLEX1.Im_of_real hreR,
        hsq0, add_zero_c (rc (SQUARE_1.sq_isReal hreR))]))
  have him_abs : COMPLEX1.cabs (COMPLEX1.Im z) = SQUARE_1.sqrt (SQUARE_1.sq (COMPLEX1.Im z)) :=
    (SQUARE_1.th22 (COMPLEX1.cabs_isReal _) (COMPLEX1.th46 (rc himR))).symm.trans
      (congrArg SQUARE_1.sqrt (by rw [COMPLEX1.cabs_sq (rc himR), COMPLEX1.Re_of_real himR, COMPLEX1.Im_of_real himR,
        hsq0, add_zero_c (rc (SQUARE_1.sq_isReal himR))]))
  have hz_abs : COMPLEX1.cabs z = SQUARE_1.sqrt (SQUARE_1.sq (COMPLEX1.Re z) +ᶜ SQUARE_1.sq (COMPLEX1.Im z)) :=
    (SQUARE_1.th22 (COMPLEX1.cabs_isReal z) (COMPLEX1.th46 hz)).symm.trans (congrArg SQUARE_1.sqrt (COMPLEX1.cabs_sq hz))
  rw [hre_abs, him_abs, hz_abs]
  exact ⟨SQUARE_1.th26 (SQUARE_1.sq_isReal hreR) (XREAL_0.add_isReal (SQUARE_1.sq_isReal hreR) (SQUARE_1.sq_isReal himR)) hsq_re_nn hsq_le1,
         SQUARE_1.th26 (SQUARE_1.sq_isReal himR) (XREAL_0.add_isReal (SQUARE_1.sq_isReal hreR) (SQUARE_1.sq_isReal himR)) hsq_im_nn hsq_le2⟩

/-- `COMSEQ_3:14` (`Th14`): `Re seq1 = Re seq2 ∧ Im seq1 = Im seq2 → seq1 = seq2`. -/
theorem th14 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (hre : ReFun seq1 = ReFun seq2) (him : ImFun seq1 = ImFun seq2) :
    seq1 = seq2 := by
  refine FUNCT_1.th2 hs1.1.1 hs2.1.1 ((cseq_dom hs1).trans (cseq_dom hs2).symm) fun n hn => ?_
  have hn_in := cseq_dom hs1 ▸ hn
  rw [← COMPLEX1.th13 (cseq_apply_isComplex (n := n) hs1),
      ← COMPLEX1.th13 (cseq_apply_isComplex (n := n) hs2),
      ← def5 hs1 hn_in, ← def5 hs2 hn_in, ← def6 hs1 hn_in, ← def6 hs2 hn_in, hre, him]

/-- `COMSEQ_3:15` (`Th15`): `Re seq1 + Re seq2 = Re (seq1 + seq2) ∧ Im seq1 + Im seq2 = Im (seq1 + seq2)`. -/
theorem th15 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2) :
    VALUED_1.fadd (ReFun seq1) (ReFun seq2) = ReFun (VALUED_1.fadd seq1 seq2) ∧
    VALUED_1.fadd (ImFun seq1) (ImFun seq2) = ImFun (VALUED_1.fadd seq1 seq2) := by
  have hs12 := cseq_fadd_isCSeq hs1 hs2
  have hre1 := ReFun_isRealSequence hs1; have hre2 := ReFun_isRealSequence hs2; have hre12 := ReFun_isRealSequence hs12
  have him1 := ImFun_isRealSequence hs1; have him2 := ImFun_isRealSequence hs2; have him12 := ImFun_isRealSequence hs12
  have hre_add := realSeq_fadd_isRealSeq hre1 hre2
  have him_add := realSeq_fadd_isRealSeq him1 him2
  constructor
  · refine FUNCT_1.th2 hre_add.1.1 hre12.1.1 ((realSeq_dom hre_add).trans (realSeq_dom hre12).symm) fun n hn => ?_
    have hn_in := realSeq_dom hre_add ▸ hn
    rw [cseq_fadd_apply (realSeq_isComplexSeq hre1) (realSeq_isComplexSeq hre2) hn_in,
        def5 hs1 hn_in, def5 hs2 hn_in, def5 hs12 hn_in, cseq_fadd_apply hs1 hs2 hn_in,
        COMPLEX1.def5 (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2),
        (COMPLEX1.th12 (XREAL_0.add_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2)))
          (XREAL_0.add_isReal (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs2)))).1]
  · refine FUNCT_1.th2 him_add.1.1 him12.1.1 ((realSeq_dom him_add).trans (realSeq_dom him12).symm) fun n hn => ?_
    have hn_in := realSeq_dom him_add ▸ hn
    rw [cseq_fadd_apply (realSeq_isComplexSeq him1) (realSeq_isComplexSeq him2) hn_in,
        def6 hs1 hn_in, def6 hs2 hn_in, def6 hs12 hn_in, cseq_fadd_apply hs1 hs2 hn_in,
        COMPLEX1.def5 (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2),
        (COMPLEX1.th12 (XREAL_0.add_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2)))
          (XREAL_0.add_isReal (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs2)))).2]

/-- `COMSEQ_3:16` (`Th16`): `-(Re seq) = Re (-seq) ∧ -(Im seq) = Im (-seq)`. -/
theorem th16 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) :
    VALUED_1.fneg (ReFun seq) = ReFun (VALUED_1.fneg seq) ∧
    VALUED_1.fneg (ImFun seq) = ImFun (VALUED_1.fneg seq) := by
  have hneg := cseq_fneg_isCSeq hs
  have hre := ReFun_isRealSequence hs; have hre_n := ReFun_isRealSequence hneg
  have him := ImFun_isRealSequence hs; have him_n := ImFun_isRealSequence hneg
  have hnre := realSeq_fneg_isRealSeq hre; have hnim := realSeq_fneg_isRealSeq him
  constructor
  · refine FUNCT_1.th2 hnre.1.1 hre_n.1.1 ((realSeq_dom hnre).trans (realSeq_dom hre_n).symm) fun n hn => ?_
    have hn_in := realSeq_dom hnre ▸ hn
    rw [cseq_fneg_apply (realSeq_isComplexSeq hre) hn_in, def5 hs hn_in, def5 hneg hn_in,
        cseq_fneg_apply hs hn_in, (COMPLEX1.th17 (cseq_apply_isComplex hs)).1]
  · refine FUNCT_1.th2 hnim.1.1 him_n.1.1 ((realSeq_dom hnim).trans (realSeq_dom him_n).symm) fun n hn => ?_
    have hn_in := realSeq_dom hnim ▸ hn
    rw [cseq_fneg_apply (realSeq_isComplexSeq him) hn_in, def6 hs hn_in, def6 hneg hn_in,
        cseq_fneg_apply hs hn_in, (COMPLEX1.th17 (cseq_apply_isComplex hs)).2]

/-- `COMSEQ_3:17` (`Th17`): `r * Re z = Re (r * z) ∧ r * Im z = Im (r * z)`. -/
theorem th17 {r z : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hz : XCMPLX_0.isComplex z) :
    r *ᶜ COMPLEX1.Re z = COMPLEX1.Re (r *ᶜ z) ∧ r *ᶜ COMPLEX1.Im z = COMPLEX1.Im (r *ᶜ z) := by
  rw [COMPLEX1.def6 (rc hr) hz, COMPLEX1.Re_of_real hr, COMPLEX1.Im_of_real hr,
      zero_mul_c (rc (COMPLEX1.Im_isReal hz)), mul_zero_c (rc (COMPLEX1.Re_isReal hz)),
      sub_zero_c (rc (XREAL_0.mul_isReal hr (COMPLEX1.Re_isReal hz))),
      add_zero_c (rc (XREAL_0.mul_isReal hr (COMPLEX1.Im_isReal hz)))]
  have h12 := COMPLEX1.th12 (XREAL_0.mul_isReal hr (COMPLEX1.Re_isReal hz)) (XREAL_0.mul_isReal hr (COMPLEX1.Im_isReal hz))
  exact ⟨h12.1.symm, h12.2.symm⟩

/-- `COMSEQ_3:18` (`Th18`): `Re seq1 - Re seq2 = Re (seq1 - seq2) ∧ Im seq1 - Im seq2 = Im (seq1 - seq2)`. -/
theorem th18 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2) :
    VALUED_1.fsub (ReFun seq1) (ReFun seq2) = ReFun (VALUED_1.fsub seq1 seq2) ∧
    VALUED_1.fsub (ImFun seq1) (ImFun seq2) = ImFun (VALUED_1.fsub seq1 seq2) := by
  have hs12 := cseq_fsub_isCSeq hs1 hs2
  have hre1 := ReFun_isRealSequence hs1; have hre2 := ReFun_isRealSequence hs2; have hre12 := ReFun_isRealSequence hs12
  have him1 := ImFun_isRealSequence hs1; have him2 := ImFun_isRealSequence hs2; have him12 := ImFun_isRealSequence hs12
  have hre_sub := realSeq_fsub_isRealSeq hre1 hre2; have him_sub := realSeq_fsub_isRealSeq him1 him2
  constructor
  · refine FUNCT_1.th2 hre_sub.1.1 hre12.1.1 ((realSeq_dom hre_sub).trans (realSeq_dom hre12).symm) fun n hn => ?_
    have hn_in := realSeq_dom hre_sub ▸ hn
    rw [cseq_fsub_apply (realSeq_isComplexSeq hre1) (realSeq_isComplexSeq hre2) hn_in,
        def5 hs1 hn_in, def5 hs2 hn_in, def5 hs12 hn_in, cseq_fsub_apply hs1 hs2 hn_in,
        (COMPLEX1.th19 (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2)).1]
  · refine FUNCT_1.th2 him_sub.1.1 him12.1.1 ((realSeq_dom him_sub).trans (realSeq_dom him12).symm) fun n hn => ?_
    have hn_in := realSeq_dom him_sub ▸ hn
    rw [cseq_fsub_apply (realSeq_isComplexSeq him1) (realSeq_isComplexSeq him2) hn_in,
        def6 hs1 hn_in, def6 hs2 hn_in, def6 hs12 hn_in, cseq_fsub_apply hs1 hs2 hn_in,
        (COMPLEX1.th19 (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2)).2]

/-- `COMSEQ_3:19` (`Th19`): `r (#) Re seq = Re (r (#) seq) ∧ r (#) Im seq = Im (r (#) seq)`. -/
theorem th19 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : COMSEQ_1.isComplexSequence seq) :
    VALUED_1.smul r (ReFun seq) = ReFun (VALUED_1.smul r seq) ∧
    VALUED_1.smul r (ImFun seq) = ImFun (VALUED_1.smul r seq) := by
  have hrs := cseq_smul_isCSeq (rc hr) hs
  have hre := ReFun_isRealSequence hs; have hre_r := ReFun_isRealSequence hrs
  have him := ImFun_isRealSequence hs; have him_r := ImFun_isRealSequence hrs
  have hsre := realSeq_smul_isRealSeq hr hre; have hsim := realSeq_smul_isRealSeq hr him
  constructor
  · refine FUNCT_1.th2 hsre.1.1 hre_r.1.1 ((realSeq_dom hsre).trans (realSeq_dom hre_r).symm) fun n hn => ?_
    have hn_in := realSeq_dom hsre ▸ hn
    rw [cseq_smul_apply (rc hr) (realSeq_isComplexSeq hre) hn_in, def5 hs hn_in, def5 hrs hn_in,
        cseq_smul_apply (rc hr) hs hn_in, (th17 hr (cseq_apply_isComplex hs)).1]
  · refine FUNCT_1.th2 hsim.1.1 him_r.1.1 ((realSeq_dom hsim).trans (realSeq_dom him_r).symm) fun n hn => ?_
    have hn_in := realSeq_dom hsim ▸ hn
    rw [cseq_smul_apply (rc hr) (realSeq_isComplexSeq him) hn_in, def6 hs hn_in, def6 hrs hn_in,
        cseq_smul_apply (rc hr) hs hn_in, (th17 hr (cseq_apply_isComplex hs)).2]

/-- `COMSEQ_3:20` (`Th20`): `Re (z (#) seq) = Re z (#) Re seq - Im z (#) Im seq` and
`Im (z (#) seq) = Re z (#) Im seq + Im z (#) Re seq`. -/
theorem th20 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hs : COMSEQ_1.isComplexSequence seq) :
    ReFun (VALUED_1.smul z seq) =
      VALUED_1.fsub (VALUED_1.smul (COMPLEX1.Re z) (ReFun seq)) (VALUED_1.smul (COMPLEX1.Im z) (ImFun seq)) ∧
    ImFun (VALUED_1.smul z seq) =
      VALUED_1.fadd (VALUED_1.smul (COMPLEX1.Re z) (ImFun seq)) (VALUED_1.smul (COMPLEX1.Im z) (ReFun seq)) := by
  have hzs := cseq_smul_isCSeq hz hs
  have hre := ReFun_isRealSequence hs; have him := ImFun_isRealSequence hs
  have hrez := ReFun_isRealSequence hzs; have himz := ImFun_isRealSequence hzs
  have hrr := realSeq_smul_isRealSeq (COMPLEX1.Re_isReal hz) hre
  have hii := realSeq_smul_isRealSeq (COMPLEX1.Im_isReal hz) him
  have hri := realSeq_smul_isRealSeq (COMPLEX1.Re_isReal hz) him
  have hir := realSeq_smul_isRealSeq (COMPLEX1.Im_isReal hz) hre
  have hsub := realSeq_fsub_isRealSeq hrr hii
  have hadd := realSeq_fadd_isRealSeq hri hir
  constructor
  · refine FUNCT_1.th2 hrez.1.1 hsub.1.1 ((realSeq_dom hrez).trans (realSeq_dom hsub).symm) fun n hn => ?_
    have hn_in := realSeq_dom hrez ▸ hn
    rw [def5 hzs hn_in, cseq_smul_apply hz hs hn_in,
        cseq_fsub_apply (realSeq_isComplexSeq hrr) (realSeq_isComplexSeq hii) hn_in,
        cseq_smul_apply (rc (COMPLEX1.Re_isReal hz)) (realSeq_isComplexSeq hre) hn_in,
        cseq_smul_apply (rc (COMPLEX1.Im_isReal hz)) (realSeq_isComplexSeq him) hn_in,
        def5 hs hn_in, def6 hs hn_in, COMPLEX1.def6 hz (cseq_apply_isComplex hs)]
    exact (COMPLEX1.th12
      (XREAL_0.sub_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal hz) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs)))
        (XREAL_0.mul_isReal (COMPLEX1.Im_isReal hz) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs))))
      (XREAL_0.add_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal hz) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs)))
        (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs)) (COMPLEX1.Im_isReal hz)))).1
  · refine FUNCT_1.th2 himz.1.1 hadd.1.1 ((realSeq_dom himz).trans (realSeq_dom hadd).symm) fun n hn => ?_
    have hn_in := realSeq_dom himz ▸ hn
    rw [def6 hzs hn_in, cseq_smul_apply hz hs hn_in,
        cseq_fadd_apply (realSeq_isComplexSeq hri) (realSeq_isComplexSeq hir) hn_in,
        cseq_smul_apply (rc (COMPLEX1.Re_isReal hz)) (realSeq_isComplexSeq him) hn_in,
        cseq_smul_apply (rc (COMPLEX1.Im_isReal hz)) (realSeq_isComplexSeq hre) hn_in,
        def5 hs hn_in, def6 hs hn_in, COMPLEX1.def6 hz (cseq_apply_isComplex hs),
        (COMPLEX1.th12
          (XREAL_0.sub_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal hz) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs)))
            (XREAL_0.mul_isReal (COMPLEX1.Im_isReal hz) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs))))
          (XREAL_0.add_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal hz) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs)))
            (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs)) (COMPLEX1.Im_isReal hz)))).2,
        XCMPLX_0.mul_comm (rc (COMPLEX1.Re_isReal (cseq_apply_isComplex hs))) (rc (COMPLEX1.Im_isReal hz))]

/-- `COMSEQ_3:21` (`Th21`): `Re (seq1 (#) seq2) = Re seq1 (#) Re seq2 - Im seq1 (#) Im seq2` and
`Im (seq1 (#) seq2) = Re seq1 (#) Im seq2 + Im seq1 (#) Re seq2`. -/
theorem th21 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2) :
    ReFun (VALUED_1.fmul seq1 seq2) =
      VALUED_1.fsub (VALUED_1.fmul (ReFun seq1) (ReFun seq2)) (VALUED_1.fmul (ImFun seq1) (ImFun seq2)) ∧
    ImFun (VALUED_1.fmul seq1 seq2) =
      VALUED_1.fadd (VALUED_1.fmul (ReFun seq1) (ImFun seq2)) (VALUED_1.fmul (ImFun seq1) (ReFun seq2)) := by
  have hs12 := cseq_fmul_isCSeq hs1 hs2
  have hre1 := ReFun_isRealSequence hs1; have hre2 := ReFun_isRealSequence hs2
  have him1 := ImFun_isRealSequence hs1; have him2 := ImFun_isRealSequence hs2
  have hre12 := ReFun_isRealSequence hs12; have him12 := ImFun_isRealSequence hs12
  have hrr := realSeq_fmul_isRealSeq hre1 hre2; have hii := realSeq_fmul_isRealSeq him1 him2
  have hri := realSeq_fmul_isRealSeq hre1 him2; have hir := realSeq_fmul_isRealSeq him1 hre2
  have hsub := realSeq_fsub_isRealSeq hrr hii; have hadd := realSeq_fadd_isRealSeq hri hir
  constructor
  · refine FUNCT_1.th2 hre12.1.1 hsub.1.1 ((realSeq_dom hre12).trans (realSeq_dom hsub).symm) fun n hn => ?_
    have hn_in := realSeq_dom hre12 ▸ hn
    rw [def5 hs12 hn_in, cseq_fmul_apply hs1 hs2 hn_in,
        cseq_fsub_apply (realSeq_isComplexSeq hrr) (realSeq_isComplexSeq hii) hn_in,
        cseq_fmul_apply (realSeq_isComplexSeq hre1) (realSeq_isComplexSeq hre2) hn_in,
        cseq_fmul_apply (realSeq_isComplexSeq him1) (realSeq_isComplexSeq him2) hn_in,
        def5 hs1 hn_in, def5 hs2 hn_in, def6 hs1 hn_in, def6 hs2 hn_in,
        COMPLEX1.def6 (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2)]
    exact (COMPLEX1.th12
      (XREAL_0.sub_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2)))
        (XREAL_0.mul_isReal (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs2))))
      (XREAL_0.add_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs2)))
        (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1))))).1
  · refine FUNCT_1.th2 him12.1.1 hadd.1.1 ((realSeq_dom him12).trans (realSeq_dom hadd).symm) fun n hn => ?_
    have hn_in := realSeq_dom him12 ▸ hn
    rw [def6 hs12 hn_in, cseq_fmul_apply hs1 hs2 hn_in,
        cseq_fadd_apply (realSeq_isComplexSeq hri) (realSeq_isComplexSeq hir) hn_in,
        cseq_fmul_apply (realSeq_isComplexSeq hre1) (realSeq_isComplexSeq him2) hn_in,
        cseq_fmul_apply (realSeq_isComplexSeq him1) (realSeq_isComplexSeq hre2) hn_in,
        def5 hs1 hn_in, def5 hs2 hn_in, def6 hs1 hn_in, def6 hs2 hn_in,
        COMPLEX1.def6 (cseq_apply_isComplex hs1) (cseq_apply_isComplex hs2),
        (COMPLEX1.th12
          (XREAL_0.sub_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2)))
            (XREAL_0.mul_isReal (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs2))))
          (XREAL_0.add_isReal (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs1)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs2)))
            (XREAL_0.mul_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1))))).2,
        XCMPLX_0.mul_comm (rc (COMPLEX1.Re_isReal (cseq_apply_isComplex hs2))) (rc (COMPLEX1.Im_isReal (cseq_apply_isComplex hs1)))]

/-- Redefinition (`COMSEQ_3`): `seq * Nseq` (composition `RELAT_1.comp Nseq seq`) is a `Complex_Sequence`. -/
theorem comp_isComplexSequence {Nseq seq : TarskiSet.{u}}
    (hN : NAT_1.isSequence NUMBERS.NAT Nseq) (hs : COMSEQ_1.isComplexSequence seq) :
    COMSEQ_1.isComplexSequence (RELAT_1.comp Nseq seq) := by
  have hfun := FUNCT_1.comp_isFunction hN.1.1 hs.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp Nseq seq) = NUMBERS.NAT := by
    have hNdom : RELAT_1.dom Nseq = NUMBERS.NAT := hN.2.1 (fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ NUMBERS.zero_mem_NAT))
    have hNrng : RELAT_1.rng Nseq ⊆ RELAT_1.dom seq := by
      rw [cseq_dom hs]; intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hN.1.1.2).mp hy
      exact (ZFMISC_1.th87.mp (hN.1.2 _ ((FUNCT_1.th1 hN.1.1.2).mpr ⟨hx, rfl⟩))).2
    rw [RELAT_1.th27 hNrng, hNdom]
  have hrng : RELAT_1.rng (RELAT_1.comp Nseq seq) ⊆ NUMBERS.COMPLEX :=
    XBOOLE_1.th1 (RELAT_1.th26 (P := Nseq) (R := seq)) (COMSEQ_1.isComplexSequence_rng hs)
  exact mkIsSeq hfun hdom hrng

/-- `COMSEQ_3:22` (`Th22`): `Re (seq * Nseq) = (Re seq) * Nseq ∧ Im (seq * Nseq) = (Im seq) * Nseq`. -/
theorem th22 {Nseq seq : TarskiSet.{u}}
    (hN : NAT_1.isSequence NUMBERS.NAT Nseq) (hs : COMSEQ_1.isComplexSequence seq) :
    ReFun (RELAT_1.comp Nseq seq) = RELAT_1.comp Nseq (ReFun seq) ∧
    ImFun (RELAT_1.comp Nseq seq) = RELAT_1.comp Nseq (ImFun seq) := by
  have hNne : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
    fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ NUMBERS.zero_mem_NAT)
  have hNdom : RELAT_1.dom Nseq = NUMBERS.NAT := hN.2.1 hNne
  have hNrng : RELAT_1.rng Nseq ⊆ NUMBERS.NAT := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hN.1.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hN.1.2 _ ((FUNCT_1.th1 hN.1.1.2).mpr ⟨hx, rfl⟩))).2
  have hcomp := comp_isComplexSequence hN hs
  have hre := ReFun_isRealSequence hs; have him := ImFun_isRealSequence hs
  have hre_c := ReFun_isRealSequence hcomp; have him_c := ImFun_isRealSequence hcomp
  have hre_r : SEQ_1.isRealSequence (RELAT_1.comp Nseq (ReFun seq)) := by
    have hfun := FUNCT_1.comp_isFunction hN.1.1 hre.1.1
    have hdom : RELAT_1.dom (RELAT_1.comp Nseq (ReFun seq)) = NUMBERS.NAT := by
      rw [RELAT_1.th27 (realSeq_dom hre ▸ hNrng), hNdom]
    have hrng : RELAT_1.rng (RELAT_1.comp Nseq (ReFun seq)) ⊆ NUMBERS.REAL :=
      XBOOLE_1.th1 (RELAT_1.th26 (P := Nseq) (R := ReFun seq)) ((VALUED_0.def3 _).mp (ReFun_isRealValued hs.1.1 (cseq_isComplexValued hs)))
    exact mkIsSeq hfun hdom hrng
  have him_r : SEQ_1.isRealSequence (RELAT_1.comp Nseq (ImFun seq)) := by
    have hfun := FUNCT_1.comp_isFunction hN.1.1 him.1.1
    have hdom : RELAT_1.dom (RELAT_1.comp Nseq (ImFun seq)) = NUMBERS.NAT := by
      rw [RELAT_1.th27 (realSeq_dom him ▸ hNrng), hNdom]
    have hrng : RELAT_1.rng (RELAT_1.comp Nseq (ImFun seq)) ⊆ NUMBERS.REAL :=
      XBOOLE_1.th1 (RELAT_1.th26 (P := Nseq) (R := ImFun seq)) ((VALUED_0.def3 _).mp (ImFun_isRealValued hs.1.1 (cseq_isComplexValued hs)))
    exact mkIsSeq hfun hdom hrng
  constructor
  · refine FUNCT_1.th2 hre_c.1.1 hre_r.1.1 ((realSeq_dom hre_c).trans (realSeq_dom hre_r).symm) fun n hn => ?_
    have hn_in := realSeq_dom hre_c ▸ hn
    have hNn : FUNCT_1.apply Nseq n ∈ NUMBERS.NAT := hNrng _ ((FUNCT_1.def3 hN.1.1.2).mpr ⟨n, hNdom.symm ▸ hn_in, rfl⟩)
    rw [def5 hcomp hn_in,
        FUNCT_1.th12 hN.1.1.2 hs.1.1.2 (cseq_dom hcomp ▸ hn_in),
        FUNCT_1.th12 hN.1.1.2 hre.1.1.2 (realSeq_dom hre_r ▸ hn_in),
        def5 hs hNn]
  · refine FUNCT_1.th2 him_c.1.1 him_r.1.1 ((realSeq_dom him_c).trans (realSeq_dom him_r).symm) fun n hn => ?_
    have hn_in := realSeq_dom him_c ▸ hn
    have hNn : FUNCT_1.apply Nseq n ∈ NUMBERS.NAT := hNrng _ ((FUNCT_1.def3 hN.1.1.2).mpr ⟨n, hNdom.symm ▸ hn_in, rfl⟩)
    rw [def6 hcomp hn_in,
        FUNCT_1.th12 hN.1.1.2 hs.1.1.2 (cseq_dom hcomp ▸ hn_in),
        FUNCT_1.th12 hN.1.1.2 him.1.1.2 (realSeq_dom him_r ▸ hn_in),
        def6 hs hNn]

/-- `COMSEQ_3:23` (`Th23`): `(Re seq) ^\ k = Re (seq ^\ k) ∧ (Im seq) ^\ k = Im (seq ^\ k)`. -/
theorem th23 {seq k : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (ReFun seq) k = ReFun (NAT_1.shift seq k) ∧
    NAT_1.shift (ImFun seq) k = ImFun (NAT_1.shift seq k) := by
  have hsh := cseq_shift_isCSeq hs hk
  have hre := ReFun_isRealSequence hs; have him := ImFun_isRealSequence hs
  have hsh_re := NAT_1.shift_isSequence REAL_ne_empty hre hk
  have hsh_im := NAT_1.shift_isSequence REAL_ne_empty him hk
  have hre_sh := ReFun_isRealSequence hsh; have him_sh := ImFun_isRealSequence hsh
  constructor
  · refine FUNCT_1.th2 hsh_re.1.1 hre_sh.1.1 ((realSeq_dom hsh_re).trans (realSeq_dom hre_sh).symm) fun n hn => ?_
    have hn_in := realSeq_dom hsh_re ▸ hn; have hnN := mem_NAT_nat hn_in
    rw [NAT_1.def3 (ReFun seq) k hnN, def5 hs (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
        def5 hsh hn_in, NAT_1.def3 seq k hnN]
  · refine FUNCT_1.th2 hsh_im.1.1 him_sh.1.1 ((realSeq_dom hsh_im).trans (realSeq_dom him_sh).symm) fun n hn => ?_
    have hn_in := realSeq_dom hsh_im ▸ hn; have hnN := mem_NAT_nat hn_in
    rw [NAT_1.def3 (ImFun seq) k hnN, def6 hs (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
        def6 hsh hn_in, NAT_1.def3 seq k hnN]

-- ============================================================================
-- Redefinition & Definition 7: Partial_Sums s -> Complex_Sequence, Sum seq
-- ============================================================================

/-- Redefinition (`COMSEQ_3`): `Partial_Sums s` is a `Complex_Sequence` for a `Complex_Sequence` `s`. -/
theorem PartialSums_isComplexSequence {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    COMSEQ_1.isComplexSequence (SERIES_1.PartialSums s) := by
  obtain ⟨hps, hcv, _, _⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  exact mkIsSeq hps.1 hps.2 ((VALUED_0.def1 _).mp hcv)

/-- `COMSEQ_3:def 7` (`Def7`): `Sum seq = lim (Partial_Sums seq)` for a `Complex_Sequence`. -/
noncomputable def Sum (seq : TarskiSet.{u}) : TarskiSet.{u} :=
  COMSEQ_2.lim (SERIES_1.PartialSums seq)

-- ============================================================================
-- Theorems 24–37: PartialSums of complex sequences & geometric partial sums
-- ============================================================================

/-- `COMSEQ_3:24` (`Th24`): If `∀ n, seq.n = 0c`, then `∀ m, (Partial_Sums seq).m = 0c`. -/
theorem th24 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hz : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = ∅) :
    ∀ m, ORDINAL1.isNatural m → FUNCT_1.apply (SERIES_1.PartialSums seq) m = ∅ := by
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  intro m hm
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_1.apply (SERIES_1.PartialSums seq) k = ∅) ?_ ?_ m hm
  · rw [hps0, hz ∅ NUMBERS.zero_mem_NAT]
  · intro k hk ih
    rw [hps_step k hk, ih, hz _ (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)), add_zero_c (rc zero_isReal)]

/-- `COMSEQ_3:25` (`Th25`): If `∀ n, seq.n = 0c`, then `∀ m, (Partial_Sums |seq|).m = 0`. -/
theorem th25 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hz : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = ∅) :
    ∀ m, ORDINAL1.isNatural m → FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) m = ∅ := by
  have ha := cseq_fabs_isRealSeq hs
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet ha) (realSeq_isComplexValued ha)
  intro m hm
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) k = ∅) ?_ ?_ m hm
  · rw [hps0, cseq_fabs_apply hs NUMBERS.zero_mem_NAT, hz ∅ NUMBERS.zero_mem_NAT, COMPLEX1.th44]
  · intro k hk ih
    rw [hps_step k hk, ih, cseq_fabs_apply hs (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)),
        hz _ (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)), COMPLEX1.th44, add_zero_c (rc zero_isReal)]

/-- `COMSEQ_3:26` (`Th26`): `Partial_Sums (Re seq) = Re (Partial_Sums seq)` and
`Partial_Sums (Im seq) = Im (Partial_Sums seq)`. -/
theorem th26 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) :
    SERIES_1.PartialSums (ReFun seq) = ReFun (SERIES_1.PartialSums seq) ∧
    SERIES_1.PartialSums (ImFun seq) = ImFun (SERIES_1.PartialSums seq) := by
  have hps := PartialSums_isComplexSequence hs
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  have hre := ReFun_isRealSequence hs; have him := ImFun_isRealSequence hs
  have hre_ps := ReFun_isRealSequence hps; have him_ps := ImFun_isRealSequence hps
  constructor
  · symm
    refine SERIES_1.def1_unique (realSeq_isManySortedSet hre) (realSeq_isComplexValued hre)
      (realSeq_isManySortedSet hre_ps) ?_ ?_
    · rw [def5 hps NUMBERS.zero_mem_NAT, def5 hs NUMBERS.zero_mem_NAT, hps0]
    · intro n hn
      have hn_in := nat_mem_NAT hn; have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
      rw [def5 hps hn1_in, def5 hps hn_in, def5 hs hn1_in, hps_step n hn,
          COMPLEX1.def5 (cseq_apply_isComplex hps) (cseq_apply_isComplex hs)]
      exact (COMPLEX1.th12
        (XREAL_0.add_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hps)) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs)))
        (XREAL_0.add_isReal (COMPLEX1.Im_isReal (cseq_apply_isComplex hps)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs)))).1
  · symm
    refine SERIES_1.def1_unique (realSeq_isManySortedSet him) (realSeq_isComplexValued him)
      (realSeq_isManySortedSet him_ps) ?_ ?_
    · rw [def6 hps NUMBERS.zero_mem_NAT, def6 hs NUMBERS.zero_mem_NAT, hps0]
    · intro n hn
      have hn_in := nat_mem_NAT hn; have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
      rw [def6 hps hn1_in, def6 hps hn_in, def6 hs hn1_in, hps_step n hn,
          COMPLEX1.def5 (cseq_apply_isComplex hps) (cseq_apply_isComplex hs)]
      exact (COMPLEX1.th12
        (XREAL_0.add_isReal (COMPLEX1.Re_isReal (cseq_apply_isComplex hps)) (COMPLEX1.Re_isReal (cseq_apply_isComplex hs)))
        (XREAL_0.add_isReal (COMPLEX1.Im_isReal (cseq_apply_isComplex hps)) (COMPLEX1.Im_isReal (cseq_apply_isComplex hs)))).2

/-- `COMSEQ_3:27` (`Th27`): `Partial_Sums(seq1) + Partial_Sums(seq2) = Partial_Sums(seq1 + seq2)`. -/
theorem th27 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2) :
    VALUED_1.fadd (SERIES_1.PartialSums seq1) (SERIES_1.PartialSums seq2) =
      SERIES_1.PartialSums (VALUED_1.fadd seq1 seq2) :=
  SERIES_1.th5 COMPLEX_ne_empty MEMBERED.COMPLEX_isAddClosed MEMBERED.COMPLEX_isComplexMembered hs1 hs2

/-- `COMSEQ_3:28` (`Th28`): `Partial_Sums(seq1) - Partial_Sums(seq2) = Partial_Sums(seq1 - seq2)`. -/
theorem th28 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2) :
    VALUED_1.fsub (SERIES_1.PartialSums seq1) (SERIES_1.PartialSums seq2) =
      SERIES_1.PartialSums (VALUED_1.fsub seq1 seq2) := by
  have hps1 := PartialSums_isComplexSequence hs1; have hps2 := PartialSums_isComplexSequence hs2
  have hs12 := cseq_fsub_isCSeq hs1 hs2
  have hdiff := cseq_fsub_isCSeq hps1 hps2
  obtain ⟨_, _, hps1_0, hps1_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs1) (cseq_isComplexValued hs1)
  obtain ⟨_, _, hps2_0, hps2_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs2) (cseq_isComplexValued hs2)
  refine SERIES_1.def1_unique (cseq_isManySortedSet hs12) (cseq_isComplexValued hs12)
    (cseq_isManySortedSet hdiff) ?_ ?_
  · rw [cseq_fsub_apply hps1 hps2 NUMBERS.zero_mem_NAT, cseq_fsub_apply hs1 hs2 NUMBERS.zero_mem_NAT, hps1_0, hps2_0]
  · intro n hn
    have hn_in := nat_mem_NAT hn; have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
    rw [cseq_fsub_apply hps1 hps2 hn1_in, cseq_fsub_apply hps1 hps2 hn_in, cseq_fsub_apply hs1 hs2 hn1_in,
        hps1_step n hn, hps2_step n hn]
    have r1 := cseq_apply_isComplex (n := n) hps1
    have r2 := cseq_apply_isComplex (n := n +ᶜ FUNCT_3.one) hs1
    have r3 := cseq_apply_isComplex (n := n) hps2
    have r4 := cseq_apply_isComplex (n := n +ᶜ FUNCT_3.one) hs2
    rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex r1 r2) r3 r4,
        XCMPLX_1.th29 r1 r2 r3,
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex r1 r3) r2,
        XCMPLX_1.th29 r2 (XCMPLX_0.sub_isComplex r1 r3) r4,
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex r2 r4) (XCMPLX_0.sub_isComplex r1 r3)]

/-- `COMSEQ_3:29` (`Th29`): `Partial_Sums(z (#) seq) = z (#) Partial_Sums(seq)`. -/
theorem th29 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hs : COMSEQ_1.isComplexSequence seq) :
    SERIES_1.PartialSums (VALUED_1.smul z seq) = VALUED_1.smul z (SERIES_1.PartialSums seq) := by
  have hps := PartialSums_isComplexSequence hs
  have hzs := cseq_smul_isCSeq hz hs
  have hzps := cseq_smul_isCSeq hz hps
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  symm
  refine SERIES_1.def1_unique (cseq_isManySortedSet hzs) (cseq_isComplexValued hzs)
    (cseq_isManySortedSet hzps) ?_ ?_
  · rw [cseq_smul_apply hz hps NUMBERS.zero_mem_NAT, cseq_smul_apply hz hs NUMBERS.zero_mem_NAT, hps0]
  · intro n hn
    have hn_in := nat_mem_NAT hn; have hn1_in := nat_mem_NAT (NAT_1.add_isNatural hn one_isNatural)
    rw [cseq_smul_apply hz hps hn1_in, cseq_smul_apply hz hps hn_in, cseq_smul_apply hz hs hn1_in,
        hps_step n hn, XCMPLX_1.th8 hz (cseq_apply_isComplex hps) (cseq_apply_isComplex hs)]

/-- `COMSEQ_3:30` (`Th30`): `|.Partial_Sums(seq).k.| ≤ (Partial_Sums |.seq.|).k`. -/
theorem th30 {seq k : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hk : ORDINAL1.isNatural k) :
    COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) k) ≤ᵉ
      FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) k := by
  have hps := PartialSums_isComplexSequence hs
  have ha := cseq_fabs_isRealSeq hs
  have hpsa := SERIES_1.PartialSums_isRealSequence ha
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  obtain ⟨_, _, hpsa0, hpsa_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet ha) (realSeq_isComplexValued ha)
  refine NAT_1.sch_NatInd
    (P := fun j => COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) j) ≤ᵉ
      FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) j) ?_ ?_ k hk
  · rw [hps0, hpsa0, cseq_fabs_apply hs NUMBERS.zero_mem_NAT]; exact le_refl_r (COMPLEX1.cabs_isReal _)
  · intro j hj ih
    rw [hps_step j hj, hpsa_step j hj, cseq_fabs_apply hs (nat_mem_NAT (NAT_1.add_isNatural hj one_isNatural))]
    have htri := COMPLEX1.th56 (cseq_apply_isComplex (n := j) hps) (cseq_apply_isComplex (n := j +ᶜ FUNCT_3.one) hs)
    have hadd := XREAL_1.th7 (COMPLEX1.cabs_isReal _) (realSeq_apply_isReal hpsa)
      (COMPLEX1.cabs_isReal (FUNCT_1.apply seq (j +ᶜ FUNCT_3.one)))
      (COMPLEX1.cabs_isReal (FUNCT_1.apply seq (j +ᶜ FUNCT_3.one)))
      ih (le_refl_r (COMPLEX1.cabs_isReal (FUNCT_1.apply seq (j +ᶜ FUNCT_3.one))))
    exact le_trans_r (COMPLEX1.cabs_isReal _) (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _))
      (XREAL_0.add_isReal (realSeq_apply_isReal hpsa) (COMPLEX1.cabs_isReal _)) htri hadd

/-- `COMSEQ_3:31` (`Th31`): `|.Partial_Sums(seq).m - Partial_Sums(seq).n.| ≤ |Partial_Sums(|seq|).m - Partial_Sums(|seq|).n|`. -/
theorem th31 {seq n m : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) m -ᶜ FUNCT_1.apply (SERIES_1.PartialSums seq) n) ≤ᵉ
      COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) m -ᶜ
        FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) n) := by
  have hps := PartialSums_isComplexSequence hs
  have ha := cseq_fabs_isRealSeq hs
  have hpsa := SERIES_1.PartialSums_isRealSequence ha
  obtain ⟨_, _, _, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  obtain ⟨_, _, _, hpsa_step⟩ := SERIES_1.def1 (realSeq_isManySortedSet ha) (realSeq_isComplexValued ha)
  have hpsa_nd : VALUED_0.isNonDecreasing (SERIES_1.PartialSums (VALUED_1.fabs seq)) :=
    SERIES_1.th16 ha (fun k hk => by rw [cseq_fabs_apply hs hk]; exact COMPLEX1.th46 (cseq_apply_isComplex hs))
  have hle_case : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b → a ≤ᵉ b →
      COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) b -ᶜ FUNCT_1.apply (SERIES_1.PartialSums seq) a) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) b -ᶜ
          FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) a) := by
    intro a b haN hbN hab
    obtain ⟨k, hk, rfl⟩ := NAT_1.th10 haN hbN hab
    refine NAT_1.sch_NatInd
      (P := fun j =>
        COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) (a +ᶜ j) -ᶜ FUNCT_1.apply (SERIES_1.PartialSums seq) a) ≤ᵉ
          COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) (a +ᶜ j) -ᶜ
            FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) a)) ?_ ?_ k hk
    · rw [add_zero_c (rc (nat_isReal haN)), sub_self_c (cseq_apply_isComplex hps),
          sub_self_c (rc (realSeq_apply_isReal hpsa))]
      exact le_refl_r (COMPLEX1.cabs_isReal ∅)
    · intro j hj ih
      have hajN := NAT_1.add_isNatural haN hj
      have haj1N := NAT_1.add_isNatural hajN one_isNatural
      rw [XCMPLX_1.th1 (rc (nat_isReal haN)) (rc (nat_isReal hj)) (rc one_isReal),
          hps_step _ hajN, hpsa_step _ hajN,
          XCMPLX_1.th29 (cseq_apply_isComplex hps) (cseq_apply_isComplex hs) (cseq_apply_isComplex hps),
          XCMPLX_1.th29 (rc (realSeq_apply_isReal hpsa)) (rc (realSeq_apply_isReal ha)) (rc (realSeq_apply_isReal hpsa))]
      have htri := COMPLEX1.th56
        (XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := a +ᶜ j) hps) (cseq_apply_isComplex (n := a) hps))
        (cseq_apply_isComplex (n := (a +ᶜ j) +ᶜ FUNCT_3.one) hs)
      have hle_aj : a ≤ᵉ a +ᶜ j := by
        have h := XREAL_1.th7 (nat_isReal haN) (nat_isReal haN) zero_isReal (nat_isReal hj)
          (le_refl_r (nat_isReal haN)) (NAT_1.nat_nonneg hj)
        rwa [add_zero_c (rc (nat_isReal haN))] at h
      have hdiff_nn : (∅ : TarskiSet.{u}) ≤ᵉ
          FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) (a +ᶜ j) -ᶜ
            FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) a :=
        XREAL_1.th48 (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa)
          ((SEQM_3.th6 hpsa).mp hpsa_nd a (a +ᶜ j) (nat_mem_NAT haN) (nat_mem_NAT hajN) hle_aj)
      have ha_nn : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (VALUED_1.fabs seq) ((a +ᶜ j) +ᶜ FUNCT_3.one) := by
        rw [cseq_fabs_apply hs (nat_mem_NAT haj1N)]; exact COMPLEX1.th46 (cseq_apply_isComplex hs)
      have hsum_nn : (∅ : TarskiSet.{u}) ≤ᵉ
          (FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) (a +ᶜ j) -ᶜ
            FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) a) +ᶜ
            FUNCT_1.apply (VALUED_1.fabs seq) ((a +ᶜ j) +ᶜ FUNCT_3.one) := by
        have h := XREAL_1.th7 zero_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa))
          zero_isReal (realSeq_apply_isReal ha) hdiff_nn ha_nn
        rwa [add_zero_c (rc zero_isReal)] at h
      rw [COMPLEX1.th43 (XREAL_0.add_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa))
            (realSeq_apply_isReal ha)) hsum_nn]
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa)) hdiff_nn] at ih
      rw [cseq_fabs_apply hs (nat_mem_NAT haj1N)]
      have hadd := XREAL_1.th7 (COMPLEX1.cabs_isReal _)
        (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa))
        (COMPLEX1.cabs_isReal (FUNCT_1.apply seq ((a +ᶜ j) +ᶜ FUNCT_3.one)))
        (COMPLEX1.cabs_isReal (FUNCT_1.apply seq ((a +ᶜ j) +ᶜ FUNCT_3.one)))
        ih (le_refl_r (COMPLEX1.cabs_isReal (FUNCT_1.apply seq ((a +ᶜ j) +ᶜ FUNCT_3.one))))
      exact le_trans_r (COMPLEX1.cabs_isReal _) (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _))
        (XREAL_0.add_isReal (XREAL_0.sub_isReal (realSeq_apply_isReal hpsa) (realSeq_apply_isReal hpsa)) (COMPLEX1.cabs_isReal _))
        htri hadd
  rcases le_total_r (nat_isReal hn) (nat_isReal hm) with hnm | hmn
  · exact hle_case n m hn hm hnm
  · have h1 := hle_case m n hm hn hmn
    have hsym1 : COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) m -ᶜ FUNCT_1.apply (SERIES_1.PartialSums seq) n) =
        COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) n -ᶜ FUNCT_1.apply (SERIES_1.PartialSums seq) m) := by
      rw [← XCMPLX_1.th142 (cseq_apply_isComplex hps) (cseq_apply_isComplex hps),
          COMPLEX1.th52 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hps) (cseq_apply_isComplex hps))]
    have hsym2 : COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) m -ᶜ
          FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) n) =
        COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) n -ᶜ
          FUNCT_1.apply (SERIES_1.PartialSums (VALUED_1.fabs seq)) m) := by
      rw [← XCMPLX_1.th142 (rc (realSeq_apply_isReal hpsa)) (rc (realSeq_apply_isReal hpsa)),
          COMPLEX1.th52 (XCMPLX_0.sub_isComplex (rc (realSeq_apply_isReal hpsa)) (rc (realSeq_apply_isReal hpsa)))]
    rw [hsym1, hsym2]; exact h1

/-- `COMSEQ_3:32` (`Th32`): `Partial_Sums(Re seq) ^\ k = Re (Partial_Sums(seq) ^\ k)` and
`Partial_Sums(Im seq) ^\ k = Im (Partial_Sums(seq) ^\ k)`. -/
theorem th32 {seq k : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (SERIES_1.PartialSums (ReFun seq)) k = ReFun (NAT_1.shift (SERIES_1.PartialSums seq) k) ∧
    NAT_1.shift (SERIES_1.PartialSums (ImFun seq)) k = ImFun (NAT_1.shift (SERIES_1.PartialSums seq) k) := by
  rw [(th26 hs).1, (th26 hs).2]
  exact th23 (PartialSums_isComplexSequence hs) hk

/-- `COMSEQ_3:33` (`Th33`): If `∀ n, seq1.n = seq.0`, then
`Partial_Sums(seq ^\ 1) = (Partial_Sums(seq) ^\ 1) - seq1`. -/
theorem th33 {seq seq1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hs1 : COMSEQ_1.isComplexSequence seq1)
    (hconst : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n = FUNCT_1.apply seq (∅ : TarskiSet.{u})) :
    SERIES_1.PartialSums (NAT_1.shift seq FUNCT_3.one) =
      VALUED_1.fsub (NAT_1.shift (SERIES_1.PartialSums seq) FUNCT_3.one) seq1 := by
  have hps := PartialSums_isComplexSequence hs
  have hs_sh := cseq_shift_isCSeq hs one_isNatural
  have hps_sh := cseq_shift_isCSeq hps one_isNatural
  have hrhs := cseq_fsub_isCSeq hps_sh hs1
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs) (cseq_isComplexValued hs)
  symm
  refine SERIES_1.def1_unique (cseq_isManySortedSet hs_sh) (cseq_isComplexValued hs_sh)
    (cseq_isManySortedSet hrhs) ?_ ?_
  · rw [cseq_fsub_apply hps_sh hs1 NUMBERS.zero_mem_NAT,
        NAT_1.def3 (SERIES_1.PartialSums seq) FUNCT_3.one zero_isNatural,
        NAT_1.def3 seq FUNCT_3.one zero_isNatural, hconst ∅ NUMBERS.zero_mem_NAT,
        hps_step ∅ zero_isNatural, hps0,
        XCMPLX_0.add_comm (cseq_apply_isComplex (n := ∅) hs) (cseq_apply_isComplex (n := ∅ +ᶜ FUNCT_3.one) hs),
        ← XCMPLX_1.th26 (cseq_apply_isComplex (n := ∅ +ᶜ FUNCT_3.one) hs) (cseq_apply_isComplex (n := ∅) hs)]
  · intro n hn
    have hn_in := nat_mem_NAT hn; have hn1N := NAT_1.add_isNatural hn one_isNatural; have hn1_in := nat_mem_NAT hn1N
    rw [cseq_fsub_apply hps_sh hs1 hn1_in, cseq_fsub_apply hps_sh hs1 hn_in,
        NAT_1.def3 (SERIES_1.PartialSums seq) FUNCT_3.one hn1N,
        NAT_1.def3 (SERIES_1.PartialSums seq) FUNCT_3.one hn,
        NAT_1.def3 seq FUNCT_3.one hn1N, hconst _ hn1_in, hconst _ hn_in,
        hps_step (n +ᶜ FUNCT_3.one) hn1N,
        XCMPLX_1.th29 (cseq_apply_isComplex (n := n +ᶜ FUNCT_3.one) hps)
          (cseq_apply_isComplex (n := (n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) hs)
          (cseq_apply_isComplex (n := ∅) hs)]

/-- `COMSEQ_3:34` (`Th34`) & Registration: `Partial_Sums |.seq.|` is non-decreasing. -/
theorem th34 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) :
    VALUED_0.isNonDecreasing (SERIES_1.PartialSums (VALUED_1.fabs seq)) :=
  SERIES_1.th16 (cseq_fabs_isRealSeq hs) (fun n hn => by
    rw [cseq_fabs_apply hs hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs))

/-- `COMSEQ_3:35` (`Th35`): If `∀ n ≤ m, seq1.n = seq2.n`, then
`Partial_Sums(seq1).m = Partial_Sums(seq2).m`. -/
theorem th35 {seq1 seq2 m : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (hm : ORDINAL1.isNatural m)
    (heq : ∀ n, n ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply seq1 n = FUNCT_1.apply seq2 n) :
    FUNCT_1.apply (SERIES_1.PartialSums seq1) m = FUNCT_1.apply (SERIES_1.PartialSums seq2) m := by
  obtain ⟨_, _, hps1_0, hps1_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs1) (cseq_isComplexValued hs1)
  obtain ⟨_, _, hps2_0, hps2_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hs2) (cseq_isComplexValued hs2)
  have hall : ∀ k, ORDINAL1.isNatural k → k ≤ᵉ m →
      FUNCT_1.apply (SERIES_1.PartialSums seq1) k = FUNCT_1.apply (SERIES_1.PartialSums seq2) k := by
    intro k hk
    refine NAT_1.sch_NatInd
      (P := fun j => j ≤ᵉ m → FUNCT_1.apply (SERIES_1.PartialSums seq1) j = FUNCT_1.apply (SERIES_1.PartialSums seq2) j)
      ?_ ?_ k hk
    · intro h0m; rw [hps1_0, hps2_0]; exact heq ∅ NUMBERS.zero_mem_NAT h0m
    · intro j hj ih hj1m
      have hjm : j ≤ᵉ m := le_trans_r (nat_isReal hj) (nat_isReal (NAT_1.add_isNatural hj one_isNatural)) (nat_isReal hm)
        (XREAL_1.th29 one_isReal (nat_isReal hj) zero_lt_one).1 hj1m
      rw [hps1_step j hj, hps2_step j hj, ih hjm, heq _ (nat_mem_NAT (NAT_1.add_isNatural hj one_isNatural)) hj1m]
  exact hall m hm (le_refl_r (nat_isReal hm))

/-- `COMSEQ_3:36` (`Th36`): If `1r ≠ z`, then
`Partial_Sums(z GeoSeq).n = (1r - z #N (n+1)) / (1r - z)`. -/
theorem th36 {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hz1 : COMPLEX1.one_r ≠ z) :
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (SERIES_1.PartialSums (GeoSeq z)) n =
        (COMPLEX1.one_r -ᶜ NEWTON.pow z (n +ᶜ FUNCT_3.one)) /ᶜ (COMPLEX1.one_r -ᶜ z) := by
  obtain ⟨hg, hg0, hg_step⟩ := def1 hz
  obtain ⟨_, _, hps0, hps_step⟩ := SERIES_1.def1 (cseq_isManySortedSet hg) (cseq_isComplexValued hg)
  have h1zC : XCMPLX_0.isComplex (COMPLEX1.one_r -ᶜ z) := XCMPLX_0.sub_isComplex (rc one_isReal) hz
  have h1z_ne : COMPLEX1.one_r -ᶜ z ≠ ∅ := fun h => hz1 (XCMPLX_1.th15 (rc one_isReal) hz h)
  intro n hn
  refine NAT_1.sch_NatInd
    (P := fun k => FUNCT_1.apply (SERIES_1.PartialSums (GeoSeq z)) k =
      (COMPLEX1.one_r -ᶜ NEWTON.pow z (k +ᶜ FUNCT_3.one)) /ᶜ (COMPLEX1.one_r -ᶜ z)) ?_ ?_ n hn
  · rw [hps0, hg0, zero_add_c (rc one_isReal), NEWTON.th5 hz, XCMPLX_1.th60 h1zC h1z_ne, one_r_eq_one]
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    rw [hps_step k hk, ih, ← def2 hz hk1]
    have hpC : XCMPLX_0.isComplex (NEWTON.pow z (k +ᶜ FUNCT_3.one)) := by
      rw [def2 hz hk1]; exact cseq_apply_isComplex hg
    have hcomb : (COMPLEX1.one_r -ᶜ NEWTON.pow z (k +ᶜ FUNCT_3.one)) /ᶜ (COMPLEX1.one_r -ᶜ z) +ᶜ
          NEWTON.pow z (k +ᶜ FUNCT_3.one) =
        ((COMPLEX1.one_r -ᶜ NEWTON.pow z (k +ᶜ FUNCT_3.one)) +ᶜ
          NEWTON.pow z (k +ᶜ FUNCT_3.one) *ᶜ (COMPLEX1.one_r -ᶜ z)) /ᶜ (COMPLEX1.one_r -ᶜ z) := by
      rw [one_r_eq_one,
          ← XCMPLX_1.th62 (XCMPLX_0.sub_isComplex (rc one_isReal) hpC) (XCMPLX_0.mul_isComplex hpC (one_r_eq_one ▸ h1zC)) (one_r_eq_one ▸ h1zC),
          ← XCMPLX_1.th89 hpC (one_r_eq_one ▸ h1zC) (one_r_eq_one ▸ h1z_ne)]
    rw [hcomb]; congr 1
    rw [one_r_eq_one, XCMPLX_1.th40 hpC (rc one_isReal) hz, mul_one_c hpC,
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex (rc one_isReal) hpC) (XCMPLX_0.sub_isComplex hpC (XCMPLX_0.mul_isComplex hpC hz)),
        ← XCMPLX_1.th29 hpC (XCMPLX_0.sub_isComplex (rc one_isReal) hpC) (XCMPLX_0.mul_isComplex hpC hz),
        XCMPLX_0.add_comm hpC (XCMPLX_0.sub_isComplex (rc one_isReal) hpC),
        ← XCMPLX_1.th27 (rc one_isReal) hpC, NEWTON.th6 hz hk1]

private theorem cgeo_eq_smul {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hs : COMSEQ_1.isComplexSequence seq)
    (hrec : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply seq (n +ᶜ FUNCT_3.one) = z *ᶜ FUNCT_1.apply seq n) :
    seq = VALUED_1.smul (FUNCT_1.apply seq (∅ : TarskiSet.{u})) (GeoSeq z) := by
  obtain ⟨hg, hg0, hg_step⟩ := def1 hz
  have hs0C := cseq_apply_isComplex (n := ∅) hs
  have hrhs := cseq_smul_isCSeq hs0C hg
  refine FUNCT_1.th2 hs.1.1 hrhs.1.1 ((cseq_dom hs).trans (cseq_dom hrhs).symm) fun n hn => ?_
  have hnN := mem_NAT_nat (cseq_dom hs ▸ hn)
  refine NAT_1.sch_NatInd
    (P := fun k => FUNCT_1.apply seq k = FUNCT_1.apply (VALUED_1.smul (FUNCT_1.apply seq ∅) (GeoSeq z)) k) ?_ ?_ n hnN
  · rw [cseq_smul_apply hs0C hg NUMBERS.zero_mem_NAT, hg0, one_r_eq_one, mul_one_c hs0C]
  · intro k hk ih
    have hk_in := nat_mem_NAT hk; have hk1_in := nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)
    rw [hrec k hk, ih, cseq_smul_apply hs0C hg hk_in, cseq_smul_apply hs0C hg hk1_in, hg_step k hk,
        XCMPLX_0.mul_comm hz (XCMPLX_0.mul_isComplex hs0C (cseq_apply_isComplex hg)),
        ← XCMPLX_1.th4 hs0C (cseq_apply_isComplex hg) hz]

/-- `COMSEQ_3:37` (`Th37`): If `z ≠ 1r` and `∀ n, seq.(n+1) = z * seq.n`, then
`Partial_Sums(seq).n = seq.0 * ((1r - z #N (n+1)) / (1r - z))`. -/
theorem th37 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hz1 : z ≠ COMPLEX1.one_r)
    (hs : COMSEQ_1.isComplexSequence seq)
    (hrec : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply seq (n +ᶜ FUNCT_3.one) = z *ᶜ FUNCT_1.apply seq n) :
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (SERIES_1.PartialSums seq) n =
        FUNCT_1.apply seq (∅ : TarskiSet.{u}) *ᶜ ((COMPLEX1.one_r -ᶜ NEWTON.pow z (n +ᶜ FUNCT_3.one)) /ᶜ (COMPLEX1.one_r -ᶜ z)) := by
  obtain ⟨hg, _, _⟩ := def1 hz
  have hs0C := cseq_apply_isComplex (n := ∅) hs
  have hps_eq : SERIES_1.PartialSums seq = VALUED_1.smul (FUNCT_1.apply seq ∅) (SERIES_1.PartialSums (GeoSeq z)) :=
    (congrArg SERIES_1.PartialSums (cgeo_eq_smul hz hs hrec)).trans (th29 hs0C hg)
  intro n hn
  rw [hps_eq, cseq_smul_apply hs0C (PartialSums_isComplexSequence hg) (nat_mem_NAT hn), th36 hz (Ne.symm hz1) n hn]


-- ============================================================================
-- Theorems 38–50: Complex convergence via Re/Im, z^n -> 0, Cauchy, Bolzano-Weierstrass
-- ============================================================================

/-- `COMSEQ_3:38` (`Th38`): If `Re(c.n) = a.n` and `Im(c.n) = b.n`, then
`a is convergent ∧ b is convergent ↔ c is convergent`. -/
theorem th38 {a b c : TarskiSet.{u}}
    (ha : SEQ_1.isRealSequence a) (hb : SEQ_1.isRealSequence b) (hc : COMSEQ_1.isComplexSequence c)
    (hre_im : ∀ n, n ∈ NUMBERS.NAT →
      COMPLEX1.Re (FUNCT_1.apply c n) = FUNCT_1.apply a n ∧
      COMPLEX1.Im (FUNCT_1.apply c n) = FUNCT_1.apply b n) :
    (COMSEQ_2.isConvergent a ∧ COMSEQ_2.isConvergent b) ↔ COMSEQ_2.isConvergent c := by
  constructor
  · rintro ⟨hca, hcb⟩
    obtain ⟨ga, hga, hfa⟩ := (SEQ_2.def6 ha).mp hca
    obtain ⟨gb, hgb, hfb⟩ := (SEQ_2.def6 hb).mp hcb
    let g : TarskiSet.{u} := ga +ᶜ gb *ᶜ XCMPLX_0.i
    have hgC : XCMPLX_0.isComplex g :=
      XCMPLX_0.add_isComplex (rc hga) (XCMPLX_0.mul_isComplex (rc hgb) XCMPLX_0.i_isComplex)
    refine ⟨g, (XCMPLX_0.def2 g).mp hgC, fun p hp hp0 => ?_⟩
    have hp2R : XREAL_0.isReal (p /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hp two_isReal
    have hp20 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ XCMPLX_1.two := XREAL_1.th215 hp hp0
    obtain ⟨n1, hn1, h1⟩ := hfa (p /ᶜ XCMPLX_1.two) hp2R hp20
    obtain ⟨n2, hn2, h2⟩ := hfb (p /ᶜ XCMPLX_1.two) hp2R hp20
    have hstep : ∀ m, m ∈ NUMBERS.NAT → n1 ≤ᵉ m → n2 ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply c m -ᶜ g) <ᵉ p := by
      intro m hm h1m h2m
      have hdiffC := XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := m) hc) hgC
      have htri := th12 hdiffC
      rw [(COMPLEX1.th19 (cseq_apply_isComplex hc) hgC).1, (COMPLEX1.th19 (cseq_apply_isComplex hc) hgC).2,
          (hre_im m hm).1, (hre_im m hm).2, (COMPLEX1.th12 hga hgb).1, (COMPLEX1.th12 hga hgb).2] at htri
      have hsum_lt := XREAL_1.th8 (COMPLEX1.cabs_isReal _) hp2R (COMPLEX1.cabs_isReal _) hp2R
        (h1 m hm h1m) (h2 m hm h2m).1
      have hhalf : p /ᶜ XCMPLX_1.two +ᶜ p /ᶜ XCMPLX_1.two = p := by
        rw [XCMPLX_1.th62 (rc hp) (rc hp) (rc two_isReal)]
        have hpp : p +ᶜ p = p *ᶜ XCMPLX_1.two := by
          rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hp) (rc one_isReal) (rc one_isReal), mul_one_c (rc hp)]
        rw [hpp, ← XCMPLX_1.th89 (rc hp) (rc two_isReal) (Ne.symm zero_lt_two.2)]
      rw [hhalf] at hsum_lt
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _)
        (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)) hp htri hsum_lt
    rcases le_total_r (mem_NAT_isReal hn1) (mem_NAT_isReal hn2) with h12 | h21
    · exact ⟨n2, hn2, fun m hm hle => hstep m hm (le_trans_r (mem_NAT_isReal hn1) (mem_NAT_isReal hn2) (mem_NAT_isReal hm) h12 hle) hle⟩
    · exact ⟨n1, hn1, fun m hm hle => hstep m hm hle (le_trans_r (mem_NAT_isReal hn2) (mem_NAT_isReal hn1) (mem_NAT_isReal hm) h21 hle)⟩
  · intro hcc
    obtain ⟨g, hg_mem, hfc⟩ := hcc
    have hgC : XCMPLX_0.isComplex g := (XCMPLX_0.def2 g).mpr hg_mem
    constructor
    · refine (SEQ_2.def6 ha).mpr ⟨COMPLEX1.Re g, COMPLEX1.Re_isReal hgC, fun p hp hp0 => ?_⟩
      obtain ⟨n, hn, hnm⟩ := hfc p hp hp0
      refine ⟨n, hn, fun m hm hle => ?_⟩
      have h1 := (th13 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := m) hc) hgC)).1
      rw [(COMPLEX1.th19 (cseq_apply_isComplex hc) hgC).1, (hre_im m hm).1] at h1
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hp h1 (hnm m hm hle)
    · refine (SEQ_2.def6 hb).mpr ⟨COMPLEX1.Im g, COMPLEX1.Im_isReal hgC, fun p hp hp0 => ?_⟩
      obtain ⟨n, hn, hnm⟩ := hfc p hp hp0
      refine ⟨n, hn, fun m hm hle => ?_⟩
      have h1 := (th13 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := m) hc) hgC)).2
      rw [(COMPLEX1.th19 (cseq_apply_isComplex hc) hgC).2, (hre_im m hm).2] at h1
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hp h1 (hnm m hm hle)

/-- `COMSEQ_3:39` (`Th39`): If `a, b` are convergent real sequences with `Re(c.n) = a.n`, `Im(c.n) = b.n`,
then `c` is convergent and `lim c = lim a + (lim b) * i`. -/
theorem th39 {a b c : TarskiSet.{u}}
    (ha : SEQ_1.isRealSequence a) (hb : SEQ_1.isRealSequence b) (hc : COMSEQ_1.isComplexSequence c)
    (hca : COMSEQ_2.isConvergent a) (hcb : COMSEQ_2.isConvergent b)
    (hre_im : ∀ n, n ∈ NUMBERS.NAT →
      COMPLEX1.Re (FUNCT_1.apply c n) = FUNCT_1.apply a n ∧
      COMPLEX1.Im (FUNCT_1.apply c n) = FUNCT_1.apply b n) :
    COMSEQ_2.isConvergent c ∧ COMSEQ_2.lim c = SEQ_2.lim a +ᶜ SEQ_2.lim b *ᶜ XCMPLX_0.i := by
  have hcc : COMSEQ_2.isConvergent c := (th38 ha hb hc hre_im).mp ⟨hca, hcb⟩
  have hga := SEQ_2.lim_isReal ha hca; have hgb := SEQ_2.lim_isReal hb hcb
  let g : TarskiSet.{u} := SEQ_2.lim a +ᶜ SEQ_2.lim b *ᶜ XCMPLX_0.i
  have hgC : XCMPLX_0.isComplex g :=
    XCMPLX_0.add_isComplex (rc hga) (XCMPLX_0.mul_isComplex (rc hgb) XCMPLX_0.i_isComplex)
  refine ⟨hcc, ((COMSEQ_2.def6 hc hcc ((XCMPLX_0.def2 g).mp hgC)).mpr fun p hp hp0 => ?_).symm⟩
  have hp2R : XREAL_0.isReal (p /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hp two_isReal
  have hp20 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ XCMPLX_1.two := XREAL_1.th215 hp hp0
  obtain ⟨n1, hn1, h1⟩ := ((SEQ_2.def7 ha hca hga).mp rfl) (p /ᶜ XCMPLX_1.two) hp2R hp20
  obtain ⟨n2, hn2, h2⟩ := ((SEQ_2.def7 hb hcb hgb).mp rfl) (p /ᶜ XCMPLX_1.two) hp2R hp20
  have hstep : ∀ m, m ∈ NUMBERS.NAT → n1 ≤ᵉ m → n2 ≤ᵉ m →
      COMPLEX1.cabs (FUNCT_1.apply c m -ᶜ g) <ᵉ p := by
    intro m hm h1m h2m
    have htri := th12 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := m) hc) hgC)
    rw [(COMPLEX1.th19 (cseq_apply_isComplex hc) hgC).1, (COMPLEX1.th19 (cseq_apply_isComplex hc) hgC).2,
        (hre_im m hm).1, (hre_im m hm).2, (COMPLEX1.th12 hga hgb).1, (COMPLEX1.th12 hga hgb).2] at htri
    have hsum_lt := XREAL_1.th8 (COMPLEX1.cabs_isReal _) hp2R (COMPLEX1.cabs_isReal _) hp2R
      (h1 m hm h1m) (h2 m hm h2m).1
    have hhalf : p /ᶜ XCMPLX_1.two +ᶜ p /ᶜ XCMPLX_1.two = p := by
      rw [XCMPLX_1.th62 (rc hp) (rc hp) (rc two_isReal)]
      have hpp : p +ᶜ p = p *ᶜ XCMPLX_1.two := by
        rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hp) (rc one_isReal) (rc one_isReal), mul_one_c (rc hp)]
      rw [hpp, ← XCMPLX_1.th89 (rc hp) (rc two_isReal) (Ne.symm zero_lt_two.2)]
    rw [hhalf] at hsum_lt
    exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _)
      (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)) hp htri hsum_lt
  rcases le_total_r (mem_NAT_isReal hn1) (mem_NAT_isReal hn2) with h12 | h21
  · exact ⟨n2, hn2, fun m hm hle => hstep m hm (le_trans_r (mem_NAT_isReal hn1) (mem_NAT_isReal hn2) (mem_NAT_isReal hm) h12 hle) hle⟩
  · exact ⟨n1, hn1, fun m hm hle => hstep m hm hle (le_trans_r (mem_NAT_isReal hn2) (mem_NAT_isReal hn1) (mem_NAT_isReal hm) h21 hle)⟩

/-- `COMSEQ_3:40` (`Th40`): Converse of `th39`: if `c` is convergent with `Re(c.n) = a.n`, `Im(c.n) = b.n`,
then `a, b` are convergent with `lim a = Re (lim c)` and `lim b = Im (lim c)`. -/
theorem th40 {a b c : TarskiSet.{u}}
    (ha : SEQ_1.isRealSequence a) (hb : SEQ_1.isRealSequence b) (hc : COMSEQ_1.isComplexSequence c)
    (hcc : COMSEQ_2.isConvergent c)
    (hre_im : ∀ n, n ∈ NUMBERS.NAT →
      COMPLEX1.Re (FUNCT_1.apply c n) = FUNCT_1.apply a n ∧
      COMPLEX1.Im (FUNCT_1.apply c n) = FUNCT_1.apply b n) :
    COMSEQ_2.isConvergent a ∧ COMSEQ_2.isConvergent b ∧
    SEQ_2.lim a = COMPLEX1.Re (COMSEQ_2.lim c) ∧ SEQ_2.lim b = COMPLEX1.Im (COMSEQ_2.lim c) := by
  have ⟨hca, hcb⟩ := (th38 ha hb hc hre_im).mpr hcc
  have hlim_eq := (th39 ha hb hc hca hcb hre_im).2
  have h12 := COMPLEX1.th12 (SEQ_2.lim_isReal ha hca) (SEQ_2.lim_isReal hb hcb)
  exact ⟨hca, hcb, by rw [hlim_eq, h12.1], by rw [hlim_eq, h12.2]⟩

/-- `COMSEQ_3:41` (`Th41`): For a convergent complex sequence `c`, `Re c` and `Im c` are convergent
with `lim (Re c) = Re (lim c)` and `lim (Im c) = Im (lim c)`. -/
theorem th41 {c : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) (hcc : COMSEQ_2.isConvergent c) :
    COMSEQ_2.isConvergent (ReFun c) ∧ COMSEQ_2.isConvergent (ImFun c) ∧
    SEQ_2.lim (ReFun c) = COMPLEX1.Re (COMSEQ_2.lim c) ∧ SEQ_2.lim (ImFun c) = COMPLEX1.Im (COMSEQ_2.lim c) :=
  th40 (ReFun_isRealSequence hc) (ImFun_isRealSequence hc) hc hcc
    (fun _ hn => ⟨(def5 hc hn).symm, (def6 hc hn).symm⟩)

/-- Registration (`COMSEQ_3`): `Re c` and `Im c` are convergent for convergent `c`. -/
theorem ReFun_isConvergent {c : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) (hcc : COMSEQ_2.isConvergent c) :
    COMSEQ_2.isConvergent (ReFun c) := (th41 hc hcc).1

theorem ImFun_isConvergent {c : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c) (hcc : COMSEQ_2.isConvergent c) :
    COMSEQ_2.isConvergent (ImFun c) := (th41 hc hcc).2.1

/-- `COMSEQ_3:42` (`Th42`): If `Re c` and `Im c` are convergent, then `c` is convergent
with `Re (lim c) = lim (Re c)` and `Im (lim c) = lim (Im c)`. -/
theorem th42 {c : TarskiSet.{u}} (hc : COMSEQ_1.isComplexSequence c)
    (hre : COMSEQ_2.isConvergent (ReFun c)) (him : COMSEQ_2.isConvergent (ImFun c)) :
    COMSEQ_2.isConvergent c ∧
    COMPLEX1.Re (COMSEQ_2.lim c) = SEQ_2.lim (ReFun c) ∧ COMPLEX1.Im (COMSEQ_2.lim c) = SEQ_2.lim (ImFun c) := by
  have hcc := (th38 (ReFun_isRealSequence hc) (ImFun_isRealSequence hc) hc
    (fun n hn => ⟨(def5 hc hn).symm, (def6 hc hn).symm⟩)).mp ⟨hre, him⟩
  have h41 := th41 hc hcc
  exact ⟨hcc, h41.2.2.1.symm, h41.2.2.2.symm⟩

/-- `COMSEQ_3:43` (`Th43`): If `0 < |z| < 1`, `seq.0 = z`, `seq.(n+1) = seq.n * z`,
then `seq` converges to `0c`. -/
theorem th43 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hs : COMSEQ_1.isComplexSequence seq)
    (hz0 : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs z) (hz1 : COMPLEX1.cabs z <ᵉ FUNCT_3.one)
    (h0 : FUNCT_1.apply seq (∅ : TarskiSet.{u}) = z)
    (hstep : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply seq (n +ᶜ FUNCT_3.one) = FUNCT_1.apply seq n *ᶜ z) :
    COMSEQ_2.isConvergent seq ∧ COMSEQ_2.lim seq = ∅ := by
  have hpow : ∀ k, ORDINAL1.isNatural k →
      COMPLEX1.cabs (FUNCT_1.apply seq k) = POWER.toPower (COMPLEX1.cabs z) (k +ᶜ FUNCT_3.one) := by
    intro k hk
    refine NAT_1.sch_NatInd (P := fun m => COMPLEX1.cabs (FUNCT_1.apply seq m) = POWER.toPower (COMPLEX1.cabs z) (m +ᶜ FUNCT_3.one)) ?_ ?_ k hk
    · rw [h0, zero_add_c (rc one_isReal), POWER.th25 (COMPLEX1.cabs_isReal z)]
    · intro k hk ih
      have hk1 := NAT_1.add_isNatural hk one_isNatural
      rw [hstep k hk, COMPLEX1.th65 (cseq_apply_isComplex hs) hz, ih,
          POWER.th27 (COMPLEX1.cabs_isReal z) (nat_isReal hk1) one_isReal hz0,
          POWER.th25 (COMPLEX1.cabs_isReal z)]
  obtain ⟨rseq, hrseq, hrseq_app⟩ := SEQ_1.sch_ExRealSeq
    (fun n => POWER.toPower (COMPLEX1.cabs z) (n +ᶜ FUNCT_3.one))
    (fun _ _ => POWER.toPower_isReal (COMPLEX1.cabs_isReal z))
  have ⟨hrc, hrlim⟩ := SERIES_1.th1 (COMPLEX1.cabs_isReal z) hrseq hz0 hz1 hrseq_app
  have hlim : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ (∅ : TarskiSet.{u})) <ᵉ p := by
    intro p hp hp0
    obtain ⟨n, hn, hnm⟩ := ((SEQ_2.def7 hrseq hrc zero_isReal).mp hrlim.symm) p hp hp0
    refine ⟨n, hn, fun m hm hle => ?_⟩
    have h1 := hnm m hm hle
    rw [sub_zero_c (rc (realSeq_apply_isReal hrseq)), hrseq_app m hm,
        COMPLEX1.th43 (POWER.toPower_isReal (COMPLEX1.cabs_isReal z))
          (POWER.th34 (COMPLEX1.cabs_isReal z) (nat_isReal (NAT_1.add_isNatural (mem_NAT_nat hm) one_isNatural)) hz0).1] at h1
    rw [sub_zero_c (cseq_apply_isComplex hs), hpow m (mem_NAT_nat hm)]
    exact h1
  have hconv : COMSEQ_2.isConvergent seq := ⟨∅, (XCMPLX_0.def2 _).mp (rc zero_isReal), hlim⟩
  exact ⟨hconv, ((COMSEQ_2.def6 hs hconv ((XCMPLX_0.def2 _).mp (rc zero_isReal))).mpr hlim).symm⟩

/-- `COMSEQ_3:44` (`Th44`): If `|z| < 1` and `seq.n = z #N (n+1)`, then `seq` converges to `0c`. -/
theorem th44 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hs : COMSEQ_1.isComplexSequence seq)
    (hz1 : COMPLEX1.cabs z <ᵉ FUNCT_3.one)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = NEWTON.pow z (n +ᶜ FUNCT_3.one)) :
    COMSEQ_2.isConvergent seq ∧ COMSEQ_2.lim seq = ∅ := by
  by_cases hz0 : z = ∅
  · have hlim : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ (∅ : TarskiSet.{u})) <ᵉ p := fun p _ hp0 =>
      ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
        have hm1N := NAT_1.add_isNatural (mem_NAT_nat hm) one_isNatural
        have hm1_ge1 : FUNCT_3.one ≤ᵉ m +ᶜ FUNCT_3.one := by
          have h := XREAL_1.th7 zero_isReal (mem_NAT_isReal hm) one_isReal one_isReal (NAT_1.nat_nonneg (mem_NAT_nat hm)) (le_refl_r one_isReal)
          rwa [zero_add_c (rc one_isReal)] at h
        rw [happ m hm, hz0, NEWTON.th11 hm1N hm1_ge1, sub_self_c (rc zero_isReal), COMPLEX1.th44]; exact hp0⟩
    have hc : COMSEQ_2.isConvergent seq := ⟨∅, (XCMPLX_0.def2 _).mp (rc zero_isReal), hlim⟩
    exact ⟨hc, ((COMSEQ_2.def6 hs hc ((XCMPLX_0.def2 _).mp (rc zero_isReal))).mpr hlim).symm⟩
  · refine th43 hz hs ((COMPLEX1.th47 hz).mp hz0) hz1 ?_ ?_
    · rw [happ ∅ NUMBERS.zero_mem_NAT, zero_add_c (rc one_isReal), NEWTON.th5 hz]
    · intro n hn
      have hn1N := NAT_1.add_isNatural hn one_isNatural
      rw [happ _ (nat_mem_NAT hn1N), happ _ (nat_mem_NAT hn), NEWTON.th6 hz hn1N]

/-- `COMSEQ_3:45` (`Th45`): If `r > 0` and eventually `|seq.n| ≥ r`, then `|seq|` does not converge to `0`. -/
theorem th45 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r)
    (hs : COMSEQ_1.isComplexSequence seq)
    (hev : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → r ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply seq n)) :
    ¬ COMSEQ_2.isConvergent (VALUED_1.fabs seq) ∨ SEQ_2.lim (VALUED_1.fabs seq) ≠ ∅ := by
  have ha := cseq_fabs_isRealSeq hs
  refine SERIES_1.th38 hr hr0 ha ?_
  obtain ⟨m, hm, hge⟩ := hev
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [cseq_fabs_apply hs hn, COMPLEX1.th43 (COMPLEX1.cabs_isReal _) (COMPLEX1.th46 (cseq_apply_isComplex hs))]
  exact hge n hn hmn

/-- `COMSEQ_3:46` (`Th46`): Cauchy criterion for complex sequences. -/
theorem th46 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) :
    COMSEQ_2.isConvergent seq ↔
      ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n) <ᵉ p := by
  constructor
  · intro hc p hp hp0
    obtain ⟨g, hg_mem, hconv⟩ := hc
    have hgC : XCMPLX_0.isComplex g := (XCMPLX_0.def2 g).mpr hg_mem
    have hp2R : XREAL_0.isReal (p /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hp two_isReal
    obtain ⟨n, hn, hnm⟩ := hconv (p /ᶜ XCMPLX_1.two) hp2R (XREAL_1.th215 hp hp0)
    refine ⟨n, hn, fun m hm hle => ?_⟩
    have h1 := hnm m hm hle
    have h2 := hnm n hn (le_refl_r (mem_NAT_isReal hn))
    have hsym : COMPLEX1.cabs (g -ᶜ FUNCT_1.apply seq n) = COMPLEX1.cabs (FUNCT_1.apply seq n -ᶜ g) := by
      rw [← XCMPLX_1.th142 (cseq_apply_isComplex hs) hgC,
          COMPLEX1.th52 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hs) hgC)]
    have hsplit : FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n =
        (FUNCT_1.apply seq m -ᶜ g) +ᶜ (g -ᶜ FUNCT_1.apply seq n) := by
      have rm := cseq_apply_isComplex (n := m) hs; have rn := cseq_apply_isComplex (n := n) hs
      rw [XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex rm hgC) (XCMPLX_0.sub_isComplex hgC rn),
          ← XCMPLX_1.th29 hgC (XCMPLX_0.sub_isComplex rm hgC) rn,
          XCMPLX_0.add_comm hgC (XCMPLX_0.sub_isComplex rm hgC), ← XCMPLX_1.th27 rm hgC]
    have htri : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g) +ᶜ COMPLEX1.cabs (g -ᶜ FUNCT_1.apply seq n) := by
      rw [hsplit]
      exact COMPLEX1.th56 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hs) hgC)
        (XCMPLX_0.sub_isComplex hgC (cseq_apply_isComplex hs))
    have hsum_lt := XREAL_1.th8 (COMPLEX1.cabs_isReal _) hp2R (COMPLEX1.cabs_isReal _) hp2R h1 (hsym.symm ▸ h2).1
    have hhalf : p /ᶜ XCMPLX_1.two +ᶜ p /ᶜ XCMPLX_1.two = p := by
      rw [XCMPLX_1.th62 (rc hp) (rc hp) (rc two_isReal)]
      have hpp : p +ᶜ p = p *ᶜ XCMPLX_1.two := by
        rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hp) (rc one_isReal) (rc one_isReal), mul_one_c (rc hp)]
      rw [hpp, ← XCMPLX_1.th89 (rc hp) (rc two_isReal) (Ne.symm zero_lt_two.2)]
    rw [hhalf] at hsum_lt
    exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _)
      (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)) hp htri hsum_lt
  · intro hcauchy
    have hre_c : COMSEQ_2.isConvergent (ReFun seq) := by
      refine (SEQ_4.th41 (ReFun_isRealSequence hs)).mpr fun p hp hp0 => ?_
      obtain ⟨n, hn, hnm⟩ := hcauchy p hp hp0
      refine ⟨n, hn, fun m hm hle => ?_⟩
      have h1 := (th13 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := m) hs) (cseq_apply_isComplex (n := n) hs))).1
      rw [(COMPLEX1.th19 (cseq_apply_isComplex hs) (cseq_apply_isComplex hs)).1, ← def5 hs hm, ← def5 hs hn] at h1
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hp h1 (hnm m hm hle)
    have him_c : COMSEQ_2.isConvergent (ImFun seq) := by
      refine (SEQ_4.th41 (ImFun_isRealSequence hs)).mpr fun p hp hp0 => ?_
      obtain ⟨n, hn, hnm⟩ := hcauchy p hp hp0
      refine ⟨n, hn, fun m hm hle => ?_⟩
      have h1 := (th13 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex (n := m) hs) (cseq_apply_isComplex (n := n) hs))).2
      rw [(COMPLEX1.th19 (cseq_apply_isComplex hs) (cseq_apply_isComplex hs)).2, ← def6 hs hm, ← def6 hs hn] at h1
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hp h1 (hnm m hm hle)
    exact (th42 hs hre_c him_c).1

/-- `COMSEQ_3:47` (`Th47`): Two-index Cauchy property for convergent complex sequences. -/
theorem th47 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hc : COMSEQ_2.isConvergent seq) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m l, m ∈ NUMBERS.NAT → l ∈ NUMBERS.NAT → n ≤ᵉ m → n ≤ᵉ l →
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq l) <ᵉ p := by
  intro p hp hp0
  have hp2R : XREAL_0.isReal (p /ᶜ XCMPLX_1.two) := XREAL_0.div_isReal hp two_isReal
  obtain ⟨n, hn, hnm⟩ := (th46 hs).mp hc (p /ᶜ XCMPLX_1.two) hp2R (XREAL_1.th215 hp hp0)
  refine ⟨n, hn, fun m l hm hl hnm_le hnl_le => ?_⟩
  have h1 := hnm m hm hnm_le; have h2 := hnm l hl hnl_le
  have hsym : COMPLEX1.cabs (FUNCT_1.apply seq n -ᶜ FUNCT_1.apply seq l) =
      COMPLEX1.cabs (FUNCT_1.apply seq l -ᶜ FUNCT_1.apply seq n) := by
    rw [← XCMPLX_1.th142 (cseq_apply_isComplex hs) (cseq_apply_isComplex hs),
        COMPLEX1.th52 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hs) (cseq_apply_isComplex hs))]
  have hsplit : FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq l =
      (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n) +ᶜ (FUNCT_1.apply seq n -ᶜ FUNCT_1.apply seq l) := by
    have rm := cseq_apply_isComplex (n := m) hs; have rn := cseq_apply_isComplex (n := n) hs; have rl := cseq_apply_isComplex (n := l) hs
    rw [XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex rm rn) (XCMPLX_0.sub_isComplex rn rl),
        ← XCMPLX_1.th29 rn (XCMPLX_0.sub_isComplex rm rn) rl,
        XCMPLX_0.add_comm rn (XCMPLX_0.sub_isComplex rm rn), ← XCMPLX_1.th27 rm rn]
  have htri : COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq l) ≤ᵉ
      COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ FUNCT_1.apply seq n) +ᶜ
        COMPLEX1.cabs (FUNCT_1.apply seq n -ᶜ FUNCT_1.apply seq l) := by
    rw [hsplit]
    exact COMPLEX1.th56 (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hs) (cseq_apply_isComplex hs))
      (XCMPLX_0.sub_isComplex (cseq_apply_isComplex hs) (cseq_apply_isComplex hs))
  have hsum_lt := XREAL_1.th8 (COMPLEX1.cabs_isReal _) hp2R (COMPLEX1.cabs_isReal _) hp2R h1 (hsym ▸ h2).1
  have hhalf : p /ᶜ XCMPLX_1.two +ᶜ p /ᶜ XCMPLX_1.two = p := by
    rw [XCMPLX_1.th62 (rc hp) (rc hp) (rc two_isReal)]
    have hpp : p +ᶜ p = p *ᶜ XCMPLX_1.two := by
      rw [two_eq_one_add_one, XCMPLX_1.th8 (rc hp) (rc one_isReal) (rc one_isReal), mul_one_c (rc hp)]
    rw [hpp, ← XCMPLX_1.th89 (rc hp) (rc two_isReal) (Ne.symm zero_lt_two.2)]
  rw [hhalf] at hsum_lt
  exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _)
    (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)) hp htri hsum_lt

/-- `COMSEQ_3:48` (`Th48`): Squeeze to 0: if `|seq.n| ≤ rseq.n` and `rseq → 0`, then `seq → 0c`. -/
theorem th48 {seq rseq : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hr : SEQ_1.isRealSequence rseq)
    (hle : ∀ n, n ∈ NUMBERS.NAT → COMPLEX1.cabs (FUNCT_1.apply seq n) ≤ᵉ FUNCT_1.apply rseq n)
    (hrc : COMSEQ_2.isConvergent rseq) (hrlim : SEQ_2.lim rseq = ∅) :
    COMSEQ_2.isConvergent seq ∧ COMSEQ_2.lim seq = ∅ := by
  have hlim : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ (∅ : TarskiSet.{u})) <ᵉ p := by
    intro p hp hp0
    obtain ⟨n, hn, hnm⟩ := ((SEQ_2.def7 hr hrc zero_isReal).mp hrlim.symm) p hp hp0
    refine ⟨n, hn, fun m hm hmle => ?_⟩
    have h1 := hnm m hm hmle
    have hrm_nn : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply rseq m :=
      le_trans_r zero_isReal (COMPLEX1.cabs_isReal _) (realSeq_apply_isReal hr)
        (COMPLEX1.th46 (cseq_apply_isComplex hs)) (hle m hm)
    rw [sub_zero_c (rc (realSeq_apply_isReal hr)), COMPLEX1.th43 (realSeq_apply_isReal hr) hrm_nn] at h1
    rw [sub_zero_c (cseq_apply_isComplex hs)]
    exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (realSeq_apply_isReal hr) hp (hle m hm) h1
  have hconv : COMSEQ_2.isConvergent seq := ⟨∅, (XCMPLX_0.def2 _).mp (rc zero_isReal), hlim⟩
  exact ⟨hconv, ((COMSEQ_2.def6 hs hconv ((XCMPLX_0.def2 _).mp (rc zero_isReal))).mpr hlim).symm⟩

/-- `COMSEQ_3:49` (`Th49`): If `seq` is a subsequence of `seq1`, then `Re seq` is a subsequence
of `Re seq1` and `Im seq` is a subsequence of `Im seq1`. -/
theorem th49 {seq seq1 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1)
    (hsub : VALUED_0.isSubsequence seq1 seq) :
    VALUED_0.isSubsequence (ReFun seq1) (ReFun seq) ∧
    VALUED_0.isSubsequence (ImFun seq1) (ImFun seq) := by
  obtain ⟨_, Nseq, hN, hNinc, rfl⟩ := hsub
  have ⟨hre, him⟩ := th22 hN hs1
  have hcomp := comp_isComplexSequence hN hs1
  exact ⟨⟨⟨(ReFun_isRealSequence hcomp).1.1, realSeq_dom (ReFun_isRealSequence hcomp)⟩, Nseq, hN, hNinc, hre⟩,
         ⟨⟨(ImFun_isRealSequence hcomp).1.1, realSeq_dom (ImFun_isRealSequence hcomp)⟩, Nseq, hN, hNinc, him⟩⟩

/-- `COMSEQ_3:50` (`Th50`): Bolzano–Weierstrass theorem for complex sequences:
every bounded complex sequence has a convergent subsequence. -/
theorem th50 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hb : COMSEQ_2.isBounded seq) :
    ∃ seq1, COMSEQ_1.isComplexSequence seq1 ∧ VALUED_0.isSubsequence seq seq1 ∧ COMSEQ_2.isConvergent seq1 := by
  obtain ⟨r, hr, hrbnd⟩ := (COMSEQ_2.def4 hs).mp hb
  have hre := ReFun_isRealSequence hs; have him := ImFun_isRealSequence hs
  have hre_bnd : COMSEQ_2.isBounded (ReFun seq) :=
    (COMSEQ_2.def4 (realSeq_isComplexSeq hre)).mpr ⟨r, hr, fun n hn => by
      rw [def5 hs hn]
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hr
        (th13 (cseq_apply_isComplex hs)).1 (hrbnd n hn)⟩
  obtain ⟨re1, hre1_rs, ⟨_, N1, hN1, hN1inc, hre1_eq⟩, hre1_conv⟩ := SEQ_4.th40 hre hre_bnd
  let s1 := RELAT_1.comp N1 seq
  have hs1 := comp_isComplexSequence hN1 hs
  have hN1ne : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
    fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ NUMBERS.zero_mem_NAT)
  have hN1dom : RELAT_1.dom N1 = NUMBERS.NAT := hN1.2.1 hN1ne
  have hN1rng : RELAT_1.rng N1 ⊆ NUMBERS.NAT := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hN1.1.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hN1.1.2 _ ((FUNCT_1.th1 hN1.1.1.2).mpr ⟨hx, rfl⟩))).2
  have him_s1 := ImFun_isRealSequence hs1
  have him_s1_bnd : COMSEQ_2.isBounded (ImFun s1) :=
    (COMSEQ_2.def4 (realSeq_isComplexSeq him_s1)).mpr ⟨r, hr, fun n hn => by
      have hN1n : FUNCT_1.apply N1 n ∈ NUMBERS.NAT := hN1rng _ ((FUNCT_1.def3 hN1.1.1.2).mpr ⟨n, hN1dom.symm ▸ hn, rfl⟩)
      rw [def6 hs1 hn, FUNCT_1.th12 hN1.1.1.2 hs.1.1.2 (cseq_dom hs1 ▸ hn)]
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hr
        (th13 (cseq_apply_isComplex hs)).2 (hrbnd _ hN1n)⟩
  obtain ⟨im2, him2_rs, ⟨_, N2, hN2, hN2inc, him2_eq⟩, him2_conv⟩ := SEQ_4.th40 him_s1 him_s1_bnd
  let s2 := RELAT_1.comp N2 s1
  have hs2 := comp_isComplexSequence hN2 hs1
  have hre_s2_conv : COMSEQ_2.isConvergent (ReFun s2) := by
    have hre_s1_eq : ReFun s1 = re1 := (th22 hN1 hs).1.trans hre1_eq.symm
    have hre_s2_eq : ReFun s2 = RELAT_1.comp N2 re1 := (th22 hN2 hs1).1.trans (congrArg (RELAT_1.comp N2) hre_s1_eq)
    exact SEQ_4.th16 hre1_rs (ReFun_isRealSequence hs2)
      ⟨⟨(ReFun_isRealSequence hs2).1.1, realSeq_dom (ReFun_isRealSequence hs2)⟩, N2, hN2, hN2inc, hre_s2_eq⟩ hre1_conv
  have him_s2_conv : COMSEQ_2.isConvergent (ImFun s2) := by
    have him_s2_eq : ImFun s2 = im2 := (th22 hN2 hs1).2.trans him2_eq.symm
    rwa [him_s2_eq]
  have hs2_sub : VALUED_0.isSubsequence seq s2 := by
    let N12 := RELAT_1.comp N2 N1
    have hN2dom : RELAT_1.dom N2 = NUMBERS.NAT := hN2.2.1 hN1ne
    have hN2rng : RELAT_1.rng N2 ⊆ NUMBERS.NAT := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hN2.1.1.2).mp hy
      exact (ZFMISC_1.th87.mp (hN2.1.2 _ ((FUNCT_1.th1 hN2.1.1.2).mpr ⟨hx, rfl⟩))).2
    have hN12fun : FUNCT_1.isFunction N12 := FUNCT_1.comp_isFunction hN2.1.1 hN1.1.1
    have hN12dom : RELAT_1.dom N12 = NUMBERS.NAT := by
      rw [RELAT_1.th27 (hN1dom.symm ▸ hN2rng), hN2dom]
    have hN12rng : RELAT_1.rng N12 ⊆ NUMBERS.NAT :=
      XBOOLE_1.th1 (RELAT_1.th26 (P := N2) (R := N1)) hN1rng
    have hN12 : NAT_1.isSequence ORDINAL1.omega N12 := by
      have h := FUNCT_2.th2 hN12fun hN12rng; rwa [hN12dom] at h
    have hN12inc : VALUED_0.isIncreasing N12 := by
      refine (VALUED_0.def13 N12).mpr fun e1 e2 he1E he2E he1 he2 hlt => ?_
      have he1' : e1 ∈ RELAT_1.dom N2 := hN2dom.symm ▸ (hN12dom ▸ he1)
      have he2' : e2 ∈ RELAT_1.dom N2 := hN2dom.symm ▸ (hN12dom ▸ he2)
      have hN2e1_nat : FUNCT_1.apply N2 e1 ∈ NUMBERS.NAT :=
        hN2rng _ ((FUNCT_1.def3 hN2.1.1.2).mpr ⟨e1, he1', rfl⟩)
      have hN2e2_nat : FUNCT_1.apply N2 e2 ∈ NUMBERS.NAT :=
        hN2rng _ ((FUNCT_1.def3 hN2.1.1.2).mpr ⟨e2, he2', rfl⟩)
      rw [FUNCT_1.th12 hN2.1.1.2 hN1.1.1.2 he1, FUNCT_1.th12 hN2.1.1.2 hN1.1.1.2 he2]
      exact (VALUED_0.def13 N1).mp hN1inc _ _
        (XXREAL_0.real_isExtReal (mem_NAT_isReal hN2e1_nat))
        (XXREAL_0.real_isExtReal (mem_NAT_isReal hN2e2_nat))
        (hN1dom.symm ▸ hN2e1_nat) (hN1dom.symm ▸ hN2e2_nat)
        ((VALUED_0.def13 N2).mp hN2inc e1 e2 he1E he2E he1' he2' hlt)
    exact ⟨⟨hs2.1.1, cseq_dom hs2⟩, N12, hN12, hN12inc, RELAT_1.th36.symm⟩
  exact ⟨s2, hs2, hs2_sub, (th42 hs2 hre_s2_conv him_s2_conv).1⟩

-- ============================================================================
-- Definitions 8 & 9: Complex summability & absolute summability
-- ============================================================================

/-- `COMSEQ_3:def 8` (`Def8`): A complex sequence `seq` is summable iff `Partial_Sums seq` is convergent. -/
def isSummable (seq : TarskiSet.{u}) : Prop :=
  COMSEQ_2.isConvergent (SERIES_1.PartialSums seq)

/-- `COMSEQ_3:def 9` (`Def9`): A complex sequence `seq` is absolutely summable iff `|.seq.|` is summable. -/
def isAbsolutelySummable (seq : TarskiSet.{u}) : Prop :=
  SERIES_1.isSummable (VALUED_1.fabs seq)

-- ============================================================================
-- Theorems 51–76 & Registrations: Complex series
-- ============================================================================

/-- `COMSEQ_3:51` (`Th51`): If `∀ n, seq.n = 0c`, then `seq` is absolutely summable. -/
theorem th51 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hz : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = ∅) :
    isAbsolutelySummable seq := by
  have ha := cseq_fabs_isRealSeq hs
  have hps := SERIES_1.PartialSums_isRealSequence ha
  refine (SEQ_2.def6 hps).mpr ⟨∅, zero_isReal, fun p _ hp =>
    ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
      rw [th25 hs hz m (mem_NAT_nat hm), sub_self_c (rc zero_isReal), COMPLEX1.th44]; exact hp⟩⟩

/-- Registration (`COMSEQ_3`): Existence of a summable / absolutely summable `Complex_Sequence`. -/
theorem exists_absSummable_ComplexSeq :
    ∃ seq : TarskiSet.{u}, COMSEQ_1.isComplexSequence seq ∧ isAbsolutelySummable seq := by
  obtain ⟨seq, hs, happ⟩ := COMSEQ_1.sch_ExComplexSeq (fun _ => ∅) (fun _ _ => rc zero_isReal)
  exact ⟨seq, hs, th51 hs happ⟩

/-- Registration (`COMSEQ_3`): `Partial_Sums seq` is convergent for summable `seq`. -/
theorem summable_PartialSums_isConvergent {seq : TarskiSet.{u}} (hsum : isSummable seq) :
    COMSEQ_2.isConvergent (SERIES_1.PartialSums seq) := hsum

/-- Registration (`COMSEQ_3`): `|.seq.|` is summable for absolutely summable `seq`. -/
theorem absSummable_fabs_isSummable {seq : TarskiSet.{u}} (habs : isAbsolutelySummable seq) :
    SERIES_1.isSummable (VALUED_1.fabs seq) := habs

/-- `COMSEQ_3:53` (`Th53`): If `seq` is summable, then `Re seq` and `Im seq` are summable
and `Sum seq = Sum (Re seq) + Sum (Im seq) * i`. -/
theorem th53 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq) :
    SERIES_1.isSummable (ReFun seq) ∧ SERIES_1.isSummable (ImFun seq) ∧
    Sum seq = SERIES_1.Sum (ReFun seq) +ᶜ SERIES_1.Sum (ImFun seq) *ᶜ XCMPLX_0.i := by
  have hps := PartialSums_isComplexSequence hs
  have h41 := th41 hps hsum
  unfold SERIES_1.isSummable SERIES_1.Sum Sum
  rw [(th26 hs).1, (th26 hs).2]
  refine ⟨h41.1, h41.2.1, ?_⟩
  rw [h41.2.2.1, h41.2.2.2, COMPLEX1.th13 (COMSEQ_2.lim_isComplex hsum)]

/-- Registration (`COMSEQ_3`): `Re seq` and `Im seq` are summable for summable `seq`. -/
theorem ReFun_isSummable {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq) :
    SERIES_1.isSummable (ReFun seq) := (th53 hs hsum).1

theorem ImFun_isSummable {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq) :
    SERIES_1.isSummable (ImFun seq) := (th53 hs hsum).2.1

/-- `COMSEQ_3:52` (`Th52`): If `seq` is summable then `seq` converges to `0c`. -/
theorem th52 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq) :
    COMSEQ_2.isConvergent seq ∧ COMSEQ_2.lim seq = ∅ := by
  have ⟨hre_sum, him_sum, _⟩ := th53 hs hsum
  have ⟨hre_c, hre_lim⟩ := SERIES_1.th4 (ReFun_isRealSequence hs) hre_sum
  have ⟨him_c, him_lim⟩ := SERIES_1.th4 (ImFun_isRealSequence hs) him_sum
  have ⟨hc, hlim⟩ := th39 (ReFun_isRealSequence hs) (ImFun_isRealSequence hs) hs hre_c him_c
    (fun n hn => ⟨(def5 hs hn).symm, (def6 hs hn).symm⟩)
  rw [hre_lim, him_lim, zero_mul_c XCMPLX_0.i_isComplex, add_zero_c (rc zero_isReal)] at hlim
  exact ⟨hc, hlim⟩

/-- Registration (`COMSEQ_3`): `summable -> convergent` for `Complex_Sequence`. -/
theorem summable_isConvergent {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq) :
    COMSEQ_2.isConvergent seq := (th52 hs hsum).1

/-- `COMSEQ_3:54` (`Th54`): Sum of two summable complex sequences is summable and `Sum(s1+s2) = Sum s1 + Sum s2`. -/
theorem th54 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (h1 : isSummable seq1) (h2 : isSummable seq2) :
    isSummable (VALUED_1.fadd seq1 seq2) ∧ Sum (VALUED_1.fadd seq1 seq2) = Sum seq1 +ᶜ Sum seq2 := by
  unfold isSummable Sum
  rw [← th27 hs1 hs2]
  exact ⟨COMSEQ_2.add_isConvergent (PartialSums_isComplexSequence hs1) (PartialSums_isComplexSequence hs2) h1 h2,
         COMSEQ_2.th14 (PartialSums_isComplexSequence hs1) (PartialSums_isComplexSequence hs2) h1 h2⟩

/-- `COMSEQ_3:55` (`Th55`): Difference of two summable complex sequences is summable and `Sum(s1-s2) = Sum s1 - Sum s2`. -/
theorem th55 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (h1 : isSummable seq1) (h2 : isSummable seq2) :
    isSummable (VALUED_1.fsub seq1 seq2) ∧ Sum (VALUED_1.fsub seq1 seq2) = Sum seq1 -ᶜ Sum seq2 := by
  unfold isSummable Sum
  rw [← th28 hs1 hs2]
  exact ⟨COMSEQ_2.sub_isConvergent (PartialSums_isComplexSequence hs1) (PartialSums_isComplexSequence hs2) h1 h2,
         COMSEQ_2.th26 (PartialSums_isComplexSequence hs1) (PartialSums_isComplexSequence hs2) h1 h2⟩

/-- `COMSEQ_3:56` (`Th56`): Scalar multiple of a summable complex sequence is summable and `Sum(z (#) s) = z * Sum s`. -/
theorem th56 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hs : COMSEQ_1.isComplexSequence seq)
    (hsum : isSummable seq) :
    isSummable (VALUED_1.smul z seq) ∧ Sum (VALUED_1.smul z seq) = z *ᶜ Sum seq := by
  unfold isSummable Sum
  rw [th29 hz hs]
  exact ⟨COMSEQ_2.smul_isConvergent hz (PartialSums_isComplexSequence hs) hsum,
         COMSEQ_2.th18 hz (PartialSums_isComplexSequence hs) hsum⟩

/-- `COMSEQ_3:57` (`Th57`): If `Re seq` and `Im seq` are summable, then `seq` is summable
and `Sum seq = Sum (Re seq) + Sum (Im seq) * i`. -/
theorem th57 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hre : SERIES_1.isSummable (ReFun seq)) (him : SERIES_1.isSummable (ImFun seq)) :
    isSummable seq ∧ Sum seq = SERIES_1.Sum (ReFun seq) +ᶜ SERIES_1.Sum (ImFun seq) *ᶜ XCMPLX_0.i := by
  have hps := PartialSums_isComplexSequence hs
  have hre' : COMSEQ_2.isConvergent (ReFun (SERIES_1.PartialSums seq)) := by rwa [← (th26 hs).1]
  have him' : COMSEQ_2.isConvergent (ImFun (SERIES_1.PartialSums seq)) := by rwa [← (th26 hs).2]
  have hsum : isSummable seq := (th42 hps hre' him').1
  exact ⟨hsum, (th53 hs hsum).2.2⟩

/-- `COMSEQ_3:58` (`Th58`): If `seq` is summable then `seq ^\ n` is summable for every `n`. -/
theorem th58 {seq n : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq)
    (hn : ORDINAL1.isNatural n) : isSummable (NAT_1.shift seq n) := by
  have ⟨hre_sum, him_sum, _⟩ := th53 hs hsum
  have hre_sh := SERIES_1.th12 (ReFun_isRealSequence hs) hre_sum hn
  have him_sh := SERIES_1.th12 (ImFun_isRealSequence hs) him_sum hn
  rw [(th23 hs hn).1] at hre_sh
  rw [(th23 hs hn).2] at him_sh
  exact (th57 (cseq_shift_isCSeq hs hn) hre_sh him_sh).1

/-- `COMSEQ_3:59` (`Th59`): If `seq ^\ n` is summable for some `n`, then `seq` is summable. -/
theorem th59 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hex : ∃ n, ORDINAL1.isNatural n ∧ isSummable (NAT_1.shift seq n)) :
    isSummable seq := by
  obtain ⟨n, hn, hsum_n⟩ := hex
  have ⟨hre_n, him_n, _⟩ := th53 (cseq_shift_isCSeq hs hn) hsum_n
  rw [← (th23 hs hn).1] at hre_n; rw [← (th23 hs hn).2] at him_n
  have hre := SERIES_1.th13 (ReFun_isRealSequence hs) ⟨n, hn, hre_n⟩
  have him := SERIES_1.th13 (ImFun_isRealSequence hs) ⟨n, hn, him_n⟩
  exact (th57 hs hre him).1

/-- `COMSEQ_3:60` (`Th60`): If `seq` is summable then `Sum seq = Partial_Sums(seq).n + Sum (seq ^\ (n+1))`. -/
theorem th60 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (hsum : isSummable seq) :
    ∀ n, ORDINAL1.isNatural n →
      Sum seq = FUNCT_1.apply (SERIES_1.PartialSums seq) n +ᶜ Sum (NAT_1.shift seq (n +ᶜ FUNCT_3.one)) := by
  have ⟨hre_sum, him_sum, hsum_eq⟩ := th53 hs hsum
  have hps := PartialSums_isComplexSequence hs
  intro n hn
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have hsh_sum := th58 hs hsum hn1
  have ⟨_, _, hsh_eq⟩ := th53 (cseq_shift_isCSeq hs hn1) hsh_sum
  rw [← (th23 hs hn1).1, ← (th23 hs hn1).2] at hsh_eq
  have hre15 := SERIES_1.th15 (ReFun_isRealSequence hs) hre_sum n hn
  have him15 := SERIES_1.th15 (ImFun_isRealSequence hs) him_sum n hn
  rw [(th26 hs).1, def5 hps (nat_mem_NAT hn)] at hre15
  rw [(th26 hs).2, def6 hps (nat_mem_NAT hn)] at him15
  rw [hsum_eq, hsh_eq, hre15, him15]
  have a1 := COMPLEX1.Re_isReal (cseq_apply_isComplex (n := n) hps)
  have a2 := SERIES_1.Sum_isReal (NAT_1.shift_isSequence REAL_ne_empty (ReFun_isRealSequence hs) hn1)
    (SERIES_1.th12 (ReFun_isRealSequence hs) hre_sum hn1)
  have b1 := COMPLEX1.Im_isReal (cseq_apply_isComplex (n := n) hps)
  have b2 := SERIES_1.Sum_isReal (NAT_1.shift_isSequence REAL_ne_empty (ImFun_isRealSequence hs) hn1)
    (SERIES_1.th12 (ImFun_isRealSequence hs) him_sum hn1)
  have h1 := COMPLEX1.def5 (cseq_apply_isComplex (n := n) hps)
    (XCMPLX_0.add_isComplex (rc a2) (XCMPLX_0.mul_isComplex (rc b2) XCMPLX_0.i_isComplex))
  rw [(COMPLEX1.th12 a2 b2).1, (COMPLEX1.th12 a2 b2).2] at h1
  exact h1.symm

/-- `COMSEQ_3:61` (`Th61`): `Partial_Sums |.seq.|` is bounded above iff `seq` is absolutely summable. -/
theorem th61 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) :
    SEQ_2.isBoundedAbove (SERIES_1.PartialSums (VALUED_1.fabs seq)) ↔ isAbsolutelySummable seq :=
  SERIES_1.th17 (cseq_fabs_isRealSeq hs) (fun n hn => by
    rw [cseq_fabs_apply hs hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs))

/-- `COMSEQ_3:62` (`Th62`): Cauchy criterion for complex series. -/
theorem th62 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) :
    isSummable seq ↔
      ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (SERIES_1.PartialSums seq) m -ᶜ FUNCT_1.apply (SERIES_1.PartialSums seq) n) <ᵉ p :=
  th46 (PartialSums_isComplexSequence hs)

/-- `COMSEQ_3:63` (`Th63`) & Registration: Every absolutely summable complex sequence is summable. -/
theorem th63 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq) (habs : isAbsolutelySummable seq) :
    isSummable seq := by
  refine (th62 hs).mpr fun p hp hp0 => ?_
  obtain ⟨n, hn, hnm⟩ := (SERIES_1.th21 (cseq_fabs_isRealSeq hs)).mp habs p hp hp0
  exact ⟨n, hn, fun m hm hle =>
    lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hp
      (th31 hs (mem_NAT_nat hn) (mem_NAT_nat hm)) (hnm m hm hle)⟩

/-- `COMSEQ_3:64` (`Th64`): Complex geometric series: if `|z| < 1`, then `z GeoSeq` is summable
and `Sum (z GeoSeq) = 1r / (1r - z)`. -/
theorem th64 {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hz1 : COMPLEX1.cabs z <ᵉ FUNCT_3.one) :
    isSummable (GeoSeq z) ∧ Sum (GeoSeq z) = COMPLEX1.one_r /ᶜ (COMPLEX1.one_r -ᶜ z) := by
  have hz_ne1 : COMPLEX1.one_r ≠ z := by
    intro h; rw [← h, one_r_eq_one, COMPLEX1.th43 one_isReal zero_lt_one.1] at hz1; exact hz1.2 rfl
  obtain ⟨hg, _, _⟩ := def1 hz
  have hps := PartialSums_isComplexSequence hg
  have h1zC : XCMPLX_0.isComplex (COMPLEX1.one_r -ᶜ z) := XCMPLX_0.sub_isComplex (rc one_isReal) hz
  have hinvC : XCMPLX_0.isComplex (COMPLEX1.one_r /ᶜ (COMPLEX1.one_r -ᶜ z)) := XCMPLX_0.div_isComplex (rc one_isReal) h1zC
  obtain ⟨t, ht, ht_app⟩ := COMSEQ_1.sch_ExComplexSeq (fun n => NEWTON.pow z (n +ᶜ FUNCT_3.one))
    (fun n hn => by rw [def2 hz (NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural)]; exact cseq_apply_isComplex hg)
  have ⟨ht_conv, ht_lim⟩ := th44 hz ht hz1 ht_app
  obtain ⟨c1, hc1, hc1_app⟩ := COMSEQ_1.sch_ExComplexSeq (fun _ => COMPLEX1.one_r) (fun _ _ => rc one_isReal)
  have hc1_conv : COMSEQ_2.isConvergent c1 := COMSEQ_2.th9 ⟨COMPLEX1.one_r, COMPLEX1.one_r_mem_COMPLEX, hc1_app⟩
  have hc1_lim : COMSEQ_2.lim c1 = COMPLEX1.one_r := COMSEQ_2.th10 hc1 COMPLEX1.one_r_mem_COMPLEX hc1_app
  have hps_eq : SERIES_1.PartialSums (GeoSeq z) =
      VALUED_1.smul (COMPLEX1.one_r /ᶜ (COMPLEX1.one_r -ᶜ z)) (VALUED_1.fsub c1 t) := by
    have hrhs := cseq_smul_isCSeq hinvC (cseq_fsub_isCSeq hc1 ht)
    refine FUNCT_1.th2 hps.1.1 hrhs.1.1 ((cseq_dom hps).trans (cseq_dom hrhs).symm) fun n hn => ?_
    have hn_in := cseq_dom hps ▸ hn; have hnN := mem_NAT_nat hn_in
    have hpC : XCMPLX_0.isComplex (NEWTON.pow z (n +ᶜ FUNCT_3.one)) := by
      rw [def2 hz (NAT_1.add_isNatural hnN one_isNatural)]; exact cseq_apply_isComplex hg
    rw [th36 hz hz_ne1 n hnN, cseq_smul_apply hinvC (cseq_fsub_isCSeq hc1 ht) hn_in,
        cseq_fsub_apply hc1 ht hn_in, hc1_app n hn_in, ht_app n hn_in, one_r_eq_one,
        XCMPLX_0.mul_comm (one_r_eq_one ▸ hinvC) (XCMPLX_0.sub_isComplex (rc one_isReal) hpC),
        XCMPLX_1.th74 (XCMPLX_0.sub_isComplex (rc one_isReal) hpC) (rc one_isReal) (one_r_eq_one ▸ h1zC),
        mul_one_c (XCMPLX_0.sub_isComplex (rc one_isReal) hpC)]
  have hdiff_conv := COMSEQ_2.sub_isConvergent hc1 ht hc1_conv ht_conv
  have hdiff_lim : COMSEQ_2.lim (VALUED_1.fsub c1 t) = COMPLEX1.one_r := by
    rw [COMSEQ_2.th26 hc1 ht hc1_conv ht_conv, hc1_lim, ht_lim, one_r_eq_one, sub_zero_c (rc one_isReal)]
  unfold isSummable Sum
  rw [hps_eq]
  refine ⟨COMSEQ_2.smul_isConvergent hinvC (cseq_fsub_isCSeq hc1 ht) hdiff_conv, ?_⟩
  rw [COMSEQ_2.th18 hinvC (cseq_fsub_isCSeq hc1 ht) hdiff_conv, hdiff_lim, one_r_eq_one, mul_one_c (one_r_eq_one ▸ hinvC)]

/-- `COMSEQ_3:65` (`Th65`): If `|z| < 1` and `∀ n, seq.(n+1) = z * seq.n`, then
`seq` is summable and `Sum seq = seq.0 / (1r - z)`. -/
theorem th65 {z seq : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) (hz1 : COMPLEX1.cabs z <ᵉ FUNCT_3.one)
    (hs : COMSEQ_1.isComplexSequence seq)
    (hrec : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply seq (n +ᶜ FUNCT_3.one) = z *ᶜ FUNCT_1.apply seq n) :
    isSummable seq ∧ Sum seq = FUNCT_1.apply seq (∅ : TarskiSet.{u}) /ᶜ (COMPLEX1.one_r -ᶜ z) := by
  obtain ⟨hg, _, _⟩ := def1 hz
  have hs0C := cseq_apply_isComplex (n := ∅) hs
  have ⟨hsum_g, hlim_g⟩ := th64 hz hz1
  have heq := cgeo_eq_smul hz hs hrec
  have ⟨hsum, hlim⟩ := th56 hs0C hg hsum_g
  refine ⟨heq.symm ▸ hsum, ?_⟩
  have hsum_eq : Sum seq = FUNCT_1.apply seq ∅ *ᶜ Sum (GeoSeq z) := (congrArg Sum heq).trans hlim
  rw [hsum_eq, hlim_g, one_r_eq_one, XCMPLX_1.th74 hs0C (rc one_isReal) (XCMPLX_0.sub_isComplex (rc one_isReal) hz),
      mul_one_c hs0C]

/-- `COMSEQ_3:66` (`Th66`): Comparison test for absolute summability. -/
theorem th66 {rseq1 seq2 : TarskiSet.{u}}
    (hr1 : SEQ_1.isRealSequence rseq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (hsum1 : SERIES_1.isSummable rseq1)
    (hcmp : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
      COMPLEX1.cabs (FUNCT_1.apply seq2 n) ≤ᵉ FUNCT_1.apply rseq1 n) :
    isAbsolutelySummable seq2 := by
  obtain ⟨m, hm, hle⟩ := hcmp
  exact SERIES_1.th19 hr1 (cseq_fabs_isRealSeq hs2)
    (fun n hn => by rw [cseq_fabs_apply hs2 hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs2))
    hsum1 ⟨m, hm, fun n hn hmn => by rw [cseq_fabs_apply hs2 hn]; exact hle n hn hmn⟩

/-- `COMSEQ_3:67` (`Th67`): Direct comparison of absolute sums. -/
theorem th67 {seq1 seq2 : TarskiSet.{u}}
    (hs1 : COMSEQ_1.isComplexSequence seq1) (hs2 : COMSEQ_1.isComplexSequence seq2)
    (hcmp : ∀ n, n ∈ NUMBERS.NAT →
      (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (VALUED_1.fabs seq1) n ∧
      FUNCT_1.apply (VALUED_1.fabs seq1) n ≤ᵉ FUNCT_1.apply (VALUED_1.fabs seq2) n)
    (habs2 : isAbsolutelySummable seq2) :
    isAbsolutelySummable seq1 ∧ SERIES_1.Sum (VALUED_1.fabs seq1) ≤ᵉ SERIES_1.Sum (VALUED_1.fabs seq2) :=
  SERIES_1.th20 (cseq_fabs_isRealSeq hs1) (cseq_fabs_isRealSeq hs2) hcmp habs2

/-- `COMSEQ_3:68` (`Th68`): Ratio test (non-absolute-summability). -/
theorem th68 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hpos : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply (VALUED_1.fabs seq) n)
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
      FUNCT_3.one ≤ᵉ FUNCT_1.apply (VALUED_1.fabs seq) (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply (VALUED_1.fabs seq) n) :
    ¬ isAbsolutelySummable seq :=
  SERIES_1.th27 (cseq_fabs_isRealSeq hs) hpos hge

/-- `COMSEQ_3:69` (`Th69`): Root test (absolute summability). -/
theorem th69 {seq rseq1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hr1 : SEQ_1.isRealSequence rseq1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq1 n = POWER.nRoot n (FUNCT_1.apply (VALUED_1.fabs seq) n))
    (hc1 : COMSEQ_2.isConvergent rseq1) (hlim1 : SEQ_2.lim rseq1 <ᵉ FUNCT_3.one) :
    isAbsolutelySummable seq :=
  SERIES_1.th28 (cseq_fabs_isRealSeq hs) hr1
    (fun n hn => ⟨by rw [cseq_fabs_apply hs hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs), hroot n hn⟩)
    hc1 hlim1

/-- `COMSEQ_3:70` (`Th70`): Root test (divergence of `|seq|`). -/
theorem th70 {seq rseq1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hr1 : SEQ_1.isRealSequence rseq1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq1 n = POWER.nRoot n (FUNCT_1.apply (VALUED_1.fabs seq) n))
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n → FUNCT_3.one ≤ᵉ FUNCT_1.apply rseq1 n) :
    ¬ SERIES_1.isSummable (VALUED_1.fabs seq) :=
  SERIES_1.th29 (cseq_fabs_isRealSeq hs) hr1
    (fun n hn => ⟨by rw [cseq_fabs_apply hs hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs), hroot n hn⟩)
    hge

/-- `COMSEQ_3:71` (`Th71`): Root test (non-absolute-summability via limit > 1). -/
theorem th71 {seq rseq1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hr1 : SEQ_1.isRealSequence rseq1)
    (hroot : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq1 n = POWER.nRoot n (FUNCT_1.apply (VALUED_1.fabs seq) n))
    (hc1 : COMSEQ_2.isConvergent rseq1) (hlim1 : FUNCT_3.one <ᵉ SEQ_2.lim rseq1) :
    ¬ isAbsolutelySummable seq :=
  SERIES_1.th30 (cseq_fabs_isRealSeq hs) hr1
    (fun n hn => ⟨by rw [cseq_fabs_apply hs hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs), hroot n hn⟩)
    hc1 hlim1

/-- `COMSEQ_3:72` (`Th72`): Cauchy condensation test for absolute summability. -/
theorem th72 {seq rseq1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hr1 : SEQ_1.isRealSequence rseq1)
    (hni : VALUED_0.isNonIncreasing (VALUED_1.fabs seq))
    (hcond : ∀ n, n ∈ NUMBERS.NAT →
      FUNCT_1.apply rseq1 n = POWER.toPower XCMPLX_1.two n *ᶜ FUNCT_1.apply (VALUED_1.fabs seq) (POWER.toPower XCMPLX_1.two n)) :
    isAbsolutelySummable seq ↔ SERIES_1.isSummable rseq1 :=
  SERIES_1.th31 (cseq_fabs_isRealSeq hs) hr1 hni
    (fun n hn => ⟨by rw [cseq_fabs_apply hs hn]; exact COMPLEX1.th46 (cseq_apply_isComplex hs), hcond n hn⟩)

/-- `COMSEQ_3:73` (`Th73`): p-series test for absolute summability (`p > 1`). -/
theorem th73 {p seq : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hp1 : FUNCT_3.one <ᵉ p)
    (hs : COMSEQ_1.isComplexSequence seq)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_3.one ≤ᵉ n →
      FUNCT_1.apply (VALUED_1.fabs seq) n = FUNCT_3.one /ᶜ POWER.toPower n p) :
    isAbsolutelySummable seq :=
  SERIES_1.th32 hp hp1 (cseq_fabs_isRealSeq hs) happ

/-- `COMSEQ_3:74` (`Th74`): p-series test for non-absolute-summability (`p ≤ 1`). -/
theorem th74 {p seq : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hp1 : p ≤ᵉ FUNCT_3.one)
    (hs : COMSEQ_1.isComplexSequence seq)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_3.one ≤ᵉ n →
      FUNCT_1.apply (VALUED_1.fabs seq) n = FUNCT_3.one /ᶜ POWER.toPower n p) :
    ¬ isAbsolutelySummable seq :=
  SERIES_1.th33 hp hp1 (cseq_fabs_isRealSeq hs) happ

/-- `COMSEQ_3:75` (`Th75`): Ratio test for absolute summability of complex sequences. -/
theorem th75 {seq rseq1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence seq) (hr1 : SEQ_1.isRealSequence rseq1)
    (hcond : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≠ ∅ ∧
      FUNCT_1.apply rseq1 n = FUNCT_1.apply (VALUED_1.fabs seq) (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply (VALUED_1.fabs seq) n)
    (hc1 : COMSEQ_2.isConvergent rseq1) (hlim1 : SEQ_2.lim rseq1 <ᵉ FUNCT_3.one) :
    isAbsolutelySummable seq :=
  SERIES_1.th26 (cseq_fabs_isRealSeq hs) hr1
    (fun n hn => ⟨by rw [cseq_fabs_apply hs hn]; exact (COMPLEX1.th47 (cseq_apply_isComplex hs)).mp (hcond n hn).1, (hcond n hn).2⟩)
    hc1 hlim1

/-- `COMSEQ_3:76` (`Th76`): Ratio test for non-absolute-summability of complex sequences. -/
theorem th76 {seq : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence seq)
    (hne : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≠ ∅)
    (hge : ∃ m, m ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → m ≤ᵉ n →
      FUNCT_3.one ≤ᵉ FUNCT_1.apply (VALUED_1.fabs seq) (n +ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply (VALUED_1.fabs seq) n) :
    ¬ isAbsolutelySummable seq :=
  th68 hs (fun n hn => by rw [cseq_fabs_apply hs hn]; exact (COMPLEX1.th47 (cseq_apply_isComplex hs)).mp (hne n hn)) hge

end COMSEQ_3
end
