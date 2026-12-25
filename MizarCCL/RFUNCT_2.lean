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
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4
public import MizarCCL.RFUNCT_1
public import MizarCCL.RCOMP_1

/-!
# RFUNCT_2 — Properties of Real Functions

Translation of `vendor/mml/rfunct_2.miz` (52 theorems, 1 definition, 4 redefinitions,
10 registrations, 0 schemes, 0 canceled).
-/

@[expose] public section

namespace RFUNCT_2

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

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural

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

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem NAT_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
    rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

private theorem seq_dom {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.dom s = NUMBERS.NAT := hs.2.1 REAL_nonempty

private theorem natSeq_dom {Ns : TarskiSet.{u}} (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    RELAT_1.dom Ns = NUMBERS.NAT := hN.2.1 NAT_nonempty

private theorem realSeq_apply_isReal {s n : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal (FUNCT_1.apply s n) :=
  FUNCT_2.th5 hs REAL_nonempty hn

private theorem pf_dom_sub {C D f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C D) :
    RELAT_1.dom f ⊆ C := fun x hx => by
  obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp hx
  exact ((ZFMISC_1.th87).mp (hf.2 _ hy)).1

private theorem pf_rng_sub {C D f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C D) :
    RELAT_1.rng f ⊆ D := fun y hy => by
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
  exact ((ZFMISC_1.th87).mp (hf.2 _ hx)).2

private theorem mk_pf {C D f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hd : RELAT_1.dom f ⊆ C) (hr : RELAT_1.rng f ⊆ D) : PARTFUN1.isPartFunc f C D :=
  ⟨hf, fun z hz => by
    obtain ⟨x, y, rfl⟩ := hf.1 z hz
    exact (ZFMISC_1.th87).mpr ⟨hd x ((RELAT_1.dom_iff f x).mpr ⟨y, hz⟩),
      hr y ((RELAT_1.rng_iff f y).mpr ⟨x, hz⟩)⟩⟩

private theorem inter_self (A : TarskiSet.{u}) : A ∩ A = A := XBOOLE_1.th28 fun _ h => h

private theorem pf_complexValued {C f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C NUMBERS.REAL) :
    VALUED_0.isComplexValued f := fun z hz => rc (pf_rng_sub hf z hz)

private theorem pf_apply_real {C f x : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C NUMBERS.REAL)
    (hx : x ∈ RELAT_1.dom f) : XREAL_0.isReal (FUNCT_1.apply f x) :=
  pf_rng_sub hf _ ((FUNCT_1.def3 hf.1.2).mpr ⟨x, hx, rfl⟩)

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

private theorem zero_mul_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : ∅ *ᶜ x = ∅ := by
  have h0 : (∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    have := XCMPLX_1.th27 (rc zero_isReal) (rc zero_isReal); rw [XCMPLX_0.def8, XCMPLX_0.def6 (rc zero_isReal)] at this; exact this.symm
  have h1 : x *ᶜ (∅ : TarskiSet.{u}) = x *ᶜ ∅ +ᶜ x *ᶜ ∅ := by
    have := XCMPLX_1.th8 (rc hx) (rc zero_isReal) (rc zero_isReal)
    rwa [h0] at this
  have h2 : (x *ᶜ ∅) +ᶜ (x *ᶜ ∅) = (∅ : TarskiSet.{u}) +ᶜ (x *ᶜ ∅) := by
    rw [← h1, XCMPLX_0.add_comm (rc zero_isReal) (rc (XREAL_0.mul_isReal hx zero_isReal))]
    have hsub := XCMPLX_1.th27 (rc (XREAL_0.mul_isReal hx zero_isReal)) (rc (XREAL_0.mul_isReal hx zero_isReal))
    rw [XCMPLX_0.def8, XCMPLX_0.def6 (rc (XREAL_0.mul_isReal hx zero_isReal)), XCMPLX_0.add_comm (rc zero_isReal) (rc (XREAL_0.mul_isReal hx zero_isReal))] at hsub
    exact hsub
  rw [XCMPLX_0.mul_comm (rc zero_isReal) (rc hx)]
  exact XCMPLX_1.th2 (rc (XREAL_0.mul_isReal hx zero_isReal)) (rc zero_isReal) (rc (XREAL_0.mul_isReal hx zero_isReal)) h2

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNatural, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem⟩

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem neg_one_lt_zero : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) <ᵉ ∅ := by
  have h := (XREAL_1.th24 zero_isReal one_isReal).mp zero_lt_one.1
  have h0 : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
    have hz := rc zero_isReal
    have h1 := XCMPLX_0.def6 hz
    rw [XCMPLX_0.add_comm hz (XCMPLX_0.neg_isComplex hz)] at h1
    have h3 : (∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = ∅ := by
      have := XCMPLX_1.th27 hz hz; rw [XCMPLX_0.def8, XCMPLX_0.def6 hz] at this; exact this.symm
    exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex hz) hz hz (h1.trans h3.symm)
  rw [h0] at h
  refine ⟨h, fun heq => zero_lt_one.2 ?_⟩
  have := congrArg XCMPLX_0.neg heq
  have hnn : -ᶜ (-ᶜ (FUNCT_3.one : TarskiSet.{u})) = FUNCT_3.one := by
    have ho := rc one_isReal; have hno := XCMPLX_0.neg_isComplex ho
    exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex hno) ho hno
      (by rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hno) hno, XCMPLX_0.def6 hno, XCMPLX_0.def6 ho])
  rw [hnn, h0] at this; exact this.symm

-- Helper: `fadd`/`fsub`/`fmul`/`smul`/`fneg`/`fabs`/`finv`/`fdiv` on sequences & partfuncs
private theorem comp_isRealSeq {s Ns : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    SEQ_1.isRealSequence (RELAT_1.comp Ns s) := by
  have hr : RELAT_1.rng Ns ⊆ RELAT_1.dom s := by
    rw [seq_dom hs]; exact pf_rng_sub hN.1
  exact FUNCT_2.def11 NAT_nonempty hN hs.1.1 (pf_rng_sub hs.1) hr

private theorem realSeq_ext {s1 s2 : TarskiSet.{u}}
    (h1 : SEQ_1.isRealSequence s1) (h2 : SEQ_1.isRealSequence s2)
    (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = FUNCT_1.apply s2 n) : s1 = s2 :=
  FUNCT_1.th2 h1.1.1 h2.1.1 ((seq_dom h1).trans (seq_dom h2).symm) fun x hx =>
    h x ((seq_dom h1) ▸ hx)

-- ============================================================================
-- Sequence arithmetic and subsequence composition (Th1–Th7)
-- ============================================================================

/-- `RFUNCT_2:1` (`Th1`): `seq1 = seq2 - seq3 ↔ ∀ n ∈ NAT, seq1.n = seq2.n - seq3.n`. -/
theorem th1 {seq1 seq2 seq3 : TarskiSet.{u}}
    (h1 : SEQ_1.isRealSequence seq1) (h2 : SEQ_1.isRealSequence seq2) (h3 : SEQ_1.isRealSequence seq3) :
    seq1 = VALUED_1.fsub seq2 seq3 ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n = FUNCT_1.apply seq2 n -ᶜ FUNCT_1.apply seq3 n := by
  have hdom : RELAT_1.dom (VALUED_1.fsub seq2 seq3) = NUMBERS.NAT := by
    rw [VALUED_1.th12, seq_dom h2, seq_dom h3, inter_self]
  constructor
  · intro heq n hn
    rw [heq]; exact VALUED_1.th13 h3.1.1 (pf_complexValued h3.1) (hdom.symm ▸ hn)
  · intro happ
    refine FUNCT_1.th2 h1.1.1 (VALUED_1.fsub_isFunction seq2 seq3) ((seq_dom h1).trans hdom.symm) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := (seq_dom h1) ▸ hn
    rw [happ n hnN, VALUED_1.th13 h3.1.1 (pf_complexValued h3.1) (hdom.symm ▸ hnN)]

/-- `RFUNCT_2:2` (`Th2`): `(seq1 + seq2)*Ns = seq1*Ns + seq2*Ns`, and likewise for `-` and `(#)`. -/
theorem th2 {seq1 seq2 Ns : TarskiSet.{u}}
    (h1 : SEQ_1.isRealSequence seq1) (h2 : SEQ_1.isRealSequence seq2)
    (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    RELAT_1.comp Ns (VALUED_1.fadd seq1 seq2) = VALUED_1.fadd (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq2) ∧
    RELAT_1.comp Ns (VALUED_1.fsub seq1 seq2) = VALUED_1.fsub (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq2) ∧
    RELAT_1.comp Ns (VALUED_1.fmul seq1 seq2) = VALUED_1.fmul (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq2) := by
  have hc1 := comp_isRealSeq h1 hN
  have hc2 := comp_isRealSeq h2 hN
  have hdomN : RELAT_1.dom Ns = NUMBERS.NAT := natSeq_dom hN
  have hadd_dom : RELAT_1.dom (VALUED_1.fadd seq1 seq2) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, seq_dom h1, seq_dom h2, inter_self]
  have hsub_dom : RELAT_1.dom (VALUED_1.fsub seq1 seq2) = NUMBERS.NAT := by
    rw [VALUED_1.th12, seq_dom h1, seq_dom h2, inter_self]
  have hmul_dom : RELAT_1.dom (VALUED_1.fmul seq1 seq2) = NUMBERS.NAT := by
    rw [VALUED_1.def4_dom, seq_dom h1, seq_dom h2, inter_self]
  have hc_add_dom : RELAT_1.dom (VALUED_1.fadd (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq2)) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, seq_dom hc1, seq_dom hc2, inter_self]
  have hc_sub_dom : RELAT_1.dom (VALUED_1.fsub (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq2)) = NUMBERS.NAT := by
    rw [VALUED_1.th12, seq_dom hc1, seq_dom hc2, inter_self]
  have hc_mul_dom : RELAT_1.dom (VALUED_1.fmul (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq2)) = NUMBERS.NAT := by
    rw [VALUED_1.def4_dom, seq_dom hc1, seq_dom hc2, inter_self]
  refine ⟨?_, ?_, ?_⟩
  · refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.fadd_isFunction seq1 seq2))
      (VALUED_1.fadd_isFunction _ _) ((RELAT_1.th27 (hadd_dom.symm ▸ pf_rng_sub hN.1)).trans (hdomN.trans hc_add_dom.symm)) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := hdomN ▸ (RELAT_1.th27 (hadd_dom.symm ▸ pf_rng_sub hN.1)) ▸ hn
    have hNn : FUNCT_1.apply Ns n ∈ NUMBERS.NAT := FUNCT_2.th5 hN NAT_nonempty hnN
    rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.fadd_isFunction seq1 seq2).2 (hdomN.symm ▸ hnN),
      VALUED_1.def1_apply (hadd_dom.symm ▸ hNn), VALUED_1.def1_apply (hc_add_dom.symm ▸ hnN),
      FUNCT_1.th13 hN.1.1.2 h1.1.1.2 (hdomN.symm ▸ hnN), FUNCT_1.th13 hN.1.1.2 h2.1.1.2 (hdomN.symm ▸ hnN)]
  · refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.fsub_isFunction seq1 seq2))
      (VALUED_1.fsub_isFunction _ _) ((RELAT_1.th27 (hsub_dom.symm ▸ pf_rng_sub hN.1)).trans (hdomN.trans hc_sub_dom.symm)) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := hdomN ▸ (RELAT_1.th27 (hsub_dom.symm ▸ pf_rng_sub hN.1)) ▸ hn
    have hNn : FUNCT_1.apply Ns n ∈ NUMBERS.NAT := FUNCT_2.th5 hN NAT_nonempty hnN
    rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.fsub_isFunction seq1 seq2).2 (hdomN.symm ▸ hnN),
      VALUED_1.th13 h2.1.1 (pf_complexValued h2.1) (hsub_dom.symm ▸ hNn), VALUED_1.th13 hc2.1.1 (pf_complexValued hc2.1) (hc_sub_dom.symm ▸ hnN),
      FUNCT_1.th13 hN.1.1.2 h1.1.1.2 (hdomN.symm ▸ hnN), FUNCT_1.th13 hN.1.1.2 h2.1.1.2 (hdomN.symm ▸ hnN)]
  · refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.fmul_isFunction seq1 seq2))
      (VALUED_1.fmul_isFunction _ _) ((RELAT_1.th27 (hmul_dom.symm ▸ pf_rng_sub hN.1)).trans (hdomN.trans hc_mul_dom.symm)) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := hdomN ▸ (RELAT_1.th27 (hmul_dom.symm ▸ pf_rng_sub hN.1)) ▸ hn
    have hNn : FUNCT_1.apply Ns n ∈ NUMBERS.NAT := FUNCT_2.th5 hN NAT_nonempty hnN
    rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.fmul_isFunction seq1 seq2).2 (hdomN.symm ▸ hnN),
      VALUED_1.def4_apply (hmul_dom.symm ▸ hNn), VALUED_1.def4_apply (hc_mul_dom.symm ▸ hnN),
      FUNCT_1.th13 hN.1.1.2 h1.1.1.2 (hdomN.symm ▸ hnN), FUNCT_1.th13 hN.1.1.2 h2.1.1.2 (hdomN.symm ▸ hnN)]

/-- `RFUNCT_2:3` (`Th3`): `(p (#) seq) * Ns = p (#) (seq * Ns)`. -/
theorem th3 {p seq Ns : TarskiSet.{u}} (hp : XREAL_0.isReal p)
    (hs : SEQ_1.isRealSequence seq) (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    RELAT_1.comp Ns (VALUED_1.smul p seq) = VALUED_1.smul p (RELAT_1.comp Ns seq) := by
  have hc := comp_isRealSeq hs hN
  have hdomN := natSeq_dom hN
  have hsd : RELAT_1.dom (VALUED_1.smul p seq) = NUMBERS.NAT := by rw [VALUED_1.def5_dom, seq_dom hs]
  have hcd : RELAT_1.dom (VALUED_1.smul p (RELAT_1.comp Ns seq)) = NUMBERS.NAT := by rw [VALUED_1.def5_dom, seq_dom hc]
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.smul_isFunction p seq))
    (VALUED_1.smul_isFunction p _) ((RELAT_1.th27 (hsd.symm ▸ pf_rng_sub hN.1)).trans (hdomN.trans hcd.symm)) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdomN ▸ (RELAT_1.th27 (hsd.symm ▸ pf_rng_sub hN.1)) ▸ hn
  rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.smul_isFunction p seq).2 (hdomN.symm ▸ hnN),
    VALUED_1.th6 (rc hp), VALUED_1.th6 (rc hp), FUNCT_1.th13 hN.1.1.2 hs.1.1.2 (hdomN.symm ▸ hnN)]

/-- `RFUNCT_2:4`: `(-seq) * Ns = -(seq * Ns)` and `(abs seq) * Ns = abs (seq * Ns)`. -/
theorem th4 {seq Ns : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    RELAT_1.comp Ns (VALUED_1.fneg seq) = VALUED_1.fneg (RELAT_1.comp Ns seq) ∧
    RELAT_1.comp Ns (VALUED_1.fabs seq) = VALUED_1.fabs (RELAT_1.comp Ns seq) := by
  have hc := comp_isRealSeq hs hN
  have hdomN := natSeq_dom hN
  refine ⟨th3 neg_one_isReal hs hN, ?_⟩
  have had : RELAT_1.dom (VALUED_1.fabs seq) = NUMBERS.NAT := by rw [VALUED_1.def11_dom, seq_dom hs]
  have hcd : RELAT_1.dom (VALUED_1.fabs (RELAT_1.comp Ns seq)) = NUMBERS.NAT := by rw [VALUED_1.def11_dom, seq_dom hc]
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.fabs_isFunction seq))
    (VALUED_1.fabs_isFunction _) ((RELAT_1.th27 (had.symm ▸ pf_rng_sub hN.1)).trans (hdomN.trans hcd.symm)) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdomN ▸ (RELAT_1.th27 (had.symm ▸ pf_rng_sub hN.1)) ▸ hn
  have hNn : FUNCT_1.apply Ns n ∈ NUMBERS.NAT := FUNCT_2.th5 hN NAT_nonempty hnN
  rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.fabs_isFunction seq).2 (hdomN.symm ▸ hnN),
    VALUED_1.def11_apply (had.symm ▸ hNn), VALUED_1.def11_apply (hcd.symm ▸ hnN),
    FUNCT_1.th13 hN.1.1.2 hs.1.1.2 (hdomN.symm ▸ hnN)]

/-- `RFUNCT_2:5` (`Th5`): `(seq * Ns)" = (seq") * Ns`. -/
theorem th5 {seq Ns : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    VALUED_1.finv (RELAT_1.comp Ns seq) = RELAT_1.comp Ns (VALUED_1.finv seq) := by
  have hc := comp_isRealSeq hs hN
  have hdomN := natSeq_dom hN
  have hid : RELAT_1.dom (VALUED_1.finv seq) = NUMBERS.NAT := by rw [VALUED_1.def7_dom, seq_dom hs]
  have hcd : RELAT_1.dom (VALUED_1.finv (RELAT_1.comp Ns seq)) = NUMBERS.NAT := by rw [VALUED_1.def7_dom, seq_dom hc]
  refine FUNCT_1.th2 (VALUED_1.finv_isFunction _) (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.finv_isFunction seq))
    (hcd.trans ((RELAT_1.th27 (hid.symm ▸ pf_rng_sub hN.1)).trans hdomN).symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hcd ▸ hn
  have hNn : FUNCT_1.apply Ns n ∈ NUMBERS.NAT := FUNCT_2.th5 hN NAT_nonempty hnN
  rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.finv_isFunction seq).2 (hdomN.symm ▸ hnN),
    VALUED_1.def7_apply (hcd.symm ▸ hnN), VALUED_1.def7_apply (hid.symm ▸ hNn),
    FUNCT_1.th13 hN.1.1.2 hs.1.1.2 (hdomN.symm ▸ hnN)]

/-- `RFUNCT_2:6`: `(seq1 /" seq) * Ns = (seq1 * Ns) /" (seq * Ns)`. -/
theorem th6 {seq1 seq Ns : TarskiSet.{u}}
    (h1 : SEQ_1.isRealSequence seq1) (hs : SEQ_1.isRealSequence seq)
    (hN : FUNCT_2.isFunctionOf Ns NUMBERS.NAT NUMBERS.NAT) :
    RELAT_1.comp Ns (VALUED_1.fdiv seq1 seq) =
      VALUED_1.fdiv (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq) := by
  have hc1 := comp_isRealSeq h1 hN
  have hc := comp_isRealSeq hs hN
  have hdomN := natSeq_dom hN
  have hdd : RELAT_1.dom (VALUED_1.fdiv seq1 seq) = NUMBERS.NAT := by
    rw [VALUED_1.th16, seq_dom h1, seq_dom hs, inter_self]
  have hcd : RELAT_1.dom (VALUED_1.fdiv (RELAT_1.comp Ns seq1) (RELAT_1.comp Ns seq)) = NUMBERS.NAT := by
    rw [VALUED_1.th16, seq_dom hc1, seq_dom hc, inter_self]
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hN.1.1 (VALUED_1.fdiv_isFunction seq1 seq))
    (VALUED_1.fdiv_isFunction _ _) ((RELAT_1.th27 (hdd.symm ▸ pf_rng_sub hN.1)).trans (hdomN.trans hcd.symm)) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdomN ▸ (RELAT_1.th27 (hdd.symm ▸ pf_rng_sub hN.1)) ▸ hn
  have hNn : FUNCT_1.apply Ns n ∈ NUMBERS.NAT := FUNCT_2.th5 hN NAT_nonempty hnN
  rw [FUNCT_1.th13 hN.1.1.2 (VALUED_1.fdiv_isFunction seq1 seq).2 (hdomN.symm ▸ hnN),
    VALUED_1.th17 h1.1.1 (pf_complexValued h1.1) hs.1.1 (pf_complexValued hs.1) (FUNCT_1.apply Ns n),
    VALUED_1.th17 hc1.1.1 (pf_complexValued hc1.1) hc.1.1 (pf_complexValued hc.1) n,
    FUNCT_1.th13 hN.1.1.2 h1.1.1.2 (hdomN.symm ▸ hnN), FUNCT_1.th13 hN.1.1.2 hs.1.1.2 (hdomN.symm ▸ hnN)]

/-- `RFUNCT_2:7`: if `seq` is convergent and `∀ n, seq.n ≤ 0`, then `lim seq ≤ 0`. -/
theorem th7 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hconv : COMSEQ_2.isConvergent seq) (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ ∅) :
    SEQ_2.lim seq ≤ᵉ ∅ := by
  obtain ⟨z, hz, happ⟩ := FUNCT_2.sch_LambdaD NUMBERS.NAT NUMBERS.REAL NAT_nonempty REAL_nonempty (fun _ => ∅) (fun _ _ => zero_isReal)
  have hconst : FUNCT_1.isConstant z := fun x y hx hy => by
    rw [happ x ((seq_dom hz) ▸ hx), happ y ((seq_dom hz) ▸ hy)]
  obtain ⟨hzc, hzlim⟩ := SEQ_4.th25 hz hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, happ ∅ NUMBERS.zero_mem_NAT⟩)
  rw [← hzlim]
  exact SEQ_2.th18 hs hz hconv hzc fun n hn => by rw [happ n hn]; exact hle n hn

-- ============================================================================
-- Composition of PartFuncs with sequences `h /* seq` (Th8–Th16)
-- ============================================================================

/-- `RFUNCT_2:8` (`Th8`): `(h1 + h2)/*seq = h1/*seq + h2/*seq`, and likewise for `-` and `(#)`. -/
theorem th8 {W h1 h2 seq : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh1 : PARTFUN1.isPartFunc h1 W NUMBERS.REAL) (hh2 : PARTFUN1.isPartFunc h2 W NUMBERS.REAL)
    (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom h1 ∩ RELAT_1.dom h2) :
    FUNCT_2.composeAlong (VALUED_1.fadd h1 h2) seq = VALUED_1.fadd (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq) ∧
    FUNCT_2.composeAlong (VALUED_1.fsub h1 h2) seq = VALUED_1.fsub (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq) ∧
    FUNCT_2.composeAlong (VALUED_1.fmul h1 h2) seq = VALUED_1.fmul (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq) := by
  have hdomS : RELAT_1.dom seq = NUMBERS.NAT := hs.2.1 hW
  have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom h1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
  have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom h2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
  have h1d : RELAT_1.dom (FUNCT_2.composeAlong h1 seq) = NUMBERS.NAT := (RELAT_1.th27 hr1).trans hdomS
  have h2d : RELAT_1.dom (FUNCT_2.composeAlong h2 seq) = NUMBERS.NAT := (RELAT_1.th27 hr2).trans hdomS
  refine ⟨?_, ?_, ?_⟩
  · have hdl : RELAT_1.dom (FUNCT_2.composeAlong (VALUED_1.fadd h1 h2) seq) = NUMBERS.NAT :=
      (RELAT_1.th27 (by rw [VALUED_1.def1_dom]; exact hrng)).trans hdomS
    have hdr : RELAT_1.dom (VALUED_1.fadd (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq)) = NUMBERS.NAT := by
      rw [VALUED_1.def1_dom, h1d, h2d, inter_self]
    refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hs.1.1 (VALUED_1.fadd_isFunction h1 h2))
      (VALUED_1.fadd_isFunction _ _) (hdl.trans hdr.symm) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
    have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom h1 ∩ RELAT_1.dom h2 :=
      hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
    unfold FUNCT_2.composeAlong
    rw [FUNCT_1.th13 hs.1.1.2 (VALUED_1.fadd_isFunction h1 h2).2 (hdomS.symm ▸ hnN),
      VALUED_1.def1_apply (VALUED_1.def1_dom h1 h2 ▸ hsn), VALUED_1.def1_apply (hdr.symm ▸ hnN),
      FUNCT_1.th13 hs.1.1.2 hh1.1.2 (hdomS.symm ▸ hnN), FUNCT_1.th13 hs.1.1.2 hh2.1.2 (hdomS.symm ▸ hnN)]
  · have hdl : RELAT_1.dom (FUNCT_2.composeAlong (VALUED_1.fsub h1 h2) seq) = NUMBERS.NAT :=
      (RELAT_1.th27 (by rw [VALUED_1.th12]; exact hrng)).trans hdomS
    have hdr : RELAT_1.dom (VALUED_1.fsub (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq)) = NUMBERS.NAT := by
      rw [VALUED_1.th12, h1d, h2d, inter_self]
    refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hs.1.1 (VALUED_1.fsub_isFunction h1 h2))
      (VALUED_1.fsub_isFunction _ _) (hdl.trans hdr.symm) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
    have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom h1 ∩ RELAT_1.dom h2 :=
      hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
    unfold FUNCT_2.composeAlong
    rw [FUNCT_1.th13 hs.1.1.2 (VALUED_1.fsub_isFunction h1 h2).2 (hdomS.symm ▸ hnN),
      VALUED_1.th13 hh2.1 (pf_complexValued hh2) (VALUED_1.th12 h1 h2 ▸ hsn), VALUED_1.th13 (FUNCT_1.comp_isFunction hs.1.1 hh2.1) (fun z hz => rc (pf_rng_sub hh2 z (RELAT_1.th26 z hz))) (hdr.symm ▸ hnN),
      FUNCT_1.th13 hs.1.1.2 hh1.1.2 (hdomS.symm ▸ hnN), FUNCT_1.th13 hs.1.1.2 hh2.1.2 (hdomS.symm ▸ hnN)]
  · have hdl : RELAT_1.dom (FUNCT_2.composeAlong (VALUED_1.fmul h1 h2) seq) = NUMBERS.NAT :=
      (RELAT_1.th27 (by rw [VALUED_1.def4_dom]; exact hrng)).trans hdomS
    have hdr : RELAT_1.dom (VALUED_1.fmul (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq)) = NUMBERS.NAT := by
      rw [VALUED_1.def4_dom, h1d, h2d, inter_self]
    refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hs.1.1 (VALUED_1.fmul_isFunction h1 h2))
      (VALUED_1.fmul_isFunction _ _) (hdl.trans hdr.symm) fun n hn => ?_
    have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
    have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom h1 ∩ RELAT_1.dom h2 :=
      hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
    unfold FUNCT_2.composeAlong
    rw [FUNCT_1.th13 hs.1.1.2 (VALUED_1.fmul_isFunction h1 h2).2 (hdomS.symm ▸ hnN),
      VALUED_1.def4_apply (VALUED_1.def4_dom h1 h2 ▸ hsn), VALUED_1.def4_apply (hdr.symm ▸ hnN),
      FUNCT_1.th13 hs.1.1.2 hh1.1.2 (hdomS.symm ▸ hnN), FUNCT_1.th13 hs.1.1.2 hh2.1.2 (hdomS.symm ▸ hnN)]

/-- `RFUNCT_2:9` (`Th9`): `(r (#) h) /* seq = r (#) (h /* seq)`. -/
theorem th9 {W h seq r : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hr : XREAL_0.isReal r) (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom h) :
    FUNCT_2.composeAlong (VALUED_1.smul r h) seq = VALUED_1.smul r (FUNCT_2.composeAlong h seq) := by
  have hdomS := hs.2.1 hW
  have hdl : RELAT_1.dom (FUNCT_2.composeAlong (VALUED_1.smul r h) seq) = NUMBERS.NAT :=
    (RELAT_1.th27 (by rw [VALUED_1.def5_dom]; exact hrng)).trans hdomS
  have hdr : RELAT_1.dom (VALUED_1.smul r (FUNCT_2.composeAlong h seq)) = NUMBERS.NAT := by
    rw [VALUED_1.def5_dom]; exact (RELAT_1.th27 hrng).trans hdomS
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hs.1.1 (VALUED_1.smul_isFunction r h))
    (VALUED_1.smul_isFunction r _) (hdl.trans hdr.symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
  unfold FUNCT_2.composeAlong
  rw [FUNCT_1.th13 hs.1.1.2 (VALUED_1.smul_isFunction r h).2 (hdomS.symm ▸ hnN),
    VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr), FUNCT_1.th13 hs.1.1.2 hh.1.2 (hdomS.symm ▸ hnN)]

/-- `RFUNCT_2:10`: `abs (h /* seq) = (abs h) /* seq` and `-(h /* seq) = (-h) /* seq`. -/
theorem th10 {W h seq : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom h) :
    VALUED_1.fabs (FUNCT_2.composeAlong h seq) = FUNCT_2.composeAlong (VALUED_1.fabs h) seq ∧
    VALUED_1.fneg (FUNCT_2.composeAlong h seq) = FUNCT_2.composeAlong (VALUED_1.fneg h) seq := by
  have hdomS := hs.2.1 hW
  refine ⟨?_, (th9 hW hh hs neg_one_isReal hrng).symm⟩
  have hdl : RELAT_1.dom (VALUED_1.fabs (FUNCT_2.composeAlong h seq)) = NUMBERS.NAT := by
    rw [VALUED_1.def11_dom]; exact (RELAT_1.th27 hrng).trans hdomS
  have hdr : RELAT_1.dom (FUNCT_2.composeAlong (VALUED_1.fabs h) seq) = NUMBERS.NAT :=
    (RELAT_1.th27 (by rw [VALUED_1.def11_dom]; exact hrng)).trans hdomS
  refine FUNCT_1.th2 (VALUED_1.fabs_isFunction _) (FUNCT_1.comp_isFunction hs.1.1 (VALUED_1.fabs_isFunction h))
    (hdl.trans hdr.symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
  have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom h :=
    hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
  unfold FUNCT_2.composeAlong
  rw [FUNCT_1.th13 hs.1.1.2 (VALUED_1.fabs_isFunction h).2 (hdomS.symm ▸ hnN),
    VALUED_1.def11_apply (hdl.symm ▸ hnN), VALUED_1.def11_apply (VALUED_1.def11_dom h ▸ hsn),
    FUNCT_1.th13 hs.1.1.2 hh.1.2 (hdomS.symm ▸ hnN)]

/-- `RFUNCT_2:11`: `rng seq ⊆ dom (h^)` implies `h /* seq` is non-zero. -/
theorem th11 {W h seq : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom (RFUNCT_1.pinv h)) :
    SEQ_1.isNonZero (FUNCT_2.composeAlong h seq) := by
  have hdomS := hs.2.1 hW
  have hrng_h : RELAT_1.rng seq ⊆ RELAT_1.dom h := fun x hx =>
    ((XBOOLE_0.def5 _ _ _).mp (RFUNCT_1.def2_dom h ▸ hrng x hx)).1
  have hdomC : RELAT_1.dom (FUNCT_2.composeAlong h seq) = NUMBERS.NAT := (RELAT_1.th27 hrng_h).trans hdomS
  intro h0
  obtain ⟨n, hn, hval⟩ := (FUNCT_1.def3 (FUNCT_1.comp_isFunction hs.1.1 hh.1).2).mp h0
  have hnN : n ∈ NUMBERS.NAT := hdomC ▸ hn
  rw [FUNCT_1.th13 hs.1.1.2 hh.1.2 (hdomS.symm ▸ hnN)] at hval
  have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom (RFUNCT_1.pinv h) :=
    hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
  rw [RFUNCT_1.def2_dom, XBOOLE_0.def5] at hsn
  exact hsn.2 ((RELAT_1.def14 _ _ _).mpr ⟨∅, (FUNCT_1.th1 hh.1.2).mpr ⟨hsn.1, hval⟩, (TARSKI.def1 _ _).mpr rfl⟩)

/-- `RFUNCT_2:12`: `rng seq ⊆ dom (h^)` implies `(h^) /* seq = (h /* seq)"`. -/
theorem th12 {W h seq : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom (RFUNCT_1.pinv h)) :
    FUNCT_2.composeAlong (RFUNCT_1.pinv h) seq = VALUED_1.finv (FUNCT_2.composeAlong h seq) := by
  have hdomS := hs.2.1 hW
  have hrng_h : RELAT_1.rng seq ⊆ RELAT_1.dom h := fun x hx =>
    ((XBOOLE_0.def5 _ _ _).mp (RFUNCT_1.def2_dom h ▸ hrng x hx)).1
  have hdl : RELAT_1.dom (FUNCT_2.composeAlong (RFUNCT_1.pinv h) seq) = NUMBERS.NAT :=
    (RELAT_1.th27 hrng).trans hdomS
  have hdr : RELAT_1.dom (VALUED_1.finv (FUNCT_2.composeAlong h seq)) = NUMBERS.NAT := by
    rw [VALUED_1.def7_dom]; exact (RELAT_1.th27 hrng_h).trans hdomS
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hs.1.1 (RFUNCT_1.pinv_isFunction h))
    (VALUED_1.finv_isFunction _) (hdl.trans hdr.symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
  have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom (RFUNCT_1.pinv h) :=
    hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
  unfold FUNCT_2.composeAlong
  rw [FUNCT_1.th13 hs.1.1.2 (RFUNCT_1.pinv_isFunction h).2 (hdomS.symm ▸ hnN),
    RFUNCT_1.def2_apply hsn, VALUED_1.def7_apply (hdr.symm ▸ hnN),
    FUNCT_1.th13 hs.1.1.2 hh.1.2 (hdomS.symm ▸ hnN)]

/-- `RFUNCT_2:13`: total `h1, h2` satisfy `(h1 + h2)/*seq = h1/*seq + h2/*seq`, etc. -/
theorem th13 {W h1 h2 seq : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh1 : PARTFUN1.isPartFunc h1 W NUMBERS.REAL) (hh2 : PARTFUN1.isPartFunc h2 W NUMBERS.REAL)
    (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (ht1 : PARTFUN1.isTotal h1 W) (ht2 : PARTFUN1.isTotal h2 W) :
    FUNCT_2.composeAlong (VALUED_1.fadd h1 h2) seq = VALUED_1.fadd (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq) ∧
    FUNCT_2.composeAlong (VALUED_1.fsub h1 h2) seq = VALUED_1.fsub (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq) ∧
    FUNCT_2.composeAlong (VALUED_1.fmul h1 h2) seq = VALUED_1.fmul (FUNCT_2.composeAlong h1 seq) (FUNCT_2.composeAlong h2 seq) :=
  th8 hW hh1 hh2 hs fun x hx => (XBOOLE_0.def4 _ _ _).mpr ⟨ht1.symm ▸ pf_rng_sub hs.1 x hx, ht2.symm ▸ pf_rng_sub hs.1 x hx⟩

/-- `RFUNCT_2:14`: total `h` satisfies `(r (#) h) /* seq = r (#) (h /* seq)`. -/
theorem th14 {W h seq r : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hr : XREAL_0.isReal r) (ht : PARTFUN1.isTotal h W) :
    FUNCT_2.composeAlong (VALUED_1.smul r h) seq = VALUED_1.smul r (FUNCT_2.composeAlong h seq) :=
  th9 hW hh hs hr fun x hx => ht.symm ▸ pf_rng_sub hs.1 x hx

/-- `RFUNCT_2:15`: `rng seq ⊆ dom (h | X)` implies `abs ((h | X) /* seq) = ((abs h) | X) /* seq`. -/
theorem th15 {W h seq X : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom (RELAT_1.restrict h X)) :
    VALUED_1.fabs (FUNCT_2.composeAlong (RELAT_1.restrict h X) seq) =
      FUNCT_2.composeAlong (RELAT_1.restrict (VALUED_1.fabs h) X) seq := by
  have hdomS := hs.2.1 hW
  have hdl : RELAT_1.dom (VALUED_1.fabs (FUNCT_2.composeAlong (RELAT_1.restrict h X) seq)) = NUMBERS.NAT := by
    rw [VALUED_1.def11_dom]; exact (RELAT_1.th27 hrng).trans hdomS
  have hrng' : RELAT_1.rng seq ⊆ RELAT_1.dom (RELAT_1.restrict (VALUED_1.fabs h) X) := by
    rw [RELAT_1.th61, VALUED_1.def11_dom, ← RELAT_1.th61]; exact hrng
  have hdr : RELAT_1.dom (FUNCT_2.composeAlong (RELAT_1.restrict (VALUED_1.fabs h) X) seq) = NUMBERS.NAT :=
    (RELAT_1.th27 hrng').trans hdomS
  refine FUNCT_1.th2 (VALUED_1.fabs_isFunction _)
    (FUNCT_1.comp_isFunction hs.1.1 (FUNCT_1.restrict_isFunction (VALUED_1.fabs_isFunction h)))
    (hdl.trans hdr.symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
  have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom h ∩ X :=
    RELAT_1.th61 ▸ hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
  obtain ⟨hsn_d, hsn_X⟩ := (XBOOLE_0.def4 _ _ _).mp hsn
  unfold FUNCT_2.composeAlong
  rw [VALUED_1.def11_apply (hdl.symm ▸ hnN),
    FUNCT_1.th13 hs.1.1.2 (FUNCT_1.restrict_isFunction hh.1).2 (hdomS.symm ▸ hnN),
    FUNCT_1.th13 hs.1.1.2 (FUNCT_1.restrict_isFunction (VALUED_1.fabs_isFunction h)).2 (hdomS.symm ▸ hnN),
    FUNCT_1.th49 hh.1.2 hsn_X, FUNCT_1.th49 (VALUED_1.fabs_isFunction h).2 hsn_X,
    VALUED_1.def11_apply (VALUED_1.def11_dom h ▸ hsn_d)]

/-- `RFUNCT_2:16`: `rng seq ⊆ dom (h | X) ∧ h"{0} = ∅` implies `((h^) | X) /* seq = ((h | X) /* seq)"`. -/
theorem th16 {W h seq X : TarskiSet.{u}} (hW : W ≠ ∅)
    (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL) (hs : FUNCT_2.isFunctionOf seq NUMBERS.NAT W)
    (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom (RELAT_1.restrict h X))
    (hnz : RELAT_1.invimage h (TARSKI.singleton (∅ : TarskiSet.{u})) = ∅) :
    FUNCT_2.composeAlong (RELAT_1.restrict (RFUNCT_1.pinv h) X) seq =
      VALUED_1.finv (FUNCT_2.composeAlong (RELAT_1.restrict h X) seq) := by
  have hdomS := hs.2.1 hW
  have hpinv_dom : RELAT_1.dom (RFUNCT_1.pinv h) = RELAT_1.dom h := by
    rw [RFUNCT_1.def2_dom, hnz]; apply TARSKI.th1; intro z; rw [XBOOLE_0.def5]
    exact ⟨fun h => h.1, fun h => ⟨h, (XBOOLE_0.empty_iff z).mp⟩⟩
  have hrng' : RELAT_1.rng seq ⊆ RELAT_1.dom (RELAT_1.restrict (RFUNCT_1.pinv h) X) := by
    rw [RELAT_1.th61, hpinv_dom, ← RELAT_1.th61]; exact hrng
  have hdl : RELAT_1.dom (FUNCT_2.composeAlong (RELAT_1.restrict (RFUNCT_1.pinv h) X) seq) = NUMBERS.NAT :=
    (RELAT_1.th27 hrng').trans hdomS
  have hdr : RELAT_1.dom (VALUED_1.finv (FUNCT_2.composeAlong (RELAT_1.restrict h X) seq)) = NUMBERS.NAT := by
    rw [VALUED_1.def7_dom]; exact (RELAT_1.th27 hrng).trans hdomS
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hs.1.1 (FUNCT_1.restrict_isFunction (RFUNCT_1.pinv_isFunction h)))
    (VALUED_1.finv_isFunction _) (hdl.trans hdr.symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := hdl ▸ hn
  have hsn : FUNCT_1.apply seq n ∈ RELAT_1.dom h ∩ X :=
    RELAT_1.th61 ▸ hrng _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hdomS.symm ▸ hnN, rfl⟩)
  obtain ⟨hsn_d, hsn_X⟩ := (XBOOLE_0.def4 _ _ _).mp hsn
  unfold FUNCT_2.composeAlong
  rw [FUNCT_1.th13 hs.1.1.2 (FUNCT_1.restrict_isFunction (RFUNCT_1.pinv_isFunction h)).2 (hdomS.symm ▸ hnN),
    FUNCT_1.th49 (RFUNCT_1.pinv_isFunction h).2 hsn_X, RFUNCT_1.def2_apply (hpinv_dom.symm ▸ hsn_d),
    VALUED_1.def7_apply (hdr.symm ▸ hnN),
    FUNCT_1.th13 hs.1.1.2 (FUNCT_1.restrict_isFunction hh.1).2 (hdomS.symm ▸ hnN),
    FUNCT_1.th49 hh.1.2 hsn_X]

-- ============================================================================
-- Inverse of restriction and constant functions (Reg, Th17–Th19)
-- ============================================================================

/-- Registration (`RFUNCT_2` before `Th17`): `f | Z` is one-to-one whenever `f` is one-to-one. -/
theorem restrict_isOneToOne {f Z : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hinj : FUNCT_1.isOneToOne f) : FUNCT_1.isOneToOne (RELAT_1.restrict f Z) :=
  FUNCT_1.th52 hf.2 hinj

/-- `RFUNCT_2:17`: for one-to-one `h`, `(h | X)" = (h") | (h.:X)`. -/
theorem th17 {h X : TarskiSet.{u}} (hh : FUNCT_1.isFunction h) (hinj : FUNCT_1.isOneToOne h) :
    FUNCT_1.inv (RELAT_1.restrict h X) = RELAT_1.restrict (FUNCT_1.inv h) (RELAT_1.image h X) := by
  have h1 : FUNCT_1.isFunction (FUNCT_1.inv (RELAT_1.restrict h X)) :=
    FUNCT_1.inv_isFunction (FUNCT_1.restrict_isFunction hh) (restrict_isOneToOne hh hinj)
  have h2 : FUNCT_1.isFunction (RELAT_1.restrict (FUNCT_1.inv h) (RELAT_1.image h X)) :=
    FUNCT_1.restrict_isFunction (FUNCT_1.inv_isFunction hh hinj)
  have hdom : RELAT_1.dom (FUNCT_1.inv (RELAT_1.restrict h X)) =
      RELAT_1.dom (RELAT_1.restrict (FUNCT_1.inv h) (RELAT_1.image h X)) := by
    rw [RELAT_1.th61, ← (FUNCT_1.th33 hinj).1, ← (FUNCT_1.th33 (restrict_isOneToOne hh hinj)).1,
      RELAT_1.th115, XBOOLE_0.inter_comm, XBOOLE_1.th28 (RELAT_1.th111 (R := h) (X := X))]
  refine FUNCT_1.th2 h1 h2 hdom fun y hy => ?_
  have hy_img : y ∈ RELAT_1.image h X := by
    rw [← (FUNCT_1.th33 (restrict_isOneToOne hh hinj)).1, RELAT_1.th115] at hy; exact hy
  obtain ⟨x, hxd, hxX, hyx⟩ := (FUNCT_1.def6 hh.2).mp hy_img
  have hx_rd : x ∈ RELAT_1.dom (RELAT_1.restrict h X) :=
    RELAT_1.th61.symm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, hxX⟩
  have hy_r : y = FUNCT_1.apply (RELAT_1.restrict h X) x := by
    rw [FUNCT_1.th49 hh.2 hxX]; exact hyx
  rw [FUNCT_1.th49 (FUNCT_1.inv_isFunction hh hinj).2 hy_img, hy_r,
    (FUNCT_1.th34 (FUNCT_1.restrict_isFunction hh) (restrict_isOneToOne hh hinj) hx_rd).1,
    ← hy_r, hyx, (FUNCT_1.th34 hh hinj hxd).1]

/-- `RFUNCT_2:18` (`Th18`): if `rng h` is real-bounded and `upperBound (rng h) = lowerBound (rng h)`,
    then `h` is constant. -/
theorem th18 {W h : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL)
    (_hb : XXREAL_2.isRealBounded (RELAT_1.rng h))
    (heq : SEQ_4.upperBound (RELAT_1.rng h) = SEQ_4.lowerBound (RELAT_1.rng h)) :
    FUNCT_1.isConstant h := by
  intro x y hx hy
  have hRe : MEMBERED.isExtRealMembered (RELAT_1.rng h) := fun z hz => re (pf_rng_sub hh z hz)
  have hfx := (FUNCT_1.def3 hh.1.2).mpr ⟨x, hx, rfl⟩
  have hfy := (FUNCT_1.def3 hh.1.2).mpr ⟨y, hy, rfl⟩
  have hx1 : FUNCT_1.apply h x = SEQ_4.lowerBound (RELAT_1.rng h) :=
    XXREAL_0.th1 (re (pf_apply_real hh hx)) (XXREAL_2.inf_isExtReal _)
      (heq ▸ XXREAL_2.th4 hRe hfx) (XXREAL_2.th3 hRe hfx)
  have hy1 : FUNCT_1.apply h y = SEQ_4.lowerBound (RELAT_1.rng h) :=
    XXREAL_0.th1 (re (pf_apply_real hh hy)) (XXREAL_2.inf_isExtReal _)
      (heq ▸ XXREAL_2.th4 hRe hfy) (XXREAL_2.th3 hRe hfy)
  exact hx1.trans hy1.symm

/-- `RFUNCT_2:19`: if `h.:Y` is real-bounded and `upperBound (h.:Y) = lowerBound (h.:Y)`,
    then `h | Y` is constant. -/
theorem th19 {W h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h W NUMBERS.REAL)
    (hb : XXREAL_2.isRealBounded (RELAT_1.image h Y))
    (heq : SEQ_4.upperBound (RELAT_1.image h Y) = SEQ_4.lowerBound (RELAT_1.image h Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict h Y) := by
  have hpf : PARTFUN1.isPartFunc (RELAT_1.restrict h Y) W NUMBERS.REAL :=
    mk_pf (FUNCT_1.restrict_isFunction hh.1)
      (fun x hx => pf_dom_sub hh x ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)).1)
      (fun y hy => pf_rng_sub hh y (RELAT_1.th111 (R := h) (X := Y) y (RELAT_1.th115 ▸ hy)))
  rw [← RELAT_1.th115] at hb heq
  exact th18 hpf hb heq

-- ============================================================================
-- Monotonicity redefinitions, Def5, and characterizations (Def1–Def5, Th20–Th31)
-- ============================================================================

/-- `RFUNCT_2:def 1` (redefinition): `h is increasing` for `PartFunc of REAL, REAL`. -/
theorem def1 {h : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isIncreasing h ↔
      ∀ r1 r2, r1 ∈ RELAT_1.dom h → r2 ∈ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r1 <ᵉ FUNCT_1.apply h r2 :=
  ⟨fun hi r1 r2 h1 h2 hlt => hi r1 r2 (re (pf_dom_sub hh r1 h1)) (re (pf_dom_sub hh r2 h2)) h1 h2 hlt,
   fun hi r1 r2 _ _ h1 h2 hlt => hi r1 r2 h1 h2 hlt⟩

/-- `RFUNCT_2:def 2` (redefinition): `h is decreasing` for `PartFunc of REAL, REAL`. -/
theorem def2 {h : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isDecreasing h ↔
      ∀ r1 r2, r1 ∈ RELAT_1.dom h → r2 ∈ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r2 <ᵉ FUNCT_1.apply h r1 :=
  ⟨fun hd r1 r2 h1 h2 hlt => hd r1 r2 (re (pf_dom_sub hh r1 h1)) (re (pf_dom_sub hh r2 h2)) h1 h2 hlt,
   fun hd r1 r2 _ _ h1 h2 hlt => hd r1 r2 h1 h2 hlt⟩

/-- `RFUNCT_2:def 3` (redefinition): `h is non-decreasing` for `PartFunc of REAL, REAL`. -/
theorem def3 {h : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonDecreasing h ↔
      ∀ r1 r2, r1 ∈ RELAT_1.dom h → r2 ∈ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r1 ≤ᵉ FUNCT_1.apply h r2 := by
  constructor
  · intro hnd r1 r2 h1 h2 hlt
    exact hnd r1 r2 (re (pf_dom_sub hh r1 h1)) (re (pf_dom_sub hh r2 h2)) h1 h2 hlt.1
  · intro hnd r1 r2 _ _ h1 h2 hle
    by_cases heq : r1 = r2
    · rw [heq]; exact XXREAL_0.le_refl (re (pf_apply_real hh h2))
    · exact hnd r1 r2 h1 h2 ⟨hle, heq⟩

/-- `RFUNCT_2:def 4` (redefinition): `h is non-increasing` for `PartFunc of REAL, REAL`. -/
theorem def4 {h : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonIncreasing h ↔
      ∀ r1 r2, r1 ∈ RELAT_1.dom h → r2 ∈ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r2 ≤ᵉ FUNCT_1.apply h r1 := by
  constructor
  · intro hni r1 r2 h1 h2 hlt
    exact hni r1 r2 (re (pf_dom_sub hh r1 h1)) (re (pf_dom_sub hh r2 h2)) h1 h2 hlt.1
  · intro hni r1 r2 _ _ h1 h2 hle
    by_cases heq : r1 = r2
    · rw [heq]; exact XXREAL_0.le_refl (re (pf_apply_real hh h2))
    · exact hni r1 r2 h1 h2 ⟨hle, heq⟩

private theorem restrict_pf {h Y : TarskiSet.{u}}
    (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    PARTFUN1.isPartFunc (RELAT_1.restrict h Y) NUMBERS.REAL NUMBERS.REAL :=
  mk_pf (FUNCT_1.restrict_isFunction hh.1)
    (fun x hx => pf_dom_sub hh x ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)).1)
    (fun y hy => pf_rng_sub hh y (RELAT_1.th111 (R := h) (X := Y) y (RELAT_1.th115 ▸ hy)))

/-- `RFUNCT_2:20` (`Th20`): characterization of `h | Y is increasing`. -/
theorem th20 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isIncreasing (RELAT_1.restrict h Y) ↔
      ∀ r1 r2, r1 ∈ Y ∩ RELAT_1.dom h → r2 ∈ Y ∩ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r1 <ᵉ FUNCT_1.apply h r2 := by
  rw [def1 (restrict_pf hh)]
  constructor
  · intro hi r1 r2 h1 h2 hlt
    have h1' : r1 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h1
    have h2' : r2 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h2
    have := hi r1 r2 h1' h2' hlt
    rwa [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1).1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2).1] at this
  · intro hi r1 r2 h1 h2 hlt
    have h1' : r1 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h1
    have h2' : r2 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h2
    rw [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1').1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2').1]
    exact hi r1 r2 h1' h2' hlt

/-- `RFUNCT_2:21` (`Th21`): characterization of `h | Y is decreasing`. -/
theorem th21 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isDecreasing (RELAT_1.restrict h Y) ↔
      ∀ r1 r2, r1 ∈ Y ∩ RELAT_1.dom h → r2 ∈ Y ∩ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r2 <ᵉ FUNCT_1.apply h r1 := by
  rw [def2 (restrict_pf hh)]
  constructor
  · intro hd r1 r2 h1 h2 hlt
    have h1' : r1 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h1
    have h2' : r2 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h2
    have := hd r1 r2 h1' h2' hlt
    rwa [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1).1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2).1] at this
  · intro hd r1 r2 h1 h2 hlt
    have h1' : r1 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h1
    have h2' : r2 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h2
    rw [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1').1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2').1]
    exact hd r1 r2 h1' h2' hlt

/-- `RFUNCT_2:22` (`Th22`): characterization of `h | Y is non-decreasing`. -/
theorem th22 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonDecreasing (RELAT_1.restrict h Y) ↔
      ∀ r1 r2, r1 ∈ Y ∩ RELAT_1.dom h → r2 ∈ Y ∩ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r1 ≤ᵉ FUNCT_1.apply h r2 := by
  rw [def3 (restrict_pf hh)]
  constructor
  · intro hnd r1 r2 h1 h2 hlt
    have h1' : r1 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h1
    have h2' : r2 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h2
    have := hnd r1 r2 h1' h2' hlt
    rwa [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1).1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2).1] at this
  · intro hnd r1 r2 h1 h2 hlt
    have h1' : r1 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h1
    have h2' : r2 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h2
    rw [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1').1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2').1]
    exact hnd r1 r2 h1' h2' hlt

/-- `RFUNCT_2:23` (`Th23`): characterization of `h | Y is non-increasing`. -/
theorem th23 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict h Y) ↔
      ∀ r1 r2, r1 ∈ Y ∩ RELAT_1.dom h → r2 ∈ Y ∩ RELAT_1.dom h → r1 <ᵉ r2 →
        FUNCT_1.apply h r2 ≤ᵉ FUNCT_1.apply h r1 := by
  rw [def4 (restrict_pf hh)]
  constructor
  · intro hni r1 r2 h1 h2 hlt
    have h1' : r1 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h1
    have h2' : r2 ∈ RELAT_1.dom (RELAT_1.restrict h Y) := by rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact h2
    have := hni r1 r2 h1' h2' hlt
    rwa [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1).1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2).1] at this
  · intro hni r1 r2 h1 h2 hlt
    have h1' : r1 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h1
    have h2' : r2 ∈ Y ∩ RELAT_1.dom h := by rw [XBOOLE_0.inter_comm, ← RELAT_1.th61]; exact h2
    rw [FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h1').1, FUNCT_1.th49 hh.1.2 ((XBOOLE_0.def4 _ _ _).mp h2').1]
    exact hni r1 r2 h1' h2' hlt

/-- `RFUNCT_2:def 5` (`Def5`): `h is monotone`. -/
def isMonotone (h : TarskiSet.{u}) : Prop :=
  VALUED_0.isNonDecreasing h ∨ VALUED_0.isNonIncreasing h

/-- Registration: `non-decreasing -> monotone`. -/
theorem nondec_isMonotone {h : TarskiSet.{u}} (hnd : VALUED_0.isNonDecreasing h) : isMonotone h :=
  Or.inl hnd

/-- Registration: `non-increasing -> monotone`. -/
theorem noninc_isMonotone {h : TarskiSet.{u}} (hni : VALUED_0.isNonIncreasing h) : isMonotone h :=
  Or.inr hni

/-- `RFUNCT_2:24` (`Th24`): `h | Y is non-decreasing ↔ (r1 ≤ r2 → h.r1 ≤ h.r2)`. -/
theorem th24 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonDecreasing (RELAT_1.restrict h Y) ↔
      ∀ r1 r2, r1 ∈ Y ∩ RELAT_1.dom h → r2 ∈ Y ∩ RELAT_1.dom h → r1 ≤ᵉ r2 →
        FUNCT_1.apply h r1 ≤ᵉ FUNCT_1.apply h r2 := by
  rw [th22 hh]
  constructor
  · intro hnd r1 r2 h1 h2 hle
    by_cases heq : r1 = r2
    · rw [heq]; exact XXREAL_0.le_refl (re (pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2))
    · exact hnd r1 r2 h1 h2 ⟨hle, heq⟩
  · intro hnd r1 r2 h1 h2 hlt; exact hnd r1 r2 h1 h2 hlt.1

/-- `RFUNCT_2:25` (`Th25`): `h | Y is non-increasing ↔ (r1 ≤ r2 → h.r2 ≤ h.r1)`. -/
theorem th25 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict h Y) ↔
      ∀ r1 r2, r1 ∈ Y ∩ RELAT_1.dom h → r2 ∈ Y ∩ RELAT_1.dom h → r1 ≤ᵉ r2 →
        FUNCT_1.apply h r2 ≤ᵉ FUNCT_1.apply h r1 := by
  rw [th23 hh]
  constructor
  · intro hni r1 r2 h1 h2 hle
    by_cases heq : r1 = r2
    · rw [heq]; exact XXREAL_0.le_refl (re (pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2))
    · exact hni r1 r2 h1 h2 ⟨hle, heq⟩
  · intro hni r1 r2 h1 h2 hlt; exact hni r1 r2 h1 h2 hlt.1

/-- Registration: `non-decreasing ∧ non-increasing -> constant` for `PartFunc of REAL, REAL`. -/
theorem nondec_noninc_isConstant {h : TarskiSet.{u}}
    (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hnd : VALUED_0.isNonDecreasing h) (hni : VALUED_0.isNonIncreasing h) : FUNCT_1.isConstant h := by
  intro x y hx hy
  have hxR := pf_dom_sub hh x hx
  have hyR := pf_dom_sub hh y hy
  rcases XXREAL_0.le_connected (re hxR) (re hyR) with hle | hle
  · exact le_antisymm_r (pf_apply_real hh hx) (pf_apply_real hh hy)
      (hnd x y (re hxR) (re hyR) hx hy hle) (hni x y (re hxR) (re hyR) hx hy hle)
  · exact le_antisymm_r (pf_apply_real hh hx) (pf_apply_real hh hy)
      (hni y x (re hyR) (re hxR) hy hx hle) (hnd y x (re hyR) (re hxR) hy hx hle)

/-- Registration: `constant -> non-increasing ∧ non-decreasing` for `PartFunc of REAL, REAL`. -/
theorem constant_isNonInc_NonDec {h : TarskiSet.{u}}
    (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hc : FUNCT_1.isConstant h) :
    VALUED_0.isNonIncreasing h ∧ VALUED_0.isNonDecreasing h :=
  ⟨fun x y _ _ hx hy _ => by rw [hc x y hx hy]; exact XXREAL_0.le_refl (re (pf_apply_real hh hy)),
   fun x y _ _ hx hy _ => by rw [hc x y hx hy]; exact XXREAL_0.le_refl (re (pf_apply_real hh hy))⟩

/-- Registration: existence of a trivial (`∅`) `PartFunc of REAL, REAL`. -/
theorem exists_trivial_partFunc :
    ∃ h : TarskiSet.{u}, PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL ∧ h = ∅ :=
  ⟨∅, PARTFUN1.empty_isPartFunc NUMBERS.REAL NUMBERS.REAL, rfl⟩

/-- Registrations: restriction preserves `increasing`, `decreasing`, `non-decreasing`, `non-increasing`. -/
theorem restrict_isIncreasing {h X : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hi : VALUED_0.isIncreasing h) : VALUED_0.isIncreasing (RELAT_1.restrict h X) :=
  (th20 hh).mpr fun r1 r2 h1 h2 hlt =>
    (def1 hh).mp hi r1 r2 ((XBOOLE_0.def4 _ _ _).mp h1).2 ((XBOOLE_0.def4 _ _ _).mp h2).2 hlt

theorem restrict_isDecreasing {h X : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hd : VALUED_0.isDecreasing h) : VALUED_0.isDecreasing (RELAT_1.restrict h X) :=
  (th21 hh).mpr fun r1 r2 h1 h2 hlt =>
    (def2 hh).mp hd r1 r2 ((XBOOLE_0.def4 _ _ _).mp h1).2 ((XBOOLE_0.def4 _ _ _).mp h2).2 hlt

theorem restrict_isNonDecreasing {h X : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hnd : VALUED_0.isNonDecreasing h) : VALUED_0.isNonDecreasing (RELAT_1.restrict h X) :=
  (th22 hh).mpr fun r1 r2 h1 h2 hlt =>
    (def3 hh).mp hnd r1 r2 ((XBOOLE_0.def4 _ _ _).mp h1).2 ((XBOOLE_0.def4 _ _ _).mp h2).2 hlt

theorem restrict_isNonIncreasing {h X : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hni : VALUED_0.isNonIncreasing h) : VALUED_0.isNonIncreasing (RELAT_1.restrict h X) :=
  (th23 hh).mpr fun r1 r2 h1 h2 hlt =>
    (def4 hh).mp hni r1 r2 ((XBOOLE_0.def4 _ _ _).mp h1).2 ((XBOOLE_0.def4 _ _ _).mp h2).2 hlt

/-- `RFUNCT_2:26`: if `Y misses dom h`, then `h | Y` is increasing, decreasing, non-decreasing,
    non-increasing, and monotone. -/
theorem th26 {h Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hmiss : XBOOLE_0.misses Y (RELAT_1.dom h)) :
    VALUED_0.isIncreasing (RELAT_1.restrict h Y) ∧ VALUED_0.isDecreasing (RELAT_1.restrict h Y) ∧
    VALUED_0.isNonDecreasing (RELAT_1.restrict h Y) ∧ VALUED_0.isNonIncreasing (RELAT_1.restrict h Y) ∧
    isMonotone (RELAT_1.restrict h Y) := by
  have hempty : ∀ r1, r1 ∈ Y ∩ RELAT_1.dom h → False := fun r1 h1 =>
    (XBOOLE_0.empty_iff r1).mp (hmiss ▸ h1)
  have hnd : VALUED_0.isNonDecreasing (RELAT_1.restrict h Y) :=
    (th22 hh).mpr fun r1 _ h1 => (hempty r1 h1).elim
  exact ⟨(th20 hh).mpr fun r1 _ h1 => (hempty r1 h1).elim,
    (th21 hh).mpr fun r1 _ h1 => (hempty r1 h1).elim,
    hnd, (th23 hh).mpr fun r1 _ h1 => (hempty r1 h1).elim, Or.inl hnd⟩

/-- `RFUNCT_2:27`: `h | Y` non-decreasing and `h | X` non-increasing implies `h | (Y ∩ X)` constant. -/
theorem th27 {h X Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hnd : VALUED_0.isNonDecreasing (RELAT_1.restrict h Y))
    (hni : VALUED_0.isNonIncreasing (RELAT_1.restrict h X)) :
    FUNCT_1.isConstant (RELAT_1.restrict h (Y ∩ X)) := by
  have hnd' : VALUED_0.isNonDecreasing (RELAT_1.restrict h (Y ∩ X)) :=
    (th22 hh).mpr fun r1 r2 h1 h2 hlt => by
      obtain ⟨h1YX, h1d⟩ := (XBOOLE_0.def4 _ _ _).mp h1
      obtain ⟨h2YX, h2d⟩ := (XBOOLE_0.def4 _ _ _).mp h2
      exact (th22 hh).mp hnd r1 r2 ((XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp h1YX).1, h1d⟩)
        ((XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp h2YX).1, h2d⟩) hlt
  have hni' : VALUED_0.isNonIncreasing (RELAT_1.restrict h (Y ∩ X)) :=
    (th23 hh).mpr fun r1 r2 h1 h2 hlt => by
      obtain ⟨h1YX, h1d⟩ := (XBOOLE_0.def4 _ _ _).mp h1
      obtain ⟨h2YX, h2d⟩ := (XBOOLE_0.def4 _ _ _).mp h2
      exact (th23 hh).mp hni r1 r2 ((XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp h1YX).2, h1d⟩)
        ((XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp h2YX).2, h2d⟩) hlt
  exact nondec_noninc_isConstant (restrict_pf hh) hnd' hni'

/-- `RFUNCT_2:28`: `X ⊆ Y ∧ h | Y is increasing → h | X is increasing`. -/
theorem th28 {h X Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hXY : X ⊆ Y) (hi : VALUED_0.isIncreasing (RELAT_1.restrict h Y)) :
    VALUED_0.isIncreasing (RELAT_1.restrict h X) :=
  (th20 hh).mpr fun r1 r2 h1 h2 hlt =>
    (th20 hh).mp hi r1 r2
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp h1).2⟩)
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h2).1, ((XBOOLE_0.def4 _ _ _).mp h2).2⟩) hlt

/-- `RFUNCT_2:29`: `X ⊆ Y ∧ h | Y is decreasing → h | X is decreasing`. -/
theorem th29 {h X Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hXY : X ⊆ Y) (hd : VALUED_0.isDecreasing (RELAT_1.restrict h Y)) :
    VALUED_0.isDecreasing (RELAT_1.restrict h X) :=
  (th21 hh).mpr fun r1 r2 h1 h2 hlt =>
    (th21 hh).mp hd r1 r2
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp h1).2⟩)
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h2).1, ((XBOOLE_0.def4 _ _ _).mp h2).2⟩) hlt

/-- `RFUNCT_2:30`: `X ⊆ Y ∧ h | Y is non-decreasing → h | X is non-decreasing`. -/
theorem th30 {h X Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hXY : X ⊆ Y) (hnd : VALUED_0.isNonDecreasing (RELAT_1.restrict h Y)) :
    VALUED_0.isNonDecreasing (RELAT_1.restrict h X) :=
  (th22 hh).mpr fun r1 r2 h1 h2 hlt =>
    (th22 hh).mp hnd r1 r2
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp h1).2⟩)
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h2).1, ((XBOOLE_0.def4 _ _ _).mp h2).2⟩) hlt

/-- `RFUNCT_2:31`: `X ⊆ Y ∧ h | Y is non-increasing → h | X is non-increasing`. -/
theorem th31 {h X Y : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hXY : X ⊆ Y) (hni : VALUED_0.isNonIncreasing (RELAT_1.restrict h Y)) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict h X) :=
  (th23 hh).mpr fun r1 r2 h1 h2 hlt =>
    (th23 hh).mp hni r1 r2
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp h1).2⟩)
      ((XBOOLE_0.def4 _ _ _).mpr ⟨hXY _ ((XBOOLE_0.def4 _ _ _).mp h2).1, ((XBOOLE_0.def4 _ _ _).mp h2).2⟩) hlt

-- ============================================================================
-- Scalar multiplication and addition of monotone functions (Th32–Th42)
-- ============================================================================

private theorem smul_pf {r h : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    PARTFUN1.isPartFunc (VALUED_1.smul r h) NUMBERS.REAL NUMBERS.REAL :=
  mk_pf (VALUED_1.smul_isFunction r h)
    (fun x hx => pf_dom_sub hh x (VALUED_1.def5_dom r h ▸ hx))
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.smul_isFunction r h).2).mp hy
      rw [VALUED_1.th6 (rc hr)]
      exact XREAL_0.mul_isReal hr (pf_apply_real hh (VALUED_1.def5_dom r h ▸ hx)))

private theorem fadd_pf {h1 h2 : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL) :
    PARTFUN1.isPartFunc (VALUED_1.fadd h1 h2) NUMBERS.REAL NUMBERS.REAL :=
  mk_pf (VALUED_1.fadd_isFunction h1 h2)
    (fun x hx => pf_dom_sub hh1 x ((XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom h1 h2 ▸ hx)).1)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fadd_isFunction h1 h2).2).mp hy
      rw [VALUED_1.def1_apply hx]
      obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom h1 h2 ▸ hx)
      exact XREAL_0.add_isReal (pf_apply_real hh1 hx1) (pf_apply_real hh2 hx2))

/-- `RFUNCT_2:32` (`Th32`): scalar multiple of an increasing function. -/
theorem th32 {h Y r : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) :
    (VALUED_0.isIncreasing (RELAT_1.restrict h Y) → (∅ : TarskiSet.{u}) <ᵉ r →
      VALUED_0.isIncreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) ∧
    (r = ∅ → FUNCT_1.isConstant (RELAT_1.restrict (VALUED_1.smul r h) Y)) ∧
    (VALUED_0.isIncreasing (RELAT_1.restrict h Y) → r <ᵉ ∅ →
      VALUED_0.isDecreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) := by
  have hspf := smul_pf hr hh
  refine ⟨fun hi hr0 => (th20 hspf).mpr fun r1 r2 h1 h2 hlt => ?_, fun hr0 => ?_, fun hi hr0 => (th21 hspf).mpr fun r1 r2 h1 h2 hlt => ?_⟩
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th68 ha1 ha2 hr hr0 ((th20 hh).mp hi r1 r2 h1 h2 hlt)
  · intro x y hx hy
    have hxY := ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)).2
    have hyY := ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)).2
    have hxd := VALUED_1.def5_dom r h ▸ ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hx)).1
    have hyd := VALUED_1.def5_dom r h ▸ ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)).1
    rw [FUNCT_1.th49 hspf.1.2 hxY, FUNCT_1.th49 hspf.1.2 hyY, VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr), hr0,
      zero_mul_r (pf_apply_real hh hxd), zero_mul_r (pf_apply_real hh hyd)]
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th69 ha1 ha2 hr hr0 ((th20 hh).mp hi r1 r2 h1 h2 hlt)

/-- `RFUNCT_2:33`: scalar multiple of a decreasing function. -/
theorem th33 {h Y r : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) :
    (VALUED_0.isDecreasing (RELAT_1.restrict h Y) → (∅ : TarskiSet.{u}) <ᵉ r →
      VALUED_0.isDecreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) ∧
    (VALUED_0.isDecreasing (RELAT_1.restrict h Y) → r <ᵉ ∅ →
      VALUED_0.isIncreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) := by
  have hspf := smul_pf hr hh
  refine ⟨fun hd hr0 => (th21 hspf).mpr fun r1 r2 h1 h2 hlt => ?_, fun hd hr0 => (th20 hspf).mpr fun r1 r2 h1 h2 hlt => ?_⟩
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th68 ha2 ha1 hr hr0 ((th21 hh).mp hd r1 r2 h1 h2 hlt)
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th69 ha2 ha1 hr hr0 ((th21 hh).mp hd r1 r2 h1 h2 hlt)

/-- `RFUNCT_2:34` (`Th34`): scalar multiple of a non-decreasing function. -/
theorem th34 {h Y r : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) :
    (VALUED_0.isNonDecreasing (RELAT_1.restrict h Y) → (∅ : TarskiSet.{u}) ≤ᵉ r →
      VALUED_0.isNonDecreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) ∧
    (VALUED_0.isNonDecreasing (RELAT_1.restrict h Y) → r ≤ᵉ ∅ →
      VALUED_0.isNonIncreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) := by
  have hspf := smul_pf hr hh
  refine ⟨fun hnd hr0 => (th22 hspf).mpr fun r1 r2 h1 h2 hlt => ?_, fun hnd hr0 => (th23 hspf).mpr fun r1 r2 h1 h2 hlt => ?_⟩
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th64 ha1 ha2 hr ((th22 hh).mp hnd r1 r2 h1 h2 hlt) hr0
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th65 ha1 ha2 hr ((th22 hh).mp hnd r1 r2 h1 h2 hlt) hr0

/-- `RFUNCT_2:35`: scalar multiple of a non-increasing function. -/
theorem th35 {h Y r : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) :
    (VALUED_0.isNonIncreasing (RELAT_1.restrict h Y) → (∅ : TarskiSet.{u}) ≤ᵉ r →
      VALUED_0.isNonIncreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) ∧
    (VALUED_0.isNonIncreasing (RELAT_1.restrict h Y) → r ≤ᵉ ∅ →
      VALUED_0.isNonDecreasing (RELAT_1.restrict (VALUED_1.smul r h) Y)) := by
  have hspf := smul_pf hr hh
  refine ⟨fun hni hr0 => (th23 hspf).mpr fun r1 r2 h1 h2 hlt => ?_, fun hni hr0 => (th22 hspf).mpr fun r1 r2 h1 h2 hlt => ?_⟩
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th64 ha2 ha1 hr ((th23 hh).mp hni r1 r2 h1 h2 hlt) hr0
  · rw [VALUED_1.def5_dom] at h1 h2
    rw [VALUED_1.th6 (rc hr), VALUED_1.th6 (rc hr)]
    have ha1 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h1).2
    have ha2 := pf_apply_real hh ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [XCMPLX_0.mul_comm (rc hr) (rc ha1), XCMPLX_0.mul_comm (rc hr) (rc ha2)]
    exact XREAL_1.th65 ha2 ha1 hr ((th23 hh).mp hni r1 r2 h1 h2 hlt) hr0

/-- `RFUNCT_2:36` (`Th36`): `r ∈ X ∩ Y ∩ dom (h1 + h2) → r ∈ X ∩ dom h1 ∧ r ∈ Y ∩ dom h2`. -/
theorem th36 {h1 h2 X Y r : TarskiSet.{u}}
    (hr : r ∈ (X ∩ Y) ∩ RELAT_1.dom (VALUED_1.fadd h1 h2)) :
    r ∈ X ∩ RELAT_1.dom h1 ∧ r ∈ Y ∩ RELAT_1.dom h2 := by
  obtain ⟨hXY, hd⟩ := (XBOOLE_0.def4 _ _ _).mp hr
  obtain ⟨hX, hY⟩ := (XBOOLE_0.def4 _ _ _).mp hXY
  obtain ⟨hd1, hd2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom h1 h2 ▸ hd)
  exact ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨hX, hd1⟩, (XBOOLE_0.def4 _ _ _).mpr ⟨hY, hd2⟩⟩

/-- `RFUNCT_2:37`: sum of two increasing / decreasing / non-decreasing / non-increasing functions. -/
theorem th37 {h1 h2 X Y : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL) :
    (VALUED_0.isIncreasing (RELAT_1.restrict h1 X) → VALUED_0.isIncreasing (RELAT_1.restrict h2 Y) →
      VALUED_0.isIncreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y))) ∧
    (VALUED_0.isDecreasing (RELAT_1.restrict h1 X) → VALUED_0.isDecreasing (RELAT_1.restrict h2 Y) →
      VALUED_0.isDecreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y))) ∧
    (VALUED_0.isNonDecreasing (RELAT_1.restrict h1 X) → VALUED_0.isNonDecreasing (RELAT_1.restrict h2 Y) →
      VALUED_0.isNonDecreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y))) ∧
    (VALUED_0.isNonIncreasing (RELAT_1.restrict h1 X) → VALUED_0.isNonIncreasing (RELAT_1.restrict h2 Y) →
      VALUED_0.isNonIncreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y))) := by
  have hapf := fadd_pf hh1 hh2
  refine ⟨fun hi1 hi2 => (th20 hapf).mpr fun r1 r2 h1 h2 hlt => ?_,
    fun hd1 hd2 => (th21 hapf).mpr fun r1 r2 h1 h2 hlt => ?_,
    fun hnd1 hnd2 => (th22 hapf).mpr fun r1 r2 h1 h2 hlt => ?_,
    fun hni1 hni2 => (th23 hapf).mpr fun r1 r2 h1 h2 hlt => ?_⟩
  · obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th8 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2)
      ((th20 hh1).mp hi1 r1 r2 h1X h2X hlt) ((th20 hh2).mp hi2 r1 r2 h1Y h2Y hlt).1
  · obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th8 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2)
      ((th21 hh1).mp hd1 r1 r2 h1X h2X hlt) ((th21 hh2).mp hd2 r1 r2 h1Y h2Y hlt).1
  · obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th7 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2)
      ((th22 hh1).mp hnd1 r1 r2 h1X h2X hlt) ((th22 hh2).mp hnd2 r1 r2 h1Y h2Y hlt)
  · obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th7 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2)
      ((th23 hh1).mp hni1 r1 r2 h1X h2X hlt) ((th23 hh2).mp hni2 r1 r2 h1Y h2Y hlt)

/-- `RFUNCT_2:38`: increasing/decreasing plus constant is increasing/decreasing. -/
theorem th38 {h1 h2 X Y : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL) :
    (VALUED_0.isIncreasing (RELAT_1.restrict h1 X) → FUNCT_1.isConstant (RELAT_1.restrict h2 Y) →
      VALUED_0.isIncreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y))) ∧
    (VALUED_0.isDecreasing (RELAT_1.restrict h1 X) → FUNCT_1.isConstant (RELAT_1.restrict h2 Y) →
      VALUED_0.isDecreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y))) := by
  have hapf := fadd_pf hh1 hh2
  refine ⟨fun hi1 hc2 => (th20 hapf).mpr fun r1 r2 h1 h2 hlt => ?_, fun hd1 hc2 => (th21 hapf).mpr fun r1 r2 h1 h2 hlt => ?_⟩
  · obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    have hnd2 := (constant_isNonInc_NonDec (restrict_pf hh2) hc2).2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th8 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2)
      ((th20 hh1).mp hi1 r1 r2 h1X h2X hlt) ((th22 hh2).mp hnd2 r1 r2 h1Y h2Y hlt)
  · obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    have hni2 := (constant_isNonInc_NonDec (restrict_pf hh2) hc2).1
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th8 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2)
      ((th21 hh1).mp hd1 r1 r2 h1X h2X hlt) ((th23 hh2).mp hni2 r1 r2 h1Y h2Y hlt)

/-- `RFUNCT_2:39`: increasing plus non-decreasing is increasing. -/
theorem th39 {h1 h2 X Y : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL)
    (hi1 : VALUED_0.isIncreasing (RELAT_1.restrict h1 X))
    (hnd2 : VALUED_0.isNonDecreasing (RELAT_1.restrict h2 Y)) :
    VALUED_0.isIncreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y)) :=
  (th20 (fadd_pf hh1 hh2)).mpr fun r1 r2 h1 h2 hlt => by
    obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th8 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2)
      ((th20 hh1).mp hi1 r1 r2 h1X h2X hlt) ((th22 hh2).mp hnd2 r1 r2 h1Y h2Y hlt)

/-- `RFUNCT_2:40`: non-increasing plus constant is non-increasing. -/
theorem th40 {h1 h2 X Y : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL)
    (hni1 : VALUED_0.isNonIncreasing (RELAT_1.restrict h1 X))
    (hc2 : FUNCT_1.isConstant (RELAT_1.restrict h2 Y)) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y)) :=
  (th37 hh1 hh2).2.2.2 hni1 (constant_isNonInc_NonDec (restrict_pf hh2) hc2).1

/-- `RFUNCT_2:41`: decreasing plus non-increasing is decreasing. -/
theorem th41 {h1 h2 X Y : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL)
    (hd1 : VALUED_0.isDecreasing (RELAT_1.restrict h1 X))
    (hni2 : VALUED_0.isNonIncreasing (RELAT_1.restrict h2 Y)) :
    VALUED_0.isDecreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y)) :=
  (th21 (fadd_pf hh1 hh2)).mpr fun r1 r2 h1 h2 hlt => by
    obtain ⟨h1X, h1Y⟩ := th36 h1; obtain ⟨h2X, h2Y⟩ := th36 h2
    rw [VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h1).2, VALUED_1.def1_apply ((XBOOLE_0.def4 _ _ _).mp h2).2]
    exact XREAL_1.th8 (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h2X).2) (pf_apply_real hh1 ((XBOOLE_0.def4 _ _ _).mp h1X).2)
      (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h2Y).2) (pf_apply_real hh2 ((XBOOLE_0.def4 _ _ _).mp h1Y).2)
      ((th21 hh1).mp hd1 r1 r2 h1X h2X hlt) ((th23 hh2).mp hni2 r1 r2 h1Y h2Y hlt)

/-- `RFUNCT_2:42`: non-decreasing plus constant is non-decreasing. -/
theorem th42 {h1 h2 X Y : TarskiSet.{u}}
    (hh1 : PARTFUN1.isPartFunc h1 NUMBERS.REAL NUMBERS.REAL)
    (hh2 : PARTFUN1.isPartFunc h2 NUMBERS.REAL NUMBERS.REAL)
    (hnd1 : VALUED_0.isNonDecreasing (RELAT_1.restrict h1 X))
    (hc2 : FUNCT_1.isConstant (RELAT_1.restrict h2 Y)) :
    VALUED_0.isNonDecreasing (RELAT_1.restrict (VALUED_1.fadd h1 h2) (X ∩ Y)) :=
  (th37 hh1 hh2).2.2.1 hnd1 (constant_isNonInc_NonDec (restrict_pf hh2) hc2).2

-- ============================================================================
-- Singleton restrictions, identity, negation, and inverses on `[.p, g.]` (Th43–Th52)
-- ============================================================================

/-- `RFUNCT_2:43`: `h | {x}` is non-increasing (as stated in `rfunct_2.miz`). -/
theorem th43 {h x : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict h (TARSKI.singleton x)) :=
  (th23 hh).mpr fun _ _ h1 h2 hlt =>
    (hlt.2 (((TARSKI.def1 _ _).mp ((XBOOLE_0.def4 _ _ _).mp h1).1).trans
      ((TARSKI.def1 _ _).mp ((XBOOLE_0.def4 _ _ _).mp h2).1).symm)).elim

/-- `RFUNCT_2:44`: `h | {x}` is decreasing. -/
theorem th44 {h x : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isDecreasing (RELAT_1.restrict h (TARSKI.singleton x)) :=
  (th21 hh).mpr fun _ _ h1 h2 hlt =>
    (hlt.2 (((TARSKI.def1 _ _).mp ((XBOOLE_0.def4 _ _ _).mp h1).1).trans
      ((TARSKI.def1 _ _).mp ((XBOOLE_0.def4 _ _ _).mp h2).1).symm)).elim

/-- `RFUNCT_2:45`: `h | {x}` is non-decreasing. -/
theorem th45 {h x : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonDecreasing (RELAT_1.restrict h (TARSKI.singleton x)) :=
  (th22 hh).mpr fun _ _ h1 h2 hlt =>
    (hlt.2 (((TARSKI.def1 _ _).mp ((XBOOLE_0.def4 _ _ _).mp h1).1).trans
      ((TARSKI.def1 _ _).mp ((XBOOLE_0.def4 _ _ _).mp h2).1).symm)).elim

/-- `RFUNCT_2:46`: `h | {x}` is non-increasing. -/
theorem th46 {h x : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict h (TARSKI.singleton x)) :=
  th43 hh

/-- `RFUNCT_2:47`: `(id R) | R` is increasing for `R ⊆ REAL`. -/
theorem th47 {R : TarskiSet.{u}} (hR : R ⊆ NUMBERS.REAL) :
    VALUED_0.isIncreasing (RELAT_1.restrict (RELAT_1.id R) R) := by
  have hid_pf : PARTFUN1.isPartFunc (RELAT_1.id R) NUMBERS.REAL NUMBERS.REAL :=
    mk_pf (FUNCT_1.id_isFunction R) (by rw [RELAT_1.th45.1]; exact hR) (by rw [RELAT_1.th45.2]; exact hR)
  refine (th20 hid_pf).mpr fun r1 r2 h1 h2 hlt => ?_
  rw [FUNCT_1.th18 ((XBOOLE_0.def4 _ _ _).mp h1).1, FUNCT_1.th18 ((XBOOLE_0.def4 _ _ _).mp h2).1]
  exact hlt

/-- `RFUNCT_2:48`: `h | X is increasing → (-h) | X is decreasing`. -/
theorem th48 {h X : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hi : VALUED_0.isIncreasing (RELAT_1.restrict h X)) :
    VALUED_0.isDecreasing (RELAT_1.restrict (VALUED_1.fneg h) X) :=
  (th32 hh neg_one_isReal).2.2 hi neg_one_lt_zero

/-- `RFUNCT_2:49`: `h | X is non-decreasing → (-h) | X is non-increasing`. -/
theorem th49 {h X : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hnd : VALUED_0.isNonDecreasing (RELAT_1.restrict h X)) :
    VALUED_0.isNonIncreasing (RELAT_1.restrict (VALUED_1.fneg h) X) :=
  (th34 hh neg_one_isReal).2 hnd neg_one_lt_zero.1

/-- `RFUNCT_2:50`: `h | [.p, g.]` increasing or decreasing implies `h | [.p, g.]` is one-to-one. -/
theorem th50 {h p g : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hmono : VALUED_0.isIncreasing (RELAT_1.restrict h (XXREAL_1.closedInt p g)) ∨
      VALUED_0.isDecreasing (RELAT_1.restrict h (XXREAL_1.closedInt p g))) :
    FUNCT_1.isOneToOne (RELAT_1.restrict h (XXREAL_1.closedInt p g)) := by
  have hpf := restrict_pf (Y := XXREAL_1.closedInt p g) hh
  intro x1 x2 hx1 hx2 heq
  refine Classical.byContradiction fun hne => ?_
  have hx1R := pf_dom_sub hpf x1 hx1
  have hx2R := pf_dom_sub hpf x2 hx2
  rcases hmono with hi | hd
  · rcases XXREAL_0.le_connected (re hx1R) (re hx2R) with hle | hle
    · exact ((def1 hpf).mp hi x1 x2 hx1 hx2 ⟨hle, hne⟩).2 heq
    · exact ((def1 hpf).mp hi x2 x1 hx2 hx1 ⟨hle, Ne.symm hne⟩).2 heq.symm
  · rcases XXREAL_0.le_connected (re hx1R) (re hx2R) with hle | hle
    · exact ((def2 hpf).mp hd x1 x2 hx1 hx2 ⟨hle, hne⟩).2 heq.symm
    · exact ((def2 hpf).mp hd x2 x1 hx2 hx1 ⟨hle, Ne.symm hne⟩).2 heq

/-- `RFUNCT_2:51`: for one-to-one `h`, `h | [.p, g.]` increasing implies `(h | [.p, g.])" | (h.:[.p, g.])` increasing. -/
theorem th51 {h p g : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hinj : FUNCT_1.isOneToOne h)
    (hi : VALUED_0.isIncreasing (RELAT_1.restrict h (XXREAL_1.closedInt p g))) :
    VALUED_0.isIncreasing (RELAT_1.restrict (FUNCT_1.inv (RELAT_1.restrict h (XXREAL_1.closedInt p g)))
      (RELAT_1.image h (XXREAL_1.closedInt p g))) := by
  let f := RELAT_1.restrict h (XXREAL_1.closedInt p g)
  have hf_pf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL := restrict_pf hh
  have hf_inj : FUNCT_1.isOneToOne f := restrict_isOneToOne hh.1 hinj
  have hinv_fn : FUNCT_1.isFunction (FUNCT_1.inv f) := FUNCT_1.inv_isFunction hf_pf.1 hf_inj
  have hinv_pf : PARTFUN1.isPartFunc (FUNCT_1.inv f) NUMBERS.REAL NUMBERS.REAL :=
    mk_pf hinv_fn (by rw [← (FUNCT_1.th33 hf_inj).1]; exact pf_rng_sub hf_pf) (by rw [← (FUNCT_1.th33 hf_inj).2]; exact pf_dom_sub hf_pf)
  refine (th20 hinv_pf).mpr fun y1 y2 hy1 hy2 hlt => ?_
  have hy1d := ((XBOOLE_0.def4 _ _ _).mp hy1).2
  have hy2d := ((XBOOLE_0.def4 _ _ _).mp hy2).2
  have hy1r : y1 ∈ RELAT_1.rng f := (FUNCT_1.th33 hf_inj).1.symm ▸ hy1d
  have hy2r : y2 ∈ RELAT_1.rng f := (FUNCT_1.th33 hf_inj).1.symm ▸ hy2d
  obtain ⟨x1, hx1d, rfl⟩ := (FUNCT_1.def3 hf_pf.1.2).mp hy1r
  obtain ⟨x2, hx2d, rfl⟩ := (FUNCT_1.def3 hf_pf.1.2).mp hy2r
  rw [(FUNCT_1.th34 hf_pf.1 hf_inj hx1d).1, (FUNCT_1.th34 hf_pf.1 hf_inj hx2d).1]
  have hx1R := pf_dom_sub hf_pf x1 hx1d
  have hx2R := pf_dom_sub hf_pf x2 hx2d
  rcases XXREAL_0.le_connected (re hx1R) (re hx2R) with hle | hle
  · refine ⟨hle, fun heq => hlt.2 (heq ▸ rfl)⟩
  · by_cases heq : x2 = x1
    · exact (hlt.2 (heq ▸ rfl)).elim
    · exact (lt_asymm_r (pf_apply_real hf_pf hx1d) (pf_apply_real hf_pf hx2d) hlt ((def1 hf_pf).mp hi x2 x1 hx2d hx1d ⟨hle, heq⟩)).elim

/-- `RFUNCT_2:52`: for one-to-one `h`, `h | [.p, g.]` decreasing implies `(h | [.p, g.])" | (h.:[.p, g.])` decreasing. -/
theorem th52 {h p g : TarskiSet.{u}} (hh : PARTFUN1.isPartFunc h NUMBERS.REAL NUMBERS.REAL)
    (hinj : FUNCT_1.isOneToOne h)
    (hd : VALUED_0.isDecreasing (RELAT_1.restrict h (XXREAL_1.closedInt p g))) :
    VALUED_0.isDecreasing (RELAT_1.restrict (FUNCT_1.inv (RELAT_1.restrict h (XXREAL_1.closedInt p g)))
      (RELAT_1.image h (XXREAL_1.closedInt p g))) := by
  let f := RELAT_1.restrict h (XXREAL_1.closedInt p g)
  have hf_pf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL := restrict_pf hh
  have hf_inj : FUNCT_1.isOneToOne f := restrict_isOneToOne hh.1 hinj
  have hinv_fn : FUNCT_1.isFunction (FUNCT_1.inv f) := FUNCT_1.inv_isFunction hf_pf.1 hf_inj
  have hinv_pf : PARTFUN1.isPartFunc (FUNCT_1.inv f) NUMBERS.REAL NUMBERS.REAL :=
    mk_pf hinv_fn (by rw [← (FUNCT_1.th33 hf_inj).1]; exact pf_rng_sub hf_pf) (by rw [← (FUNCT_1.th33 hf_inj).2]; exact pf_dom_sub hf_pf)
  refine (th21 hinv_pf).mpr fun y1 y2 hy1 hy2 hlt => ?_
  have hy1d := ((XBOOLE_0.def4 _ _ _).mp hy1).2
  have hy2d := ((XBOOLE_0.def4 _ _ _).mp hy2).2
  have hy1r : y1 ∈ RELAT_1.rng f := (FUNCT_1.th33 hf_inj).1.symm ▸ hy1d
  have hy2r : y2 ∈ RELAT_1.rng f := (FUNCT_1.th33 hf_inj).1.symm ▸ hy2d
  obtain ⟨x1, hx1d, rfl⟩ := (FUNCT_1.def3 hf_pf.1.2).mp hy1r
  obtain ⟨x2, hx2d, rfl⟩ := (FUNCT_1.def3 hf_pf.1.2).mp hy2r
  rw [(FUNCT_1.th34 hf_pf.1 hf_inj hx1d).1, (FUNCT_1.th34 hf_pf.1 hf_inj hx2d).1]
  have hx1R := pf_dom_sub hf_pf x1 hx1d
  have hx2R := pf_dom_sub hf_pf x2 hx2d
  rcases XXREAL_0.le_connected (re hx2R) (re hx1R) with hle | hle
  · refine ⟨hle, fun heq => hlt.2 (heq ▸ rfl)⟩
  · by_cases heq : x1 = x2
    · exact (hlt.2 (heq ▸ rfl)).elim
    · exact (lt_asymm_r (pf_apply_real hf_pf hx1d) (pf_apply_real hf_pf hx2d) hlt ((def2 hf_pf).mp hd x1 x2 hx1d hx2d ⟨hle, heq⟩)).elim

end RFUNCT_2
